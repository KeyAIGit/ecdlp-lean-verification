#!/usr/bin/env python3
"""Build the Program 2027 sponsorship PDFs from the HTML sources in this directory.

Outputs (committed, served by the public site):
  assets/keyai-research-program-2027-prospectus.pdf    (3 pages)
  assets/keyai-research-sponsorship-agreement.pdf      (3 pages)

Ledger counts are read from data/stats.json at build time, so the sources hold no literal
counts. The budget figures are fixed program terms and are cross-checked against each other
below; they must also match the generated public page (sponsorship.html).

This is a local, human-run build step (it needs Playwright with Chromium and pypdf); CI does
not run it. Re-run it after editing the sources:

    python3 docs/sponsorship/build_pdfs.py
"""
from __future__ import annotations

import datetime
import json
import subprocess
import sys
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from playwright.sync_api import sync_playwright

SRC = Path(__file__).resolve().parent
ROOT = SRC.parents[1]
OUT = ROOT / "assets"
REPO_URL = "https://github.com/KeyAIGit/ecdlp-lean-verification"

JOBS = (
    ("prospectus.html", "keyai-research-program-2027-prospectus.pdf",
     "KeyAI Research Program 2027 Prospectus", 3),
    ("agreement.html", "keyai-research-sponsorship-agreement.pdf",
     "KeyAI Research Sponsorship Agreement, Form 1.0", 3),
)

# Program terms shared by the prospectus, the agreement and the public page.
BUDGET = {"A": 52_500, "B": 25_000, "C": 8_500, "D": 5_000, "E": 9_000}
TOTAL = 100_000


def check_terms() -> None:
    assert sum(BUDGET.values()) == TOTAL, "budget lines must sum to the program total"
    assert BUDGET["A"] == 31_000 + 16_000 + 5_500
    assert BUDGET["B"] == 15_000 + 10_000
    assert BUDGET["C"] == 7_200 + 1_300 and 7_200 == 12 * 600
    assert BUDGET["D"] == 2_000 + 3_000
    step1 = BUDGET["B"]
    step2 = step1 + BUDGET["A"] + BUDGET["C"] + BUDGET["D"]
    assert (step1, step2, step2 + BUDGET["E"]) == (25_000, 91_000, TOTAL)


def snapshot_date() -> str:
    try:
        text = subprocess.check_output(
            ["git", "-C", str(ROOT), "log", "-1", "--format=%cd", "--date=format:%-d %B %Y"],
            text=True, stderr=subprocess.DEVNULL,
        ).strip()
        if text:
            return text
    except (OSError, subprocess.CalledProcessError):
        pass
    return datetime.date.today().strftime("%-d %B %Y")


def render_source(name: str, values: dict[str, str]) -> Path:
    text = (SRC / name).read_text(encoding="utf-8")
    for key, value in values.items():
        text = text.replace("{{" + key + "}}", value)
    if "{{" in text:
        raise SystemExit(f"{name}: unresolved placeholder")
    target = SRC / f".render-{name}"
    target.write_text(text, encoding="utf-8")
    return target


def build_one(browser, name: str, output: str, title: str, pages: int,
              values: dict[str, str]) -> Path:
    rendered = render_source(name, values)
    try:
        page = browser.new_page()
        page.goto(rendered.as_uri())
        page.evaluate("document.fonts.ready")
        page.wait_for_timeout(300)
        sizes = page.evaluate(
            "[...document.querySelectorAll('.page')].map(p => [p.dataset.page, p.scrollHeight, p.clientHeight, p.scrollWidth, p.clientWidth])"
        )
        for number, scroll_h, client_h, scroll_w, client_w in sizes:
            if scroll_h > client_h + 1 or scroll_w > client_w + 1:
                raise SystemExit(f"{name}: page {number} overflows ({scroll_h}x{scroll_w} > {client_h}x{client_w})")
        if len(sizes) != pages:
            raise SystemExit(f"{name}: expected {pages} .page sections, found {len(sizes)}")
        target = OUT / output
        page.pdf(
            path=str(target), width="8.5in", height="11in", print_background=True,
            prefer_css_page_size=True, tagged=True,
        )
        page.close()
    finally:
        rendered.unlink(missing_ok=True)

    reader = PdfReader(str(target))
    if len(reader.pages) != pages:
        raise SystemExit(f"{output}: expected {pages} PDF pages, got {len(reader.pages)}")
    writer = PdfWriter(clone_from=reader)
    writer.add_metadata({
        "/Title": title,
        "/Author": "KeyAI Research (RFID INC)",
        "/Subject": "Research Program 2027",
        "/Keywords": "KeyAI Research, research sponsorship, Lean 4, formal verification",
    })
    with target.open("wb") as handle:
        writer.write(handle)
    return target


def main() -> int:
    check_terms()
    stats = json.loads((ROOT / "data" / "stats.json").read_text(encoding="utf-8"))
    values = {
        "ledger_rows": str(stats["ledger_rows"]),
        "distinct_results": str(stats["distinct_results"]),
        "as_of": snapshot_date(),
        "repo_label": REPO_URL.removeprefix("https://"),
    }
    OUT.mkdir(exist_ok=True)
    with sync_playwright() as playwright:
        browser = playwright.chromium.launch()
        try:
            for job in JOBS:
                target = build_one(browser, *job, values)
                print(f"built {target.relative_to(ROOT)} ({target.stat().st_size // 1024} KiB)")
        finally:
            browser.close()
    return 0


if __name__ == "__main__":
    sys.exit(main())
