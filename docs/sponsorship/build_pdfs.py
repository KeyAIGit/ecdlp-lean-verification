#!/usr/bin/env python3
"""Build the Program 2027 sponsorship PDFs from the HTML sources in this directory.

Public build (committed, served by the public site):
  assets/keyai-research-program-2027-prospectus.pdf    (3 pages)
  assets/keyai-research-sponsorship-agreement.pdf      (2 pages)

Ledger counts are read from data/stats.json at build time, so the sources hold no literal
counts. The budget figures are fixed program terms and are cross-checked against each other
below; they must also match the generated public page (sponsorship.html).

The public agreement carries no payment address. RFID INC sends each sponsor a personalized
copy by email; build it with --personal. The address is validated, the PDF is written outside
the repository, and nothing about it is committed:

    python3 docs/sponsorship/build_pdfs.py --personal <SOLANA_ADDRESS> --out <PATH_OUTSIDE_REPO>.pdf

This is a local, human-run build step (it needs Playwright with Chromium and pypdf); CI does
not run it. Re-run it after editing the sources:

    python3 docs/sponsorship/build_pdfs.py
"""
from __future__ import annotations

import argparse
import datetime
import html
import json
import subprocess
import sys
import tempfile
from pathlib import Path

from pypdf import PdfReader, PdfWriter
from playwright.sync_api import sync_playwright

SRC = Path(__file__).resolve().parent
ROOT = SRC.parents[1]
OUT = ROOT / "assets"
REPO_URL = "https://github.com/KeyAIGit/ecdlp-lean-verification"

AGREEMENT = ("agreement.html", "keyai-research-sponsorship-agreement.pdf",
             "KeyAI Research Sponsorship Agreement, Form 1.1", 2)
JOBS = (
    ("prospectus.html", "keyai-research-program-2027-prospectus.pdf",
     "KeyAI Research Program 2027 Prospectus", 3),
    AGREEMENT,
)

# USDC on Solana mainnet, as published by Circle:
# https://developers.circle.com/stablecoins/usdc-contract-addresses
USDC_SOLANA_MINT = "EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v"
PUBLIC_PAY_TEXT = "Printed on the copy that RFID INC emails to you from ceo@keyai.org"

# Program terms shared by the prospectus, the agreement and the public page.
BUDGET = {"A": 52_500, "B": 25_000, "C": 8_500, "D": 5_000, "E": 9_000}
TOTAL = 100_000

BASE58 = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz"
ED25519_P = 2**255 - 19
ED25519_D = (-121665 * pow(121666, ED25519_P - 2, ED25519_P)) % ED25519_P


def check_terms() -> None:
    assert sum(BUDGET.values()) == TOTAL, "budget lines must sum to the program total"
    assert BUDGET["A"] == 31_000 + 16_000 + 5_500
    assert BUDGET["B"] == 15_000 + 10_000
    assert BUDGET["C"] == 7_200 + 1_300 and 7_200 == 12 * 600
    assert BUDGET["D"] == 2_000 + 3_000
    step1 = BUDGET["B"]
    step2 = step1 + BUDGET["A"] + BUDGET["C"] + BUDGET["D"]
    assert (step1, step2, step2 + BUDGET["E"]) == (25_000, 91_000, TOTAL)


def decode_base58(text: str) -> bytes:
    number = 0
    for char in text:
        digit = BASE58.find(char)
        if digit < 0:
            raise ValueError(f"character {char!r} is not in the base58 alphabet")
        number = number * 58 + digit
    body = number.to_bytes((number.bit_length() + 7) // 8, "big") if number else b""
    return b"\x00" * (len(text) - len(text.lstrip("1"))) + body


def is_ed25519_point(raw: bytes) -> bool:
    """True when the 32 bytes decode to a point on the ed25519 curve, as a wallet key does.

    Token accounts and other program-derived addresses are deliberately off the curve.
    """
    y = int.from_bytes(raw, "little") & ((1 << 255) - 1)
    if y >= ED25519_P:
        return False
    u = (y * y - 1) % ED25519_P
    v = (ED25519_D * y * y + 1) % ED25519_P
    x_squared = u * pow(v, ED25519_P - 2, ED25519_P) % ED25519_P
    return x_squared == 0 or pow(x_squared, (ED25519_P - 1) // 2, ED25519_P) == 1


def check_solana_address(text: str, allow_off_curve: bool = False) -> str:
    address = text.strip()
    if not 32 <= len(address) <= 44:
        raise SystemExit(f"a Solana address has 32 to 44 characters; this one has {len(address)}")
    try:
        raw = decode_base58(address)
    except ValueError as error:
        raise SystemExit(f"not a Solana address: {error}") from error
    if len(raw) != 32:
        raise SystemExit(f"not a Solana address: it decodes to {len(raw)} bytes, not 32")
    if address == USDC_SOLANA_MINT:
        raise SystemExit("that is the USDC token mint, not a wallet that can receive payments")
    if not allow_off_curve and not is_ed25519_point(raw):
        raise SystemExit(
            "this address is not a wallet key (it is off the ed25519 curve, as a token account or "
            "program address is). A sender's wallet would treat it as a wallet and the funds could "
            "be lost. Use the wallet address that owns the USDC, or pass --allow-off-curve if you "
            "are certain."
        )
    return address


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


def render_source(name: str, values: dict[str, str], workdir: Path | None = None) -> Path:
    text = (SRC / name).read_text(encoding="utf-8")
    for key, value in values.items():
        text = text.replace("{{" + key + "}}", value)
    if "{{" in text:
        raise SystemExit(f"{name}: unresolved placeholder")
    if workdir is None:
        target = SRC / f".render-{name}"
    else:
        # A personalized copy is rendered outside the repository; <base> keeps the relative
        # stylesheet, logo and font links of the source tree working.
        text = text.replace("<head>", f'<head>\n<base href="{SRC.as_uri()}/">', 1)
        target = workdir / name
    target.write_text(text, encoding="utf-8")
    return target


def build_one(browser, name: str, output: str, title: str, pages: int,
              values: dict[str, str], target: Path | None = None,
              workdir: Path | None = None) -> Path:
    rendered = render_source(name, values, workdir)
    target = target or OUT / output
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
        page.pdf(
            path=str(target), width="8.5in", height="11in", print_background=True,
            prefer_css_page_size=True, tagged=True,
        )
        page.close()
    finally:
        if workdir is None:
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


def outside_repository(path: str) -> Path:
    resolved = Path(path).expanduser().resolve()
    if resolved == ROOT or ROOT in resolved.parents:
        raise SystemExit("refusing to write a personalized agreement inside the repository")
    return resolved


def parse_args(argv: list[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Build the Program 2027 sponsorship PDFs.",
        epilog="With no options, builds the two public PDFs into assets/.",
    )
    parser.add_argument("--personal", metavar="SOLANA_ADDRESS",
                        help="build one agreement that prints this USDC payment address")
    parser.add_argument("--out", metavar="PDF",
                        help="where --personal writes the agreement; must be outside the repository")
    parser.add_argument("--allow-off-curve", action="store_true",
                        help="accept an address that is not an ed25519 wallet key (rarely right)")
    args = parser.parse_args(argv)
    if bool(args.personal) != bool(args.out):
        parser.error("--personal and --out go together")
    return args


def build_personal(browser, values: dict[str, str], address: str, out: Path) -> Path:
    out.parent.mkdir(parents=True, exist_ok=True)
    name, output, title, pages = AGREEMENT
    personal = dict(values, pay_address=html.escape(address))
    with tempfile.TemporaryDirectory() as workdir:
        target = build_one(browser, name, output, title, pages, personal,
                           target=out, workdir=Path(workdir))
    text = "".join("".join(page.extract_text().split()) for page in PdfReader(str(target)).pages)
    if address not in text:
        target.unlink(missing_ok=True)
        raise SystemExit("the address is not readable in the finished PDF text; build discarded")
    return target


def main(argv: list[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    check_terms()
    stats = json.loads((ROOT / "data" / "stats.json").read_text(encoding="utf-8"))
    values = {
        "ledger_rows": str(stats["ledger_rows"]),
        "distinct_results": str(stats["distinct_results"]),
        "as_of": snapshot_date(),
        "repo_label": REPO_URL.removeprefix("https://"),
        "usdc_mint": USDC_SOLANA_MINT,
        "pay_address": f'<span class="pay-wait">{PUBLIC_PAY_TEXT}</span>',
    }
    if args.personal:
        address = check_solana_address(args.personal, args.allow_off_curve)
        out = outside_repository(args.out)
        with sync_playwright() as playwright:
            browser = playwright.chromium.launch()
            try:
                target = build_personal(browser, values, address, out)
            finally:
                browser.close()
        print(f"built {target} ({target.stat().st_size // 1024} KiB); "
              f"address {address} is printed in the PDF text")
        return 0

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
