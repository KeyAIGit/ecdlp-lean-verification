#!/usr/bin/env python3
"""Build assets/explainer/ecdlp-explainer.html from the sources in this directory.

The explainer is a single self-contained HTML file: the stylesheet, the maths
and UI modules and a pinned copy of three.js are inlined into template.html.
three.js is fetched from the npm registry at build time and verified against a
pinned SHA-256, so the build is reproducible without vendoring 600 KB of
third-party code. Run from anywhere:

    python3 assets/explainer/src/build.py            # writes ../ecdlp-explainer.html
    python3 assets/explainer/src/build.py --check    # exits 1 if the committed file is stale
"""
from __future__ import annotations

import hashlib
import io
import sys
import tarfile
import urllib.request
from pathlib import Path

HERE = Path(__file__).resolve().parent
OUT = HERE.parent / "ecdlp-explainer.html"
THREE_VERSION = "0.147.0"
THREE_TARBALL = f"https://registry.npmjs.org/three/-/three-{THREE_VERSION}.tgz"
THREE_SHA256 = "f34446bf875b5fb0dcd93819ffe1d9e182d46634ee855f5d904c6c4ac7cdbc95"  # build/three.min.js
CACHE = HERE / ".cache" / f"three-{THREE_VERSION}.min.js"
MODULES = ["app_core.js", "app_2d.js", "app_3d.js", "app_fp_strings.js", "app_fp.js", "app_ui_fp.js"]


def three_min_js() -> str:
    if CACHE.exists() and hashlib.sha256(CACHE.read_bytes()).hexdigest() == THREE_SHA256:
        return CACHE.read_text(encoding="utf-8")
    with urllib.request.urlopen(THREE_TARBALL, timeout=120) as response:
        data = response.read()
    with tarfile.open(fileobj=io.BytesIO(data), mode="r:gz") as tar:
        member = tar.extractfile("package/build/three.min.js")
        if member is None:
            raise SystemExit("three.min.js not found in the npm tarball")
        blob = member.read()
    if hashlib.sha256(blob).hexdigest() != THREE_SHA256:
        raise SystemExit("three.min.js digest mismatch; refusing to build with an unverified copy")
    CACHE.parent.mkdir(parents=True, exist_ok=True)
    CACHE.write_bytes(blob)
    return blob.decode("utf-8")


def build() -> str:
    read = lambda name: (HERE / name).read_text(encoding="utf-8")
    html = read("template.html")
    css = read("style.css")
    three = three_min_js()
    # drop the source-map pointer; the license banner at the top of the file is kept
    three = "\n".join(line for line in three.split("\n") if not line.startswith("//# sourceMappingURL="))
    maths = read("math.js") + "\n" + read("fp_math.js")
    app = "\n".join(read(name) for name in MODULES)
    for name, code in (("three", three), ("math", maths), ("app", app)):
        if "</script" in code.lower():
            raise SystemExit(f"'</script' inside {name}")
    for marker, code in (("/*__CSS__*/", css), ("/*__THREE__*/", three), ("/*__MATH__*/", maths), ("/*__APP__*/", app)):
        if marker not in html:
            raise SystemExit(f"marker {marker} missing from template.html")
        html = html.replace(marker, code, 1)
    return html


def main(argv: list[str]) -> int:
    html = build()
    if "--check" in argv:
        current = OUT.read_text(encoding="utf-8") if OUT.exists() else ""
        if current != html:
            print(f"{OUT.relative_to(HERE.parent.parent.parent)} is stale; run build.py", file=sys.stderr)
            return 1
        print("ecdlp-explainer.html is up to date")
        return 0
    OUT.write_text(html, encoding="utf-8")
    print(f"wrote {OUT} ({len(html.encode('utf-8')) / 1024:.0f} KB)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main(sys.argv[1:]))
