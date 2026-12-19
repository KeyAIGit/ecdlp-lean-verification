#!/usr/bin/env python3
"""Generate KeyAI's product site from canonical repository state."""
from __future__ import annotations

import html
import json
import re
from collections import Counter
from pathlib import Path
from urllib.parse import quote

from ledger_utils import parse_researchos_ledger, strip_md
from pilot_evidence import primary_dispositions, valid_second_projects

ROOT = Path(__file__).resolve().parent.parent
ASSET_VERSION = "20261218-1"

PRODUCT_PATH = ROOT / "repo" / "PRODUCT_MODEL.json"
PILOT_PATH = ROOT / "repo" / "PILOT_PROTOCOL.json"
DECISION_PATH = ROOT / "repo" / "ECDLP_DECISION_SUBSTRATE.json"
FORMAL_PATH = ROOT / "repo" / "FORMAL_SUBSTRATE.json"
STATS_PATH = ROOT / "data" / "stats.json"
FRONTIER_PATH = ROOT / "data" / "frontier_map.json"
GRAPH_PATH = ROOT / "data" / "knowledge_graph.json"
ENGINE_PATH = ROOT / "data" / "research_engine_state.json"
VERIFIED_INDEX_PATH = ROOT / "data" / "verified_index.json"
RESEARCH_TASKS_PATH = ROOT / "tasks" / "ECDLP_RESEARCH.md"
PRODUCT_TASKS_PATH = ROOT / "tasks" / "KEYAI_PRODUCT.md"

INDEX_PATH = ROOT / "index.html"
DASHBOARD_PATH = ROOT / "dashboard.html"
EXPLORE_PATH = ROOT / "explore.html"
PILOT_OUTPUT_PATH = ROOT / "pilot.html"
RESULTS_PATH = ROOT / "results.html"
RESEARCH_PATH = ROOT / "research.html"
RESEARCH_OS_PATH = ROOT / "research-os.html"
ABOUT_PATH = ROOT / "about.html"
GOVERNANCE_PATH = ROOT / "governance.html"
RESEARCH_SCOPE_PATH = ROOT / "research-scope.html"
PRIVACY_PATH = ROOT / "privacy.html"
TERMS_PATH = ROOT / "terms.html"
SECURITY_PATH = ROOT / "security.html"
CONTACT_PATH = ROOT / "contact.html"
SPONSORSHIP_PATH = ROOT / "sponsorship.html"
EXPLAINER_PATH = ROOT / "ecdlp-explainer.html"
EXPLAINER_APP_PATH = "assets/explainer/ecdlp-explainer.html"
ROBOTS_PATH = ROOT / "robots.txt"
SITEMAP_PATH = ROOT / "sitemap.xml"
CNAME_PATH = ROOT / "CNAME"

PUBLIC_PAGES = (
    ("", "Home"),
    ("research.html", "Research"),
    ("results.html", "Verified results"),
    ("research-os.html", "Research OS"),
    ("about.html", "About"),
    ("governance.html", "Research governance"),
    ("research-scope.html", "Research scope"),
    ("privacy.html", "Privacy"),
    ("terms.html", "Site use"),
    ("security.html", "Security reporting"),
    ("contact.html", "Contact"),
    ("sponsorship.html", "Research sponsorship"),
    ("ecdlp-explainer.html", "Interactive ECDLP explainer"),
    ("explore.html", "ECDLP route map"),
    ("dashboard.html", "Technical workspace"),
    ("pilot.html", "Review and pilot archive"),
)

ROUTE_STATUS = {
    "guardrail": ("Guardrail", "guardrail"),
    "baseline": ("Baseline", "baseline"),
    "constant_factor_only": ("Constant factor", "constant_factor_only"),
    "ruled_out_for_target": ("Ruled out for target", "ruled_out_for_target"),
    "open_parked": ("Open, parked", "open_parked"),
    "monitor": ("Monitor", "monitor"),
    "conditional_only": ("Conditional inputs", "conditional_only"),
    "separate_threat_model": ("Separate threat model", "separate_threat_model"),
}

ROUTE_STATUS_ORDER = [
    "guardrail",
    "baseline",
    "constant_factor_only",
    "ruled_out_for_target",
    "open_parked",
    "monitor",
    "conditional_only",
    "separate_threat_model",
]

FORMAL_STATUS = {
    "closed": ("Closed", "closed"),
    "blocked": ("Blocked", "blocked"),
    "parked": ("Parked", "parked"),
    "out_of_release": ("Outside release", "out_of_release"),
}


def esc(value: object) -> str:
    return html.escape(str(value), quote=True)


def load_json(path: Path) -> dict:
    return json.loads(path.read_text(encoding="utf-8"))


def write_text(path: Path, text: str) -> None:
    path.write_text(text.rstrip() + "\n", encoding="utf-8", newline="\n")


def repo_url(product: dict, path: str) -> str:
    repository = product["repository_url"].rstrip("/")
    if path.endswith("/"):
        return f"{repository}/tree/main/{path.rstrip('/')}"
    return f"{repository}/blob/main/{path}"


def pilot_intake_url(product: dict) -> str:
    template = Path(product["pilot"]["intake_surface"]).name
    return f"{product['repository_url'].rstrip('/')}/issues/new?template={template}"


def researchos_claim_scopes() -> dict[str, str]:
    """Read public claim scopes from the canonical ResearchOS ledger."""
    return {
        row["claim_id"]: re.sub(r"\s+", " ", strip_md(row["claim_scope"])).strip()
        for row in parse_researchos_ledger(ROOT)
    }


def evidence_links(product: dict, paths: list[str], limit: int | None = None) -> str:
    selected = paths if limit is None else paths[:limit]
    return "".join(
        f'<a class="source-link" href="{esc(repo_url(product, path))}">{esc(path)}</a>'
        for path in selected
    )


def status_badge(status: str, label: str | None = None) -> str:
    route_meta = ROUTE_STATUS.get(status)
    formal_meta = FORMAL_STATUS.get(status)
    direct_status = status if status in {"blue", "green", "amber", "red", "violet", "gray"} else None
    default_label = route_meta[0] if route_meta else formal_meta[0] if formal_meta else status
    css_status = (
        route_meta[1]
        if route_meta
        else formal_meta[1]
        if formal_meta
        else direct_status or "gray"
    )
    return f'<span class="status status--{esc(css_status)}">{esc(label or default_label)}</span>'


def engine_execution_badge(state: str) -> str:
    style, label = {
        "ready": ("blue", "Ready"),
        "conditional_on_prior_selected_outcomes": ("gray", "Dependency-gated"),
        "awaiting_dependency_outcome": ("gray", "Dependency-gated"),
        "awaiting_validator_implementation": ("amber", "Validator pending"),
        "blocked_by_dependency_outcome": ("red", "Blocked"),
        "terminal": ("green", "Terminal"),
    }.get(state, ("gray", state))
    return status_badge(style, label)


TASK_BLOCK_RE = re.compile(
    r"^### (TASK-\d+) - ([^\n]+)\n(?P<body>.*?)(?=^### TASK-\d+ - |\Z)",
    re.MULTILINE | re.DOTALL,
)
TASK_FIELD_BOUNDARY_RE = r"(?=^[A-Z][A-Za-z0-9 _/-]*:\s|\Z)"


def task_field(
    body: str,
    field: str,
    *,
    source: str,
    task_id: str,
    single_line: bool = False,
) -> str:
    value_pattern = r"([^\n]+)" if single_line else rf"(.*?){TASK_FIELD_BOUNDARY_RE}"
    match = re.search(
        rf"^{re.escape(field)}:\s*{value_pattern}",
        body,
        re.MULTILINE | re.DOTALL,
    )
    if match is None:
        raise ValueError(f"{source}: {task_id} is missing required field {field!r}")
    return re.sub(r"\s+", " ", match.group(1)).strip()


def parse_task_text(
    text: str,
    *,
    source: str,
    queue_label: str,
    queue_id: str,
) -> list[dict[str, str]]:
    tasks: list[dict[str, str]] = []
    for match in TASK_BLOCK_RE.finditer(text):
        task_id = match.group(1)
        body = match.group("body")
        tasks.append(
            {
                "id": task_id,
                "title": match.group(2).strip(),
                "status": task_field(
                    body,
                    "Status",
                    source=source,
                    task_id=task_id,
                    single_line=True,
                ),
                "kind": task_field(
                    body,
                    "Kind",
                    source=source,
                    task_id=task_id,
                    single_line=True,
                ),
                "hypothesis": task_field(
                    body,
                    "Hypothesis",
                    source=source,
                    task_id=task_id,
                ),
                "why": task_field(
                    body,
                    "Why it matters",
                    source=source,
                    task_id=task_id,
                ),
                "queue": queue_id,
                "queue_label": queue_label,
                "source": source,
            }
        )
    return tasks


def parse_tasks() -> list[dict[str, str]]:
    tasks: list[dict[str, str]] = []
    queues = (
        ("ECDLP research", "research", RESEARCH_TASKS_PATH),
        ("KeyAI product", "product", PRODUCT_TASKS_PATH),
    )
    for queue_label, queue_id, path in queues:
        source = path.relative_to(ROOT).as_posix()
        tasks.extend(
            parse_task_text(
                path.read_text(encoding="utf-8"),
                source=source,
                queue_label=queue_label,
                queue_id=queue_id,
            )
        )
    return tasks


def task_status_badge(status: str) -> str:
    if status.startswith("active"):
        return status_badge("blue", "Active")
    if status.startswith("blocked"):
        return status_badge("blocked", "Blocked")
    if status.startswith("parked"):
        return status_badge("parked", "Parked")
    return status_badge("gray", status.replace("_", " ").title())


def site_origin() -> str:
    hostname = CNAME_PATH.read_text(encoding="utf-8").strip()
    if not hostname or any(character.isspace() for character in hostname):
        raise ValueError("CNAME must contain exactly one public hostname")
    return f"https://{hostname}"


def page_head(title: str, description: str, path: str = "") -> str:
    origin = site_origin()
    canonical = f"{origin}/{path}" if path else f"{origin}/"
    social_image = f"{origin}/assets/logo-wordmark.png"
    profile = load_json(PRODUCT_PATH)["research_program"]
    website_schema = json.dumps({
        "@context": "https://schema.org",
        "@type": "WebSite",
        "name": profile["name"],
        "url": origin,
        "author": {"@type": "Person", "name": profile["founder"]},
    }, ensure_ascii=False).replace("<", "\\u003c")
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{esc(title)}</title>
  <meta name="description" content="{esc(description)}">
  <meta name="robots" content="index,follow">
  <link rel="canonical" href="{esc(canonical)}">
  <meta property="og:type" content="website">
  <meta property="og:title" content="{esc(title)}">
  <meta property="og:description" content="{esc(description)}">
  <meta property="og:url" content="{esc(canonical)}">
  <meta property="og:image" content="{esc(social_image)}">
  <meta property="og:image:alt" content="KeyAI">
  <meta name="twitter:card" content="summary">
  <meta name="twitter:title" content="{esc(title)}">
  <meta name="twitter:description" content="{esc(description)}">
  <meta name="twitter:image" content="{esc(social_image)}">
  <meta name="theme-color" content="#07182d">
  <script type="application/ld+json">{website_schema}</script>
  <link rel="icon" type="image/png" sizes="32x32" href="assets/favicon-32.png">
  <link rel="icon" type="image/png" sizes="16x16" href="assets/favicon-16.png">
  <link rel="apple-touch-icon" href="assets/apple-touch-icon.png">
  <link rel="stylesheet" href="assets/site.css?v={ASSET_VERSION}">
</head>"""


def site_header(product: dict) -> str:
    return f"""<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header">
  <div class="shell site-header__inner">
    <a class="brand-link" href="index.html" aria-label="KeyAI home">
      <img src="assets/logo-wordmark.png" alt="KeyAI" width="116" height="59">
    </a>
    <nav class="primary-nav" aria-label="Primary navigation">
      <a data-nav-page="research" href="research.html">Research</a>
      <a data-nav-page="results" href="results.html">Results</a>
      <a data-nav-page="research-os" href="research-os.html">Research OS</a>
      <a data-nav-page="about" href="about.html">About</a>
      <a data-nav-page="governance" href="governance.html">Governance</a>
      <a data-nav-page="ecdlp-explainer" href="ecdlp-explainer.html">Explainer</a>
      <a data-nav-page="pilot" class="nav-cta" href="pilot.html">Review</a>
    </nav>
  </div>
</header>"""


def site_footer(product: dict) -> str:
    repository = product["repository_url"].rstrip("/")
    return f"""<footer class="site-footer">
  <div class="shell site-footer__inner">
    <img src="assets/logo-wordmark.png" alt="KeyAI" width="100" height="51">
    <p>{esc(product["research_program"]["name"])} is an independent research initiative.
      Published research, proofs, and code remain available for review and reproducibility and are updated occasionally.
      No wallet or private-key recovery services are offered.
      <a href="about.html">About the research</a></p>
    <nav class="footer-links" aria-label="Footer navigation">
      <a href="research.html">Research</a>
      <a href="results.html">Verified results</a>
      <a href="research-os.html">Research OS</a>
      <a href="{esc(repo_url(product, "repo/PRODUCT_MODEL.json"))}">Product model</a>
      <a href="explore.html">Detailed route map</a>
      <a href="ecdlp-explainer.html">Interactive ECDLP explainer</a>
      <a href="dashboard.html">Technical workspace</a>
      <a href="pilot.html">Review the work</a>
      <a href="about.html">About</a>
      <a href="governance.html">Research governance</a>
      <a href="research-scope.html">Research scope</a>
      <a href="privacy.html">Privacy</a>
      <a href="terms.html">Site use</a>
      <a href="security.html">Security reporting</a>
      <a href="contact.html">Contact</a>
      <a href="sponsorship.html">Research sponsorship</a>
      <a href="{esc(f'{repository}/blob/main/LICENSING.md')}">Licensing</a>
      <a href="{esc(repository)}">Repository</a>
    </nav>
  </div>
</footer>
<script src="assets/site.js?v={ASSET_VERSION}"></script>
</body>
</html>"""


def featured_results(product: dict, verified_index: dict) -> str:
    """Resolve editorial examples to current ledger rows, sources, and trust labels."""
    examples = (
        (
            "Ecdlp.Curve.secp256k1Bar_four_torsion_structure",
            "The structure of four-torsion points",
            "Over the algebraic closure, secp256k1 has 16 points killed by multiplication by four, forming a group isomorphic to (Z/4Z)².",
            "Connects explicit curve calculations to a finite group structure that later formal work can reuse.",
            "This is the concrete n = 4 case, not a theorem for every n or a discrete-logarithm algorithm.",
        ),
        (
            "Ecdlp.Primality.secp256k1_p_prime",
            "A checked foundation for the curve field",
            "A formal primality certificate establishes that the secp256k1 field modulus p is prime.",
            "Provides an explicit foundation for subsequent arithmetic over the finite field.",
            "The certificate uses compiler trust. Primality alone does not establish the security of a protocol.",
        ),
        (
            "Complex.exists_polynomial_of_norm_le_pow",
            "From analytic growth to a polynomial",
            "An entire complex function bounded by C · (1 + |z|)ⁿ is represented by a polynomial of degree at most n.",
            "Packages a classical analysis result as a reusable Lean theorem with explicit hypotheses.",
            "This formalization is a general analysis result. It is not a proof of the Riemann Hypothesis.",
        ),
    )
    cards = []
    for declaration, title, claim, use, boundary in examples:
        matches = [
            (row, ref) for row in verified_index["results"] for ref in row["references"]
            if ref["declaration"] == declaration
        ]
        if len(matches) != 1:
            raise ValueError(f"featured declaration must resolve to one ledger row: {declaration}")
        row, ref = matches[0]
        trust = {
            "kernel_standard": "Kernel standard",
            "kernel_audited": "Kernel audited",
            "kernel_plus_compiler": "Kernel + compiler",
        }[row["trust_level"]]
        source = f"{repo_url(product, ref['file'])}#L{ref['line']}"
        cards.append(f"""<article class="research-card featured-result">
  <p class="eyebrow">Formal result · {esc(trust)}</p>
  <h3>{esc(title)}</h3>
  <p>{esc(claim)}</p>
  <dl class="result-explainer">
    <div><dt>Why it is useful</dt><dd>{esc(use)}</dd></div>
    <div><dt>Scope</dt><dd>{esc(boundary)}</dd></div>
  </dl>
  <div class="card-links"><a href="results.html#{esc(row['slug'])}">Read the ledger entry</a>
    <a href="{esc(source)}">Lean source</a></div>
</article>""")
    return '<div class="research-grid">' + "".join(cards) + "</div>"


def build_index(product: dict, pilot: dict, stats: dict, frontier: dict,
                decisions: dict, formal: dict, engine: dict, verified_index: dict) -> str:
    description = "KeyAI Research is an independent research initiative in elliptic-curve cryptography and formal mathematics. Published proofs, cryptographic research, and code remain available for review and reproducibility."
    return f"""{page_head("KeyAI Research | Mathematics with inspectable evidence", description)}
<body data-page="home">
{site_header(product)}
<main id="main">
  <section class="research-hero" aria-labelledby="home-title">
    <div class="shell research-hero__inner">
      <div>
        <p class="eyebrow">KeyAI Research · Independent research initiative</p>
        <h1 id="home-title">Mathematics with<br>inspectable evidence.</h1>
        <p class="research-hero__lede">This website preserves historical work in elliptic-curve cryptography,
          formal mathematics, and AI research. Published proofs, code, and results remain available for review and reproducibility.</p>
        <div class="actions">
          <a class="button button--primary" href="results.html">View Verified Results</a>
          <a class="button button--on-dark" href="contact.html">Discuss the published work</a>
        </div>
        <p class="research-hero__byline">Independent research in elliptic-curve cryptography and formal mathematics. No wallet or private-key recovery services are offered. <a href="about.html">About the research</a></p>
      </div>
      <aside class="research-brief" aria-label="Explore the research">
        <p class="eyebrow">Start here</p>
        <a href="research.html#cryptography"><span>01 / Cryptographic research</span><strong>What can we establish about secp256k1?</strong><small>Formal foundations, route analysis, and scoped limits ↗</small></a>
        <a href="results.html#selected-results"><span>02 / Formal mathematics</span><strong>What has actually been checked?</strong><small>Readable examples with proofs and assumptions ↗</small></a>
        <a href="research-os.html"><span>03 / Research OS</span><strong>How does research survive the next handoff?</strong><small>A published reference verification workspace ↗</small></a>
      </aside>
    </div>
  </section>
  <section class="research-snapshot" aria-label="Current research record">
    <div class="shell research-snapshot__inner">
      <div><strong data-metric="ledger-rows">{stats['ledger_rows']}</strong><span>ECDLP ledger rows</span></div>
      <div><strong data-metric="distinct-results">~{stats['distinct_results']}</strong><span>Distinct ECDLP results</span></div>
      <div><strong>{verified_index['counts']['researchos_rows']}</strong><span>Separate ResearchOS ledger rows</span></div>
      <p>Each entry has a source and a scope.<br><a href="results.html#evidence-guide-title">How to read the evidence</a></p>
    </div>
  </section>
  <section class="band band--white" id="selected-results" aria-labelledby="selected-title">
    <div class="shell">
      <div class="section-heading section-heading--wide"><p class="eyebrow">Selected results</p>
        <h2 id="selected-title">A few concrete places to begin.</h2>
        <p>These examples explain what a checked statement gives you, where it stops, and how to inspect it.</p></div>
      {featured_results(product, verified_index)}
      <p class="section-tail"><a href="results.html#result-browser">Browse the complete result index →</a></p>
    </div>
  </section>
  <section class="band" id="reference" aria-labelledby="directions-title">
    <div class="shell editorial-split">
      <div><p class="eyebrow">Published research</p><h2 id="directions-title">Difficult questions.<br>Explicit boundaries.</h2></div>
      <div class="editorial-copy"><p>The published cryptographic work examines the discrete-logarithm problem on secp256k1,
        including algebraic structure, proposed routes, and the evidence needed to evaluate them.</p>
        <p>A separate ResearchOS ledger contains reusable formal analysis and number theory.</p>
        <p class="scope-note">The repository does not solve ECDLP. No secp256k1 break or proof of the Riemann Hypothesis is claimed.</p>
        <div class="actions"><a class="button" href="ecdlp-explainer.html">Open the interactive ECDLP explainer</a>
          <a href="research.html">Explore the research directions →</a></div></div>
    </div>
  </section>
  <section class="band band--white" id="research-system" aria-labelledby="os-title">
    <div class="shell editorial-split">
      <div><p class="eyebrow">Research OS · Reference workspace</p><h2 id="os-title">Keep the work.<br>Keep the reasons.</h2></div>
      <div class="editorial-copy"><p>A research project needs more than its latest successful proof. It needs the sources,
        failed attempts, assumptions, and decisions that explain what to do next.</p>
        <p>Research OS connects those records in a public reference deployment. A hosted multi-project product is not yet available.</p>
        <div class="actions"><a class="button" href="research-os.html">Explore Research OS</a>
          <a href="dashboard.html">Open the technical workspace</a></div></div>
    </div>
  </section>
  <section class="band" id="sponsorship" aria-labelledby="sponsorship-title">
    <div class="shell editorial-split">
      <div><p class="eyebrow">Research sponsorship · Program 2027</p><h2 id="sponsorship-title">Fund a year of<br>checkable research.</h2></div>
      <div class="editorial-copy"><p>KeyAI Research is seeking {money(SPONSORSHIP_TOTAL)} in research sponsorship to run twelve months
        of machine-checked mathematics on dedicated compute. Every result, and every failure, is published in the open repository.</p>
        <p>Sponsors receive public credit if they choose it and the quarterly reports.
        A sponsorship is not an investment and carries no financial return.</p>
        <div class="actions"><a class="button button--primary" href="sponsorship.html">Read the Program 2027 prospectus</a>
          <a href="{esc(SPONSORSHIP_PDFS[1][0])}">Sponsorship agreement (PDF)</a></div></div>
    </div>
  </section>
  <section class="band collaboration" id="collaboration">
    <div class="shell editorial-split">
      <div><p class="eyebrow">For researchers and technical collaborators</p><h2>Bring a question.<br>Help check the work.</h2></div>
      <div><p>Questions about published results, assumptions, source code, and reproducibility are welcome.
        KeyAI is not recruiting a team or pilot participants.</p>
        <a class="button button--light" href="contact.html">Discuss the published work</a></div>
    </div>
  </section>
</main>
{site_footer(product)}"""


def editorial_page(product: dict, page: str, eyebrow: str, title: str, description: str, body: str) -> str:
    return f"""{page_head(title + " | KeyAI Research", description, page + ".html")}
<body data-page="{esc(page)}">
{site_header(product)}
<main id="main">
  <section class="editorial-mast"><div class="shell">
    <p class="eyebrow">{esc(eyebrow)}</p><h1>{esc(title)}</h1><p>{esc(description)}</p>
  </div></section>
{body.strip()}
</main>
{site_footer(product)}"""


def build_research(product: dict, decisions: dict, verified_index: dict) -> str:
    return editorial_page(product, "research", "Research archive", "Published research.",
        "Published work in formal mathematics, cryptographic research, and research infrastructure, with the evidence available for review.", f"""
  <section class="band band--white" id="cryptography"><div class="shell editorial-split">
    <div><p class="eyebrow">01 / Cryptographic research</p><h2>Elliptic curves and the discrete logarithm.</h2></div>
    <div class="editorial-copy"><p>Our reference problem is recovering the discrete logarithm in the prime-order secp256k1 group.
      Work includes curve arithmetic, torsion structure, polynomial relations, generic-model bounds, and the applicability of proposed routes.</p>
      <p>The public route map retains {len(decisions['routes'])} routes, including their evidence, assumptions, and reasons to stop or reopen them.
      The current decision records {len(decisions['route_selection'].get('promoted_route_ids', []))} promoted attack routes.</p>
      <p class="scope-note">No efficient unknown-target secp256k1 solver or validated subgeneric route is claimed.
      A scoped algebraic result does not establish a practical attack.</p>
      <div class="actions"><a class="button" href="explore.html">Explore the ECDLP route map</a>
        <a href="ecdlp-explainer.html">Open the interactive explainer</a>
        <a href="research-scope.html">Read the research scope</a></div></div>
  </div></section>
  <section class="band" id="mathematics"><div class="shell editorial-split">
    <div><p class="eyebrow">02 / Formal mathematics</p><h2>Reusable foundations, with explicit assumptions.</h2></div>
    <div class="editorial-copy"><p>The Lean libraries contain elliptic-curve formalizations alongside a separate body of complex analysis
      and elementary number theory. Source-linked ledger entries disclose declarations and proof trust.</p>
      <p>Exploratory Riemann Hypothesis work currently provides definitions, reformulations, and symmetry infrastructure.
      It claims no proof candidate and no progress on RH itself.</p>
      <a href="results.html">Read the formal results →</a></div>
  </div></section>
  <section class="band band--white" id="infrastructure"><div class="shell editorial-split">
    <div><p class="eyebrow">03 / Research infrastructure</p><h2>Make the next step traceable.</h2></div>
    <div class="editorial-copy"><p>Research OS records how a question becomes a proposal, a checked attempt, a retained outcome, and a next decision.
      The current repository is its public reference deployment.</p>
      <p>External product validation remains open. No external pilot is being recruited.</p>
      <a href="research-os.html">See how Research OS works →</a></div>
  </div></section>
  <section class="band"><div class="shell"><div class="section-heading"><p class="eyebrow">Inspect the work</p><h2>Start with a checked statement.</h2></div>
    {featured_results(product, verified_index)}</div></section>""")


def build_about(product: dict) -> str:
    profile = product["research_program"]
    return editorial_page(product, "about", "About KeyAI", "An independent research initiative.",
        "KeyAI Research publishes work in cryptography and formal mathematics. Published proofs, source code, and research records remain available for review and reproducibility.", f"""
  <section class="band band--white"><div class="shell editorial-split">
    <div><p class="eyebrow">Research record</p><h2>Who is behind the work.</h2></div>
    <div class="editorial-copy"><dl class="profile-list">
      <div><dt>Research initiative</dt><dd>{esc(profile['name'])}</dd></div>
      <div><dt>Founder and project lead</dt><dd>{esc(profile['founder'])}</dd></div>
      <div><dt>Official website</dt><dd><a href="{esc(site_origin())}">{esc(site_origin())}</a></dd></div>
      <div><dt>Public technical repository</dt><dd><a href="{esc(product['repository_url'])}">KeyAIGit research repository</a></dd></div>
      <div><dt>Official contact</dt><dd><a href="mailto:{esc(profile['contact_email'])}">{esc(profile['contact_email'])}</a></dd></div>
      <div><dt>Public project profile</dt><dd><a href="https://github.com/KeyAIGit">KeyAIGit on GitHub</a></dd></div>
    </dl><p>Human maintainers are responsible for project decisions and published claims. AI systems assist with research and implementation;
      evidence comes from the disclosed proof or validation path.</p></div>
  </div></section>
  <section class="band"><div class="shell editorial-split">
    <div><p class="eyebrow">Purpose of the published work</p><h2>Research should be possible to inspect and continue.</h2></div>
    <div class="editorial-copy"><p>We are interested in the gap between a plausible argument and a result another person can check.
      Our work combines formal proofs, bounded experiments, and records of the assumptions and unsuccessful approaches that shaped a decision.</p>
      <p>Research OS is the reference verification workspace produced through that work. External usability and demand
      were not established. No wallet or private-key recovery services are offered.</p>
      <div class="actions"><a class="button" href="research.html">Explore the work</a><a href="governance.html">Research governance</a></div></div>
  </div></section>
  <section class="band band--white"><div class="shell editorial-split">
    <div><p class="eyebrow">Contact and collaboration</p><h2>A public place to start.</h2></div>
    <div class="editorial-copy"><p>For a research question, a reproducibility issue, or an introduction, email <a href="mailto:{esc(profile['contact_email'])}">{esc(profile['contact_email'])}</a> or contact the project on GitHub.
      Share a short, non-sensitive description and the relevant public source.</p>
      <p>For sensitive findings, email a non-sensitive summary first so the maintainer can agree on a suitable reporting channel.</p>
      <a class="button button--primary" href="contact.html">Discuss the published work</a> · <a href="pilot.html">Review and pilot archive</a></div>
  </div></section>""")


def build_governance(product: dict) -> str:
    return editorial_page(product, "governance", "Research governance", "How we scope, check, and share the work.",
        "A guide to the research boundaries and source policies, with links to the underlying records.", f"""
  <section class="band band--white"><div class="shell policy-layout">
    <nav class="policy-nav" aria-label="On this page"><a href="#scope">Research scope</a><a href="#verification">Verification</a>
      <a href="#publication">Publication and licensing</a><a href="#sensitive">Sensitive information</a><a href="#accountability">Accountability</a></nav>
    <div class="policy-copy">
      <section id="scope"><p class="eyebrow">01 / Scope</p><h2>Research with a declared boundary.</h2>
        <p>The published KeyAI record covers controlled cryptographic and formal-methods research, including secp256k1 ECDLP and the applicability of candidate research routes.
        An idea, a formal lemma, a bounded experiment, and an authorized target evaluation are distinct stages.</p>
        <p>Project experiments require the scope, inputs, budget, validation method, and authorization recorded in the decision contract.
        A completed run does not authorize another run or promote an attack route.</p>
        <p>The historical external-pilot protocol limits inputs to synthetic instances, published challenges, or owned and explicitly authorized instances that do not protect live funds,
        accounts, or third-party assets. Pilot intake is closed; no key-recovery service is offered.</p>
        <p><a href="research-scope.html">Research methods, authorized inputs, and exclusions</a></p>
        <p><a href="{esc(repo_url(product, 'repo/ECDLP_DECISION_SUBSTRATE.json'))}">Research decision contract</a> ·
        <a href="{esc(repo_url(product, 'repo/PILOT_PROTOCOL.json'))}">Pilot scope</a></p></section>
      <section id="verification"><p class="eyebrow">02 / Evidence</p><h2>State exactly what the checker accepted.</h2>
        <p>Formal results are linked to Lean declarations and their stated assumptions. Trust labels disclose the checker path, including compiler trust where applicable.
        A checked statement does not automatically establish that a model captures a real-world system.</p>
        <p>Empirical observations and independently replayed runs retain their instance and budget limits. Scoped negatives do not rule out every wider approach.
        ECDLP and ResearchOS results remain in separate canonical ledgers.</p>
        <p><a href="results.html#evidence-guide-title">Evidence and trust labels</a> · <a href="{esc(repo_url(product, 'TRUST_REPORT.md'))}">Trust report</a></p></section>
      <section id="publication"><p class="eyebrow">03 / Publication</p><h2>Open work, with its provenance intact.</h2>
        <p>Original project contributions use Apache-2.0 under the repository's licensing policy. Existing contributor rights, attribution,
        third-party licenses, and notices are preserved. Citing a paper does not license the paper.</p>
        <p>Before publication, each artifact must respect its applicable rights and obligations,
        including third-party material, confidential information, and any applicable provider or program terms.</p>
        <p>These project research controls do not add a research-only or noncommercial restriction to Apache-2.0.</p>
        <p><a href="{esc(repo_url(product, 'LICENSING.md'))}">Licensing policy</a> ·
          <a href="{esc(repo_url(product, 'THIRD_PARTY_NOTICES.md'))}">Third-party notices</a></p></section>
      <section id="sensitive"><p class="eyebrow">04 / Information handling</p><h2>Keep sensitive material out of public intake.</h2>
        <p>Do not submit private keys, seed phrases, API credentials, personal records, or confidential datasets to public issues.
        Use public or sanitized examples when discussing a research workflow.</p>
        <p>For a sensitive security or integrity finding, email <a href="mailto:{esc(product['research_program']['contact_email'])}">{esc(product['research_program']['contact_email'])}</a>
        with a non-sensitive summary first, or use GitHub private reporting when enabled. The project does not promise a response deadline.</p>
        <p><a href="security.html">Security and responsible disclosure</a> · <a href="pilot.html#safety">Pilot information boundary</a></p></section>
      <section id="accountability"><p class="eyebrow">05 / Accountability</p><h2>Project decisions remain reviewable.</h2>
        <p>Maintainers own decisions to accept results, authorize experiments, and change public claims. Proposed changes are reviewed through the repository;
        generated pages follow canonical state and checked-in sources.</p>
        <p>This page preserves the research workflow and its controls for reference. It is not a certification, external audit, or claim of approval by an AI provider or access program.</p>
        <p><a href="about.html">People and organization</a> · <a href="{esc(repo_url(product, 'CONTRIBUTING.md'))}">Contribution guide</a></p></section>
    </div>
  </div></section>""")



def build_research_scope(product: dict) -> str:
    return editorial_page(product, "research-scope", "Research scope", "Controlled research. Explicit authorization.",
        "The documented research methods, authorized instance boundaries, and limits of the published claims.", f"""
  <section class="band band--white"><div class="shell policy-layout">
    <nav class="policy-nav" aria-label="On this page"><a href="#methods">Methods</a><a href="#authorized">Authorized instances</a>
      <a href="#excluded">Exclusions</a><a href="#evidence">Evidence</a></nav>
    <div class="policy-copy">
      <section id="methods"><h2>Cryptography and formal methods.</h2>
        <p>The published KeyAI Research record covers cryptography and formal methods,
        AI-assisted research verification, Lean formalization, and Research OS infrastructure.</p>
        <p>The documented secp256k1/ECDLP research scope includes algebraic methods, generic and subgeneric algorithm analysis,
        Hidden Number Problem research, lattice methods, partial-information and side-channel models,
        ML-assisted leakage analysis, bounded experimental cryptanalysis, and formal verification.</p>
        <p>This describes a research scope. It does not assert that every method is active or successful,
        or authorize an experiment outside its recorded project decision.</p></section>
      <section id="authorized"><h2>Only controlled, authorized instances.</h2>
        <p>The recorded experiment rules permit only synthetic or generated keys and instances, published public research challenges,
        systems and data owned by the organization, or explicitly authorized research targets.</p>
        <p>Each experiment must record its scope, inputs, authorization, budget, and validation method.
        Public availability alone is not permission to access a system or use someone else's keys or data.</p>
        <p>The <a href="pilot.html#safety">historical external-pilot protocol</a> has a stricter boundary: its instances must not protect live funds,
        accounts, or third-party assets. Existing project gates continue to apply.</p></section>
      <section id="excluded"><h2>Excluded activities.</h2>
        <ul><li>Unauthorized third-party systems.</li><li>Third-party wallet or private-key recovery.</li>
          <li>Live-funds targets without explicit authorization.</li><li>Credential theft.</li>
          <li>Accessing accounts or data without authorization.</li></ul>
        <p>KeyAI does not offer third-party cryptocurrency key recovery. This research scope does not imply access to live funds.</p></section>
      <section id="evidence"><h2>Claims follow the evidence.</h2>
        <p>No break of secp256k1 or solution to ECDLP is claimed. Formal statements, bounded observations, and open proposals
        retain their assumptions, proof trust, instance limits, and unresolved obligations.</p>
        <p><a href="governance.html">Research governance</a> · <a href="results.html">Results and proof scope</a> ·
          <a href="dashboard.html">Technical workspace</a> · <a href="{esc(repo_url(product, 'repo/ECDLP_DECISION_SUBSTRATE.json'))}">Decision contract</a></p></section>
    </div>
  </div></section>""")


def build_contact(product: dict) -> str:
    repository = product["repository_url"].rstrip("/")
    return editorial_page(product, "contact", "Contact", "Discuss the published work.",
        "Contact KeyAI Research about published results, source code, or reproducibility through its official email or public repository.", f"""
  <section class="band band--white"><div class="shell editorial-split">
    <div><h2>Project contact.</h2></div><div class="editorial-copy">
      <p>Official contact: <a href="mailto:{esc(product['research_program']['contact_email'])}">{esc(product['research_program']['contact_email'])}</a>.</p>
      <p>For organization questions, research inquiries, or non-sensitive corrections, email the project or use
      <a href="{esc(repository + '/issues')}">the KeyAIGit repository issues</a>. A GitHub account is needed to submit an issue.</p>
      <p>Include a short description and a relevant public link. Issues are public: do not include private keys,
      seed phrases, credentials, private personal information, or confidential data.</p>
      <p>For sensitive matters, email a non-sensitive summary first to arrange an appropriate private channel.
      See <a href="security.html">security and responsible disclosure</a>.</p>
      <div class="actions"><a class="button button--primary" href="mailto:{esc(product['research_program']['contact_email'])}">Email KeyAI Research</a>
        <a href="{esc(repository + '/issues')}">Public GitHub issues</a>
        <a href="pilot.html">Review and pilot archive</a></div></div>
  </div></section>
  <section class="band"><div class="shell editorial-split"><div><h2>Research authorship.</h2></div>
    <div class="editorial-copy"><p>Founder and Project Lead: Bekzad Dzhanpolatov. For website operator information, see <a href="terms.html">Site use</a> and <a href="privacy.html">Privacy</a>.</p>
      <p><a href="about.html">About KeyAI Research</a> · <a href="{esc(site_origin())}">Official website</a> ·
      <a href="https://github.com/KeyAIGit">KeyAIGit public profile</a></p></div></div></section>""")


# Research sponsorship (Program 2027). These are fixed program terms, not repository counts.
# The prospectus and agreement PDFs in assets/ are built from docs/sponsorship/ and must carry
# the same figures; validate_sponsorship_terms() and the site tests keep this block internally
# consistent.
SPONSORSHIP_TOTAL = 100_000
SPONSORSHIP_PDFS = (
    ("assets/keyai-research-program-2027-prospectus.pdf", "Program 2027 prospectus"),
    ("assets/keyai-research-sponsorship-agreement.pdf", "Research Sponsorship Agreement, Form 1.1"),
)
# (line, label, amount, ((item, amount or None), ...))
SPONSORSHIP_BUDGET = (
    ("A", "Owned compute server (one-time)", 52_500, (
        ("2× NVIDIA RTX PRO 6000 Blackwell Max-Q, 192 GB GDDR7 in total", 31_000),
        ("4U platform: AMD EPYC 64-core, 512 GB DDR5 ECC, 2×4 TB NVMe, 10 GbE, IPMI", 16_000),
        ("California sales tax, rackmount rails, insured freight", 5_500),
    )),
    ("B", "Model access and burst compute (12 months)", 25_000, (
        ("Frontier-model APIs for proof strategy and hypothesis review (drafts, never evidence)", 15_000),
        ("On-demand cloud GPU bursts for fine-tuning and large sweeps", 10_000),
    )),
    ("C", "Colocation, Fremont, CA (12 months)", 8_500, (
        ("Cabinet with power and a 1 Gbps uplink, about $600 per month", 7_200),
        ("Setup, cross-connects, remote hands", 1_300),
    )),
    ("D", "Backups and maintenance (12 months)", 5_000, (
        ("Off-site encrypted backups, dataset storage, automated test pipelines", 2_000),
        ("Spares, replacement drives, optics, minor upgrades", 3_000),
    )),
    ("E", "Contingency reserve", 9_000, (
        ("Covers tax, price and rate changes. Anything unspent carries into a continuation of the program.", None),
    )),
)
# (name, cumulative amount, increment over the previous step or None, title, text)
SPONSORSHIP_STEPS = (
    ("Step 1", 25_000, None, "Proof pipeline on rented compute",
     "Line B. Model APIs and cloud GPU bursts. No hardware is bought. Quarterly reporting starts."),
    ("Step 2", 91_000, 66_000, "Own compute",
     "Lines A, C and D: server, colocation and backups. Local provers and Lean builds run around "
     "the clock at near-zero marginal token cost."),
    ("Step 3", 100_000, 9_000, "Full program",
     "Line E. A contingency reserve for tax, price and rate changes."),
)


def money(value: int) -> str:
    return f"${value:,}"


def validate_sponsorship_terms() -> None:
    """Fail the build if the published budget, items and funding steps disagree."""
    lines = {code: amount for code, _label, amount, _items in SPONSORSHIP_BUDGET}
    if sum(lines.values()) != SPONSORSHIP_TOTAL:
        raise ValueError("sponsorship budget lines must sum to the program total")
    for code, _label, amount, items in SPONSORSHIP_BUDGET:
        priced = [value for _text, value in items if value is not None]
        if priced and sum(priced) != amount:
            raise ValueError(f"sponsorship line {code}: items must sum to the line amount")
    step_one = lines["B"]
    step_two = step_one + lines["A"] + lines["C"] + lines["D"]
    step_three = step_two + lines["E"]
    if tuple(step[1] for step in SPONSORSHIP_STEPS) != (step_one, step_two, step_three):
        raise ValueError("sponsorship funding steps must follow the budget lines")
    previous = 0
    for name, cumulative, increment, _title, _text in SPONSORSHIP_STEPS:
        if increment is not None and increment != cumulative - previous:
            raise ValueError(f"sponsorship {name}: increment must equal the step difference")
        previous = cumulative


def sponsorship_budget_rows() -> str:
    rows = []
    for code, label, amount, items in SPONSORSHIP_BUDGET:
        detail = "".join(
            f"<small>{esc(text)}" + (f" · {money(value)}" if value is not None else "") + "</small>"
            for text, value in items
        )
        rows.append(
            f'<tr><th scope="row">{esc(code)}</th><td><strong>{esc(label)}</strong>{detail}</td>'
            f'<td class="num">{money(amount)}</td>'
            f'<td class="num">{amount * 100 / SPONSORSHIP_TOTAL:.1f}%</td></tr>'
        )
    return "\n          ".join(rows)


def sponsorship_step_cards() -> str:
    cards = []
    for name, cumulative, increment, title, text in SPONSORSHIP_STEPS:
        added = (
            f" <small>total · adds {money(increment)}</small>" if increment is not None
            else " <small>total</small>"
        )
        cards.append(
            f'<article class="research-card"><p class="eyebrow">{esc(name)}</p>'
            f'<p class="sponsor-figure">{money(cumulative)}{added}</p>'
            f"<h3>{esc(title)}</h3><p>{esc(text)}</p></article>"
        )
    return "\n        ".join(cards)


def build_sponsorship(product: dict, stats: dict) -> str:
    validate_sponsorship_terms()
    profile = product["research_program"]
    email = profile["contact_email"]
    mailto = f"mailto:{email}?subject=" + quote("Research sponsorship, Program 2027")
    prospectus, agreement = (path for path, _label in SPONSORSHIP_PDFS)
    recipient = f"{profile['organization']} ({profile['jurisdiction']}), doing business as {profile['name']}"
    return editorial_page(product, "sponsorship", "Research sponsorship · Program 2027",
        "Sponsor a year of checkable research.",
        f"{profile['name']} is seeking {money(SPONSORSHIP_TOTAL)} in research sponsorship to run its machine-checked "
        "mathematics program full-time for twelve months. Every result, and every failure, is published.", f"""
  <section class="research-snapshot" aria-label="Current research record">
    <div class="shell research-snapshot__inner">
      <div><strong data-metric="ledger-rows">{stats['ledger_rows']}</strong><span>ECDLP ledger rows</span></div>
      <div><strong data-metric="distinct-results">~{stats['distinct_results']}</strong><span>Distinct ECDLP results</span></div>
      <div><strong>{stats['sorry_count']} / {stats['custom_axioms']}</strong><span>sorry / custom axioms in the built library</span></div>
      <p>Counts follow the canonical status file. Anyone can rebuild the library and re-check every figure.<br><a href="results.html#evidence-guide-title">How to read the evidence</a></p>
    </div>
  </section>
  <section class="band band--white" id="program" aria-labelledby="program-title">
    <div class="shell editorial-split">
      <div><p class="eyebrow">01 / The program</p><h2 id="program-title">Twelve months.<br>Five commitments.</h2></div>
      <div class="editorial-copy">
        <p>{esc(profile['name'])} publishes machine-checked mathematics in elliptic-curve cryptography. Program 2027 would fund twelve months
          of full-time work on dedicated compute. AI models draft; the Lean 4 kernel decides.</p>
        <ol class="sponsor-commitments">
          <li><strong>Four quarterly public reports,</strong> each within 30 days of quarter-end: money received and spent by budget line,
            what the kernel accepted, what failed or was stopped, and the next decision.</li>
          <li><strong>Kernel-checked or not at all.</strong> A result enters the public ledger only after the Lean kernel accepts it in continuous
            integration. The no-<code>sorry</code> and no-custom-axiom gates stay green at every quarter-end.</li>
          <li><strong>Every outcome retained.</strong> Bounded experiments and negative results are published with their scope, validator and budget.
            Nothing is removed to look better.</li>
          <li><strong>Reproducible by anyone.</strong> The verified library is rebuilt from a clean checkout each quarter, and the log is published
            with compute logs and costs.</li>
          <li><strong>Open by default.</strong> Original work stays Apache-2.0 in the public repository.</li>
        </ol>
        <p class="scope-note">Research routes are chosen only by dated decisions recorded in the public repository. Funding pre-authorizes no
          experiment and sets no outcome. No secp256k1 break or ECDLP solution is claimed or promised, and a funded year may end in negative results.
          Kernel acceptance shows that a statement follows from its assumptions; it does not show that a model captures a real system or that an attack works.</p>
        <p class="scope-note">The program offers no wallet or private-key recovery and does not touch third-party keys, accounts, funds or systems.
          Without sponsorship, {esc(profile['name'])} continues as it is today: an independent initiative whose repository is updated occasionally.
          The program year starts when Step 1 is funded.</p>
      </div>
    </div>
  </section>
  <section class="band" id="budget" aria-labelledby="budget-title">
    <div class="shell">
      <div class="section-heading"><p class="eyebrow">02 / Budget and funding steps</p><h2 id="budget-title">Where every dollar goes.</h2>
        <p>{money(SPONSORSHIP_TOTAL)} over twelve months. The lines match Exhibit A of the Research Sponsorship Agreement.</p></div>
      <div class="table-wrap" tabindex="0" role="region" aria-label="Program 2027 budget table"><table class="data-table data-table--budget">
        <caption class="sr-only">Program 2027 twelve-month budget by line, with each amount and its share of the total</caption>
        <thead><tr><th scope="col">Line</th><th scope="col">What it pays for</th><th scope="col" class="num">Amount</th><th scope="col" class="num">Share</th></tr></thead>
        <tbody>
          {sponsorship_budget_rows()}
        </tbody>
        <tfoot><tr><th scope="row" colspan="2">Total twelve-month program budget</th><td class="num">{money(SPONSORSHIP_TOTAL)}</td><td class="num">100.0%</td></tr></tfoot>
      </table></div>
      <ul class="budget-notes">
        <li><strong>Line A.</strong> Sales tax is estimated at the Fremont rate of 10.25–10.75% on $47,000 of hardware ($4,818–$5,053); the rest covers rails and freight.</li>
        <li><strong>Line C.</strong> About $600 per month is the published retail rate; the power allocation is confirmed in writing before hardware is ordered.</li>
      </ul>
      <h3 class="sponsor-subhead" id="funding-steps">Funding steps</h3>
      <div class="research-grid">
        {sponsorship_step_cards()}
      </div>
      <p class="sponsor-rule"><strong>Hardware is ordered only after Step 2 is funded.</strong> Funds above Step 1 and below Step 2 stay unspent
        in the program account until Step 2 is reached.</p>
      <div class="research-grid research-grid--two">
        <article class="research-card"><h3>Two-tier operating model</h3>
          <p>The owned server runs around the clock for open-weight Lean provers, Lean 4 builds, and algebraic and lattice workloads on synthetic
            and published instances, at near-zero marginal token cost. Frontier APIs are the strategic reviewer; cloud clusters absorb training spikes.</p></article>
        <article class="research-card"><h3>Why colocation, not a home rack</h3>
          <p>A Fremont cabinet gives industrial cooling, redundant power, 24/7 badge access and remote management (IPMI/BMC). A home 120&nbsp;V / 15&nbsp;A
            circuit allows only 1,440&nbsp;W continuous, and at roughly $0.37–$0.55 per kWh a 1.2–1.5&nbsp;kW load costs about $320–$600 a month
            in electricity alone, before cooling.</p></article>
      </div>
    </div>
  </section>
  <section class="band band--white" id="terms" aria-labelledby="terms-title">
    <div class="shell">
      <div class="section-heading"><p class="eyebrow">03 / Sponsorship terms</p><h2 id="terms-title">What sponsors receive. And what they do not.</h2>
        <p>A research sponsorship is not an investment and not a charitable gift. There is no financial bonus for early or larger sponsors.</p></div>
      <div class="research-grid research-grid--two">
        <article class="research-card sponsor-yes"><h3>Sponsors receive</h3><ul>
          <li>Named credit on the program page and in each quarterly report, if they choose it.</li>
          <li>The quarterly report: receipts, spending by line, results and failures.</li>
          <li>Written answers to reasonable technical questions about the published work.</li>
          <li>A countersigned copy of the agreement as confirmation of payment.</li></ul></article>
        <article class="research-card sponsor-no"><h3>Sponsors do not receive</h3><ul>
          <li>Equity, ownership, a debt claim, or a share of profit or revenue.</li>
          <li>Tokens, airdrops or any other digital asset.</li>
          <li>Discounts, priority or exclusive access, or early access to results.</li>
          <li>Licence or intellectual-property rights beyond the public open-source licences.</li>
          <li>Control over direction, results or publication; board or advisory seats.</li></ul></article>
      </div>
      <h3 class="sponsor-subhead" id="terms-in-brief">The terms in brief</h3>
      <dl class="profile-list sponsor-terms">
        <div><dt>Nature</dt><dd>A sponsorship paid to {esc(profile['organization'])} for the program. Not a loan, a purchase of securities or digital assets, or a charitable
          contribution. {esc(profile['organization'])} is not tax-exempt and promises no deduction.</dd></div>
        <div><dt>Use of funds</dt><dd>Only the budget above, in step order, from an account or wallet used only for the program.
          Up to 15% of a line may move to another line. Every change is reported. Funds unspent at the end of the year carry into a continuation of the program.</dd></div>
        <div><dt>Reporting</dt><dd>Public reports within 30 days of each quarter-end and within 60 days of the end of the program year.
          Sponsors are named only with their written consent.</dd></div>
        <div><dt>Payment</dt><dd>One payment of the full amount, in USDC on the Solana network. The sponsor pays first, then signs and emails the agreement;
          {esc(profile['organization'])} countersigns and returns it.</dd></div>
        <div><dt>Independence</dt><dd>{esc(profile['organization'])} alone decides research direction, methods, results and publication.
          Credit is not endorsement. No result, schedule or discovery is guaranteed.</dd></div>
        <div><dt>Compliance</dt><dd>Sanctions and source-of-funds screening applies to every sponsor.
          A payment that does not pass it does not take effect as a sponsorship.</dd></div>
      </dl>
    </div>
  </section>
  <section class="band" id="how-to-sponsor" aria-labelledby="how-title">
    <div class="shell">
      <div class="section-heading"><p class="eyebrow">04 / How to sponsor</p><h2 id="how-title">Five steps. One payment.</h2></div>
      <ol class="sponsor-steps">
        <li><strong>Write to us</strong><p>Email <a href="{esc(mailto)}">{esc(email)}</a> with your name or organization and the amount you have in mind.</p></li>
        <li><strong>Get the agreement</strong><p>We email you the <a href="{esc(agreement)}">Research Sponsorship Agreement</a>. The payment address is printed in it.</p></li>
        <li><strong>Pay once</strong><p>Send the full amount in one USDC transfer on the Solana network to that address.</p></li>
        <li><strong>Sign and send</strong><p>Sign the agreement and email it back with the transaction signature.</p></li>
        <li><strong>Countersigned copy</strong><p>We countersign and return it. Credit and quarterly reports follow.</p></li>
      </ol>
      <div class="sponsor-callout" role="note"><p><strong>Never send funds to an address you found elsewhere.</strong>
        {esc(profile['name'])} does not publish a payment address on its website, social media or messaging apps. The only valid address is the one
        printed in the agreement that {esc(profile['organization'])} emails to you from <a href="{esc(mailto)}">{esc(email)}</a>.
        If in doubt, confirm it with us through a second channel before you send.</p></div>
      <div class="actions sponsor-actions"><a class="button button--primary" href="{esc(mailto)}">Email about sponsoring</a>
        <a class="button" href="{esc(agreement)}">Read the agreement (PDF)</a></div>
    </div>
  </section>
  <section class="band band--white" id="documents" aria-labelledby="documents-title">
    <div class="shell">
      <div class="section-heading"><p class="eyebrow">05 / Documents and recipient</p><h2 id="documents-title">Read it before you write.</h2></div>
      <div class="research-grid research-grid--two">
        <article class="research-card"><p class="eyebrow">PDF · 3 pages</p><h3>{esc(SPONSORSHIP_PDFS[0][1])}</h3>
          <p>The program, the budget and the terms on three pages.</p>
          <div class="card-links"><a href="{esc(prospectus)}">Download the prospectus</a></div></article>
        <article class="research-card"><p class="eyebrow">PDF · 2 pages</p><h3>{esc(SPONSORSHIP_PDFS[1][1])}</h3>
          <p>Sponsor details, the payment box, the terms, Exhibit A with the budget, and signature blocks.</p>
          <div class="card-links"><a href="{esc(agreement)}">Download the agreement</a></div></article>
      </div>
      <h3 class="sponsor-subhead" id="recipient">Who receives the funds</h3>
      <dl class="profile-list sponsor-terms">
        <div><dt>Recipient</dt><dd>{esc(recipient)}</dd></div>
        <div><dt>Project lead</dt><dd>{esc(profile['founder'])}</dd></div>
        <div><dt>Public record</dt><dd><a href="{esc(product['repository_url'])}">KeyAIGit research repository</a></dd></div>
        <div><dt>Contact</dt><dd><a href="{esc(mailto)}">{esc(email)}</a></dd></div>
      </dl>
      <p class="sponsor-fineprint">This page describes a research sponsorship program. It is not an offer or solicitation to buy securities or
        digital assets, a charitable solicitation, or legal, tax or financial advice. Research can fail and no result can be guaranteed. Budget
        figures are estimates from published 2026 prices; actual spending is reported against them each quarter.</p>
    </div>
  </section>""")


def build_explainer(product: dict) -> str:
    app = EXPLAINER_APP_PATH
    return editorial_page(product, "ecdlp-explainer", "Interactive explainer", "secp256k1 in miniature.",
        "An interactive explainer of the elliptic-curve group law, scalar multiplication, where each bit of the key goes, the discrete-logarithm problem and the j = 0 endomorphism on small, fully enumerable copies of the secp256k1 curve. Educational toy curves only.", f"""
  <section class="band band--white" id="explainer"><div class="shell">
    <div class="section-heading section-heading--wide"><p class="eyebrow">Toy curves y² = x³ + 7 over F<sub>p</sub>, p ≤ 1200</p>
      <h2 id="explainer-title">Every point drawn, every logarithm known.</h2>
      <p>Drag the points, step through the constructions, switch between the lattice, the torus and the logarithm circle.
        The interface is in English with a Russian toggle. <a href="{esc(app)}">Open the explainer full screen</a>.</p></div>
    <iframe class="explainer-frame" src="{esc(app)}" title="Interactive ECDLP explainer" loading="lazy" allow="fullscreen"></iframe>
    <p class="section-tail"><a href="{esc(app)}">Full-screen version →</a></p>
  </div></section>
  <section class="band" id="what-it-shows"><div class="shell editorial-split">
    <div><p class="eyebrow">What it shows</p><h2>The same formulas as the real curve.</h2></div>
    <div class="editorial-copy">
      <p><strong>P + Q.</strong> The chord-and-tangent law over a finite field: the slope λ, the third intersection and the reflection y ↦ p − y, with division replaced by a modular inverse. The plane modulo p is also shown as a torus, on which the line is a genuine line wound λ times.</p>
      <p><strong>k·G.</strong> Double-and-add read off the binary digits of k, with the operation count, so that the cost for a 256-bit scalar can be read from the toy.</p>
      <p><strong>Bits of k.</strong> Where each bit of the key goes: the doubling tower 2<sup>i</sup>·G, the sum over the 1-bits, what happens to Q when one bit is flipped, and the inverse — peeling the bits off Q by parity, subtraction and halving — which makes the equivalence between the last bit of the logarithm and the whole logarithm visible step by step.</p>
      <p><strong>ECDLP.</strong> Baby-step giant-step on a hidden k, animated on the point cloud and on the circle of logarithms; the cost scaling to ≈ 2¹²⁸ steps for secp256k1 is stated next to the result.</p>
      <p><strong>φ: β, λ.</strong> The endomorphism (x, y) ↦ (βx, y) of the j = 0 family, equal to multiplication by λ, together with a BigInt check of the real secp256k1 constants β and λ.</p>
      <p>Presets include curves that behave like secp256k1 (prime order, p ≡ 1 mod 3) and deliberately weak relatives: anomalous curves (#E = p) and supersingular ones with embedding degree 2.</p>
    </div>
  </div></section>
  <section class="band band--white" id="boundary"><div class="shell editorial-split">
    <div><p class="eyebrow">What it is not</p><h2>A teaching aid, not evidence.</h2></div>
    <div class="editorial-copy">
      <p>Every logarithm on these pages is computed by exhaustion, which is possible only because the groups have at most a few thousand elements. Nothing shown here is an attack on secp256k1, and no observation on a toy curve transfers to the full-size curve.</p>
      <p class="scope-note">The repository does not solve ECDLP. No efficient unknown-target secp256k1 solver is claimed. The verified results and their scope are documented on the <a href="results.html">results</a> and <a href="research-scope.html">research scope</a> pages.</p>
      <p>The explainer is a single self-contained HTML file (three.js is embedded) and runs offline. Its sources and build script are published in the repository under <a href="{esc(repo_url(product, "assets/explainer/src/README.md"))}">assets/explainer/src</a>.</p>
    </div>
  </div></section>""")


def build_privacy(product: dict) -> str:
    return editorial_page(product, "privacy", "Privacy", "Privacy on this website.",
        "How the current public website and its contact paths handle information.", """
  <section class="band band--white"><div class="shell policy-copy editorial-copy">
    <h2>Website and hosting.</h2>
    <p>RFID INC operates this website for KeyAI Research, an independent research initiative. The site is hosted on GitHub Pages.
    The current site has no sign-in, payment, or on-site submission form. Its search and filters run in your browser.</p>
    <p>The current generated research pages do not set analytics cookies or load third-party analytics. GitHub, as the hosting provider,
    may process technical information such as IP addresses and request logs to deliver and protect its services.
    See <a href="https://docs.github.com/en/site-policy/privacy-policies/github-general-privacy-statement">GitHub's privacy statement</a>
    for its practices and retention information. Some automatically rendered repository documents load third-party assets,
    whose providers may receive technical request information.</p>
    <h2>Contact and public contributions.</h2>
    <p>Email contact opens your email application. GitHub contact links take you to GitHub, where its terms and privacy practices apply. Information you submit in a public issue,
    discussion, or contribution is visible to others and may remain in repository history. Share only what you intend to make public.</p>
    <p>Maintainers can use the email, message, or contribution you provide to respond to your request or review your contribution.
    Do not submit credentials, private keys, personal records, or confidential research data in public.</p>
    <h2>Questions and corrections.</h2>
    <p>Use the <a href="contact.html">project contact path</a> for privacy questions or a request concerning information you shared.
    If the matter is sensitive, request a private channel before providing details. Information on third-party services is subject
    to their own controls; removing a repository entry may not remove copies or history.</p>
    <p>This notice describes the current public site. It should be updated when its functionality or information practices change.</p>
  </div></section>""")


def build_terms(product: dict) -> str:
    return editorial_page(product, "terms", "Terms and site use", "Using the research website.",
        "A concise guide to the purpose of the site, its research boundaries, and reuse of its materials.", f"""
  <section class="band band--white"><div class="shell policy-copy editorial-copy">
    <h2>Purpose and scope.</h2>
    <p>RFID INC publishes this website for its independent research initiative, KeyAI Research. It preserves research,
    source-linked results, and a reference verification workspace. Research OS is a reference deployment;
    a hosted multi-project product is not yet available.</p>
    <p>Materials must be read with their assumptions, evidence, and limitations. The site does not claim that secp256k1
    or ECDLP has been broken, offer third-party wallet or key recovery, or provide a security assurance for a deployed system.</p>
    <h2>Responsible use.</h2>
    <p>Respect the <a href="research-scope.html">research scope</a> and obtain authorization before testing systems or data.
    Publishing research does not grant permission to access third-party systems, accounts, funds, or private information.</p>
    <h2>Licensing and contributions.</h2>
    <p>Reuse is governed by each material's applicable license. Original repository contributions use Apache-2.0;
    third-party materials retain their own terms. Citing a paper does not relicense it. This page does not replace or restrict those licenses.</p>
    <p><a href="{esc(repo_url(product, 'LICENSING.md'))}">Licensing policy</a> ·
    <a href="{esc(repo_url(product, 'THIRD_PARTY_NOTICES.md'))}">Third-party notices</a> ·
    <a href="{esc(repo_url(product, 'CONTRIBUTING.md'))}">Contribution guide</a></p>
    <h2>Questions or errors.</h2>
    <p>Use <a href="contact.html">Contact</a> for non-sensitive questions and <a href="security.html">Security reporting</a>
    for sensitive findings. External services linked here have their own terms and privacy practices.</p>
  </div></section>""")


def build_security(product: dict) -> str:
    repository = product["repository_url"].rstrip("/")
    return editorial_page(product, "security", "Security and responsible disclosure", "Report a concern with care.",
        "A reporting path for security, proof-integrity, and reproducibility concerns.", f"""
  <section class="band band--white"><div class="shell policy-copy editorial-copy">
    <h2>Sensitive findings.</h2>
    <p>Do not publish private keys, seed phrases, API credentials, personal records, or exploitable secret material in issues.
    Email <a href="mailto:{esc(product['research_program']['contact_email'])}">{esc(product['research_program']['contact_email'])}</a>
    with a non-sensitive summary first, so the maintainer can arrange an appropriate private channel.
    You may also use GitHub's private vulnerability reporting feature if it is enabled for the repository.</p>
    <p>This page does not claim that private vulnerability reporting is enabled or promise a response deadline or bounty.</p>
    <h2>Proof and reproducibility issues.</h2>
    <p>For non-sensitive issues, include the source commit, a minimal reproduction, the exact theorem and assumptions,
    toolchain, observed output, and expected behavior. Explain whether the concern affects scope, proof trust,
    a verifier, generated metadata, or automation.</p>
    <h2>Research boundaries.</h2>
    <p>The repository contains research software, not a production wallet, signing service, or audited cryptographic implementation.
    Formalized algebra at a stated scope is not a security proof for a deployed protocol.</p>
    <p>Reporting a concern does not authorize testing third-party systems or accessing data or funds.
    Follow the <a href="research-scope.html">controlled research scope</a>.</p>
    <p><a href="{esc(repo_url(product, 'SECURITY.md'))}">Repository security policy</a> ·
    <a href="governance.html">Research governance</a> · <a href="contact.html">Contact</a></p>
  </div></section>""")


def build_research_os(
    product: dict,
    pilot: dict,
    stats: dict,
    frontier: dict,
    decisions: dict,
    formal: dict,
    engine: dict,
    verified_index: dict,
) -> str:
    selection = decisions["route_selection"]
    promoted_routes = selection.get("promoted_route_ids", [])
    routes = decisions["routes"]
    current_stage = product["current_stage"]
    mvp = product["mvp"]
    verified_counts = verified_index["counts"]
    pilot_model = product["pilot"]
    route_counts = Counter(route["status"] for route in routes)
    completed_discovery = sum(
        record.get("disposition") in {"build", "change", "stop"}
        for record in primary_dispositions(pilot)
    )
    workflow_context = {
        "ingest": "Pinned question + sources",
        "structure": "Hypotheses + dependencies",
        "decide": "Prior evidence + barriers",
        "execute": "Bounded experiment / proof",
        "verify": "Verifier / scoped outcome",
        "retain": "Updated frontier + next hypothesis",
    }
    workflow_html = "".join(
        f"""<li class="research-loop__item">
  <details class="research-loop__step" data-loop-step {"open" if index == 1 else ""}>
    <summary>
      <span class="research-loop__index">{index:02d}</span>
      <span class="research-loop__label"><strong>{esc(step["label"])}</strong>
        <small>{esc(workflow_context[step["id"]])}</small></span>
    </summary>
    <div class="research-loop__detail"><p>{esc(step["outcome"])}</p></div>
  </details>
</li>"""
        for index, step in enumerate(product["workflow"], start=1)
    )
    memory_html = "".join(
        f"<li>{esc(item)}</li>" for item in product["product"]["system_of_record"]
    )
    failure_html = "".join(
        f"<li>{esc(item)}</li>" for item in product["problem"]["failure_modes"]
    )
    capability_copy = {
        "verified-ledger": "Exact declarations, source anchors, proof methods, and disclosed trust labels.",
        "decision-substrate": "Routes retain their scope, evidence, stop conditions, and reasons to reopen.",
        "candidate-contract": "Selected outputs bind pinned inputs to a separate validation path.",
        "research-memory": "Tasks, hypotheses, outcomes, provenance, and generated views persist across sessions.",
    }
    capabilities_html = "".join(
        f"""<article class="capability-card">
  <span class="capability-card__state">Available in the reference deployment</span>
  <h3>{esc(capability["label"])}</h3>
  <p>{esc(capability_copy[capability["id"]])}</p>
  {evidence_links(product, capability["evidence"], limit=1)}
</article>"""
        for capability in current_stage["capabilities_now"]
    )
    current_html = "".join(
        f"<li>{esc(item['label'])}</li>" for item in current_stage["capabilities_now"]
    )
    not_yet_html = "".join(f"<li>{esc(item)}</li>" for item in current_stage["not_yet"])
    metric_html = "".join(
        f"""<li><span>{esc(metric["id"])}</span><p>{esc(metric["target"])}</p></li>"""
        for metric in mvp["exit_metrics"]
    )
    proof_closed = sum(1 for node in formal["critical_nodes"] if node["status"] == "closed")
    description = (
        "KeyAI is a public reference deployment for long-running AI research, preserving "
        "hypotheses, evidence, bounded experiments, counterexamples, replay, and formal results."
    )
    return f"""{page_head("Research OS | KeyAI Research", description, "research-os.html")}
<body data-page="research-os">
{site_header(product)}
<main id="main">
  <section class="hero" aria-labelledby="hero-title">
    <div class="shell hero__inner">
      <div class="hero__copy">
        <p class="eyebrow">Research OS · Reference deployment</p>
        <h1 id="hero-title">Research that keeps its memory.</h1>
        <p class="hero__lede">A {esc(product["category"])}. Connect a question
          to its sources, proofs, experiments, and next decision, so another researcher can pick up where you left off.</p>
        <p class="section-note">This public reference deployment is retained for inspection. A self-serve or hosted multi-project product is not available.</p>
        <div class="actions">
          <a class="button button--primary" href="#research-system">Explore the Research System</a>
          <a class="button button--on-dark" href="results.html">View Verified Results</a>
        </div>
        <nav class="hero__links" aria-label="More ways to explore">
          <a href="#reference">See the ECDLP Reference Deployment</a>
          <a href="{esc(product['repository_url'])}">GitHub</a>
        </nav>
      </div>
      <aside class="hero-state" aria-labelledby="hero-state-title">
        <div class="hero-state__head">
          <span>What exists today</span>
          {status_badge("blue", current_stage["label"])}
        </div>
        <h2 id="hero-state-title">From one question to a retained outcome.</h2>
        <ol class="hero-state__list">
          <li><span>01</span><div><strong>One inspectable research state</strong>
            <small>Claims, evidence, tasks, decisions, outcomes, and provenance.</small></div></li>
          <li><span>02</span><div><strong>One difficult reference environment</strong>
            <small>secp256k1 ECDLP demonstrates the workflow; no break is claimed.</small></div></li>
          <li><span>03</span><div><strong>One evidence-gated next milestone</strong>
            <small>An external team must complete the loop before the MVP claim advances.</small></div></li>
        </ol>
        <p>{esc(current_stage["summary"])}</p>
      </aside>
    </div>
  </section>

  <section class="evidence-rail" aria-labelledby="evidence-rail-title">
    <div class="shell evidence-rail__inner">
      <div class="evidence-rail__intro">
        <p class="eyebrow">Demonstrated, not implied</p>
        <h2 id="evidence-rail-title">Evidence is inspectable from the first click.</h2>
      </div>
      <dl class="evidence-rail__metrics">
        <div><dt>Proof navigation</dt><dd><strong>{verified_counts["navigation_rows_total"]}</strong>
          entries across two isolated ledgers</dd></div>
        <div><dt>ECDLP route memory</dt><dd><strong>{len(routes)}</strong>
          routes with recorded dispositions</dd></div>
        <div><dt>Built proof surface</dt><dd><strong>{stats["sorry_count"]} / {stats["custom_axioms"]}</strong>
          <code>sorry</code> / custom axioms</dd></div>
      </dl>
    </div>
  </section>

  <section class="band band--white" id="what-keyai-is" aria-labelledby="what-keyai-title">
    <div class="shell problem-layout">
      <div class="section-heading section-heading--sticky">
        <p class="eyebrow">What KeyAI is</p>
        <h2 id="what-keyai-title">The missing infrastructure between a research question and the next agent.</h2>
        <p>{esc(product["problem"]["statement"])}</p>
        <p class="section-note">{esc(product["product"]["promise"])}</p>
      </div>
      <div class="problem-cards">
        <article class="problem-card problem-card--risk">
          <span>Without durable memory</span>
          <h3>Research restarts in fragments.</h3>
          <ul>{failure_html}</ul>
        </article>
        <article class="problem-card problem-card--system">
          <span>With an inspectable state</span>
          <h3>Each recorded handoff has evidence and a boundary.</h3>
          <p>Models can propose proofs, experiments, and code. KeyAI preserves the research program
            around those attempts: what was asked, what was tried, what a verifier accepted, what
            failed in scope, and what should happen next.</p>
          <a href="#research-system">See the research loop</a>
        </article>
      </div>
    </div>
  </section>

  <section class="band research-system" id="research-system" aria-labelledby="research-system-title">
    <div class="shell">
      <div class="section-heading section-heading--wide">
        <p class="eyebrow">How Research OS works</p>
        <h2 id="research-system-title">A research loop that remembers what happened.</h2>
        <p>The canonical workflow moves from pinned inputs to a retained outcome. Open each stage to see
          what it contributes; the full explanation remains available without JavaScript.</p>
      </div>
      <div class="research-loop" data-research-loop>
        <ol class="research-loop__steps">{workflow_html}</ol>
        <aside class="research-loop__memory" aria-labelledby="research-memory-title">
          <p class="eyebrow">Durable research memory</p>
          <h3 id="research-memory-title">The state survives every loop.</h3>
          <ul>{memory_html}</ul>
          <p class="research-loop__foot">Retaining failed approaches and counterexamples is part of
            the output—not an afterthought.</p>
        </aside>
      </div>
    </div>
  </section>

  <section class="band band--white" id="research-map" aria-labelledby="research-map-title">
    <div class="shell">
      <div class="section-heading section-heading--wide">
        <p class="eyebrow">Research map · generated projection</p>
        <h2 id="research-map-title">One starting question. A frontier that records what changed.</h2>
        <p>This small public map is generated from the same decision, formal, result, and engine state
          that drive the technical workspace. It intentionally leaves the full internal graph in the repository.</p>
      </div>
      <ol class="research-map" data-research-map aria-label="ECDLP reference research map">
        <li class="research-map__node research-map__node--question" data-map-kind="question">
          <span class="research-map__kind">Starting question</span>
          <h3>Recover the discrete logarithm in the prime-order secp256k1 group.</h3>
          <p>The target, inputs, output, threat models, and promotion gates are pinned before work begins.</p>
        </li>
        <li class="research-map__node" data-map-kind="branches">
          <span class="research-map__kind">Major branches</span>
          <h3>{len(routes)} named routes are retained.</h3>
          <p>{route_counts.get("ruled_out_for_target", 0)} are ruled out for the exact target;
            {route_counts.get("open_parked", 0)} remain open and parked. Every status is scoped.</p>
          <a href="explore.html">Inspect every route and stop condition</a>
        </li>
        <li class="research-map__node" data-map-kind="formal">
          <span class="research-map__kind">Verified substrate</span>
          <h3>{proof_closed} of {len(formal["critical_nodes"])} critical formal nodes are closed.</h3>
          <p>Formal results establish their encoded statements and assumptions; they do not automatically
            establish an attack or a product claim.</p>
          <a href="results.html">Browse source-linked formal results</a>
        </li>
        <li class="research-map__node research-map__node--empirical" data-map-kind="replayed">
          <span class="research-map__kind">Independently replayed evidence</span>
          <h3>1 exact synthetic-toy run completed.</h3>
          <p>The consumed bounded run was independently validated on frozen toy instances. It is empirical
            evidence, not a secp256k1 result, route promotion, or rerun authorization.</p>
          <a href="dashboard.html#overview">Inspect the retained outcome</a>
        </li>
        <li class="research-map__node research-map__node--barrier" data-map-kind="frontier">
          <span class="research-map__kind">Updated frontier</span>
          <h3>{len(promoted_routes)} attack routes are promoted.</h3>
          <p>Scoped negatives and unresolved cost, recovery, and validation obligations remain visible so
            the next attempt does not quietly repeat them.</p>
        </li>
        <li class="research-map__node research-map__node--frontier" data-map-kind="next-gap">
          <span class="research-map__kind">Next unresolved gap</span>
          <h3>New execution needs new evidence and a dated decision.</h3>
          <p>{len(decisions["acceptance_gate"]["required_for_route_promotion"])} common promotion requirements
            preserve the boundary between a plausible idea and an authorized research route.</p>
          <a href="{esc(repo_url(product, 'repo/ECDLP_DECISION_SUBSTRATE.json'))}">Open the canonical decision contract</a>
        </li>
      </ol>
    </div>
  </section>

  <section class="band reference-deployment" id="reference" aria-labelledby="reference-title">
    <div class="shell">
      <div class="reference-deployment__intro">
        <div class="section-heading">
          <p class="eyebrow">ECDLP reference deployment</p>
          <h2 id="reference-title">A hard testbed for durable research memory.</h2>
          <p>secp256k1 is precise, technically demanding, and rich in formal proofs, experiments,
            threat-model boundaries, failed routes, and unresolved gaps. That makes it a useful test of
            whether research state can remain inspectable over a long-running program.</p>
          <p><strong>The boundary is explicit:</strong> no secp256k1 break, shortcut, or validated
            subgeneric route is claimed.</p>
          <div class="actions">
            <a class="button button--primary" href="explore.html">Explore the ECDLP route map</a>
            <a class="button" href="dashboard.html">Open the technical workspace</a>
          </div>
        </div>
        <aside class="reference-snapshot" aria-labelledby="reference-snapshot-title">
          <span class="reference-snapshot__label">Current generated state</span>
          <h3 id="reference-snapshot-title">What the reference deployment demonstrates</h3>
          <dl>
            <div><dt>ECDLP proof ledger</dt><dd><strong data-metric="ledger-rows">{stats["ledger_rows"]}</strong> rows</dd></div>
            <div><dt>Distinct ECDLP results</dt><dd><strong data-metric="distinct-results">~{stats["distinct_results"]}</strong> results</dd></div>
            <div><dt>Route memory</dt><dd><strong>{len(routes)}</strong> named routes evaluated</dd></div>
            <div><dt>Current route decision</dt><dd><strong>{len(promoted_routes)}</strong> promoted routes</dd></div>
            <div><dt>Current experiment state</dt><dd><strong data-metric="native-experiments">{engine["counts"]["selected_explorations"]}</strong> native experiments selected</dd></div>
            <div><dt>Consumed bounded run</dt><dd><code>{esc(decisions["bounded_experiment_authorization"]["authorization_id"])}</code></dd></div>
          </dl>
          <p>Negative and barrier results are retained because they narrow what should be tried next;
            they are not claims that every wider approach is impossible.</p>
        </aside>
      </div>
      <div class="capability-grid">
        {capabilities_html}
      </div>
    </div>
  </section>

  <section class="band band--white" aria-labelledby="stage-title">
    <div class="shell">
      <div class="section-heading section-heading--wide">
        <p class="eyebrow">Current stage</p>
        <h2 id="stage-title">Published capabilities and unbuilt features.</h2>
      </div>
      <div class="stage-grid">
        <article class="stage-card stage-card--now">
          <span>{status_badge("green", "Exists today")}</span>
          <h3>Public reference system</h3>
          <ul class="check-list">{current_html}</ul>
        </article>
        <article class="stage-card stage-card--next">
          <span>{status_badge("amber", "Not yet")}</span>
          <h3>Hosted, configurable product</h3>
          <ul class="check-list check-list--not">{not_yet_html}</ul>
        </article>
      </div>
    </div>
  </section>

  <section class="band collaboration" id="collaboration" aria-labelledby="collaboration-title">
    <div class="shell collaboration__grid">
      <div>
        <p class="eyebrow">For researchers and AI labs</p>
        <h2 id="collaboration-title">Inspect the published evidence.</h2>
        <p>KeyAI is not recruiting a team or pilot participants. The proposed workflow and
          evaluation protocol remain available as a historical record.</p>
        <p class="collaboration__boundary">No external pilot session has been completed or recorded.
          Interest is not counted as adoption, retention, or product validation.</p>
        <div class="actions">
          <a class="button button--light" href="pilot.html">Read the historical pilot protocol</a>
          <a class="text-link text-link--light" href="contact.html">Discuss the published work</a>
        </div>
      </div>
      <dl class="collaboration__facts">
        <div><dt>Pilot status</dt><dd>{esc(pilot_model["status"].title())}</dd></div>
        <div><dt>Protocol session length</dt><dd>{sum(item["minutes"] for item in pilot["session_plan"])} minutes</dd></div>
        <div><dt>Completed discovery</dt><dd>{completed_discovery}</dd></div>
      </dl>
    </div>
  </section>

  <section class="band band--muted mvp-band" id="mvp" aria-labelledby="mvp-title">
    <div class="shell mvp-layout">
      <div class="section-heading">
        <p class="eyebrow">The next product milestone</p>
        <h2 id="mvp-title">Another team must complete the loop.</h2>
        <p>{esc(mvp["definition"])} A technical MVP still would not establish repeatable demand or willingness to pay.</p>
      </div>
      <ol class="mvp-metrics">{metric_html}</ol>
    </div>
  </section>
</main>
{site_footer(product)}"""


def build_results(
    product: dict,
    verified_index: dict,
    decisions: dict,
    engine: dict,
    researchos_scopes: dict[str, str],
) -> str:
    counts = verified_index["counts"]
    results = verified_index["results"]
    repository = product["repository_url"].rstrip("/")
    authorization = decisions["bounded_experiment_authorization"]

    def reference_link(reference: dict) -> str:
        source_file = reference.get("file", "")
        declaration = reference.get("declaration", "declaration")
        line = reference.get("line")
        if not source_file:
            return f'<code>{esc(declaration)}</code>'
        anchor = f"#L{line}" if line else ""
        url = f"{repository}/blob/main/{source_file}{anchor}"
        line_label = f":{line}" if line else ""
        return (
            f'<a class="result-source" href="{esc(url)}">'
            f'<code>{esc(declaration)}</code>'
            f'<span>{esc(source_file)}{line_label}</span></a>'
        )

    cards: list[str] = []
    for result in results:
        lane = result["lane"]
        trust = result["trust_level"]
        domain = result["domain"]
        lane_label = "ECDLP" if lane == "ecdlp" else "ResearchOS"
        trust_label = {
            "kernel_plus_compiler": "Kernel + compiler",
            "kernel_standard": "Kernel standard",
            "kernel_audited": "Kernel audited",
        }[trust]
        title = result.get("title") or result["claim_id"]
        title = re.sub(r"^\*\(([^)]+)\)\*\s*", r"\1 · ", title).replace("`", "")
        full_claim = result["claim_id"]
        display = (result.get("display") or "Declaration group").replace("`", "")
        ledger_scope = researchos_scopes.get(full_claim, "") if lane == "researchos" else ""
        if lane == "researchos" and not ledger_scope:
            raise ValueError(f"missing ResearchOS ledger scope for {full_claim}")
        claim_details = ""
        if lane == "ecdlp" and full_claim != title:
            claim_details = (
                '\n  <details class="result-card__scope"><summary>Full ledger claim and scope</summary>'
                f'<p>{esc(full_claim)}</p></details>'
            )
        ledger_scope_html = ""
        if ledger_scope:
            ledger_scope_html = (
                '\n  <div class="result-card__ledger-scope"><strong>Ledger scope</strong>'
                f'<p>{esc(ledger_scope)}</p></div>'
            )
        sources = "".join(reference_link(reference) for reference in result["references"])
        if not sources:
            sources = "".join(
                f'<a class="result-source" href="{esc(repo_url(product, source_file))}">'
                f'<code>{esc(source_file)}</code><span>declared source</span></a>'
                for source_file in result["files"]
            )
        cards.append(
            f"""<article class="result-card" id="{esc(result['slug'])}"
  data-result-tags="{esc(f'{lane} {trust} {domain}')}">
  <div class="result-card__top">
    <div class="result-card__badges">
      <span class="lane-badge lane-badge--{esc(lane)}">{lane_label}</span>
      <span class="trust-badge trust-badge--{esc(trust)}">{trust_label}</span>
    </div>
    <a class="result-card__anchor" href="#{esc(result['slug'])}" aria-label="Permanent link to {esc(title)}">#</a>
  </div>
  <h3>{esc(title)}</h3>
  <p class="result-card__display"><code>{esc(display)}</code></p>{ledger_scope_html}{claim_details}
  <dl class="result-card__meta">
    <div><dt>Domain</dt><dd>{esc(domain)}</dd></div>
    <div><dt>Method</dt><dd>{esc(result['method'])}</dd></div>
    <div><dt>Canonical ledger</dt><dd><a href="{esc(repo_url(product, result['source_ledger']))}">{esc(result['source_ledger'])}</a></dd></div>
  </dl>
  <div class="result-card__sources">{sources}</div>
</article>"""
        )

    filter_buttons = "".join(
        f'<button class="filter-button" type="button" data-result-filter="{token}" '
        f'aria-pressed="{str(index == 0).lower()}">{label}</button>'
        for index, (token, label) in enumerate(
            [
                ("all", "All results"),
                ("ecdlp", f"ECDLP {counts['ecdlp_rows']}"),
                ("researchos", f"ResearchOS {counts['researchos_rows']}"),
                ("kernel_standard", f"Kernel standard {counts['kernel_standard_rows']}"),
                ("kernel_audited", f"Kernel audited {counts['kernel_audited_rows']}"),
                (
                    "kernel_plus_compiler",
                    f"Kernel + compiler {counts['kernel_plus_compiler_rows']}",
                ),
            ]
        )
    )
    domain_rows = "".join(
        f"<li><span>{esc(domain)}</span><strong>{count}</strong></li>"
        for domain, count in counts["domains"].items()
    )
    evidence_types = [
        (
            "formal",
            "Formally proved",
            "Lean accepted the exact built declaration. This establishes the encoded statement under its assumptions—not semantic faithfulness, empirical validity, or practical impact.",
            "#result-browser",
            "Browse formal results",
        ),
        (
            "replayed",
            "Independently replayed",
            "A separate validator path recomputed a certificate or result from pinned artifacts. Replay is not automatically a kernel proof, peer review, or external institutional reproduction.",
            "dashboard.html#overview",
            f"Inspect the {esc(authorization['status'])} bounded run",
        ),
        (
            "empirical",
            "Empirical",
            "Observed under named instances, controls, and budgets. It does not establish an asymptotic result or transfer automatically to a real-world target.",
            "dashboard.html#overview",
            "See bounded evidence",
        ),
        (
            "negative",
            "Scoped negative",
            "A specific mechanism or prediction failed, or was inapplicable, inside a declared scope. The wider route may remain open.",
            "explore.html",
            f"Inspect {engine['counts']['outcomes_by_taxonomy']['bounded_negative']} retained bounded negatives",
        ),
        (
            "open",
            "Proposal / open",
            "A research question or mechanism awaits evidence, review, or authorization. It is non-executable and is not a result.",
            "dashboard.html#activity",
            "Open the governed queues",
        ),
    ]
    evidence_type_html = "".join(
        f"""<article class="evidence-type evidence-type--{esc(kind)}">
  <span class="evidence-type__marker" aria-hidden="true"></span>
  <h3>{esc(label)}</h3>
  <p>{esc(explanation)}</p>
  <a href="{esc(href)}">{esc(link_label)}</a>
</article>"""
        for kind, label, explanation, href, link_label in evidence_types
    )
    rh_rows = counts["domains"].get("riemann-hypothesis", 0)

    description = (
        "Browse every ledgered, machine-checked KeyAI result with its source file, "
        "method, trust label, and canonical ledger boundary."
    )
    return f"""{page_head("Verified results | KeyAI", description, "results.html")}
<body data-page="results">
{site_header(product)}
<main id="main">
  <section class="results-mast">
    <div class="shell results-mast__inner">
      <div>
        <p class="eyebrow">Inspectable proof surface</p>
        <h1>Verified results.<br>Evidence attached.</h1>
        <p>{description}</p>
      </div>
      <dl class="results-summary" aria-label="Verified result counts">
        <div><dt>ECDLP lane</dt><dd>{counts["ecdlp_rows"]}</dd></div>
        <div><dt>ResearchOS lane</dt><dd>{counts["researchos_rows"]}</dd></div>
        <div><dt>Navigation total</dt><dd>{counts["navigation_rows_total"]}</dd></div>
      </dl>
    </div>
  </section>

  <section class="band band--white" id="selected-results" aria-labelledby="result-examples-title">
    <div class="shell"><div class="section-heading section-heading--wide">
      <p class="eyebrow">Selected results</p><h2 id="result-examples-title">What the work establishes.</h2>
      <p>Start with three examples, or <a href="#result-browser">go straight to the complete result index</a>.</p>
    </div>{featured_results(product, verified_index)}</div>
  </section>

  <section class="results-boundary" aria-labelledby="results-boundary-title">
    <div class="shell results-boundary__inner">
      <div>
        <p class="eyebrow">Trust boundary</p>
        <h2 id="results-boundary-title">One browser, two isolated ledgers.</h2>
      </div>
      <p><strong>VERIFIED.md</strong> remains the canonical ECDLP ledger and alone feeds
        ECDLP headline statistics. <strong>VERIFIED_RESEARCHOS.md</strong> remains the canonical
        non-ECDLP ledger. The combined count is navigation only and is not an ECDLP security metric.</p>
    </div>
  </section>

  <section class="band evidence-guide" aria-labelledby="evidence-guide-title">
    <div class="shell">
      <div class="section-heading section-heading--wide">
        <p class="eyebrow">What “verified” means here</p>
        <h2 id="evidence-guide-title">Evidence status and trust path answer different questions.</h2>
        <p>Status says what kind of evidence exists. Trust labels say which checker path a formal row
          used. Neither label silently expands the scope of the underlying claim.</p>
      </div>
      <div class="evidence-type-grid">{evidence_type_html}</div>
      <aside class="trust-axis" aria-labelledby="trust-axis-title">
        <h3 id="trust-axis-title">Formal trust labels</h3>
        <dl>
          <div><dt><span class="trust-badge trust-badge--kernel_standard">Kernel standard</span></dt>
            <dd>A ResearchOS row declares the standard kernel trust base.</dd></div>
          <div><dt><span class="trust-badge trust-badge--kernel_audited">Kernel audited</span></dt>
            <dd>An ECDLP declaration passed the allowed-TCB audit; this index does not infer a standard-only base.</dd></div>
          <div><dt><span class="trust-badge trust-badge--kernel_plus_compiler">Kernel + compiler</span></dt>
            <dd>Ledger metadata discloses <code>native_decide</code> or equivalent compiler trust.</dd></div>
        </dl>
      </aside>
      <aside class="domain-boundary" aria-labelledby="rh-boundary-title">
        <div>
          <p class="eyebrow">Exploratory domain boundary</p>
          <h3 id="rh-boundary-title">Riemann Hypothesis rows are foundation interfaces—not a proof candidate.</h3>
          <p>The {rh_rows} ResearchOS rows in this domain are exact built declarations, including
            definitions, reformulations, and symmetry infrastructure. The repository claims no selected
            route, no authorized route execution, no proof candidate, and no progress on RH itself.</p>
        </div>
        <a class="button" href="{esc(repo_url(product, 'domains/riemann-hypothesis/README.md'))}">Read the canonical RH boundary</a>
      </aside>
    </div>
  </section>

  <div class="band band--white results-browser" id="result-browser">
    <div class="shell results-layout">
      <aside class="results-sidebar" aria-label="Result filters">
        <h2 id="result-browser-title">Browse formal results</h2>
        <p>Search exact claims, declarations, files, domains, and proof methods.</p>
        <label class="filter-search">
          <span>Search results</span>
          <input type="search" data-result-search placeholder="Claim, theorem, file, method"
            autocomplete="off" aria-controls="result-list">
        </label>
        <div class="filter-list" role="group" aria-label="Filter verified results">{filter_buttons}</div>
        <p class="filter-count" data-result-count aria-live="polite">{counts["navigation_rows_total"]} results</p>
        <div class="results-domain-summary">
          <h3>Domains</h3>
          <ul>{domain_rows}</ul>
        </div>
        <p class="results-sidebar__note">The complete list remains in the HTML and readable without
          JavaScript. Filters change only the current view.</p>
      </aside>
      <div>
        <noscript><p class="noscript-note">JavaScript is off, so all results are shown. Browser find remains available.</p></noscript>
        <div class="results-list" id="result-list" data-result-list>{''.join(cards)}</div>
        <p class="empty-state" data-result-empty role="status" aria-live="polite" hidden>No verified results match this filter.</p>
      </div>
    </div>
  </div>
</main>
{site_footer(product)}"""


def route_distribution(routes: list[dict]) -> tuple[str, str]:
    counts = Counter(route["status"] for route in routes)
    total = len(routes) or 1
    segments = []
    legend = []
    for status in ROUTE_STATUS_ORDER:
        count = counts.get(status, 0)
        if not count:
            continue
        label, css_status = ROUTE_STATUS[status]
        width = count / total * 100
        segments.append(
            f'<span class="distribution__segment segment--{esc(css_status)}" '
            f'style="width:{width:.3f}%" title="{esc(label)}: {count}"></span>'
        )
        legend.append(
            f'<span class="legend-item"><i class="segment--{esc(css_status)}"></i>'
            f'{esc(label)} <strong>{count}</strong></span>'
        )
    return "".join(segments), "".join(legend)


def build_dashboard(
    product: dict,
    stats: dict,
    frontier: dict,
    decisions: dict,
    formal: dict,
    graph: dict,
    engine: dict,
    tasks: list[dict[str, str]],
) -> str:
    selection = decisions["route_selection"]
    authorization = decisions["bounded_experiment_authorization"]
    selected_structural = selection.get("selected_route_ids", [])
    promoted_routes = selection.get("promoted_route_ids", [])
    routes = decisions["routes"]
    distribution_html, legend_html = route_distribution(routes)
    task_rows = [
        (
            task,
            f"""<article class="task-row">
  <div class="task-row__top"><div><h3>{esc(task["id"])} · {esc(task["title"])}</h3>
    <small>{esc(task["queue_label"])}</small>
    <p>{esc(task["why"])}</p></div>{task_status_badge(task["status"])}</div>
</article>""",
        )
        for task in tasks
    ]
    task_html = "".join(row for _task, row in task_rows)
    active_task_html = "".join(
        row for task, row in task_rows if task["status"].startswith("active")
    ) or '<p class="empty-state">No task contract is currently active.</p>'
    route_rows = "".join(
        f"""<tr>
  <td><strong>{esc(route["title"])}</strong><small>{esc(route["id"])}</small></td>
  <td>{status_badge(route["status"])}</td>
  <td>{esc(", ".join(route.get("threat_models", [])))}</td>
  <td>{esc(route.get("priority", "unassigned"))}</td>
  <td>{esc(route.get("next_action", ""))}</td>
</tr>"""
        for route in routes
    )
    formal_rows = "".join(
        f"""<tr>
  <td><strong>{esc(node["title"])}</strong><small>{esc(node["id"])}</small></td>
  <td>{status_badge(node["status"])}</td>
  <td>{esc(", ".join(node.get("depends_on", [])) or "none")}</td>
  <td>{esc(", ".join(node.get("blocker_ids", [])) or "none")}</td>
  <td>{evidence_links(product, node.get("evidence_files", []), limit=2)}</td>
</tr>"""
        for node in formal["critical_nodes"]
    )
    blocker_rows = "".join(
        f"""<tr>
  <td><strong>{esc(blocker["title"])}</strong><small>{esc(blocker["kind"])}</small></td>
  <td>{esc(blocker["description"])}</td>
  <td>{esc(blocker["resume_condition"])}</td>
</tr>"""
        for blocker in formal["blockers"]
    )
    decision_reasons = "".join(f"<li>{esc(item)}</li>" for item in selection["rationale"])
    triggers = "".join(f"<li>{esc(item)}</li>" for item in selection["reconsideration_triggers"])
    phase_policy = decisions["phase_policy"]
    graph_counts = graph["counts"]
    engine_counts = engine["counts"]
    engine_gates = engine["gate_status"]
    research_task_count = sum(task["queue"] == "research" for task in tasks)
    product_task_count = sum(task["queue"] == "product" for task in tasks)
    closed_count = sum(node["status"] == "closed" for node in formal["critical_nodes"])
    engine_sequence_html = "".join(
        f"""<article class="task-row">
  <div class="task-row__top"><div><h3>{candidate["position"]:02d} · {esc(candidate["title"])}</h3>
    <small>{esc(candidate["candidate_id"])} · {esc(candidate["kind"])}</small>
    <p>{esc(candidate["stop_condition"])}</p></div>
    {engine_execution_badge(candidate["execution_state"])}</div>
</article>"""
        for candidate in engine["selected_sequence"]
    )
    if not engine_sequence_html:
        engine_sequence_html = (
            '<div class="empty-state"><strong>No native Engine candidate clears every '
            "scientific gate.</strong><p>The native queue remains empty; the exact "
            "external TASK-026 singleton is governed by the decision substrate. A future "
            "native candidate still requires both an exact mechanism and an "
            "independent raw-artifact validator.</p></div>"
        )
    intake_candidates = [
        candidate
        for candidate in engine["hard_rejected_candidates"]
        if candidate.get("disposition") == "intake_blocked"
    ]
    engine_intake_html = "".join(
        f"""<article class="task-row">
  <div class="task-row__top"><div><h3>{esc(candidate["title"])}</h3>
    <small>{esc(candidate["candidate_id"])}</small>
    <p>{esc("; ".join(reason.replace("_", " ") for reason in candidate["reasons"]))}</p></div>
    {status_badge("amber", "Intake")}</div>
</article>"""
        for candidate in intake_candidates
    )
    engine_intake_section = (
        f"""<div class="panel-heading"><div><h2>Blocked research intake</h2>
        <p>{len(intake_candidates)} proposals are retained with explicit reopening
        requirements; none is executable.</p></div></div>
      <div class="surface" style="margin-bottom:22px"><div class="surface__body">{engine_intake_html}</div></div>"""
        if intake_candidates
        else ""
    )
    generation = engine["hypothesis_generation"]
    generation_status = {
        "proposal_required": ("blue", "Proposal"),
        "desk_cost_bridge_required": ("amber", "Desk cost"),
        "property_resolution_required": ("amber", "Property resolution"),
    }
    generation_seed_html = "".join(
        f"""<article class="task-row">
  <div class="task-row__top"><div><h3>{esc(seed["research_question"])}</h3>
    <small>{esc(seed["seed_id"])} · {esc(seed["cell_id"])} · {esc(seed["route_id"])}</small>
    <p>{esc(seed["typed_cell"]["boundary"])}</p></div>
    {status_badge(*generation_status[seed["status"]])}</div>
</article>"""
        for seed in generation["generated_seeds"]
    )
    typed_counts = generation["typed_evidence"]["counts"]
    generation_section = f"""
      <div class="panel-heading"><div><h2>Typed research questions</h2>
        <p>{typed_counts["cells"]} mechanism/property cells;
          {typed_counts["decided_inapplicable_cells"] + typed_counts["decided_closed_cells"]} decided at desk;
          {generation["counts"]["generated_seeds"]} seed-eligible questions;
          {generation["counts"]["submitted_proposals"]} submitted;
          {generation["counts"]["quality_cleared_proposals"]} quality-cleared.
          Typed screens, seeds, and drafts authorize nothing.</p></div>
        <a href="{esc(repo_url(product, 'repo/ECDLP_TYPED_EVIDENCE_V0.json'))}">Open evidence</a></div>
      <div class="surface" style="margin-bottom:22px"><div class="surface__body">{generation_seed_html}</div></div>"""

    health_cards = [
        (
            "Canonical counts",
            f'{stats["ledger_rows"]} ledger rows / ~{stats["distinct_results"]} distinct',
            ["data/stats.json", "scripts/check_status_consistency.py"],
            "closed",
        ),
        (
            "Decision state",
            f"{len(selected_structural)} structural route completed / "
            f"{len(promoted_routes)} promoted / 1 exact toy run completed",
            ["repo/ECDLP_DECISION_SUBSTRATE.json", "scripts/check_ecdlp_decision_substrate.py"],
            "blue",
        ),
        (
            "Research Engine gates",
            (
                f'{engine_counts["typed_evidence_cells"]} typed cells / '
                f'{engine_counts["generated_hypothesis_seeds"]} seeds / '
                f'{engine_counts["selected_explorations"]} bounded experiments'
            ),
            [
                "repo/RESEARCH_ENGINE_V0.json",
                "repo/ECDLP_TYPED_EVIDENCE_V0.json",
                "repo/HYPOTHESIS_GENERATION_V0.json",
                "scripts/check_research_engine.py",
            ],
            "blue",
        ),
        (
            "Generated closure",
            f'{graph_counts["theorems"]} theorem nodes in the knowledge graph',
            ["repo/ARTIFACTS.yaml", "scripts/check_repo_artifacts.py"],
            "closed",
        ),
        (
            "Product boundary",
            product["current_stage"]["label"],
            ["repo/PRODUCT_MODEL.json", "scripts/check_product_model.py"],
            "blue",
        ),
    ]
    health_html = "".join(
        f"""<article class="surface">
  <div class="surface__head"><div><h3>{esc(label)}</h3><p>{esc(value)}</p></div>{status_badge(status, "OK")}</div>
  <div class="surface__body">{evidence_links(product, paths)}</div>
</article>"""
        for label, value, paths, status in health_cards
    )
    description = (
        "The live KeyAI operator workspace for the secp256k1 ECDLP reference environment: "
        "decision routes, formal state, evidence, tasks, and trust boundaries."
    )
    return f"""{page_head("KeyAI Workspace | secp256k1 reference environment", description, "dashboard.html")}
<body data-page="workspace">
{site_header(product)}
<main id="main">
  <section class="workspace-mast">
    <div class="shell">
      <p class="breadcrumb">Reference workspace / secp256k1 ECDLP</p>
      <div class="workspace-title">
        <div><h1>secp256k1 research state</h1>
          <p>One operator view for the current decision, formal substrate, evidence, active work,
            and generated trust checks.</p></div>
        <div class="snapshot">Canonical snapshot
          <code>snapshot {stats["ledger_rows"]} ledger rows / ~{stats["distinct_results"]} distinct</code></div>
      </div>
      <div class="boundary-notice"><strong>Scope boundary.</strong>
        {esc(product["reference_environment"]["boundary"])}
        Monitoring means new evidence can reopen a route; it does not mean impossibility was proved.</div>
      <div class="workspace-metrics">
        <div class="workspace-metric"><div class="workspace-metric__value">{stats["ledger_rows"]}</div><div class="workspace-metric__label">ledger rows</div></div>
        <div class="workspace-metric"><div class="workspace-metric__value">~{stats["distinct_results"]}</div><div class="workspace-metric__label">distinct results</div></div>
        <div class="workspace-metric"><div class="workspace-metric__value">{stats["proved_modules"]}</div><div class="workspace-metric__label">proved modules</div></div>
        <div class="workspace-metric"><div class="workspace-metric__value">{frontier["meta"]["corpus_claims"]}</div><div class="workspace-metric__label">corpus claims</div></div>
        <div class="workspace-metric"><div class="workspace-metric__value">{len(routes)}</div><div class="workspace-metric__label">routes evaluated</div></div>
        <div class="workspace-metric"><div class="workspace-metric__value">{engine_counts["typed_evidence_cells"]}</div><div class="workspace-metric__label">typed cells</div></div>
        <div class="workspace-metric"><div class="workspace-metric__value">{engine_counts["generated_hypothesis_seeds"]}</div><div class="workspace-metric__label">generated seeds</div></div>
        <div class="workspace-metric"><div class="workspace-metric__value">1</div><div class="workspace-metric__label">completed exact toy run</div></div>
      </div>
    </div>
  </section>

  <div class="tabbar-wrap">
    <div class="shell tabbar" role="tablist" aria-label="Workspace views" data-tabs>
      <a role="tab" id="tab-overview" href="#overview" aria-controls="overview" aria-selected="true" data-tab="overview">Overview</a>
      <a role="tab" id="tab-routes" href="#routes" aria-controls="routes" aria-selected="false" data-tab="routes">Routes</a>
      <a role="tab" id="tab-formal" href="#formal" aria-controls="formal" aria-selected="false" data-tab="formal">Formal substrate</a>
      <a role="tab" id="tab-evidence" href="#evidence" aria-controls="evidence" aria-selected="false" data-tab="evidence">Evidence</a>
      <a role="tab" id="tab-activity" href="#activity" aria-controls="activity" aria-selected="false" data-tab="activity">Queue</a>
    </div>
  </div>

  <noscript><div class="shell noscript-note">JavaScript is off, so every workspace panel is shown in sequence.</div></noscript>

  <div class="shell workspace-body">
    <section class="tab-panel" role="tabpanel" id="overview" aria-labelledby="tab-overview" data-tab-panel="overview">
      <div class="panel-heading"><div><h2>Current operating state</h2>
        <p>The decision layer controls what work is justified; proof volume does not select an attack route.</p></div>
        {status_badge("blue", product["current_stage"]["label"])}</div>
      <article class="decision-band">
        <div class="decision-band__state"><span>{esc(authorization["authorization_id"])}</span><strong>Consumed toy run</strong></div>
        <div class="decision-band__copy"><h3>One hash-bound synthetic-toy diagnostic completed.</h3>
          <p>{esc(authorization["hypothesis_id"])} / {esc(authorization["task_id"])} only:
            {authorization["resource_budget"]["max_primary_trials"]} primary trials across
            {len(authorization["scope"]["curve_ids"])} frozen E_7 toy subgroups. Terminal:
            {esc(authorization["terminal_status"])}; rerun authorized:
            {str(authorization["rerun_authorized"]).lower()}. Native Engine selection,
            direct secp256k1 work, solvers, and promotion remain closed.
            Structural selection {esc(selection["decision_id"])} remains unchanged.</p></div>
      </article>
      <div class="panel-heading"><div><h2>Research Engine v0 queue</h2>
        <p>{engine_counts["selected_explorations"]} selected;
          {engine_counts["ready_explorations"]} ready. Positive toy evidence is supported,
          never proved; threat-model scope, route decision, and evidence remain separate.</p></div>
        {status_badge("amber", "Native queue closed")}</div>
      <div class="surface" style="margin-bottom:22px"><div class="surface__body">{engine_sequence_html}</div></div>
{engine_intake_section}
{generation_section}
      <div class="layout-two">
        <article class="surface">
          <div class="surface__head"><div><h3>Why this decision</h3><p>Canonical rationale, not a claim of impossibility</p></div></div>
          <div class="surface__body"><ul class="plain-list">{decision_reasons}</ul></div>
        </article>
        <aside class="surface">
          <div class="surface__head"><div><h3>Split work queues</h3><p>{research_task_count} research / {product_task_count} product contracts</p></div>
            <a href="{esc(repo_url(product, "tasks/NEXT.md"))}">Open source</a></div>
          <div class="surface__body">{active_task_html}</div>
        </aside>
      </div>
    </section>

    <section class="tab-panel" role="tabpanel" id="routes" aria-labelledby="tab-routes" data-tab-panel="routes">
      <div class="panel-heading"><div><h2>Route portfolio</h2>
        <p>All routes are bound to an exact threat model, evidence gate, stop condition, and next action.</p></div>
        <a class="button" href="explore.html">Open detailed route map</a></div>
      <div class="surface" style="margin-bottom:22px">
        <div class="surface__head"><div><h3>Disposition distribution</h3><p>{len(routes)} canonical routes</p></div></div>
        <div class="surface__body"><div class="distribution">{distribution_html}</div><div class="legend-list">{legend_html}</div></div>
      </div>
      <div class="table-wrap" tabindex="0" role="region" aria-label="ECDLP route portfolio table"><table class="data-table">
        <caption class="sr-only">ECDLP route portfolio</caption>
        <thead><tr><th>Route</th><th>Disposition</th><th>Threat model</th><th>Priority</th><th>Next action</th></tr></thead>
        <tbody>{route_rows}</tbody>
      </table></div>
    </section>

    <section class="tab-panel" role="tabpanel" id="formal" aria-labelledby="tab-formal" data-tab-panel="formal">
      <div class="panel-heading"><div><h2>Formal substrate</h2>
        <p>{closed_count} of {len(formal["critical_nodes"])} critical nodes are closed. Blocked nodes retain exact resume conditions.</p></div>
        <a class="button" href="{esc(repo_url(product, "repo/FORMAL_SUBSTRATE.json"))}">Open canonical map</a></div>
      <div class="table-wrap" tabindex="0" role="region" aria-label="Formal substrate table" style="margin-bottom:28px"><table class="data-table">
        <caption class="sr-only">Formal substrate critical nodes</caption>
        <thead><tr><th>Critical node</th><th>Status</th><th>Depends on</th><th>Blocker</th><th>Evidence</th></tr></thead>
        <tbody>{formal_rows}</tbody>
      </table></div>
      <div class="panel-heading"><div><h2>Accepted blockers</h2>
        <p>Missing foundations are recorded, but do not authorize work without a selected route.</p></div></div>
      <div class="table-wrap" tabindex="0" role="region" aria-label="Accepted blockers table"><table class="data-table">
        <caption class="sr-only">Accepted formal blockers and resume conditions</caption>
        <thead><tr><th>Blocker</th><th>What is missing</th><th>Resume condition</th></tr></thead>
        <tbody>{blocker_rows}</tbody>
      </table></div>
    </section>

    <section class="tab-panel" role="tabpanel" id="evidence" aria-labelledby="tab-evidence" data-tab-panel="evidence">
      <div class="panel-heading"><div><h2>Sync Health</h2>
        <p>The public and agent-facing views resolve back to canonical machine sources and their gates.</p></div></div>
      <div class="layout-two" style="margin-bottom:30px">{health_html}</div>
      <div class="layout-two">
        <article class="surface">
          <div class="surface__head"><div><h3>Reconsideration triggers</h3><p>What can legitimately reopen route selection</p></div></div>
          <div class="surface__body"><ul class="plain-list">{triggers}</ul></div>
        </article>
        <article class="surface">
          <div class="surface__head"><div><h3>Operating policy</h3><p>{esc(phase_policy["phase"])}</p></div></div>
          <div class="surface__body">
            <ul class="compact-list">
              <li><strong>Engine exploration capability</strong><span>{str(engine_gates["exploration_authorized"]).lower()}</span></li>
              <li><strong>Exact decision experiment</strong><span>{str(phase_policy["experiments_authorized"]).lower()} · consumed {esc(authorization["authorization_id"])}</span></li>
              <li><strong>Native decision exploration</strong><span>{str(phase_policy["bounded_exploration_authorized"]).lower()}</span></li>
              <li><strong>Structural routes</strong><span>{esc(", ".join(selected_structural) or "none")}</span></li>
              <li><strong>Promotion experiments</strong><span>{str(engine_gates["promotion_authorized"]).lower()}</span></li>
              <li><strong>Promoted route</strong><span>{esc(phase_policy["selected_attack_route"] or "none")}</span></li>
              <li><strong>Merge rule</strong><span>{esc(phase_policy["merge_rule"])}</span></li>
              <li><strong>Product claim policy</strong>{evidence_links(product, ["repo/PRODUCT_MODEL.json", "scripts/check_product_model.py"])}</li>
            </ul>
          </div>
        </article>
      </div>
    </section>

    <section class="tab-panel" role="tabpanel" id="activity" aria-labelledby="tab-activity" data-tab-panel="activity">
      <div class="panel-heading"><div><h2>Work queues</h2>
        <p>Research and product contracts have separate owners and KPIs; neither can count as progress in the other.</p></div>
        <a class="button" href="{esc(repo_url(product, "tasks/NEXT.md"))}">Open queue router</a></div>
      <div class="source-list" style="margin-bottom:18px">
        {evidence_links(product, ["tasks/ECDLP_RESEARCH.md", "tasks/KEYAI_PRODUCT.md"])}
      </div>
      <div class="surface"><div class="surface__body">{task_html}</div></div>
    </section>
  </div>
</main>
{site_footer(product)}"""


def build_explore(product: dict, stats: dict, decisions: dict, engine: dict) -> str:
    routes = decisions["routes"]
    selection = decisions["route_selection"]
    authorization = decisions["bounded_experiment_authorization"]
    selected_structural = selection.get("selected_route_ids", [])
    promoted_routes = selection.get("promoted_route_ids", [])
    counts = Counter(route["status"] for route in routes)
    filter_buttons = [
        f'<li><button class="filter-button" type="button" aria-pressed="true" data-route-filter="all">'
        f'<span>All routes</span><span>{len(routes)}</span></button></li>'
    ]
    for status in ROUTE_STATUS_ORDER:
        count = counts.get(status, 0)
        if not count:
            continue
        label, _css_status = ROUTE_STATUS[status]
        filter_buttons.append(
            f'<li><button class="filter-button" type="button" aria-pressed="false" '
            f'data-route-filter="{esc(status)}"><span>{esc(label)}</span><span>{count}</span></button></li>'
        )

    route_cards = []
    for route in routes:
        evidence = route.get("evidence_files", [])
        assumptions = route.get("assumptions", [])
        assumptions_text = "; ".join(assumptions) if assumptions else "No extra assumptions recorded."
        route_cards.append(
            f"""<details class="route-card" data-route-status="{esc(route["status"])}">
  <summary>
    <span class="route-title"><strong>{esc(route["title"])}</strong><code>{esc(route["id"])}</code></span>
    <span class="route-status">{status_badge(route["status"])}</span>
    <span class="route-meta"><strong>{esc(route.get("priority", "unassigned"))}</strong>
      {esc(", ".join(route.get("threat_models", [])))}</span>
  </summary>
  <div class="route-card__body">
    <section class="route-detail"><h3>Applicability</h3><p>{esc(route.get("applicability", ""))}</p></section>
    <section class="route-detail"><h3>Known cost</h3><p>{esc(route.get("known_cost", ""))}</p></section>
    <section class="route-detail"><h3>Current evidence</h3><p>{esc(route.get("current_evidence", ""))}</p></section>
    <section class="route-detail"><h3>Assumptions</h3><p>{esc(assumptions_text)}</p></section>
    <section class="route-detail"><h3>Success gate</h3><p>{esc(route.get("success_gate", ""))}</p></section>
    <section class="route-detail"><h3>Stop condition</h3><p>{esc(route.get("stop_condition", ""))}</p></section>
    <section class="route-detail route-detail--wide"><h3>Next action</h3><p>{esc(route.get("next_action", ""))}</p></section>
    <section class="route-detail route-detail--wide"><h3>Evidence files</h3>{evidence_links(product, evidence)}</section>
  </div>
</details>"""
        )
    description = (
        "A canonical, searchable map of all recorded routes in the ECDLP portfolio for the plain "
        "single-target secp256k1 objective, including scope, evidence, gates, and stop conditions."
    )
    return f"""{page_head("KeyAI Route Map | secp256k1 ECDLP", description, "explore.html")}
<body data-page="routes">
{site_header(product)}
<main id="main">
  <section class="explorer-mast">
    <div class="shell explorer-mast__title">
      <div><p class="eyebrow">Canonical decision explorer</p>
        <h1>secp256k1 ECDLP route map</h1>
        <p>This is the detailed route memory for KeyAI's public reference deployment. Every route is
          generated from <code>repo/ECDLP_DECISION_SUBSTRATE.json</code>; no status silently closes a wider claim.</p></div>
      <aside class="decision-inline"><strong>{esc(selection["decision_id"])} · Structural selection</strong>
        <span>{len(selected_structural)} structural route completed; {len(promoted_routes)} promoted;
          1 exact synthetic-toy run completed under
          {esc(authorization["authorization_id"])}; 0 native experiments selected.</span></aside>
    </div>
  </section>

  <div class="shell explorer-layout">
    <aside class="explorer-sidebar" aria-label="Route filters">
      <h2>Disposition</h2>
      <ul class="filter-list">{"".join(filter_buttons)}</ul>
      <h2><label for="route-search">Search</label></h2>
      <input class="route-search" id="route-search" type="search" placeholder="GLV, leakage, pairing..."
        autocomplete="off" data-route-search aria-controls="route-list">
      <p style="margin-top:18px"><span data-metric="ledger-rows">{stats["ledger_rows"]}</span> verified ledger rows support the surrounding
        substrate. A formal result is not automatically an attack route.</p>
    </aside>

    <section class="explorer-results" aria-labelledby="route-results-title">
      <div class="explorer-results__head"><h2 id="route-results-title">Evaluated routes</h2>
        <span class="result-count" data-route-count aria-live="polite">{len(routes)} routes</span></div>
      <noscript><p class="noscript-note">JavaScript is off, so all routes are shown. Every route can still be opened.</p></noscript>
      <div class="route-list" id="route-list" data-route-list>{"".join(route_cards)}</div>
      <div class="empty-state" hidden data-route-empty role="status" aria-live="polite">No route matches this filter.</div>
    </section>
  </div>
</main>
{site_footer(product)}"""


def build_pilot(product: dict, pilot: dict) -> str:
    session_total = sum(item["minutes"] for item in pilot["session_plan"])
    completed_external_pilots = len(valid_second_projects(pilot))
    primary_hypothesis = next(
        item
        for item in product["customer_hypotheses"]
        if item["id"] == pilot["primary_hypothesis_id"]
    )
    role_html = "".join(
        f"<li>{esc(item)}</li>" for item in pilot["target_participant"]["roles"]
    )
    signal_html = "".join(
        f"<li>{esc(item)}</li>"
        for item in pilot["target_participant"]["required_signals"]
    )
    out_of_scope_html = "".join(
        f"<li>{esc(item)}</li>"
        for item in pilot["target_participant"]["out_of_scope"]
    )
    session_html = "".join(
        f"""<article class="pilot-step">
  <div class="pilot-step__meta"><span>{index:02d}</span><strong>{phase["minutes"]} min</strong></div>
  <div class="pilot-step__copy">
    <h3>{esc(phase["label"])}</h3>
    <p>{esc(phase["objective"])}</p>
    <p class="pilot-step__gate"><strong>Exit gate</strong>{esc(phase["exit_gate"])}</p>
  </div>
</article>"""
        for index, phase in enumerate(pilot["session_plan"], start=1)
    )
    measurement_rows = "".join(
        f"""<tr>
  <td><code>{esc(metric["id"])}</code><small>{esc(metric["kind"])}</small></td>
  <td>{esc(metric["operational_definition"])}</td>
  <td><strong>{esc(metric["target"])}</strong></td>
  <td>{esc(metric["evidence_source"])}</td>
</tr>"""
        for metric in pilot["measurements"]
    )
    decision_columns = "".join(
        f"""<section class="decision-rule decision-rule--{esc(outcome)}">
  <h3>{esc(outcome.title())}</h3>
  <ul>{''.join(f'<li>{esc(item)}</li>' for item in pilot["decision_rules"][outcome])}</ul>
</section>"""
        for outcome in ("build", "change", "stop", "pending")
    )
    prohibited_html = "".join(
        f"<li>{esc(item)}</li>"
        for item in pilot["privacy_and_safety"]["prohibited_inputs"]
    )
    description = "Review published KeyAI results and the Research OS pilot protocol. Pilot applications are not being accepted."
    return f"""{page_head("Review and pilot archive | KeyAI Research", description, "pilot.html")}
<body data-page="pilot">
{site_header(product)}
<main id="main">
  <section class="editorial-mast"><div class="shell">
    <p class="eyebrow">Review and pilot archive</p><h1>Inspect the published work.</h1>
    <p>Published proofs, code, and results remain available for review and reproducibility. Team recruitment and pilot applications are closed.</p>
  </div></section>
  <section class="band band--white" aria-label="Review the published work"><div class="shell research-grid">
    <article class="research-card"><p class="eyebrow">Published research</p><h2>Ask about the record.</h2>
      <p>Questions about published results, assumptions, source code, or reproducibility can be sent through the project contact page.</p>
      <a class="button" href="contact.html">Discuss the published work</a></article>
    <article class="research-card"><p class="eyebrow">Review and reproducibility</p><h2>Check a specific result.</h2>
      <p>Point to a theorem, assumption, experiment, or source. A minimal reproduction and the source commit help us investigate.</p>
      <a class="button" href="{esc(product['repository_url'] + '/issues/new?title=Research+review')}">Open a research review</a></article>
    <article class="research-card"><p class="eyebrow">Historical Research OS pilot</p><h2>Read the proposed protocol.</h2>
      <p>The proposal and evaluation criteria are retained for reference. No pilot participants are being recruited.</p>
      <a class="button button--primary" href="#pilot-details">Read the historical protocol</a></article>
  </div></section>
  <section class="band" id="pilot-session"><div class="shell editorial-split">
    <div><p class="eyebrow">Historical workflow pilot</p><h2>The proposed session and decision.</h2></div>
    <div class="editorial-copy"><p>The protocol proposed a {session_total}-minute session: a fit and scope check, orientation in the public workspace,
      a walkthrough of a repeated research problem, and a decision about a possible next test.</p>
      <p>It is retained as documentation. Applications are closed and no session is being offered.</p>
      <dl class="profile-list"><div><dt>Current status</dt><dd>{esc(pilot['status'].title())}</dd></div>
        <div><dt>Completed external pilots</dt><dd>{completed_external_pilots}</dd></div></dl>
      <p>This was a research-pilot proposal. A hosted multi-project product is not available; external adoption and product fit remain unvalidated.</p>
      <a href="#pilot-details">Read the full session and evaluation protocol</a></div>
  </div></section>
  <section class="band band--white" id="safety"><div class="shell editorial-split">
    <div><p class="eyebrow">Before you contact us</p><h2>GitHub issues are public.</h2></div>
    <div class="editorial-copy"><p>Share only public or sanitized information. Do not include keys, credentials, personal records,
      confidential repositories, or unpublished sensitive material.</p>
      <p>For a sensitive finding, first ask for a private channel without including the details.</p>
      <p>{esc(pilot['privacy_and_safety']['authorization_attestation'])}</p>
      <a href="governance.html">Read the research and publication boundaries →</a></div>
  </div></section>
  <section class="band"><div class="shell">
    <details class="protocol-details" id="pilot-details"><summary>Historical pilot protocol and evaluation criteria</summary>
      <div class="protocol-details__body">
        <h2>Who the pilot is for</h2><p>{esc(primary_hypothesis['user'])}</p><ul>{role_html}</ul>
        <div class="research-grid research-grid--two"><section><h3>Fit signals</h3><ul>{signal_html}</ul></section>
          <section><h3>Outside this pilot</h3><ul>{out_of_scope_html}</ul></section></div>
        <h2>Session plan</h2><div class="pilot-steps">{session_html}</div>
        <h2>Evaluation criteria</h2><p>{esc(pilot['evidence_state'])}</p>
        <div class="table-wrap" tabindex="0" role="region" aria-label="Pilot measurements"><table class="data-table">
          <caption class="sr-only">Pilot measurements, targets, and evidence sources</caption>
          <thead><tr><th>Measure</th><th>What is observed</th><th>Target</th><th>Evidence</th></tr></thead>
          <tbody>{measurement_rows}</tbody></table></div>
        <h2>Decision rules</h2><p>{esc(pilot['decision_rules']['minimum_evidence'])}</p>
        <div class="decision-rules">{decision_columns}</div>
        <h2>Authorization and retention</h2>
        <p>{esc(pilot['privacy_and_safety']['reference_boundary'])}</p>
        <dl class="scope-contract">
          <div><dt>Pilot authority</dt><dd>{esc(pilot['privacy_and_safety']['task_authority'])}</dd></div>
          <div><dt>Experiment gate</dt><dd>{esc(pilot['privacy_and_safety']['experiment_gate'])}</dd></div>
          <div><dt>Evidence retention</dt><dd>{esc(pilot['privacy_and_safety']['retention_policy'])}</dd></div>
        </dl><h3>Never submit</h3><ul>{prohibited_html}</ul>
        <p>Protocol reference: {esc(pilot["task_id"])}</p>
        <a href="{esc(repo_url(product, product['pilot']['protocol_source']))}">Inspect the canonical protocol</a>
      </div>
    </details>
  </div></section>
</main>
{site_footer(product)}"""


def build_robots() -> str:
    return f"""User-agent: *
Allow: /

Sitemap: {site_origin()}/sitemap.xml
"""


def build_sitemap() -> str:
    origin = site_origin()
    urls = "\n".join(
        f"  <url><loc>{esc(f'{origin}/{path}' if path else f'{origin}/')}</loc></url>"
        for path, _label in PUBLIC_PAGES
    )
    return f"""<?xml version="1.0" encoding="UTF-8"?>
<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">
{urls}
</urlset>"""


def main() -> int:
    product = load_json(PRODUCT_PATH)
    pilot = load_json(PILOT_PATH)
    stats = load_json(STATS_PATH)
    frontier = load_json(FRONTIER_PATH)
    decisions = load_json(DECISION_PATH)
    formal = load_json(FORMAL_PATH)
    graph = load_json(GRAPH_PATH)
    engine = load_json(ENGINE_PATH)
    verified_index = load_json(VERIFIED_INDEX_PATH)
    tasks = parse_tasks()

    index = build_index(
        product, pilot, stats, frontier, decisions, formal, engine, verified_index
    )
    results_page = build_results(
        product, verified_index, decisions, engine, researchos_claim_scopes()
    )
    dashboard = build_dashboard(
        product, stats, frontier, decisions, formal, graph, engine, tasks
    )
    explore = build_explore(product, stats, decisions, engine)
    pilot_page = build_pilot(product, pilot)
    write_text(RESEARCH_PATH, build_research(product, decisions, verified_index))
    write_text(RESEARCH_OS_PATH, build_research_os(
        product, pilot, stats, frontier, decisions, formal, engine, verified_index
    ))
    write_text(ABOUT_PATH, build_about(product))
    write_text(GOVERNANCE_PATH, build_governance(product))
    write_text(RESEARCH_SCOPE_PATH, build_research_scope(product))
    write_text(PRIVACY_PATH, build_privacy(product))
    write_text(TERMS_PATH, build_terms(product))
    write_text(SECURITY_PATH, build_security(product))
    write_text(CONTACT_PATH, build_contact(product))
    write_text(SPONSORSHIP_PATH, build_sponsorship(product, stats))
    write_text(EXPLAINER_PATH, build_explainer(product))
    write_text(INDEX_PATH, index)
    write_text(RESULTS_PATH, results_page)
    write_text(DASHBOARD_PATH, dashboard)
    write_text(EXPLORE_PATH, explore)
    write_text(PILOT_OUTPUT_PATH, pilot_page)
    write_text(ROBOTS_PATH, build_robots())
    write_text(SITEMAP_PATH, build_sitemap())

    print(
        "wrote KeyAI public site: "
        f"{stats['ledger_rows']} ECDLP ledger rows, "
        f"{verified_index['counts']['researchos_rows']} ResearchOS ledger rows, "
        f"{len(decisions['routes'])} decision routes, "
        f"{len(formal['critical_nodes'])} formal nodes, "
        f"{len(tasks)} task contracts, "
        f"{engine['counts']['selected_explorations']} bounded explorations, "
        f"pilot {pilot['status']}, sitemap {len(PUBLIC_PAGES)} pages"
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
