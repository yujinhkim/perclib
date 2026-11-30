#!/usr/bin/env python3
"""Generate the statement-by-statement Critical LRP formalization tracker.

Proof status is read from the audited ledger, never inferred from build counts.
The statement text is extracted from the exact pinned PDF, not from a swarm report.
"""
from __future__ import annotations

import argparse
import hashlib
import html
import json
import re
import subprocess
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
PROJECT = ROOT.parent.parent
PDF = PROJECT / "attachments" / "i-want-you-to-ljpx" / "tom1.pdf"
LEDGER = ROOT / "docs" / "CRITICAL_LRP_COVERAGE.md"
WORK = ROOT / ".scratch" / "statement-dashboard"
RENDERED = (
    PROJECT / "results" / "critical-lrp-statements.html",
    ROOT / "docs" / "CRITICAL_LRP_STATEMENTS.html",
)
PDF_SHA256 = "c6fa1e85ebe807d99d03417030eb6b6b8e153bd4b357b60c4e6538cc921e22a3"
ROW = re.compile(
    r"^\| \*\*(I\.(\d)\.(\d+))\*\* \((\w+), supplied PDF p\. (\d+)\) \| "
    r"\*\*(FULL|PARTIAL|NOT FORMALIZED)\*\* \| (.*) \|$"
)
HEADING = re.compile(r"(?m)(?<![^\n\f])(Definition|Lemma|Proposition|Theorem|Corollary) I\.(\d)\.(\d+)")
NEXT = re.compile(r"(?m)(?<![^\n\f])(?:Proof\b|Definition I\.|Lemma I\.|Proposition I\.|Theorem I\.|Corollary I\.|Remark I\.)")


def commit() -> str:
    return subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()


def rows() -> list[dict]:
    result = []
    for line in LEDGER.read_text().splitlines():
        match = ROW.match(line)
        if match:
            source_id, section, number, kind, page, status, notes = match.groups()
            result.append({"id": source_id, "section": int(section), "number": int(number),
                           "kind": kind, "page": int(page), "status": status, "notes": notes})
    assert len(result) == 75, f"Expected 75 statement rows, got {len(result)}"
    result.sort(key=lambda r: (r["section"], r["number"]))
    return result


def extract_statements(data: list[dict]) -> str:
    WORK.mkdir(parents=True, exist_ok=True)
    # Do not use `\b` here: the PDF includes private-use/variation characters
    # between some statement numbers and the following whitespace or parenthesis.
    raw_path = WORK / "paper-raw.txt"
    subprocess.run(["pdftotext", "-raw", str(PDF), str(raw_path)], check=True)
    text = raw_path.read_text()
    matches = list(HEADING.finditer(text))
    pages = [0]
    pages.extend(m.end() for m in re.finditer("\f", text))
    import bisect
    for row in data:
        prefix = f"{row['kind']} {row['id']}"
        candidates = [m for m in matches
                      if re.match(re.escape(prefix) + r"(?![\dA-Za-z])", text[m.start():])
                      and bisect.bisect_right(pages, m.start()) == row["page"]]
        assert candidates, f"Statement heading not found at audited PDF page: {row['id']}"
        start = candidates[0]
        end = NEXT.search(text, start.end())
        assert end is not None, f"No statement ending found for {row['id']}"
        body = text[start.start():end.start()].strip()
        body = re.sub(r"([A-Za-z])[-‐‑]\s*\n\s*([a-z])", r"\1\2", body)
        body = body.replace("\u00ad", "").replace("\f", "\n")
        body = re.sub(r"\n[ \t]*(?=\n)", "", body)
        body = re.sub(r"\n{3,}", "\n\n", body).strip()
        row["statement"] = body
        first = body.splitlines()[0]
        title = re.match(re.escape(prefix) + r"\s*\((.*?)\)\.?", first)
        row["title"] = title.group(1).strip() if title else row["kind"]
        assert len(body) >= len(prefix), f"Empty statement body for {row['id']}"
    return text


def validation() -> tuple[str, bool, str]:
    import sys
    sys.path.insert(0, str(ROOT / "scripts"))
    import update_critical_lrp_dashboard as current
    digest = current.validation_digest()
    path = ROOT / ".scratch" / "verification" / "current-validated-state.json"
    marker = json.loads(path.read_text()) if path.exists() else {}
    matched = current.snapshot_validated(
        marker, digest,
        (ROOT / ".scratch" / "verification" / "current-build.log").read_text(),
        (ROOT / ".scratch" / "verification" / "current-production-axiom-summary.log").read_text(),
        (ROOT / ".scratch" / "verification" / "current-python-tests.log").read_text(),
        (ROOT / ".scratch" / "verification" / "current-guards.log").read_text(),
    )
    return digest, matched, marker.get("verified_at", "not recorded")


def inline_metadata(text: str) -> str:
    escaped = html.escape(text)
    return re.sub(r"`([^`\n]+)`", r"<code>\1</code>", escaped)


def render(data: list[dict], source_sha: str) -> str:
    counts = Counter(row["status"] for row in data)
    revision = commit()
    digest, matched, verified_at = validation()
    generated = datetime.now(timezone.utc).isoformat()
    palette = {"FULL": "#147a55", "PARTIAL": "#ae6700", "NOT FORMALIZED": "#a3333d"}
    parts = ["""<!doctype html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>Critical long-range percolation I — formalization tracker</title>
<style>
:root { color-scheme: light; --ink:#17202a; --muted:#526070; --line:#dce3eb; --paper:#f5f7fa; }
* { box-sizing:border-box; }
body { margin:0; color:var(--ink); font:16px/1.55 system-ui,-apple-system,"Segoe UI",sans-serif;
  background:var(--paper); }
main { max-width:1380px; margin:auto; padding:2rem 1.2rem 4rem; }
h1 { font-size:clamp(1.65rem,3.2vw,2.7rem); line-height:1.15; margin:.3rem 0 1rem; }
h2 { margin-top:2.5rem; } h3 { margin:0; font-size:1.1rem; } h4 { margin:.2rem 0 .65rem; }
a { color:#135b9c; } .muted { color:var(--muted); } .hero,.notice,.card,.controls {
  background:#fff; border:1px solid var(--line); border-radius:12px; padding:1rem 1.2rem; }
.hero { border-top:5px solid #24558a; } .notice { border-left:5px solid #a3333d; margin:1rem 0; }
.cards { display:grid; grid-template-columns:repeat(auto-fit,minmax(175px,1fr)); gap:.8rem; margin:1rem 0; }
.card strong { display:block; font-size:2rem; line-height:1.1; }
.meta { display:grid; gap:.25rem; overflow-wrap:anywhere; }
.controls { position:sticky; top:0; z-index:2; margin:1.2rem 0; display:flex; flex-wrap:wrap;
  gap:.7rem; align-items:center; box-shadow:0 4px 18px #17202a0c; }
.controls input[type=search] { flex:1 1 310px; padding:.55rem .7rem; font:inherit;
  border:1px solid #b9c5d2; border-radius:7px; }
.controls button { padding:.5rem .75rem; border:1px solid #b9c5d2; border-radius:7px;
  background:white; cursor:pointer; font:inherit; }
.statement { background:white; border:1px solid var(--line); border-radius:12px;
  padding:1rem 1.2rem; margin:1rem 0; }
.statement > header { display:flex; gap:.8rem; flex-wrap:wrap; align-items:center; justify-content:space-between; }
.badge { display:inline-block; border-radius:999px; color:white; font-weight:700;
  font-size:.8rem; padding:.2rem .65rem; white-space:nowrap; }
.source-grid { display:grid; grid-template-columns:minmax(0,1fr) minmax(0,1fr);
  gap:1rem; margin-top:1rem; }
pre { white-space:pre-wrap; overflow-wrap:anywhere; font:15px/1.5 "Cambria Math",Georgia,serif;
  margin:0; padding:.8rem; background:#f3f6fa; border-radius:8px; }
.gap { color:var(--ink); } code { font-family:ui-monospace,SFMono-Regular,Consolas,monospace;
  font-size:.9em; overflow-wrap:anywhere; }
.section-jump { border-top:2px solid #24558a; padding-top:.5rem; }
.gray { color:var(--muted); font-size:.9rem; }
[hidden] { display:none !important; }
@media (max-width:850px) { .source-grid { grid-template-columns:1fr; } main { padding:1rem .6rem; } }
@media print { body { background:white; } .controls { display:none; } .source-grid { grid-template-columns:1fr; }
  .statement { break-inside:avoid; } }
</style></head><body><main>"""]
    parts.append("<header class='hero'><div class='muted'>Experiments in formal mathematics · Lean verified snapshot</div>"
                 "<h1>Critical long-range percolation I</h1>"
                 "<p><strong>Tom Hutchcroft — High effective dimension</strong></p>"
                 "<p>This tracker lists all 75 audited definitions, theorems, lemmas, propositions and "
                 "corollaries in the supplied 104-page paper, with their paper statements and current "
                 "formalization status. It is not an assertion that the whole paper is complete.</p>"
                 "<p><a href='https://arxiv.org/abs/2508.18807v1'>Paper at arXiv</a> · "
                 "<a href='CRITICAL_LRP_COVERAGE.md'>Audited Lean ledger</a> · "
                 "<a href='CRITICAL_LRP_DASHBOARD.md'>Campaign dashboard</a></p></header>")
    parts.append("<div class='notice'><strong>Partial does not mean “mostly proved.”</strong> "
                 "It records a precisely described missing source-domain case, model input or proof step. "
                 "Some FULL rows are conditional or have open non-vacuity/model-instantiation obligations. "
                 "Build success and axiom counts do not by themselves promote a row.</div>")
    labels = {"FULL": "FULL — source statement formalized", "PARTIAL": "PARTIAL — inputs or scope remaining",
              "NOT FORMALIZED": "NOT FORMALIZED — no source-result statement established"}
    parts.append("<div class='cards'>")
    for status in labels:
        parts.append(f"<div class='card' style='border-top:4px solid {palette[status]}'>"
                     f"<strong>{counts[status]}</strong>{html.escape(labels[status])}</div>")
    parts.append("</div>")
    parts.append("<section class='meta'><h2>Evidence snapshot</h2>" +
                 f"<div>Lean proof revision: <code>{html.escape(revision)}</code></div>" +
                 f"<div>Lean source digest: <code>{html.escape(digest)}</code></div>" +
                 f"<div>Validation matched to this source snapshot: <strong>{html.escape(str(matched))}</strong></div>" +
                 f"<div>Validation record time: <code>{html.escape(verified_at)}</code></div>" +
                 "<div>Checks are recorded locally; this page does not claim a GitHub CI pass or an "
                 "independent source-fidelity audit beyond the cited ledger.</div>" +
                 f"<div>Paper SHA-256: <code>{html.escape(source_sha)}</code></div>" +
                 f"<div>Page generated: <code>{html.escape(generated)}</code></div>" +
                 "<div>Dashboard generation is a local, reproducible snapshot, not a live background service.</div></section>")
    parts.append("<div class='controls'><input id='search' type='search' "
                 "placeholder='Search theorem number, statement, page, or Lean declaration' aria-label='Search statements'>"
                 "<button type='button' data-filter='ALL'>All</button>"
                 "<button type='button' data-filter='FULL'>Full</button>"
                 "<button type='button' data-filter='PARTIAL'>Partial</button>"
                 "<button type='button' data-filter='NOT FORMALIZED'>Not formalized</button>"
                 "<button type='button' id='incomplete'>Needs work</button>"
                 "<output id='count'>75 / 75 statements</output></div>")
    section_titles = {
        1: "Model assumptions, main results and critical regimes",
        2: "Background, connectivity inequalities and Tauberian theory",
        3: "Volume distributions and Tauberian consequences",
        4: "Finite-cluster moments and the bootstrap",
        5: "Spatial regularity and superprocess limits",
    }
    last_section = None
    for row in data:
        if row["section"] != last_section:
            if last_section is not None:
                parts.append("</section>")
            last_section = row["section"]
            parts.append(f"<section><h2 class='section-jump'>Section I.{last_section}: "
                         f"{html.escape(section_titles[last_section])}</h2>")
        pdf_url = f"https://arxiv.org/pdf/2508.18807v1#page={row['page']}"
        first = html.escape(row["statement"].splitlines()[0])
        status = row["status"]
        content = f"{row['id']} {row['title']} {row['statement']} {row['notes']}".lower()
        parts.append(
            f"<article class='statement' id='{row['id']}' data-status='{status}' "
            f"data-search='{html.escape(content, quote=True)}'>"
            f"<header><h3>{row['id']} · {html.escape(row['title'])}</h3>"
            f"<span class='badge' style='background:{palette[status]}'>{status}</span></header>"
            f"<p class='muted'>{html.escape(first)}</p>"
            "<div class='source-grid'><section><h4>What the paper states</h4>"
            f"<p class='gray'>{row['kind']} {row['id']}, <a href='{pdf_url}'>PDF page {row['page']}</a>. "
            "Text below is extracted from the exact supplied PDF.</p>"
            f"<pre>{html.escape(row['statement'])}</pre></section>"
            "<section><h4>Current formalization and remaining input</h4>"
            f"<p class='gap'>{inline_metadata(row['notes'])}</p>"
            f"<p class='gray'>Classification from the current source-fidelity ledger: <strong>{status}</strong>.</p>"
            "</section></div></article>"
        )
    parts.append("""</section><section class='notice'><h2>Rebuilding this tracker</h2>
<p>To update it after reviewing and integrating new proofs, first update
<code>docs/CRITICAL_LRP_COVERAGE.md</code> from the audited statements. Then refresh the
source-matched validation record and run:</p>
<pre><code>cd .scratch/critical-lrp-orchestration
python3 scripts/build_critical_lrp_statement_page.py
python3 scripts/build_critical_lrp_statement_page.py --check</code></pre>
<p>Only independently rebuilt and reviewed integrated results may change a status.</p>
</section></main>
<script>
(() => {
  const cards = [...document.querySelectorAll('.statement')];
  const search = document.getElementById('search');
  const count = document.getElementById('count');
  let filter = 'ALL';
  const apply = () => {
    const query = search.value.trim().toLowerCase();
    let visible = 0;
    cards.forEach(card => {
      const state = card.dataset.status;
      const correct = filter === 'ALL' || filter === state ||
                      (filter === 'INCOMPLETE' && state !== 'FULL');
      const terms = card.dataset.search + ' pdf page ' + card.querySelector('a').textContent;
      const show = correct && terms.includes(query);
      card.hidden = !show;
      if (show) visible++;
    });
    count.value = visible + ' / ' + cards.length + ' statements';
  };
  search.addEventListener('input', apply);
  document.querySelectorAll('[data-filter]').forEach(button => {
    button.addEventListener('click', () => { filter = button.dataset.filter; apply(); });
  });
  document.getElementById('incomplete').addEventListener('click', () => {
    filter = 'INCOMPLETE'; apply();
  });
  apply();
})();
</script></body></html>
""")
    return "\n".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="check generated HTML without changing it")
    args = parser.parse_args()
    source_sha = hashlib.sha256(PDF.read_bytes()).hexdigest()
    assert source_sha == PDF_SHA256, "Paper is not the pinned source"
    data = rows()
    extract_statements(data)
    document = render(data, source_sha)
    # Idempotence is about source evidence, not a new wall-clock value each second.
    stamp = re.search(r"Page generated: <code>([^<]+)</code>", document)
    if RENDERED[-1].exists() and stamp:
        prior = re.search(r"Page generated: <code>([^<]+)</code>", RENDERED[-1].read_text())
        if prior:
            document = document[:stamp.start(1)] + prior.group(1) + document[stamp.end(1):]
    changed = 0
    for destination in RENDERED:
        output = document
        if not destination.is_relative_to(ROOT):
            output = output.replace(
                "'CRITICAL_LRP_COVERAGE.md'",
                "'../.scratch/critical-lrp-orchestration/docs/CRITICAL_LRP_COVERAGE.md'",
            ).replace(
                "'CRITICAL_LRP_DASHBOARD.md'",
                "'../.scratch/critical-lrp-orchestration/docs/CRITICAL_LRP_DASHBOARD.md'",
            )
        destination.parent.mkdir(parents=True, exist_ok=True)
        if not destination.exists() or destination.read_text() != output:
            changed += 1
            if args.check:
                raise SystemExit(f"Stale statement page: {destination}")
            destination.write_text(output)
    if changed:
        assert not args.check
        print(f"Updated {changed} statement pages at {commit()}: 75 statements")
    else:
        print("Statement pages are current; --check changed nothing.")


if __name__ == "__main__":
    main()
