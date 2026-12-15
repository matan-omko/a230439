#!/usr/bin/env python3
"""Build the three static pages and copy the proof with Python 3.8+.

Use python3 docs/build.py [--values PATH] [--out DIR].
The theorem statement is checked against the Typst source of the proof,
and the first values are checked against the recorded small-case tests.
"""
import argparse
import csv
import html
import re
import shutil
import sys
from decimal import Decimal, getcontext
from pathlib import Path

# Repository links, including the Lean theorem map.
REPO_URL = "https://github.com/matan-omko/a230439/blob/main"
REPO_ROOT_URL = REPO_URL.split("/blob/")[0]

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROOF_SRC = ROOT / "paper" / "proof.typ"
PROOF_PDF = ROOT / "paper" / "IndexOne-proof.pdf"
SANITY = ROOT / "lean" / "numerics" / "sanity.txt"
FOLD_LOG = ROOT / "lean" / "numerics" / "Fold.log"
LEAN_AUDIT = ROOT / "lean" / "verification.txt"

# --------------------------------------------------------------------------
# Sources and checks
# --------------------------------------------------------------------------


def need(cond, msg):
    if not cond:
        sys.exit(f"build.py: {msg}")


SRC = PROOF_SRC.read_text(encoding="utf-8")
for frag in ("there is a unique positive solution $rho$ of $M(rho)=1$",
             "lambda = 1/rho, quad c = (2 E(rho)^2)/(M'(rho)) > 0",
             "abs(F(n)/lambda^n - c) <= C theta^n",
             "1.748648520 < lambda < 1.7486485248",
             "z G(z) + (2 z E(z)^2)/(1-M(z))"):
    need(frag in SRC, f"proof.typ no longer contains {frag!r}; review the overview text")
need("1.748648520 < lambda < 1.7486485248" in FOLD_LOG.read_text(encoding="utf-8"),
     "Fold.log does not report the eight-decimal enclosure")
AUDIT_TXT = LEAN_AUDIT.read_text(encoding="utf-8")
for decl in ("Seaweed.main_result", "Seaweed.dominant_pole"):
    need(f"'{decl}' depends on axioms: [propext, Classical.choice, Quot.sound]" in AUDIT_TXT,
         f"verification.txt does not show the standard axioms for {decl}")
LEAN_FILES = {
    "Seaweed.indexOnePairs": "lean/IndexOne/Pairs.lean",
    "Seaweed.indexOnePairs_succ": "lean/IndexOne/Pairs.lean",
    "Seaweed.F_rec": "lean/IndexOne/Counting.lean",
    "Seaweed.V_rec": "lean/IndexOne/Counting.lean",
    "Seaweed.irred_bound": "lean/IndexOne/Tiles.lean",
    "Seaweed.lower": "lean/IndexOne/Lower.lean",
    "Seaweed.root_exists": "lean/IndexOne/Radius.lean",
    "Renewal.exponential": "lean/IndexOne/Exponential.lean",
    "Seaweed.main_result": "lean/IndexOne/Asymptotics.lean",
    "Seaweed.dominant_pole": "lean/IndexOne/Pole.lean",
}
for decl, path in LEAN_FILES.items():
    short = decl.split(".")[-1]
    text = (ROOT / path).read_text(encoding="utf-8")
    need(re.search(rf"^(theorem|noncomputable def|def) {re.escape(short)}\b", text, re.M),
         f"{decl} not found in {path}")


def read_values(path):
    with open(path, newline="", encoding="utf-8") as f:
        rows = [(int(r["n"]), int(r["F"])) for r in csv.DictReader(f)]
    need([n for n, _ in rows] == list(range(1, len(rows) + 1)), "values.csv must list n = 1, 2, ... in order")
    return dict(rows)


def check_small(values):
    rec = {}
    for line in SANITY.read_text(encoding="utf-8").splitlines()[1:]:
        parts = line.split()
        rec[int(parts[0])] = int(parts[5])
    for n, v in rec.items():
        if n in values:
            need(values[n] == v, f"values.csv F({n}) = {values[n]} differs from sanity.txt {v}")
    return len(rec)


# --------------------------------------------------------------------------
# HTML helpers
# --------------------------------------------------------------------------

E_ = html.escape
PAGES = [("index.html", "Overview"), ("table.html", "Values"),
         ("reproduce.html", "Verification and reproduction")]


def repo(path):
    return f"{REPO_URL}/{path}"


def link(path, text):
    return f'<a href="{E_(repo(path))}">{text}</a>'


def page(fname, title, body, h1=True):
    cur = ' aria-current="page"'
    nav = "\n".join(f'<a href="{f}"{cur if f == fname else ""}>{t}</a>' for f, t in PAGES)
    head1 = f"<h1>{E_(title)}</h1>\n" if h1 else ""
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<title>{E_(title)} | A230439</title>
<link rel="stylesheet" href="katex/katex.min.css">
<link rel="stylesheet" href="style.css">
<script defer src="katex/katex.min.js"></script>
<script defer src="katex/contrib/auto-render.min.js"></script>
<script defer src="site.js"></script>
</head>
<body>
<header>
<p class="site"><a href="index.html">A230439</a> &middot; index-one pairs of compositions</p>
<nav>
{nav}
</nav>
</header>
<main>
{head1}{body}
</main>
<footer>
<p>Matan Sokolovsky &middot; <a href="{PROOF_PDF.name}">Proof (PDF)</a>
&middot; <a href="{E_(REPO_ROOT_URL)}">GitHub</a></p>
</footer>
</body>
</html>
"""


# --------------------------------------------------------------------------
# Pages
# --------------------------------------------------------------------------


def index_html(values):
    first = ", ".join(str(values[n]) for n in range(1, 13))
    nmax = max(values)
    return page("index.html", "Index-one pairs of compositions", f"""
<p class="author">Matan Sokolovsky</p>
<p class="links"><a href="{PROOF_PDF.name}">Proof (PDF)</a> &middot; {link("paper/proof.typ", "Typst source")}
&middot; {link("lean/README.md", "Lean formalization")} &middot; <a href="table.html">Values</a>
&middot; {link("code/README.md", "Code")} &middot; <a href="https://oeis.org/A230439">OEIS A230439</a></p>

<p class="lede">Let \\(F(n)\\) count the ordered pairs \\((a,b)\\) of compositions of \\(n\\) whose meander
graph is a single path. The sequence begins {first}, &hellip;</p>

<h2>The problem</h2>
<p>A composition \\(a\\) of \\(n\\) cuts \\(\\{{1,\\dots,n\\}}\\) into consecutive blocks. Let \\(\\sigma_a\\) be the
involution that reverses every block, \\(\\sigma_a(i)=s+e-i\\) for \\(i\\in[s,e]\\). The pair \\((a,b)\\) has
<em>index one</em> when \\(\\sigma_a\\sigma_b\\) is a single \\(n\\)-cycle, with fixed points counted as cycles.
Equivalently, draw the arcs \\(i\\)&ndash;\\(\\sigma_a(i)\\) above a line and \\(i\\)&ndash;\\(\\sigma_b(i)\\) below it:
the graph is one path through all \\(n\\) points. Index-one pairs are the Frobenius seaweed subalgebras
of \\(\\mathfrak{{sl}}_n\\).</p>

<h2>Main result</h2>
<p>From the proof, page 1:</p>
<div class="thm">
<p><strong>Theorem.</strong> For the explicit series \\(E\\) and \\(M\\) defined on page 2, there is a unique
positive solution \\(\\rho\\) of \\(M(\\rho)=1\\). Set</p>
<div class="eq">\\[\\lambda=\\frac1\\rho,\\qquad c=\\frac{{2E(\\rho)^2}}{{M'(\\rho)}}>0.\\]</div>
<p>There are constants \\(C\\ge0\\) and \\(0&lt;\\theta&lt;1\\) such that for every \\(n\\ge1\\),</p>
<div class="eq">\\[\\left|\\frac{{F(n)}}{{\\lambda^n}}-c\\right|\\le C\\theta^n.\\]</div>
<p>In particular \\(F(n)\\sim c\\lambda^n\\), and both \\(F(n)^{{1/n}}\\) and \\(F(n+1)/F(n)\\) tend to \\(\\lambda\\).
The generating function has no other singularity on \\(|z|=\\rho\\).</p>
</div>

<p>A <em>joint</em> is a pair of consecutive internal gaps cut in opposite rows. Splitting at the first joint
gives, with \\(G\\), \\(E\\), \\(M\\) counting irreducible pieces (page 2),</p>
<div class="eq">\\[\\sum_{{n\\ge1}}F(n)z^n=zG(z)+\\frac{{2zE(z)^2}}{{1-M(z)}}.\\]</div>

<p>The Lean theorem <code>Seaweed.main_result</code> proves \\(\\lambda&gt;87/50=1.74\\). A separate
outward-rounded integer computation, outside Lean, gives</p>
<div class="eq">\\[1.748648520&lt;\\lambda&lt;1.7486485248.\\]</div>

<h2>What is checked where</h2>
<ul>
<li>The theorem, the root equation and the bound \\(\\lambda&gt;1.74\\) are proved in Lean 4 with Mathlib, using only
the standard axioms. See <a href="reproduce.html">verification</a>.</li>
<li>The eight-decimal enclosure of \\(\\lambda\\) is a C++ computation with integer arithmetic, documented in
{link("lean/numerics/Fold.md", "Fold.md")}.</li>
<li>The <a href="table.html">values</a> of \\(F(n)\\) for \\(n\\le{nmax}\\) are separate computations and are not
inputs to the proof. The solver and the scripts that reconstruct them are in {link("code/README.md", "code/")}.</li>
</ul>
""", h1=False)


def table_html(values, nsmall):
    getcontext().prec = 30
    rows = []
    for n in sorted(values):
        v = values[n]
        ratio = "" if n == 1 else f"{Decimal(v) / Decimal(values[n - 1]):.10f}"
        rows.append(f'<tr><td class="num">{n}</td><td class="num">{v}</td><td class="num">{ratio}</td></tr>')
    nmax = max(values)
    return page("table.html", "Values of F(n)", f"""
<p>Exact values of \\(F(n)\\) for \\(1\\le n\\le {nmax}\\), from {link("data/values.csv", "data/values.csv")}.
The values for \\(n\\le100\\) match the <a href="https://oeis.org/A230439/b230439.txt">OEIS b-file</a>,
and those for \\(n\\le120\\) match an earlier independent computation. The values for \\(121\\le n\\le144\\) were
computed by the solver in {link("code/README.md", "code/")}: residues modulo several 21- and 24-bit primes, combined by
CRT through 140 and by the renewal-interval lift in {link("code/renewal.md", "code/renewal.md")} for 141 to 144, and
cross-checked against a separate run modulo 16777121, a prime not used in the reconstruction ({link("code/crt/144.16777121", "code/crt/144.16777121")}).
The values for \\(n\\le9\\) were checked by brute-force enumeration of all pairs.
The build also compares the first {nsmall} values with the independent small-case test
{link("lean/numerics/sanity.txt", "sanity.txt")}. Larger values are numerical evidence and are not used by the proof.</p>
<p class="note">The last column is the ratio \\(F(n)/F(n-1)\\), which tends to \\(\\lambda\\).</p>
<div class="scroll">
<table class="values">
<thead><tr><th>\\(n\\)</th><th>\\(F(n)\\)</th><th>\\(F(n)/F(n-1)\\)</th></tr></thead>
<tbody>
{chr(10).join(rows)}
</tbody>
</table>
</div>
""")


def reproduce_html():
    decls = "\n".join(
        f'<tr><td><code>{E_(d)}</code></td><td class="file">{link(p, E_(p.split("/")[-1]))}</td></tr>'
        for d, p in LEAN_FILES.items())
    return page("reproduce.html", "Verification and reproduction", f"""
<h2>Lean</h2>
<p>The project in {link("lean/README.md", "lean/")} targets Lean 4.19.0 and Mathlib v4.19.0. The main theorem
<code>Seaweed.main_result</code> is stated for <code>Seaweed.indexOnePairs n</code>, the number of ordered pairs of
arbitrary cut sets whose two block reversals have a product with a single orbit. It has no hypotheses.
<code>Seaweed.dominant_pole</code> proves the continuation of the generating function to a larger disk with one pole,
of order one. The sources contain no <code>sorry</code>, no <code>native_decide</code> and no custom axioms. The 925
finite witnesses for the lower bound are checked with <code>decide +kernel</code>.</p>
<pre>cd lean
lake update
lake exe cache get
lake build
lake env lean Audit.lean</pre>
<p>The audit prints the definitions, the theorem statements and their axioms,
<code>[propext, Classical.choice, Quot.sound]</code>. The recorded output of a clean sequential check is in
{link("lean/verification.txt", "verification.txt")}.</p>
<div class="scroll"><table class="lean">
<thead><tr><th>Declaration</th><th>File</th></tr></thead>
<tbody>
{decls}
</tbody></table></div>

<h2>Numerical checks</h2>
<p>These are separate from the Lean proof. Use Python 3 and a C++17 compiler with unsigned 128-bit integers.</p>
<pre>cd lean/numerics
python3 sanity.py
python3 coarse.py
python3 crosscheck.py
g++ -O3 -std=c++17 Fold.cpp -o fold
./fold</pre>
<ul>
<li><code>sanity.py</code> checks all ordered pairs through size 10 and the renewal counts against the first 16 values.</li>
<li><code>coarse.py</code> proves \\(1.74&lt;\\lambda&lt;1.76\\) with exact rational bounds.</li>
<li><code>crosscheck.py</code> compares the first 40 coefficients of \\(M\\) from two constructions.</li>
<li><code>Fold.cpp</code> checks \\(1.748648520&lt;\\lambda&lt;1.7486485248\\); its output is in
{link("lean/numerics/Fold.log", "Fold.log")}.</li>
</ul>

<h2>Values of F(n)</h2>
<p>The table is computed outside the proof by the modular solver in {link("code/README.md", "code/")}. From
<code>code/</code>, the exact values are rebuilt from the saved residues in under a second:</p>
<pre>cd code
python3 cert.py 140 crt 12
python3 lift.py 144
python3 verify.py 144</pre>
<p>The <a href="{E_(REPO_ROOT_URL)}/tree/main/code">code README</a> describes the algorithm, how to recompute the residues,
and measured costs.</p>

<h2>The proof and this site</h2>
<p>The proof can be regenerated with Typst 0.15 using <code>typst compile paper/proof.typ</code> (the figure
<code>paper/joint.pdf</code> is drawn by <code>paper/diagram.py</code>). The site is built by
{link("docs/build.py", "docs/build.py")}, which checks the quoted theorem against the Typst source before writing.</p>
<pre>python3 docs/build.py
python3 -m http.server 8000 --directory docs/_site</pre>
""")


CSS = """:root { --text: #1b1b1b; --muted: #5f5f5f; --line: #e2e2e2; --accent: #1f4f8a; --bg: #ffffff;
  --soft: #f6f6f3; }
* { box-sizing: border-box; }
html { -webkit-text-size-adjust: 100%; }
body { margin: 0; color: var(--text); background: var(--bg);
  font: 18px/1.62 "Iowan Old Style", "Palatino Linotype", Palatino, Georgia, "Times New Roman", serif; }
header, main, footer { max-width: 46rem; margin: 0 auto; padding: 0 1.25rem; }
header { padding-top: 1rem; padding-bottom: .7rem; border-bottom: 1px solid var(--line);
  font: 15px/1.5 system-ui, -apple-system, "Segoe UI", sans-serif; }
header .site { margin: 0 0 .35rem; color: var(--muted); }
header .site a { color: var(--text); text-decoration: none; font-weight: 600; }
nav a { margin-right: 1.1rem; white-space: nowrap; display: inline-block; }
nav a[aria-current] { color: var(--text); text-decoration: none; font-weight: 600; }
a { color: var(--accent); text-underline-offset: .15em; }
h1 { font-size: 2rem; line-height: 1.2; margin: 2.2rem 0 .4rem; font-weight: 600; letter-spacing: -.005em; }
h2 { font-size: 1.4rem; line-height: 1.3; margin: 3rem 0 .8rem; font-weight: 600; }
p, ul, ol, dl { margin: 0 0 1rem; }
li { margin: .25rem 0; }
.author { font-size: 1.15rem; margin: 2.2rem 0 .6rem; }
.links { font: 16px/1.6 system-ui, -apple-system, "Segoe UI", sans-serif; margin: 0 0 1.6rem; }
.lede { font-size: 1.08rem; }
.thm { margin: 1.2rem 0; padding: .1rem 0 .1rem 1rem; border-left: 3px solid var(--line); }
.thm p:last-child { margin-bottom: .4rem; }
.eq { margin: .6rem 0 1rem; }
.katex-display { margin: 0; overflow-x: auto; overflow-y: hidden; padding: .3rem 0; }
.katex { font-size: 1.06em; }
.note, footer { color: var(--muted); font-size: .92rem; }
footer { border-top: 1px solid var(--line); margin-top: 3.5rem; padding-top: .6rem; padding-bottom: 2.5rem; }
code, pre { font-family: ui-monospace, "SFMono-Regular", "DejaVu Sans Mono", monospace; font-size: .82em; }
pre { background: var(--soft); padding: .8rem 1rem; overflow-x: auto; border-radius: 3px; line-height: 1.45; }
table { border-collapse: collapse; margin: .4rem 0 1rem; font: 14.5px/1.45 system-ui, -apple-system, "Segoe UI", sans-serif; }
th, td { padding: .3rem .7rem; border-bottom: 1px solid var(--line); text-align: left; vertical-align: top; }
th { border-bottom: 1.5px solid var(--text); font-weight: 600; }
td.num { text-align: right; font-variant-numeric: tabular-nums; white-space: nowrap; }
td.file { color: var(--muted); font-size: .9em; }
table.lean td code { font-size: .85em; white-space: nowrap; }
.scroll { overflow-x: auto; -webkit-overflow-scrolling: touch; margin: 0 0 1rem; }
.scroll table { margin: .4rem 0; }
@media (max-width: 640px) {
  body { font-size: 17px; }
  header, main, footer { padding: 0 1rem; }
  h1 { font-size: 1.65rem; margin-top: 1.5rem; }
  h2 { font-size: 1.25rem; margin-top: 2.4rem; }
  .thm { padding-left: .7rem; margin-left: 0; }
  .katex { font-size: 1em; }
  .katex-display > .katex { font-size: .86em; }
  table { font-size: 13.5px; }
  th, td { padding: .28rem .5rem; }
}
"""

JS = r"""document.addEventListener("DOMContentLoaded", function () {
  if (typeof renderMathInElement !== "function") return;
  renderMathInElement(document.body, {
    delimiters: [{left: "\\[", right: "\\]", display: true}, {left: "\\(", right: "\\)", display: false}],
    ignoredTags: ["script", "noscript", "style", "textarea", "pre", "code"],
    throwOnError: false
  });
});
"""


def main():
    ap_ = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap_.add_argument("--values", default=str(ROOT / "data" / "values.csv"))
    ap_.add_argument("--out", default=str(HERE / "_site"))
    args = ap_.parse_args()

    values = read_values(args.values)
    nsmall = check_small(values)
    print(f"check: theorem text, enclosure, axiom report and {len(LEAN_FILES)} Lean declarations found")
    print(f"check: first {nsmall} values agree with sanity.txt")

    out = Path(args.out)
    out.mkdir(parents=True, exist_ok=True)
    files = {
        "index.html": index_html(values),
        "table.html": table_html(values, nsmall),
        "reproduce.html": reproduce_html(),
        "style.css": CSS,
        "site.js": JS,
        ".nojekyll": "",
    }
    for name, text in files.items():
        (out / name).write_text(text, encoding="utf-8")
    shutil.copytree(HERE / "katex", out / "katex", dirs_exist_ok=True)
    shutil.copy2(PROOF_PDF, out / PROOF_PDF.name)
    print(f"wrote {len(files)} files, the proof and katex/ to {out} ({len(values)} values, max n = {max(values)})")


if __name__ == "__main__":
    main()
