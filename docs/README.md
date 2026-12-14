# Building the A230439 site

Run from the repository root with Python 3.8 or later. The generator uses only the standard library.

~~~sh
python3 docs/build.py
python3 -m http.server 8000 --directory docs/_site
~~~

Open [the preview](http://localhost:8000/). The site has three pages: the overview with the problem and the main theorem, the table of values, and the verification and reproduction notes.

## Sources and checks

- The overview quotes the theorem on page 1 of `paper/IndexOne-proof.pdf`. Before writing, the build checks that `paper/proof.typ` still contains the theorem, the generating function and the eight-decimal enclosure. If the proof changes, update the overview text and the fragments in `build.py` together.
- The build checks that `lean/verification.txt` reports the standard axioms for `Seaweed.main_result` and `Seaweed.dominant_pole`, and that every declaration linked from the verification page occurs in its indicated file.
- The table reads `data/values.csv` (columns `n,F`) and compares the first 16 values with `lean/numerics/sanity.txt`.
- `docs/katex/` contains KaTeX 0.19.1, the auto-render extension, woff2 fonts and the MIT license. Pages load all scripts, fonts and the PDF locally. Repository links use `REPO_URL` in `docs/build.py`.

## Publication

`--values PATH` selects another CSV and `--out DIR` selects another output directory. Publish the generated site only.

The workflow in `.github/workflows/pages.yml` runs `python3 docs/build.py` on pushes to `main` and publishes `docs/_site/`. The Pages source is **GitHub Actions**.
