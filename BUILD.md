# Rebuild the preprint

[paper.tex](paper.tex) contains the manuscript, table and bibliography. The [PDF](paper.pdf) uses the unmodified [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) with the `preprint` option. This is an independent preprint. The choice of layout implies no submission, acceptance or endorsement.

## Build and inspect

Use Python 3.11 or later and [Tectonic](https://tectonic-typesetting.github.io/) on PATH. The reference build used Python 3.12 and Tectonic 0.17.0. Only the PDF checker needs the Python packages in [requirements.txt](requirements.txt). The mathematical checks described in [VERIFY.md](VERIFY.md) run independently of the typesetting tools.

From an unpacked release or checkout, verify the distributed files before rebuilding with `sha256sum -c SHA256SUMS` where available. Then run

~~~sh
python -m pip install -r requirements.txt
python -B build.py
python -B check_pdf.py
~~~

To keep the distributed PDF in place, use `python -B build.py --output rebuilt.pdf` and `python -B check_pdf.py rebuilt.pdf`. The script fixes the source date, builds in a temporary directory and replaces the output only after a successful build. TeX bundle and runtime changes can affect PDF bytes.

Expect 22 US Letter pages, an empty author field and zero checker flags. Inspect every page for the formula grouping, proof breaks, table and citations. The checker tests page geometry, text, font embedding, folios and metadata. It cannot establish mathematical correctness or catch every rendering error.

## Style and offline builds

The distribution omits the third-party style. By default [build.py](build.py) retrieves [jmlr2e.sty at the pinned revision](https://raw.githubusercontent.com/JmlrOrg/jmlr-style-file/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) into a temporary directory if the file is absent beside the source. It checks SHA-256 `a430a875d561235951800e4e21d2631e18ddf0b369646ec276f43ea5080f27c3` before compiling. Tectonic may download missing TeX resources on first use.

For offline use, populate the TeX cache once and save the exact style beside `paper.tex` with LF line endings. Run `python -B build.py --cached`. A different style digest stops the build. The upstream file retains its own notices. See [STYLE-LICENSE](STYLE-LICENSE) for the helper scripts and starter, and [NOTICE.md](NOTICE.md) for the manuscript and exclusions.

## Comparing editions

[paper.txt](paper.txt) is the unchanged v1.3 input for the former renderer. The [v1.3 release](https://github.com/Myles-Li/grpo-rollout-limits/releases/tag/v1.3) preserves that renderer and its PDF. In v1.4 the 16 numbered citation groups become 19 author–year entries. Groups 11 and 16 each cited multiple works. The manuscript retains equations (1)–(20), Theorems 1–4, Proposition 5 and Appendix A. The original data table is now Table 1. The verification disclosure precedes the references.
