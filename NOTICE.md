# Scope and attribution

The project-level notice identifies this work collectively. No statement of personal authorship or endorsement is made. The licenses apply only to rights the contributors hold.

| Material | Terms |
| --- | --- |
| Original code in Limits.lean, recipe.py, check.py, stress.py, quota.py, build.py, experiment/*.py and experiment/Batch.lean, including code comments | [MIT](LICENSE). Retain the notice and permission text in copies or substantial portions. |
| Original text in paper.txt, paper.pdf, README.md, VERIFY.md, experiment/README.md and this notice, original selection and presentation of result tables | [Creative Commons Attribution 4.0 International](https://creativecommons.org/licenses/by/4.0/), [legal code](https://creativecommons.org/licenses/by/4.0/legalcode.en) |
| Facts, mathematical results, raw numerical values including experiment/*.csv, hashes and machine diagnostics | No additional ownership claim. Any pre-existing third-party rights remain with their holders. |
| STIX font subsets in the rendered PDF | Original rights and [SIL Open Font License 1.1](https://openfontlicense.org/open-font-license-official-text/). See LICENSE_STIX in the Matplotlib 3.10.6 font distribution. The font files are external build inputs. |
| Citations, external articles, software, names and links | Original terms retained. No upstream repository, model, data, paper, runtime or library is bundled. |

For attribution give “How many rollouts can a standardized binary update spare?”, Rollout Limits for Binary GRPO, v1, December 2026. For the additional experiment cite “Binary GRPO on two-digit addition”, [Rollout Limits for Binary GRPO](https://github.com/Myles-Li/grpo-rollout-limits), repository v1.1, December 2026. Include the link to the original distribution if supplied, retain relevant notices, link the applicable license and identify changes. Please retain the method attribution in Section 16 and distinguish any modified results from the original draft.

The programs implement the displayed formulas and include regression cases from the project's initial screening. They use Python's standard library, [Lean](https://github.com/leanprover/lean4), [Mathlib](https://github.com/leanprover-community/mathlib4), [ReportLab](https://www.reportlab.com/opensource/) and the classic STIX fonts distributed by [Matplotlib](https://github.com/matplotlib/matplotlib/tree/v3.10.6/lib/matplotlib/mpl-data/fonts/ttf). The training supplement uses [PyTorch](https://github.com/pytorch/pytorch/blob/main/LICENSE) as an optional external dependency. The reference observations are numerical results from a project-specific GPU review. Only measurements for this experiment are included. The portable scripts implement the reviewed protocol and recheck the original tables. The synthetic inputs enumerate pairs of integers. No external program source, third-party datasets, model weights or training examples are bundled.
