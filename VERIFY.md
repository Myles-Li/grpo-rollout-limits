# Reproduction and proof boundary

## Lean

Use Lean 4.36.0, commit 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9, with Mathlib revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 and its pinned dependencies. With the matching compiled dependencies already on LEAN_PATH, run in the extracted directory

~~~sh
lean --version
lean -j1 --stdin < Limits.lean
~~~

A portable alternative from a matching Mathlib checkout with its cached dependencies is

~~~sh
git rev-parse HEAD
lake env lean -j1 /absolute/path/to/Limits.lean
~~~

The first method is the tested one. No compiled file for this proof is used. Every named declaration has a corresponding `#print axioms`. The expected output is [lean.txt](lean.txt). The 46 declarations use only the standard axioms propext, Classical.choice and Quot.sound. There are no admissions or new axioms. This records elaboration and kernel checking via Lean, with no separate external kernel replay.

## What the file proves

All names are in namespace Rollout. Use the declaration signatures to audit the precise assumptions.

| Paper | Lean declarations | Boundary |
| --- | --- | --- |
| (5) and peak | odds_eval, ident, peak | Equivalence on the whole real unit interval and forced values for every positive cell of a saturated probability row. The hypergeometric representation of the rows follows on paper from iid labels. |
| (4) | splitVariance, allDirections, moveCenter | Algebra after conditioning, and equivalence of a three-coefficient comparison to testing all score gaps and nonnegative class variances. The underlying conditional moment formulas are supplied by the probability model. |
| (7) | rare, fixedEight, occupation | Weighted Cauchy inequality under the first-order mean and noise inequalities, a finite contradiction and algebraic rearrangement. The limit as p tends to zero is on paper. |
| Sections 4–6 | moments, scaledMoments, flatPoint, localBound, transfer, singleTest, massBound, series, strictSaving, strictCeiling | A finite all-distribution square-root upper estimate for a saturated peak under the joint-law representation below. The centered Bernoulli recursion has its second and fourth moments proved by induction. The lower variance estimates of Section 4 are outside this declaration. |
| Sections 7–10 | rowFeasible, weightedSquare, correctedRow, integrated, retention, dyadic, dyadicSaving | Exact repair, its weighted second-moment inequality, integration of conditional bounds, a class-retention inequality, a telescoping dyadic sum and a saving per scale. The deletion and concentration estimates used to meet their hypotheses are analytic arguments in the paper. |
| Theorems 2–4 | fifth, softTail, jointTransfer, fairCompletion, windowFifth | Moment truncation, likelihood transfer under a pointwise domination assumption, conditional deficit after fair completion and the fifth-power step. The likelihood and lattice mass bounds, selection and summation of scales, and the full joint equivalence remain outside Lean. |
| Proposition 5 | shortError, finiteRecipe, explicitSlack, explicitClass | Given the three local second-moment estimates, shortError proves the factor 1568. finiteRecipe constructs a repair satisfying every row and the gap inequality from feasibility and the integrated bound. The slack and class inequalities check the numerical constants separately. The analytic input estimates and their assembly into the original experiment are on paper. |
| Section 14.1 | quotaRow, quotaVariance | Conditional first and second moments from exchangeable diagonal and off-diagonal inputs and the variance identity after mixing. The prefix stopping symmetry, Wald comparison and independence of potential groups are on paper. |
| Variants | scaling, stratified | Rescaling identities and the between-size term. No claim about optimizer dynamics or training performance. |

## Reading strictCeiling

For the even strict case let g=G, k=G/2, L=√G (this **local** L is not the logarithm in Theorem 1), m=floor(L/2), C=2(1+η). Choose cells (n,j,k′) with supported n, 0≤j≤n, 0≤k′≤G. Zero-probability latent completions can be retained. W=w(n,j), H=h_G(k′), X=(2k′−G)/L, x=(2j−n)/L, R=G−n and D=floor(R/(2L)). H here denotes the full random weight. The indexing below keeps the variables of the Lean statement explicit.

1. U at full count l gives the observed pair (n,j) mass q_n A_{n,l}(j), split equally over the dummy copies k′. Only W enters that row computation. Every balanced-compatible pair then has positive row mass on every duplicate, as required by compatible.
2. Q is a reference cell law at fair labels. P i is the actual prefix and full-count law at 1−2p=(i+1)/L. The assumptions full and sub express their marginal centered walks against arbitrary real test functions. The assumption same records the unchanged distribution of omission blocks. The remaining block constraints express rounding and the allowed sizes.
3. The equality mean repeats equality at each test in scaled-deficit units. The input vb is the gap-variance comparison in those units with factor C, using c≥G/2 from the peak and zero endpoint weights. The conclusion is E R ≤ 2L(2(4·64C+1)+1). The theorem accommodates any finite number of sizes and cells.

Constructing these joint measures from the iid experiment, proving the combinatorial row formula and its marginal identities, and connecting the scaling to (1) are mathematical steps in the paper. The file does not assert the asymptotic theorems end to end. A useful next formalization target is a single finite count law supplying both row and walk identities.

## Training supplement

The 46 declarations above are unchanged. Independently run `lean -j1 --stdin < experiment/Batch.lean` in the same environment. [Batch.lean](experiment/Batch.lean) checks the batch counts, the real-valued restoration identity after a short row is elevated, the expected batch mean, the implication of the raw mixture variance bound for independent fixed counts, and the signed class-sum reduction. [Batch log](experiment/batch-lean.txt) lists the five additional declaration dependencies. The first uses no axioms. The others use only the standard axioms listed above. The finite-sample certificate itself is arithmetic in Python. The new proofs assume the conditional moments, independence for variance addition and the probability interpretation given in Section 14. They do not verify the training code, floating-point execution, random generator quality or multi-step optimizer behavior.

[Experiment notes](experiment/README.md) distinguish the original 72 runs, the regeneration of their statistical summaries and the paired replays. The archived CSV checks have no training dependency.

## Two-token policy

Run `lean -j1 --stdin < experiment/Sequence.lean` in the same environment. [Sequence.lean](experiment/Sequence.lean) contains four finite identities in the AnswerPair namespace. [The log](experiment/sequence-lean.txt) lists only propext, Classical.choice and Quot.sound. These checks are separate from the 46 paper declarations and five batch declarations.

- `total` sums the product of normalized first-symbol and conditional second-symbol rows over arbitrary finite alphabets. `correct` picks the single target cell with a binary reward.
- `centered` assumes zero mean first score and zero conditional mean second score in each row. It proves zero mean for their sum under the joint weights. `failure` then computes the unnormalized score on all wrong sequences as the negative of the correct cell contribution. It uses no division by a possibly empty class.

The algebra is over real numbers. Interpreting normalized rows as probabilities also requires nonnegativity. Differentiating the log probabilities, justifying the input centering conditions, and verifying sampling, numerical training or the statistical intervals are outside these declarations. See the [two-token protocol and reproduction commands](experiment/autoregressive.md). The original paper predates both supplements. Its revised final page corrects reference [3] and distinguishes the later training evidence. The mathematical text is unchanged.

## Python and typesetting

The commands in [README](README.md) work from a clean extraction. Certificates use exact integer square root enclosures for radicals. A lower or upper endpoint of an enclosure is a bound on the exact repaired weight. The prescribed short tables in check.py sometimes use the lower endpoint as their actual weight. The certificate checks the sign of the variance difference on the entire interval, with repeated bisection if the initial Bernstein coefficients have mixed signs. Exhausting a subdivision limit would leave the sign undecided. The two negative examples instead have direct lower bounds on the variance ratio at one half. The toy and sampled tables use binary64 and are separate diagnostics.

For the PDF use Python 3.12, ReportLab 4.4.9 and the STIXGeneral TTF files from Matplotlib 3.10.6. Run `python -B build.py`. The script uses the installed Matplotlib font directory or STIX_DIR set to its ttf folder. It reads UTF-8 paper.txt, where a line of three hyphens separates pages, the first line gives the running topic and the prefixes +, #, ##, *, @, | and = mark the title, headings, subtitle, centered displays, table rows and short entries. Braces following an underscore or caret denote subscripts or superscripts. The source date is fixed for a repeatable build. Check for missing glyph reports and negative free heights. The PDF should have 22 pages with an empty author field. The reference build used STIX_DIR. Font and runtime changes can alter PDF bytes.

Run `sha256sum -c SHA256SUMS` before rebuilding to verify the distributed files. The manifest excludes itself.
