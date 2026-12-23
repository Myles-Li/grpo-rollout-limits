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

The first method is the tested one. No compiled file for this proof is used. Each named theorem or lemma of Limits.lean has a corresponding `#print axioms`. The expected output is [lean.txt](lean.txt). The 46 declarations use only the standard axioms propext, Classical.choice and Quot.sound. There are no admissions or new axioms. This records elaboration and kernel checking via Lean, with no separate external kernel replay.

## Finite independent draws

Use the same Lean environment as above. From the archive root run the following in Bash. Python 3.10 or later suffices. The script prints a single source stream with the union of the imports, the unchanged body of Limits.lean and then the body of IID.lean. Each section closes before the next file. This avoids a dependency on a previously compiled local proof.

~~~sh
set -eo pipefail
python -B compose.py | lean -j1 --stdin > verification.log
cat lean.txt iid-lean.txt | diff -u - verification.log
python -B check_iid.py
~~~

The [additional output](iid-lean.txt) has 103 named proofs. Their dependency reports use only the same three standard axioms. The combined run checks all 46 original paper proofs too. A separate module build in a writable extraction is also possible with `lean -j1 -o Limits.olean Limits.lean` followed by `LEAN_PATH=".:${LEAN_PATH}" lean -j1 IID.lean` on a Unix system with the given dependencies. The single-stream check is the reference procedure.

[IID.lean](IID.lean) uses finite sums over arbitrary finite types and real masses. In namespace `BinaryIID`, `Law` specifies one answer's nonnegative normalized mass, Boolean label and arbitrary real score. `Law.law` multiplies the masses of a list indexed by Fin n. The answer can encode both reward and score. Within an answer these may be dependent. The complete draws are iid. A `Rule g` has a finite positive support of sizes from 2 to g with fixed probabilities summing to one. Its table is zero on pure cells. Values off support have no effect. The outer size sum in `Rule.expectation` enforces independence from responses. In `ExactMean` and `Budget` the same rule is quantified against every finite law. This enforces a single size law and weight table across difficulties.

| Claim | Where to check | What is derived |
| --- | --- | --- |
| Sampling and (4) | Law.integrate, counts, cellMoment, conditional, literal, groupFirst, groupSecond, Rule.mean, varianceFormula | Induction integrates any quadratic of a class-weighted score sum with a shift and a count test. Fixing coefficients separately on each count gives the moments of the actual half-weighted contrast. The variance splits into the weight term and two class-noise terms. |
| Empty classes | Law.unnormalize, Rule.edgeVariance | Zero class mass forces every corresponding summand to vanish. Unnormalized identities hold even on impossible events. Conditional ratios are asserted only for events of positive mass. At p = 0 or 1 the update has zero variance. |
| Sampling without replacement | jointMass, Law.joint, jointCell, conditionalCount, Rule.jointObserve, conditionalCell, sizeIndependent, marginal | Summing the prefix and suffix counts of a product law gives the binomial full count times the hypergeometric prefix row. Mixing independent sizes gives the joint law on triples. Conditioning on a positive-mass full count leaves the size law unchanged. This coupling does not require generating a suffix. |
| (5) and the peak | Rule.weights_eq, rows_iff, forced, support_gt | The score equal to the label tests every interior p. Polynomial identification gives each row, including rows that can be null at an endpoint. A saturated row forces every compatible positive-mass cell to the cap. At a nonzero saturated count k both pure outcomes are forbidden, so each supported size exceeds max(k,G−k). |
| (6) | Rule.cross, excess | The mixed product with any test of the full count integrates to the corresponding product with the target. Exact mean preservation therefore adds exactly the expected squared weight discrepancy to the target weight variance. This identity concerns weights. The two class terms in (4) remain necessary. |
| Testing (1) | Rule.budget_iff, centered_iff | At each interior p, the label score and a symmetric sign on either class isolate three necessary inequalities. Nonnegative class variances make them sufficient. Subtracting the overall mean from every score preserves each realized update. Requiring centered test scores is equivalent for the universal comparison. Score centering does not follow from independence. |
| Even strict-cap bound | Rule.halfCost, gapBound, observedWalk, fullWalk, strictIID | From the size and table conventions, cap, exact mean and work-normalized variance inequality alone, derive the hypotheses of Rollout.strictCeiling for even G ≥ 4 and η ≥ 0. The proof only needs an upper cap and zero endpoint weights. It applies in particular to the nonnegative tables of the paper. |

The score is an input, with no assumption that it is a derivative of a policy. The finite tests suffice for the **necessary** upper bound in any larger class of laws that contains them. Lean does not develop integration on infinite answer spaces, verify a score-function identity for a differentiable model, or formalize the matching construction, the odd-size and slack regimes or all the asymptotic estimates. Exact arithmetic applies to a single frozen-policy update. Expected work times variance is a comparison criterion. Exact budget exhaustion, batch dependence and learned policy quality require additional analysis.

### What breaks the argument

`Oracle.pointwise` and `Oracle.noFixed` use the actual four-answer GRPO reference. Give mixed groups weight one, pure groups zero. An oracle knowing p uses two answers with probability (2−√3)(1−2b)/(1−b), where b = p(1−p), and four otherwise. It matches the mean at every p using a different size law. Freeze any one of those laws and exactness over all difficulties fails. With two correct answers in the full group the observed pair can be pure. That is impossible under saturation for one fixed universally exact rule. The example makes no variance or feasibility claim for training with an estimated p.

[check_iid.py](check_iid.py) independently enumerates five-atom lists of length five, including one impossible atom, with sizes 2, 3 and 5 and five success rates. It tests the moment, count and squared discrepancy identities by exact fractions. Additional controls cover duplicated labels, independent labels with a shared score sign, stopping when the first pair is mixed, a rational target with p-dependent allocation, and the four-answer oracle using arithmetic in the basis 1, √3. See [reference output](iid-examples.txt). These diagnostics do not enter the proof.

## What Limits.lean proves

All names are in namespace Rollout. Use the declaration signatures to audit the precise assumptions.

| Paper | Lean declarations | Boundary |
| --- | --- | --- |
| (5) and peak | odds_eval, ident, peak | Equivalence on the whole real unit interval and forced values for every positive cell of a saturated probability row. The finite representation is derived in IID.lean. |
| (4) | splitVariance, allDirections, moveCenter | Algebra after conditioning, and equivalence of a three-coefficient comparison to testing all score gaps and nonnegative class variances. IID.lean derives the input moments for finite answer laws. |
| (7) | rare, fixedEight, occupation | Weighted Cauchy inequality under the first-order mean and noise inequalities, a finite contradiction and algebraic rearrangement. The limit as p tends to zero is on paper. |
| Sections 4–6 | moments, scaledMoments, flatPoint, localBound, transfer, singleTest, massBound, series, strictSaving, strictCeiling | A finite all-distribution square-root upper estimate for a saturated peak under the joint-law representation below. The centered Bernoulli recursion has its second and fourth moments proved by induction. The lower variance estimates of Section 4 are outside this declaration. |
| Sections 7–10 | rowFeasible, weightedSquare, correctedRow, integrated, retention, dyadic, dyadicSaving | Exact repair, its weighted second-moment inequality, integration of conditional bounds, a class-retention inequality, a telescoping dyadic sum and a saving per scale. The deletion and concentration estimates used to meet their hypotheses are analytic arguments in the paper. |
| Theorems 2–4 | fifth, softTail, jointTransfer, fairCompletion, windowFifth | Moment truncation, likelihood transfer under a pointwise domination assumption, conditional deficit after fair completion and the fifth-power step. The likelihood and lattice mass bounds, selection and summation of scales, and the full joint equivalence remain outside Lean. |
| Proposition 5 | shortError, finiteRecipe, explicitSlack, explicitClass | Given the three local second-moment estimates, shortError proves the factor 1568. finiteRecipe constructs a repair satisfying every row and the gap inequality from feasibility and the integrated bound. The slack and class inequalities check the numerical constants separately. The analytic input estimates and their assembly into the original experiment are on paper. |
| Section 14.1 | quotaRow, quotaVariance | Conditional first and second moments from exchangeable diagonal and off-diagonal inputs and the variance identity after mixing. The prefix stopping symmetry, Wald comparison and independence of potential groups are on paper. |
| Variants | scaling, stratified | Rescaling identities and the between-size term. No claim about optimizer dynamics or training performance. |

## Reading strictCeiling

For the even strict case let g=G, k=G/2, L=√G (this **local** L is not the logarithm in Theorem 1), m=floor(L/2), C=2(1+η). Choose cells (n,j,k′) with supported n, 0≤j≤n, 0≤k′≤G. Zero-probability latent completions can be retained. W=w(n,j), H=h_G(k′), X=(2k′−G)/L, x=(2j−n)/L, R=G−n and D=floor(R/(2L)). H here denotes the full random weight. The indexing below keeps the variables of the Lean statement explicit.

1. U at full count l gives the observed pair (n,j) mass q_n A_{n,l}(j), split over the dummy copies k′ with positive Binomial(G,1/2) masses. Only W enters that row computation. Every balanced-compatible pair then has positive row mass on every duplicate, as required by compatible.
2. Q is a reference cell law at fair labels. P i is the actual prefix and full-count law at 1−2p=(i+1)/L. The assumptions full and sub express their marginal centered walks against arbitrary real test functions. The assumption same records the unchanged distribution of omission blocks. The remaining block constraints express rounding and the allowed sizes.
3. The equality mean repeats equality at each test in scaled-deficit units. The input vb is the gap-variance comparison in those units with factor C, using c≥G/2 from the peak and zero endpoint weights. The conclusion is E R ≤ 2L(2(4·64C+1)+1). The theorem accommodates any finite number of sizes and cells.

The `U` copies are a device for testing a row. Their second coordinate is a dummy, while the second coordinate under `jointProb` is the actual full count. The two objects must not be interchanged. In IID.lean the resulting estimate is G−E N ≤ 2√G·(2·(4·64·2·(1+η)+1)+1). This gives an order bound at fixed η. The numerical factor is deliberately loose. The peak argument also rules out every supported size at or below G/2. This statement covers every even G ≥ 4. For G = 2 only the reference size is admissible.

## Training supplement

The 46 declarations above are unchanged. Independently run `lean -j1 --stdin < experiment/Batch.lean` in the same environment. [Batch.lean](experiment/Batch.lean) checks the batch counts, the real-valued restoration identity after a short row is elevated, the expected batch mean, the implication of the raw mixture variance bound for independent fixed counts, and the signed class-sum reduction. [Batch log](experiment/batch-lean.txt) lists the five additional declaration dependencies. The first uses no axioms. The others use only the standard axioms listed above. The finite-sample certificate itself is arithmetic in Python. The batch proofs assume the conditional moments, independence for variance addition and the probability interpretation given in Section 14. They do not verify the training code, floating-point execution, random generator quality or multi-step optimizer behavior.

[Experiment notes](experiment/README.md) distinguish the original 72 runs, the regeneration of their statistical summaries and the paired replays. The archived CSV checks have no training dependency.

## Two-token policy

Run `lean -j1 --stdin < experiment/Sequence.lean` in the same environment. [Sequence.lean](experiment/Sequence.lean) contains four finite identities in the AnswerPair namespace. [The log](experiment/sequence-lean.txt) lists only propext, Classical.choice and Quot.sound. These checks are separate from the 46 paper declarations and five batch declarations.

- `total` sums the product of normalized first-symbol and conditional second-symbol rows over arbitrary finite alphabets. `correct` picks the single target cell with a binary reward.
- `centered` assumes zero mean first score and zero conditional mean second score in each row. It proves zero mean for their sum under the joint weights. `failure` then computes the unnormalized score on all wrong sequences as the negative of the correct cell contribution. It uses no division by a possibly empty class.

The algebra is over real numbers. Interpreting normalized rows as probabilities also requires nonnegativity. Differentiating the log probabilities, justifying the input centering conditions, and verifying sampling, numerical training or the statistical intervals are outside these declarations. See the [two-token protocol and reproduction commands](experiment/autoregressive.md). The original paper predates both supplements. The v1.2 revision corrected the author list for Zhou et al. (reference [3] in the [legacy text](paper.txt)) and distinguished the later training evidence. The v1.4 PDF uses author–year citations and places the disclosure before the bibliography. The mathematical text is unchanged.

## Python and typesetting

The commands in [README](README.md) work from a clean extraction. Certificates use exact integer square root enclosures for radicals. A lower or upper endpoint of an enclosure is a bound on the exact repaired weight. The prescribed short tables in check.py sometimes use the lower endpoint as their actual weight. The certificate checks the sign of the variance difference on the entire interval, with repeated bisection if the initial Bernstein coefficients have mixed signs. Exhausting a subdivision limit would leave the sign undecided. The two negative examples instead have direct lower bounds on the variance ratio at one half. The toy and sampled tables use binary64 and are separate diagnostics.

The [current source](paper.tex) uses the official JMLR preprint style. Follow the [build and PDF checks](BUILD.md). From the repository root run `python -B build.py` and `python -B check_pdf.py` with the indicated dependencies. The reference output has 22 pages and no author field. Recheck the visible pages as well. The [plain-text source](paper.txt) is preserved verbatim from v1.3 for comparison. Its page breaks and citation numbers apply to the [earlier PDF](https://github.com/Myles-Li/grpo-rollout-limits/releases/download/v1.3/paper.pdf). The numbered equations, theorem and proposition numbers, section numbers and table values are unchanged. The typography change does not extend the formal proof.

Run `sha256sum -c SHA256SUMS` before rebuilding to verify the distributed files. The manifest excludes itself.
