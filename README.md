# Rollout limits for binary GRPO

When a model tries fewer answers per question, the same budget covers more questions. A hard question can then lose its only correct answer, leaving no contrast to learn from. How much can we cut while keeping the average update for each difficulty and limiting the extra noise?

The [paper](paper.pdf) goes beyond describing the expected binary GRPO update. It gives matching bounds on the number of answers that can be saved by choosing group sizes before seeing any answers. The key constraint is the maximum weight a single group can receive. The bounds cover a frozen policy, independent responses, binary rewards and a sequence-level update using population standard deviation. See [Lean proof coverage](VERIFY.md), the [general construction](recipe.py) and [finite certificates](check.py).

**Preprint v1.4.** Read the [22-page PDF](paper.pdf), edit the [LaTeX source](paper.tex) or [rebuild and check the paper](BUILD.md). This edition changes the layout and adds linked references. It keeps the v1.3 results, proofs, experiments and limitations.

**Formal verification update v1.3.** For finite answer spaces, [IID.lean](IID.lean) starts with independent draws and derives the three sources of update variance, the full-count constraints and the strict-cap upper bound for even G ≥ 4. This covers arbitrary mixtures of sizes chosen independently of difficulty. At fixed tolerance the saving is at most a constant times √G. The constant in this proof is too large for choosing a batch size. The matching lower bound and the other scaling regimes still rely on the paper. [Proof scope and commands](VERIFY.md#finite-independent-draws).

**Training update v1.2.** With 3,416 answers per step, a corrected mix of seven and eight answers lets a small model try 448 prompt draws instead of 427. Does it learn more? In [two-digit autoregressive addition](experiment/autoregressive.md), a promising 7.66 percentage point lead over full groups at learning rate 0.008 disappeared on follow-up. With a different split and twelve new seeds, the corrected mix scored **20.48% vs 20.90%** on one sampled answer, winning five pairs. The mathematical results are unchanged. The training data show no reliable advantage in accuracy or speed.

## What changes the answer?

The reference group has size G. Before observing answers, choose a random size N from 2 through G independently of difficulty. Multiply the difference of the two class mean scores by half a weight in [0,B], with zero update for a pure group. Require the same expected update at every success rate and limit variance times expected answer count to 1+η times the reference value in every direction.

At any fixed positive tolerance the proposed sharp orders for the maximum expected number of answers saved are

| Cap | Order of savings |
| --- | --- |
| Exact attainable reference peak H, either parity | √G |
| One, even G | √G |
| One, odd G | G log log G / log G |
| H+a/G, fixed a > 0 | G |

These are asymptotic orders up to constants. For **every sufficiently large G**, both allowances can also vary. Put Δ=B−H and L=1+max(0,log(1/(GΔ))), with L infinite for zero slack. For 0<η≤1, Theorem 4 gives the order

    min(ηG, η^(1/5) √G + η^(2/5) G/L + η G log(1+L)/L).

At infinity both terms containing L vanish. Only the last term is lost if just one short size is available. At η=0 exact shortening is impossible. For any G the finite rare-event inequality (7) gives a separate check. For every G≥64 Proposition 5 gives explicit conservative feasible tables. A single extra count can make a difference near the peak. A tolerance on the mean, the use of sample standard deviation, a predictive allocator, or a new target can change the answer.

[Davis and Recht](https://arxiv.org/abs/2510.13651) and [Zhang](https://arxiv.org/abs/2612.14065) provide objective and polynomial characterizations. [Gong et al.](https://arxiv.org/abs/2611.33064) analyze a leave-one-out estimator without this reward normalization. [Nonadaptive Bernoulli factories](https://github.com/LUOLINGc325/EDGE-Public/blob/main/papers/nonadaptive-bernoulli-moment-characterization/paper.en.md) also use mixtures of Bernstein polynomials. This work studies a changing target with a hard horizon, a real weight cap, exact preservation, and simultaneous variance constraints. The main proposed additions are the matched rates, including the transition for tiny headroom, and the advantage of using several short sizes. See Section 16 for attribution and scope.

## From a certificate to training

For the **G=64 certificate**, a quarter of groups use 56 answers and the rest use 64. With the supplied weights and a 10% variance-cost allowance the expected count is 62, a 3.125% reduction per prompt. This is a feasible finite example, with no wall-clock implication.

The **G=8 training experiments** use a different certificate. Each step has 168 seven-answer and 280 eight-answer groups in the two mixed arms. Their only difference is the weights. The other arms use eight or seven answers throughout.

### Two digits generated in sequence

In [84 autoregressive runs](experiment/autoregressive.md), the sampled tens digit affects the units digit. All runs used 800 steps. The first two rows share six seeds. The follow-up kept the rate with the larger observed lead and changed both the data split and training seeds. The table shows mean probabilities of getting both digits right on one draw.

| Stage | Learning rate | Eight | Seven | Mixed | Corrected mix | Corrected beats eight |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial | 0.004 | 15.305% | 14.960% | 13.553% | 16.425% | 3/6 |
| Initial | 0.008 | 17.611% | 16.913% | 19.321% | 25.268% | 5/6 |
| Follow-up | 0.008 | 20.900% | — | 17.376% | 20.484% | 5/12 |

Changing just the weights gave a mean gain of 3.11 points over the uncorrected mix in the follow-up, with 7/12 wins. Both comparisons have [wide paired intervals](experiment/autoregressive.md#how-much-the-result-moves). Among the 423 follow-up test inputs with neither operand order in the training pool, the corrected mix again beat eight in 5/12 pairs. The two splits overlap and use the same arithmetic task.

### Earlier experiment with independent digits

The [original training supplement](experiment/README.md) includes a same-seed CUDA replay matching all 576 checkpoint values from that earlier experiment. The table gives final mean probability of getting both digits right on a single draw, averaged over the same six seeds within each row.

| Steps | Learning rate | Eight | Seven | Mixed | Corrected mix | Corrected beats eight |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 400 | 0.004 | 12.206% | 11.173% | 12.716% | 9.147% | 2/6 |
| 1,200 | 0.004 | 18.354% | 16.980% | 19.407% | 19.157% | 4/6 |
| 800 | 0.008 | 20.275% | 17.569% | 19.772% | 21.356% | 2/6 |

The 72 runs use 12 distinct seed IDs. The first two rows reuse seeds. The last changes seeds, learning rate and duration together. In that last row one seed gained 13.66 percentage points over eight. Removing that pair changes the mean difference from +1.08 to −1.43 points. At 1,200 steps the uncorrected mix has the highest mean. A mathematical guarantee for the raw update does not rank trained policies. These runs use one synthetic arithmetic task, a small feed-forward network and shared forward passes. Of 2,000 test pairs, 1,555 have their reversed pair in the training pool. The [subgroup check](experiment/README.md#paired-replay-and-split-diagnostic) reports both subsets.

## Reproduce

From this directory, use Python 3.10 or later. The following commands use only the standard library. Run without optimization so assertions are enabled. Python 3.13.7 was used for the offline checks. The optional [training protocol](experiment/README.md) lists the separate PyTorch environment.

~~~sh
python -B recipe.py 100 0.1 --cell 90 45
python -B recipe.py 100 0.1 --a 0.5 --cell 100 41
python -B check.py
python -B check_iid.py
python -B stress.py
python -B quota.py
python -B experiment/analyze.py --compare experiment/replay.csv
python -B experiment/ar_analyze.py
~~~

- The evaluator returns the short size and its probability. Select that branch with that probability, otherwise use G. For a mixed cell return half its weight times the class contrast. Average over prompts equally. Table construction can use integer binomial coefficients and up to G−N+1 terms per full cell. Do not evaluate very large sizes without budgeting for big integers. The floating evaluator does not enforce exact real arithmetic.
- [Reference output](results.txt) includes all-p rational checks, selected point ratios, two adverse cap-band tests and the small policy example. The latter is a finite sum evaluated with floating-point arithmetic. No language model or dataset is needed.
- [Finite-law audit](check_iid.py) enumerates short answer lists with exact fractions. [Results](iid-examples.txt) include zero-probability classes and a four-answer example where knowing the true success rate changes what is possible. The example checks the mean only.
- [Additional checks](stress.txt) include all-p enclosures of Proposition 5 for G=64,65 at two caps, a separate floating sweep and raw score-path enumeration. Last printed digits can vary.
- [Budget examples](quota.txt) verify the exact prefix variance identity. Section 14.1 uses the classical unbiasedness property of [sum-quota sampling](https://web.stanford.edu/~glynn/papers/1990/GH90.pdf). With iid groups and a budget of at least G, preassign sizes and stop before the first group that would overflow. No skipping or replacing is allowed. The two-group formula accounts for the dependence between sample count and updates.
- See [verification notes](VERIFY.md) for the [Lean declarations](Limits.lean), [axioms](lean.txt), hypotheses, unchecked steps, portable commands and the PDF build. The [v1.3 plain text](paper.txt) remains available for comparison. [build.py](build.py) now compiles [paper.tex](paper.tex). The archive digest list is in [SHA256SUMS](SHA256SUMS).

## Lean proofs

> *I need someone to Lean on*

[Limits.lean](Limits.lean) gives the algebraic estimates. [IID.lean](IID.lean) supplies the finite sampling laws and applies the even upper bound in `BinaryIID.Rule.strictIID`. A complete draw includes both the reward and the score. Independent reward labels alone can give the wrong variance. The [two-token checks](experiment/Sequence.lean) address a separate question about probabilities and score centering within one answer. See the [guide to the proof](VERIFY.md#reading-strictceiling) and the [additional dependency report](iid-lean.txt).

## Use and attribution

Repository v1.4, December 2026. The [original research draft v1](https://github.com/Myles-Li/grpo-rollout-limits/tree/c09045acdec8b2d35429ce6429b9efdf389bb50f) predates the separate training supplement. Work developed with substantial AI assistance from OpenAI Codex. It has not undergone independent peer review. Reuse the project title, version, original source URL when available, applicable notices and an indication of changes. Cite the earlier work directly for its results.

Original Python and Lean source files are under [MIT](LICENSE). The typesetting helpers also carry the [template contributors’ MIT notice](STYLE-LICENSE). The paper, original documentation and explanatory tables are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE.md) for scope and exceptions, including third-party fonts and dependencies.
