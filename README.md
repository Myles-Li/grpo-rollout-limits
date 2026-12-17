# Rollout limits for binary GRPO

How many answers can a trainer skip per question without changing what it learns on average from easy or difficult questions? Smaller groups leave room for more prompts, but they are more likely to contain only wrong answers. Compensating with large occasional updates costs variance.

This repository studies that tradeoff for a frozen policy, iid responses, binary rewards and a sequence-level population-standardized update. It contains a [research manuscript](paper.pdf), a [partial Lean formalization](Limits.lean), an [arbitrary-size construction](recipe.py) and [finite certificates](check.py). The results bound a statistical cost. They provide no evidence of faster training or better final accuracy.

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

## Reproduce

From this directory, use Python 3.10 or later. The first five commands use only the standard library. Run without optimization so assertions are enabled. Python 3.13.7 was used for the reference logs.

~~~sh
python -B recipe.py 100 0.1 --cell 90 45
python -B recipe.py 100 0.1 --a 0.5 --cell 100 41
python -B check.py
python -B stress.py
python -B quota.py
~~~

- The evaluator returns the short size and its probability. Select that branch with that probability, otherwise use G. For a mixed cell return half its weight times the class contrast. Average over prompts equally. Table construction can use integer binomial coefficients and up to G−N+1 terms per full cell. Do not evaluate very large sizes without budgeting for big integers. The floating evaluator does not enforce exact real arithmetic.
- [Reference output](results.txt) includes all-p rational checks, selected point ratios, two adverse cap-band tests and the small policy example. The latter is a finite sum evaluated with floating-point arithmetic. No language model or dataset is needed.
- [Additional checks](stress.txt) include all-p enclosures of Proposition 5 for G=64,65 at two caps, a separate floating sweep and raw score-path enumeration. Last printed digits can vary.
- [Budget examples](quota.txt) verify the exact prefix variance identity. Section 14.1 uses the classical unbiasedness property of [sum-quota sampling](https://web.stanford.edu/~glynn/papers/1990/GH90.pdf). With iid groups and a budget of at least G, preassign sizes and stop before the first group that would overflow. No skipping or replacing is allowed. The two-group formula accounts for the dependence between sample count and updates.
- See [verification notes](VERIFY.md) for the [Lean declarations](Limits.lean), [axioms](lean.txt), hypotheses, unchecked steps, portable commands and the PDF build. [Paper source](paper.txt) uses the small typesetting format in [build.py](build.py). The archive digest list is in [SHA256SUMS](SHA256SUMS).

## Use and attribution

Research draft v1, December 2026. Work developed with substantial AI assistance from OpenAI Codex. It has not undergone independent peer review. Reuse the project title, version, original source URL when available, applicable notices and an indication of changes. Cite the earlier work directly for its results.

Original Python and Lean source files are under [MIT](LICENSE). The paper, original documentation and explanatory tables are under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). See [NOTICE](NOTICE.md) for scope and exceptions, including third-party fonts and dependencies.
