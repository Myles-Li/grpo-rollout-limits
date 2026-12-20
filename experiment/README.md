# Binary GRPO on two-digit addition

**Follow-up.** The [autoregressive experiment](autoregressive.md) generates the second digit conditional on the first. It has separate measurements, split checks and replay commands. The independent-digit study below is unchanged.

This supplement asks whether preserving the **expected raw update at a fixed policy** gives better held-out answers after many optimizer steps. Across three schedules the corrected mixture does not consistently beat either full groups or the same mixture without correction. The [paper](../paper.pdf) predates this experiment. The current disclosure records the subsequent training supplements.

## Four ways to spend an identical answer budget

Each step draws training prompts **with replacement**. A draw is one slot in a batch and can repeat an input. All four arms sample 3,416 two-digit answers, or 6,832 categorical digits, per step.

| CSV method | Seven-answer slots | Eight-answer slots | Total slots | Weights |
| --- | ---: | ---: | ---: | --- |
| full | 0 | 427 | 427 | Ordinary eight |
| short | 488 | 0 | 488 | Ordinary seven |
| mix | 168 | 280 | 448 | Ordinary at each size |
| repair | 168 | 280 | 448 | Corrected seven and eight |

The mixed arms draw 21 more prompts per step than full, or 4.92% more draws. The **per-draw** average falls from 8 to 7.625, down 4.6875%. These percentages have different denominators. The separate [G=64 certificate](../check.py) has mean 62, down 3.125% using the 56/64 table and short probability 1/4 at cap one. Neither that table nor a 64-answer policy was used here. The finite tables are distinct from the conservative general [recipe](../recipe.py).

For each group with k correct answers out of n, assign each correct answer weight w/(2k) and each wrong answer weight −w/(2(n−k)). Pure groups contribute zero. Ordinary w is 2√(k(n−k))/n. The corrected seven-answer row u is (0, .76, .91, 1, 1, .91, .76, 0). Given k successes out of eight, deleting a uniformly random answer gives expected short weight U(k) = [k u(k−1)+(8−k)u(k)]/8 with absent terms omitted. The eight-answer row uses [h₈(k)−(3/8)U(k)]/(5/8). Thus the corrected **mixture** recovers the ordinary eight-answer mean. Neither arm of the mixture needs to do so by itself.

[analyze.py](analyze.py) enumerates every placement of the successes and compares the real formula evaluated in binary64 and the float32 table to the target. Maximum absolute row residuals are about 1.11e−16 and 1.46e−8 respectively, before rounding of per-answer coefficients. The [exact arithmetic certificate](../check.py) bounds the nominal rule at every success probability, including the two class noise terms. Its 10% tolerance concerns answer count times variance at a fixed policy. There is no bound here on the variance of final accuracy across seeds.

### What the fixed layout changes

The paper first draws a size independently per prompt. The training loop fixes the number of slots of each size **before** drawing any prompts. Seven-answer slots come first. Independent uniform draws into these slots make their order immaterial in the ideal iid model. There is no label-based stopping, difficulty predictor or sampling without replacement. The size of a specified slot is fixed. A uniformly selected slot has the mixture law. With independent prompts and independent responses, averaging those raw gradients preserves the mixture mean and removes the between-size variance term, as in Section 14. [Batch.lean](Batch.lean) checks the numerical implication with those moment inputs. This does not imply that a prompt placed in a particular seven-answer slot is individually unbiased, or that AdamW has the same expected trajectory. Fixed lists of different prompts need a separate analysis.

## Protocol

- Generate all 10,000 **ordered** pairs of integers 00 through 99. A CPU PyTorch permutation with seed 21213 puts 8,000 pairs in the training pool and 2,000 in the holdout. No external data or weights. Encode the four input digits as separate ten-way indicators. Predict the tens and units of the sum modulo 100. Both must match for reward one. The learner gets no partial credit or intermediate labels.
- A 40 → 96 → 96 → 20 network uses two SiLU activations, biases and 15,188 trainable scalars. The two output distributions are independent given the prompt. One forward pass per drawn slot supplies all its samples. Independent exponential variates give categorical samples by maximizing log probability minus log noise. The reward table is detached. Minimize the negative sum of the two selected log probabilities times the signed answer coefficients, summed over answers and divided by the number of slots. No clipping, KL term, epsilon in the normalization, dropout or repeated minibatch optimization.
- Initialize on CPU using the run seed and then move to the chosen device. For each run, two dedicated device generators use 4071 + seed for prompts and 7711 + seed for response sampling. The streams are separate pseudorandom generators. The initial parameters and seed labels are matched across methods. Different group layouts need not see the same prompts or actions. The mixed arms have the same layout, prompt and noise streams, with different weights. Their policies can diverge after a step.
- Use float32, TF32 disabled, fused CUDA AdamW, weight decay 0.01, default betas (0.9, 0.999) and epsilon 1e−8, a constant learning rate and one update per batch. The four methods are shuffled from [short, full, repair, mix] with Python Random(seed) for 400 steps and Random(517+seed) for the other schedules. [protocol.py](protocol.py) fixes the order.
- Measure at each quarter of training. The primary endpoint is the final average over the holdout of the product of the two correct-digit probabilities. It is the probability of one exact answer, calculated from the policy, with no sampled evaluation noise. The secondary metric is exact match of the two digitwise argmax choices. No voting, reranking, selection of the best checkpoint or verifier at inference.
- The 400- and 1,200-step schedules both use learning rate 0.004 and seeds 91–96, restarting at the same initialization. Their step-300 metrics match in all 24 seed-method pairs. The 800-step schedule uses 0.008 and seeds 191–196. It changes seeds, duration and rate together. These are **72 runs, 12 distinct seed IDs, one split**. The longer schedules are exploratory follow-ups. No pooled estimate treating all runs or all checkpoints as independent is justified.

## Original measurements

The numeric rows in [reference.csv](reference.csv) preserve the timing, order, seed, arm, learning rate, budget and every recorded checkpoint from the initial project review. Each block contains six paired seeds. The columns prob_1 through prob_4 and greedy_1 through greedy_4 are fractions at the quarter points. Times are seconds per run. Each arm used 1,366,400, 4,099,200 or 2,732,800 sampled answers in the three respective schedules.

| Steps | Full | Short | Mix | Repair | Repair minus full, mean ± sample SD (pp) | Median (pp) | Wins |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 400 | 12.206% | 11.173% | 12.716% | 9.147% | −3.059 ± 5.774 | −2.789 | 2/6 |
| 1,200 | 18.354% | 16.980% | 19.407% | 19.157% | +0.803 ± 3.176 | +1.862 | 4/6 |
| 800 | 20.275% | 17.569% | 19.772% | 21.356% | +1.081 ± 6.447 | −0.810 | 2/6 |

All differences are computed before rounding. The spread is across the six paired differences, not a confidence interval. At 400 steps seed 92 loses 11.61 percentage points against full. At 800 steps seed 193 gains 13.66 points. Removing only that pair changes +1.08 to −1.43 points. The [full output](summary.txt) includes every difference, win count and the range of means after dropping each single pair in turn. No seed was removed from the primary comparison.

The weight-only comparison is **repair minus mix**. Mean differences are −3.570, −0.250 and +1.584 points, with 2/6, 4/6 and 2/6 wins. Each leave-one-pair-out range is entirely negative or includes negative values. The data do not show a reproducible improvement from correction alone.

## Timing

| Steps | Full median s | Short median s | Mix median s | Repair median s | Median paired ratio, repair/full |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 400 | 1.4558 | 1.4227 | 1.4630 | 1.4579 | 0.9976 |
| 1,200 | 4.4167 | 4.4869 | 4.7090 | 4.5455 | 1.0262 |
| 800 | 3.0397 | 3.3001 | 3.0371 | 3.2910 | 1.0445 |

The initial review reports 222.56 cumulative timed training seconds and a process peak PyTorch allocation of 11.63 MiB in both source batches. It used Windows, a single RTX 4060 Laptop GPU (8 GB), Python 3.12.9, PyTorch 2.15.0+cu132 and NumPy 2.3.3. There was a 12-step warm-up per method before each source batch, using seed 900 for the first and 910 for the later schedules. Times sum four synchronized training segments including draws, policy evaluation for training, rewards, gradients and updates. They exclude initialization, warm-up, held-out evaluation and file I/O. No locked clocks or independent timing repetitions at fixed seed. A shared two-digit forward pass and an equality check are very different costs from autoregressive text generation and verification. Matched answer counts do not equalize prompt compute or time.

## Paired replay and split diagnostic

[replay.csv](replay.csv) is a fresh run of the portable trainer, on the same GPU model and PyTorch build with the same seeds and train/test split. All 72 runs matched the initial log on **576 of 576** recorded metric values (four checkpoints and two metrics per run). These are repeat measurements of the same design. They supply no additional independent seeds. The original checkpoints are aggregate metrics, so equality does not establish byte-identical parameter trajectories. Each pass through the grid used 57,600 timed updates and 196,761,600 sampled answers, excluding warm-ups.

Timings did change. Total replay training time was 360.75 seconds. The replay ran one process per schedule, with a fresh warm-up on each launch, using low process priority for 400 steps and below-normal priority for the later schedules. The original longer schedules had shared a process and warm-up. Machine load and scheduling varied. Keep the two sets of timings separate.

| Steps | Replay full median s | Short median s | Mix median s | Repair median s | Median paired ratio, repair/full |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 400 | 6.0373 | 6.2418 | 6.6128 | 6.3666 | 1.0630 |
| 1,200 | 4.9928 | 4.8401 | 4.8855 | 4.9224 | 0.9740 |
| 800 | 3.2639 | 3.2036 | 3.2449 | 3.3916 | 1.0440 |

**One limitation of the original split** is commutativity. None of the test inputs occurs in the training pool in that order, but 1,555 of 2,000 have their reversed pair in the pool. During replay we added a post hoc diagnostic without changing training or removing any primary observations. For the other 445 ordered pairs neither ordering occurs in training. Some are reversals of one another, so these are not 445 independent arithmetic facts.

| Steps | Reversed pair in training pool | Full | Short | Mix | Repair | Repair vs full, wins |
| ---: | --- | ---: | ---: | ---: | ---: | ---: |
| 400 | Yes | 12.091% | 11.369% | 12.798% | 9.130% | 2/6 |
| 400 | No | 12.607% | 10.487% | 12.433% | 9.205% | 2/6 |
| 1,200 | Yes | 18.185% | 17.238% | 19.434% | 19.164% | 4/6 |
| 1,200 | No | 18.944% | 16.076% | 19.312% | 19.135% | 4/6 |
| 800 | Yes | 20.195% | 17.704% | 19.775% | 21.325% | 2/6 |
| 800 | No | 20.556% | 17.096% | 19.761% | 21.465% | 4/6 |

The final two columns in replay.csv give the two subgroup probabilities per run, reverse_prob and unseen_prob. Their size-weighted average recovers the overall probability up to floating-point error. At 800 steps the win count depends on which subset is scored. This is a sensitivity check on the original split. It does not establish generalization to a new task.

## Reproduction from the repository root

**Offline**, Python 3.10+ and standard library only, including both certificates and the paired statistics.

~~~sh
python -B experiment/analyze.py --compare experiment/replay.csv
~~~

The expected [output](summary.txt) reports the timings and seed-level differences separately for reference and replay. This command checks the run order, row identities, budgets, ranges and subgroup reconstruction. Use the repository manifest to check file integrity. Omitting the compare option reads just the original observations.

**Training**, optional. Use a matching PyTorch environment. No external datasets, checkpoints, credentials or network requests are needed. The recorded CUDA runs used a single GPU. The smoke command tests all signed coefficients for every binary outcome of both group sizes, then performs twelve updates per method. CPU smoke was tested with Python 3.13.7 and PyTorch 2.8.0+cpu. It uses non-fused AdamW. It checks execution, not equality to the CUDA run.

~~~sh
python -B experiment/train.py --device cpu --smoke
python -B experiment/train.py --device cuda --out fresh.csv
python -B experiment/analyze.py --compare fresh.csv
~~~

The training command refuses to overwrite an existing file. One full invocation reproduces the original warm-up grouping. To replay schedules in separate processes as in the diagnostic, use the same command with --steps 400, 1200 or 800 and distinct output paths, then concatenate the CSV rows in that order with a single header. A selected --seed can restrict a training invocation further. The comparison command needs all 72 rows. Inspect the reported split digest before comparing across environments. The ordered list of 10,000 IDs packed as unsigned 16-bit little-endian values has SHA-256 `e6b89b7c6718d2c53ce9609f4e4fa4c6ac8027862fc1f9ee253e1d9c5d0acf81`. Changing the split invalidates the subgroup sizes. Random kernels, floating-point reductions and timings can differ across hardware or library versions.

**Interpretation.** The policy, budget and split are small and task specific. All methods use a common schedule within each comparison. No equal-time training sweep, hyperparameter search per method, proof of optimizer stability or language-model benchmark is implied. See [verification boundaries](../VERIFY.md) and [licensing](../NOTICE.md).
