# Two-digit addition with a sampled first digit

**The large initial gain did not repeat.** At the same learning rate of 0.008 and the same answer budget, the corrected mixture led full groups by 7.66 percentage points in the initial comparison. With a different split and twelve new seeds it trailed by 0.42 points, winning five pairs. Both stages used a small two-token policy. The uncertainty leaves room for gains and losses.

The [earlier experiment](README.md) drew the two digits independently given the input. Here the model sees its own first digit before choosing the second. The two studies use different architectures, seeds and schedules. They cannot isolate the effect of conditioning. This supplement postdates the first version of the [theory paper](../paper.pdf).

## What was compared

Every run starts from scratch and lasts 800 optimizer updates. Each step draws 3,416 two-digit answers, for 2,732,800 answers per run. The input is a pair of integers from 00 to 99. Reward is one if both output digits equal the sum modulo 100, zero otherwise. We use the same [weights, slots and raw-update assumptions](README.md#four-ways-to-spend-an-identical-answer-budget) as before.

- **Full** uses 427 prompts with eight answers per prompt. **Short** uses 488 with seven.
- **Mix** and **repair** both use 168 seven-answer slots followed by 280 eight-answer slots. Mix uses ordinary within-size standardization. Repair changes only the weights. The two arms share the prompt and sampling noise streams. Their sampled digits can diverge as the models change.
- All 448 mixed slots are assigned before sampling prompts uniformly with replacement. Repeats count as extra draws. The theoretical guarantee applies to the expected raw update at fixed parameters under the stated assumptions, with real weights and averaging over slots. It does not predict final accuracy, optimizer stability or time.

We measured the final probability of getting both digits right on **one draw**, averaged over 2,000 held-out ordered pairs and then over seeds. Each comparison below pairs methods by seed within a fixed row. The same six seeds were used at both initial rates. After seeing the larger gap at 0.008, we retained that rate, changed both the split and seeds and ran three methods. There was no short-only follow-up. In total there were **48 initial runs and 36 follow-up runs, with 18 distinct training seed IDs**. These results do not separate seed effects from split effects.

| Stage and rate | Seeds | Full | Short | Mix | Repair | Repair vs full | Repair vs mix |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial 0.004 | 301–306 | 15.305% | 14.960% | 13.553% | 16.425% | 3/6 | 4/6 |
| Initial 0.008 | 301–306 | 17.611% | 16.913% | 19.321% | 25.268% | 5/6 | 4/6 |
| Follow-up 0.008 | 501–512 | 20.900% | — | 17.376% | 20.484% | 5/12 | 7/12 |

## How much the result moves

Differences are repair minus comparator in percentage points, computed before rounding. The last column gives the range of means obtained by omitting each single seed pair in turn. All pairs are included in the primary estimate.

| Stage and rate | Comparator | Mean | Median | Sample SD | Approx. 95% paired t interval | Omit one |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| Initial 0.004 | Full | +1.12 | +0.13 | 4.52 | [−3.63, +5.86] | [−0.57, +1.92] |
| Initial 0.008 | Full | +7.66 | +8.94 | 6.43 | [+0.91, +14.40] | [+6.14, +9.43] |
| Follow-up 0.008 | Full | −0.42 | −1.68 | 12.24 | [−8.19, +7.36] | [−2.46, +1.67] |
| Initial 0.004 | Mix | +2.87 | +2.22 | 4.93 | [−2.30, +8.04] | [+1.51, +3.95] |
| Initial 0.008 | Mix | +5.95 | +5.09 | 8.43 | [−2.90, +14.80] | [+2.94, +7.77] |
| Follow-up 0.008 | Mix | +3.11 | +1.18 | 11.24 | [−4.03, +10.25] | [+0.80, +4.47] |

The intervals use the mean ± the 97.5th percentile of Student's t with n−1 degrees of freedom times SD/√n. They describe seed variation conditional on a given split under an independent normal paired-difference model. With only six or twelve pairs that assumption is hard to assess. The intervals omit split uncertainty, multiple comparisons and rate selection. Treat them as descriptive, especially for the selected initial comparison. No equivalence margin was specified.

- At step 600 in the follow-up, repair led full by 1.06 points. By step 800 the sign had reversed. At that endpoint seed 507 lost 23.33 points and seed 510 gained 22.07. Omitting the former changes the mean to +1.67, omitting the latter to −2.46.
- Against the **same layout** without correction, all three mean gaps were positive, even after deleting any single pair. The follow-up includes a +28.48 point difference on seed 511 and a −11.92 point difference on seed 506. The wide intervals make a stable gain uncertain.
- The secondary greedy score follows the model’s greedy first choice and then its greedy second choice. Follow-up means were 21.050% for full, 17.442% for mix and 20.588% for repair. All four checkpoints, all paired differences and timings appear in the [computed report](ar-summary.txt) and the original logs for the [initial stage](ar.jsonl) and [follow-up](confirm.jsonl).

## Reversed inputs and overlap

The two CPU permutations divide the **same** 10,000 ordered pairs into 8,000 training and 2,000 test inputs. They share 6,415 training pairs and 415 test pairs. The remaining 1,585 follow-up test inputs were in the initial training pool. Each follow-up model is initialized afresh. The split change does not provide an independent task.

If 13 + 42 is held out, 42 + 13 may be in the training pool. This is true of 1,555 test inputs in the initial split and 1,577 in the follow-up. The diagnostic below uses only test inputs for which **neither order** occurs in that run's training pool. It uses the same trained models. Ordered inputs retain equal weight. Reversals within the subset can still refer to the same fact.

| Stage and rate | Ordered inputs | Unordered pairs | Full | Short | Mix | Repair | Repair vs full | Repair vs mix |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial 0.004 | 445 | 234 | 15.334% | 15.222% | 13.796% | 16.978% | 3/6 | 4/6 |
| Initial 0.008 | 445 | 234 | 16.769% | 15.758% | 19.060% | 25.987% | 6/6 | 5/6 |
| Follow-up 0.008 | 423 | 220 | 20.861% | — | 16.920% | 19.660% | 5/12 | 5/12 |

The two restricted subsets share 24 ordered inputs, representing 14 unordered pairs. The follow-up gap against full is −1.20 points on this subset. Against mix the mean is +2.74 points but the median is −0.74. This diagnostic cannot replace a new experiment that splits on unordered identities before training and tuning.

## Policy and scoring

The four input digits are one-hot encoded. A biased 40 → 96 → 96 network with SiLU after each layer computes one hidden vector per prompt draw. A linear head produces the tens distribution. For each answer the model adds a learned 96-dimensional embedding of its **sampled tens** to the hidden vector, then applies SiLU and another linear head for units. There are 16,148 trainable scalars. Each categorical draw maximizes log probability minus the log of independent unit exponential noise.

For a correct answer with digits i and j the policy assigns probability

    P(tens = i | prompt) × P(units = j | prompt, tens = i).

Training conditions on the sampled prefix. Evaluation of the correct path conditions on the true prefix and multiplies by its probability. For example, if the true tens has probability 0.30 and the correct units has conditional probability 0.75, the score is 0.225. Using the greedy prefix could instead give a conditional probability of 0.05 and a spurious score of 0.015. [The regression test](ar_test.py) includes that case. At every checkpoint the trainer checks the correct cell against all 100 paths and checks that their probabilities sum to one within 0.000002.

Only the final binary reward enters the coefficients. The loss uses the sum of the two selected log probabilities, multiplied by the negative signed answer coefficient and averaged over slots. No intermediate supervision, clipping, KL term or repeated optimization of a batch. AdamW uses float32, constant rate, default betas and epsilon, weight decay 0.01, fused CUDA updates and TF32 disabled. CPU initialization uses the run seed. Device generators for prompts and answers use 4071 + seed and 7711 + seed. Matching labels across layouts do not imply identical sampled prompts.

## Timing and records

| Stage and rate | Full median s | Short median s | Mix median s | Repair median s | Median paired ratio repair/full | Repair faster |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Initial 0.004 | 4.3679 | 4.3668 | 4.4446 | 4.2945 | 1.0200 | 2/6 |
| Initial 0.008 | 4.3510 | 4.2259 | 4.1378 | 4.1915 | 0.9742 | 5/6 |
| Follow-up 0.008 | 4.3015 | — | 4.2379 | 4.2505 | 0.9714 | 9/12 |

A median of within-seed ratios can differ from a ratio of medians. Timed training totaled 206.92 and 158.15 seconds on Windows, a single RTX 4060 Laptop GPU (8 GB), PyTorch 2.15.0+cu132 and CUDA 13.2. Peak PyTorch allocations were 20.68 and 20.67 MiB. Four synchronized segments include sampling, rewards, gradients and optimizer steps. Initialization, warm-ups, test scoring and file output are excluded. Clocks were unlocked, and each seed and method was timed once. These short runs do not establish a throughput advantage or compare equal time to target accuracy. Neither long text generation nor an expensive verifier was tested.

The first JSON line gives the device, versions, run-order seed and digests of [train.py](train.py) and [protocol.py](protocol.py) from [the original training interface](https://github.com/Myles-Li/grpo-rollout-limits/tree/86aa610721f4fcdfcb6a135b0021a18b6a506f8f/experiment). The initial split seed 21213 is implicit there. The follow-up header specifies 48027. Each subsequent row has one run. Here `answers` counts answers **per step**. The four points correspond to updates 200, 400, 600 and 800. Each contains cumulative timed seconds, single-draw probability, greedy accuracy, the neither-order probability (`no_reverse`) and `sensitivity`. The latter is mean total variation between the units distributions for adjacent tens digits, averaged uniformly over all ten cyclic neighbors and test inputs. It measures dependence on the prefix, without assessing its usefulness.

## Reproduce from the repository root

Python 3.10+ without optimization, standard library only for the archived analysis. This command reruns both finite certificates and checks the original interface hashes, schedule, run order, budgets, times and metric ranges. It cannot reconstruct a trained model from aggregate metrics.

~~~sh
python -B experiment/ar_analyze.py
~~~

For optional CPU checks install PyTorch. Tested with Python 3.13.7 and PyTorch 2.8.0+cpu. The first command verifies the labels, permutations, masks and split overlap, checks all signed coefficients and performs 12 warm-up updates per method and stage. The second exercises the scoring counterexample and traces the sampled prefixes through four updates.

~~~sh
python -B experiment/ar_train.py --device cpu --smoke
python -B experiment/ar_test.py
~~~

For optional full replay, use a compatible PyTorch environment and two new paths. Each command starts a fresh process. These commands require no downloaded data, weights or remote services.

~~~sh
python -B experiment/ar_train.py --device cuda --stage ar --out fresh-ar.jsonl
python -B experiment/ar_train.py --device cuda --stage confirm --out fresh-confirm.jsonl
python -B experiment/ar_analyze.py --compare fresh-ar.jsonl fresh-confirm.jsonl
~~~

Each stage warms up for 12 updates per method with seed 711 and rate 0.004. Python Random shuffles seed-rate blocks and then shuffles the running method list before each block. The initial list is short, full, repair, mix with order seed 1627. The second list is full, repair, mix with order seed 59373. See [the schedule and checks](ar_analyze.py) and [the portable trainer](ar_train.py). The comparison reports exact matches and maximum absolute metric error separately from timing. Different builds and devices can change training trajectories. A changed CPU permutation fails the split check.

The published records are the original single-GPU observations. This update independently recomputed the statistics offline. In a short CPU comparison, the reviewed training loops adapted to CPU and the portable implementation matched on all 224 non-time measurements across 14 twelve-update runs. That check does not reproduce the 84 full GPU trainings. The [Lean scope](../VERIFY.md#two-token-policy) covers finite identities. No claim of a language-model result or a fully verified training implementation is made.
