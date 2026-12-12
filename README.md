# Supplementary material: Posterior Support Recovery for Bayesian Linear Regression with Noisy Covariates

Supplement to *Posterior Support Recovery for Bayesian Linear Regression with Noisy Covariates*
(B. Roycraft, Q. Vu, K. Khare, 2026). It contains the code and output of the simulation study (Section 5
of the paper) and a Lean 4 formalization of the paper's results.

## Contents

| Path | Description |
|---|---|
| `lean/` | Lean 4 formalization of the paper (library `BayesEIVR`); `lean/LEAN.md` maps each numbered result to its Lean declarations |
| `sims/` | Simulation scripts, their helpers, and the committed output of each experiment |
| `requirements.txt` | Python dependencies |
| `LICENSE`, `NOTICE` | Apache License 2.0 and copyright notice |

## Lean formalization

Every theorem, proposition, lemma and corollary of the paper is stated and proved in `lean/`, in the same or a
stronger form, with no `sorry` and no axioms beyond Lean's standard ones (`propext`, `Classical.choice`,
`Quot.sound`). Apart from Mathlib, the library proves every external result it uses (for example the
Prékopa–Leindler and Brascamp–Lieb inequalities, Gaussian concentration and Gordon's bounds on the singular values of
a Gaussian matrix). `lean/LEAN.md` lists, for each numbered result of the paper, the Lean declarations that state and
prove it, together with the conventions of the formalization and its remaining departures from the paper.

The library uses Lean `v4.36.0` and Mathlib `v4.36.0` (pinned in `lean/lean-toolchain` and `lean/lake-manifest.json`).
To check it, install Lean with `elan` and run, from `lean/`:

```bash
lake exe cache get
lake build
```

`lake exe cache get` downloads compiled Mathlib; `lake build` then compiles and checks the library.

## Reproducing the simulations

Run each command from `sims/`. Each script writes to standard output; the committed `.txt` file is that output.
Seeds are fixed (`numpy.random.default_rng`). `select_sim.py` takes its seed as the first argument; the committed
output used seed 1 (the default seed 0 gives different numbers). All scripts import `select_sim.py` or `ref.py`,
which in turn use `cylinder.py` and `second_order.py`, so keep the directory intact.

| Experiment | Script | Command | Seed | Output | Approx. time |
|---|---|---|---|---|---|
| Accuracy of the second-order Laplace expansion against quadrature: supports of 1–3 coordinates, n ∈ {200, 800}, coefficients 0.1/0.3/0.6, 8 data sets each | `laplace_accuracy.py` | `python3 laplace_accuracy.py > laplace_accuracy.txt` | 7 | `laplace_accuracy.txt` | minutes |
| Addition threshold: posterior probability of S0 against the prior excess, n = 400, p = 10, \|S0\| = 2, β = ±0.6, 12 data sets, all 2^10 supports enumerated | `prior_threshold.py` | `python3 prior_threshold.py 400 10 12 > prior_threshold.txt` | 7 | `prior_threshold.txt` | ~2 min |
| Addition threshold, large p: excess at which the single-addition odds sum to one, n = 1000, p − \|S0\| ∈ {20, 100, 500, 2000}, 6 data sets each | `prior_threshold_large.py` | `python3 prior_threshold_large.py > prior_threshold_large.txt` | 11 | `prior_threshold_large.txt` | not timed |
| Omission threshold: n = 2000, S0 = {1, 2} with coefficients (b, 1), Γ ∈ {2, 5, 10, 20}, 25 data sets per signal | `betamin_threshold.py` | `python3 betamin_threshold.py 2000 25 > betamin_threshold.txt` | 21 | `betamin_threshold.txt` | not timed |
| Selection at b = c{log(pn)/n}^{1/2}: p = 8, n ∈ {200, 800}, \|S0\| ∈ {1, 2, 4}, c ∈ {0.5, …, 3}, 8 data sets each, all 2^8 supports enumerated | `select_sim.py` | `python3 select_sim.py 1 > select_sim.txt` | 1 | `select_sim.txt` | ~9 min |

In every script the posterior of the noisy-covariate model evaluates its coefficient integrals by the
second-order Laplace expansion (`log_marg_ours` in `select_sim.py`); the two regression posteriors use exact
Gaussian marginals. The expansion is checked against quadrature only for supports of at most three coordinates
(`laplace_accuracy.py`). The enumerations in `prior_threshold.py` and `select_sim.py` include larger supports, and
in `select_sim.py` with |S0| = 4 the true support has four coordinates; those probabilities rely on the expansion
without a direct check.

The seed of `select_sim.py` was confirmed by rerunning its first row (n = 200, |S0| = 1, c = 0.50) with seed 1,
which reproduces ours = 0.031, naive = 0.026, oracle = 0.031. The other committed outputs were not rerun.

## Software

The scripts use only NumPy, SciPy (`special`, `optimize`) and the Python standard library. The software used for
the committed outputs is not recorded in them; this table was checked with Python 3.13.5, NumPy 2.5.3 and
SciPy 1.18.1 on Linux x86_64.

## License

Copyright 2026 Benjamin Roycraft, Quynh Vu and Kshitij Khare. Licensed under the Apache License, Version 2.0;
see `LICENSE` and `NOTICE`.
