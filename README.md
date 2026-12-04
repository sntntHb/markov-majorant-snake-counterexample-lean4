# Disproof of Nikolov's Folklore Conjecture on Markov's Inequality with a Majorant (`FORM-20709`)

[![Verify Lean 4](https://github.com/sntntHb/markov-majorant-snake-counterexample-lean4/actions/workflows/verify.yml/badge.svg)](https://github.com/sntntHb/markov-majorant-snake-counterexample-lean4/actions/workflows/verify.yml)
[![Lean 4](https://img.shields.io/badge/Lean-4.36.0-blue.svg)](https://lean-lang.org/)
[![License: MIT](https://img.shields.io/badge/License-MIT-green.svg)](LICENSE)
[![unsolved-science PR #4216](https://img.shields.io/badge/unsolved--science-PR%20%234216-purple.svg)](https://github.com/Okidoki9903/unsolved-science/pull/4216)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24786389.svg)](https://doi.org/10.5281/zenodo.24786389)
[![Concept DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24786388.svg)](https://doi.org/10.5281/zenodo.24786388)

This repository resolves in the negative the folklore conjecture on **Problem 1: Markov inequality with a majorant** from Geno Nikolov's section (*Snake polynomials with positive Chebyshev expansions*, `Sofia_Open_problems.tex` lines 653–678) in Liudmyla Kryvonos (ed.), *Open problems on polynomials, their zero distribution and related questions: 2023* ([arXiv:2312.07754](https://arxiv.org/abs/2312.07754)):

> **Problem 1:** Given $n, k \in \mathbb{N}$, $1 \le k \le n$, and a majorant $\mu \ge 0$, find $M_{k,\mu} := \sup\{\|p^{(k)}\| : p \in P_n,\, |p(x)| \le \mu(x),\, x \in [-1,1]\}$. A folklore conjecture asserts that the extremal polynomial is always the $n$-th snake polynomial $\omega_\mu$.

We construct an explicit **$C^\infty$, strictly positive, even quartic polynomial majorant** at $n = 5$, $k = 1$ for which every $5$-th snake polynomial has first-derivative norm $1931$, whereas $p = \mu \in P_4 \subset P_5$ achieves $|p'(1/2)| = 2215 > 1931$.

---

## Counterexample Summary ($n = 5$, $k = 1$)

Define $R(x) := (1 - x)(5x - 4)^2 (10x + 9)^2 = -2500x^5 + 2000x^4 + 4075x^3 - 3215x^2 - 1656x + 1296$, and split $R$ into its even and negated odd parts:

$$\mu(x) := \frac{R(x) + R(-x)}{2} = 2000x^4 - 3215x^2 + 1296, \qquad \omega(x) := \frac{R(-x) - R(x)}{2} = 2500x^5 - 4075x^3 + 1656x.$$

1. **Strict positivity ($\mu \in C^\infty$, $\mu > 0$ everywhere):** $8000\,\mu(x) = (4000x^2 - 3215)^2 + 31775 \ge 31775 > 0$.
2. **Snake admissibility & alternation at $6$ nodes:** On $[-1,1]$, $\mu(x) - \omega(x) = R(x) \ge 0$ and $\mu(x) + \omega(x) = R(-x) \ge 0$, with $\omega(\tau_i) = (-1)^i \mu(\tau_i)$ at $\tau = (1,\, 9/10,\, 4/5,\, -4/5,\, -9/10,\, -1)$.
3. **Uniqueness up to sign & exact snake derivative norm:** Every $5$-th snake polynomial $\tilde{\omega}$ associated with $\mu$ equals $\pm \omega$ (proved universally for arbitrary $n$ via Lagrange leading coefficients and Ruffini root counting), and for $x \in [-1,1]$:

$$1931 - \omega'(x) = (1 - x^2)(12500x^2 + 275) \ge 0, \qquad 2000(\omega'(x) + 1931) = (5000x^2 - 2445)^2 + 1195975 > 0,$$

with $\omega'(1) = 1931$, so $\|\tilde{\omega}'\| = 1931$ on $[-1,1]$.

4. **Competitor exceeds snake bound:** Taking $p := \mu \in P_4 \subset P_5$, we have $|p(x)| \le \mu(x)$ on $[-1,1]$ and $|p'(1/2)| = |-2215| = 2215 > 1931 = \|\omega_\mu'\|$ on $[-1,1]$.

---

## Repository Contents

| File | Purpose |
| :--- | :--- |
| [MarkovMajorantCounterexample.lean](MarkovMajorantCounterexample.lean) | Standalone pure Lean 4 (`v4.36.0`) formalization (2,256 lines, zero external imports) |
| [verify_all.py](verify_all.py) | Exact rational (`fractions.Fraction`) verification suite (Python stdlib only) |
| [paper/markov_majorant_counterexample.tex](paper/markov_majorant_counterexample.tex) | Self-contained mathematical writeup |
| [lean-toolchain](lean-toolchain) | Pins `leanprover/lean4:v4.36.0` |
| [CITATION.cff](CITATION.cff), [.zenodo.json](.zenodo.json), [LICENSE](LICENSE) | Citation, Zenodo metadata, and MIT license |

---

## Formalized Theorems (`MarkovMajorantCounterexample.lean`)

All declarations are checked from first principles in pure Lean 4 core (`v4.36.0`, zero external imports, zero custom axioms, zero warnings):

| Theorem | Formal Statement Summary |
| :--- | :--- |
| `OField.poly_diff_quotient_bound` | Quadratic Taylor remainder bound for formal polynomial differentiation |
| `OField.snake_unique` | Uniqueness (up to $\pm 1$) of $n$-th snake polynomials over any linearly ordered field |
| `OField.nikolov_markov_majorant_counterexample` | Complete counterexample over any linearly ordered field |
| `OField.nikolov_counterexample_rat` | Instantiated counterexample over `Rat` |

Exact `#print axioms` output (exit code `0`):

```text
'OField.poly_diff_quotient_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'OField.snake_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
'OField.nikolov_markov_majorant_counterexample' depends on axioms: [propext, Classical.choice, Quot.sound]
'OField.nikolov_counterexample_rat' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

## Reproducing the Checks

```bash
# 1. Verify the standalone Lean 4.36.0 formalization
elan run leanprover/lean4:v4.36.0 lean MarkovMajorantCounterexample.lean

# 2. Run the exact rational verification suite (stdlib only)
python verify_all.py
```
