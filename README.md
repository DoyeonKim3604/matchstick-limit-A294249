# Convergence of the normalized matchstick minimum

[Read the four-page note](MatchstickLimit.pdf) · [Lean proof](MatchstickLimit.lean) · [Verification record](verification.json)

For every integer $k$ from $1$ to $n$, place an axis-parallel square of side $k$ with integer corners. Let $a(n)$ be the minimum number of distinct unit grid edges in the union of the boundaries. Squares may overlap and extend in any direction.

This repository addresses the asymptotic question in [Mohan Kolli, §6, Question 4, p. 10](https://doi.org/10.5281/zenodo.25692732), posed for the lattice model of [OEIS A294249](https://oeis.org/A294249). The separate fixed case $a(47)=939$ is the subject of Kolli's paper.

## Result

For a layout, count the lattice points on horizontal sides and the lattice points on vertical sides separately, including endpoints. Let $h(n)$ be the minimum sum of the two counts. The proof establishes

$$
\lim_{n\to\infty}\frac{a(n)}{n^{3/2}}
=\inf_{n\ge 1}\frac{h(n)}{n^{3/2}}.
$$

The right side is an exact variational formula. For each $n$ the coordinates of the lower left corners in the minimization for $h(n)$ can be restricted to $0,\ldots,n(n+1)$. The proof gives no claimed closed form or high-precision numerical value.

The key estimate is $h(nM)\le M|D|h(n)$ for every cyclic difference cover $D$ modulo $M$. A geometric construction handles all intermediate side lengths. Products of Singer covers at two prime-power scales make the estimate effective for all sufficiently large sizes. The finite comparison $a(n)\le h(n)\le a(n)+4n$ then transfers the limit to the original unit edges.

## Reproduce the verification

With Lean managed by elan and Git available, run the following commands from the repository root.

```sh
lake update
lake exe cache get
lake env lean MatchstickLimit.lean
```

The project pins Lean 4.33.1 and [Mathlib commit 0df444a](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474). The source has one import, Mathlib. The five printed dependency reports contain only the standard axioms `propext`, `Classical.choice`, and `Quot.sound`. The [LaTeX source](MatchstickLimit.tex) can be compiled with Tectonic.

| Lean result | Meaning |
|---|---|
| `Stick.main` | Existence, positivity and a greatest lower bound formula |
| `Stick.h_lift` | Enlargement by any cyclic difference cover |
| `Stick.singer` | Classical Singer construction over finite fields |
| `Stick.dense_scales` | Approximation of all sufficiently large sizes |
| `Stick.convergence_to_finite_infimum` | Limit formula using explicitly finite arrays |

## Scope and attribution

The proof and note were developed by OpenAI Codex agents working on a user-directed research task. The Lean definitions of lattice edges and the original minimum follow the [Open Math Agents statement by @cenyejinxi](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/minimum-matchsticks-for-consecutive-squares.lean). See [NOTICE](NOTICE) and [LICENSE](LICENSE) for the Lean source. The note gives references for the classical construction and the existing estimates. This is a standalone research release. Lean verification checks the stated theorem. Priority and peer review are separate questions.
