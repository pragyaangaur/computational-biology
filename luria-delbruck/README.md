# Luria-Delbrück thresholds

This project independently proves the critical-threshold conjecture for the canonical sequence of discretised Lea-Coulson mutation counts. Anthony G. Pakes posed the conjecture following Theorem 1 in his 2022 paper [Mutant Number Laws and Infinite Divisibility](https://doi.org/10.3390/axioms11110584).

![Numerically approximated critical thresholds for the canonical mutation sequence](../figures/luria-thresholds.png)

[Read the research paper](paper/paper.pdf) · [Lean proof](LuriaDelbruck/Proof.lean) · [Mathematical argument](docs/proof.md)

## Result

For $\gamma>0$ and $x>0$, define

$$\psi_\gamma(x)=x(x^{-\gamma}-(x+1)^{-\gamma}).$$

For each integer $i\ge0$, the equation $\psi_\gamma(i+1)=\psi_\gamma(i+2)$ has exactly one positive solution $\gamma_i$. These solutions lie in $(0,1)$ and form a strictly decreasing sequence tending to zero.

- If $\gamma_{i+1}<\gamma<\gamma_i$, the unique maximum among positive integer arguments occurs at $i+2$.
- At $\gamma=\gamma_i$, exactly the adjacent integers $i+1$ and $i+2$ share the maximum.
- If $\gamma\ge\gamma_0$, the finite canonical sequence from Pakes's paper is nonincreasing for every $K\ge2$.
- For each $K\ge3$, positive scale $\theta$ and allowed fractional part $\delta$, this last condition is also necessary.

The last two conclusions extend the range of Theorem 1(b) using Definition 2 and Fact 2 in Pakes's paper. The previously reported numerical value of the first threshold is approximately 0.2837755262, compared with the earlier sufficient bound of approximately 0.3663732586. The formal proof uses exact real arithmetic and does not depend on those approximations.

## Proof and formal verification

The [mathematical proof](docs/proof.md) separates the dependence on the exponent from the dependence on the spatial argument. Strict concavity gives a unique positive crossing for every adjacent pair. The sign of the spatial derivative then gives the ordering and the limit of the crossings.

| Lean file | Result |
| --- | --- |
| [Statement](LuriaDelbruck/Statement.lean) | The conjecture, including the decreasing sequence above the first threshold. |
| [Crossing](LuriaDelbruck/Crossing.lean) | Existence, uniqueness through the sign rule, and strict concavity. |
| [Spatial](LuriaDelbruck/Spatial.lean) | The derivative sign and eventual strict decrease. |
| [Proof](LuriaDelbruck/Proof.lean) | `LuriaDelbruck.conjecture`, which proves the full statement. |
| [Consequences](LuriaDelbruck/Consequences.lean) | Exact maximizers at and between thresholds, and the finite canonical sequence criterion. |

The proof uses Lean 4.36.0 and Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The five final theorems have been checked with only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. The probability-theoretic interpretation uses the published criterion for discrete self-decomposability. The canonical sequence inequalities themselves are formalized in Lean.

To replay a fresh checkout, install the pinned Lean toolchain with Elan and run:

```sh
lake exe cache get
./scripts/verify.sh
```

An existing cache of the pinned dependencies can also be used by setting `MATHLIB_PACKAGES` to the corresponding `.lake/packages` directory. The script rebuilds the project modules into a new temporary directory and checks the final axiom lists.

## Source and status

The conjecture is listed on [Left to Solve](https://lefttosolve.com/biology/p/luria-delbruck-dsd-threshold). The underlying population genetics model is from the published paper cited above. The complete conjecture and canonical-sequence criterion are verified in Lean. An earlier community Lean submission [PR 6](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/6) (December 10, 2026) proves the crossing theorem and strict adjacent signs. Our additional explicitly formalized results are the tie cases and finite canonical-sequence criterion, including the endpoint and necessity. These are consequences of the crossing signs. Left to Solve review of the earlier submission remains pending.

## Palomar

The public submission snapshot is commit `e395dfbca4cadcac43c59142d4d235935a62bdcb`. The [official mechanical preflight](https://github.com/pragyaangaur/computational-biology/actions/runs/50460751903) passed. The public registry confirms [PALOMAR-2026-12-21-000006, version 1](https://data.palomar-registry.org/versions/PALOMAR-2026-12-21-000006.json) as registered. The registered snapshot predates the current manuscript's added citation to prior community work.
