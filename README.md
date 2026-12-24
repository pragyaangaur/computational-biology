<h1 align="center">Computational Biology</h1>

<p align="center">Mathematical questions about mutation counts and gene regulatory networks, explored through proof and computation.</p>

<p align="center">
  <a href="#research"><img src="https://img.shields.io/badge/research_projects-2-1554a3?style=for-the-badge" alt="2 research projects"></a>
  <a href="luria-delbruck/"><img src="https://img.shields.io/badge/conjectures_proved-1-157f79?style=for-the-badge" alt="1 conjecture proved"></a>
  <a href="#verification"><img src="https://img.shields.io/badge/Lean-4.36.0-553f91?style=for-the-badge" alt="Lean 4.36.0"></a>
  <a href="LICENSE"><img src="https://img.shields.io/badge/license-MIT-526474?style=for-the-badge" alt="MIT license"></a>
</p>

<p align="center"><a href="luria-delbruck/paper/paper.pdf"><b>Read the paper</b></a> · <a href="and-nets/README.md">And-net research</a> · <a href="#verification">Verification</a></p>

![Critical mutation-law thresholds and the signed adjacency matrix of Ruet's and-net](figures/research-overview.png)

Can random mutation counts have sharper mathematical thresholds? How many genes are needed for a Boolean regulatory network to avoid both a fixed point and local negative feedback?

I'm Pragyaan Gaur. This collection began with the biology problems listed on [Left to Solve](https://lefttosolve.com/). I use AI to help develop mathematical arguments, formalize proofs in Lean, and run reproducible computational searches.

## Research

| Project | Question | Current result |
|---|---|---|
| [Luria–Delbrück mutation laws](luria-delbruck/) | Do the adjacent-value critical thresholds exist, and how do they order? | **Independent proof in Lean.** The critical values decrease strictly to zero, with a sharp criterion for the finite canonical sequence. |
| [Boolean gene regulatory and-nets](and-nets/) | What is the least dimension of a fixed-point-free and-net with no negative local cycles? | **Exact minimum $d_\wedge=12$, verified in Lean.** Every and-net through dimension eleven with no negative local cycles has a fixed point, and Ruet’s dimension-twelve witness attains the bound. |

## Paper

| Manuscript | Proof and data | Review status |
|---|---|---|
| [The minimum dimension of an and-net without a fixed point or a local negative cycle is twelve](and-nets/paper/paper.pdf) | [LaTeX](and-nets/paper/paper.tex) · [Lean replay](and-nets/experiments/native-range-11.txt) | Manuscript prepared. Independent proof; [Palomar mechanical preflight passed](https://github.com/pragyaangaur/computational-biology/actions/runs/51625138712). |
| [Critical thresholds for the canonical sequence of discretised Luria–Delbrück mutation laws](luria-delbruck/paper/paper.pdf) | [LaTeX](luria-delbruck/paper/paper.tex) · [Lean](luria-delbruck/LuriaDelbruck/Proof.lean) · [Mathematical argument](luria-delbruck/docs/proof.md) | Registered in Palomar as [PALOMAR-2026-12-21-000006, v1](https://data.palomar-registry.org/versions/PALOMAR-2026-12-21-000006.json), for the original pinned snapshot. |

## Research provenance

Both projects include independent proofs and explicitly cite earlier community work. The original Luria–Delbrück registration is preserved at its exact commit; the consolidated [research snapshot](https://github.com/pragyaangaur/computational-biology/tree/da5310f7982f89399370d234fe745f898880ac75) contains the full current source, manuscripts, logs and certificate manifests.

## Selected results

| Biological model | Mathematical result |
|---|---|
| Mutation-count law | The first critical growth-rate ratio is approximately $\gamma_0=0.2837755262$, sharpening the earlier sufficient bound of about $0.3663732586$. The result includes the endpoint. |
| Boolean and-nets | A minimum counterexample needs at least two positive-edge sinks. Each row must omit at least two positive sources. Stronger zero-face and alternating-reachability obstructions are proved in Lean. |
| Boolean and-nets | With exactly two positive-input targets, all possible positive graphs reduce to 35 canonical templates in dimension ten and 56 in dimension eleven. The template reduction and certificate composition are verified in Lean. |

## Verification

| Evidence | Coverage | Where to find it |
|---|---|---|
| Formal proof | Complete mutation-law threshold statement and its finite canonical sequence consequences | [Luria–Delbrück verification](luria-delbruck/README.md#proof-and-formal-verification) |
| Lean-native certificate composition | Complete fixed-point property in dimensions zero through eleven and exact minimum 12 | [Range replay](and-nets/experiments/native-range-11.txt) |
| Independently checked computational lower bound | Dimension ten excluded through exhaustive anchored SAT cases, with the mathematical reduction documented separately | [And-net encoding](and-nets/encoding.md) · [Certificate manifests](and-nets/README.md#verification) |
| Formal counterexample | Ruet's dimension-twelve construction | [Witness in Lean](and-nets/RuetWitness.lean) · [Signed input data](and-nets/ruet-12.json) |

The accepted axioms in the checked mathematical declarations are `propext`, `Classical.choice` and `Quot.sound`. The [complete and-net minimum replay](https://github.com/pragyaangaur/computational-biology/actions/runs/51589703813) passed with 156 distinct certificate records. Computational experiments, including timeouts and failed witness searches, are retained for reproducibility.

The [figures](figures/generate.py) are generated from the mathematical formulas and the signed witness data. All substantial and-net computations run on [GitHub Actions](https://github.com/pragyaangaur/computational-biology/actions). See [replay instructions](and-nets/README.md#verification) and the [overnight research handoff](and-nets/overnight-2026-12-19.md).

## Citation

Please cite the individual manuscript or proof and include the repository commit hash for computational results. The code is distributed under the [MIT license](LICENSE). Corrections and independent verification are welcome.
