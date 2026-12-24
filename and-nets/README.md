# Minimum dimension of a fixed-point-free and-net

A question from mathematical biology about the relationship between gene regulation, local feedback, and fixed points.

[Read the paper (PDF)](paper/paper.pdf) · [LaTeX source](paper/paper.tex) · [Complete Lean replay](experiments/native-range-11.txt)

![Ruet's signed regulatory graph and adjacency matrix](../figures/ruet-network.png)

Ruet's construction has twelve coordinates. Blue arrows and matrix entries represent positive inputs, and red entries represent negative inputs. The exact construction is recorded in [ruet-12.json](ruet-12.json).

## The problem

An **and-net** is a Boolean network $f:\{0,1\}^n\to\{0,1\}^n$ whose component functions are conjunctions of positive and negative input literals. For disjoint positive and negative input sets $P_i,N_i$,

$$ f_i(x)=\prod_{j\in P_i}x_j\prod_{j\in N_i}(1-x_j). $$

A signed interaction arc is local at a state when flipping its source changes the target output. A negative local cycle has an odd number of negative arcs.

Find the least dimension $d_\wedge$ admitting an and-net with no fixed point and no negative cycle in any local interaction graph. See the [Left to Solve problem](https://lefttosolve.com/biology/p/and-net-no-local-negative-cycle-no-fixed-point-min-dimension).

## Current result

**The exact minimum is $d_\wedge=12$, verified in Lean.** Every and-net of dimension at most eleven without negative local cycles has a fixed point. Ruet’s dimension-twelve witness attains the bound. The [complete range replay](https://github.com/pragyaangaur/computational-biology/actions/runs/51589703813) passed on December 24, 2026, and the [verification transcript](experiments/native-range-11.txt) records the exact-minimum statement. The mathematical theorem is [`AndNet.ruet_is_minimum_of_range`](CertifiedRange.lean#L49).

| Dimension | Evidence | Status |
|---:|---|---|
| 0–11 | Complete native Lean range replay | Verified |
| 10 | All 36 shortest-anchor cases excluded with independently Lean-checked LRAT certificates. The full generator reduction is a written argument. | Computationally excluded |
| 10 | All six ordinary root counts (2–7) and all 35 two-target templates are covered by audited Lean-checked certificates. | Full range replay verified |
| 11 | All seven ordinary root counts (2–8), including the final split families. | Full range replay verified |
| 11 | All 56 two-target templates have now passed independent audit and Lean LRAT checking. | Certificate family complete |
| 12 | Ruet's explicit counterexample, with no fixed points and no local negative cycles. | Verified in Lean |

The [dimension-ten and -eleven coverage report](coverage.py) audits the anchored partitions. The exact upper bound is also checked directly against all Boolean states by the [witness checker](verify.py).

## Structural results

The formalization develops several reductions for a minimum counterexample. They are used to tighten SAT encodings and partition the remaining cases.

| Result | Lean source |
|---|---|
| Positive dependencies are acyclic, and minimal signed networks have strong connectivity and reduced rows. | [PositiveClosure](PositiveClosure.lean) · [MinimalEncoding](MinimalEncoding.lean) |
| At least two positive-edge sinks and at least two omitted positive sources per row are necessary. | [SinglePositiveSink](SinglePositiveSink.lean) · [TwoPositiveSources](TwoPositiveSources.lean) |
| At a zero-face fixed point, two reachable omitted-source blockers must occur in a row outside the alternating reachable set. | [TwoPositiveSources](TwoPositiveSources.lean) |
| Every two-target positive graph has a canonical four-class template with at least two exclusive sources per target. | [TwoTargetTemplates](TwoTargetTemplates.lean) |
| Root labels can be sorted by positive outgoing patterns while preserving topological order and the ordering of the targets. | [GroupedRootOrdering](GroupedRootOrdering.lean) |
| Checked root and template refutations compose into a proof of the entire dimensional range. | [HybridRootEncoding](HybridRootEncoding.lean) · [CertifiedRange](CertifiedRange.lean) |
| Ruet's signed network is a dimension-twelve `FixedPointCounterexample`. | [RuetWitness](RuetWitness.lean) |

## Verification

| Artifact | Purpose |
|---|---|
| [Native certificate manifest](native-formal-certificates.json) | Exact generated CNF hashes, LRAT hashes, checked action counts, and source runs. |
| [Direct formal certificates](direct-formal-certificates.json) | Direct native refutations in dimensions zero through six. |
| [Exact-minimum range replay](experiments/native-range-11.txt) | The complete fixed-point theorem through dimension eleven and exact minimum 12. |
| [Dimension-ten range replay](experiments/native-range-10.txt) | Independent complete fixed-point theorem through dimension ten. |
| [Template range control](experiments/target-template-range-control.txt) · [Grouped-root range control](experiments/grouped-root-range-control.txt) | End-to-end verified composition of the newer proof families. |
| [Anchored SAT encoding](encoding.md) · [Research log](research-log.md) | Mathematical reduction, search history, and evidence for the independent computational lower bound. |

The Lean-native compiler generates the formula from mathematical assertions, checks an LRAT refutation, and uses the soundness of the checked assertions to derive the fixed-point theorem. The accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

### Reproduce remotely

The large calculations are intended for GitHub-hosted runners. The [distributed range replay](../.github/workflows/and-net-range-replay.yml) regenerates or reuses checked proof certificates and composes them in Lean. The [certificate audit](../.github/workflows/and-net-audit.yml) independently reproduces formula hashes from completed remote jobs.

Use the GitHub Actions workflow form with `limit=11`, `reuse_run=51589703813`, and `prefer_run=51560493760` to replay the established exact minimum. Local work is limited to source editing and lightweight metadata inspection; computation and proof replay stay on the hosted runners. See the [overnight handoff](overnight-2026-12-19.md) for the preceding search and resume instructions.

### Complete dimension-eleven certificate family

All ordinary root counts 2–8 and all 56 two-target templates are now covered by independently audited, Lean-checked certificates. The last two branches were completed by the following proofs.

| Positive roots | Final excluded case | Checked LRAT actions | Independent audit |
|---:|---|---:|---|
| 4 | First-target degree one, mask three | 28,113,958 | [51579693676](https://github.com/pragyaangaur/computational-biology/actions/runs/51579693676) |
| 5 | First-target degree one, mask three, second source 3 (distinct from first parent 4) | 20,200,424 | [51586925160](https://github.com/pragyaangaur/computational-biology/actions/runs/51586925160) |

The [complete dimension-eleven range replay](https://github.com/pragyaangaur/computational-biology/actions/runs/51589703813) succeeded using 156 distinct certificate records and 387,038,840 recorded LRAT actions. The Lean transcript ends with the following two lines.

```text
Full fixed-point property verified in every dimension through 11
Exact minimum counterexample dimension verified: 12
```

The [research log](research-log.md) records the earlier campaigns, formula audits and verified composition controls. The [Palomar mechanical preflight](https://github.com/pragyaangaur/computational-biology/actions/runs/51625138712) passed for the static structural, witness and certificate-composition theorems. The executable range replay separately supplies the lower-range evidence; registry submission is pending.

## Related work

An earlier computational proof by Gavin Lewis and contributors ([integration PR 1153](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/1153)) and a subsequent closed Lean exact-minimum theorem ([PR 703](https://github.com/lefttosolve-bio/left-to-solve-biology/pull/703), December 15, 2026) establish the same claimed bound using a conflict-graph approach. This repository independently develops a root-count and target-template partition, Lean-native CNF compilation and streaming LRAT certificate replay.

- Patrick Ruet, [Negative local feedbacks in Boolean networks](https://arxiv.org/abs/1512.01573) (2016).
- Tonello, Farcot, and Chaouiya, [Local negative circuits and cyclic attractors in Boolean networks with at most five components](https://arxiv.org/abs/1803.02095) (2018).

The [research log](research-log.md) preserves the detailed sequence of structural results, solver attempts, certificate audits and candidate searches. Earlier search timeouts are retained as historical records.
