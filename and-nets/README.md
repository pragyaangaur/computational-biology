# Minimum dimension of a fixed-point-free and-net

A question from mathematical biology about the relationship between gene regulation, local feedback, and fixed points.

![Ruet's signed regulatory graph and adjacency matrix](../figures/ruet-network.png)

Ruet's construction has twelve coordinates. Blue arrows and matrix entries represent positive inputs, and red entries represent negative inputs. The exact construction is recorded in [ruet-12.json](ruet-12.json).

## The problem

An **and-net** is a Boolean network $f:\{0,1\}^n\to\{0,1\}^n$ whose component functions are conjunctions of positive and negative input literals. For disjoint positive and negative input sets $P_i,N_i$,

$$ f_i(x)=\prod_{j\in P_i}x_j\prod_{j\in N_i}(1-x_j). $$

A signed interaction arc is local at a state when flipping its source changes the target output. A negative local cycle has an odd number of negative arcs.

Find the least dimension $d_\wedge$ admitting an and-net with no fixed point and no negative cycle in any local interaction graph. See the [Left to Solve problem](https://lefttosolve.com/biology/p/and-net-no-local-negative-cycle-no-fixed-point-min-dimension).

## Current result

**The Lean-verified enclosure is $11\le d_\wedge\le12$.** The full fixed-point property is proved end-to-end in Lean through dimension ten, and Ruet’s dimension-twelve witness is verified. The [full-range replay](https://github.com/pragyaangaur/computational-biology/actions/runs/51547163341) passed. Dimension eleven remains open.

| Dimension | Evidence | Status |
|---:|---|---|
| 0–10 | Complete native Lean range replay | Verified |
| 10 | All 36 shortest-anchor cases excluded with independently Lean-checked LRAT certificates. The full generator reduction is a written argument. | Computationally excluded |
| 10 | All six ordinary root counts (2–7) and all 35 two-target templates are covered by audited Lean-checked certificates. | Full range replay verified |
| 11 | 29 of 45 shortest-anchor cases independently excluded. Native root counts 2, 3, 6, 7 and 8 are covered by audited certificates. | Counts 4 and 5 unresolved |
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
| [Dimension-ten range replay](experiments/native-range-10.txt) | The complete fixed-point theorem through dimension ten. |
| [Template range control](experiments/target-template-range-control.txt) · [Grouped-root range control](experiments/grouped-root-range-control.txt) | End-to-end verified composition of the newer proof families. |
| [Anchored SAT encoding](encoding.md) · [Research log](research-log.md) | Mathematical reduction, search history, and evidence for the independent computational lower bound. |

The Lean-native compiler generates the formula from mathematical assertions, checks an LRAT refutation, and uses the soundness of the checked assertions to derive the fixed-point theorem. The accepted axioms are `propext`, `Classical.choice`, and `Quot.sound`.

### Reproduce remotely

The large calculations are intended for GitHub-hosted runners. The [distributed range replay](../.github/workflows/and-net-range-replay.yml) regenerates or reuses checked proof certificates and composes them in Lean. The [certificate audit](../.github/workflows/and-net-audit.yml) independently reproduces formula hashes from completed remote jobs.

Use the GitHub Actions workflow form with `limit=10` and `reuse_run=51547163341` to replay the latest completely established native range. Local work is limited to source editing and lightweight metadata inspection; computation and proof replay stay on the hosted runners. See the [overnight handoff](overnight-2026-12-19.md) for the preceding search and resume instructions.

### Current search campaigns

| Dimension | Certificate family | Remote run |
|---:|---|---|
| 10 | Full native range composition | [51547163341](https://github.com/pragyaangaur/computational-biology/actions/runs/51547163341) |
| 11 | Grouped roots 4–6, cycle limit five | [51546594469](https://github.com/pragyaangaur/computational-biology/actions/runs/51546594469) |
| 11 | Grouped roots 4–6, cycle limit six | [51546600558](https://github.com/pragyaangaur/computational-biology/actions/runs/51546600558) |
| 11 | Four-way split, root count 4 | [51547396807](https://github.com/pragyaangaur/computational-biology/actions/runs/51547396807) |
| 11 | Four-way split, root count 5 | [51547402734](https://github.com/pragyaangaur/computational-biology/actions/runs/51547402734) |
| 11 | Four-way split, root count 6 | [51547413476](https://github.com/pragyaangaur/computational-biology/actions/runs/51547413476) |
| 11 | Grouped roots 4–6, face depth three | [51550011615](https://github.com/pragyaangaur/computational-biology/actions/runs/51550011615) |
| 11 | First-target degree split, root count 4 | [51550109424](https://github.com/pragyaangaur/computational-biology/actions/runs/51550109424) |
| 11 | First-target degree split, root count 5 | [51550115120](https://github.com/pragyaangaur/computational-biology/actions/runs/51550115120) |
| 11 | First-target degree split, root count 6 | [51550121646](https://github.com/pragyaangaur/computational-biology/actions/runs/51550121646) |
| 11 | Refine root count 4, degree 1 | [51551625501](https://github.com/pragyaangaur/computational-biology/actions/runs/51551625501) |
| 11 | Refine root count 5, degrees 1–2 | [51551632218](https://github.com/pragyaangaur/computational-biology/actions/runs/51551632218) |
| 11 | Refine root count 6, degrees 1–2 | [51551638731](https://github.com/pragyaangaur/computational-biology/actions/runs/51551638731) |
| 11 | Grouped roots 4–6, single-activation parity closure | [51554877162](https://github.com/pragyaangaur/computational-biology/actions/runs/51554877162) |
| 11 | Five explicit first-target cutoff cases | [51559063911](https://github.com/pragyaangaur/computational-biology/actions/runs/51559063911) |
| 11 | Structural first-target cutoffs for roots 4 and 5 | [51565692506](https://github.com/pragyaangaur/computational-biology/actions/runs/51565692506) |
| 11 | Four remaining structural cutoff masks | [51566995719](https://github.com/pragyaangaur/computational-biology/actions/runs/51566995719) |

Fifteen of the eighteen first-target degree cases have direct audited Lean certificates. Root count six, degree one is covered by all four audited mask certificates ([final audit](https://github.com/pragyaangaur/computational-biology/actions/runs/51562402075)). Thus root count six is completely covered; only degree one in root counts four and five remains unresolved. Both root counts now have masks zero, one and two covered by audited degree-specific or reusable whole-root certificates. Only mask three remains in each case.

| Positive roots | Audited first-target degrees | Outstanding degrees |
|---:|---|---|
| 4 | 0, 2, 3, 4 | 1 |
| 5 | 0, 2, 3, 4, 5 | 1 |
| 6 | 0, 1 (four masks), 2, 3, 4, 5, 6 | None |

## Related work

- Patrick Ruet, [Negative local feedbacks in Boolean networks](https://arxiv.org/abs/1512.01573) (2016).
- Tonello, Farcot, and Chaouiya, [Local negative circuits and cyclic attractors in Boolean networks with at most five components](https://arxiv.org/abs/1803.02095) (2018).

The [research log](research-log.md) preserves the detailed sequence of structural results, solver attempts, certificate audits and candidate searches. Search timeouts are recorded as unresolved cases.
