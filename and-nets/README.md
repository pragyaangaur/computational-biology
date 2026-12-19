# Minimum dimension of a fixed-point-free and-net without local negative cycles

An and-net is a Boolean network whose component functions are conjunctions of positive or negative literals. The question is the least dimension in which such a network can avoid both a fixed point and a negative cycle in every local interaction graph. Ruet's construction has dimension twelve. Tonello, Farcot and Chaouiya exclude all Boolean networks of dimensions up to five. The catalogue entry is [Left to Solve](https://lefttosolve.com/biology/p/and-net-no-local-negative-cycle-no-fixed-point-min-dimension).

The current searches exclude dimensions six through ten through SAT certificates. An exact derivative checker has reproduced Ruet's dimension-twelve witness. Further search for smaller witnesses is active.

- [Ruet (2016)](https://arxiv.org/abs/1512.01573), Negative local feedbacks in Boolean networks.
- [Tonello, Farcot and Chaouiya (2018)](https://arxiv.org/abs/1803.02095), Local negative circuits and cyclic attractors in Boolean networks with at most five components.

## Replay

The lower-bound encoding and its correctness argument are in [encoding.md](encoding.md). Run `./replay.sh 6` and `./replay.sh 7` from this directory with CaDiCaL 3.0.1 and the repository's Lean toolchain. Each command regenerates the DIMACS formula and its LRAT certificate, then rechecks the certificate using Lean's independently verified LRAT checker. The hashes and audit results are recorded in [certificates.json](certificates.json).

Run `python3 verify.py ruet-12.json` to check the known upper-bound witness by evaluating every state and every local graph. The current certified interval is $11\leq d_\wedge\leq12$.

The anchored search uses the internally local negative-cycle theorem stated in Ruet's Theorem 1(4), along with a reduction lemma for uniform outgoing signs. The proof of the reduction and the case partition appears in [encoding.md](encoding.md). The `anchor-search.py` driver searches individual cases, and `certify-anchors.py` replays their LRAT certificates with the same independent checker.

For dimension eight, the exhaustive anchored cases were all refuted and independently checked. Their 21 CNF and LRAT checksum pairs and Lean checker results are in [certificates-8.json](certificates-8.json). To regenerate them, from the repository root run `python3 and-nets/certify-anchors.py 8 --reduce --output /tmp/and8-certificates.json`.

For dimension nine, all 28 anchored cases have now been excluded. The case list and checked binary LRAT hashes are in [certificates-9.json](certificates-9.json). The shortest-anchor and unary-switching reductions used for this bound are justified in [encoding.md](encoding.md). The resulting interval is $10\leq d_\wedge\leq12$.

The consolidated case certificates can be independently regenerated with `python3 and-nets/replay-list.py and-nets/certificates-9.json --workers 2` from the repository root. This script checks that each generated CNF matches the original checksum before giving a newly produced certificate to Lean. The individual cases use the exact options recorded in their manifest.

The local end-to-end check `./verify-bound.sh` regenerates and rechecks the lower-bound certificates and evaluates the upper-bound witness. It prints the certified enclosure as its last line. This local workflow uses CaDiCaL and Lean, and the individual cases can be replayed separately.

Thirty-four of the 36 dimension-ten shortest-anchor cases have been independently excluded, including the length-two case and all cases of lengths four through nine. The checked certificate hashes are recorded in [certificates-10-partial.json](certificates-10-partial.json). It can be replayed with `python3 and-nets/replay-list.py and-nets/certificates-10-partial.json`. The positive-edge closure and negative-input expansion documented in [encoding.md](encoding.md) are additional exact search restrictions.

The [positive-closure formalization](PositiveClosure.lean) can be checked directly with `lean and-nets/PositiveClosure.lean` from the repository root. The reduction theorems report only standard Lean axioms, including axiom-free results for simultaneous localization and positive-edge expansion.

## Dimension-ten search

The [first resumed campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50462171654) and [stronger zero-face campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50462743397) refuted the remaining length-four through length-seven anchors. The [triangle campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50464331400) independently verified both unary-delocalizer subcases. Run `python3 and-nets/coverage.py` from the repository root to audit the coverage of the complete and partial manifests.

The [Ruet fixed-point theorem](RuetFixedPoint.lean) checks the twelve-coordinate witness equations directly in Lean. It eliminates the eight auxiliary equations and proves that the four remaining Boolean equations have no solution. The separate [local-cycle proof](RuetLocalCycles.lean) now proves that no simple negative local cycle can occur in this network. Its finite search completeness theorem uses the simultaneous literal requirements of each edge and its computed exclusion is checked by Lean kernel reduction. The additional theorem `ruet_no_negative_cycle` derives the maximum walk length from the distinct vertices of the walk itself. The independent Python derivative checker still evaluates every state.

The last whole dimension-ten cases were the two internally local negative triangles $(3,1)$ and $(3,2)$. The unary-external-vertex subcases of both triangles have been refuted, with independent certificates in [certificates-10-triangle-subcases.json](certificates-10-triangle-subcases.json). The nonunary case at distance one has additionally been refuted when the external vertex has a positive input.

The [nonunary sign-partition campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50466484433) independently refuted the positive-input alternative of $(3,1)$ with 5,590,870 LRAT actions. The other three alternatives reached their time limits. At that stage, the unresolved cases were $(3,1)$ with negative-only external input and both nonunary input alternatives of $(3,2)$.

## Extended dimension-ten and eleven campaigns

Longer proof runs were launched for the [three unresolved triangle input-kind subcases](https://github.com/pragyaangaur/computational-biology/actions/runs/50468619948), and a [six-case independent partition by input count](https://github.com/pragyaangaur/computational-biology/actions/runs/50468771427) also searched their refinements. The existing case audit accepts either the original subcase or its complete finer partition.

All 45 dimension-eleven anchor cases are now covered by active search campaigns for lengths [two through six](https://github.com/pragyaangaur/computational-biology/actions/runs/50469825928), [seven and eight](https://github.com/pragyaangaur/computational-biology/actions/runs/50469806522), and [nine and ten](https://github.com/pragyaangaur/computational-biology/actions/runs/50468666387). The first three length-nine certificates passed the independent Lean checker and were reproduced locally. The [partial dimension-eleven manifest](certificates-11-partial.json) records their proof and CNF checksums. These cases exclude minimum counterexamples of that size with the specified anchors, conditional on the absence of any smaller counterexample.

### Dimension ten excluded

The longer input-kind campaign independently refuted both nonunary alternatives of triangle $(3,2)$. The degree-refinement campaign independently refuted the negative-only alternatives of $(3,1)$ with exactly two inputs and at least three inputs. The positive-input and unary alternatives were already excluded. The coverage audit now confirms all 36 dimension-ten cases. All newly checked CNF hashes were reproduced locally. Consequently, the certified interval is $11\leq d_\wedge\leq12$.

Dimension eleven is the remaining decision. Seventeen length-nine and length-ten anchors and the length-two case have independent LRAT refutations. Several shorter partial cycle formulas were satisfiable, so their exact local-cycle property is being searched by the [incremental witness campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50471543277). A satisfying partial formula is only an exploratory candidate until the exact derivative verifier accepts it.

The exact witness search now saves its cycle and state refinements, allowing independently checked LRAT refutations if a refined formula is unsatisfiable. The [longer-cycle certificate campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50472559902) tests the shorter unresolved anchors using constraints up to length seven, and [additional incremental searches](https://github.com/pragyaangaur/computational-biology/actions/runs/50473072644) and [direct local-state refinement](https://github.com/pragyaangaur/computational-biology/actions/runs/50473119660) cover the remaining SAT-positive relaxed cases. The five first length-seven anchors have also passed independent LRAT checking, bringing dimension-eleven coverage to 23 of 45.

The latest independent LRAT check completes the length-six, distance-three case, bringing the audited dimension-eleven partition to 29 of 45 anchored cases. The [stronger long-anchor searches](https://github.com/pragyaangaur/computational-biology/actions/runs/50475651770) and [distance-seven search](https://github.com/pragyaangaur/computational-biology/actions/runs/50475718044) target earlier long-anchor timeouts. The [triangle input partition](https://github.com/pragyaangaur/computational-biology/actions/runs/50477556827) searches the remaining short cases by the external vertex's input count and polarity. The certified interval remains eleven through twelve.

### Direct Lean proof development

The direct formula generated within Lean is independently refuted in dimensions zero through six, as recorded in [direct-formal-certificates.json](direct-formal-certificates.json). The larger native formula searches are being run with a streaming proof-carrying checker in [StreamingLRAT.lean](StreamingLRAT.lean). Its action-level soundness is checked by Lean, and the prior dimension-six proof with 5,762,487 actions successfully replayed using this implementation.

[InternalAnchorDecision.lean](InternalAnchorDecision.lean) proves a finite CNF refutation is sufficient to establish the anchor existence premise. [PositiveOrdering.lean](PositiveOrdering.lean) and [RootDecision.lean](RootDecision.lean) give an alternative, exhaustive partition by the count of vertices with no positive inputs. This partition is derived from topological ordering of the positive dependency graph and excludes zero or one positive root in any nonempty minimum counterexample. Complete LRAT refutations of its cases would establish the fixed-point theorem of that dimension directly from the theorem for smaller dimensions.

The exact witness search also considers arbitrary replacements of one or more conjunction rows in [row-search.cpp](row-search.cpp) and [subset-search.cpp](subset-search.cpp). Every candidate is checked against all fixed-point assignments and negative simple local cycles, and the subset search retains its other rows exactly. These restricted searches do not by themselves exclude a whole dimension.

The composed Lean range checker has now accepted all certificates through dimension seven. The [replay transcript](experiments/native-range-7.txt) records the eight checked proof lengths, and [native-formal-certificates.json](native-formal-certificates.json) records two independent native refutations for dimension seven. Run `python3 and-nets/replay-native.py 7` from the repository root to regenerate the formulas and compose their proofs within Lean.

The [composed dimension-eight replay](experiments/native-range-8.txt) has now passed. The seven positive-root case refutations are in the native certificate manifest, and `python3 and-nets/replay-native.py 8` regenerates the certificates and combines their soundness proofs. The later [negative-only theorem](NegativeOnly.lean) establishes directly that a minimum counterexample must have at least one positive input edge. Together with the two-root lower bound, the native root partition now needs only counts from two through one less than the dimension.

### Compute resource policy

The research workstation has 16 GiB of RAM. Run large formula generation, SAT searches, certificate replay, and Lean builds on the GitHub-hosted workflows. Local operations are limited to editing, inspecting small metadata, and Git. A local computational run requires a verified memory limit and a single-job lock before execution. Certificate artifacts may be large, so download compact result records for inspection and perform their computational replay on a remote runner.

The native manifest now also records checked refutations for dimension nine with every possible positive-root count (two through eight), for dimension ten with two, three and four positive roots, and for dimension eleven with two positive roots. All seven dimension-nine conditional certificates passed Lean and independent remote formula reconstruction. The [distributed composition of the complete dimension-nine range](https://github.com/pragyaangaur/computational-biology/actions/runs/50489212866) has now passed. The [full replay transcript](experiments/native-range-9.txt) includes every checked certificate and concludes that the fixed-point property holds in every dimension through nine. The exact minimum remains unresolved.

The [distributed range replay workflow](../.github/workflows/and-net-range-replay.yml) regenerates and checks one certificate per remote job, then downloads those proofs into a final remote Lean composition job. This allows mixed proof variants and avoids storing or replaying large certificates on the workstation. The [remote audit workflow](../.github/workflows/and-net-audit.yml) independently reconstructs formula hashes for completed remote certificate results.


### Single positive-target reduction

[SinglePositiveTarget.lean](SinglePositiveTarget.lean) proves that a finite minimum counterexample cannot have every positive input edge entering the same coordinate. Fix that coordinate initially at zero, then construct a face with it set to one while retaining the original values outside the reachability set of alternating negative edges. A reachable positive or negative input would close a negative walk whose literals all localize at the state making exactly the positive inputs true. Consequently the clamped equations and the free equations have a common fixed point.

Together with the earlier negative-only theorem, every minimum counterexample must now have at least two coordinates receiving positive inputs. The mixed root partition therefore requires root counts from two through dimension minus two. The [remote Lean control](https://github.com/pragyaangaur/computational-biology/actions/runs/50491489696) composed the fixed-point property through dimension three using only the dimension-zero, dimension-one and dimension-two LRAT certificates. The [control transcript](experiments/structural-root-bound-control.txt) records the successful composition. Lean reported only its standard propositional extensionality, classical choice and quotient soundness axioms for the new theorem.

The [proof reuse control](https://github.com/pragyaangaur/computational-biology/actions/runs/50490377069) successfully retrieved four previously checked certificates and composed the fixed-point property through dimension three on a fresh remote runner. This permits subsequent range replays to reuse proof artifacts when their generator arguments and formula hashes match. The final composition still checks each reused certificate in Lean.

### Single positive-source reduction

[SinglePositiveSource.lean](SinglePositiveSource.lean) proves that all positive edges cannot leave the same coordinate in a minimum counterexample. With that coordinate initially fixed at zero, every positive target is reachable along an alternating signed path in the local graph at the all-zero state. A reachable negative predecessor of the source would close a negative local walk. Fixing the source to one and retaining the values outside this reachability set therefore produces a fixed point. The `source-root` encoding incorporates this necessary condition by requiring positive edges from two distinct coordinates.

The [remote control](https://github.com/pragyaangaur/computational-biology/actions/runs/50492440341/job/155798168844) compiled the theorem using only propositional extensionality, classical choice and quotient soundness and independently checked the control formula's refutation.

### Sparse-state local graph ranks

The `state-root` variant extends the positive-source encoding with rank and parity constraints at the all-zero state and all states with exactly one active coordinate. At each of these states, every local signed cycle is constrained, including cycles longer than the explicit cycle limit. The [remote control](https://github.com/pragyaangaur/computational-biology/actions/runs/50493417195/job/155800902908) checked the dimension-three formula and compiled its soundness within the mixed range checker. The larger searches target high positive-root counts in dimensions ten and eleven.

### Unified witness and optimality theorem

[RuetWitness.lean](RuetWitness.lean) interprets the finite row representation in the same `Network (Fin n)` type used by the lower-bound certificates. Its general bridge turns the verified fixed-point and local-walk checkers into proofs of `¬ fixed` and `NoDerivativeNegativeCycle`. Lean therefore proves `ruet_counterexample : FixedPointCounterexample 12` directly in the derivative formulation of the conjecture.

[CertifiedRange.lean](CertifiedRange.lean) now defines `IsMinimumCounterexampleDimension` and proves that a completely certified lower range together with the next-dimensional counterexample establishes the exact minimum. The special theorem `ruet_is_minimum_of_range` requires a `FixedRange 11`; the executable reports the exact minimum of twelve only after obtaining that proof from the complete certificate replay. The [remote structural control](https://github.com/pragyaangaur/computational-biology/actions/runs/50494046869) compiled the witness, bridge and optimality theorem using only the standard Lean axioms, with a successful small range replay. The [relevant transcript](experiments/unified-witness-control.txt) records these checks. The premise `FixedRange 11` remains unresolved.

The [three-additional-row contraction campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50490137909) has completed all 18 symmetry-orbit representatives and all 2,160 restricted row subsets. Every subset returned UNSAT in the exploratory exact-cycle search. The [summary](experiments/ruet-contraction-3-rows-11.json) records the solver outcomes. The broader [four-additional-row campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50494182817) is active.

### Complementary root-count certificate cases

The `split-source-root` and `split-state-root` encodings divide one root count into four complementary cases according to whether the final coordinate has at least two positive inputs and whether any of those inputs comes from a nonroot coordinate. Each case can be solved and independently checked on a separate runner. Lean proves that the four cases cover every Boolean assignment to the original assertions, and `RootCaseCertificate.ofSplit` composes their refutations into the original root-count theorem. The replay planner accepts a split only when all four certified masks are present.

The [remote split control](https://github.com/pragyaangaur/computational-biology/actions/runs/50494640996) passed a complete four-case replay for dimension four, including 11,807 checked LRAT actions and the full fixed-point property through four. Its [transcript](experiments/split-root-control.txt) records the composition. The larger [dimension-ten root-eight case](https://github.com/pragyaangaur/computational-biology/actions/runs/50494643503) is now running in four independent jobs.

### Local ranks at graph-dependent states

[ActivationRanking.lean](ActivationRanking.lean) imposes local graph rank and parity constraints at the states that activate all positive inputs of each nonroot row, with each potential positive predecessor omitted in turn. These states depend on the candidate network and capture long cycles that pass through a positive-input row, even when their literal requirements involve several simultaneously active coordinates. The shared ranking proof in [FaceRanking.lean](FaceRanking.lean) establishes soundness for either fixed-face or graph-dependent states.

The [dimension-four control](https://github.com/pragyaangaur/computational-biology/actions/runs/50495424078/job/155808719435) compiled the encoding with the standard Lean axioms and independently checked its LRAT proof. The higher-dimensional `activation-root` searches are active. The [independent audit](https://github.com/pragyaangaur/computational-biology/actions/runs/50496333153) reconstructed the earlier exact-root formula for dimension ten and reproduced its formula hash after the shared-ranking refactor. The previously completed dimension-nine replay remains available.

### Unions of positive requirements and positive sinks

The `union-root` encoding uses complete local graph rankings at zero, at the activation states of individual positive-input rows, and at the unions of the activation states of pairs of those rows. The graph-dependent positive requirements can include each row with an optional predecessor omitted. The additional assertions are simplified using the known positive-root prefix and topological order. The [remote dimension-four union control](https://github.com/pragyaangaur/computational-biology/actions/runs/50496517065/job/155810429312) verified 5,907 LRAT actions and compiled the soundness proof. The high-root-count searches in dimensions ten and eleven are running.

[SinglePositiveSink.lean](SinglePositiveSink.lean) establishes that a minimum counterexample cannot have all positive-edge targets reaching one common vertex by positive paths. Start with a fixed point of the zero face of that vertex. Every strict positive ancestor is then true, and all positive paths to the vertex are simultaneously local when precisely those ancestors are active. If alternating negative changes from the vertex reached a negative input of this ancestry, they would close a negative local walk. The proper face with the vertex set to one and unchanged coordinates outside the alternating reachability set therefore gives a full fixed point. This generalizes the single-positive-target reduction and requires at least two positive sinks in any minimum counterexample. The [remote compiler output](https://github.com/pragyaangaur/computational-biology/actions/runs/50497499241/job/155814891410) checked the theorem using only propositional extensionality, classical choice and quotient soundness. The full `sink-root` formula and its integration are being verified in a [follow-up run](https://github.com/pragyaangaur/computational-biology/actions/runs/50498238827).
