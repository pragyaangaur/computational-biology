# Minimum dimension of a fixed-point-free and-net without local negative cycles

An and-net is a Boolean network whose component functions are conjunctions of positive or negative literals. The question is the least dimension in which such a network can avoid both a fixed point and a negative cycle in every local interaction graph. Ruet's construction has dimension twelve. Tonello, Farcot and Chaouiya exclude all Boolean networks of dimensions up to five. The catalogue entry is [Left to Solve](https://lefttosolve.com/biology/p/and-net-no-local-negative-cycle-no-fixed-point-min-dimension).

The current searches exclude dimensions six, seven, eight and nine through SAT certificates. An exact derivative checker has reproduced Ruet's dimension-twelve witness. Further search for smaller witnesses is active.

- [Ruet (2016)](https://arxiv.org/abs/1512.01573), Negative local feedbacks in Boolean networks.
- [Tonello, Farcot and Chaouiya (2018)](https://arxiv.org/abs/1803.02095), Local negative circuits and cyclic attractors in Boolean networks with at most five components.

## Replay

The lower-bound encoding and its correctness argument are in [encoding.md](encoding.md). Run `./replay.sh 6` and `./replay.sh 7` from this directory with CaDiCaL 3.0.1 and the repository's Lean toolchain. Each command regenerates the DIMACS formula and its LRAT certificate, then rechecks the certificate using Lean's independently verified LRAT checker. The hashes and audit results are recorded in [certificates.json](certificates.json).

Run `python3 verify.py ruet-12.json` to check the known upper-bound witness by evaluating every state and every local graph. The current certified interval is $10\leq d_\wedge\leq12$.

The anchored search uses the internally local negative-cycle theorem stated in Ruet's Theorem 1(4), along with a reduction lemma for uniform outgoing signs. The proof of the reduction and the case partition appears in [encoding.md](encoding.md). The `anchor-search.py` driver searches individual cases, and `certify-anchors.py` replays their LRAT certificates with the same independent checker.

For dimension eight, the exhaustive anchored cases were all refuted and independently checked. Their 21 CNF and LRAT checksum pairs and Lean checker results are in [certificates-8.json](certificates-8.json). To regenerate them, from the repository root run `python3 and-nets/certify-anchors.py 8 --reduce --output /tmp/and8-certificates.json`.

For dimension nine, all 28 anchored cases have now been excluded. The case list and checked binary LRAT hashes are in [certificates-9.json](certificates-9.json). The shortest-anchor and unary-switching reductions used for this bound are justified in [encoding.md](encoding.md). The resulting interval is $10\leq d_\wedge\leq12$.

The consolidated case certificates can be independently regenerated with `python3 and-nets/replay-list.py and-nets/certificates-9.json --workers 2` from the repository root. This script checks that each generated CNF matches the original checksum before giving a newly produced certificate to Lean. The individual cases use the exact options recorded in their manifest.

The local end-to-end check `./verify-bound.sh` regenerates and rechecks the lower-bound certificates and evaluates the upper-bound witness. It prints the certified enclosure as its last line. This local workflow uses CaDiCaL and Lean, and the individual cases can be replayed separately.

Thirty-four of the 36 dimension-ten shortest-anchor cases have been independently excluded, including the length-two case and all cases of lengths four through nine. The checked certificate hashes are recorded in [certificates-10-partial.json](certificates-10-partial.json). It can be replayed with `python3 and-nets/replay-list.py and-nets/certificates-10-partial.json`. The positive-edge closure and negative-input expansion documented in [encoding.md](encoding.md) are additional exact search restrictions.

The [positive-closure formalization](PositiveClosure.lean) can be checked directly with `lean and-nets/PositiveClosure.lean` from the repository root. The three reduction theorems report only standard Lean axioms.

At the pause on 19 December 2026, the remaining 20 dimension-ten cases are exactly the anchor lengths three through seven. The symbolic two-coordinate face encoding produced the last four high-anchor refutations. Dimension eleven remains open. No smaller witness was found, and the certified interval is still 10 to 12.

The first resumed search refuted the length-seven case with external-anchor distance three using the multi-zero and descendant-closure constraints. Its LRAT certificate passed the independent Lean checker, and the other five length-seven cases have now also been independently refuted. Fourteen dimension-ten cases remain, with anchor lengths three through six. Longer certificate searches are running through the [GitHub Actions campaign](https://github.com/pragyaangaur/computational-biology/actions/runs/50462171654).

The longer search now selects uncertified cases directly from the manifest and can enable the stronger zero-face constraints.

The first length-six exclusion, $(6,2)$, has also passed the independent LRAT checker. Thirteen dimension-ten cases remain.

The first remote runner result refuted $(4,2)$ with an independently checked LRAT certificate. Case $(6,1)$ also passed the local Lean checker. Eleven dimension-ten cases remain.

Two more remote cases, $(4,1)$ and $(5,2)$, and two more local cases, $(6,3)$ and $(6,4)$, have passed independent Lean checks. Only seven dimension-ten cases remain.

The stronger remote campaign also refuted $(5,1)$ and $(5,3)$ with independently checked LRAT proofs. Five dimension-ten cases remain.

The original remote campaign has now independently refuted $(4,3)$ as well. All length-four cases are excluded. The remaining dimension-ten cases are $(3,1)$, $(3,2)$, $(5,4)$ and $(6,5)$.

The [Ruet fixed-point theorem](RuetFixedPoint.lean) checks the twelve-coordinate witness equations directly in Lean. It eliminates the eight auxiliary equations and proves that the four remaining Boolean equations have no solution. The separate [local-cycle proof](RuetLocalCycles.lean) now proves that no simple negative local cycle can occur in this network. Its finite search completeness theorem uses the simultaneous literal requirements of each edge and its computed exclusion is checked by Lean kernel reduction. The independent Python derivative checker still evaluates every state.

The stronger remote campaign completed $(5,4)$ and $(6,5)$, leaving only the two internally local negative triangle cases $(3,1)$ and $(3,2)$. The unary-external-vertex subcases of both triangles have been refuted, with independent certificates in [certificates-10-triangle-subcases.json](certificates-10-triangle-subcases.json). Only the two subcases with at least two external inputs remain.
