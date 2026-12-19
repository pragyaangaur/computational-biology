# Computational biology

This repository studies open problems in mathematical biology. It records analytical proofs, formal verifications and reproducible computational experiments, including unsuccessful searches.

## Research

| Area | Problem | Current result |
| --- | --- | --- |
| Population genetics | [Luria-Delbrück critical thresholds](luria-delbruck/README.md) | The full conjecture is proved in Lean 4, together with the sharp finite canonical sequence criterion. |
| Gene regulatory networks | [Minimum dimension of a fixed-point-free and-net without local negative cycles](and-nets/README.md) | Work in progress. Independently checked LRAT certificates exclude dimensions six through ten. The certified interval is 11 to 12. |

## Papers

- [Critical thresholds for the canonical sequence of discretised Luria-Delbrück mutation laws](luria-delbruck/paper/paper.pdf). The [LaTeX source](luria-delbruck/paper/paper.tex) and [formal proof](luria-delbruck/LuriaDelbruck/Proof.lean) accompany the paper.

The repository contains ongoing research and is released under the MIT license. Each project includes its own statements, evidence and verification instructions.
