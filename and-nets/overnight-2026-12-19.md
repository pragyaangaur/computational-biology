# Research handoff — 19 December 2026

## Objective

Determine the exact minimum dimension $d_\wedge$ of a fixed-point-free and-net with no negative local cycle, and verify the entire result in Lean. The independently checked computational interval remains $11\le d_\wedge\le12$. The complete native Lean range through dimension nine and Ruet's dimension-twelve witness are verified.

## Milestone reached

The new [grouped-root count-seven certificate](https://github.com/pragyaangaur/computational-biology/actions/runs/50510909225) for dimension ten passed the Lean LRAT checker with 2,375,996 proof actions. The native dimension-ten count-two, count-three and count-four cases were already verified. Only counts five and six and the two-target template family remain for full native composition through ten.

[TwoTargetTemplates.lean](TwoTargetTemplates.lean) verifies an exhaustive family of 35 positive graph templates in dimension ten and 56 in dimension eleven. The template and grouped-root encodings, and their complete mixed-case composition, passed the remote structural controls. The fixed-template witness search in dimension eleven checked all 56 templates, returned UNSAT on 51 and timed out on five. No smaller confirmed counterexample has been found.

## Overnight GitHub Actions

All listed calculations are remote. They use the tested Lean toolchain, an independent LRAT checker, bounded solver time, and compact result artifacts. Proof-producing jobs retain checked LRAT artifacts for seven days, so these can be reused on return.

| Run | Work |
|---|---|
| [50509766486](https://github.com/pragyaangaur/computational-biology/actions/runs/50509766486) | All 35 dimension-ten two-target template certificates |
| [50510909225](https://github.com/pragyaangaur/computational-biology/actions/runs/50510909225) | Grouped root counts 5–7 in dimension ten; count 7 checked |
| [50510267953](https://github.com/pragyaangaur/computational-biology/actions/runs/50510267953) | All 56 dimension-eleven two-target template certificates |
| [50510985306](https://github.com/pragyaangaur/computational-biology/actions/runs/50510985306) | Grouped root counts 3–8 in dimension eleven |
| [50505295024](https://github.com/pragyaangaur/computational-biology/actions/runs/50505295024) | Exact cycle refinement on dimension-eleven roots 5, 6, 8 |
| [50506167316](https://github.com/pragyaangaur/computational-biology/actions/runs/50506167316) | Exact six-, seven-, and eight-row distances from a one-cycle dimension-eleven candidate |
| [50511681329](https://github.com/pragyaangaur/computational-biology/actions/runs/50511681329) | Independent audit of root-seven and completed positive-template certificates |

Other earlier SAT campaigns may still be finishing. Check their terminal status and retain only checked proofs or verified witnesses. A successful workflow conclusion alone does not establish UNSAT; inspect its `status.txt`, `result.json` and `lean_checker` fields. Solver status 0 is a timeout or an unresolved case.

## Resume procedure

1. Inspect the live run statuses and download only compact metadata, solver summaries, and any actual candidate witness. The [audit workflow](../.github/workflows/and-net-audit.yml) regenerates formulas remotely and consolidates records into `native-formal-certificates.json`.
2. Audit the finished template and grouped-root batches using the workflow's `runs` input. Merge only the audited records into the checked manifest, retaining previously checked entries.
3. If every dimension-ten native case is covered, dispatch the [distributed Lean range replay](../.github/workflows/and-net-range-replay.yml) with `limit=10` and `reuse_run=50489212866`. The final composition must report the complete fixed-point property through ten.
4. If a dimension-eleven witness is found, verify its fixed-point and negative-local-cycle conditions remotely and instantiate the generic row-witness theorem in `RuetWitness.lean`. Compose it with the full verified range through ten to conclude the exact minimum of eleven.
5. If all dimension-eleven certificate families are complete, run the range replay with `limit=11`. The final Lean theorem then combines the range with Ruet's verified witness and establishes the exact minimum of twelve.
6. Keep the README evidence current after each verified milestone. The [research log](research-log.md) retains historical search details.

Run Lean builds, formula generation, LRAT replay, SAT searches and witness executables on hosted runners. Local work should remain limited to source editing, lightweight metadata inspection and Git. No automatic local research job is required during this pause.
