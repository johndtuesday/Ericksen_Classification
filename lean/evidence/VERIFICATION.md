# Verification of the conditional Lean source release

**Passed.** All 2,571 production modules and the default umbrella were compiled from the supplied sources. The finite-regularity classification and marked-chart classification type checks passed. The audit traversed the type and proof dependencies of all 9,430 ledger declarations. The only axioms it found were `propext`, `Classical.choice`, and `Quot.sound`.

## What was checked

1. The source checkpoint SHA-256 was `29b3db723be0b2f5e4818d32015c3e617e4b163d36aabcd2dbe11e8556385b1b`. The pinned Lean 4.19.0 executable and the nine exact dependency Git revisions are recorded in [build-inputs.json](build-inputs.json). The build used the precompiled pinned third-party dependencies and started with an empty project object directory.
2. Each retained project source was passed to the pinned Lean compiler, in dependency order, with its project-relative filename and an explicit object output. Parallel independent jobs shared only this fresh project object directory and the third-party dependency path. Outputs reused after restarting the build were accepted only after verifying both hashes and their already-verified project prerequisites. Before packaging, every source SHA-256 and output SHA-256 was checked against [module-build.tsv](module-build.tsv). 123 module log(s) contained compiler warnings; the archive's verification concerns kernel acceptance, exported theorem types and axiom use.
3. The normal Lake environment loaded the resulting objects and checked [Classification.lean](../tests/Classification.lean) and [Route.lean](../tests/Route.lean). The classification test writes out the full coordinate-ring bound and original placement regularity, then applies the existing theorem directly. It also checks the chart equivalence, unconditional sufficiency and compressible affine equivalence.
4. The default umbrella reaches every production module. The loaded environment contains none of the 913 retired modules. The source graph is closed and acyclic. The ledger and paper map have identical declaration/module pairs. For each export, Lean found the actual kernel declaration. The joint axiom audit uses Lean's own proof/type dependencies. The three principal per-theorem axiom reports and both negative controls are in [test-output.txt](test-output.txt).
5. The public package contains project source, build configuration, proof map, tests and evidence. The release manifest records SHA-256 digests of its files. Project build objects and the dependency cache are excluded.

## Scope

The two theorem hypotheses are the ordered dimension bound for the full complex 17-coordinate compatibility ring and the stated analytic interior principle. They remain explicit arguments. This check establishes the conditional classification theorem in the supplied Stage 20 formalization. It does not establish either external input. No paper rewrite or arithmetic replay of the retired route was used in this build.
