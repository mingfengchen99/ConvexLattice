# Working on the proofs

Start with the [proof guide](docs/ProofGuide.md) or its [Chinese edition](docs/ProofGuide.zh-CN.md).
Use the toolchain and dependency revisions checked into the repository.
After installing elan, run `lake exe cache get` once from the project root.

## Checking a change

To work on one result, build its module and inspect the resulting theorem types. For example, after a change to the proof of Theorem 9.1, run

```sh
lake --wfail build ConvexGraph.C3Main
lake --wfail build ConvexGraph
lake env lean -DwarningAsError=true Statements.lean
```

Run `bash scripts/check.sh` for the full check before submitting a change. The two kernel replays can take several minutes. To reduce memory use, try `LEAN_NUM_THREADS=2 bash scripts/check.sh`.

## Adding a result

- Put library modules under `ConvexGraph/` and import them directly or transitively from [ConvexGraph.lean](ConvexGraph.lean).
- For a paper result, add a statement check in [Statements.lean](Statements.lean) and link the Lean declaration in both proof guides. Keep the order of quantifiers explicit, especially the dependence of constants on the parameters.
- If a proof follows a different argument, explain where the hypothesis or construction changes. Keep the project axiom check in [Audit.lean](Audit.lean) intact.
- When reporting a mismatch, include the paper statement, the Lean declaration and the relevant difference in hypotheses or conclusion.

## Dependency changes

Keep toolchain changes separate from mathematical edits. When changing a dependency, review the resulting `lake-manifest.json` diff and run all checks from a fresh build directory. The regular verification script uses the pinned dependencies.
