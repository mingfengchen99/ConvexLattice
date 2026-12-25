# ConvexLattice

[中文](README.zh-CN.md) · [Proof guide](docs/ProofGuide.md) · [Lean statements](Statements.lean) · [Verification script](scripts/check.sh)

Lean 4 proofs of the lattice point estimates in *Lattice points on strictly convex C⁴ graphs* by Mingfeng Chen, Yakun Xi and Xuerui Yang.

For a strictly convex function $f$ on $[0,1]$ and a real dilation $N\ge 2$, the quantity of interest is

$$
S_N(f)=\left|\lbrace x\in\mathbb{Z}\mid 0\le x\le N,\quad Nf(x/N)\in\mathbb{Z}\rbrace\right|.
$$

## Results

Write $B_k(f)=\max_{0\le r\le k}\lVert f^{(r)}\rVert_\infty$, including the function itself.
For each $B\ge1$ and $\varepsilon>0$, there is a constant $C(B,\varepsilon)$ such that
$S_N(f)\le C(B,\varepsilon)N^{\alpha+\varepsilon}$ for every admissible $f$ and every real $N\ge2$.
The bounds require no uniform positive lower bound on $f''$.

| Result | Hypotheses in addition to strict convexity | $\alpha$ |
| --- | --- | --- |
| [Theorem 1.1](ConvexGraph/Paper.lean) | $C^4$ with $B_4(f)\le B$, or $C^3$ with $B_3(f)\le B$ and $f'''$ Lipschitz with constant $B$ | $1/2$ |
| [Theorem 1.2](ConvexGraph/Paper.lean) | $C^3$ with $B_3(f)+\mathrm{Var}_{[0,1]}(f''')\le B$ | $1/2$ |
| [Theorem 9.1](ConvexGraph/C3Main.lean) | $C^3$ with $B_3(f)\le B$ | $4/7$ |

[Proposition 8.1](ConvexGraph/Endpoint.lean) gives one fixed strictly convex $C^\infty$ function
with $B_4(f)\le1$ and $f''>0$ on $[0,1)$. For some fixed $c>0$ and infinitely many perfect squares $N$,

$$
S_N(f)\ge \frac{c\sqrt{N\log N}}{\log\log N}.
$$

The [proof guide](docs/ProofGuide.md) connects the paper to the code, including [coefficient packing](ConvexGraph/Lemma41.lean) and [rational directions](ConvexGraph/Lemma51.lean).

## Build and verify

Install [elan](https://github.com/leanprover/elan) and Git. From the directory containing `lakefile.toml`, run

```sh
lake exe cache get
bash scripts/check.sh
```

The first command fetches cached dependencies. The second runs the same checks as [CI](.github/workflows/lean.yml).
For a build without the audit and replays, use `lake build`.
The project pins Lean `v4.32.0-rc1` in [lean-toolchain](lean-toolchain) and all nine dependency revisions in [lake-manifest.json](lake-manifest.json).

- [Statements.lean](Statements.lean) checks the three upper bounds and the lower bound again with the interval, derivatives and integer coordinates written in mathlib notation.
- [Audit.lean](Audit.lean) checks transitive axiom dependencies throughout the library. It permits only `propext`, `Classical.choice` and `Quot.sound`.
- [Replay.lean](Replay.lean) replays the project together against its external imports. Lean's `leanchecker` also replays each module separately. The script compares the list of replayed modules with the source tree.

## Inspect the proofs

After building, open [ConvexGraph.lean](ConvexGraph.lean) or use these commands in a Lean file in the project.

```lean
import ConvexGraph

#check ConvexGraph.theorem_1_1_explicit
#check ConvexGraph.theorem_1_2_explicit
#check ConvexGraph.Packing.lemma_4_1_coefficients
#check ConvexGraph.lemma_5_1
#check ConvexGraph.proposition_8_1
#check ConvexGraph.theorem_9_1_explicit
#print axioms ConvexGraph.theorem_9_1_explicit
```

## Citation and license

Please cite the paper for the mathematics. When referring to the Lean proofs, also include the version or commit you checked. See [CITATION.cff](CITATION.cff).

No project license has been assigned. Dependencies retain their respective licenses.
