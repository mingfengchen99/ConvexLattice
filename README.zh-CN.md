# ConvexLattice · 严格凸图像上的格点

[English](README.md) · [中文证明指南](docs/ProofGuide.zh-CN.md) · [定理签名](Statements.lean) · [验证脚本](scripts/check.sh)

这个 Lean 4 工程形式化了 Mingfeng Chen、Yakun Xi、Xuerui Yang 的论文 *Lattice points on strictly convex C⁴ graphs* 中的格点计数结果。

给定 $[0,1]$ 上的严格凸函数 $f$ 和实数 $N\ge2$，将图像沿两个坐标轴同时放大 $N$ 倍，所得格点数为

$$
S_N(f)=\left|\lbrace x\in\mathbb{Z}\mid 0\le x\le N,\quad Nf(x/N)\in\mathbb{Z}\rbrace\right|.
$$

## 数学结果

记 $B_k(f)=\max_{0\le r\le k}\lVert f^{(r)}\rVert_\infty$，其中零阶项为函数本身。
对每个 $B\ge1$ 和 $\varepsilon>0$，存在只依赖于这两个参数的常数 $C(B,\varepsilon)$，
使所有满足相应条件的函数和所有实数 $N\ge2$ 都有 $S_N(f)\le C(B,\varepsilon)N^{\alpha+\varepsilon}$。
三条上界均无需假设 $f''$ 有一致正下界。

| 结果 | 严格凸性之外的条件 | $\alpha$ |
| --- | --- | --- |
| [定理 1.1](ConvexGraph/Paper.lean) | $C^4$ 且 $B_4(f)\le B$，或 $C^3$ 且 $B_3(f)\le B$ 并且 $f'''$ 的 Lipschitz 常数至多为 $B$ | $1/2$ |
| [定理 1.2](ConvexGraph/Paper.lean) | $C^3$ 且 $B_3(f)+\mathrm{Var}_{[0,1]}(f''')\le B$ | $1/2$ |
| [定理 9.1](ConvexGraph/C3Main.lean) | $C^3$ 且 $B_3(f)\le B$ | $4/7$ |

[命题 8.1](ConvexGraph/Endpoint.lean) 构造了一个固定的 $C^\infty$ 严格凸函数，满足 $B_4(f)\le1$ 且在 $[0,1)$ 上有 $f''>0$。
存在固定常数 $c>0$，使无穷多个完全平方数 $N$ 满足

$$
S_N(f)\ge \frac{c\sqrt{N\log N}}{\log\log N}.
$$

[中文证明指南](docs/ProofGuide.zh-CN.md) 列出了论文与源码的对应关系，包括[引理 4.1 的系数估计](ConvexGraph/Lemma41.lean)和[引理 5.1 的有理方向](ConvexGraph/Lemma51.lean)。

## 构建和验证

安装 [elan](https://github.com/leanprover/elan) 和 Git，在含有 `lakefile.toml` 的工程目录中运行

```sh
lake exe cache get
bash scripts/check.sh
```

第一条命令获取依赖缓存，第二条运行与 [GitHub Actions](.github/workflows/lean.yml) 相同的检查。仅编译时可使用 `lake build`。
[lean-toolchain](lean-toolchain) 固定 Lean `v4.32.0-rc1`，[lake-manifest.json](lake-manifest.json) 锁定全部九项依赖。

- [Statements.lean](Statements.lean) 直接用 mathlib 记号写出区间、导数和整数坐标，再次验证三条上界和一条下界。
- [Audit.lean](Audit.lean) 检查整个证明库对公理的传递依赖，只允许 `propext`、`Classical.choice` 和 `Quot.sound`。
- [Replay.lean](Replay.lean) 在只含外部依赖的新环境中合并重放工程声明。Lean 自带的 `leanchecker` 再逐模块重放，脚本核对重放清单是否与源码树一致。

## 查看定理

编译后可以打开 [ConvexGraph.lean](ConvexGraph.lean)，也可以在工程内的 Lean 文件中运行以下命令。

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

## 引用与许可证

引用数学结果时请注明原论文。引用 Lean 形式化时，请一并注明所核验的版本或提交，详见 [CITATION.cff](CITATION.cff)。

项目暂未指定许可证。各项依赖沿用各自的许可证。
