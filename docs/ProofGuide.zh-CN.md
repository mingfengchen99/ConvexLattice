# 证明指南

[返回项目首页](../README.zh-CN.md) · [English](ProofGuide.md)

章节编号对应 Mingfeng Chen、Yakun Xi、Xuerui Yang 的 *Lattice points on strictly convex C⁴ graphs*。
导入 [ConvexGraph](../ConvexGraph.lean) 后，下列声明名均以 `ConvexGraph.` 开头，表中省略此前缀。
从第 2 至 6 节的共同论证出发，第 7 节和第 9 节分别处理不同的正则性条件。第 8 节独立构造下界例子。

| 论文结果 | Lean 入口 | 结论 |
| --- | --- | --- |
| 定理 1.1 | [`theorem_1_1_explicit`](../ConvexGraph/Paper.lean) | 同一个常数同时适用于 $C^4$ 和三阶导数 Lipschitz 的 $C^3$ 情形。 |
| 定理 1.2 | [`theorem_1_2_explicit`](../ConvexGraph/Paper.lean) | 0 至 3 阶导数的共同上确界加上三阶导数的总变差至多为 $B$。 |
| 引理 4.1 | [`Packing.lemma_4_1_coefficients`](../ConvexGraph/Lemma41.lean) | 适配基展开唯一，每个系数都有统一上界。 |
| 引理 5.1 | [`lemma_5_1`](../ConvexGraph/Lemma51.lean) | 归一化的 Lipschitz 情形给出正分母和互素整数对，两个界都使用实际跨度 $h$。 |
| 命题 8.1 | [`proposition_8_1`](../ConvexGraph/Endpoint.lean) | 同一个光滑严格凸函数在无穷多个平方尺度上超过平方根量级。 |
| 定理 9.1 | [`theorem_9_1_explicit`](../ConvexGraph/C3Main.lean) | 一般 $C^3$ 严格凸图像的 $4/7+\varepsilon$ 上界，适用于实数 $N\ge2$。 |

## 定理 1.1、1.2 与原文的对应

两个主定理都先量化 $B\ge1$ 和 $\varepsilon>0$，随后给出 $C>0$，再量化严格凸函数 $f$ 及任意实数 $N\ge2$，并证明

$$
\left|\lbrace x\in\mathbb{Z}\mid 0\le x\le N,\quad Nf(x/N)\in\mathbb{Z}\rbrace\right|
\le C N^{1/2+\varepsilon}.
$$

- [Paper.lean](../ConvexGraph/Paper.lean) 中的 `finite_latticeAbscissae` 与 `ncard_latticeAbscissae` 证明这个整数集有限，并且其基数等于内部使用的自然数枚举。当端点为格点时也计入，纵坐标允许为负。
- [PaperNorm.lean](../ConvexGraph/PaperNorm.lean) 用扩展非负实数上的上确界定义 `maxJet`。定理 `bvHyp_iff_maxJet` 验证了和式条件与内部表述等价。各阶导数包括端点处的区间内导数，使用 `iteratedDerivWithin`。
- 核心结论 `bvCore` 允许导数范数与变差分别不超过 $B$。因此定理 1.2 的和式条件、定理 1.1 的两个正则性条件均能推出所需估计。

## 第 2 节 · 三点面积与分组

[Triangle](../ConvexGraph/Triangle.lean) 利用严格凸性和整数坐标，证明图像上三个不同格点所成三角形的面积至少为 $1/2$。结合二阶导数给出的面积上界，归一化的 $C^3$ 图像上满足 $f''\le N^{-1/2}$ 的格点至多有 $2(\sqrt N+1)$ 个。

[Groups](../ConvexGraph/Groups.lean) 按横坐标从小到大每 $L$ 个格点分为一组，再对整组按首点曲率分桶。跨度大于 $H$ 的组至多有 $N/H$ 个，最后至多一组不满。若 $L\ge3$，整组跨度 $h\le H\le\sqrt N$，则由 §2 的面积界得首点曲率 $\kappa=f''(t_0)>N^{-1/2}$。

## 第 3 节 · 从短弧到整系数多项式

取 $\sigma=f'(t_0)$，令 $v=Y-Y_0-\sigma(X-X_0)$ 和 $u=X-X_0+\gamma v$。第 7、9 节在不同正则性下分别选择管状邻域。设 $U=u/h$、 $V=v/q$、 $\delta=(P/h)^2$ 和 $z=(V-U^2)/\delta$。

[Lemma41](../ConvexGraph/Lemma41.lean) 中的 `Packing.Tube.basis_change` 给出适配基及换基行列式。[Cover](../ConvexGraph/Cover.lean) 证明求值矩阵的最大阶子式绝对值小于 1，利用整数性得到消失多项式。[Factor](../ConvexGraph/Factor.lean) 找到次数为 $e$ 且在超过 $ej$ 个点上消失的本原不可约因子。[NoLine](../ConvexGraph/NoLine.lean) 由严格凸性排除一次因子。

## 引理 4.1 的系数估计

固定次数上界 $D$、任意 $\eta>0$ 及统一的几何常数 $b\ge 1$，先选取 $j_0>D$ 与 $C>0$。对于任意 $j\ge j_0$、 $e\le D$，若以下假设成立，适配基展开唯一，且每个系数都满足

$$
 |c_i|\le C N^\eta\big((qP)^2\big)^{e/2}=C N^\eta(qP)^e .
$$

- $N\ge1$， $q>0$， $0<P\le h$， $qP\le1$， $h/P\le bN$。
- $\Phi$ 为本原整系数多项式，总次数恰为 $e$，在 $\mathbb Q$ 上不可约。原文使用绝对不可约。此处在有理数域完成消失空间的维数论证，因而较弱的不可约条件已足够。
- 至少有 $ej+1$ 个横坐标互异的整数点满足 $\Phi(X,Y)=0$。置 $v=Y-Y_0-\sigma(X-X_0)$、 $u=X-X_0+\gamma v$。逐点要求 $|u|\le bh$ 以及 $|v-(q/h^2)u^2|\le(q/h^2)P^2$。

$C$ 与 $j_0$ 在曲线、点集、多项式和尺度之前选定。`Tube.Expands` 表示在整个实平面成立的多项式函数恒等式。适配基按 $i+r\le e$ 编号，对应 $z^{\lfloor i/2\rfloor}U^{i\bmod 2}V^r$。范数版中的 $K$ 表示统一常数，逐系数版改用 $C$，以便与论文的 $K=(qP)^2$ 区分。

| 证明环节 | 可检查的结果 |
|---|---|
| 消失空间与秩 | [Bezout](../ConvexGraph/Bezout.lean) 的 `dvd_of_many_zeros`、`ker_ev_eq_range`、`rank_ev` 通过插值和有限维计数证明所需的 Bézout 特例。[Rank](../ConvexGraph/Rank.lean) 选出独立求值行。 |
| 适配基与乘法 | [Adapted](../ConvexGraph/Adapted.lean) 的 `mulMatrix_injective` 包含退化端点 $\delta=0$。[Coordinates](../ConvexGraph/Coordinates.lean) 证明换基与乘法相容。`Tube.basis_change` 给出换基行列式。 |
| 体积比较 | [Completion](../ConvexGraph/Completion.lean) 从逐素数满列秩得到非零整数乘子。[Uniform](../ConvexGraph/Uniform.lean) 在单位球面与 $[0,1]$ 的乘积上选取有限个补列矩阵。这条路线直接比较行列式，省去一般的 Gram 恒等式。 |
| 一致常数与指数 | [Degrees](../ConvexGraph/Degrees.lean)、[Volume](../ConvexGraph/Volume.lean)、[RowBound](../ConvexGraph/RowBound.lean) 同时控制所有 $e\le D$，把额外幂次吸收到 $N^\eta$ 中。[FrameBound](../ConvexGraph/FrameBound.lean) 和 [Lemma41](../ConvexGraph/Lemma41.lean) 合并这些结论。 |

[PackedGroup](../ConvexGraph/PackedGroup.lean) 进一步消去了给定多项式的前提。`packed_full_group` 从一整组实际格点、管状邻域条件、 $qP\le bN^{-\alpha}$ 和 $h/P\le bN$ 出发，其中任意固定的 $\alpha>0$ 均可。它先用小行列式得到整组消失式，选出包含超过 $ej$ 个点的本原因子，再由严格凸性排除一次因子，最终得到 $2\le e\le D$ 及上述估计。

## 引理 5.1 的证明

令 $\sigma=f'(t_0)$ 且 $\rho\le f''(t_0)\le2\rho$。对 $0<\eta<\tau/10$，Lean 证明充分大的 $N$ 下每个满足条件的短组都存在互素整数 $r,s$，满足

$$
 1\le r\le C N^\eta\frac{h^2}{N\rho},
 \qquad \left|\sigma-\frac{s}{r}\right|\le C N^\eta\frac{\rho h^2}{rN}.
$$

在 `lemma_5_1` 中， $D,j,C,N_0$ 只依赖 $\eta$。组长可以取任意 $L>Dj$。允许先选取任意格点子集，再依横坐标分组，因此包含原文按曲率分桶的分法。

1. [Leading](../ConvexGraph/Leading.lean) 将展开式缩放，对非零缩放参数建立等式，再由连续性取零，提取最高次齐次式。用引理 4.1 得到其在各整数方向上的上界。
2. [Planar](../ConvexGraph/Planar.lean) 在整基中最小化两个向量的加权最大范数之和。最近整数约化给出 $m_1m_2\le 2qP$，且行列式绝对值为 1。这一步直接证明了本文需要的二维结论。
3. [Detect](../ConvexGraph/Detect.lean) 对两个独立整向量张成的 $(e+1)\times(e+1)$ 网格做两次插值，保证最高次齐次式在某个网格点取非零整数值。
4. [ShortVector](../ConvexGraph/ShortVector.lean) 利用整数绝对值至少为 1 推出 $m_2$ 的下界，继而得到 $m_1$ 的上界。[Direction](../ConvexGraph/Direction.lean) 反解剪切坐标。[Reduced](../ConvexGraph/Reduced.lean) 排除垂直方向并保证分母为正、分子分母互素。

## 第 6、7 节 · 从局部估计到定理 1.1 和 1.2

[Assembly](../ConvexGraph/Assembly.lean) 选取 $\tau=\min(\varepsilon/20,1/40)$、 $\eta=\tau/20$ 与 $L=Dj+1$。[Main](../ConvexGraph/Main.lean) 把下列结果接入计数证明。

| 环节 | 关键文件与结果 |
|---|---|
| 三点面积与分组 | [Triangle](../ConvexGraph/Triangle.lean) 给出 $2/3$ 界和小曲率点数上界 $2(\sqrt N+1)$。[Groups](../ConvexGraph/Groups.lean) 先全局分组，长组至多 $N/H$ 个。跨度至多 $\sqrt N$ 且含至少三点的整组，首点曲率严格大于 $1/\sqrt N$。 |
| 组内变差与 Taylor 余项 | [Variation](../ConvexGraph/Variation.lean) 证明变差超过 $H/N$ 的坏短组至多 $N/H$ 个。[Cubic](../ConvexGraph/Cubic.lean) 在原闭区间上控制导数，给出 $Hx^3/(6N^3)$ 的余项界。 |
| 剪切与管状邻域 | [Shear](../ConvexGraph/Shear.lean) 消去三次项。[BVTube](../ConvexGraph/BVTube.lean) 的 `bvTubeEstimate` 取 $q=\rho h^2/(2N)$、 $P=4Hh/(\rho N)$，从而 $qP\le2H^4/N^2$。这里 $\rho$ 取首点实际曲率。 |
| 有理方向 | [Direction](../ConvexGraph/Direction.lean) 的 `packedDirectionEstimate` 与引理 5.1 共用整基及最高次齐次式的证明。在 BV 计数中，分母上界放宽到使用 $H^2$，斜率误差仍用 $h^2$。单独证明引理 5.1 时则在局部 Taylor 估计中取 $H=h$。 |
| 分桶与求和 | [Counting](../ConvexGraph/Counting.lean)、[CountingCurve](../ConvexGraph/CountingCurve.lean) 给出单桶上界 $52(1+\rho R)(R+A/g)$。[CountingScales](../ConvexGraph/CountingScales.lean) 对曲率、跨度、分母分桶，吸收对数因子并补小 $N$。 |
| 恢复一般参数 | [Rescale](../ConvexGraph/Rescale.lean) 处理三阶导数总变差及格点计数的伸缩。[Reduction](../ConvexGraph/Reduction.lean) 给出 `bvCore_of_local_directions`。 |

## 第 8 节 · 固定曲线上的下界

[命题 8.1](../ConvexGraph/Endpoint.lean) 构造**同一个**光滑严格凸函数 $f$，满足 $f''>0$ 于 $[0,1)$ 且 $\max_{0\le r\le4}\lVert f^{(r)}\rVert_\infty\le1$。存在固定 $c>0$，使无穷多个完全平方数 $N$ 满足

$$
 \log N>1,\qquad S_N(f)\ge \frac{c\sqrt{N\log N}}{\log\log N}.
$$

- **弧段长度。** [ArcLengths](../ConvexGraph/ArcLengths.lean) 采用另一种二进分块。对 $i\ge0$ 取 $k=\lfloor\log_4(i+4)\rfloor$、 $\ell=\lfloor\log_2(k+1)\rfloor$、 $u_i=1/(3\cdot2^{k+\ell})$。证明 $\sum_i 3u_i^2=1$ 及 $u_i^{-1}\le3\sqrt{i+4}(k+1)$。相邻参数之比可为 $1,1/2,1/4$，比原文多一种情形。
- **光滑拼接。** [SmoothAbs](../ConvexGraph/SmoothAbs.lean) 构造光滑凸的绝对值近似。[JoinTemplate](../ConvexGraph/JoinTemplate.lean) 同时处理三种比值并证明二阶导数为正。[ArcCover](../ConvexGraph/ArcCover.lean) 和 [ChartMatch](../ConvexGraph/ChartMatch.lean) 证明相邻表达式在重叠处相同，每条抛物弧的参数中段 $[u_i/4,3u_i/4]$ 精确保留。
- **端点与归一化。** 取 $a_i=16^{-(i+1)}$。[ArcDecay](../ConvexGraph/ArcDecay.lean) 和 [ChartBounds](../ConvexGraph/ChartBounds.lean) 证明对每个正阶 $r$，导数的尺度因子 $a_i u_i^{1-2r}$ 趋于零。[ArcExtend](../ConvexGraph/ArcExtend.lean) 在 $1$ 处逐阶延拓，随后用固定的正整数 $d$ 除函数值，使前五个范数均不超过 1。
- **完全平方数。** [ArcCount](../ConvexGraph/ArcCount.lean) 对中段格点作单射计数。[ArcLower](../ConvexGraph/ArcLower.lean) 取 $L=3d\cdot 16^m$ 清除前 $m$ 段的分母，得到 $S_{L^2}(f)\ge (L/2)\sum_{i<m}u_i$。[ArcLog](../ConvexGraph/ArcLog.lean) 将它换算为目标下界。令 $m$ 增大便得到无穷多个不同的平方数，整个过程保持 $f,d,c$ 固定。

## 第 9 节 · 一般 $C^3$ 情形

[定理 9.1](../ConvexGraph/C3Main.lean) 先固定 $B\ge1$ 和 $\varepsilon>0$，再选取 $C=C(B,\varepsilon)>0$。每个在 $[0,1]$ 上严格凸、属于 $C^3$ 且满足 $\max_{0\le r\le3}\lVert f^{(r)}\rVert_\infty\le B$ 的函数，对每个实数 $N\ge2$ 都满足

$$
 S_N(f)=\left|\lbrace x\in\mathbb{Z}\mid 0\le x\le N,\quad Nf(x/N)\in\mathbb{Z}\rbrace\right|
 \le C N^{4/7+\varepsilon}.
$$

这里没有三阶导数的总变差或 Lipschitz 条件，也没有对 $f''$ 增加一致正下界。短组首点的曲率下界由三点面积估计推出。

1. **二次近似。** 归一化至 $B=1$ 后，取 $\tau=\varepsilon$、 $\eta=\tau/4$ 和 $H=N^{3/7-\tau}$。对于跨度 $h\le H$ 的整组，记首点处 $\kappa=f''(t_0)$、 $\sigma=f'(t_0)$。[C3Tube](../ConvexGraph/C3Tube.lean) 直接证明二次 Taylor 余项至多为 $h^3/(6N^2)$。不作剪切，取 $a=\kappa/(2N)$、 $q=ah^2$ 和 $P^2=h^3/(\kappa N)$。管状邻域允许的误差 $aP^2$ 为上述余项界的三倍，仍有 $qP\le N^{-7\tau/2}$、 $P\le h$ 和 $\kappa P\le N^{1/7}$。
2. **方向与分母。** [C3Main](../ConvexGraph/C3Main.lean) 复用 [第 4 节的整组估计](../ConvexGraph/PackedGroup.lean) 和 [第 5 节的整数方向估计](../ConvexGraph/Direction.lean)。取 $M=C_0 N^\eta$。充分大的 $N$ 下，排除垂直方向后得到 $1\le r\le MH$、 $r\kappa\le MN^{1/7}$ 及 $|s-r\sigma|\le M\kappa h^2/N$。
3. **保留曲率因子。** 当 $\rho\le\kappa\le2\rho$ 和 $u\le h\le2u$ 时，[C3Count](../ConvexGraph/C3Count.lean) 取 $R=\min(MH,MN^{1/7}/\rho)$ 和 $A=8M\rho u^2/N$。第 6 节的单桶估计中 $1+\rho R$ 可能随 $N$ 增大。第二个分母界给出 $\rho R\le MN^{1/7}$，也保证大尺度上 $AR\le1$。按曲率、跨度及分母求和后，短组数至多为 $1768(1+\log_2N)^3 M^2N^{1/7}H$。
4. **求和与伸缩。** [C3Scale](../ConvexGraph/C3Scale.lean) 利用 $2\eta<\tau$ 吸收三个对数因子。短组贡献为 $O_\varepsilon(N^{4/7})$，长组数至多 $N/H=N^{4/7+\varepsilon}$，末尾至多一组不满。小尺度直接用 $\lfloor N\rfloor+1$。最后选定整数 $b>B$，以 $(f/b,bN)$ 恢复一般参数，见 [Rescale](../ConvexGraph/Rescale.lean)。
