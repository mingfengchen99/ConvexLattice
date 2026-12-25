# Proof guide

[Project overview](../README.md) · [中文](ProofGuide.zh-CN.md)

The section numbers follow *Lattice points on strictly convex C⁴ graphs* by Mingfeng Chen, Yakun Xi and Xuerui Yang.
Import [`ConvexGraph`](../ConvexGraph.lean) and prefix the declaration names below with `ConvexGraph.`.
For an upper bound, follow the proof from §2 through §6, then use §7 or §9 according to the regularity of the curve.
The lower bound in §8 has its own construction.

## §1. What is counted

For real $N\ge 2$ and a strictly convex function on $[0,1]$, put

$$
S_N(f)=\left|\lbrace x\in\mathbb{Z}\mid 0\le x\le N,\quad Nf(x/N)\in\mathbb{Z}\rbrace\right|,
\qquad B_k(f)=\max_{0\le r\le k}\lVert f^{(r)}\rVert_\infty.
$$

[`latticeAbscissae`](../ConvexGraph/Paper.lean) is this set of integer abscissae.
`finite_latticeAbscissae` proves finiteness and `ncard_latticeAbscissae` identifies its size with [`count`](../ConvexGraph/Basic.lean).
The enumeration includes both endpoints when they are integral and permits negative ordinates.
[`maxJet`](../ConvexGraph/PaperNorm.lean) uses derivatives within the closed interval, including order zero.

Each upper bound has quantifier order $\forall B\ge1,\ \forall\varepsilon>0,\ \exists C>0,\ \forall f,\ \forall N\ge2$.
Under the indicated hypotheses, $S_N(f)\le C N^{\alpha+\varepsilon}$.

| Result | Hypotheses in addition to strict convexity | $\alpha$ |
| --- | --- | --- |
| [`theorem_1_1_explicit`](../ConvexGraph/Paper.lean) | $C^4$ with $B_4(f)\le B$, or $C^3$ with $B_3(f)\le B$ and $f'''$ Lipschitz with constant $B$ | $1/2$ |
| [`theorem_1_2_explicit`](../ConvexGraph/Paper.lean) | $C^3$ with $B_3(f)+\mathrm{Var}_{[0,1]}(f''')\le B$ | $1/2$ |
| [`theorem_9_1_explicit`](../ConvexGraph/C3Main.lean) | $C^3$ with $B_3(f)\le B$ | $4/7$ |

The two alternatives in Theorem 1.1 share a single constant. No upper bound assumes a positive lower bound on $f''$.

## §2. Curvature and groups

[Triangle](../ConvexGraph/Triangle.lean) bounds twice the area of a triangle of three graph points from above using curvature.
Strict convexity and integrality give the lower bound one. For normalized $C^3$ graphs, `small_curvature` counts at most $2(\sqrt N+1)$ points with $f''\le N^{-1/2}$.
[Groups](../ConvexGraph/Groups.lean) forms consecutive groups of $L$ points in order of abscissa **before** sorting by curvature.
At most $N/H$ groups have span above $H$, and at most one group is incomplete.
By `Groups.short_curvature`, a full group with $L\ge3$ and span $h\le H\le\sqrt N$ starts at a parameter $t_0$ with $\kappa=f''(t_0)>N^{-1/2}$.

## §3. From an arc to a polynomial

Write $\sigma=f'(t_0)$, $v=Y-Y_0-\sigma(X-X_0)$ and $u=X-X_0+\gamma v$.
The local estimates in §§7 and 9 place the group in a tube with $|u|\le bh$ and $|v-(q/h^2)u^2|\le(q/h^2)P^2$.
With $U=u/h$, $V=v/q$, $\delta=(P/h)^2$ and $z=(V-U^2)/\delta$, the adapted monomials are
$z^{\lfloor i/2\rfloor} U^{i\bmod 2} V^r$ for $i+r\le j$.

[`Packing.Tube.basis_change`](../ConvexGraph/Lemma41.lean) gives the change of basis and its determinant.
[Cover](../ConvexGraph/Cover.lean) forces the maximal evaluation minors to vanish by bounding their absolute values strictly below one.
[Factor](../ConvexGraph/Factor.lean) selects a primitive integral factor of degree $e$ vanishing on more than $ej$ points.
[NoLine](../ConvexGraph/NoLine.lean) excludes $e=1$ by strict convexity.

## §4. Coefficient packing

[`Packing.lemma_4_1_coefficients`](../ConvexGraph/Lemma41.lean) fixes $D$, $\eta>0$ and $b\ge1$ before choosing $j_0>D$ and $C>0$.
For $j\ge j_0$ and $e\le D$, assume $N\ge1$, $q>0$, $0<P\le h$, $qP\le1$ and $h/P\le bN$.
Given a primitive polynomial of degree $e$ irreducible over $\mathbb Q$ with more than $ej$ integer zeros in the tube at distinct abscissae,
the adapted expansion is unique and every coefficient satisfies $|c_i|\le C N^\eta(qP)^e$.

- [Bézout](../ConvexGraph/Bezout.lean) uses interpolation and a dimension count to identify the evaluation kernel with the multiples of the factor. Irreducibility over $\mathbb Q$ suffices here.
- [Adapted](../ConvexGraph/Adapted.lean) proves injectivity of multiplication even at $\delta=0$, the limiting case needed for compactness.
- [Completion](../ConvexGraph/Completion.lean) and [Uniform](../ConvexGraph/Uniform.lean) complete columns and compare determinants directly, avoiding a general Gram determinant identity.
- [`Packing.packed_full_group`](../ConvexGraph/PackedGroup.lean) combines §§3 and 4. For fixed $\alpha,\eta>0$ and $b\ge1$, the bounds $qP\le bN^{-\alpha}$ and $h/P\le bN$ suffice for large $N$ and $L>Dj$. This step constructs the polynomial from the points.

## §5. A rational direction

[`lemma_5_1`](../ConvexGraph/Lemma51.lean) chooses $D,j,C,N_0$ from $\eta>0$ alone.
For $\tau>10\eta$, $N\ge N_0$ and the normalized Lipschitz hypothesis of Theorem 1.1, group any subset of the hits with $L>Dj$.
For each full group of span $h\le N^{1/2-\tau}$ and $0<\rho\le\kappa\le2\rho$, some coprime integers $r,s$ satisfy

$$
1\le r\le C N^\eta\frac{h^2}{N\rho},
\qquad \left|\sigma-\frac{s}{r}\right|\le C N^\eta\frac{\rho h^2}{rN}.
$$

[Leading](../ConvexGraph/Leading.lean) bounds the top homogeneous part of the factor.
[Planar](../ConvexGraph/Planar.lean) proves the required two-dimensional estimate directly by reducing a unimodular basis with weighted sizes $m_1\le m_2$ and $m_1m_2\le2qP$.
[Detect](../ConvexGraph/Detect.lean) finds a nonzero integer value on a grid in this basis. This bounds $m_2$ from below and hence $m_1$ from above.
The upper bounds in §§7 and 9 use [`packedDirectionEstimate`](../ConvexGraph/Direction.lean), which applies to either choice of tube.

## §6. Counting short groups

For a dyadic curvature bin starting at $\rho$ and a span bin starting at $u$, the starting slopes have spacing at least $g=\rho u/(2N)$ under the scale conditions.
If $r\le R$, $|s-r\sigma|\le A$ and $AR\le1$, [`Counting.count_curve_groups`](../ConvexGraph/CountingCurve.lean) bounds the count in one denominator bin by $52(1+\rho R)(R+A/g)$.
[`Counting.count_curve_scales`](../ConvexGraph/CountingScales.lean) sums over the three dyadic parameters at a cost of $(1+\log_2N)^3$. The factor $1+\rho R$ matters in §9.

## §7. Bounded variation and the square-root exponent

Take $H=N^{1/2-\tau}$. [Variation](../ConvexGraph/Variation.lean) discards at most $N/H$ short groups where the variation of $f'''$ on the parameter interval exceeds $H/N$.
On the remaining groups [Cubic](../ConvexGraph/Cubic.lean) bounds the cubic Taylor remainder by $Hx^3/(6N^3)$ for $x=X-X_0$.
[Shear](../ConvexGraph/Shear.lean) cancels the cubic term. [`bvTubeEstimate`](../ConvexGraph/BVTube.lean) takes $q=\kappa h^2/(2N)$ and $P=4Hh/(\kappa N)$, giving $qP\le2H^4/N^2$.

[Assembly](../ConvexGraph/Assembly.lean) chooses $\tau=\min(\varepsilon/20,1/40)$, $\eta=\tau/20$ and $L=Dj+1$.
[`bvCore`](../ConvexGraph/Main.lean) permits separate bounds of $B$ on $B_3(f)$ and on the variation of $f'''$.
Both the sum condition of Theorem 1.2 and each alternative in Theorem 1.1 imply these bounds.

## §8. One fixed smooth graph

[`proposition_8_1`](../ConvexGraph/Endpoint.lean) fixes a strictly convex $f\in C^\infty([0,1])$ with $f''>0$ on $[0,1)$ and $B_4(f)\le1$.
There exists $c>0$ such that infinitely many perfect squares $N$ satisfy $\log N>1$ and

$$
 S_N(f)\ge \frac{c\sqrt{N\log N}}{\log\log N}.
$$

[ArcLengths](../ConvexGraph/ArcLengths.lean) uses a different dyadic partition with $\sum_{i\ge0}3u_i^2=1$ and successive width ratios $1,1/2,1/4$.
[JoinTemplate](../ConvexGraph/JoinTemplate.lean) smooths all three types of join with positive second derivative.
[ChartMatch](../ConvexGraph/ChartMatch.lean) preserves the middle half of each parameter interval.
[ChartBounds](../ConvexGraph/ChartBounds.lean) and [ArcExtend](../ConvexGraph/ArcExtend.lean) extend every positive-order derivative by zero at $1$ and normalize the function by a fixed positive integer $d$.
For $L=3d\cdot 16^m$, [ArcLower](../ConvexGraph/ArcLower.lean) counts at least $(L/2)\sum_{i<m}u_i$ points at $N=L^2$. Only the dilation varies.

## §9. General $C^3$ graphs

Take $\tau=\varepsilon$, $\eta=\tau/4$ and $H=N^{3/7-\tau}$.
[`c3_tube`](../ConvexGraph/C3Tube.lean) uses $\gamma=0$, $q=\kappa h^2/(2N)$ and $P^2=h^3/(\kappa N)$.
The permitted error is three times the quadratic Taylor remainder bound $h^3/(6N^2)$.
The estimates $qP\le N^{-7\tau/2}$, $P\le h$ and $\kappa P\le N^{1/7}$ give two simultaneous bounds on the denominator.

For $M=C_0 N^\eta$, [C3Count](../ConvexGraph/C3Count.lean) takes $R=\min(MH,MN^{1/7}/\rho)$ and $A=8M\rho u^2/N$.
The second bound keeps $\rho R\le MN^{1/7}$, so one bin costs at most $1768M^2N^{1/7}H$.
[C3Scale](../ConvexGraph/C3Scale.lean) absorbs the logarithms using $2\eta<\tau$.
The short groups contribute $O_\varepsilon(N^{4/7})$ points and the long groups cost $O_\varepsilon(N/H)$ after normalization.
[`theorem_9_1_explicit`](../ConvexGraph/C3Main.lean) restores general $B$ by applying the normalized estimate to $(f/b,bN)$ for an integer $b>B$.
