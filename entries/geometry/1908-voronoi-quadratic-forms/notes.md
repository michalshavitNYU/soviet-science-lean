## Background

In 1908, the Ukrainian-Russian mathematician Georgy Feodosyevich Voronoi (1868–1908)—a student of
A. A. Markov in St. Petersburg and professor at the University of Warsaw—published two monumental
memoirs in *Journal für die reine und angewandte Mathematik* (Crelle's Journal) in the final year
of his life:

- *Premier mémoire. Sur quelques propriétés des formes quadratiques positives parfaites*,
  *J. Reine Angew. Math.* **133** (1908), 97–178;
- *Deuxième mémoire. Recherches sur les paralléloèdres primitifs*,
  *J. Reine Angew. Math.* **134** (1908), 198–287 (followed posthumously by the second part of the
  *Deuxième mémoire*, **136**, 1909, 67–181).

Together, these memoirs created two pillars of twentieth- and twenty-first-century mathematics.
First, building on Dirichlet's 1850 planar and 3D construction, Voronoi systematically developed
the $n$-dimensional **Voronoi cell** (Dirichlet–Voronoi domain) and the dual Delaunay
triangulation, inaugurating computational and discrete geometry, crystallography, and the theory of
space-filling parallelohedra. Second, resolving a problem opened by A. N. Korkine and
E. I. Zolotarev (1873, 1877), Voronoi proved **Voronoi's Theorem**: a positive-definite quadratic
form is **extreme** (a local maximum of lattice sphere-packing density) if and only if it is both
**perfect** and **eutactic**. Combined with Voronoi's polyhedral reduction theory of the cone of
positive-definite forms (showing there are only finitely many equivalence classes of perfect forms
in each dimension), this theorem remains the primary engine behind the classification of optimal
lattice sphere packings in low dimensions.

Both 1908 memoirs are strictly in the public domain worldwide; no translation is hosted here yet
(an open English translation from the 1908 French *Crelle* scans is welcome). This entry provides
mathematical notes and a complete, axiom-clean Lean 4 formalization of the geometry of Voronoi
cells, the full proof of both directions of Voronoi's Theorem, and its explicit verification on the
hexagonal lattice $A_2$.

## Mathematical summary

### 1. Voronoi cells of point sets and lattices (*Deuxième mémoire*)

Let $E$ be a real inner product space, $S \subseteq E$ a set of sites, and $p \in E$. The
**Voronoi cell** of $p$ with respect to $S$ is
$$V_S(p) = \{\, x \in E : \forall q \in S,\; \|x - p\| \le \|x - q\| \,\}.$$

- **Perpendicular-bisector half-space characterization (`voronoiCell_eq_iInter_halfSpace`):**
  Using $\|x - p\|^2 - \|x - q\|^2 = 2\,\langle x - \tfrac{1}{2}(p + q),\, q - p \rangle$,
  $$V_S(p) = \bigcap_{q \in S} \bigl\{\, x \in E : \bigl\langle x - \tfrac{1}{2}(p + q),\, q - p \bigr\rangle \le 0 \,\bigr\}.$$
- **Closedness, convexity, and site containment (`voronoiCell_isClosed`, `voronoiCell_convex`,
  `mem_voronoiCell_self`):** As an intersection of closed affine half-spaces, $V_S(p)$ is closed
  and convex, and always contains $p$.
- **Disjoint interiors (`voronoiCell_disjoint_interior`):** For distinct sites $p \ne q$ in $S$,
  $\operatorname{int}(V_S(p)) \cap \operatorname{int}(V_S(q)) = \emptyset$. Any point in both
  cells lies on the bisector hyperplane $\langle x - \tfrac{1}{2}(p + q),\, q - p \rangle = 0$,
  and moving slightly in the direction $q - p$ exits $V_S(p)$.
- **Finite covering (`voronoiCell_cover_of_finite`):** If $S$ is finite and nonempty, then
  $\bigcup_{p \in S} V_S(p) = E$.
- **Lattice symmetries (`voronoiCell_addSubgroup_translate`, `voronoiCell_addSubgroup_neg`):**
  For any additive subgroup $\Lambda \le E$ and $v \in \Lambda$,
  $$V_\Lambda(v) = V_\Lambda(0) + v, \qquad x \in V_\Lambda(0) \iff -x \in V_\Lambda(0).$$

### 2. Positive-definite forms, arithmetic minimum, and Hermite's invariant (*Premier mémoire*)

Let $n \ge 1$ and let $A \in \mathrm{Sym}_n(\mathbb{R})$ be symmetric positive definite
($A \succ 0$). Associated with $A$ is the quadratic form $Q_A(v) = v^\mathsf{T} A v$ on
$v \in \mathbb{Z}^n$.

- **Finiteness of sublevel sets (`finite_quadForm_le`):** By spectral decomposition, $A$ satisfies
  a Rayleigh lower bound $c \|x\|_2^2 \le x^\mathsf{T} A x$ with $c = \lambda_{\min}(A) > 0$,
  forcing $\{v \in \mathbb{Z}^n : Q_A(v) \le R\}$ into a bounded integer box and hence to be
  finite.
- **Arithmetic minimum and minimal vectors (`exists_arithmeticMin`, `minimalVectors_finite`,
  `minimalVectors_nonempty`):** The **arithmetic minimum**
  $$\mu(A) = \inf_{v \in \mathbb{Z}^n \setminus \{0\}} v^\mathsf{T} A v$$
  is strictly positive and attained on a finite, nonempty, centrally symmetric set of **minimal
  vectors** $M(A) = \{v \in \mathbb{Z}^n \setminus \{0\} : Q_A(v) = \mu(A)\}$.
- **Hermite's invariant and extreme forms (`hermiteInvariant_pos`, `hermiteInvariant_smul`,
  `IsExtreme`, `IsStrictlyExtreme`):** Hermite's invariant
  $$\gamma(A) = \frac{\mu(A)}{(\det A)^{1/n}} > 0$$
  is invariant under positive rescaling $\gamma(c A) = \gamma(A)$ ($c > 0$). A form $A \succ 0$
  is **extreme** if it is a local maximum of $\gamma$ in the open cone of symmetric
  positive-definite matrices, and **strictly extreme** if $\gamma(A + H) < \gamma(A)$ for every
  sufficiently small symmetric perturbation $H$ not proportional to $A$.

### 3. Determinant calculus and strict concavity of $\log \det$

- **Jacobi's derivative formula (`hasDerivAt_det_add_smul`):** From the elementary Leibniz
  quadratic remainder estimate $|\det(I + B) - (1 + \operatorname{tr} B)| \le n!\, 3^n b^2$ for
  $|B_{ij}| \le b \le 1$,
  $$\left.\frac{d}{dt}\right|_{t=0} \det(A + t H) = (\det A)\,\operatorname{tr}(A^{-1} H).$$
- **Strict concavity of $\log \det$ (`log_det_strictly_concave`):** Congruently reducing $A$ to
  $I$ via $P^\mathsf{T} A P = I$ ($P P^\mathsf{T} = A^{-1}$) and diagonalizing
  $B = P^\mathsf{T} H P$ with eigenvalues $\lambda_1, \dots, \lambda_n$ gives
  $\log \det(A + t H) - \log \det A = \sum_i \log(1 + t \lambda_i) < \sum_i t \lambda_i =
  t\,\operatorname{tr}(A^{-1} H)$ whenever $H = H^\mathsf{T} \ne 0$, $t \ne 0$, and
  $A + t H \succ 0$.

### 4. Voronoi's Theorem (1908, *Premier mémoire*)

For each $v \in \mathbb{Z}^n$, let $v v^\mathsf{T}$ (`rankOne v`) be the associated rank-one
symmetric matrix, which satisfies $\operatorname{tr}(H (v v^\mathsf{T})) = Q_H(v)$.

- **Perfection (`IsPerfect`):** $A$ is **perfect** if every symmetric matrix $H$ with
  $Q_H(v) = 0$ for all $v \in M(A)$ satisfies $H = 0$ (equivalently, $\{v v^\mathsf{T} : v \in M(A)\}$
  spans $\mathrm{Sym}_n(\mathbb{R})$).
- **Eutaxy (`IsEutactic`, `isEutactic_iff_trace`):** $A$ is **eutactic** if there exist strictly
  positive weights $c_v > 0$ ($v \in M(A)$) such that
  $$A^{-1} = \sum_{v \in M(A)} c_v\, v v^\mathsf{T},
    \qquad\text{equivalently}\qquad
    \operatorname{tr}(A^{-1} H) = \sum_{v \in M(A)} c_v\, Q_H(v)
    \quad (\forall H \in \mathrm{Sym}_n(\mathbb{R})).$$
- **Sufficiency (`voronoi_perfect_eutactic_implies_strictly_extreme`):** Suppose $A$ is perfect
  and eutactic. Given a small symmetric perturbation $H$ not proportional to $A$, rescale by
  $1 + \alpha$ where $\alpha = \operatorname{tr}(A^{-1} H)/n$ so that $A + H = (1 + \alpha)(A + K)$
  with $K \ne 0$ and $\operatorname{tr}(A^{-1} K) = 0$. Eutaxy and perfection force
  $\min_{v \in M(A)} Q_U(v) < 0$ on the compact Frobenius unit sphere of trace-zero symmetric
  directions, yielding a uniform linear drop $\mu(A + K) \le \mu(A) - \gamma \|K\|_F$ ($\gamma > 0$).
  Meanwhile $\det(A + K) / \det(A) = \det(I + A^{-1} K) \ge 1 - C \|K\|_F^2$ drops only
  quadratically. Raising to the $n$-th power gives
  $(\mu(A + K) / \mu(A))^n \le 1 - (\gamma / \mu(A)) \|K\|_F < 1 - C \|K\|_F^2 \le \det(A + K) / \det(A)$
  for small $\|K\|_F$, hence $\gamma(A + H) = \gamma(A + K) < \gamma(A)$.
- **Necessity (`voronoi_extreme_implies_perfect`, `voronoi_extreme_implies_eutactic`,
  `voronoi_theorem`):** Both perfection and eutaxy follow from a single unified perturbation lemma:
  if there exists a nonzero symmetric $H$ with $Q_H(v) \ge 0$ for all $v \in M(A)$ and
  $\operatorname{tr}(A^{-1} H) \le 0$, then for small $t > 0$ minimal-vector stability ensures
  $M(A + t H) \subseteq M(A)$, so $\mu(A + t H) \ge \mu(A)$, while strict concavity of
  $\log \det$ gives $\det(A + t H) < \det(A)$, contradicting extremality.
  - *Perfection:* Any nonzero symmetric $H$ vanishing on $M(A)$ satisfies the lemma after replacing
    $H$ with $-H$ if $\operatorname{tr}(A^{-1} H) > 0$.
  - *Eutaxy:* The finitely generated cone $C = \{\sum_{v \in M(A)} d_v v v^\mathsf{T} : d_v \ge 0\}$
    is closed (each $v v^\mathsf{T}$ has trace $\ge 1$, bounding $\sum d_v$ by the trace). If
    $A^{-1} \notin C$, Hahn–Banach separation produces $H$ with $Q_H(v) \ge 0$ on $M(A)$ and
    $\operatorname{tr}(A^{-1} H) < 0$. If $A^{-1} \in C$ yet $A$ is not eutactic, then
    $A^{-1} - \frac{1}{k+1}\sum_{v \in M(A)} v v^\mathsf{T} \notin C$ for all $k$; normalizing
    Hahn–Banach separators to unit Frobenius norm and taking a subsequential limit on the compact
    unit sphere yields a nonzero symmetric $U$ with $Q_U(v) \ge 0$ on $M(A)$ and
    $\operatorname{tr}(A^{-1} U) \le 0$—again contradicting extremality.
- **Full equivalence (`voronoi_theorem`, `voronoi_extreme_iff_strictly_extreme`):**
  $$\operatorname{IsExtreme}(A) \iff \operatorname{IsPerfect}(A) \wedge \operatorname{IsEutactic}(A)
    \iff \operatorname{IsStrictlyExtreme}(A).$$

### 5. Explicit verification: the hexagonal lattice $A_2$

For $A_2 = \begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$:
- $Q_{A_2}(a, b) = 2 a^2 + 2 a b + 2 b^2 = a^2 + b^2 + (a + b)^2$, so $A_2 \succ 0$,
  $\det(A_2) = 3$, and $A_2^{-1} = \frac{1}{3}\begin{pmatrix} 2 & -1 \\ -1 & 2 \end{pmatrix}$;
- $\mu(A_2) = 2$, with exactly six minimal vectors $M(A_2) = \{\pm(1, 0),\, \pm(0, 1),\, \pm(1, -1)\}$;
- $A_2$ is **perfect** (vanishing on $(1, 0), (0, 1), (1, -1)$ forces $H_{00} = H_{11} = H_{01} = 0$)
  and **eutactic** with uniform weight $c_v = \tfrac{1}{6}$ on all six minimal vectors
  ($\sum_{v \in M(A_2)} \tfrac{1}{6} v v^\mathsf{T} = A_2^{-1}$);
- $\gamma(A_2) = 2 / \sqrt{3}$, and by Voronoi's Theorem $A_2$ is **strictly extreme**.

## What the Lean file proves

| Paper / Topic | Lean declaration | Status |
|---|---|---|
| Deuxième mémoire: Bisector half-space formula for Voronoi cells | `voronoiCell_eq_iInter_halfSpace` | proved |
| Deuxième mémoire: Closedness, convexity, site membership | `voronoiCell_isClosed`, `voronoiCell_convex`, `mem_voronoiCell_self` | proved |
| Deuxième mémoire: Disjoint Voronoi interiors & finite covering | `voronoiCell_disjoint_interior`, `voronoiCell_cover_of_finite` | proved |
| Deuxième mémoire: Lattice translation covariance & central symmetry | `voronoiCell_addSubgroup_translate`, `voronoiCell_addSubgroup_neg` | proved |
| Premier mémoire: Finiteness of sublevel lattice points | `finite_quadForm_le` | proved |
| Premier mémoire: Existence & positivity of arithmetic minimum $\mu(A)$ | `exists_arithmeticMin` | proved |
| Premier mémoire: Finiteness & nonemptiness of minimal vectors $M(A)$ | `minimalVectors_finite`, `minimalVectors_nonempty` | proved |
| Premier mémoire: Hermite's invariant $\gamma(A) > 0$ & scale invariance | `hermiteInvariant_pos`, `hermiteInvariant_smul` | proved |
| Determinant calculus: Jacobi's formula $d/dt|_{t=0} \det(A + t H)$ | `hasDerivAt_det_add_smul` | proved |
| Determinant calculus: Strict concavity of $\log \det$ | `log_det_strictly_concave` | proved |
| Premier mémoire: Trace characterization of eutaxy | `isEutactic_iff_trace` | proved |
| Voronoi's Theorem (Sufficiency): Perfect ∧ Eutactic ⇒ Strictly Extreme | `voronoi_perfect_eutactic_implies_strictly_extreme`, `voronoi_perfect_eutactic_implies_extreme` | proved |
| Voronoi's Theorem (Necessity): Extreme ⇒ Perfect ∧ Eutactic | `voronoi_extreme_implies_perfect`, `voronoi_extreme_implies_eutactic`, `voronoi_extreme_implies_perfect_and_eutactic` | proved |
| Voronoi's Theorem (1908): Full equivalence & automatic strictness | `voronoi_theorem`, `voronoi_extreme_iff_strictly_extreme` | proved |
| Hexagonal lattice $A_2$: $\mu$, $M(A_2)$, perfection, eutaxy, $\gamma = 2/\sqrt{3}$, extremality | `hexagonalA2_arithmeticMin`, `hexagonalA2_minimalVectors`, `hexagonalA2_isPerfect`, `hexagonalA2_isEutactic`, `hexagonalA2_hermiteInvariant`, `hexagonalA2_isExtreme` | proved |

## How the formal statements match the paper

- **Coordinate-free Voronoi cells:** Section 1 works in any real `InnerProductSpace ℝ E` (and in
  any `NormedAddCommGroup E` for the metric properties), directly covering Voronoi's $n$-dimensional
  Euclidean spaces and arbitrary lattice subgroups $\Lambda \le E$.
- **Frobenius inner product via `EuclideanSpace`:** Rather than introducing a custom normed space
  instance on symmetric matrices, the compactness and Hahn–Banach separation arguments in Section 4
  embed `Matrix (Fin n) (Fin n) ℝ` into `EuclideanSpace ℝ (Fin n × Fin n)`, where
  $\langle H, X \rangle = \operatorname{tr}(H X)$ for symmetric $X$.
- **Exact eutaxy weights on $A_2$:** Because `minimalVectors A` includes both $v$ and $-v$
  (matching Voronoi's full set of minimal representations), the six minimal vectors
  $\pm(1, 0), \pm(0, 1), \pm(1, -1)$ of $A_2$ yield $\sum_{v \in M(A_2)} v v^\mathsf{T} = 6 A_2^{-1}$,
  giving uniform eutaxy weight $c_v = 1/6$ (corresponding to $1/3$ when summing over antipodal
  pairs).
- **Scope:** Beyond Voronoi's Theorem and Voronoi cells, the 1908–1909 memoirs also develop
  Voronoi's algorithm for enumerating all perfect forms in a given dimension (proving finiteness of
  equivalence classes) and his classification of primitive parallelohedra and $L$-types. The
  present formalization captures the complete geometric foundation of Voronoi cells, the full
  characterization theorem for extreme positive-definite quadratic forms, and the complete planar
  extremal example $A_2$.
