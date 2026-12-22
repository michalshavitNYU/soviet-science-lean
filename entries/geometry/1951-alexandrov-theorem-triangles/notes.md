## Background

Aleksandr Danilovich Alexandrov (1912–1999)—leader of the Leningrad school of geometry,
rector of Leningrad State University (1952–1964), and founder of the intrinsic geometry of
convex surfaces—published *"Теорема о треугольниках в метрическом пространстве и некоторые
ее приложения"* (*Trudy Matematicheskogo Instituta imeni V. A. Steklova* **38**, 1951, 5–23)
as the starting point of **metric comparison geometry**.

Classical Riemannian geometry defines sectional curvature through second derivatives of a
smooth metric tensor. Alexandrov asked a far more fundamental question: *how can one define
and analyze upper curvature bounds $K \le \kappa$ in an arbitrary geodesic metric space $(X, d)$
with no differentiable structure at all?* His answer—comparing geodesic triangles in $X$
against model triangles of the same side lengths in the constant-curvature surface $M^2_\kappa$
(the Euclidean plane $\mathbb{R}^2$ when $\kappa = 0$)—became the cornerstone of modern
metric geometry, later popularized as $\mathrm{CAT}(\kappa)$ spaces by M. Gromov (honoring
É. Cartan, A. D. Alexandrov, and V. A. Toponogov) and developed deeply by Yu. G. Reshetnyak,
F. Bruhat and J. Tits, M. Bridson, and A. Haefliger.

Because the 1951 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of Euclidean comparison
triangles, Alexandrov's $\mathrm{CAT}(0)$ comparison condition, angle monotonicity, existence
of Alexandrov angles and the angle-sum defect $\le \pi$, uniqueness of geodesics and midpoints,
distance convexity, Reshetnyak's quadruple inequality, unique non-expansive metric projection
onto closed geodesically convex sets (with the obtuse angle criterion), and unique
circumcenters / Bruhat–Tits fixed points.

## Mathematical summary

### 1. Euclidean comparison triangles and comparison angles (§§1–2)

For any triple of points $(x, y, z)$ in an arbitrary metric space $(X, d)$, the triangle
inequalities guarantee the existence of a **Euclidean comparison triangle**
$(\bar{x}, \bar{y}, \bar{z})$ in $\mathbb{R}^2$ with identical side lengths
$$d(\bar{x}, \bar{y}) = d(x, y), \qquad d(\bar{y}, \bar{z}) = d(y, z), \qquad d(\bar{z}, \bar{x}) = d(z, x).$$
Given side lengths $a \ge 0$ and $b, c > 0$ satisfying the triangle inequalities, the
**Euclidean comparison cosine** and **comparison angle** opposite side $a$ are defined by the
Law of Cosines:
$$\operatorname{compCos}(a; b, c) = \frac{b^2 + c^2 - a^2}{2bc} \in [-1, 1], \qquad
  \bar{\gamma}(a; b, c) = \arccos\!\left(\frac{b^2 + c^2 - a^2}{2bc}\right) \in [0, \pi].$$
Key elementary properties established first:
- **Monotonicity in the opposite side:** For fixed $b, c > 0$,
  $\bar{\gamma}(a_1; b, c) \le \bar{\gamma}(a_2; b, c) \iff a_1 \le a_2$.
- **Euclidean angle sum:** For any $a, b, c > 0$ satisfying the triangle inequalities,
  $\bar{\gamma}(a; b, c) + \bar{\gamma}(b; c, a) + \bar{\gamma}(c; a, b) = \pi$.

### 2. Geodesic segments and Alexandrov's $\mathrm{CAT}(0)$ condition (§§2–4)

A **constant-speed geodesic segment** from $y$ to $z$ is a map $\gamma : [0, 1] \to X$ with
$\gamma(0) = y$, $\gamma(1) = z$, and $d(\gamma(s), \gamma(t)) = |s - t|\,d(y, z)$ for all
$s, t \in [0, 1]$.

For any triangle $(x, y, z)$ in $X$, any Euclidean comparison triangle $(\bar{x}, \bar{y}, \bar{z})$
in $\mathbb{R}^2$, and the comparison point $\bar{p} = (1 - t)\bar{y} + t\bar{z}$ on
$[\bar{y}, \bar{z}]$, Stewart's identity in any real inner product space yields the exact formula
$$d(\bar{x}, \bar{p})^2 = (1 - t)\,d(x, y)^2 + t\,d(x, z)^2 - t(1 - t)\,d(y, z)^2.$$
Consequently, Alexandrov's geometric triangle-thinness comparison
$$d(x, \gamma(t)) \le d(\bar{x}, \bar{p})$$
is algebraically equivalent to the **$\mathrm{CAT}(0)$ / CN comparison inequality**
$$d(x, \gamma(t))^2 \le (1 - t)\,d(x, y)^2 + t\,d(x, z)^2 - t(1 - t)\,d(y, z)^2 \qquad (t \in [0, 1]).$$
A geodesic metric space satisfying this inequality is a **$\mathrm{CAT}(0)$ space** (Alexandrov
space of non-positive curvature). Every real inner product space (Euclidean or Hilbert space)
satisfies this condition with equality along its unique affine geodesics.

### 3. Core theorems of Alexandrov's comparison geometry (§§3–5)

From the $\mathrm{CAT}(0)$ condition follow all the foundational theorems of non-positively
curved metric geometry:

1. **Uniqueness of geodesics and midpoints:** Any two geodesic segments joining $x$ and $y$
   coincide identically on $[0, 1]$, and every pair $(x, y)$ has a unique metric midpoint $m$
   satisfying $d(x, m) = d(m, y) = \tfrac{1}{2} d(x, y)$.
2. **Angle monotonicity and existence of Alexandrov angles (§§2–3):** Along a geodesic segment
   $\gamma$ from $p$ to $y$ with $x \neq p$ and $y \neq p$, the $\mathrm{CAT}(0)$ distance
   inequality at $\gamma(t)$ is algebraically equivalent to the comparison-angle inequality
   $\bar{\gamma}(d(x, \gamma(t)); d(p, x), d(p, \gamma(t))) \le \bar{\gamma}(d(x, y); d(p, x), d(p, y))$.
   Applying this along two geodesics $\gamma_1, \gamma_2$ issuing from $p$ yields
   **Alexandrov's two-variable angle monotonicity theorem**: the comparison angle
   $\bar{\gamma}(d(\gamma_1(s), \gamma_2(t)); d(p, \gamma_1(s)), d(p, \gamma_2(t)))$ is
   nondecreasing in both $s$ and $t$. Hence the **Alexandrov angle**
   $$\angle_p(\gamma_1, \gamma_2) = \lim_{s, t \to 0^+} \bar{\gamma}\bigl(d(\gamma_1(s), \gamma_2(t));\, d(p, \gamma_1(s)),\, d(p, \gamma_2(t))\bigr)$$
   exists as a true two-variable limit, satisfies $\angle_p(\gamma_1, \gamma_2) \le \bar{\gamma}(d(x, y); d(p, x), d(p, y))$,
   and the sum of the three interior Alexandrov angles of any nondegenerate geodesic triangle is
   at most $\pi$.
3. **Convexity of the distance function (§4):** Two applications of the $\mathrm{CAT}(0)$
   inequality yield the radial contraction lemma $d(\gamma_1(t), \gamma_2(t)) \le t\,d(x, y)$
   for two geodesics starting at $p$, and combining radial contractions along a diagonal geodesic
   yields **Alexandrov's convexity theorem**: for any two geodesic segments $\gamma_1, \gamma_2$,
   the function $t \mapsto d(\gamma_1(t), \gamma_2(t))$ is convex on $[0, 1]$, with
   $d(\gamma_1(t), \gamma_2(t)) \le (1 - t)\,d(\gamma_1(0), \gamma_2(0)) + t\,d(\gamma_1(1), \gamma_2(1))$.
4. **Reshetnyak's quadruple inequality:** Optimizing a weighted Cauchy–Schwarz combination of
   two $\mathrm{CAT}(0)$ inequalities along a diagonal geodesic from $p$ to $r$ gives the sharp
   four-point inequality
   $$d(p, r)^2 + d(q, s)^2 \le d(p, q)^2 + d(r, s)^2 + 2\,d(p, s)\,d(q, r),$$
   and hence the quadrilateral diagonal-sum bound
   $d(p, r)^2 + d(q, s)^2 \le d(p, q)^2 + d(q, r)^2 + d(r, s)^2 + d(s, p)^2$.
5. **Metric projection, obtuse angle criterion, and circumcenters:** In a complete
   $\mathrm{CAT}(0)$ space, closed metric balls are geodesically convex, and every nonempty
   closed geodesically convex set $C$ admits a unique nearest-point projection $p \in C$ for
   every $x \in X$. The minimizer obeys **Alexandrov's obtuse angle criterion**
   $$d(x, p)^2 + d(p, y)^2 \le d(x, y)^2 \qquad (\forall y \in C),$$
   equivalently $\bar{\gamma}(d(x, y); d(x, p), d(p, y)) \ge \pi/2$ for $x \neq p, y \neq p$.
   Combining the obtuse angle criterion with Reshetnyak's quadruple inequality proves that metric
   projection is **non-expansive (1-Lipschitz)**: $d(p_1, p_2) \le d(x_1, x_2)$. Finally, the
   same midpoint strict-convexity mechanism yields the **Bruhat–Tits center lemma** (unique
   circumcenter of every bounded nonempty set) and the **fixed point theorem** for surjective
   isometries leaving a bounded nonempty set invariant.

## What the Lean file proves

| Paper / Topic | Lean declaration | Status |
|---|---|---|
| §1: Comparison cosine bounds $-1 \le \operatorname{compCos}(a; b, c) \le 1$ and Law of Cosines | `compCos_mem_Icc`, `cos_compAngle`, `compAngle_mem_Icc` | proved |
| §1: Comparison angle monotonicity in opposite side | `compAngle_le_iff_opp_le` | proved |
| §1: Existence of Euclidean comparison triangles in $\mathbb{R}^2$ | `exists_euclidean_comparison_triangle` | proved |
| §1: Euclidean comparison triangle angle sum equals $\pi$ | `euclidean_triangle_angle_sum` | proved |
| §2: Exact Euclidean Stewart / comparison identity in inner product spaces | `innerProductSpace_stewart_eq` | proved |
| §2: Equivalence of $d(x, p) \le d(\bar{x}, \bar{p})$ and the CN inequality | `cat0_ineq_iff_comparison_dist` | proved |
| §2: Every real inner product space (Euclidean / Hilbert) is $\mathrm{CAT}(0)$ | `innerProductSpace_isCAT0` | proved |
| §2: Bruhat–Tits midpoint comparison inequality | `cat0_midpoint_ineq` | proved |
| §3: Uniqueness of geodesic segments and metric midpoints | `cat0_unique_geodesic`, `cat0_unique_midpoint` | proved |
| §§2–3: Equivalence of comparison-angle monotonicity and CAT(0) inequality | `cat0_angle_monotone_iff_ineq` | proved |
| §§2–3: Alexandrov's two-variable angle monotonicity along geodesic rays | `cat0_angle_monotone` | proved |
| §3: Existence of Alexandrov angle as a true 2-variable limit and upper bound by comparison angle | `alexandrovAngle_tendsto`, `alexandrovAngle_le_compAngle` | proved |
| §3: Geodesic triangle angle-sum defect $\le \pi$ | `cat0_triangle_angle_sum_le_pi` | proved |
| §4: Radial contraction and distance convexity (point and two geodesics, `ConvexOn`) | `cat0_radial_contraction`, `cat0_dist_convex_point`, `cat0_dist_convex`, `cat0_dist_convexOn` | proved |
| Four-point Reshetnyak quadruple inequality and quadrilateral diagonal-sum bound | `cat0_quadruple_ineq`, `cat0_quadrilateral_diagonals_le_sides` | proved |
| Closed balls are geodesically convex | `cat0_closedBall_geodesicallyConvex` | proved |
| Unique metric projection onto closed geodesically convex sets | `cat0_exists_unique_projection` | proved |
| Alexandrov's obtuse angle criterion (squared-distance and $\ge \pi/2$ angle forms) | `cat0_projection_obtuse_angle`, `cat0_projection_compAngle_ge_pi_div_two` | proved |
| Non-expansiveness (1-Lipschitzness) of metric projection | `cat0_projection_nonexpansive` | proved |
| Unique circumcenters and Bruhat–Tits fixed point theorem | `cat0_exists_unique_circumcenter`, `cat0_isometry_fixed_point_of_bounded_invariant` | proved |

## How the formal statements match the paper

- **Model curvature $\kappa = 0$ (Euclidean comparison):** Alexandrov's 1951 memoir treats
  general upper curvature bounds $K \le \kappa$ by comparing against triangles in the
  constant-curvature plane $M^2_\kappa$ (spherical for $\kappa > 0$, Euclidean for $\kappa = 0$,
  hyperbolic for $\kappa < 0$). The present formalization focuses on the central $\kappa = 0$
  case (non-positive curvature, $\mathrm{CAT}(0)$ spaces), where comparison triangles live in
  `EuclideanSpace ℝ (Fin 2)` and the comparison condition takes the exact algebraic CN form.
- **Global vs. local comparison:** Alexandrov (1951) works both locally (in small neighborhoods
  where triangles have perimeter $< 2\pi/\sqrt{\kappa}$ when $\kappa > 0$) and globally (when
  $\kappa \le 0$ and the space is simply connected, as in the Cartan–Hadamard setting). Here
  `IsCAT0Space` formalizes the global $\mathrm{CAT}(0)$ condition directly, from which uniqueness
  of geodesics, global distance convexity, unique metric projections, and unique circumcenters
  follow without topological hypotheses.
- **Alexandrov angles as true limits:** Rather than assuming only an upper angle (`limsup`),
  `alexandrovAngle` is defined as the infimum of comparison angles over `(0, 1] × (0, 1]`, and
  `alexandrovAngle_tendsto` proves directly from `cat0_angle_monotone` that the comparison angle
  converges to `alexandrovAngle` as `(s, t) → (0⁺, 0⁺)` independently—matching Alexandrov's
  theorem on the existence of angles between shortest paths in spaces of curvature $\le \kappa$.
- **Four-point and projection consequences:** Reshetnyak's quadruple inequality
  (`cat0_quadruple_ineq`), non-expansiveness of projection (`cat0_projection_nonexpansive`), and
  the Bruhat–Tits circumcenter / fixed point theorems (`cat0_exists_unique_circumcenter`,
  `cat0_isometry_fixed_point_of_bounded_invariant`) represent the classical geometric
  consequences developed out of Alexandrov's 1951 framework by Reshetnyak (1968) and Bruhat–Tits
  (1972).
