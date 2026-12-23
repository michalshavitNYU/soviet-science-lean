## Background

M. G. Krein and D. P. Milman's six-page paper *On extreme points of regular convex sets*
(*Studia Mathematica* **9** (1940), 133–138, published in English in Lwów shortly after the
foundational Odessa–Kharkov functional analysis school's work on weak-* geometry) established
one of the central structural theorems of functional analysis. Extending Minkowski's
finite-dimensional representation of compact convex bodies as convex hulls of their extreme
points to infinite dimensions, Krein and Milman proved that every bounded, weak-*-closed
("regularly convex") convex set in the dual $E^*$ of a Banach space $E$ is the weak-* closed
convex hull of its extreme points.

The argument—combining transfinite descent (Zorn's lemma) on closed extreme subsets with the
Hahn–Banach separation theorem—immediately generalized to arbitrary locally convex Hausdorff
topological vector spaces, where it became the **Krein–Milman theorem**. Its two canonical
companions, **D. P. Milman's partial converse** (1947) and **H. Bauer's maximum principle**
(1958), pin down both the minimality of the extreme-point boundary and the attainment of convex
maxima at extreme points, while the weak-* specialization to dual unit balls yields the classic
obstruction showing that $c_0$ is not isometrically isomorphic to any dual Banach space.

## What the paper does

1. **Extreme points and supporting faces.** A point $x$ of a set $K$ in a real vector space is
   an *extreme point* ($x \in \operatorname{ext}(K)$) if it does not lie in the open line
   segment between any two distinct points of $K$. More generally, a subset $F \subseteq K$ is
   an *extreme subset* (or *face*) if whenever $x \in F$ lies in the open segment between
   $y_1, y_2 \in K$, both endpoints $y_1, y_2$ belong to $F$. For any continuous linear
   functional $f \in E^*$ attaining its maximum $M$ on a nonempty compact set $K$, the
   supporting face $\{x \in K \mid f(x) = M\}$ is a nonempty compact extreme subset of $K$.
   Applying Zorn's lemma to nonempty closed extreme subsets shows that every nonempty compact
   set $K$ in a locally convex Hausdorff real TVS has an extreme point—and hence every
   continuous linear functional attains its maximum (and minimum) on $K$ at an extreme point.
2. **The Krein–Milman theorem (1940, Theorem 1).** If $K$ is a compact convex set in a locally
   convex Hausdorff real TVS $E$, then
   $$K = \overline{\operatorname{co}}(\operatorname{ext}(K)).$$
   In Krein and Milman's original setting, combining this with Banach–Alaoglu compactness of
   the closed unit ball $B_{E^*}$ in the weak-* topology shows that $B_{E^*}$ is the weak-*
   closed convex hull of its extreme points (and in particular always has extreme points, all
   of norm $1$ when $E \ne \{0\}$).
3. **Bauer's maximum principle (1958).** If $f : E \to \mathbb R$ is upper semicontinuous (in
   particular continuous) and convex on a nonempty compact convex set $K$, then $f$ attains its
   maximum on $K$ at an extreme point of $K$:
   $$\exists\, x_0 \in \operatorname{ext}(K), \quad \forall x \in K,\; f(x) \le f(x_0).$$
4. **Milman's partial converse (1947).** Conversely, if $S \subseteq K$ satisfies
   $K \subseteq \overline{\operatorname{co}}(S)$ (in particular $K = \overline{\operatorname{co}}(S)$),
   then
   $$\operatorname{ext}(K) \subseteq \overline{S}.$$
   Consequently, $\overline{\operatorname{ext}(K)}$ is the unique *smallest* closed subset of
   $K$ whose closed convex hull equals $K$.
5. **Concrete extreme-point geometry and non-dualizability of $c_0$.** Computing extreme points
   explicitly exhibits the geometry of classical convex bodies—the probability simplex
   $\Delta_n$ (standard basis vectors $e_i$), the hypercube $[-1,1]^n$ (vertices $\{\pm 1\}^n$),
   the $\ell^1(\operatorname{Fin} n)$ ball ($\{\pm e_i\}$ for $n > 0$), and the unit ball of
   any nontrivial real Hilbert space (the unit sphere). In contrast, every element $f$ of the
   unit ball of $c_0 = C_0(\mathbb N, \mathbb R)$ satisfies $|f(N)| < 1/2$ for some $N$, so
   $f = \tfrac12(f + \tfrac12 e_N) + \tfrac12(f - \tfrac12 e_N)$ is never extreme. Since every
   dual unit ball has extreme points by Krein–Milman, $c_0$ is not linearly isometrically
   isomorphic to the strong dual of any real normed space.

## What the Lean file proves

| Result | Lean | Status |
|---|---|---|
| Existence of extreme points for compact sets | `SovietLean.KreinMilman1940.krein_milman_exists_extremePoint` | proved |
| Linear maximizing face is extreme | `SovietLean.KreinMilman1940.isExtreme_maximizingFace_linear` | proved |
| Linear maximum attained at an extreme point | `SovietLean.KreinMilman1940.exists_extremePoint_maximizing_linear` | proved |
| Linear minimum attained at an extreme point | `SovietLean.KreinMilman1940.exists_extremePoint_minimizing_linear` | proved |
| Krein–Milman theorem ($K = \overline{\operatorname{co}}(\operatorname{ext}(K))$) | `SovietLean.KreinMilman1940.krein_milman_theorem` | proved |
| Weak-* Krein–Milman for the dual unit ball | `SovietLean.KreinMilman1940.krein_milman_weakStar_unitBall` | proved |
| Strong dual unit ball has an extreme point | `SovietLean.KreinMilman1940.strongDual_closedBall_extremePoints_nonempty` | proved |
| Extreme points of nontrivial dual ball have norm 1 | `SovietLean.KreinMilman1940.strongDual_closedBall_extremePoint_norm_eq_one` | proved |
| Convex maximizing set is extreme | `SovietLean.KreinMilman1940.isExtreme_maximizingFace_convex` | proved |
| Bauer maximum principle (upper semicontinuous) | `SovietLean.KreinMilman1940.bauer_maximum_principle_usc` | proved |
| Bauer maximum principle (continuous) | `SovietLean.KreinMilman1940.bauer_maximum_principle` | proved |
| Compactness of $\operatorname{co}(A \cup B)$ for compact convex $A, B$ | `SovietLean.KreinMilman1940.isCompact_convexHull_union` | proved |
| Compactness of $\operatorname{co}(\bigcup_{i \in t} C_i)$ | `SovietLean.KreinMilman1940.isCompact_convexHull_biUnion` | proved |
| Milman's partial converse ($\operatorname{ext}(K) \subseteq \overline{S}$) | `SovietLean.KreinMilman1940.milman_converse` | proved |
| Minimality of $\overline{\operatorname{ext}(K)}$ | `SovietLean.KreinMilman1940.extremePoints_closure_isLeast` | proved |
| Extreme points of $\Delta_n$ are $\{e_i\}$ | `SovietLean.KreinMilman1940.extremePoints_stdSimplex` | proved |
| Extreme points of $[a, b]$ are $\{a, b\}$ | `SovietLean.KreinMilman1940.extremePoints_Icc` | proved |
| Extreme points of $[-1, 1]^n$ are $\{\pm 1\}^n$ | `SovietLean.KreinMilman1940.extremePoints_linfty_ball` | proved |
| Extreme points of $\ell^1(\operatorname{Fin} n)$ unit ball ($n > 0$) | `SovietLean.KreinMilman1940.extremePoints_l1_ball` | proved |
| Extreme points of Hilbert closed unit ball = sphere | `SovietLean.KreinMilman1940.extremePoints_hilbert_closedBall` | proved |
| Elements of $c_0 = C_0(\mathbb N, \mathbb R)$ tend to $0$ | `SovietLean.KreinMilman1940.c0_tendsto_zero` | proved |
| Closed unit ball of $c_0$ has no extreme points | `SovietLean.KreinMilman1940.c0_unitBall_no_extremePoints` | proved |
| $c_0$ is not isometrically a strong dual | `SovietLean.KreinMilman1940.c0_not_isometric_strongDual` | proved |

## How the formal statements match the paper

- **Locally convex spaces vs. dual Banach spaces.** Krein and Milman originally stated Theorem 1
  for bounded weak-*-closed convex sets in the dual of a Banach space. We state the general
  locally convex Hausdorff real TVS theorem (`krein_milman_theorem`) and also explicitly
  instantiate the original dual Banach space weak-* setting (`krein_milman_weakStar_unitBall`,
  `strongDual_closedBall_extremePoints_nonempty`) via `WeakDual ℝ E`, Banach–Alaoglu
  (`WeakDual.isCompact_closedBall`), and `WeakBilin.locallyConvexSpace`.
- **Nontriviality edge cases.** For $n = 0$ the $\ell^1(\operatorname{Fin} 0)$ unit ball is
  $\{0\}$, whose unique extreme point is $0$, whereas $\{\pm e_i\}$ is empty; similarly, in a
  trivial inner product space $\{0\}$, the closed unit ball $\{0\}$ has extreme point $0$ while
  the unit sphere is empty. Accordingly `extremePoints_l1_ball` assumes `0 < n` and
  `extremePoints_hilbert_closedBall` (and `strongDual_closedBall_extremePoint_norm_eq_one`)
  assumes `[Nontrivial H]` (resp. `[Nontrivial E]`).
- **Modeling $c_0$.** We model $c_0$ as Mathlib's `ZeroAtInftyContinuousMap ℕ ℝ` (`C₀(ℕ, ℝ)`),
  which automatically carries the supremum norm, `NormedSpace ℝ`, and `CompleteSpace`, and we
  prove the explicit bridge `c0_tendsto_zero` and constructor `c0.ofTendsto` identifying it with
  sequences $f : \mathbb N \to \mathbb R$ satisfying $\lim_{n \to \infty} f(n) = 0$.
- **Mathlib credits.** The core Krein–Milman statements (`IsCompact.extremePoints_nonempty`,
  `closure_convexHull_extremePoints`), extreme-set calculus (`Mathlib.Analysis.Convex.Extreme`),
  Banach–Alaoglu (`WeakDual.isCompact_closedBall`), and weak locally convex structure
  (`WeakBilin.locallyConvexSpace`) are provided by Mathlib. Bauer's maximum principle, Milman's
  partial converse, compactness of finite unions of compact convex hulls, all concrete
  extreme-point characterizations, and the non-dualizability of $c_0$ are proved directly in
  `SovietLean/Analysis/KreinMilman1940.lean`.

## Idea of the proofs

- **Support-face extreme points and Bauer's maximum principle.** Given an upper semicontinuous
  convex function $f$ (or a continuous linear functional) on a nonempty compact set $K$, $f$
  attains its maximum $M$ at some $x_1 \in K$. The maximizing set $F = \{x \in K \mid f(x) = M\}$
  is nonempty and closed (hence compact), and convexity of $f$ forces $F$ to be an extreme
  subset of $K$: if $a y_1 + b y_2 \in F$ with $a, b > 0$, $a + b = 1$, and $y_1, y_2 \in K$,
  then $M \le a f(y_1) + b f(y_2) \le M$, forcing $f(y_1) = f(y_2) = M$. By Krein–Milman, $F$
  contains an extreme point $x_0$, which is also extreme in $K$ by transitivity of extreme
  subsets.
- **Milman's partial converse.** Suppose $x \in \operatorname{ext}(K)$ does not lie in
  $\overline{S}$. Using regularity and local convexity of $E$, choose a closed convex symmetric
  neighborhood $V$ of $0$ with $(x + V) \cap \overline{S} = \emptyset$, so $x \notin y + V$ for
  every $y \in \overline{S}$. Cover the compact set $\overline{S}$ by finitely many open
  translates $y_i + \operatorname{int}(V)$ ($i = 1, \dots, m$), and set
  $C_i = K \cap (y_i + V)$. Each $C_i$ is compact, convex, and avoids $x$, so
  $U = \bigcup_i C_i \subseteq K \setminus \{x\}$. By induction on two-set convex hulls
  $\operatorname{co}(A \cup B) = \{t a + (1 - t) b : t \in [0, 1], a \in A, b \in B\}$, the
  convex hull $\operatorname{co}(U)$ is compact (hence closed) and contains $S$. Thus
  $x \in K \subseteq \overline{\operatorname{co}}(S) \subseteq \operatorname{co}(U) \subseteq \operatorname{co}(K \setminus \{x\})$,
  contradicting $x \in \operatorname{ext}(K)$.
- **Hilbert unit ball and $c_0$ non-dualizability.** In any real inner product space, the exact
  identity $a b \|u - v\|^2 = a \|u\|^2 + b \|v\|^2 - \|a u + b v\|^2$ (for $a + b = 1$) forces
  $u = v = x$ whenever $\|x\| = 1$ and $\|u\|, \|v\| \le 1$, proving strict convexity of the
  sphere. For $c_0$, every $f$ with $\|f\|_\infty \le 1$ has some coordinate $N$ with
  $|f(N)| < 1/2$, so $f = \tfrac12(f + \tfrac12 e_N) + \tfrac12(f - \tfrac12 e_N)$ lies in the
  open segment between two distinct points of the unit ball; combining this with
  `strongDual_closedBall_extremePoints_nonempty` rules out any linear isometry
  $c_0 \simeq_{\ell i} E^*$.

## To check

- Exact theorem numbering and wording of Theorems 1–2 in the original *Studia Mathematica* **9**
  (1940), 133–138 scan (e.g., Krein and Milman's definition of "regularly convex" sets in
  conjugate Banach spaces).
- Exact bibliographic reference for D. P. Milman's partial converse (*Characteristics of
  extremal points of regularly convex sets*, Doklady Akad. Nauk SSSR **57** (1947), 119–122)
  and H. Bauer's maximum principle (*Minimalstellen von Funktionen und Extremalpunkte*, Arch.
  Math. **9** (1958), 389–393).
