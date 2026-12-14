## Background

In 1781, Gaspard Monge posed the *problème des déblais et remblais*: given two distributions
of mass $\mu$ and $\nu$ of equal total mass, find a transport map $T$ moving $\mu$ to $\nu$
that minimizes the total transport work $\int r(x, T(x))\,d\mu(x)$. Monge's formulation is
nonlinear, nonconvex, and need not admit a solution (for instance, when a point mass must be
split).

In 1942, Leonid Vitalyevich Kantorovich — building on his 1939 monograph on linear
programming and "resolving multipliers" — published this three-page note in *Doklady
Akademii Nauk SSSR*. Kantorovich relaxed Monge's transport map to a joint measure (a
**transport plan** or **coupling**) $\pi$ with prescribed marginals $\mu$ and $\nu$, turning
the problem into an infinite-dimensional linear program on a compact metric space $R$. He
stated and proved a sharp characterization of optimal plans in terms of a 1-Lipschitz
**potential** $U : R \to \mathbb{R}$ satisfying $|U(x) - U(y)| \le r(x, y)$. Together with
his later work with G. Sh. Rubinstein (1957–1958), this note launched modern optimal
transport theory, Wasserstein geometry, and infinite-dimensional linear programming duality;
Kantorovich received the 1975 Nobel Memorial Prize in Economic Sciences (shared with
Tjalling Koopmans) for his contributions to the theory of optimum allocation of resources.

## What the paper does

1. **Relaxed formulation of mass translocation.** Given two nonnegative Borel measures
   $\mu, \nu$ of equal total mass on a compact metric space $(R, r)$, Kantorovich defines
   admissible translocation plans as nonnegative measures $\pi$ on $R \times R$ with
   marginals $\mu$ and $\nu$, and minimizes the total work $\iint r(x, y)\,d\pi(x, y)$.
2. **Potential criterion (Main Theorem).** A transport plan $\pi$ is minimal (optimal) if
   and only if there exists a potential function $U : R \to \mathbb{R}$ satisfying
   $|U(x) - U(y)| \le r(x, y)$ for all $x, y \in R$, with equality $U(y) - U(x) = r(x, y)$
   (or equivalently $U(x) - U(y) = r(x, y)$ upon replacing $U$ by $-U$) on the support of
   $\pi$.
3. **Applications and discrete transport.** Kantorovich explains how the potential
   characterization gives a practical optimality test for discrete freight-routing problems
   (transporting goods from production sites to consumption sites along a network) as well
   as continuous problems such as levelling terrain and the original Monge problem.

## What the Lean file proves

`SovietLean/Analysis/Kantorovich1942.lean` formalizes the complete **finite discrete**
theory: general finite-cost Kantorovich duality, complementary slackness, Kantorovich's
1942 1-Lipschitz potential theorem on finite metric spaces, Kantorovich–Rubinstein duality,
and the metric axioms for the Wasserstein-1 distance $W_1$.

| Paper | Lean | Status |
|---|---|---|
| Existence of admissible plans (product coupling) | `exists_transportPlan` | proved |
| Existence of a minimal transport plan | `exists_optimalPlan` | proved |
| Weak duality for general cost $c(x, y)$ | `weak_duality` | proved |
| Sufficiency of potentials (complementary slackness) | `complementary_slackness_suff` | proved |
| Strong Kantorovich duality (general cost $c(x, y)$) | `strong_duality` | proved |
| Optimality criterion (general cost, iff) | `optimalPlan_iff_exists_potentials` | proved |
| Weak Kantorovich–Rubinstein inequality | `kantorovich_rubinstein_weak` | proved |
| Main theorem — 1-Lipschitz potential criterion on a finite metric space | `kantorovich_1942_potential_criterion` | proved |
| Strong Kantorovich–Rubinstein duality | `kantorovich_rubinstein_duality` | proved |
| Dual maximum characterization of $W_1(\mu, \nu)$ | `wassersteinDist_isGreatest_lipschitz` | proved |
| Metric axioms for $W_1$ (nonnegativity, self-distance, definiteness, symmetry, triangle inequality) | `wassersteinDist_nonneg`, `wassersteinDist_self`, `wassersteinDist_eq_zero_iff`, `wassersteinDist_symm`, `wassersteinDist_triangle` | proved |

## How the formal statements match the paper

- **Finite discrete setting.** Kantorovich states his theorem for Borel measures on a
  compact metric space $R$ and discusses finite networks as an application. The Lean file
  works on finite spaces `[Fintype X] [Fintype Y]` (and `[PseudoMetricSpace X]` /
  `[MetricSpace X]` for the distance-cost theorems). Distributions are functions
  $\mu : X \to \mathbb{R}$, $\nu : Y \to \mathbb{R}$ with $\mu \ge 0$, $\nu \ge 0$, and
  $\sum_x \mu(x) = \sum_y \nu(y)$; transport plans are matrices $\pi : X \to Y \to \mathbb{R}$
  with $\pi \ge 0$ and row/column sums $\mu$ and $\nu$.
- **Sign convention for the potential.** Kantorovich writes the support condition as
  $U(y) - U(x) = r(x, y)$ (so the dual objective is $\sum_y U(y)\nu(y) - \sum_x U(x)\mu(x)$).
  In Lean we write $u(x) - u(y) = \mathrm{dist}(x, y)$ and
  $\sum_x u(x)(\mu(x) - \nu(x))$; replacing $u$ by $-u$ converts identically between the
  two conventions since $|-u(x) - (-u(y))| = |u(x) - u(y)|$.
- **Proof method and Mathlib credits.**
  - Existence of an optimal plan (`exists_optimalPlan`) uses compactness of the transport
    polytope inside the closed box $\prod_{x, y} [0, \mu(x)]$ (`isCompact_univ_pi`,
    `isCompact_Icc`, `IsCompact.exists_isMinOn` from Mathlib).
  - Strong duality (`strong_duality`) is proved directly via Mathlib's geometric Hahn–Banach
    separation theorem `geometric_hahn_banach_point_closed`
    (`Mathlib.Analysis.LocallyConvex.Separation`) applied to the closed convex epigraph cone
    $K(c) = \{(\mathrm{rowSum}\,\pi, \mathrm{colSum}\,\pi, \mathrm{cost}_c(\pi) + t) \mid \pi \ge 0, t \ge 0\}$.
    Closedness of $K(c)$ is proved directly from the fact that nonnegative matrices are
    bounded by their row sums. Exact attainment of optimal potentials $(u^*, v^*)$ (zero
    duality gap, not merely $\varepsilon$-optimality) is then obtained by regularizing an
    $\varepsilon_n$-optimal sequence via the double $c$-transform, which maps all dual
    potentials into a fixed compact box without decreasing the dual objective.
  - Passing from general strong duality to the 1-Lipschitz potential theorem
    (`kantorovich_1942_potential_criterion` and `kantorovich_rubinstein_duality`) uses the
    single $\mathrm{dist}$-transform $\tilde{u}(x) = \inf_y (\mathrm{dist}(x, y) - v(y))$.
  - The triangle inequality for $W_1$ (`wassersteinDist_triangle`) follows in a few lines
    from the Kantorovich–Rubinstein dual representation `wassersteinDist_isGreatest_lipschitz`.

## To check

- The exact theorem and section numbering, and Kantorovich's exact letters for the source
  and target measures and the potential function, against a physical scan of the 1942
  Russian *Doklady* (37, no. 7–8, pp. 227–229) and its 1942 English *C. R. (Doklady)*
  counterpart (37, pp. 199–201).
- The exact page range of the 1958 *Management Science* reprint (Vol. 5, no. 1, pp. 1–4)
  and 2006 *Journal of Mathematical Sciences* reprint (Vol. 133, no. 4, pp. 1381–1382).
