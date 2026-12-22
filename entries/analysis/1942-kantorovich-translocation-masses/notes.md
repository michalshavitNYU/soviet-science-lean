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

`SovietLean/Analysis/Kantorovich1942.lean` formalizes both the complete **finite discrete**
theory (Sections 1–6) and the full **general compact metric space** theory for Borel probability
measures (Section 7): weak-* compactness of couplings, existence of optimal Borel couplings,
strong Kantorovich–Rubinstein duality with exact attainment by a 1-Lipschitz potential,
Kantorovich's 1942 optimality criterion on the topological support of $\pi$, and all metric
axioms for the Borel Wasserstein-1 distance $W_1$.

| Paper | Lean | Status |
|---|---|---|
| Existence of admissible plans (finite product coupling) | `exists_transportPlan` | proved |
| Existence of a minimal transport plan (finite) | `exists_optimalPlan` | proved |
| Weak duality for general cost $c(x, y)$ (finite) | `weak_duality` | proved |
| Sufficiency of potentials / complementary slackness (finite) | `complementary_slackness_suff` | proved |
| Strong Kantorovich duality for general cost $c(x, y)$ (finite) | `strong_duality` | proved |
| Optimality criterion for general cost (finite, iff) | `optimalPlan_iff_exists_potentials` | proved |
| Weak Kantorovich–Rubinstein inequality (finite) | `kantorovich_rubinstein_weak` | proved |
| 1-Lipschitz potential criterion on a finite metric space | `kantorovich_1942_potential_criterion` | proved |
| Strong Kantorovich–Rubinstein duality (finite) | `kantorovich_rubinstein_duality` | proved |
| Dual maximum characterization of finite $W_1(\mu, \nu)$ | `wassersteinDist_isGreatest_lipschitz` | proved |
| Metric axioms for finite $W_1$ | `wassersteinDist_nonneg`, `wassersteinDist_self`, `wassersteinDist_eq_zero_iff`, `wassersteinDist_symm`, `wassersteinDist_triangle` | proved |
| Product coupling of Borel probability measures | `prod_isBorelCoupling` | proved |
| Weak Kantorovich–Rubinstein inequality (compact metric space) | `borel_kantorovich_rubinstein_weak`, `krDual_le_borelWasserstein` | proved |
| Weak-* compactness of Borel couplings | `isCompact_borelCouplings` | proved |
| Existence of an optimal Borel coupling on a compact metric space | `exists_optimal_borelCoupling` | proved |
| Strong Kantorovich–Rubinstein duality on a compact metric space (with 1-Lipschitz attainment) | `borel_kantorovich_rubinstein_duality`, `borelWasserstein_isGreatest_lipschitz` | proved |
| **Main theorem — 1-Lipschitz potential criterion on a compact metric space** ($\pi$-a.e. and everywhere on $\operatorname{supp}\pi$) | `borel_kantorovich_1942_potential_criterion`, `borel_kantorovich_1942_support_criterion` | proved |
| Metric axioms for Borel $W_1$ on probability measures | `borelWasserstein_nonneg`, `borelWasserstein_self`, `borelWasserstein_symm`, `borelWasserstein_triangle`, `borelWasserstein_eq_zero_iff` | proved |

## How the formal statements match the paper

- **Full compact metric space setting and finite discrete applications.** Kantorovich states his
  main theorem for Borel measures of equal total mass on a general compact metric space $R$ and
  also discusses finite networks as an application. Both are formalized here:
  - Sections 1–6 treat finite spaces `[Fintype X] [Fintype Y]` (and `[PseudoMetricSpace X]` /
    `[MetricSpace X]` for distance cost), representing distributions by nonnegative functions
    $\mu : X \to \mathbb{R}$, $\nu : Y \to \mathbb{R}$ with $\sum_x \mu(x) = \sum_y \nu(y)$.
  - Section 7 treats general compact metric spaces
    `[MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]` with Borel probability
    measures $\mu, \nu : \mathrm{Measure}\ X$ (`[IsProbabilityMeasure μ] [IsProbabilityMeasure ν]`).
    Rescaling by total mass reduces arbitrary equal-mass finite Borel measures to probability
    measures.
- **Sign convention for the potential.** Kantorovich writes the support condition as
  $U(y) - U(x) = r(x, y)$ (so the dual objective is $\int U\,d\nu - \int U\,d\mu$).
  In Lean we write $u(x) - u(y) = \mathrm{dist}(x, y)$ and
  $\int u\,d\mu - \int u\,d\nu$; replacing $u$ by $-u$ converts identically between the
  two conventions since $|-u(x) - (-u(y))| = |u(x) - u(y)|$.
- **Proof method and Mathlib credits.**
  - *Finite discrete theory:* Existence of an optimal plan (`exists_optimalPlan`) uses
    compactness of the transport polytope inside $\prod_{x, y} [0, \mu(x)]$. Strong duality
    (`strong_duality`) applies Mathlib's geometric Hahn–Banach separation theorem
    `geometric_hahn_banach_point_closed` (`Mathlib.Analysis.LocallyConvex.Separation`) to the
    closed convex epigraph cone
    $K(c) = \{(\mathrm{rowSum}\,\pi, \mathrm{colSum}\,\pi, \mathrm{cost}_c(\pi) + t) \mid \pi \ge 0, t \ge 0\}$,
    followed by double $c$-transform regularization. Passing to the 1-Lipschitz potential theorem
    uses the single $\mathrm{dist}$-transform $\tilde{u}(x) = \inf_y (\mathrm{dist}(x, y) - v(y))$.
  - *General compact metric space theory:*
    - Weak-* compactness of couplings (`isCompact_borelCouplings`) identifies
      `borelCouplings μ ν` as a closed intersection of preimages under the continuous marginal
      maps `ProbabilityMeasure.continuous_map` inside the compact space
      `ProbabilityMeasure (X × X)` (Prokhorov compactness, `Mathlib.MeasureTheory.Measure.Prokhorov`).
      Continuity of the transport cost via
      `ProbabilityMeasure.continuous_integral_boundedContinuousFunction` yields
      `exists_optimal_borelCoupling`.
    - Strong duality (`borel_kantorovich_rubinstein_duality`) covers $X$ by finitely many
      $\varepsilon_n$-balls ($\varepsilon_n = 1/(n+1)$), constructs a measurable disjoint Voronoi
      quantizer $q_n : X \to s_n$, applies the finite-space duality theorem
      `kantorovich_rubinstein_duality` on the finite subtype $s_n$, extends the discrete
      1-Lipschitz potential to all of $X$ via the McShane–Whitney formula
      $U_n(x) = \inf_{a \in s_n} (u_n(a) + \mathrm{dist}(x, a))$, and lifts the finite optimal
      plan to an atomic probability measure $P_n$ on $X \times X$ whose marginals converge weakly
      to $\mu$ and $\nu$ and whose cost is $\le \mathrm{krDual}(\mu, \nu) + 2\varepsilon_n$. Any
      weak-* cluster point $P^*$ of $(P_n)$ in compact `ProbabilityMeasure (X × X)` is a genuine
      Borel coupling with cost $\le \mathrm{krDual}(\mu, \nu)$, proving
      $\mathrm{borelWasserstein}(\mu, \nu) = \mathrm{krDual}(\mu, \nu)$.
    - Exact attainment of an optimal 1-Lipschitz potential $u^*$ follows from Arzelà–Ascoli
      compactness (`ArzelaAscoli.isCompact_of_equicontinuous`) of
      $\{f \in C(X, \mathbb{R}) \mid \mathrm{LipschitzWith}\ 1\ f \wedge f(x_0) = 0\}$.
    - Kantorovich's 1942 support criterion (`borel_kantorovich_1942_potential_criterion`,
      `borel_kantorovich_1942_support_criterion`) passes between $\pi$-almost everywhere equality
      and everywhere equality on `π.support` via `Measure.support_subset_of_isClosed` and
      `Measure.support_mem_ae` (since compact metric $X \times X$ is second-countable, hence
      hereditarily Lindelöf).
    - Definiteness (`borelWasserstein_eq_zero_iff`) extracts $\pi$-a.e. equality $p.1 = p.2$
      from zero transport cost and concludes $\mu = \nu$ via `measure_congr`; symmetry and the
      triangle inequality follow directly from `borelWasserstein_isGreatest_lipschitz`.

## To check

- The exact theorem and section numbering, and Kantorovich's exact letters for the source
  and target measures and the potential function, against a physical scan of the 1942
  Russian *Doklady* (37, no. 7–8, pp. 227–229) and its 1942 English *C. R. (Doklady)*
  counterpart (37, pp. 199–201).
- The exact page range of the 1958 *Management Science* reprint (Vol. 5, no. 1, pp. 1–4)
  and 2006 *Journal of Mathematical Sciences* reprint (Vol. 133, no. 4, pp. 1381–1382).
