## Background

In 1937 R. A. Fisher, in England, and Kolmogorov, Petrovsky and Piskunov, in Moscow, independently
asked how fast an advantageous gene spreads through a population living along a line. Let
$u(x, t) \in [0, 1]$ be the local concentration of the gene. Individuals move about at random,
which spreads $u$ by diffusion, and selection makes $u$ grow where the gene is present but not yet
universal. This gives

$$\frac{\partial u}{\partial t} = D \frac{\partial^2 u}{\partial x^2} + F(u), \qquad
F(0) = F(1) = 0, \qquad F'(0) = \alpha > 0,$$

with $F$ positive between $0$ and $1$. Fisher's example is $F(u) = \alpha u(1 - u)$. The Moscow
paper treats a general $F$ of this kind and proves, rather than conjectures, what happens.

## The result, in outline

Start with the gene present on one side of a point and absent on the other. The solution
develops into a front that moves into the empty region, and its speed tends to

$$c_* = 2\sqrt{\alpha D}.$$

This is the smallest speed at which a travelling front $u = U(x - ct)$ exists. Fronts of every
speed $c \ge 2\sqrt{\alpha D}$ exist, but the step initial state picks out the slowest one.

Why $2\sqrt{\alpha D}$? Far ahead of the front $u$ is small, so $F(u) \approx \alpha u$ and the
equation is close to its linearization $u_t = D u_{xx} + \alpha u$. An exponential tail
$e^{-\mu(x - ct)}$ solves the linearization exactly when

$$c = D\mu + \frac{\alpha}{\mu}.$$

As $\mu$ ranges over $(0, \infty)$ this speed is never below $2\sqrt{\alpha D}$, and it reaches
that value at $\mu = \sqrt{\alpha / D}$. Equivalently, the profile equation near $U = 0$,
$D U'' + c U' + \alpha U = 0$, has real exponential solutions only when $c^2 \ge 4 \alpha D$;
for slower speeds its solutions oscillate, so the profile would take negative values, which a
concentration cannot do.

The nonlinear analysis in the paper has two main parts: the phase-plane existence and
non-existence theorem showing that monotone travelling fronts exist precisely for speeds
$c \ge 2\sqrt{\alpha D}$, and the PDE comparison/convergence theorem showing that the solution
from step initial data converges to the front of minimal speed $2\sqrt{\alpha D}$. This entry
formalizes both the linearized dispersion analysis and the complete nonlinear phase-plane
characterization of travelling fronts; the PDE convergence from step data remains open.

## What the Lean file proves

All 15 results listed in `meta.yaml` from `SovietLean/Analysis/KPP1937.lean` are fully proved;
nothing uses `sorry`.

| Result | Lean | Status |
|---|---|---|
| $e^{-\mu(x-ct)}$ ($\mu > 0$) solves $u_t = D u_{xx} + \alpha u$ iff $c = D\mu + \alpha/\mu$ | `linear_exp_solves_iff` | proved |
| $D\mu + \alpha/\mu \ge 2\sqrt{\alpha D}$ for $\mu > 0$ ($\alpha, D > 0$) | `two_sqrt_le_speed` | proved |
| equality at $\mu = \sqrt{\alpha/D}$ | `speed_at_optimum` | proved |
| $2\sqrt{\alpha D}$ is the least speed of such an exponential solution | `minSpeed_isLeast` | proved |
| no such solution with $c < 2\sqrt{\alpha D}$ | `no_slow_exponential` | proved |
| $u = U(x - ct)$ solves the equation iff $D U'' + c U' + F(U) = 0$ | `travelling_wave_iff` | proved |
| $e^{-\mu\xi}$ solves $D U'' + c U' + \alpha U = 0$ iff $D\mu^2 - c\mu + \alpha = 0$ | `exp_profile_iff` | proved |
| a real rate $\mu$ exists iff $c^2 \ge 4\alpha D$ | `exists_real_rate_iff` | proved |
| for $c \ge 0$: $c^2 \ge 4\alpha D$ iff $c \ge 2\sqrt{\alpha D}$ | `sq_ge_iff_ge_two_sqrt` | proved |
| every travelling front $U$ gives a global PDE solution $u(x, t) = U(x - ct)$ | `travellingFront_solvesAt` | proved |
| existence of a strictly decreasing $C^2$ travelling front for every $c \ge 2\sqrt{\alpha D}$ | `exists_monotone_front` | proved |
| specialization to classical $C^1$ KPP nonlinearities with $F'(u) \le \alpha$ on $[0, 1]$ | `exists_monotone_front_of_contDiff` | proved |
| non-existence of positive fronts for $c^2 < 4\alpha D$ (Sturm comparison) | `no_positive_front_of_subcritical` | proved |
| sharp characterization: for $c \ge 0$, a monotone front exists iff $c \ge 2\sqrt{\alpha D}$ | `exists_monotone_front_iff` | proved |
| $2\sqrt{\alpha D}$ is the least nonnegative speed of a nonlinear monotone front | `minFrontSpeed_isLeast` | proved |
| convergence of step data to the minimal-speed front | — | open |

### How the formal statements and proofs are set up

**Partial derivatives and scaling.** Partial derivatives are taken along coordinate lines:
$u_t$ at $(x, t)$ is the derivative of $s \mapsto u(x, s)$ at $t$, and $u_{xx}$ is the second
derivative of $y \mapsto u(y, t)$ at $x$. The constants $D$ and $\alpha$ are kept general rather
than scaled to $1$. For the linearized exponentials, checking the equation at a single point
$(x, t)$ is no restriction, since the condition on $c$ does not depend on the point.

**KPP nonlinearity and travelling fronts.** `IsKPPNonlinearity F α` encodes the standard KPP
hypotheses: $F(0) = F(1) = 0$, $F(u) > 0$ on $(0, 1)$, the sublinearity bound $F(u) \le \alpha u$
on $[0, 1]$, and Lipschitz continuity of $F$ on $[0, 1]$. `isKPPNonlinearity_of_contDiff` and
`exists_monotone_front_of_contDiff` derive these from the classical $C^1$ hypothesis
$F'(u) \le \alpha$ on $[0, 1]$. `IsTravellingFront D c F U` packages a twice-differentiable profile
$U : \mathbb{R} \to \mathbb{R}$ satisfying $D U'' + c U' + F(U) = 0$ everywhere, $0 < U < 1$,
$U' < 0$ (hence `StrictAnti U`), $U(-\infty) = 1$, and $U(+\infty) = 0$.

**Phase-plane existence proof (`exists_monotone_front`).** For $c \ge 2\sqrt{\alpha D}$, let
$\lambda = (c + \sqrt{c^2 - 4\alpha D})/(2D) > 0$, which satisfies $D\lambda^2 - c\lambda + \alpha = 0$.
In the $(u, p)$-phase plane ($p = U'$), we clamp $u$ to $[0, 1]$ and $p$ to $[-(\lambda+1), \lambda+1]$
so the autonomous vector field $V(u, p) = (p, -(c/D)p - (1/D)F(u))$ is globally Lipschitz and
globally bounded; patching Mathlib's Picard–Lindelöf solutions (`IsPicardLindelof`, by Yury
Kudryashov and Winston Yin) via ODE uniqueness (`ODE_solution_unique_of_mem_Icc`) yields global
solutions on all of $\mathbb{R}$ with two-sided Grönwall dependence (`dist_le_of_trajectories_ODE`).
The closed trapping triangle $T_\lambda = \{(u, p) \mid 0 \le u \le 1,\; -\lambda u \le p \le 0\}$
is shown to be positively invariant for every trajectory starting in $T_\lambda$ with $u(0) > 0$ via
three explicit integrating factors for $e^{\lambda t} u$, $e^{(c/D) t} p$, and
$e^{(c/D - \lambda) t}(p + \lambda u)$ combined with a first-exit bootstrap. Shooting from
$(1 - 1/(n+3), 0)$, each trajectory stays in $T_\lambda$ and tends to $(0, 0)$ (since
$(Dp + cu)' = -F(u)$ cannot stay bounded away from $0$), hence crosses $u = 1/2$ at a time
$\tau_n \ge 0$ with $\tau_n \to +\infty$ by Grönwall comparison with the equilibrium $(1, 0)$.
Bolzano–Weierstrass on $p_n(\tau_n) \in [-\lambda/2, 0]$ extracts a limit slope $p_*$, and Grönwall
continuous dependence shows the global trajectory through $(1/2, p_*)$ lies in $T_\lambda$ for all
$t \in \mathbb{R}$, giving the heteroclinic orbit connecting $(1, 0)$ at $-\infty$ to $(0, 0)$ at
$+\infty$.

**Subcritical non-existence (`no_positive_front_of_subcritical`).** For $c^2 < 4\alpha D$, using
$F(0) = 0$ and the right derivative $F'(0^+) = \alpha$, any positive solution with $U(\xi) \to 0$
eventually satisfies $D U'' + c U' + \beta U \le 0$ for $\beta = (\alpha + c^2/(4D))/2$. Setting
$v(\xi) = e^{(c/(2D))\xi} U(\xi) > 0$ yields $v'' + \omega^2 v \le 0$ with
$\omega = \sqrt{(4\beta D - c^2)/(4D^2)} > 0$, contradicting positivity via the monotone Wronskian
$W(\xi) = v'(\xi)\sin(\omega(\xi - \xi_0)) - v(\xi)\omega\cos(\omega(\xi - \xi_0))$ on
$[\xi_0, \xi_0 + \pi/\omega]$.

## Translations

English translations are cited in two places (see `existing_translations` in `meta.yaml`):
*Selected Works of A. N. Kolmogorov*, Vol. I (Kluwer, 1991), translated by V. M. Volosov, and
P. Pelcé (ed.), *Dynamics of Curved Fronts* (Academic Press, 1988). Both are known here only from
citations in other works. No translation is hosted, because the paper is in copyright.

## To check

- **Page range.** zbMATH (Zbl 0018.32106) gives pages 1–25; some Russian bibliographies of
  Kolmogorov's works give 1–26. Check against the journal.
- **Journal name.** zbMATH abbreviates it as *Bull. Univ. État Moscou, Sér. Int., Sect. A:
  Math. et Mécan.* 1, Fasc. 6; the full French form used in `source` is expanded from that.
- **Existing translations.** The page numbers 248–270 (Selected Works I) and 105–130 (Pelcé)
  come from secondary citations (Wikipedia; a 2004 arXiv paper) and were not checked in the books.
- **The paper's own numbering and hypotheses.** The original French text was not available to
  the contributor, so the Lean labels describe the results rather than cite the paper's
  sections or equations, and the exact hypotheses the paper puts on $F$ (beyond
  $F(0) = F(1) = 0$, $F'(0) = \alpha > 0$) are not recorded here.
