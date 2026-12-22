## Background

Aleksandr Mikhailovich Lyapunov (1857–1918) defended his doctoral dissertation *Общая задача об
устойчивости движения* (*The General Problem of the Stability of Motion*) at Moscow University in
October 1892 (having been published earlier that year by the Kharkov Mathematical Society, where
Lyapunov held a professorship). Together with Henri Poincaré's contemporary memoirs on the
qualitative theory of differential equations, Lyapunov's monograph inaugurated the modern theory of
stability of dynamical systems and control theory.

Before 1892, stability of equilibria and motions was assessed either by linearizing the equations
and inspecting the roots of the characteristic equation (without a general proof that nonlinear
terms could not overturn the linear conclusion, especially in critical cases) or, for conservative
mechanical systems, via the Lagrange–Dirichlet energy criterion (Lagrange 1788, Dirichlet 1846).
Lyapunov replaced these ad hoc criteria with a rigorous mathematical definition of stability and
two general methods:

1. **First Method** (Chapter I, §§6–13; Chapter II): analyzing solutions via series expansions,
   *characteristic numbers* (now called Lyapunov exponents), and regular linear systems.
2. **Second (Direct) Method** (Chapter I, §16; Chapter II, §20): determining stability, asymptotic
   stability, or instability directly from the sign properties of an auxiliary scalar function
   $V(x)$ and its total time derivative $\dot{V}(x)$ along trajectories, generalizing the
   Lagrange–Dirichlet energy function to arbitrary (non-conservative, dissipative, or controlled)
   differential equations without requiring explicit integration of the ODE.

The Russian monograph reached Western Europe through É. Davaux's 1907 French translation in the
*Annales de la Faculté des Sciences de Toulouse* (reprinted by Princeton University Press in 1947),
and received a centenary English translation by A. T. Fuller in 1992. Lyapunov also published a
short 1897 French memoir (see `1897-lyapunov-instability-equilibrium`) applying his instability
theorems to the converse of the Lagrange–Dirichlet theorem.

## What the dissertation does (focus on §16 and §20)

The dissertation comprises a Preface and three chapters spanning 251 pages:

- **Chapter I (*Generalities*, §§1–16)** formulates the general problem of stability of perturbed
  motion (§§1–4), defines Lyapunov stability and asymptotic stability, develops the theory of
  characteristic numbers (§§6–13), defines sign-definite (*знакоопределённые*) and
  sign-constant (*знакопостоянные*) functions (§14–§15), and proves the three fundamental
  theorems of the **Direct Method** in **§16**:
  - **Theorem I (Stability)**: If there exists a continuous positive-definite function $V(x)$
    vanishing at $0$ whose total time derivative $\dot{V}$ along trajectories is nonpositive near
    the origin, then the unperturbed motion $x = 0$ is Lyapunov stable.
  - **Theorem II (Asymptotic Stability)**: If in addition $-\dot{V}(x) \ge W(x)$ for a continuous
    positive-definite function $W(x)$ (i.e., $\dot{V}$ is negative definite), then every
    trajectory starting sufficiently close to $0$ stays bounded and satisfies $x(t) \to 0$ as
    $t \to \infty$.
  - **Theorem III (Instability)**: If $V(0) = 0$, $V$ can take positive values arbitrarily close
    to $0$, and $\dot{V}(x) \ge W(x) > 0$ where $V > 0$ (in particular, if $\dot{V}$ is positive
    definite), then trajectories starting arbitrarily close to $0$ with $V(x(0)) > 0$ must leave a
    fixed neighborhood $\|x\| < \varepsilon$ in finite time, so $x = 0$ is unstable.
- **Chapter II (*Study of Steady Motions*, §§17–45)** treats autonomous systems
  $\dot{x} = A x + R(x)$, beginning in **§20** with constant-coefficient linear systems
  $\dot{x} = A x$ and quadratic Lyapunov functions $V(x) = x^T P x$. Differentiating along
  trajectories yields
  $$\frac{d}{dt}(x^T P x) = x^T (A^T P + P A) x,$$
  leading to the **Lyapunov matrix equation** $A^T P + P A = -Q$ for symmetric positive-definite
  matrices $P, Q \succ 0$. Whenever such $P, Q \succ 0$ exist, every solution decays exponentially
  to $0$ and every eigenvalue $\mu \in \mathbb{C}$ of $A$ satisfies $\operatorname{Re}(\mu) < 0$.
  (The remainder of Chapter II analyzes stability by the first approximation and critical cases
  with a zero eigenvalue or a pair of purely imaginary eigenvalues.)
- **Chapter III (*Study of Periodic Motions*, §§46–69)** extends the theory to systems with
  periodic coefficients (connecting with Floquet theory and Hill's equation).

## What the Lean file proves

`SovietLean/Mechanics/Lyapunov1892Stability.lean` formalizes the core autonomous theorems of
Chapter I (§16) on `EuclideanSpace ℝ (Fin n)` and the linear algebraic criterion of Chapter II
(§20) on `Fin n → ℝ` with real matrices `Matrix (Fin n) (Fin n) ℝ`, with zero `sorry`s and only
standard axioms.

| Dissertation | Lean (`SovietLean.Lyapunov1892.*`) | Status |
|---|---|---|
| §16: Strict positive minimum of $V$ on a sphere $\|x\| = r$ ($n \ge 1$) | `exists_min_on_sphere` | proved |
| §16: Strict positive lower bound of $V$ on a sphere (all $n$) | `exists_pos_inf_on_sphere` | proved |
| §16: Strict positive lower bound of $V$ on a closed annulus $r_1 \le \|x\| \le r_2$ | `exists_pos_inf_on_annulus` | proved |
| §16: First-exit time $t^* > 0$ onto the sphere $\|x(t^*)\| = \varepsilon$ | `exists_first_exit_sphere` | proved |
| §16, Theorem I: Lyapunov's First Stability Theorem | `lyapunov_stability` | proved |
| §16, Theorem I: Antitone (non-differentiable) stability variant | `lyapunov_stability_of_antitone` | proved |
| §16: Scalar Grönwall decay $g'(t) \le -\alpha g(t) \implies g(t) \le g(0) e^{-\alpha t}$ | `lyapunov_exp_decay_scalar` | proved |
| §16, Theorem II: Exponential stability under quadratic comparison bounds | `lyapunov_exponential_stability` | proved |
| §16, Theorem II: General asymptotic stability ($V, W$ positive definite, $\dot{V} \le -W$) | `lyapunov_asymptotic_stability` | proved |
| §16, Theorem III: Finite-time exit from $B(0, \varepsilon)$ when $V(x(0)) > 0$, $\dot{V} \ge W$ | `lyapunov_instability_exit` | proved |
| §16, Theorem III: Corollary for positive-definite $W$ | `lyapunov_instability_exit_of_posDef` | proved |
| §16, Theorem III: Lyapunov's Instability Theorem | `lyapunov_instability` | proved |
| §20: Rayleigh quotient bounds $c_{\min} \|x\|_2^2 \le x^T M x \le c_{\max} \|x\|_2^2$ for $M \succ 0$ | `posDef_quadratic_bounds` | proved |
| §20: Exact derivative $\frac{d}{dt}(x^T P x) = x^T (A^T P + PA) x$ along $\dot{x} = Ax$ | `lyapunov_quadratic_hasDerivAt` | proved |
| §20: $A^T P + PA = -Q$ ($P, Q \succ 0$) $\implies \operatorname{Re}(\mu) < 0$ for complex eigenvalues | `lyapunov_matrix_equation_complex_eigenvalue_re_neg` | proved |
| §20: $A^T P + PA = -Q$ ($P, Q \succ 0$) $\implies \mu < 0$ for real eigenvalues | `lyapunov_matrix_equation_real_eigenvalue_neg` | proved |
| §20: Algebraic stability criterion (exponential decay of $V$ and $x$, plus Hurwitz spectrum) | `lyapunov_matrix_equation_stability` | proved |

### How the formal statements match the dissertation

- **Honest first-exit stability proof.** In `lyapunov_stability`, the hypothesis
  `(∀ t ≥ 0, ‖x t‖ < R → ∃ d ≤ 0, HasDerivAt (V ∘ x) d t)` is only assumed *while* the trajectory
  is inside the domain $B(0, R)$ of $V$, rather than globally. To establish `‖x t‖ < ε` for all
  `t ≥ 0`, `exists_first_exit_sphere` extracts the first hitting time $t^* \in (0, t_1]$ of the
  sphere $\|x\| = \varepsilon$ from compactness of $\{t \in [0, t_1] \mid \varepsilon \le \|x(t)\|\}$,
  so that $x(t) \in \overline{B}(0, \varepsilon) \subset B(0, R)$ on the entire segment $[0, t^*]$.
- **Asymptotic stability without velocity bounds.** `lyapunov_asymptotic_stability` follows
  Lyapunov's original 1892 annulus-contradiction proof directly: by Theorem I the orbit stays in
  $B(0, R/2)$, and if $V(x(t)) \ge \eta > 0$ for all $t \ge 0$, continuity of $V$ at $0$ keeps
  $x(t)$ inside a compact annulus $\rho \le \|x\| \le R/2$ where $W$ has a strictly positive
  minimum $\mu > 0$, forcing $V(x(t)) \le V(x(0)) - \mu t < 0$ for large $t$. Thus $V(x(t)) \to 0$,
  and a second annulus bound on $V$ yields $\|x(t)\| \to 0$ with no bounded-velocity hypothesis.
- **Instability via first-hit positivity preservation.** `lyapunov_instability_exit` requires
  $W(y) > 0$ only on the region $\{y \mid \|y\| \le \varepsilon \wedge V(y) > 0\}$ (a slight
  generalization of §16 Theorem III anticipating Chetaev's theorem, with the positive-definite $W$
  case packaged as `lyapunov_instability_exit_of_posDef`). A first-hit argument on $-V \circ x$
  proves that $V(x(t)) \ge V(x(0)) > 0$ as long as the orbit stays in $\overline{B}(0, \varepsilon)$,
  keeping it in the compact set $K = \{\|y\| \le \varepsilon \wedge V(y) \ge V(x(0))\}$ where $V$
  is bounded above and $W \ge \mu > 0$, forcing finite-time exit.
- **Matrix equation and Hurwitz spectrum.** In §20, `posDef_quadratic_bounds` derives explicit
  Rayleigh quotient bounds from compactness of the Euclidean unit sphere in
  `EuclideanSpace ℝ (Fin n)`, supplying the decay rate $\lambda = c_{\min}(Q)/c_{\max}(P) > 0$
  and prefactor $C = \sqrt{c_{\max}(P)/c_{\min}(P)}$ for `lyapunov_matrix_equation_stability`.
  For complex eigenvalues $A v = \mu v$ ($v \ne 0$), expanding
  $v^* (A^T P + PA) v = (\bar{\mu} + \mu)(v^* P v) = -(v^* Q v)$ and splitting $v = u + i w$
  gives $2\operatorname{Re}(\mu)(u^T P u + w^T P w) = -(u^T Q u + w^T Q w) < 0$, hence
  $\operatorname{Re}(\mu) < 0$ directly.

## Copyright and translation status

A. M. Lyapunov died in 1918 and the original Russian dissertation was published in Kharkov in
1892, so the work is in the public domain worldwide (including Russia and the United States). No
translation is hosted yet (`translation.status: none`); the two classic published translations
(Davaux 1907 in French and Fuller 1992 in English) are listed in `existing_translations`. An open
English translation of key sections from the 1892 Kharkov original is welcome (see `help_wanted`).
