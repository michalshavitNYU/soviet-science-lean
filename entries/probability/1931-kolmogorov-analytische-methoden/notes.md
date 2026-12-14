## Background

Before 1931, probability theory studied Markov dependence primarily in discrete time (following
Markov's 1906 paper on finite chains), while physicists—Bachelier (1900), Einstein (1905),
Smoluchowski (1906), Fokker (1914), and Planck (1917)—derived diffusion equations for Brownian
motion and related physical processes by formal arguments. In this 1931 *Mathematische Annalen*
memoir, Kolmogorov unified both worlds in a single analytical framework for continuous-time
Markov processes, which he called *stochastically definite processes* (*stochastisch-definite
Prozesse*), and derived the general differential equations governing their transition
probabilities.

The paper is one of the founding documents of modern stochastic process theory, predating
Kolmogorov's *Grundbegriffe* (1933) by two years. The backward and forward equations derived
here (known as the **Kolmogorov backward** and **Kolmogorov forward** equations, the latter
reducing in the diffusion case to the **Fokker–Planck equation**) remain the backbone of
continuous-time Markov chains, diffusion theory, and semigroup methods in probability.

## What the paper does

Kolmogorov starts from a system whose state at time $t$ is governed by transition probabilities
$P(s, x; t, E)$ for $s \le t$ (the probability of landing in $E$ at time $t$ given state $x$ at
time $s$) satisfying the **Chapman–Kolmogorov equation**
$$P(s, x; u, E) = \int P(s, x; t, dy)\, P(t, y; u, E) \qquad (s \le t \le u).$$
He then develops the analytical theory by state-space complexity:

- **General framework (Introduction / Chapter I):** Defines stochastically definite processes,
  states the Chapman–Kolmogorov equation, and introduces continuity and differentiability
  conditions as time increments tend to zero.
- **Finite and countable state spaces (Chapter II):** When the state space is finite, transition
  probabilities form stochastic matrices $P(s, t) = (P_{ik}(s, t))$ satisfying
  $P(s, u) = P(s, t) P(t, u)$ ($s \le t \le u$) and $P(t, t) = I$. Assuming the infinitesimal
  transition rates
  $$A_{ik}(t) = \lim_{\Delta \downarrow 0} \frac{P_{ik}(t, t + \Delta) - \delta_{ik}}{\Delta}
  = \lim_{\Delta \downarrow 0} \frac{P_{ik}(t - \Delta, t) - \delta_{ik}}{\Delta}$$
  exist, Kolmogorov differentiates $P(s, t)$ with respect to the later time $t$ and the earlier
  time $s$ to obtain two linear ODE systems:
  $$\frac{\partial P(s, t)}{\partial t} = P(s, t)\, A(t) \qquad \text{(forward / second system)},$$
  $$\frac{\partial P(s, t)}{\partial s} = -A(s)\, P(s, t) \qquad \text{(backward / first system)}.$$
  In the time-homogeneous case $A(t) \equiv Q$, the transition matrix depends only on $t - s$
  and is given uniquely by the matrix exponential $P(t) = \exp(t Q)$.
- **Continuous state spaces (Chapter IV):** For real-valued diffusions with infinitesimal mean
  (drift) $a(t, x)$ and variance (diffusion) $b(t, x)$, the same Chapman–Kolmogorov expansion
  produces the backward parabolic PDE
  $$\frac{\partial u}{\partial s} + a(s, x)\frac{\partial u}{\partial x}
    + \frac{1}{2} b(s, x)\frac{\partial^2 u}{\partial x^2} = 0$$
  and, for transition densities $f(s, x; t, y)$, the forward (Fokker–Planck) parabolic PDE
  $$\frac{\partial f}{\partial t} = -\frac{\partial}{\partial y}\big(a(t, y)\, f\big)
    + \frac{1}{2}\frac{\partial^2}{\partial y^2}\big(b(t, y)\, f\big).$$

## What the Lean file proves

`SovietLean.Probability.Kolmogorov1931` formalizes the complete **finite-state continuous-time**
theory of Kolmogorov (1931) over an arbitrary finite state space `n` (`[Fintype n]`):

| Paper | Lean | Status |
|---|---|---|
| Stochastic matrices (`P_{ij} ≥ 0`, `∑_j P_{ij} = 1`) and closure under `1`, `*` | `IsStochastic`, `IsStochastic.one`, `IsStochastic.mul` | proved |
| Infinitesimal generator / $Q$-matrix (`Q_{ij} ≥ 0` for `i ≠ j`, `∑_j Q_{ij} = 0`, `Q_{ii} ≤ 0`) | `IsQMatrix`, `IsQMatrix.diag_nonpos` | proved |
| Time-homogeneous semigroup `P(t) = exp(t Q)` and initial condition `P(0) = I` | `semigroup`, `semigroup_zero` | proved |
| Chapman–Kolmogorov equation `P(s + t) = P(s) P(t)` (matrix and entrywise) | `chapman_kolmogorov`, `chapman_kolmogorov_apply` | proved |
| Kolmogorov backward equation `d/dt P(t) = Q P(t)` (matrix and entrywise) | `kolmogorov_backward`, `kolmogorov_backward_apply` | proved |
| Kolmogorov forward equation `d/dt P(t) = P(t) Q` (matrix and entrywise) | `kolmogorov_forward`, `kolmogorov_forward_apply` | proved |
| Row sums of `exp(t Q)` equal `1` for all `t ∈ ℝ` | `semigroup_row_sum` | proved |
| Nonnegativity of `exp(t Q)` for all `t ≥ 0` | `semigroup_nonneg` | proved |
| Stochasticity of `exp(t Q)` for `t ≥ 0` and full characterization of $Q$-matrices | `semigroup_isStochastic`, `semigroup_isStochastic_iff` | proved |
| Uniqueness of solutions to the forward and backward ODEs with `P(0) = I` | `unique_of_kolmogorov_forward`, `unique_of_kolmogorov_backward` | proved |
| Time-inhomogeneous forward equation `∂/∂t P(s, t) = P(s, t) A(t)` (one-sided, two-sided, entrywise) | `inhomogeneous_forward_right`, `inhomogeneous_forward`, `inhomogeneous_forward_apply` | proved |
| Time-inhomogeneous backward equation `∂/∂s P(s, t) = -A(s) P(s, t)` (one-sided, two-sided, entrywise) | `inhomogeneous_backward_left`, `inhomogeneous_backward`, `inhomogeneous_backward_apply` | proved |
| Stationary distributions: `π Q = 0 ↔ ∀ t ≥ 0, π exp(t Q) = π` | `stationary_iff` | proved |
| Continuous-state diffusion PDEs (backward parabolic & Fokker–Planck equations) | — | open |

## How the formal statements match the paper

- **State space and topology.** A finite set of states is modelled by an arbitrary finite type
  `n` with `[Fintype n]` (and `[DecidableEq n]` where the identity matrix or matrix exponential
  is used). All matrix derivatives (`HasDerivAt`, `HasDerivWithinAt`) are stated with respect to
  the canonical product topology on `Matrix n n ℝ`, requiring no choice of matrix norm in any
  theorem statement. The helper equivalences `hasDerivAt_matrix_iff` and
  `hasDerivWithinAt_matrix_iff` prove that matrix differentiability is equivalent to entrywise
  differentiability, and every differential equation is stated in both matrix form and
  entrywise form (matching Kolmogorov's componentwise notation $P_{ik}(s, t)$).
- **Matrix exponential and Mathlib credits.** The time-homogeneous semigroup is defined as
  `semigroup Q t := NormedSpace.exp (t • Q)`. The Chapman–Kolmogorov identity
  `chapman_kolmogorov` uses `Matrix.exp_add_of_commute` from Mathlib's
  `Mathlib.Analysis.Normed.Algebra.MatrixExponential` (Eric Wieser), and the forward and backward
  derivatives use `hasDerivAt_exp_smul_const` and `hasDerivAt_exp_smul_const'` from
  `Mathlib.Analysis.SpecialFunctions.Exponential` (Anatole Dedecker, Eric Wieser), instantiating
  `Matrix.Norms.Operator` locally inside private helper lemmas.
- **Stochasticity of $\exp(t Q)$ and characterization of $Q$-matrices.** Row sums equal to $1$
  follow immediately from differentiating $\sum_j P_{ij}(t)$ via the forward equation and using
  $\sum_j Q_{kj} = 0$. Nonnegativity for $t \ge 0$ is proved via the classical shift
  $Q = M - c I$ with $c = \sum_k (-Q_{kk}) \ge 0$ so that $M = Q + c I$ has all entries
  nonnegative, hence $\exp(t Q) = e^{-tc} \exp(t M)$ has all entries nonnegative. Conversely,
  `isQMatrix_of_isStochastic_hasDerivWithinAt` proves that any right-differentiable family of
  stochastic matrices with $P(0) = I$ has a $Q$-matrix as its right derivative at $0$, yielding
  the equivalence `semigroup_isStochastic_iff`: $Q$ is a $Q$-matrix if and only if $\exp(t Q)$
  is stochastic for every $t \ge 0$.
- **Uniqueness.** Differentiating $u \mapsto P(u) \exp(-u Q)$ (for the forward ODE) or
  $u \mapsto \exp(-u Q) P(u)$ (for the backward ODE) shows the product has zero derivative
  everywhere and hence equals $I$, so $P(t) = \exp(t Q)$.
- **Time-inhomogeneous finite-state equations.** For $s < t$, Kolmogorov's infinitesimal
  conditions at the diagonal are expressed verbatim in Lean as the one-sided derivatives
  `HasDerivWithinAt (fun u ↦ P t u) (A t) (Set.Ici t) t` (right derivative $+A(t)$) and
  `HasDerivWithinAt (fun u ↦ P u t) (-A t) (Set.Iic t) t` (left derivative $-A(t)$). Notice
  that no separate continuity hypothesis on $u \mapsto P(s, u)$ or $u \mapsto P(u, t)$ is needed:
  since $P(u, t) \to I$ as $u \uparrow t$ (and $P(s, u) \to I$ as $u \downarrow s$), continuity
  of matrix inversion near $I$ (`continuousAt_matrix_inv`) automatically gives
  $P(s, u) = P(s, t) P(u, t)^{-1} \to P(s, t)$ and $P(u, t) = P(s, u)^{-1} P(s, t) \to P(s, t)$,
  yielding the full two-sided derivatives $\frac{\partial}{\partial t} P(s, t) = P(s, t) A(t)$
  and $\frac{\partial}{\partial s} P(s, t) = -A(s) P(s, t)$.
- **Stationary distributions.** `stationary_iff` characterizes invariant row vectors
  ($\pi P(t) = \pi$ for all $t \ge 0$) by the algebraic balance equation $\pi Q = 0$, proving
  the forward direction via differentiation along the backward equation and the converse via
  right differentiation at $t = 0$.

## To check

- Exact chapter, section (`§`), and equation numbers in the 1931 *Mathematische Annalen* text
  (vol. 104, pp. 415–458) for the finite-state Chapman–Kolmogorov, forward, and backward
  equations, so that the result labels in `meta.yaml` can cite Kolmogorov's original numbering
  directly.
- Exact bibliographic details (translator name and issue/page numbers) for the 1938 Russian
  translation in *Uspekhi Matematicheskikh Nauk* and the 1992 English translation in
  *Selected Works of A. N. Kolmogorov*, Vol. II (Kluwer, 1992, pp. 62–108).
