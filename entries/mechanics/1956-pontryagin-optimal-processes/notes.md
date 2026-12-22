## Background

In 1956, Vladimir Grigoryevich Boltyanskii (1925–2019), Revaz Valerianovich Gamkrelidze
(1927–2025), and Lev Semyonovich Pontryagin (1908–1988) published a four-page note in
*Doklady Akademii Nauk SSSR* (*К теории оптимальных процессов*, **110** (1956), no. 1, 7–10)
announcing **Pontryagin's Maximum Principle** — the birth of modern mathematical optimal control
theory. Developed at the Steklov Mathematical Institute in Moscow out of engineering questions
concerning minimum-time steering and bounded actuator authority (and expanded with E. F.
Mishchenko into the landmark 1961 monograph *The Mathematical Theory of Optimal Processes*), the
paper broke decisively with the classical Euler–Lagrange calculus of variations.

In classical variational problems, admissible variations are small smooth perturbations in an
open neighborhood of the optimal curve, yielding the local stationarity condition $\partial_u H = 0$.
In real mechanical and aerospace systems, however, the control $u(t)$ is constrained to a
**closed, bounded set** $U$ (such as $|u(t)| \le 1$), so an optimal control typically sits on the
boundary $\partial U$ and switches discontinuously between extreme values (**bang–bang control**).
Boltyanskii, Gamkrelidze, and Pontryagin replaced small smooth variations by **needle variations**
— large perturbations of the control supported on an arbitrarily narrow time interval
$[t_0, t_0 + \varepsilon]$ — and showed that an optimal trajectory must satisfy a global
maximization condition on the **Pontryagin Hamiltonian**
$$H(\psi, x, u) = \psi \cdot f(x, u)$$
coupled to the **adjoint (costate) differential equation**
$$\dot{\psi} = -(\partial_x f(x, u))^T \psi.$$

Because the 1956 paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the linear Pontryagin Maximum Principle
(both sufficiency and needle-variation necessity), conservation of the Pontryagin Hamiltonian along
autonomous nonlinear extremals, and the complete time-optimal bang–bang synthesis for the canonical
double integrator.

## Mathematical summary

### 1. Pontryagin Hamiltonian and Fundamental Adjoint Duality (§§1–2)

Consider a linear control system on $\mathbb{R}^n$ with state matrix $A \in \mathbb{R}^{n \times n}$,
control matrix $B \in \mathbb{R}^{n \times m}$, and measurable/integrable control
$u : [0, T] \to U \subset \mathbb{R}^m$:
$$\dot{x}(t) = A x(t) + B u(t), \qquad \dot{\psi}(t) = -A^T \psi(t).$$
The **Pontryagin Hamiltonian** is
$$H(\psi, x, u) = \psi \cdot (A x + B u).$$
Differentiating the pairing $\psi(t) \cdot x(t)$ along any state–costate pair cancels the drift
matrix $A$ identically via $(A^T \psi) \cdot x = \psi \cdot (A x)$:
$$\frac{d}{dt}\bigl(\psi(t) \cdot x(t)\bigr) = \psi(t) \cdot B u(t).$$
Integrating over $[0, T]$ (valid for every Carathéodory / $L^1$-control trajectory
$x(t) = x(0) + \int_0^t (A x(s) + B u(s))\,ds$ via absolute continuity and integration by parts)
yields the **Fundamental Adjoint Duality Identity**:
$$\psi(T) \cdot x(T) - \psi(0) \cdot x(0) = \int_0^T \psi(t) \cdot B u(t)\,dt.$$

### 2. Pontryagin's Maximum Principle for Linear Systems (§§1–2)

Fix a terminal linear payoff vector $c \in \mathbb{R}^n$, and let $\psi(t) = \exp((T - t)A^T)c$ be
the unique adjoint solution with terminal condition $\psi(T) = c$.

- **Sufficiency:** If an admissible trajectory $(x^*, u^*)$ satisfies the **maximum condition**
  $$H(\psi(t), x^*(t), v) \le H(\psi(t), x^*(t), u^*(t)) \qquad \forall t \in [0, T],\ \forall v \in U,$$
  then cancelling $\psi(t) \cdot A x^*(t)$ gives $\psi(t) \cdot B v \le \psi(t) \cdot B u^*(t)$,
  and the adjoint duality identity immediately implies
  $$c \cdot x(T) \le c \cdot x^*(T)$$
  for every admissible Carathéodory trajectory $(x, u)$ with $x(0) = x^*(0)$.
- **Necessity via Needle Variations:** Conversely, suppose $u^*$ is continuous on $[0, T]$ ($T > 0$)
  and $(x^*, u^*)$ maximizes $c \cdot x(T)$ over all admissible Carathéodory trajectories starting
  at $x^*(0)$. For any $t_0 \in [0, T)$, $v \in U$, and small $\varepsilon > 0$, form the
  **Pontryagin needle variation**
  $$u_\varepsilon(t) = \begin{cases} v & t \in [t_0, t_0 + \varepsilon], \\ u^*(t) & \text{otherwise}, \end{cases}$$
  and construct its exact state trajectory $x_\varepsilon$ by variation of constants
  $x_\varepsilon(t) = \exp(tA)\bigl(x^*(0) + \int_0^t \exp(-sA) B u_\varepsilon(s)\,ds\bigr)$.
  Adjoint duality collapses the terminal payoff difference to the narrow needle integral:
  $$0 \ge c \cdot x_\varepsilon(T) - c \cdot x^*(T)
    = \int_{t_0}^{t_0 + \varepsilon} \psi(t) \cdot B\bigl(v - u^*(t)\bigr)\,dt.$$
  Dividing by $\varepsilon$ and letting $\varepsilon \to 0^+$ (and taking $t_0 \to T^-$ by
  continuity) forces $H(\psi(t_0), x^*(t_0), v) \le H(\psi(t_0), x^*(t_0), u^*(t_0))$ for all
  $t_0 \in [0, T]$ and $v \in U$.

### 3. Conservation of the Pontryagin Hamiltonian Along Autonomous Extremals (§§1–2)

For a $C^1$ autonomous nonlinear system $\dot{x} = f(x, u)$ with Pontryagin Hamiltonian
$H(\psi, x, u) = \psi \cdot f(x, u)$ and adjoint equation $\dot{\psi} = -(D_x f(x, u))^T \psi$,
the chain rule yields
$$\frac{d}{dt} H(\psi(t), x(t), u(t))
  = \dot{\psi} \cdot f + \psi \cdot (D_x f \cdot f + D_u f \cdot \dot{u})
  = \psi(t) \cdot D_u f(x(t), u(t)) \cdot \dot{u}(t).$$
Whenever either $u$ is constant ($\dot{u} = 0$, as on each arc of a bang–bang control) or $u(t)$
satisfies the interior stationarity condition $\psi \cdot D_u f = 0$, the Hamiltonian is conserved:
$H(\psi(t), x(t), u(t)) = \mathrm{const}$.

### 4. Canonical Time-Optimal Control: Bang–Bang Synthesis of the Double Integrator (§§2–3)

The archetypal problem illustrating Pontryagin's Maximum Principle is steering a unit-mass particle
on a line with bounded thrust to rest at the origin in minimum time $T \ge 0$:
$$\dot{x}_1 = x_2, \qquad \dot{x}_2 = u, \qquad |u(t)| \le 1, \qquad
  (x_1(0), x_2(0)) = (a, b), \qquad (x_1(T), x_2(T)) = (0, 0).$$
Here $A = \begin{pmatrix} 0 & 1 \\ 0 & 0 \end{pmatrix}$ and $B = \begin{pmatrix} 0 \\ 1 \end{pmatrix}$.

1. **Adjoint & Switching Function:** The adjoint equations $\dot{\psi}_1 = 0$,
   $\dot{\psi}_2 = -\psi_1$ integrate exactly to $\psi_1(t) = c_1$, $\psi_2(t) = c_2 - c_1 t$.
   For any nontrivial costate $(c_1, c_2) \neq (0, 0)$, the switching function $\psi_2(t)$ has
   **at most one zero**, so the Hamiltonian maximizer $u^*(t) = \operatorname{sgn}(\psi_2(t))$
   is bang–bang with **at most one switch**.
2. **Parabolic Switching Curve and Minimum-Time Value Function:** The two arcs $u = \pm 1$ entering
   the origin form Pontryagin's **switching curve**
   $$\Gamma = \bigl\{(a, b) \in \mathbb{R}^2 : a + \tfrac{1}{2} b |b| = 0\bigr\}.$$
   - On the upper region $a + \frac{1}{2} b |b| \ge 0$, the optimal control brakes with $u = -1$
     for duration $t_1 = b + \sqrt{a + b^2/2} \ge 0$ until hitting the lower branch of $\Gamma$,
     then accelerates with $u = +1$ for duration $t_2 = \sqrt{a + b^2/2} \ge 0$, reaching $(0, 0)$
     at exact time
     $$T^*(a, b) = t_1 + t_2 = b + 2\sqrt{a + \tfrac{1}{2} b^2}.$$
   - By reflection symmetry $(a, b) \mapsto (-a, -b)$, on $a + \frac{1}{2} b |b| < 0$ the optimal
     control applies $u = +1$ for $t_1 = -b + \sqrt{-a + b^2/2}$ then $u = -1$ for
     $t_2 = \sqrt{-a + b^2/2}$, with $T^*(a, b) = -b + 2\sqrt{-a + \frac{1}{2} b^2}$.
3. **Global Time-Optimality & Uniqueness Directly from Adjoint Duality:** On the upper region
   $a + \frac{1}{2} b |b| \ge 0$, the algebraic identity
   $$a + t_1 b = \frac{1}{2} t_1^2 + \frac{1}{2} t_2^2$$
   holds identically. Applying `adjoint_duality_integral` with the optimal costate
   $\psi(t) = (-1,\, t - t_1)$ to ANY integrable control $|u(t)| \le 1$ steering $(a, b)$ to
   $(0, 0)$ at time $T \ge 0$ gives
   $$\frac{1}{2} t_1^2 + \frac{1}{2} t_2^2 = a + t_1 b
     = \int_0^T (t - t_1) u(t)\,dt \le \int_0^T |t - t_1|\,dt
     = \begin{cases} t_1 T - \frac{1}{2} T^2 & (T \le t_1), \\ \frac{1}{2} t_1^2 + \frac{1}{2}(T - t_1)^2 & (T > t_1). \end{cases}$$
   If $T \le t_1$ this forces $(t_1 - T)^2 + t_2^2 \le 0$ so $T = t_1 = T^*$; if $T > t_1$ it
   forces $t_2^2 \le (T - t_1)^2$, hence $T^* = t_1 + t_2 \le T$. Moreover, when $T = T^*(a, b)$,
   equality in $\int_0^{T^*} \bigl(|t - t_1| - (t - t_1) u(t)\bigr)\,dt = 0$ forces
   $u(t) = \operatorname{sgn}(t - t_1) = u^*(t)$ almost everywhere on $(0, T^*]$.

## What the Lean file proves

| Paper | Lean declaration | Status |
|---|---|---|
| §§1–2 — Linear Pontryagin Hamiltonian $H(\psi, x, u)$ | `pontryaginH` | defined |
| §§1–2 — Pointwise adjoint duality $\frac{d}{dt}(\psi \cdot x) = \psi \cdot Bu$ | `adjoint_duality_hasDerivAt` | proved |
| §§1–2 — Integral adjoint duality (classical & Carathéodory $L^1$) | `adjoint_duality_integral_of_hasDerivAt`, `adjoint_duality_integral` | proved |
| §§1–2 — Exact adjoint & variation-of-constants existence | `adjointSol_hasDerivAt`, `exists_linearControlTrajectory` | proved |
| §§1–2 — Linear Pontryagin Maximum Principle (sufficiency) | `pontryagin_max_principle_linear_suff` | proved |
| §§1–2 — Linear Pontryagin Maximum Principle (needle-variation necessity) | `pontryagin_max_principle_linear_nec` | proved |
| §§1–2 — Linear Pontryagin Maximum Principle ($\iff$ characterization) | `pontryagin_max_principle_linear_iff` | proved |
| §§1–2 — Conservation of $H(\psi, x, u)$ along autonomous extremals | `pontryagin_hamiltonian_hasDerivAt_zero`, `pontryagin_hamiltonian_const`, `pontryagin_hamiltonian_const_of_const_control` | proved |
| §§2–3 — Double integrator adjoint $\psi_1 = c_1$, $\psi_2 = c_2 - c_1 t$ & $\le 1$ switch | `doubleIntegrator_adjoint_solution`, `doubleIntegrator_switching_at_most_one_zero` | proved |
| §§2–3 — Optimal bang–bang control maximizes $H$ over $|v| \le 1$ | `doubleIntegrator_bangBang_maximizes_H` | proved |
| §§2–3 — Equivalence of double integrator with matrix linear system | `isDoubleIntegratorTraj_iff_isLinearControlTrajectory` | proved |
| §§2–3 — Constructive 1-switch bang–bang reachability in time $T^*(a, b)$ | `doubleIntegrator_bangBang_reaches_origin` | proved |
| §§2–3 — Global time-optimality $T^*(a, b) \le T$ over all $L^1$ controls $|u| \le 1$ | `doubleIntegrator_time_optimal` | proved |
| §§2–3 — Almost-everywhere uniqueness of the optimal control at $T = T^*(a, b)$ | `doubleIntegrator_optimal_control_unique` | proved |

## How the formal statements match the paper

- **Carathéodory / $L^1$ generality for controls:** Rather than restricting competing controls to
  piecewise-continuous functions, `IsLinearControlTrajectory` and `IsDoubleIntegratorTraj` work
  with arbitrary `IntervalIntegrable` controls $u$ via the integral equation
  $x(t) = x(0) + \int_0^t (Ax(s) + Bu(s))\,ds$. Using Mathlib's `AbsolutelyContinuousOnInterval`
  integration by parts and Lebesgue differentiation theorem, `adjoint_duality_integral` holds for
  every integrable control, enabling needle variations, bang–bang trajectories, and arbitrary
  measurable bounded competitors in one unified framework.
- **Explicit operator-exponential construction:** Both `adjointSol` ($\psi(t) = \exp((T - t)A^T)c$)
  and `exists_linearControlTrajectory` (variation of constants via $\exp(tA)$) are constructed
  explicitly using `NormedSpace.exp` on the Banach algebra `(Fin n → ℝ) →L[ℝ] (Fin n → ℝ)`,
  so `pontryagin_max_principle_linear_nec` needs no external ODE existence hypothesis to build
  needle-perturbed trajectories.
- **What is not yet formalized:** The general nonlinear Maximum Principle with terminal manifold
  transversality conditions (proved in the 1961 monograph via Boltyanskii's cone-separation
  theorem and multi-needle variations), Feldbaum's $n$-switch theorem for general $n$-dimensional
  linear systems with real eigenvalues, and the harmonic oscillator time-optimal problem remain
  for future formalization.
