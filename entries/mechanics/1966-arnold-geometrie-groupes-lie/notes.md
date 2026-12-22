## Background

In 1966, Vladimir Igorevich Arnold (1937–2010) published in *Annales de l'Institut Fourier* a
43-page French memoir that founded modern geometric hydrodynamics and Lie–Poisson mechanics.
Arnold observed that two seemingly unrelated cornerstones of classical physics—Leonhard Euler's
1758 equations for a free rigid body and Euler's 1757 equations for an incompressible inviscid
fluid—are instances of one and the same geometric law: **geodesic flow on a Lie group equipped
with a one-sided invariant Riemannian metric**.

- For a free rigid body, the configuration group is $G = \mathrm{SO}(3)$ with a **left-invariant**
  metric defined by the inertia tensor $I$ on $\mathfrak{so}(3) \cong \mathbb{R}^3$.
- For an ideal incompressible fluid in a domain $D$, the configuration group is the
  infinite-dimensional group $G = \operatorname{SDiff}(D)$ of volume-preserving diffeomorphisms
  equipped with the **right-invariant** $L^2$ kinetic-energy metric on divergence-free vector
  fields $\mathfrak{sdiff}(D)$.

By expressing the Levi-Civita connection and Riemann curvature tensor of any one-sided invariant
metric purely in terms of the Lie bracket and Arnold's coadjoint bilinear operator $B$, Arnold
derived a universal curvature formula (§5, Theorem 5), computed the sectional curvatures of
$\mathrm{SO}(3)$ and $\operatorname{SDiff}(\mathbb{T}^2)$ (finding predominantly negative
curvatures that explain exponential sensitivity and predictability horizons in weather
forecasting), and developed the **energy–Casimir method** (§7) for proving nonlinear Lyapunov
stability of stationary rotations and fluid flows.

Because the 1966 paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of Arnold's abstract Euler–Arnold theory
(§§2–5) and its $\mathrm{SO}(3)$ rigid-body specialization, curvature computation, nonlinear
energy–Casimir stability theorems, and intermediate-axis instability (§§6–7).

## Mathematical summary

### 1. Arnold's operator $B$ and the abstract Euler–Arnold equation (§2)

Let $(\mathfrak{g}, [\cdot, \cdot], \langle \cdot, \cdot \rangle)$ be a real Lie algebra
equipped with an inner product. Arnold defines the bilinear operator $B : \mathfrak{g} \times
\mathfrak{g} \to \mathfrak{g}$ (the metric transpose of $\operatorname{ad}$, i.e.
$B(u, v) = \operatorname{ad}_v^* u$) by
$$\langle B(u, v), w \rangle = \langle u, [v, w] \rangle \qquad \forall u, v, w \in \mathfrak{g}.$$
When $\mathfrak{g}$ is finite-dimensional, $B(u, v) = (\operatorname{ad}_v)^*(u)$ always exists
and is uniquely determined; when the inner product is $\operatorname{ad}$-invariant
($\langle u, [v, w] \rangle = \langle [u, v], w \rangle$), $B(u, v) = [u, v]$.

Given a symmetric inertia operator $I : \mathfrak{g} \to \mathfrak{g}$, the **Euler–Arnold
equation** for angular velocity $\omega(t) \in \mathfrak{g}$ and momentum $M(t) = I\omega(t)$ is
$$\frac{d}{dt}(I\omega) = B(I\omega, \omega)
  \quad\Longleftrightarrow\quad
  \langle I\dot\omega, w \rangle = \langle I\omega, [\omega, w] \rangle \quad \forall w \in \mathfrak{g}.$$
Two universal conservation laws follow immediately:

1. **Kinetic energy:** $E(\omega) = \frac{1}{2}\langle I\omega, \omega \rangle$ satisfies
   $\dot{E} = \langle I\dot\omega, \omega \rangle = \langle I\omega, [\omega, \omega] \rangle = 0$
   using only symmetry of $I$ and skew-symmetry $[\omega, \omega] = 0$.
2. **Quadratic Casimirs:** Any symmetric operator $Q$ obeying the coadjoint-invariance identity
   $\langle Qu, B(u, v) \rangle = 0$ defines a conserved functional
   $C_Q(M) = \frac{1}{2}\langle QM, M \rangle$. In particular, for an $\operatorname{ad}$-invariant
   inner product, $C(M) = \frac{1}{2}\|M\|^2$ is conserved.

### 2. Levi-Civita connection, geodesic flow, and Arnold's curvature formula (§§3–5)

For a left-invariant metric on a Lie group $G$ with Lie algebra $\mathfrak{g}$, Koszul's formula
reduces to the purely algebraic **Levi-Civita connection**
$$\nabla_u v = \frac{1}{2}\bigl([u, v] - B(u, v) - B(v, u)\bigr).$$
It is the unique bilinear operation on $\mathfrak{g}$ that is metric-compatible
($\langle \nabla_u v, w \rangle + \langle v, \nabla_u w \rangle = 0$) and torsion-free
($\nabla_u v - \nabla_v u = [u, v]$). Along a curve with left-translated velocity $\omega(t)$,
$\nabla_\omega \omega = -B(\omega, \omega)$, so the geodesic equation
$\dot\omega + \nabla_\omega \omega = 0$ is equivalent to $\dot\omega = B(\omega, \omega)$ (and
for the kinetic-energy metric $\langle u, v \rangle_I = \langle I u, v \rangle$ with associated
operator $B_I$, to $I\dot\omega = B(I\omega, \omega)$).

Setting $2\delta = B(u, v) + B(v, u)$, $2\alpha = [u, v]$, $2\beta = B(u, v) - B(v, u)$,
$2 B_u = B(u, u)$, and $2 B_v = B(v, v)$, the Riemann curvature tensor
$R(u, v)w = \nabla_u \nabla_v w - \nabla_v \nabla_u w - \nabla_{[u, v]} w$ satisfies **Arnold's
Curvature Formula** (§5, Theorem 5):
$$\langle R(u, v)v, u \rangle
  = \langle \delta, \delta \rangle + 2\langle \alpha, \beta \rangle
    - 3\langle \alpha, \alpha \rangle - 4\langle B_u, B_v \rangle.$$
For an orthonormal pair $(u, v)$, this equals the sectional curvature $K(u, v)$. When the metric
is bi-invariant ($B(u, v) = [u, v]$), $\delta = B_u = B_v = 0$ and $\beta = 2\alpha$, recovering
$K(u, v) = \frac{1}{4}\|[u, v]\|^2 \ge 0$.

### 3. Specialization to $\mathrm{SO}(3)$: rigid body, curvature, and stability (§§6–7)

On $\mathfrak{so}(3) \cong \mathbb{R}^3$ with cross-product bracket $[u, v] = u \times v$,
standard dot product (which is $\operatorname{ad}$-invariant, so $B(u, v) = u \times v$), and
diagonal inertia $I = \operatorname{diag}(I_1, I_2, I_3)$ with $0 < I_1 < I_2 < I_3$:

- **Euler's rigid-body equations:** $\dot{M} = M \times \omega$ becomes
  $$I_1 \dot\omega_1 = (I_2 - I_3)\omega_2\omega_3, \qquad
    I_2 \dot\omega_2 = (I_3 - I_1)\omega_3\omega_1, \qquad
    I_3 \dot\omega_3 = (I_1 - I_2)\omega_1\omega_2,$$
  with conserved energy $E = \frac{1}{2}(I_1\omega_1^2 + I_2\omega_2^2 + I_3\omega_3^2)$ and
  Casimir $C = \frac{1}{2}(I_1^2\omega_1^2 + I_2^2\omega_2^2 + I_3^2\omega_3^2)$.
- **Sectional curvature of $\mathrm{SO}(3)$:** In the principal $(e_1, e_2)$ plane, Arnold's
  curvature formula yields
  $$K(e_1, e_2) = \frac{(I_1 - I_2)^2 + 2 I_3 (I_1 + I_2) - 3 I_3^2}{4 I_1 I_2 I_3},$$
  which is strictly negative even for physical oblate rigid bodies satisfying $I_1 + I_2 > I_3$
  (for example $I_1 = I_2 = 1$, $I_3 = \frac{3}{2}$ gives $K = -\frac{1}{8} < 0$).
- **Arnold's energy–Casimir nonlinear stability (§7):**
  - About the **shortest axis** $(I_1)$, $2C - 2I_1 E = I_2(I_2 - I_1)\omega_2^2 + I_3(I_3 - I_1)\omega_3^2$
    is conserved and positive definite in $(\omega_2, \omega_3)$; combining it with energy
    conservation and continuity of $\omega_1$ yields exact nonlinear Lyapunov stability of
    $(\Omega, 0, 0)$ for every $\Omega \neq 0$.
  - About the **longest axis** $(I_3)$, $2I_3 E - 2C = I_1(I_3 - I_1)\omega_1^2 + I_2(I_3 - I_2)\omega_2^2$
    is conserved and positive definite in $(\omega_1, \omega_2)$, yielding exact nonlinear
    Lyapunov stability of $(0, 0, \Omega)$.
  - About the **intermediate axis** $(I_2)$, $2I_2 E - 2C = I_1(I_2 - I_1)\omega_1^2 - I_3(I_3 - I_2)\omega_3^2$
    is indefinite. The linearized system around $(0, \Omega, 0)$ has real positive eigenvalue
    $\mu = |\Omega|\sqrt{(I_3 - I_2)(I_2 - I_1)/(I_1 I_3)} > 0$, and the exact separatrix
    $I_1(I_2 - I_1)\omega_1^2 = I_3(I_3 - I_2)\omega_3^2$ carries explicit heteroclinic
    flip solutions
    $$\omega_1(t) = |\Omega|\sqrt{\frac{I_2(I_3 - I_2)}{I_1(I_3 - I_1)}}\,\operatorname{sech}(\mu(t - t_0)), \quad
      \omega_2(t) = -\Omega\tanh(\mu(t - t_0)), \quad
      \omega_3(t) = -\Omega\sqrt{\frac{I_2(I_2 - I_1)}{I_3(I_3 - I_1)}}\,\operatorname{sech}(\mu(t - t_0))$$
    (the Dzhanibekov / tennis-racket flip), which start arbitrarily close to $(0, \Omega, 0)$ for
    large $t_0 > 0$ and reach $\omega_2(t_0) = 0$ (and $\omega_2 \to -\Omega$), proving exact
    nonlinear Lyapunov instability.

## What the Lean file proves

| Paper | Lean declaration | Status |
|---|---|---|
| §2 — Arnold's operator $B$ & existence in finite dim | `IsArnoldB`, `isArnoldB_arnoldBFinDim` | proved |
| §2 — Strong $\iff$ weak Euler–Arnold equation | `EulerArnoldAt`, `eulerArnoldAt_iff_weak` | proved |
| §2 — Conservation of kinetic energy | `eulerArnold_energy_hasDerivAt`, `eulerArnold_energy_conserved` | proved |
| §2 — Conservation of quadratic Casimirs | `eulerArnold_casimir_conserved`, `eulerArnold_normSq_casimir_conserved` | proved |
| §§3–4 — Levi-Civita connection (metric, torsion, uniqueness) | `arnoldLeviCivita_metric_compat`, `arnoldLeviCivita_torsion_free`, `arnoldLeviCivita_unique` | proved |
| §4 — Geodesic / Euler–Arnold equivalence | `geodesic_iff_eulerArnold_id`, `geodesic_iff_eulerArnold_inertia` | proved |
| §5, Thm. 5 — Arnold's sectional curvature formula | `arnold_curvature_formula`, `arnold_curvature_biinvariant` | proved |
| §6 — $\mathrm{SO}(3)$ rigid body as Euler–Arnold | `rigidBody_iff_eulerArnold_so3`, `rigidBody_energy_conserved`, `rigidBody_casimir_conserved` | proved |
| §6 — $\mathrm{SO}(3)$ principal-plane curvature & negativity | `so3_sectional_curvature_principal_plane`, `so3_curvature_can_be_negative` | proved |
| §7 — Shortest-axis nonlinear Lyapunov stability ($I_1$) | `arnold_stability_shortest_axis` | proved |
| §7 — Longest-axis nonlinear Lyapunov stability ($I_3$) | `arnold_stability_longest_axis` | proved |
| §7 — Intermediate-axis linearized unstable eigenvalue ($I_2$) | `intermediate_axis_linearized_eigenvalue` | proved |
| §7 — Exact heteroclinic $\operatorname{sech}/\tanh$ flip solution | `intermediate_axis_heteroclinic_solution` | proved |
| §7 — Intermediate-axis nonlinear Lyapunov instability ($I_2$) | `arnold_instability_intermediate_axis` | proved |

## How the formal statements match the paper

- **Infinite-dimensional generality for the abstract theory:** Sections 1–3 of the Lean file
  work on an arbitrary real inner product space `𝔤` carrying a `RealLieBracket` without assuming
  finite-dimensionality (except in `arnoldBFinDim`, which constructs $B$ via `LinearMap.adjoint`
  in finite dimensions). This mirrors Arnold's 1966 treatment of both finite-dimensional Lie groups
  and infinite-dimensional diffeomorphism groups.
- **Sign convention for left- vs. right-invariant metrics:** Arnold (1966) uses left-invariant
  metrics for the rigid body on $\mathrm{SO}(3)$ and right-invariant metrics for ideal fluid flow
  on $\operatorname{SDiff}(D)$ (which reverses the sign of $B$ in the Euler equation). The Lean
  file uses the left-invariant convention $\nabla_u v = \frac{1}{2}([u, v] - B(u, v) - B(v, u))$
  and $\dot{M} = B(M, \omega)$, matching $\mathrm{SO}(3)$ directly (`M' = M × ω`).
- **Avoiding sign flips in nonlinear stability:** The conserved forms $2C - 2I_1 E$ and
  $2I_3 E - 2C$ together with $E$ bound $\omega_1^2$ (resp. $\omega_3^2$) near $\Omega^2$; to
  rule out jumping from $+\Omega$ to $-\Omega$, the Lean proofs invoke continuity of differentiable
  solutions and the Intermediate Value Theorem (`continuous_preserves_sign`) to show
  $\omega_1(t)\Omega > 0$ (resp. $\omega_3(t)\Omega > 0$) for all $t \in \mathbb{R}$.
- **What is not yet formalized:** Arnold's §§8–12 on the infinite-dimensional Lie group
  $\operatorname{SDiff}(D)$, the sectional curvature of the 2-torus diffeomorphism group
  $\operatorname{SDiff}(\mathbb{T}^2)$, and Arnold's nonlinear stability criteria for 2D planar
  inviscid shear flows (Arnold's first and second hydrodynamic stability theorems) are left for
  future formalization.
