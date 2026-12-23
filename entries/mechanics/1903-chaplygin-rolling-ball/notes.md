## Background

In 1903, Sergei Alekseevich Chaplygin (1869–1942) published in *Matematicheskii Sbornik* a
30-page Russian memoir studying the rolling without slipping of a dynamically asymmetric sphere
on a horizontal plane. The sphere has mass $m > 0$, radius $a > 0$, principal moments of inertia
$I_1, I_2, I_3 > 0$, and geometric center coinciding with its center of mass.

Unlike Euler's free rigid body or Kovalevskaya's heavy top, the rolling-without-slipping
condition $v_G + \omega \times (-a\gamma) = 0$ is **nonholonomic** (non-integrable). As a result,
the reduced six-dimensional system in body-frame coordinates $(K, \gamma) \in \mathbb{R}^3 \times
S^2$ does **not** preserve standard Lebesgue volume (when $I_1, I_2, I_3$ are not all equal) and
cannot be written directly as a canonical Hamiltonian system in $(K, \gamma)$.

Chaplygin's breakthrough was to show that the system is nevertheless **completely integrable**:
it possesses four independent algebraic first integrals (§1) together with an explicit smooth
**invariant measure** (Jacobi's last multiplier) $\mu(\gamma)\, dK\, d\gamma =
\Delta(\gamma)^{-1/2}\, dK\, d\gamma$ (§2), which allows reduction to two degrees of freedom and
explicit integration in genus-2 hyperelliptic quadratures via sphero-conical coordinates (§3).
The **Chaplygin sphere** has since become the archetypal benchmark example of integrable
nonholonomic mechanics, invariant measures, and nonholonomic Hamiltonization.

Although the 1903 original is strictly in the public domain, no translation is included here yet;
this entry provides mathematical notes and a complete Lean 4 formalization of the rolling
kinematics, operator inversion, all four first integrals (§1), Chaplygin's invariant measure and
non-Hamiltonian divergence (§2), special cases, the Borisov–Mamaev $\mathfrak{e}(3)$
Hamiltonization on $K \cdot \gamma = 0$ via Chaplygin's reducing multiplier (§2–§3), and
Chaplygin's sphero-conical separation of variables into genus-2 hyperelliptic quadratures (§3).

## Mathematical summary

### 1. Contact angular momentum, determinant, and Sherman–Morrison inverse (§1)

Work in the body principal-axis frame, with angular velocity $\omega = (\omega_1, \omega_2,
\omega_3)$ and upward unit normal $\gamma = (\gamma_1, \gamma_2, \gamma_3)$ ($\|\gamma\|^2 = 1$).
Setting $D = m a^2 > 0$, the nonholonomic rolling constraint $v_G = a(\omega \times \gamma)$
yields the body-frame angular momentum about the instantaneous point of contact:
$$K = A_\gamma \omega
    = I\omega + D\,\gamma \times (\omega \times \gamma)
    = I\omega + D\bigl(\omega - (\omega \cdot \gamma)\gamma\bigr).$$
In matrix form, with $J_i = I_i + D > 0$,
$$A_\gamma = \operatorname{diag}(J_1, J_2, J_3) - D\,\gamma\gamma^\top.$$
This rank-one perturbation of a positive diagonal matrix has three key algebraic properties:

1. **Symmetry & positive definiteness:** $u \cdot A_\gamma v = A_\gamma u \cdot v$, and on
   $\|\gamma\|^2 = 1$,
   $$\omega \cdot A_\gamma \omega = I_1\omega_1^2 + I_2\omega_2^2 + I_3\omega_3^2
     + D\|\omega \times \gamma\|^2 > 0 \qquad (\omega \neq 0).$$
2. **Chaplygin's scalar function & exact determinant:** Defining
   $$\Delta(\gamma) := 1 - D\left(\frac{\gamma_1^2}{I_1 + D} + \frac{\gamma_2^2}{I_2 + D}
     + \frac{\gamma_3^2}{I_3 + D}\right),$$
   the matrix determinant lemma gives
   $$\det(A_\gamma) = (I_1 + D)(I_2 + D)(I_3 + D)\,\Delta(\gamma).$$
   On the unit sphere $\|\gamma\|^2 = 1$, $\Delta(\gamma)$ rewrites as the convex combination
   $$\Delta(\gamma) = \frac{I_1}{I_1 + D}\gamma_1^2 + \frac{I_2}{I_2 + D}\gamma_2^2
     + \frac{I_3}{I_3 + D}\gamma_3^2 \ge \min_i \frac{I_i}{I_i + D} > 0.$$
3. **Sherman–Morrison inverse:** Whenever $J_i \neq 0$ and $\Delta(\gamma) \neq 0$, the angular
   velocity is recovered explicitly from $(K, \gamma)$ by
   $$\omega = A_\gamma^{-1} K = J^{-1} K + \frac{D}{\Delta(\gamma)} (J^{-1} K \cdot \gamma)\, J^{-1}\gamma.$$

### 2. Equations of motion and all four first integrals (§1)

Eliminating the horizontal reaction force by taking moments about the instantaneous point of
contact yields Chaplygin's closed system on $\mathbb{R}^3 \times \mathbb{R}^3$:
$$\dot{K} = K \times \omega, \qquad \dot{\gamma} = \gamma \times \omega, \qquad K = A_\gamma \omega.$$
Along every solution with $\|\gamma(0)\|^2 = 1$, four scalar quantities are conserved:

1. **Geometric (unit-sphere) integral:** $\frac{d}{dt}\|\gamma\|^2 = 2\gamma \cdot (\gamma \times \omega) = 0$.
2. **Total angular momentum squared:** $\frac{d}{dt}\|K\|^2 = 2K \cdot (K \times \omega) = 0$.
3. **Area (vertical angular momentum) integral:**
   $\frac{d}{dt}(K \cdot \gamma) = (K \times \omega) \cdot \gamma + K \cdot (\gamma \times \omega) = 0$.
4. **Kinetic energy:** $E = \frac{1}{2} K \cdot \omega = \frac{1}{2}\bigl(I_1\omega_1^2 + I_2\omega_2^2 + I_3\omega_3^2 + D\|\omega \times \gamma\|^2\bigr)$.
   Because $A_\gamma$ depends on time through $\gamma(t)$, differentiating $2E = K \cdot \omega$
   two ways gives a remarkably short proof of $\dot{E} = 0$:
   - From $\dot{K} = K \times \omega \perp \omega$: $\frac{d}{dt}(K \cdot \omega) = K \cdot \dot{\omega}$.
   - From $\dot{\gamma} = \gamma \times \omega \perp \omega$ (so $\frac{d}{dt}(\omega \cdot \gamma) = \dot{\omega} \cdot \gamma$):
     $\frac{d}{dt}\bigl(I\omega \cdot \omega + D(\|\omega\|^2 - (\omega\cdot\gamma)^2)\bigr) = 2 K \cdot \dot{\omega}$.
   Equating the two expressions yields $K \cdot \dot{\omega} = 2 K \cdot \dot{\omega}$, hence
   $K \cdot \dot{\omega} = 0$ and $\dot{E} = 0$.

### 3. Chaplygin's invariant measure and non-Hamiltonian divergence (§2)

Write the six-dimensional vector field $X(K, \gamma) = \bigl(F(K, \gamma),\, G(K, \gamma)\bigr)$
with $F(K, \gamma) = K \times A_\gamma^{-1} K$ and $G(K, \gamma) = \gamma \times A_\gamma^{-1} K$.
Setting $a_i = 1 / (I_i + D)$:

- **Zero $K$-divergence:** Because $M(\gamma) = A_\gamma^{-1}$ is symmetric,
  $$\operatorname{div}_K F = \sum_{i=1}^3 \frac{\partial (K \times M K)_i}{\partial K_i}
    = \sum_{i,j,l} \varepsilon_{ijl} K_j M_{li} = 0.$$
- **Nonzero $\gamma$-divergence:** Direct differentiation of $G = \gamma \times A_\gamma^{-1} K$
  yields
  $$\operatorname{div}_\gamma G
    = \frac{D}{\Delta(\gamma)}\Bigl(
        a_1(a_3 - a_2) K_1 \gamma_2 \gamma_3
      + a_2(a_1 - a_3) K_2 \gamma_3 \gamma_1
      + a_3(a_2 - a_1) K_3 \gamma_1 \gamma_2\Bigr).$$
  Whenever $D > 0$ and $I_1, I_2, I_3$ are not all equal, $\operatorname{div} X$ is strictly
  nonzero at unit-sphere states (e.g., if $I_2 \neq I_3$, at $K = e_1$,
  $\gamma = (0, 1/\sqrt{2}, 1/\sqrt{2})$), showing that the Chaplygin sphere does **not**
  preserve standard Lebesgue volume in $(K, \gamma)$ coordinates.
- **Chaplygin's invariant measure:** Comparing with $\nabla_\gamma \Delta = (-2 D a_1 \gamma_1,
  -2 D a_2 \gamma_2, -2 D a_3 \gamma_3)$ gives the exact identity
  $$\operatorname{div}_{(K, \gamma)} X = \frac{1}{2\Delta(\gamma)} \bigl(\nabla_\gamma \Delta \cdot G\bigr).$$
  Setting $\mu(\gamma) := \Delta(\gamma)^{-1/2} = 1 / \sqrt{\Delta(\gamma)}$, we have
  $\nabla_\gamma \mu = -\frac{\mu}{2\Delta}\nabla_\gamma \Delta$, and therefore
  $$\operatorname{div}_{(K, \gamma)}\bigl(\mu(\gamma)\, X(K, \gamma)\bigr)
    = \mu\,\operatorname{div} X + \nabla_\gamma \mu \cdot G = 0$$
  identically. Along any trajectory, this reads $\frac{d}{dt}\log\mu(\gamma(t)) +
  \operatorname{div} X(K(t), \gamma(t)) = 0$.

### 4. Special cases and steady rotations

- **Euler rigid-body limit ($D = 0$):** $K = I\omega$, $\Delta \equiv 1$, $\mu \equiv 1$,
  $\operatorname{div} X \equiv 0$, and Chaplygin's equations reduce verbatim to Euler's
  classical equations $I_1\dot{\omega}_1 = (I_2 - I_3)\omega_2\omega_3$ (and cyclic).
- **Steady vertical rotations:** For every spin rate $\Omega \in \mathbb{R}$ and each principal
  axis $e_k$, $\omega(t) \equiv \Omega e_k$, $\gamma(t) \equiv e_k$ is an exact equilibrium with
  $K = (I_k \Omega) e_k$ and $E = \frac{1}{2} I_k \Omega^2$.
- **Dynamically symmetric ball ($I_1 = I_2 = I_3 = I_0$):** $\Delta(\gamma) = I_0 / (I_0 + D)$
  is constant on $S^2$, $\operatorname{div} X \equiv 0$, and along every trajectory on
  $\|\gamma(0)\|^2 = 1$, the body-frame angular velocity is strictly constant: $\omega(t) = \omega(0)$
  (while $\gamma$ precesses around $\omega(0)$ and
  $K(t) + D(\omega(0) \cdot \gamma(0))\gamma(t) = (I_0 + D)\omega(0)$).

### 5. Chaplygin's reducing multiplier & Borisov–Mamaev Hamiltonization on $K \cdot \gamma = 0$ (§2–§3)

Introduce the rescaled momentum variable and Chaplygin's reducing-multiplier time reparametrization
(Borisov & Mamaev 2001):
$$L := \Delta(\gamma)^{-1/2} K, \qquad d\tau = \Delta(\gamma)^{-1/2}\, dt \quad \Bigl(\frac{dt}{d\tau} = \Delta(\gamma)^{1/2}\Bigr).$$
Substituting $K = \Delta(\gamma)^{1/2} L$ into the kinetic energy $E = \frac{1}{2} K \cdot A_\gamma^{-1} K$
cancels all denominators $\Delta(\gamma)$ identically, yielding the polynomial **Borisov–Mamaev Hamiltonian**
$$H_{\mathrm{BM}}(L, \gamma) := \frac{1}{2} \Delta(\gamma)\,(L \cdot J^{-1} L) + \frac{1}{2} D\,(L \cdot J^{-1} \gamma)^2 = E,$$
with $\nabla_L H_{\mathrm{BM}} = \Delta(\gamma) A_\gamma^{-1} L = \Delta(\gamma)^{1/2} \omega$ and
$\nabla_\gamma H_{\mathrm{BM}} = -D(L \cdot J^{-1} L) J^{-1}\gamma + D(L \cdot J^{-1}\gamma) J^{-1} L$.

Comparing the time-rescaled Chaplygin vector field in $(L, \gamma)$ coordinates against the
canonical $\mathfrak{e}(3)$ Lie–Poisson Hamiltonian vector field
$$F_{\mathfrak{e}(3)}(L, \gamma) = L \times \nabla_L H_{\mathrm{BM}} + \gamma \times \nabla_\gamma H_{\mathrm{BM}},
  \qquad G_{\mathfrak{e}(3)}(L, \gamma) = \gamma \times \nabla_L H_{\mathrm{BM}},$$
yields the exact algebraic defect identity (where $\Delta(\gamma)$ cancels identically):
$$F_{\mathfrak{e}(3)}(L, \gamma) - F_{\mathrm{Chap}, L}(L, \gamma)
  = -D(L \cdot \gamma)\Bigl(a_2 a_3 (L \times \gamma)_1,\, a_3 a_1 (L \times \gamma)_2,\, a_1 a_2 (L \times \gamma)_3\Bigr).$$
Consequently:
- On the zero-area level $K \cdot \gamma = 0$ ($L \cdot \gamma = 0$), the rescaled Chaplygin system
  **coincides identically** with the canonical $\mathfrak{e}(3)$ Lie–Poisson Hamiltonian system for
  $H_{\mathrm{BM}}$ (`borisov_mamaev_hamiltonization`).
- The $\mathfrak{e}(3)$ flow conserves $H_{\mathrm{BM}}$, the two $\mathfrak{e}(3)$ Casimirs
  $\|\gamma\|^2$ and $L \cdot \gamma$, and (on $L \cdot \gamma = 0$) the fourth integral
  $\Delta(\gamma)\|L\|^2 = \|K\|^2$ (`borisov_mamaev_integrals`).
- Its genuine 6-dimensional phase-space divergence vanishes identically everywhere on $\mathbb{R}^6$:
  $\operatorname{div}_{(L, \gamma)}(F_{\mathfrak{e}(3)}, G_{\mathfrak{e}(3)}) = 0$
  (`borisov_mamaev_div_zero`).

### 6. Sphero-conical separation of variables & genus-2 hyperelliptic quadratures (§3)

For distinct ordered moments $0 < I_1 < I_2 < I_3$ and $J_i = I_i + D$, define Chaplygin's
weighted sphero-conical coordinates $(s_1, s_2)$ on the Poisson sphere $\|\gamma\|^2 = 1$ as the
two roots of
$$R(\gamma, s) := \frac{I_1 \gamma_1^2}{J_1 - s} + \frac{I_2 \gamma_2^2}{J_2 - s}
  + \frac{I_3 \gamma_3^2}{J_3 - s} = 0.$$
Under $\lambda = (s - D)^{-1}$, $R(\gamma, s) = -\lambda \sum_{i=1}^3 \frac{\gamma_i^2}{I_i^{-1} - \lambda}$,
so $\lambda_1, \lambda_2$ are the classical sphero-conical coordinates of $\gamma$ with inverse
inertia poles $(I_1^{-1}, I_2^{-1}, I_3^{-1})$. For generic $\gamma$ ($\gamma_1 \gamma_2 \gamma_3 \neq 0$),
the roots exist and strictly interlace: $D < J_1 < s_1 < J_2 < s_2 < J_3$ (`chaplyginR_exists_roots`).

1. **Inversion & $\Delta$-factorization:** On $\|\gamma\|^2 = 1$,
   $$\gamma_i^2 = \frac{\prod_{j \neq i} I_j}{(s_1 - D)(s_2 - D)} \cdot
     \frac{(J_i - s_1)(J_i - s_2)}{\prod_{j \neq i}(I_i - I_j)},
     \qquad
     \Delta(\gamma) = \frac{I_1 I_2 I_3}{J_1 J_2 J_3} \cdot \frac{s_1 s_2}{(s_1 - D)(s_2 - D)}.$$
2. **Orthogonal eigenbasis of $A_\gamma^{-1}|_{\gamma^\perp}$ & simultaneous diagonalization:**
   The tangential vectors $v(s_r) = \bigl(\frac{I_1 \gamma_1}{J_1 - s_r}, \frac{I_2 \gamma_2}{J_2 - s_r}, \frac{I_3 \gamma_3}{J_3 - s_r}\bigr)$
   form an orthogonal basis of $\gamma^\perp$ with $\|v(s_r)\|^2 = (s_r - D) R'(s_r)$ and satisfy the
   exact eigenvector identity $A_\gamma(v(s_r) - \gamma) = s_r v(s_r)$, i.e.,
   $$A_\gamma^{-1} v(s_r) = s_r^{-1}\bigl(v(s_r) - \gamma\bigr).$$
   On $K \cdot \gamma = 0$, this simultaneously diagonalizes $\|K\|^2 = k^2$ and $2E = K \cdot A_\gamma^{-1} K = h$:
   $$\frac{(K \cdot v_1)^2}{\|v_1\|^2} = \frac{s_1(h s_2 - k^2)}{s_2 - s_1},
     \qquad
     \frac{(K \cdot v_2)^2}{\|v_2\|^2} = \frac{s_2(k^2 - h s_1)}{s_2 - s_1}.$$
3. **Separated genus-2 hyperelliptic ODEs & Abel–Jacobi quadratures:**
   Differentiating $R(\gamma(t), s_r(t)) = 0$ along Chaplygin's flow yields (`chaplygin_separation`,
   `chaplygin_separation_rescaled`):
   $$(s_1 - s_2)^2 \Delta(\gamma)\left(\frac{ds_r}{dt}\right)^2
     = (s_1 - s_2)^2 \left(\frac{ds_r}{d\tau}\right)^2
     = \Phi_{\mathrm{Chap}}(s_r) \qquad (r = 1, 2),$$
   where $\Phi_{\mathrm{Chap}}(s)$ is the exact degree-6 genus-2 hyperelliptic polynomial
   $$\Phi_{\mathrm{Chap}}(s) := \frac{4}{J_1 J_2 J_3}\, s(s - D)(h s - k^2)(J_1 - s)(J_2 - s)(J_3 - s).$$
   Under the reciprocal change of variable $u = 1/s$ (with $a_i = J_i^{-1}$), this transforms
   birationally into the degree-5 genus-2 polynomial
   $\Psi_{\mathrm{Chap}}(u) = 4(1 - D u)(k^2 u - h)(a_1 - u)(a_2 - u)(a_3 - u) = \Phi_{\mathrm{Chap}}(s)/s^6$
   (`chaplyginPoly5_inv`), and the canonical holomorphic 1-forms linearize the rescaled flow into
   Abel–Jacobi quadratures (`chaplygin_abel_jacobi_quadrature`):
   $$\frac{ds_1}{\pm\sqrt{\Phi_{\mathrm{Chap}}(s_1)}} + \frac{ds_2}{\pm\sqrt{\Phi_{\mathrm{Chap}}(s_2)}} = 0,
     \qquad
     \frac{s_1\, ds_1}{\pm\sqrt{\Phi_{\mathrm{Chap}}(s_1)}} + \frac{s_2\, ds_2}{\pm\sqrt{\Phi_{\mathrm{Chap}}(s_2)}} = d\tau.$$

## What the Lean file proves

| Paper | Lean declaration | Status |
|---|---|---|
| §1 — Rolling momentum `I ω + D(γ × (ω × γ))` | `contactMomentum_eq_cross` | proved |
| §1 — Symmetry & positive definiteness of `A_γ` | `contactOperator_symmetric`, `contactOperator_posDef` | proved |
| §1 — Convex-combination formula & positivity of `Δ(γ)` | `chaplyginDelta_eq_weighted_sum`, `chaplyginDelta_pos` | proved |
| §1 — Exact determinant `det(A_γ) = J₁ J₂ J₃ Δ(γ)` | `chaplygin_det_formula` | proved |
| §1 — Explicit Sherman–Morrison inverse `A_γ⁻¹` | `chaplygin_inverse_formula` | proved |
| §1 — Geometric integral `‖γ(t)‖² = ‖γ(0)‖²` | `geometric_integral_hasDerivAt`, `geometric_integral_conserved` | proved |
| §1 — Angular momentum squared `‖K(t)‖² = ‖K(0)‖²` | `momentum_sq_hasDerivAt`, `momentum_sq_conserved` | proved |
| §1 — Area integral `K(t) · γ(t) = K(0) · γ(0)` | `area_integral_hasDerivAt`, `area_integral_conserved` | proved |
| §1 — Kinetic energy `E(t) = E(0)` | `energy_hasDerivAt`, `energy_conserved`, `chaplygin_four_first_integrals` | proved |
| §2 — Exact vanishing of `div_K(K × A_γ⁻¹ K)` | `chaplygin_divK_eq_zero` | proved |
| §2 — Explicit `γ`-divergence & gradient identity | `chaplygin_divG_formula`, `chaplygin_phaseDiv_eq_half_grad_delta` | proved |
| §2 — Chaplygin's invariant measure `div(Δ^(-1/2) X) = 0` | `chaplygin_invariant_measure_div_zero` | proved |
| §2 — Orbital Liouville equation `d/dt log μ + div X = 0` | `chaplygin_orbital_liouville` | proved |
| §2 — Non-Hamiltonianity `div X ≠ 0` on `S²` | `chaplygin_non_hamiltonian_div_ne_zero` | proved |
| Special cases — Euler limit `D = 0` | `euler_limit_equations`, `euler_limit_phaseDiv_zero` | proved |
| Special cases — Steady principal-axis rotations | `steady_rotation_e₁`, `steady_rotation_e₂`, `steady_rotation_e₃` | proved |
| Special cases — Dynamically symmetric ball | `symmetric_ball_chaplyginDelta`, `symmetric_ball_phaseDiv_zero`, `symmetric_ball_omega_const`, `symmetric_ball_contactMomentum_eq` | proved |
| §2–§3 — Borisov–Mamaev Hamiltonian `H_BM(Δ^(-1/2) K, γ) = E` | `borisovMamaevH_eq_kineticEnergy`, `hasDerivAt_borisovMamaevH_L`, `hasDerivAt_borisovMamaevH_G` | proved |
| §2–§3 — Exact defect & `e(3)` Hamiltonization on `K · γ = 0` | `borisov_mamaev_defect_identity`, `chaplygin_rescaled_eq_e3_on_zero_area`, `borisov_mamaev_hamiltonization` | proved |
| §2–§3 — `e(3)` first integrals & 6D Liouville divergence `div = 0` | `borisov_mamaev_integrals`, `borisov_mamaev_div_zero` | proved |
| §3 — Standard sphero-conical inversion & Vieta identities | `spheroConical_K_sq`, `spheroConical_weighted_K_sq`, `chaplyginR_eq_spheroConical` | proved |
| §3 — Root interlacing, inversion & `Δ` factorization | `chaplyginR_exists_roots`, `chaplygin_spheroConical_gamma_sq`, `chaplyginDelta_spheroConical`, `chaplyginRDeriv_spheroConical` | proved |
| §3 — Orthogonal eigenbasis & simultaneous diagonalization | `chaplygin_eigenvec_contactInv`, `chaplygin_eigenbasis_orthogonal`, `chaplygin_diagonalization` | proved |
| §3 — Genus-2 hyperelliptic separation & Abel–Jacobi quadratures | `chaplyginPoly5_inv`, `chaplygin_separation`, `chaplygin_separation_rescaled`, `chaplygin_abel_jacobi_quadrature` | proved |

## How the formal statements match the paper

- **Genuine calculus divergence:** Rather than hard-coding an algebraic expression for
  divergence, `divK`, `divG`, and `phaseDiv` are defined directly via Mathlib's `deriv` along
  the six coordinate slices of $(K, \gamma)$ or $(L, \gamma) \in \mathbb{R}^3 \times \mathbb{R}^3$.
  All divergence identities—including `chaplygin_invariant_measure_div_zero`,
  `chaplygin_non_hamiltonian_div_ne_zero`, and the Liouville volume-preservation theorem
  `borisov_mamaev_div_zero`—are proved by genuine differentiation.
- **No redundant smoothness hypothesis on $\omega$:** `ChaplyginSphereAt` only assumes
  differentiability of $K(t) = A_{\gamma(t)}\omega(t)$ and $\gamma(t)$ satisfying $\dot{K} =
  K \times \omega$, $\dot{\gamma} = \gamma \times \omega$. Differentiability of $\omega(t)$
  (`omega_differentiableAt_of_chaplyginSphereAt`) is deduced automatically from the
  Sherman–Morrison inverse whenever $\Delta(\gamma(t)) \neq 0$, which is guaranteed on the unit
  sphere by `chaplyginDelta_pos`.
- **Conceptual eigenbasis proof of §3 separation:** Rather than expanding high-degree rational
  functions blindly, `chaplygin_separation` proves separation geometrically via the exact
  eigenvector identity $A_\gamma(v(s_r) - \gamma) = s_r v(s_r)$, simultaneous diagonalization of
  $\|K\|^2$ and $2E$ on $\gamma^\perp$, and exact factorization of $\Delta(\gamma)$ and $R'(s_r)$.
  Every declaration compiles with zero `sorry` and only the standard Lean axioms.
