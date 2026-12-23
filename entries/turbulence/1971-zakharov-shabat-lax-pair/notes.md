## Background

In 1971, V. E. Zakharov and A. B. Shabat published a landmark paper in *Zhurnal
Eksperimental'noi i Teoreticheskoi Fiziki* (vol. 61, no. 1, pp. 118–134; English translation in
*Soviet Physics JETP* **34** (1972), no. 1, 62–69) that proved the **complete integrability** of
the one-dimensional focusing cubic nonlinear Schrödinger (NLS) equation
$$i \partial_t \psi + \partial_{xx} \psi + 2 |\psi|^2 \psi = 0,$$
governing both stationary two-dimensional self-focusing of laser beams in Kerr media and
one-dimensional self-modulation of nonlinear wave envelopes in plasmas, optics, and deep water.

Prior to 1971, the Inverse Scattering Transform (IST) discovered by Gardner, Greene, Kruskal, and
Miura (1967) and placed in operator form by Lax (1968) was known only for the Korteweg–de Vries
(KdV) equation via the self-adjoint scalar Schrödinger operator $-\partial_{xx} + u$. It was
widely wondered whether KdV was an isolated miracle. Zakharov and Shabat shattered that doubt by
introducing a **non-self-adjoint $2 \times 2$ Dirac-type linear spectral problem** — the
**Zakharov–Shabat system** — whose compatibility with an auxiliary temporal evolution is
equivalent to the focusing cubic NLS. This single breakthrough launched the modern theory of
integrable PDEs (immediately generalized into the AKNS hierarchy of Ablowitz, Kaup, Newell, and
Segur in 1973–1974), demonstrating that the IST extends far beyond KdV and revealing the exact
soliton spectrum, infinite tower of conservation laws, and elastic $N$-soliton scattering of the
NLS equation.

Because the paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the $2 \times 2$ zero-curvature
representation (for both focusing and defocusing NLS), the spectral symmetries and
self-adjointness dichotomy, isospectrality, the Riccati recursion and first four explicit local
and global conservation laws, and the exact 1-soliton with its $L^2$ bound-state eigenfunction
and spectral trace formulas.

## What the paper does

### 1. Exact $2 \times 2$ Zakharov–Shabat Zero-Curvature Representation (§1)

For a complex wave envelope $\psi(x, t)$ and spectral parameter $\lambda \in \mathbb{C}$,
Zakharov and Shabat introduce the linear $2 \times 2$ auxiliary system
$$\partial_x v = U(\lambda, \psi)\, v, \qquad \partial_t v = V(\lambda, \psi, \psi_x)\, v,$$
with traceless ($\mathfrak{sl}(2, \mathbb{C})$) matrices
$$U(\lambda, \psi) = \begin{pmatrix} -i \lambda & \psi \\ -\bar{\psi} & i \lambda \end{pmatrix}, \qquad
  V(\lambda, \psi, \psi_x) = \begin{pmatrix}
    -2 i \lambda^2 + i |\psi|^2 & 2 \lambda \psi + i \psi_x \\
    -2 \lambda \bar{\psi} + i \bar{\psi}_x & 2 i \lambda^2 - i |\psi|^2
  \end{pmatrix}.$$
Computing the zero-curvature (Frobenius compatibility) matrix $\partial_t U - \partial_x V + [U, V]$
yields the exact algebraic identity
$$\partial_t U - \partial_x V + [U, V]
  = \begin{pmatrix} 0 & -i R \\ -i \bar{R} & 0 \end{pmatrix},
  \qquad R := i \psi_t + \psi_{xx} + 2 |\psi|^2 \psi.$$
Consequently, the zero-curvature condition $\partial_t U - \partial_x V + [U, V] = 0$ holds for
all $\lambda \in \mathbb{C}$ (indeed, for any single $\lambda \in \mathbb{C}$) **if and only
if** $\psi$ satisfies the focusing cubic NLS $i \psi_t + \psi_{xx} + 2 |\psi|^2 \psi = 0$.

Replacing $-\bar{\psi}$ by $+\bar{\psi}$ in $U$ (passing from the $\mathfrak{su}(2)$ reduction
to the $\mathfrak{su}(1, 1)$ reduction) and reversing the sign of $|\psi|^2$ and $\bar{\psi}_x$
in $V$ gives the companion Lax pair $(U_{\mathrm{defoc}}, V_{\mathrm{defoc}})$ whose zero
curvature is equivalent to the **defocusing cubic NLS** $i \psi_t + \psi_{xx} - 2 |\psi|^2 \psi = 0$.

### 2. Spectral Symmetries, Self-Adjointness Dichotomy & Isospectrality (§§1–2)

The matrix structure of $U$ and $V$ encodes four fundamental structural properties:

1. **Tracelessness & Wronskian conservation:** $\operatorname{tr}(U) = \operatorname{tr}(V) = 0$,
   so by Liouville's formula the Wronskian $W(v, w) = v_0 w_1 - v_1 w_0$ of any two solutions of
   $v_x = U(\lambda, \psi) v$ is strictly independent of $x$ ($\partial_x W(v, w) = 0$).
2. **Antilinear involution symmetry:** The map $J(v_0, v_1) = (-\bar{v}_1, \bar{v}_0)$ maps
   solutions of both $v_x = U(\lambda) v$ and $v_t = V(\lambda) v$ at spectral parameter $\lambda$
   to solutions at the complex conjugate $\bar{\lambda}$. Since $W(v, J v) = |v_0|^2 + |v_1|^2$,
   any nonzero solution and its involution partner are linearly independent, and discrete
   eigenvalues appear in conjugate pairs $(\lambda, \bar{\lambda})$.
3. **Focusing vs. defocusing self-adjointness dichotomy:** Differentiating the spinor component
   densities along $v_x = U v$ yields two strikingly opposite identities:
   - **Defocusing ($\mathfrak{su}(1, 1)$):**
     $$\partial_x \bigl(|v_0|^2 - |v_1|^2\bigr) = 2 \operatorname{Im}(\lambda)\,\bigl(|v_0|^2 + |v_1|^2\bigr).$$
     Integrating over $\mathbb{R}$ for any decaying $L^2$ eigenfunction forces
     $\operatorname{Im}(\lambda) = 0$: the defocusing Zakharov–Shabat Dirac operator is formally
     **self-adjoint** and admits no non-real discrete eigenvalues (no bright solitons).
   - **Focusing ($\mathfrak{su}(2)$):**
     $$\partial_x \bigl(|v_0|^2 + |v_1|^2\bigr) = 2 \operatorname{Im}(\lambda)\,\bigl(|v_0|^2 - |v_1|^2\bigr).$$
     Here the Dirac operator is **non-self-adjoint**, permitting complex discrete eigenvalues
     $\lambda = \xi + i\eta$ ($\eta > 0$) whose $L^2$ bound states obey exact spinor component
     equipartition $\int_{\mathbb{R}} |v_0|^2\,dx = \int_{\mathbb{R}} |v_1|^2\,dx$.
4. **Isospectrality:** Along any NLS solution, if a nonzero joint eigenfunction $v(x, t)$
   satisfies $v_x = U(\lambda(t), \psi) v$ and $v_t = V(\lambda(t), \psi, \psi_x) v$ with
   compatible mixed partials $(v_x)_t = (v_t)_x$, then zero curvature cancels all field terms and
   leaves $\lambda'(t) \operatorname{diag}(-i, i) v = 0$, proving **$\lambda'(t) = 0$**: every
   discrete eigenvalue is an exact constant of motion under NLS evolution.

### 3. Riccati Recursion & Infinite Hierarchy of Conservation Laws (§2)

For any solution $v = (v_0, v_1)$ with $v_0 \neq 0$, the projective ratio $\Gamma := v_1 / v_0$
satisfies the complex **Zakharov–Shabat Riccati equation**
$$\Gamma_x = 2 i \lambda \Gamma - \bar{\psi} - \psi \Gamma^2$$
and its companion temporal Riccati ODE from $v_t = V v$. Along any focusing NLS solution, the
Riccati pair generates an exact one-parameter family of local conservation laws:
$$\partial_t (\psi \Gamma) = \partial_x \bigl(i |\psi|^2 + (2 \lambda \psi + i \psi_x)\Gamma\bigr).$$
Expanding $\Gamma(\lambda, x) \sim \sum_{n=0}^{\infty} c_n(x) / (2 i \lambda)^{n+1}$ as
$|\lambda| \to \infty$ gives the universal recursion
$$c_0 = \bar{\psi}, \qquad
  c_{n+1} = \partial_x c_n + \psi \sum_{j=0}^{n-1} c_j c_{n-1-j}, \qquad
  I_n := \psi c_n,$$
whose real/imaginary parts (after dropping total $x$-derivatives) produce the infinite tower of
polynomial conserved densities of the focusing cubic NLS:

1. **Mass / particle number:** $\rho_1 = |\psi|^2$, flux $J_1 = 2 \operatorname{Im}(\psi \bar{\psi}_x)$,
   $\partial_t \rho_1 = \partial_x J_1$.
2. **Momentum:** $\rho_2 = \operatorname{Im}(\bar{\psi} \psi_x)$, flux
   $J_2 = \operatorname{Re}(\bar{\psi} \psi_{xx}) - |\psi_x|^2 + |\psi|^4$,
   $\partial_t \rho_2 = \partial_x J_2$.
3. **Hamiltonian energy:** $\rho_3 = |\psi_x|^2 - |\psi|^4$, flux
   $J_3 = 2 \operatorname{Re}(\psi_t \bar{\psi}_x) = -2 \operatorname{Im}(\bar{\psi}_x \psi_{xx}) + 4 |\psi|^2 \operatorname{Im}(\bar{\psi}\psi_x)$,
   $\partial_t \rho_3 = \partial_x J_3$.
4. **Fourth higher-order integrable invariant** (absent in non-integrable NLS equations):
   $$\rho_4 = \operatorname{Im}(\bar{\psi}_x \psi_{xx}) - 3 |\psi|^2 \operatorname{Im}(\bar{\psi}\psi_x),$$
   $$J_4 = \operatorname{Re}(\bar{\psi}_x \psi_{xxx}) - |\psi_{xx}|^2 + 6 |\psi|^2 |\psi_x|^2
           - 3 |\psi|^2 \operatorname{Re}(\bar{\psi} \psi_{xx}) - 2 |\psi|^6, \qquad
     \partial_t \rho_4 = \partial_x J_4.$$

Under spatial decay of the fluxes as $x \to \pm\infty$, improper FTC yields global conservation
$\frac{d}{dt} \int_{\mathbb{R}} \rho_k(x, t)\,dx = 0$.

### 4. Exact 1-Soliton, Explicit Bound State & Spectral Trace Formulas (§3)

A single simple discrete eigenvalue $\lambda = \xi + i\eta$ in the upper half-plane ($\eta > 0$)
produces the exact 4-parameter moving **bright 1-soliton**
$$\psi(x, t) = 2\eta \operatorname{sech}\bigl(2\eta(x - x_0 + 4\xi t)\bigr)\,
  \exp\!\bigl(i(-2\xi x + 4(\eta^2 - \xi^2) t + \varphi_0)\bigr),$$
moving with constant velocity $-4\xi$, amplitude $2\eta$, and intensity
$|\psi(x, t)|^2 = 4\eta^2 \operatorname{sech}^2(\theta)$, where $\theta = 2\eta(x - x_0 + 4\xi t)$
and $\varphi = -2\xi x + 4(\eta^2 - \xi^2) t + \varphi_0$. At the discrete eigenvalue
$\lambda = \xi + i\eta$, the joint Lax system $v_x = U(\lambda, \psi) v$,
$v_t = V(\lambda, \psi, \psi_x) v$ has the exact $L^2$-normalizable bound-state eigenfunction
$$v(x, t) = \begin{pmatrix}
    e^{-\theta/2} \operatorname{sech}(\theta)\, e^{i \varphi / 2} \\
    -e^{\theta/2} \operatorname{sech}(\theta)\, e^{-i \varphi / 2}
  \end{pmatrix},$$
whose total density simplifies to $|v_0|^2 + |v_1|^2 = 2\operatorname{sech}(\theta)$, giving the
exact finite $L^2$ norm $\int_{\mathbb{R}} (|v_0|^2 + |v_1|^2)\,dx = \pi / \eta$ (equivalently
$1 / \eta$ for $\pi^{-1/2} v$) and exact spinor equipartition
$\int_{\mathbb{R}} |v_0|^2\,dx = \int_{\mathbb{R}} |v_1|^2\,dx = \pi / (2\eta)$.

Finally, integrating the first four conserved densities over $\mathbb{R}$ gives the exact
time-independent soliton charges
$$I_1 = 4\eta, \qquad I_2 = -8\xi\eta, \qquad
  I_3 = 16\xi^2\eta - \tfrac{16}{3}\eta^3, \qquad
  I_4 = 32\xi\eta(\eta^2 - \xi^2),$$
which match Zakharov–Shabat's universal **spectral trace formulas** in terms of the single
discrete eigenvalue $\lambda = \xi + i\eta$:
$$I_n = (-1)^{n-1}\,\frac{2^{n+1}}{n}\,\operatorname{Im}(\lambda^n) \qquad (n = 1, 2, 3, 4).$$

## What the Lean file proves

| Paper result | Lean declaration | Status |
|---|---|---|
| Exact $2 \times 2$ zero-curvature identity & focusing NLS equivalence (single $\lambda$, all $\lambda$, and `HasDerivAt`) | `zs_zero_curvature_exact`, `zs_zero_curvature_iff_nls`, `zs_zero_curvature_forall_iff_nls`, `zs_zero_curvature_hasDerivAt_iff_nls` | proved |
| Companion $\mathfrak{su}(1,1)$ zero-curvature identity & defocusing cubic NLS equivalence | `zs_defocusing_zero_curvature_exact`, `zs_defocusing_zero_curvature_iff` | proved |
| Tracelessness of $U, V$ & pointwise / global Wronskian conservation | `zs_trace_zero`, `zs_wronskian_conserved`, `zs_wronskian_const` | proved |
| Spatial & temporal involution symmetries $(v_0, v_1) \mapsto (-\bar{v}_1, \bar{v}_0)$ pairing $\lambda \leftrightarrow \bar{\lambda}$ | `zs_eigenfunction_symmetry`, `zs_eigenfunction_symmetry_t`, `zs_wronskian_with_involution` | proved |
| Focusing spinor equipartition & defocusing self-adjointness obstruction ($\operatorname{Im}\lambda = 0$) | `zs_focusing_norm_deriv`, `zs_focusing_bound_state_equipartition`, `zs_defocusing_norm_diff_deriv`, `zs_defocusing_no_nonreal_eigenvalues` | proved |
| Isospectrality of the Zakharov–Shabat flow ($\lambda'(t) = 0$) | `zs_isospectral_eigenvalue` | proved |
| Spatial & temporal Riccati ODEs and generating conservation law $\partial_t(\psi \Gamma) = \partial_x(\cdots)$ | `zs_riccati_ode`, `zs_riccati_t_ode`, `zs_riccati_conservation_law` | proved |
| Universal Riccati recursion $c_{n+1} = c_n' + \psi \sum c_j c_{n-1-j}$ & explicit densities $I_0..I_3$ | `zsRiccatiCoeff_recursion`, `zsConservedDensity_first_four` | proved |
| Exact local continuity equations $\partial_t \rho_k = \partial_x J_k$ for mass, momentum, energy & 4th invariant | `zs_conservation_mass`, `zs_conservation_momentum`, `zs_conservation_energy`, `zs_conservation_fourth` | proved |
| Global conservation $\frac{d}{dt} \int \rho_k\,dx = 0$ for mass, momentum, and energy under spatial decay | `zs_global_conservation_law`, `zs_global_mass_conserved`, `zs_global_momentum_conserved`, `zs_global_energy_conserved` | proved |
| Exact moving 1-soliton intensity profile & full focusing cubic NLS PDE certificate in $\mathbb{R}^2$ | `zsSoliton_normSq`, `zsSoliton_solves_nls` | proved |
| Explicit $L^2$ bound-state eigenfunction of both $v_x = U v$ and $v_t = V v$ at $\lambda = \xi + i\eta$ with exact $L^2$ norm & equipartition | `zs_1soliton_bound_state` | proved |
| Exact 1-soliton conserved charges $I_1..I_4$ & spectral trace formulas $(-1)^{n-1}(2^{n+1}/n)\operatorname{Im}(\lambda^n)$ | `zsSoliton_mass_energy`, `zsSoliton_trace_formulas` | proved |

## How the formal statements match the paper

- **Canonical normalization:** Zakharov and Shabat (1971, §1) write the focusing cubic NLS as
  $i u_t + u_{xx} + \kappa |u|^2 u = 0$ with $\kappa > 0$ (and set $\kappa = 2$ by rescaling the
  amplitude $u$, or equivalently absorb $\sqrt{\kappa / 2}$ into the off-diagonal potential of
  $U$). The formalization uses the canonical $\kappa = 2$ normalization
  $i \psi_t + \psi_{xx} + 2 |\psi|^2 \psi = 0$, matching the standard Zakharov–Shabat / AKNS
  matrix convention $U = \begin{pmatrix} -i\lambda & \psi \\ -\bar{\psi} & i\lambda \end{pmatrix}$.
- **Genuine `HasDerivAt` certificates:** All PDE compatibility statements
  (`zs_zero_curvature_hasDerivAt_iff_nls`, `zs_isospectral_eigenvalue`), Riccati ODEs and
  generating conservation laws (`zs_riccati_ode`, `zs_riccati_t_ode`,
  `zs_riccati_conservation_law`), all four local continuity equations (`zs_conservation_mass`,
  `zs_conservation_momentum`, `zs_conservation_energy`, `zs_conservation_fourth`), the 1-soliton
  solution (`zsSoliton_solves_nls`), and both $(x, t)$ Lax equations for its bound-state
  eigenfunction (`zs_1soliton_bound_state`) are verified with explicit Mathlib `HasDerivAt`
  witnesses.
- **Genuine Bochner integrals:** The bound-state $L^2$ norm $\int (|v_0|^2 + |v_1|^2)\,dx = \pi/\eta$
  (and normalized $1/\eta$), spinor component equipartition $\int |v_0|^2 = \int |v_1|^2 = \pi/(2\eta)$,
  global conservation laws, and all four 1-soliton charges $I_1, I_2, I_3, I_4$ are evaluated as
  genuine Mathlib Bochner integrals over $\mathbb{R}$ via improper FTC.

## To check

- Exact equation numbering and $\kappa$-normalization conventions (including the parameter
  $p = (1 - \kappa/2)$ in the original operator Lax form $i L_t = [L, A]$ versus the equivalent
  AKNS zero-curvature form $\partial_t U - \partial_x V + [U, V] = 0$) against the original 1971
  Russian print (*ZhETF* **61**:1, pp. 118–134).
