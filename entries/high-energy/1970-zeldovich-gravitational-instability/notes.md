## Background

In 1970, Ya. B. Zel'dovich published a six-page paper in *Astronomy and Astrophysics*
(*Astron. Astrophys.* **5**, 84–89; accompanied by an expanded Russian version in *Astrofizika*
**6**, 319–335) that transformed the theory of cosmological structure formation. Whereas the
classical Jeans–Lifshitz linear perturbation theory broke down as soon as the fractional density
contrast $\delta = (\rho - \bar{\rho})/\bar{\rho}$ approached unity, Zel'dovich shifted from the
Eulerian to the **Lagrangian** description of a pressureless self-gravitating fluid ("dust") in an
expanding Friedmann–Lemaître–Robertson–Walker (FLRW) universe.

Zel'dovich's key ansatz extrapolates the linear growing-mode displacement into the nonlinear regime:
each fluid element labeled by its comoving Lagrangian coordinate $\mathbf{q} \in \mathbb{R}^3$
moves according to
$$\mathbf{x}(\mathbf{q}, t) = a(t)\bigl(\mathbf{q} - b(t)\,\nabla_{\mathbf{q}}\Phi(\mathbf{q})\bigr),$$
where $a(t)$ is the cosmic scale factor, $b(t)$ is the linear cosmological growing mode, and
$\Phi(\mathbf{q})$ is the initial velocity/displacement potential. Because the deformation tensor
$H_{ij}(\mathbf{q}) = \partial^2\Phi / \partial q_i \partial q_j$ is real symmetric, it can be
diagonalized locally with principal eigenvalues $\lambda_1 \ge \lambda_2 \ge \lambda_3$. Mass
conservation then predicts that in generic collapse ($\lambda_1 > 0$, $\lambda_1 > \lambda_2 \ge \lambda_3$),
the first singularity occurs at $b_c = 1/\lambda_1$ along a **single** principal axis while the
two transverse axes remain uncollapsed—flattening matter into dense, two-dimensional caustics now
universally known as **Zel'dovich pancakes**.

Remarkably, Zel'dovich also showed (§2) that for **one-dimensional** plane-parallel perturbations,
this ansatz is not an approximation at all: up to the moment of first shell crossing, it is an
**exact** nonlinear solution of the full coupled cosmological Euler–Poisson equations. In rescaled
time $b(t)$, the dynamics reduces to the inviscid Burgers equation, which later inspired the
Gurbatov–Saichev–Shandarin **adhesion model** and the modern cosmic-web theory of sheets, filaments,
nodes, and voids.

Because the 1970 paper is still in copyright, this entry hosts no original text or translation; it
provides mathematical notes and a complete Lean 4 formalization of the 3D deformation/pancake
theory, the exact 1D Euler–Poisson solution and Einstein–de Sitter growth modes, and the inviscid
Burgers / adhesion action principle.

## Mathematical summary

### 1. 3D Zel'dovich Lagrangian mapping, deformation tensor, and pancake collapse

Let $H \in \mathbb{R}^{3 \times 3}$ be the real symmetric deformation tensor ($H^T = H$) at a
Lagrangian point $\mathbf{q}$, representing the Hessian $\partial^2\Phi/\partial q_i\partial q_j$
of the initial potential. The comoving Jacobian matrix of the Lagrangian-to-Eulerian map
$\mathbf{r}(\mathbf{q}, t) = \mathbf{q} - b(t)\nabla\Phi(\mathbf{q})$ is
$$J(b, H) = I - b H.$$

1. **Exact eigenvalue product formula:** By the real spectral theorem, there exists an orthogonal
   matrix $U$ ($U^T U = U U^T = I$) such that $U^T H U = \operatorname{diag}(\lambda_1, \lambda_2, \lambda_3)$.
   Hence $U^T (I - b H) U = \operatorname{diag}(1 - b\lambda_1, 1 - b\lambda_2, 1 - b\lambda_3)$,
   giving Zel'dovich's exact Jacobian determinant and density formula:
   $$\det(I - b H) = \prod_{i=1}^3 (1 - b \lambda_i), \qquad
     \rho(b) = \frac{\bar{\rho}}{(1 - b\lambda_1)(1 - b\lambda_2)(1 - b\lambda_3)}.$$
2. **Linear perturbation recovery:** Differentiating $\det(I - b H)^{-1}$ at $b = 0$ shows
   $$\lim_{b \to 0} \frac{\rho(b)/\bar{\rho} - 1}{b} = \lambda_1 + \lambda_2 + \lambda_3 = \operatorname{Tr}(H) = \Delta\Phi,$$
   recovering the exact linear Jeans–Lifshitz density contrast $\delta = b(t)\Delta\Phi + O(b^2)$.
3. **Pancake blow-up and generic 2D sheet collapse:** Suppose $H$ has a unique largest positive
   eigenvalue $\lambda_{i_0} > 0$ ($\lambda_j < \lambda_{i_0}$ for $j \neq i_0$), and set the
   critical growth factor $b_c = 1/\lambda_{i_0}$ with principal unit eigenvector $\mathbf{v}_0$:
   - For all $b \in [0, b_c)$, $\det(I - b H) > 0$ and $I - b H$ is invertible (no shell crossing).
   - As $b \to b_c^-$, the density diverges: $\rho(b) \to +\infty$.
   - At $b = b_c$, the two transverse eigenvalues $1 - b_c \lambda_j > 0$ ($j \neq i_0$) stay
     strictly positive, $\operatorname{rank}(I - b_c H) = 2$, and $\ker(I - b_c H) = \mathbb{R}\mathbf{v}_0$
     is one-dimensional. Thus a generic 3D fluid element collapses along a single axis into a
     two-dimensional **Zel'dovich pancake (sheet)**, rather than a 1D filament or 0D point.
4. **Void asymptotics:** When all $\lambda_i \le 0$, $\det(I - b H) \ge 1$ for all $b \ge 0$, so
   shell crossing never occurs and $0 < \rho(b) \le \bar{\rho}$. When all $\lambda_i < 0$, the void
   empties out with exact inverse-cubic scaling:
   $$\frac{\rho(b)}{\bar{\rho}} \le \frac{1}{(-\lambda_1)(-\lambda_2)(-\lambda_3)\,b^3}, \qquad
     \lim_{b \to +\infty} b^3 \frac{\rho(b)}{\bar{\rho}} = \frac{1}{(-\lambda_1)(-\lambda_2)(-\lambda_3)}, \qquad
     \lim_{b \to +\infty} \frac{\rho(b)}{\bar{\rho}} = 0.$$

### 2. Global 1D invertibility and exact nonlinear cosmological Euler–Poisson solution

Consider the 1D comoving Zel'dovich map $r(q, t) = q - b(t)\psi(q)$ (where $\psi = \Phi'$), with
physical position $x(q, t) = a(t) r(q, t)$, Hubble parameter $H(t) = \dot{a}/a$, peculiar velocity
$u_{\mathrm{pec}}(q, t) = -a(t)\dot{b}(t)\psi(q)$, physical velocity
$v(q, t) = \partial x/\partial t = H(t) x(q, t) + u_{\mathrm{pec}}(q, t)$, density
$\rho(q, t) = \bar{\rho}(t) / (1 - b(t)\psi'(q))$ (with $\bar{\rho}(t)a(t)^3 = \rho_0$), and
peculiar gravitational acceleration $g(q, t) = -4\pi G \bar{\rho}(t) a(t) b(t)\psi(q)$.

1. **Global 1D diffeomorphism before shell crossing:** If $\psi'(q) \le M$ for all $q \in \mathbb{R}$
   and $b \ge 0$ satisfies $b M < 1$, then $\partial r/\partial q = 1 - b\psi'(q) \ge 1 - b M > 0$
   uniformly. By the Mean Value and Intermediate Value theorems, $q \mapsto q - b\psi(q)$ is
   strictly increasing and globally **bijective** on $\mathbb{R}$.
2. **Exact 1D continuity equation:** Along every particle trajectory ($q = \text{const}$),
   $$\frac{d}{dt}\Bigl[\rho(q, t)\,a(t)^3\,(1 - b(t)\psi'(q))\Bigr] = 0.$$
   Inverting $r = q - b(t)\psi(q)$ to $q = q_{\mathrm{inv}}(r, t)$ and setting
   $\rho_E(r, t) = \rho(q_{\mathrm{inv}}(r, t), t)$, $u_E(r, t) = u_{\mathrm{pec}}(q_{\mathrm{inv}}(r, t), t)$,
   implicit differentiation yields the exact nonlinear Eulerian cosmological continuity equation:
   $$\frac{\partial \rho_E}{\partial t} + 3 H(t)\,\rho_E + \frac{1}{a(t)}\frac{\partial (\rho_E u_E)}{\partial r} = 0.$$
3. **Exact 1D Euler momentum equation:** Whenever $b(t)$ satisfies the linear cosmological growth ODE
   $$a(t)\ddot{b}(t) + 2\dot{a}(t)\dot{b}(t) = 4\pi G \bar{\rho}(t) a(t) b(t)
     \qquad\Longleftrightarrow\qquad
     \ddot{b} + 2 H \dot{b} - 4\pi G \bar{\rho}\,b = 0,$$
   the physical trajectory and peculiar velocity satisfy the exact nonlinear Euler equations:
   $$\frac{\partial^2 x}{\partial t^2} = \frac{\ddot{a}(t)}{a(t)}\,x(q, t) + g(q, t), \qquad
     \frac{d u_{\mathrm{pec}}}{dt} + H(t)\,u_{\mathrm{pec}} = g(q, t).$$
4. **Exact 1D Poisson equation:** Applying the inverse-function derivative
   $\partial q_{\mathrm{inv}}/\partial r = (1 - b(t)\psi'(q))^{-1}$ to
   $g_E(r, t) = g(q_{\mathrm{inv}}(r, t), t)$ yields identically
   $$\frac{1}{a(t)}\frac{\partial g_E}{\partial r}
     = -4\pi G \bar{\rho}(t)\,\frac{b(t)\psi'(q)}{1 - b(t)\psi'(q)}
     = -4\pi G\bigl(\rho(q, t) - \bar{\rho}(t)\bigr).$$
5. **Einstein–de Sitter power-law growth modes:** For the flat dust universe
   $a(t) = (t/t_0)^{2/3}$ and $4\pi G \bar{\rho}(t) = 2/(3 t^2)$ ($t, t_0 > 0$), background mass
   conservation $\bar{\rho}(t)a(t)^3 = \bar{\rho}(t_0)$ holds identically, and both the growing
   mode $b_+(t) = (t/t_0)^{2/3}$ and the decaying mode $b_-(t) = (t/t_0)^{-1}$ solve the growth
   ODE exactly.

### 3. Inviscid Burgers equation, shock formation, and adhesion convexity

1. **Inviscid Burgers equation & characteristics:** Reparameterizing time by the growing mode $b$,
   each particle moves inertially along the straight characteristic $r(b) = q - b\psi(q)$ with
   constant velocity $dr/db = -\psi(q)$. Before shell crossing, the Eulerian velocity
   $v_b(r, b) = -\psi(q_{\mathrm{inv}}(r, b))$ satisfies the exact **inviscid Burgers equation**
   $$\frac{\partial v_b}{\partial b} + v_b \frac{\partial v_b}{\partial r} = 0,$$
   while at a compression maximum $\psi'(q_0) = M > 0$ the Eulerian velocity gradient
   $-M/(1 - b M)$ blows up to $-\infty$ as $b \to (1/M)^-$.
2. **Velocity-potential convexity & unique adhesion action minimizer:** For $\Phi' = \psi$ with
   $\psi' \le M$ and $0 \le b$, $b M < 1$, the modified Lagrangian potential
   $S(q) = \tfrac{1}{2} q^2 - b\Phi(q)$ has strictly increasing derivative $S'(q) = q - b\psi(q)$
   and is **strictly convex** on $\mathbb{R}$. Equivalently, for every Eulerian position
   $r \in \mathbb{R}$, the adhesion / Hopf–Lax action
   $$A(q; r, b) = \tfrac{1}{2} q^2 - b\Phi(q) - r q$$
   has a **unique global minimizer** $q^* \in \mathbb{R}$, characterized by $q^* - b\psi(q^*) = r$.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Orthogonal diagonalization $U^T (I - b H) U = \operatorname{diag}(1 - b\lambda_i)$ | `zeldovichMatrix_conj_diag` | proved |
| Exact eigenvalue product $\det(I - b H) = \prod_i (1 - b\lambda_i)$ | `zeldovich_jacobian_eigenvalues` | proved |
| Matrix vs. principal-axis density agreement & trace identity $\operatorname{Tr}(H) = \sum \lambda_i$ | `zeldovichMatrixDensity_eq_eigenvalues`, `zeldovich_trace_eigenvalues` | proved |
| Density positivity & Jacobian invertibility before shell crossing | `zeldovich_density_pos`, `zeldovich_jacobian_pos_of_lt_crit` | proved |
| Linear perturbation recovery $(\rho/\bar{\rho} - 1)/b \to \lambda_1 + \lambda_2 + \lambda_3 = \operatorname{Tr}(H)$ | `zeldovich_linear_limit`, `zeldovich_matrix_linear_limit` | proved |
| Zel'dovich pancake density blow-up $\rho(b) \to +\infty$ as $b \to (1/\lambda_1)^-$ | `zeldovich_pancake_blowup` | proved |
| Generic 2D sheet collapse ($\operatorname{rank}(I - b_c H) = 2$, $\ker = \mathbb{R}\mathbf{v}_0$, $\rho \to +\infty$) | `zeldovich_sheet_collapse` | proved |
| Void no-shell-crossing ($0 < \rho(b) \le \bar{\rho}$), cubic decay $O(b^{-3})$, and $\rho/\bar{\rho} \to 0$ | `zeldovich_void_no_crossing`, `zeldovich_void_cubic_decay`, `zeldovich_void_tendsto_zero` | proved |
| Global 1D diffeomorphism before shell crossing (strictly increasing & bijective on $\mathbb{R}$) | `zeldovich1d_strictMono_bijective` | proved |
| Physical velocity decomposition $\partial x/\partial t = H x + u_{\mathrm{pec}}$ | `physPos1D_hasDerivAt` | proved |
| Exact 1D Lagrangian & Eulerian cosmological continuity equations | `zeldovich1d_continuity_exact`, `zeldovich1d_eulerian_continuity_exact` | proved |
| Exact 1D physical & peculiar Euler momentum equations | `zeldovich1d_euler_exact`, `zeldovich1d_peculiar_euler_exact` | proved |
| Exact 1D nonlinear cosmological Poisson equation $(1/a)\partial g/\partial r = -4\pi G(\rho - \bar{\rho})$ | `zeldovich1d_poisson_exact` | proved |
| Einstein–de Sitter power-law growth modes $b_+ = (t/t_0)^{2/3}$, $b_- = (t/t_0)^{-1}$ | `einstein_de_sitter_growth_mode` | proved |
| Exact 1D inviscid Burgers equation, characteristics & shock gradient blow-up | `zeldovich1d_inviscid_burgers`, `zeldovich1d_characteristics_const`, `zeldovich1d_burgers_gradient_blowup` | proved |
| Velocity-potential strict convexity & unique adhesion action minimizer | `zeldovich1d_potential_strictConvex`, `zeldovich1d_action_unique_minimizer` | proved |

## How the formal statements match the paper

- **Coordinate-free spectral diagonalization (Eqs. (1)–(7)):** Rather than assuming $H$ is already
  diagonal, `zeldovich_jacobian_eigenvalues` and `zeldovich_sheet_collapse` start from an arbitrary
  real symmetric `3 × 3` matrix (`H.IsHermitian`) and apply Mathlib's real spectral theorem
  (`hH.conjStarAlgAut_star_eigenvectorUnitary`) to deduce both the exact product formula and the
  geometric rank-2 / 1D-kernel characterization of generic pancake collapse along `hH.eigenvectorBasis i₀`.
- **Exactness of the 1D Euler–Poisson system (§2):** Both the Lagrangian form
  (`zeldovich1d_continuity_exact`, `zeldovich1d_euler_exact`) and the full Eulerian PDE forms
  (`zeldovich1d_eulerian_continuity_exact`, `zeldovich1d_poisson_exact`) are verified using
  `HasDerivAt` and local inverse-function differentiation, demonstrating mathematically why the
  Zel'dovich ansatz is exact in 1D prior to first shell crossing.
- **Burgers / adhesion bridge:** The inviscid Burgers equation (`zeldovich1d_inviscid_burgers`) and
  strict convexity of $S(q) = q^2/2 - b\Phi(q)$ (`zeldovich1d_potential_strictConvex`,
  `zeldovich1d_action_unique_minimizer`) connect Zel'dovich's 1970 Lagrangian mapping directly to
  the Hopf–Lax variational principle that governs post-caustic pancake sticking in the adhesion
  approximation.
