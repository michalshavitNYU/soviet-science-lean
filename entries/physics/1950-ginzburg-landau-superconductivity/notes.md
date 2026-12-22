## Background

In 1950, V. L. Ginzburg and L. D. Landau published «К теории сверхпроводимости» ("On the
theory of superconductivity") in *ZhETF* **20**, no. 12, 1064–1082—one of the cornerstones of
twentieth-century condensed-matter and field-theoretic physics (for which Ginzburg received the
2003 Nobel Prize in Physics alongside A. A. Abrikosov and A. J. Leggett, and which later
inspired the Anderson–Higgs mechanism in particle physics).

Building on Landau's general theory of second-order phase transitions (1937) and the London
phenomenological electrodynamics of superconductors (1935), Ginzburg and Landau introduced a
spatially varying **complex order parameter** $\psi(\mathbf{r})$ ("effective wave function of
superconducting electrons") coupled minimally to the electromagnetic vector potential
$\mathbf{A}(\mathbf{r})$. Minimizing the resulting gauge-invariant free-energy functional
yielded the coupled nonlinear **Ginzburg–Landau equations**, which resolved the longstanding
problem of the **surface energy** $\sigma_{ns}$ between normal and superconducting phases at the
critical field $H_c$.

Their analysis revealed a single dimensionless material constant—now called the
**Ginzburg–Landau parameter** $\kappa = \lambda / \xi$ (the ratio of the London magnetic
penetration depth $\lambda$ to the order-parameter coherence length $\xi$)—and established the
exact critical threshold
$$\kappa_c = \frac{1}{\sqrt{2}}$$
at which the normal–superconducting surface energy changes sign:
- For $\kappa < 1/\sqrt{2}$ (**Type I** superconductors), $\sigma_{ns} > 0$, favoring
  macroscopic normal/superconducting domains and a sharp Meissner transition at $H_c$.
- For $\kappa > 1/\sqrt{2}$ (**Type II** superconductors), $\sigma_{ns} < 0$, making a flat
  normal–superconducting boundary unstable and paving the way for A. A. Abrikosov's (1957)
  discovery of the quantized vortex lattice (mixed state).

Because the 1950 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of the homogeneous phase
transition, the exact 1D $\tanh$ domain-wall solution and energy, the coupled 1D equations and
first integral, the exact Bogomolny completion-of-squares proof of the $\kappa = 1/\sqrt{2}$
Type I / Type II threshold, and London–Meissner screening.

## Mathematical summary

### 1. Homogeneous free energy, spontaneous $U(1)$ symmetry breaking, and specific-heat jump (§1)

Near the critical temperature $T_c$, the spatially uniform Ginzburg–Landau free-energy density
(relative to the normal state) is
$$F(\psi) = \alpha |\psi|^2 + \frac{\beta}{2} |\psi|^4, \qquad \psi \in \mathbb{C}, \quad \beta > 0.$$

1. **$U(1)$ gauge invariance:** $F(e^{i\theta}\psi) = F(\psi)$ for every $\theta \in \mathbb{R}$.
2. **Normal phase ($\alpha \ge 0$):** $F(\psi) \ge 0$ for all $\psi \in \mathbb{C}$, with
   equality iff $\psi = 0$.
3. **Superconducting phase ($\alpha < 0$):** Completing the square gives the exact identity
   $$F(\psi) - \left(-\frac{\alpha^2}{2\beta}\right) = \frac{\beta}{2}\left(|\psi|^2 + \frac{\alpha}{\beta}\right)^2 \ge 0.$$
   Hence the global minimum is the **condensation energy** $F_{\min} = -\alpha^2 / (2\beta)$,
   attained precisely on the degenerate $U(1)$ circle $|\psi| = \psi_0 = \sqrt{-\alpha/\beta}$
   (spontaneous symmetry breaking).
4. **Thermodynamic critical field:** Defining $H_c = \sqrt{4\pi \alpha^2 / \beta}$ (Gaussian CGS
   units) gives the exact energy-balance identity
   $$-\frac{H_c^2}{8\pi} = -\frac{\alpha^2}{2\beta}.$$
5. **Second-order phase transition & Rutgers' formula:** Expanding $\alpha(T) = a (T - T_c)$
   ($a > 0$), the equilibrium free energy $F_s(T) = -a^2 (T - T_c)^2 / (2\beta)$ for $T < T_c$
   joins $F_n(T) = 0$ for $T \ge T_c$ continuously with continuous entropy
   $F_s'(T_c) = 0 = F_n'(T_c)$ (zero latent heat), while the specific heat $C = -T\,d^2 F / dT^2$
   jumps discontinuously at $T_c$ by
   $$\Delta C = C_s(T_c^-) - C_n(T_c^+) = \frac{a^2 T_c}{\beta} = \frac{T_c}{4\pi}\left(\frac{dH_c}{dT}\right)^2 > 0.$$

### 2. Coherence length and exact 1D $\tanh$ domain-wall solution (§§2–3)

In zero magnetic field, a real 1D order-parameter profile $\psi(x)$ (normalized to bulk
$|\psi| = 1$) obeys the dimensionless Ginzburg–Landau ODE with coherence length $\xi > 0$:
$$\xi^2 \psi''(x) = \psi(x)^3 - \psi(x).$$

1. **Exact first integral:** Multiplying by $2\psi'$ yields
   $$\frac{d}{dx}\left[\xi^2 (\psi')^2 - \frac{1}{2}(1 - \psi^2)^2\right] = 0,$$
   so $\xi^2 (\psi')^2 - \frac{1}{2}(1 - \psi^2)^2 = \text{const}$ along every solution.
2. **Exact $\tanh$ domain wall:** The kink profile
   $$\psi(x) = \tanh\!\left(\frac{x}{\sqrt{2}\,\xi}\right)$$
   satisfies $\psi' = (1 - \psi^2) / (\sqrt{2}\,\xi)$, $\xi^2 \psi'' = \psi^3 - \psi$,
   vanishing first integral $\xi^2 (\psi')^2 = \frac{1}{2}(1 - \psi^2)^2$, $\psi(0) = 0$, and
   $\psi(x) \to \pm 1$ as $x \to \pm\infty$.
3. **Exact domain-wall excess energy:** Since the excess energy density
   $\xi^2 (\psi')^2 + \frac{1}{2}(1 - \psi^2)^2 = (1 - \psi^2)^2$ admits the exact antiderivative
   $G(x) = \sqrt{2}\,\xi\bigl(\psi(x) - \frac{1}{3}\psi(x)^3\bigr)$, integrating over
   $[0, \infty)$ and $(-\infty, \infty)$ yields
   $$\int_0^\infty \!\left[\xi^2 (\psi')^2 + \frac{1}{2}(1 - \psi^2)^2\right] dx = \frac{2\sqrt{2}}{3}\,\xi, \qquad
     \int_{-\infty}^\infty \!\left[\xi^2 (\psi')^2 + \frac{1}{2}(1 - \psi^2)^2\right] dx = \frac{4\sqrt{2}}{3}\,\xi.$$

### 3. Coupled 1D S–N interface, $\kappa = 1/\sqrt{2}$ threshold, and Meissner screening (§4)

Measuring length in units of the London penetration depth $\lambda$ and setting $\kappa = \lambda/\xi > 0$,
the coupled 1D Ginzburg–Landau equations for real order parameter $f(x)$ and vector potential
$A(x)$ (with magnetic field $h(x) = A'(x)$ and bulk critical field $H_c = 1/\sqrt{2}$) are
$$\frac{1}{\kappa^2} f'' = f(f^2 - 1 + A^2), \qquad A'' = f^2 A.$$

1. **Coupled first integral (Eq. (44) of Ginzburg & Landau 1950):** Along every solution,
   $$J(x) = \frac{1}{\kappa^2}(f')^2 - \frac{1}{2}(1 - f^2)^2 - f^2 A^2 + (A')^2 = \text{const}.$$
   In both the normal bulk ($f = 0, A' = 1/\sqrt{2}$) and the superconducting bulk
   ($f = 1, A = A' = 0$), $J = 0$.
2. **Exact Bogomolny completion-of-squares identity:** The bulk-normalized surface-energy
   integrand
   $$e_{\text{surf}}(f, f', A, A') = \frac{1}{\kappa^2}(f')^2 + \frac{1}{2}(1 - f^2)^2 + f^2 A^2 + \left(A' - \frac{1}{\sqrt{2}}\right)^2 - \frac{1}{2}$$
   satisfies the exact algebraic identity
   $$e_{\text{surf}} = \underbrace{\left(\frac{1}{\kappa^2} - 2\right)(f')^2 + \bigl(\sqrt{2}\,f' + f A\bigr)^2 + \left(A' - \frac{1 - f^2}{\sqrt{2}}\right)^2}_{e_{\text{Bog}}} + \frac{d}{dx}\bigl(-\sqrt{2}\,f^2 A\bigr).$$
3. **Exact Type I / Type II threshold at $\kappa = 1/\sqrt{2}$:** For any interface connecting
   normal bulk ($f \to 0, f^2 A \to 0$) to superconducting bulk ($f \to 1, A \to 0, f^2 A \to 0$),
   the boundary term vanishes, giving $\sigma_{ns} = \int_{-\infty}^\infty e_{\text{Bog}}\,dx$:
   - **Type I ($0 < \kappa \le 1/\sqrt{2}$):** Since $1/\kappa^2 - 2 \ge 0$, every profile has
     $\sigma_{ns} \ge 0$, and for $\kappa < 1/\sqrt{2}$ every non-constant profile ($f' \not\equiv 0$)
     has strictly positive surface energy $\sigma_{ns} > 0$.
   - **Critical point ($\kappa = 1/\sqrt{2}$):** $\sigma_{ns} \ge 0$, with $\sigma_{ns} = 0$
     **if and only if** $(f, A)$ solves the first-order Bogomolny (BPS) system
     $$\sqrt{2}\,f' + f A = 0, \qquad A' = \frac{1 - f^2}{\sqrt{2}}.$$
     Differentiating these first-order equations shows that every BPS solution automatically
     solves the second-order coupled Ginzburg–Landau ODEs at $\kappa = 1/\sqrt{2}$ with $J \equiv 0$.
   - **Type II ($\kappa > 1/\sqrt{2}$):** Since $1/\kappa^2 - 2 < 0$, evaluating the surface
     energy on any non-constant BPS trial profile yields
     $\sigma_{ns} = (1/\kappa^2 - 2)\int_{-\infty}^\infty (f')^2\,dx < 0$, showing that a flat
     S–N interface has negative surface energy.
4. **London–Meissner magnetic screening:** For constant bulk order parameter $f \equiv 1$ and
   penetration depth $\lambda > 0$, $A(x) = -H_0 \lambda e^{-x/\lambda}$ and
   $h(x) = A'(x) = H_0 e^{-x/\lambda}$ solve $\lambda^2 A'' = A$ and $\lambda^2 h'' = h$ with
   $h(0) = H_0$, $h(x) \to 0$ as $x \to +\infty$, and exact flux law
   $\int_0^\infty h(x)\,dx = H_0 \lambda$.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Global $U(1)$ gauge invariance $F(e^{i\theta}\psi) = F(\psi)$ | `glFreeEnergy_gauge_invariant` | proved |
| Normal phase ($\alpha \ge 0, \beta > 0$) unique minimum $\psi = 0$ | `normal_phase_unique_min` | proved |
| Exact completion-of-squares identity for $F(\psi)$ | `glFreeEnergy_complete_square` | proved |
| Superconducting phase ($\alpha < 0$) global minimum on $|\psi|^2 = -\alpha/\beta$ | `superconducting_phase_global_min`, `superconducting_min_circle` | proved |
| Thermodynamic critical field $-H_c^2 / (8\pi) = -\alpha^2 / (2\beta)$ | `critical_field_condensation` | proved |
| Continuous free energy & entropy at $T_c$ (second-order transition) | `entropy_continuous_at_Tc` | proved |
| Exact specific-heat jump $\Delta C = a^2 T_c / \beta > 0$ & Rutgers' formula | `specific_heat_jump`, `rutgers_formula` | proved |
| 1D zero-field Ginzburg–Landau first integral | `gl1d_first_integral` | proved |
| Exact 1D $\tanh$ domain-wall solution & asymptotics | `gl1d_tanh_solution` | proved |
| Exact domain-wall excess energy ($(2\sqrt{2}/3)\xi$ and $(4\sqrt{2}/3)\xi$) | `gl1d_tanh_energy` | proved |
| Coupled 1D Ginzburg–Landau first integral $J(x) = \text{const}$ | `gl_coupled_first_integral` | proved |
| Exact Bogomolny completion-of-squares identity (pointwise, interval, full line) | `gl_surface_energy_bogomolny_identity`, `gl_surface_energy_interval_identity`, `gl_surface_energy_full_line_identity` | proved |
| Type I positive surface energy ($0 < \kappa \le 1/\sqrt{2}$) | `gl_typeI_surface_energy_nonneg`, `gl_typeI_surface_energy_pos` | proved |
| Critical $\kappa = 1/\sqrt{2}$ theorem ($\sigma_{ns} = 0 \iff$ BPS equations) | `gl_critical_kappa_surface_energy` | proved |
| Type II negative surface energy ($\kappa > 1/\sqrt{2}$) on BPS profiles | `gl_typeII_negative_surface_energy_of_bps` | proved |
| First-order BPS equations imply second-order coupled GL ODEs | `bps_implies_gl_equations` | proved |
| London–Meissner exponential screening & penetration-depth flux law | `london_meissner_screening` | proved |

## How the formal statements match the paper

- **Gaussian CGS units and dimensionless rescaling:** Section 1 follows Ginzburg and Landau's
  original Gaussian CGS conventions ($F_s - F_n = -H_c^2 / (8\pi)$,
  $\Delta C = (T_c / (4\pi))(dH_c / dT)^2$). Sections 2–3 use the dimensionless scaling of
  Ginzburg & Landau (1950), §§3–4, where $|\psi|$ is normalized to the bulk equilibrium
  $\psi_0$, length in §4 is measured in units of $\lambda$, and the bulk critical magnetic field
  is $H_c = 1/\sqrt{2}$ (so the bulk condensation energy is $1/2 = H_c^2$).
- **Bogomolny factorization of the $\kappa = 1/\sqrt{2}$ threshold:** Ginzburg and Landau (1950,
  §4) identified $\kappa = 1/\sqrt{2}$ via the exact first-order reduction of the coupled ODEs
  where $\sigma_{ns}$ vanishes; the modern Bogomolny completion-of-squares identity formalized in
  `gl_surface_energy_bogomolny_identity` gives an unconditional variational proof of both
  $\sigma_{ns} > 0$ for all $\kappa < 1/\sqrt{2}$ and $\sigma_{ns} = 0 \iff$ BPS at
  $\kappa = 1/\sqrt{2}$, as well as $\sigma_{ns} < 0$ for $\kappa > 1/\sqrt{2}$ via BPS trial
  profiles.
- **2D Abrikosov vortices and thin-film critical fields:** Ginzburg and Landau (1950, §§5–6)
  also study thin superconducting films in parallel magnetic fields and critical currents; the
  present Lean module focuses on the core bulk thermodynamics, 1D domain-wall theory,
  $\kappa = 1/\sqrt{2}$ surface-energy threshold, and Meissner screening.
