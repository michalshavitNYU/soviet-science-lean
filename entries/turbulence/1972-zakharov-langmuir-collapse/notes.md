## Background

In 1972, V. E. Zakharov published one of the foundational papers of modern plasma physics and
nonlinear PDE theory in *Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki* (vol. 62, no. 5,
pp. 1745–1759; English translation in *Soviet Physics JETP* **35** (1972), no. 5, 908–914),
addressing a central paradox of **strong Langmuir turbulence** in a collisionless plasma:
weak-turbulence theory predicted that Langmuir plasmons scatter toward long wavelengths
($k \to 0$) and form a **Langmuir condensate** where linear Landau damping is exponentially
small, leaving no apparent dissipation mechanism for the pumped wave energy.

Zakharov resolved the paradox by discovering **Langmuir wave collapse** — the nonlinear
self-focusing of localized plasma-wave packets (trapped inside self-consistent ponderomotive
ion-density depressions, or **caverns**) down to Debye-scale singularities in **finite time**,
where Landau damping rapidly absorbs the trapped plasmon energy. To describe this mechanism
quantitatively, he introduced the universal **Zakharov equations** coupling the slowly varying
complex Langmuir electric-field envelope $\psi(x, t)$ to the low-frequency real ion-density
perturbation $n(x, t)$:
$$i \partial_t \psi + \Delta \psi = n \psi, \qquad
  \partial_{tt} n - c_s^2 \Delta n = \Delta \bigl(\|\psi\|^2\bigr),$$
where $c_s > 0$ is the ion-acoustic speed.

The paper revealed a dramatic **dimensional dichotomy**:

- **In $d = 1$**, ponderomotive self-focusing balances wave dispersion into exact, stable,
  subsonic **bright Langmuir solitons** ($|v| < c_s$), and the subsonic focusing cubic NLS
  Hamiltonian is bounded below at fixed plasmon number.
- **In $d = 2$ (critical) and $d = 3$ (supercritical)**, applying the
  **Vlasov–Petrishchev–Talanov (1971) / Zakharov (1972) virial identity** proves that every
  negative-energy wave packet collapses to a singularity in **explicit finite time** — and in
  three dimensions, *any* nonzero profile can be compressed at fixed plasmon number to strictly
  negative energy, rendering 3D Langmuir caverns unconditionally unstable to collapse.

Because the paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the exact 1D coupled Langmuir
soliton, conservation laws in arbitrary dimension, the $d$-dimensional virial identities and
finite-time collapse theorem, the mass-preserving scaling trichotomy, and the modulational
instability of uniform Langmuir waves.

## What the paper does

### 1. Exact 1D coupled Zakharov system & bright Langmuir solitons (§§1–2)

In one spatial dimension, the coupled Zakharov system with ion-acoustic speed $c_s > 0$ reads
$$i \partial_t \psi + \partial_{xx} \psi = n \psi, \qquad
  \partial_{tt} n - c_s^2 \partial_{xx} n = \partial_{xx}\bigl(\|\psi\|^2\bigr).$$
For any inverse width $\eta > 0$ and strictly **subsonic** velocity $|v| < c_s$ ($v^2 < c_s^2$),
the coupled envelope-cavern pair
$$\psi(x, t) = \sqrt{2 (c_s^2 - v^2)}\,\eta\,\operatorname{sech}\!\bigl(\eta (x - v t)\bigr)
    \exp\!\Bigl(i\bigl(\tfrac{v}{2} x + (\eta^2 - \tfrac{v^2}{4}) t\bigr)\Bigr),$$
$$n(x, t) = -2 \eta^2 \operatorname{sech}^2\!\bigl(\eta (x - v t)\bigr)$$
is an **exact solution** of both coupled nonlinear PDEs everywhere in $\mathbb{R}^2$. Its
physical structure captures the essence of ponderomotive trapping:

- **Ion-density cavern:** $n(x, t) < 0$ everywhere, attaining its global minimum $-2 \eta^2$
  at the moving cavern center $x = v t$.
- **Subsonic cutoff:** the electric-field intensity is
  $\|\psi(x, t)\|^2 = 2 (c_s^2 - v^2)\eta^2 \operatorname{sech}^2(\eta(x - v t)) = -(c_s^2 - v^2)\,n(x, t)$,
  whose peak $2(c_s^2 - v^2)\eta^2$ vanishes as $|v| \to c_s^-$; no supersonic bright Langmuir
  solitons exist.
- **Exact plasmon number:** integrating over $\mathbb{R}$ gives the time-independent total
  plasmon number
  $$N = \int_{-\infty}^{\infty} \|\psi(x, t)\|^2\,dx = 4 (c_s^2 - v^2)\,\eta.$$
- **Static / subsonic focusing cubic NLS limit:** setting $c_s = 1, v = 0$ yields
  $n = -\|\psi\|^2$, so the standing envelope $\psi(x, t) = \sqrt{2}\,\eta\,\operatorname{sech}(\eta x)\,e^{i\eta^2 t}$
  solves the 1D focusing cubic nonlinear Schrödinger equation
  $i \partial_t \psi + \partial_{xx} \psi + \|\psi\|^2 \psi = 0$ identically.

### 2. Conservation laws in arbitrary dimension $d$ (§2)

Introducing the real ion velocity potential $\Phi$ (with ion velocity $v = \nabla\Phi$), the
$d$-dimensional Zakharov system takes first-order Hamiltonian / hydrodynamic form:
$$i \partial_t \psi + \Delta \psi = n \psi, \qquad
  \partial_t n = -\Delta \Phi, \qquad
  \partial_t \Phi = -\bigl(c_s^2 n + \|\psi\|^2\bigr),$$
from which $\partial_{tt} n = -\Delta \partial_t \Phi = c_s^2 \Delta n + \Delta(\|\psi\|^2)$
recovers the ion-acoustic wave equation immediately. For any real potential $W$ (covering both
$W = n$ and the subsonic NLS limit $W = -\|\psi\|^2$), exact pointwise divergence identities
hold in every dimension $d \in \mathbb{N}$:

1. **Plasmon-number (Madelung) continuity & conservation:**
   $$\partial_t\bigl(\|\psi\|^2\bigr) + \nabla \cdot \bigl(2 \operatorname{Im}(\bar{\psi}\,\nabla\psi)\bigr) = 0
     \implies \frac{d}{dt} \int_{\mathbb{R}^d} \|\psi\|^2\,dx = 0.$$
2. **Focusing cubic NLS Hamiltonian continuity & conservation:**
   $$\partial_t \Bigl(\|\nabla\psi\|^2 - \tfrac{1}{2}\|\psi\|^4\Bigr)
     = \nabla \cdot \bigl(2 \operatorname{Re}(\psi_t \nabla\bar{\psi})\bigr)
     \implies H_{\mathrm{NLS}}(t) := \int_{\mathbb{R}^d} \Bigl(\|\nabla\psi\|^2 - \tfrac{1}{2}\|\psi\|^4\Bigr)\,dx = \text{const}.$$
3. **Full coupled Zakharov Hamiltonian continuity & conservation:**
   $$\partial_t \Bigl(\|\nabla\psi\|^2 + n \|\psi\|^2 + \tfrac{1}{2}(c_s^2 n^2 + \|\nabla\Phi\|^2)\Bigr)
     = \nabla \cdot \bigl(2 \operatorname{Re}(\psi_t \nabla\bar{\psi}) + \Phi_t \nabla\Phi\bigr)
     \implies H_Z(t) = \text{const}.$$

### 3. Virial identities, finite-time collapse & dimensional scaling trichotomy (§3)

Define the spatial moment of inertia (mean squared cavity radius)
$$V(t) := \int_{\mathbb{R}^d} \|x\|^2 \|\psi(x, t)\|^2\,dx \ge 0.$$
Multiplying the continuity equation by $\|x\|^2$ gives the exact pointwise first-derivative
identity
$$\partial_t \bigl(\|x\|^2 \|\psi\|^2\bigr)
  = 4 \sum_{k=1}^d x_k \operatorname{Im}(\bar{\psi}\,\partial_k \psi)
    - \nabla \cdot \bigl(2 \|x\|^2 \operatorname{Im}(\bar{\psi}\,\nabla\psi)\bigr),
  \qquad V'(t) = 4 \operatorname{Im} \int_{\mathbb{R}^d} (x \cdot \nabla\psi)\,\bar{\psi}\,dx.$$
Differentiating a second time for any solution of $i \psi_t + \Delta\psi = W \psi$ yields the
exact pointwise stress-tensor / virial identity
$$\partial_t \bigl(4\,x \cdot \operatorname{Im}(\bar{\psi}\,\nabla\psi)\bigr)
  = 8 \|\nabla\psi\|^2 - 4 (x \cdot \nabla W)\|\psi\|^2 + \nabla \cdot \mathbf{F}_\psi,$$
which specializes to both fundamental virial identities of Zakharov (1972):

- **Subsonic focusing cubic NLS ($W = -\|\psi\|^2$):** integrating $-4 (x \cdot \nabla(-\|\psi\|^2))\|\psi\|^2
  = \nabla \cdot (2 x \|\psi\|^4) - 2 d \|\psi\|^4$ yields the exact **$d$-dimensional
  Zakharov–Vlasov–Petrishchev–Talanov virial identity**:
  $$V''(t) = 8 \int_{\mathbb{R}^d} \|\nabla\psi\|^2\,dx - 2 d \int_{\mathbb{R}^d} \|\psi\|^4\,dx
    = 8 H_{\mathrm{NLS}} + 2 (2 - d) \int_{\mathbb{R}^d} \|\psi\|^4\,dx.$$
  In every dimension $d \ge 2$, the term $2(2 - d)\int \|\psi\|^4 \le 0$, so
  $V''(t) \le 8 H_{\mathrm{NLS}}$.
- **Full coupled Zakharov system ($W = n$):** adding the ion virial momentum
  $M_{\mathrm{ion}}(t) = 4 \int n (x \cdot \nabla\Phi)\,dx$ cancels the ponderomotive force
  $\pm 4 \int (x \cdot \nabla n)\|\psi\|^2$ identically, yielding in every dimension $d$:
  $$\frac{d}{dt}\bigl(V'(t) + M_{\mathrm{ion}}(t)\bigr)
    = 4 d \, H_Z - 4 (d - 2) \int_{\mathbb{R}^d} \|\nabla\psi\|^2\,dx
      - 4 (d - 1) \int_{\mathbb{R}^d} \|\nabla\Phi\|^2\,dx \;\le\; 4 d \, H_Z \quad (d \ge 2).$$

Whenever $V(t) \ge 0$ obeys $V''(t) \le -c$ for a constant $c > 0$, comparison with the
quadratic polynomial $q(t) = V(0) + V'(0) t - \frac{c}{2} t^2$ gives
$$0 \le V(t) \le V(0) + V'(0)\,t - \frac{c}{2}\,t^2,$$
which **forbids any global solution on $[0, \infty)$** and forces finite-time collapse before
the explicit upper bound
$$T_{\max} \le \frac{V'(0) + \sqrt{V'(0)^2 + 2 c V(0)}}{c}.$$
Setting $c = -8 H_{\mathrm{NLS}} > 0$ gives **Zakharov's finite-time collapse theorem**: in any
dimension $d \ge 2$, negative Hamiltonian $H_{\mathrm{NLS}} < 0$ guarantees collapse before
$$T_* = \frac{V'(0) + \sqrt{V'(0)^2 - 16 H_{\mathrm{NLS}} V(0)}}{-8 H_{\mathrm{NLS}}}.$$

Finally, under the exact mass-preserving rescaling $\psi_\lambda(x) = \lambda^{d/2}\psi(\lambda x)$
($\lambda > 0$), $\|\psi_\lambda\|_{L^2}^2 = \|\psi\|_{L^2}^2$ is strictly invariant while
$K(\psi_\lambda) = \lambda^2 K$ and $P(\psi_\lambda) = \lambda^d P$, giving
$$H_{\mathrm{NLS}}(\psi_\lambda) = \lambda^2 K - \frac{1}{2}\lambda^d P,$$
which explains the complete **dimensional trichotomy** for $K, P > 0$:

1. **Subcritical ($d = 1$):** $H_{\mathrm{NLS}}(\psi_\lambda) \ge -\frac{P^2}{16 K}$ for all
   $\lambda > 0$, with global minimum attained at $\lambda_{\min} = \frac{P}{4 K}$ —
   1D solitons are energetically stabilized.
2. **Critical ($d = 2$):** $H_{\mathrm{NLS}}(\psi_\lambda) = \lambda^2 (K - \frac{1}{2} P)$ is
   scale-invariant, taking negative values if and only if $P > 2 K$ (above the critical
   self-focusing / Townes mass threshold).
3. **Supercritical ($d \ge 3$, including physical $d = 3$):**
   $H_{\mathrm{NLS}}(\psi_\lambda) \to -\infty$ as $\lambda \to +\infty$, so *every* nonzero
   profile can be compressed at fixed plasmon number to $H_{\mathrm{NLS}} < 0$, guaranteeing
   unconditional 3D collapse.

### 4. Modulational (Benjamin–Feir / Zakharov) instability of uniform Langmuir waves (§1)

A uniform monochromatic Langmuir condensate $\psi_0(x, t) = E_0 e^{i E_0^2 t}$ ($E_0 > 0$) is
an exact solution of the focusing cubic NLS. Linearizing
$\psi(x, t) = (E_0 + \varepsilon (u + i w)) e^{i E_0^2 t}$ around $\psi_0$ yields the coupled
real modulation PDEs
$$u_t = -w_{xx}, \qquad w_t = u_{xx} + 2 E_0^2 u.$$
For normal modes $(u, w) = (A, B) e^{\Omega t}\cos(k x)$, nontrivial solutions exist **if and
only if** the modulational dispersion relation holds:
$$\Omega^2 = k^2 \bigl(2 E_0^2 - k^2\bigr).$$
Thus a uniform Langmuir wave is exponentially unstable ($\Omega > 0$) **if and only if**
$0 < |k| < \sqrt{2}\,E_0$, achieving its exact maximum growth rate $\Omega_{\max} = E_0^2$
uniquely at $|k| = E_0$. In the full coupled Zakharov system, retaining ion inertia produces the
exact dispersion quartic
$$\bigl(\Omega^2 + k^4\bigr)\bigl(\Omega^2 + c_s^2 k^2\bigr) = 2 E_0^2 k^4,$$
which admits a strictly growing unstable mode $\Omega > 0$ **if and only if**
$0 < |k| < \sqrt{2}\,E_0 / c_s$.

## What the Lean file proves

| Paper result | Lean declaration | Status |
|---|---|---|
| Exact 1D subsonic Langmuir soliton & ion cavern solve both coupled Zakharov PDEs in $\mathbb{R}^2$ | `langmuirSoliton_normSq`, `langmuirSoliton_solves_zakharov` | proved |
| Ion cavern strict negativity ($n < 0$), global min $-2\eta^2$, peak & sonic cutoff $|v| = c_s$ | `ionCavern_nonpos_and_min`, `langmuirSoliton_peak_and_sonic_limit` | proved |
| Exact total plasmon number $\int \|\psi\|^2\,dx = 4(c_s^2 - v^2)\eta$ | `langmuirSoliton_plasmon_number` | proved |
| Static subsonic limit ($c_s = 1, v = 0$) solves 1D focusing cubic NLS | `nls_soliton_solves_focusing_nls` | proved |
| Hydrodynamic Zakharov system implies ion-acoustic wave equation | `zakharov_hydro_implies_wave` | proved |
| Pointwise Madelung continuity & global plasmon-number conservation in $\mathbb{R}^d$ | `nls_mass_continuity_pointwise`, `integral_deriv_eq_zero_of_tendsto_zero`, `zakharov_plasmon_number_conserved` | proved |
| Pointwise & global energy conservation for focusing NLS and full coupled Zakharov in $\mathbb{R}^d$ | `nls_energy_continuity_pointwise`, `nls_hamiltonian_conserved`, `zakharov_energy_continuity_pointwise`, `zakharov_energy_conserved` | proved |
| Pointwise first- & second-derivative virial identities (general potential $W$ and cubic NLS) | `virial_first_deriv_identity`, `virial_second_deriv_potential_pointwise`, `virial_second_deriv_identity` | proved |
| Integrated $d$-dimensional Zakharov–Vlasov–Petrishchev–Talanov virial identity ($V'' = 8 H_{\mathrm{NLS}} + 2(2 - d) P$) | `zakharov_virial_identity` | proved |
| Pointwise & integrated full coupled Zakharov virial identity & inequality ($V'' + M_{\mathrm{ion}}' \le 4 d H_Z$ for $d \ge 2$) | `zakharov_full_virial_ion_pointwise`, `zakharov_full_virial_identity` | proved |
| Concave quadratic virial bound, explicit collapse time $T_*$, and blow-up obstruction | `virial_quadratic_upper_bound`, `collapse_time_upper_bound`, `finite_time_collapse_of_second_deriv_le` | proved |
| Zakharov finite-time collapse theorem in any dimension $d \ge 2$ for $H_{\mathrm{NLS}} < 0$ | `zakharov_finite_time_collapse` | proved |
| Exact Bochner-integral mass invariance & $\lambda^2 / \lambda^d$ scaling under $\psi_\lambda(x) = \lambda^{d/2}\psi(\lambda x)$ | `nls_rescaling_integrals` | proved |
| Dimensional scaling trichotomy ($d = 1$ bounded below, $d = 2$ critical threshold, $d \ge 3$ unbounded below) | `nls_scaling_trichotomy` | proved |
| Uniform Langmuir wave solution & exact $O(\varepsilon)$ linearization of focusing cubic NLS | `uniformLangmuirWave_solves_nls`, `nls_linearization_about_uniform_wave` | proved |
| Modulational dispersion $\Omega^2 = k^2(2 E_0^2 - k^2)$, instability band & max growth $\Omega_{\max} = E_0^2$ | `modulational_instability_dispersion`, `modulational_instability_band_iff`, `modulational_instability_max_growth` | proved |
| Full coupled Zakharov modulational quartic & instability band $0 < |k| < \sqrt{2} E_0 / c_s$ | `zakharov_full_modulational_dispersion`, `zakharov_full_modulational_band_iff` | proved |

## How the formal statements match the paper

- **Dimensionless canonical units:** Zakharov (1972) writes the coupled system in physical plasma
  variables involving the electron plasma frequency $\omega_p$, Debye radius $r_D$, electron
  temperature $T$, and ion mass $M$, then passes to dimensionless variables in §1–§2. The
  formalization works directly in the canonical dimensionless system
  $i \partial_t \psi + \Delta \psi = n \psi$, $\partial_{tt} n - c_s^2 \Delta n = \Delta(\|\psi\|^2)$,
  which reduces in the static / subsonic limit $c_s = 1$, $n = -\|\psi\|^2$ to the canonical
  focusing cubic NLS $i \partial_t \psi + \Delta \psi + \|\psi\|^2 \psi = 0$.
- **Genuine `HasDerivAt` PDE certificates:** `langmuirSoliton_solves_zakharov`,
  `nls_soliton_solves_focusing_nls`, `uniformLangmuirWave_solves_nls`,
  `nls_linearization_about_uniform_wave`, `modulational_instability_dispersion`, and
  `nls_mass_continuity_pointwise` all construct explicit Mathlib `HasDerivAt` witnesses for
  every partial derivative appearing in the PDEs.
- **Genuine Bochner integrals:** Both the 1D Langmuir soliton plasmon number
  $\int_{-\infty}^{\infty} \|\psi(x, t)\|^2\,dx = 4(c_s^2 - v^2)\eta$ (via improper FTC and
  translation invariance) and the $d$-dimensional mass-preserving rescaling laws on
  `Fin d → ℝ` (via `Measure.addHaar_preimage_smul` and `integral_map_equiv`) are proved as
  genuine Mathlib Bochner integrals.
- **Full-Zakharov vs. subsonic virial identities:** The formalization proves both the exact
  focusing cubic NLS virial identity $V''(t) = 8 H_{\mathrm{NLS}} + 2(2 - d)\int\|\psi\|^4$
  (giving the unconditional finite-time collapse theorem `zakharov_finite_time_collapse` in
  $d \ge 2$) and the exact $d$-dimensional full coupled Zakharov virial identity
  $\frac{d}{dt}(V'(t) + 4\int n(x \cdot \nabla\Phi)) = 4 d H_Z - 4(d - 2)\int\|\nabla\psi\|^2 - 4(d - 1)\int\|\nabla\Phi\|^2$
  (using the physical ion velocity potential $v = \nabla\Phi$ with $n_t = -\Delta\Phi$,
  $\Phi_t = -(c_s^2 n + \|\psi\|^2)$).

## To check

- Exact equation numbering and dimensional normalization constants (factor of $3/2$ in the
  Langmuir dispersion $\omega_k = \omega_p (1 + \frac{3}{2} k^2 r_D^2)$ and $\frac{1}{16\pi n_0 T}$
  ponderomotive coupling) against the original 1972 Russian print (*ZhETF* **62**:5,
  pp. 1745–1759).
