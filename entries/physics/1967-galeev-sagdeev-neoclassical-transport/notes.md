## Background

In 1967, A. A. Galeev and R. Z. Sagdeev (then at the Institute of Nuclear Physics in
Novosibirsk) published a landmark paper in *Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki*
(vol. 53, pp. 348–359; English translation in *Soviet Physics JETP* 26, pp. 233–240, 1968)
that founded the **neoclassical theory of transport** in toroidal magnetic confinement systems
(tokamaks and stellarators).

Before this work, collisional cross-field transport in a magnetized plasma was understood
through two regimes: **classical** cylindrical diffusion $D_{\mathrm{cl}} = \nu \rho_L^2$
(random walk with Larmor-radius steps $\rho_L$ at collision frequency $\nu$), and the
collisional toroidal correction of **Pfirsch and Schlüter** (1962),
$D_{\mathrm{PS}} \sim (1 + 2 q^2) D_{\mathrm{cl}}$, arising from parallel return currents
balancing toroidal charge separation. Galeev and Sagdeev showed that in a *rarefied*
(weakly collisional) toroidal plasma, the $1/R$ inhomogeneity of the toroidal magnetic field
creates a population of magnetically **trapped particles** that bounce back and forth on the
outboard side of the torus while drifting radially across flux surfaces in wide
**banana-shaped orbits** of width $\Delta r_b \sim q \rho_L / \sqrt{\varepsilon} \gg \rho_L$.
Because a small-angle deflection in pitch angle suffices to detrap a banana particle, transport
in the rarefied regime is enhanced over classical diffusion by a factor
$q^2 (R/r)^{3/2}$—and even exceeds the Pfirsch–Schlüter scaling by $(R/r)^{3/2} \gg 1$—while
passing through an intermediate **plateau regime** where the diffusivity
$D_P = q v_T \rho_L^2 / R$ becomes completely independent of the collision frequency $\nu$.

Because the 1967 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of the orbital mechanics,
trapping geometry, random-walk scaling, and three-regime diffusivity curve.

## What the paper does

### 1. Toroidal magnetic field, adiabatic invariants, and the trapped/passing dichotomy

In an axisymmetric torus of major radius $R_0$ and minor radius $r$ with inverse aspect ratio
$\varepsilon = r / R_0 \in (0, 1)$ and poloidal angle $\theta \in [-\pi, \pi]$, the toroidal
magnetic field varies inversely with major radius $R(\theta) = R_0 (1 + \varepsilon \cos\theta)$:
$$B(\theta) = \frac{B_0}{1 + \varepsilon \cos\theta}.$$
It attains its minimum $B_{\min} = B(0) = B_0 / (1 + \varepsilon)$ at the outboard midplane
($\theta = 0$) and its maximum $B_{\max} = B(\pi) = B_0 / (1 - \varepsilon)$ at the inboard
midplane ($\theta = \pi$), yielding the mirror ratio
$$\frac{B_{\max}}{B_{\min}} = \frac{1 + \varepsilon}{1 - \varepsilon}, \qquad
  1 - \frac{B_{\min}}{B_{\max}} = \frac{2\varepsilon}{1 + \varepsilon}.$$
Remarkably, the linearized large-aspect-ratio field $B_{\mathrm{lin}}(\theta) = B_0(1 - \varepsilon\cos\theta)$
has the *exact same* mirror ratio $(1+\varepsilon)/(1-\varepsilon)$ and trapping threshold
$2\varepsilon/(1+\varepsilon)$.

Along a guiding-center orbit, kinetic energy $\mathcal{E} = \frac{1}{2} m v^2$ and magnetic
moment $\mu = m v_\perp^2 / (2 B)$ are conserved. Parametrizing a particle at the outboard
midplane ($\theta = 0$) by its pitch-angle cosine $\lambda = v_{\parallel 0} / v \in [-1, 1]$
gives $\mu = \frac{m v^2 (1 - \lambda^2)}{2 B_{\min}}$ and hence
$$v_\parallel^2(\theta) = v^2 \left[1 - (1 - \lambda^2)\frac{1 + \varepsilon}{1 + \varepsilon \cos\theta}\right].$$
This produces a sharp orbital dichotomy at $\lambda_c^2 = \frac{2\varepsilon}{1 + \varepsilon}$:

- **Passing particles** ($\lambda^2 > \frac{2\varepsilon}{1 + \varepsilon}$): $v_\parallel^2(\theta) > 0$
  for all $\theta \in \mathbb{R}$; the particle circulates freely around the torus.
- **Trapped particles** ($0 < \lambda^2 < \frac{2\varepsilon}{1 + \varepsilon}$): there is a
  unique bounce angle $\theta_b \in (0, \pi)$ solving
  $$\cos\theta_b = 1 - \frac{1 + \varepsilon}{\varepsilon}\lambda^2,$$
  with $v_\parallel^2(\theta) > 0$ for $|\theta| < \theta_b$, $v_\parallel^2(\pm \theta_b) = 0$,
  and $v_\parallel^2(\theta) < 0$ for $\theta_b < |\theta| \le \pi$.

### 2. Exact trapped-particle fraction

For an isotropic velocity distribution (uniform in pitch-angle cosine $\lambda \in [-1, 1]$),
the fraction of trapped particles is
$$f_t(\varepsilon) = \frac{1}{2} \int_{-\lambda_c}^{\lambda_c} 1\,d\lambda
  = \sqrt{\frac{2\varepsilon}{1 + \varepsilon}}.$$
On $(0, 1)$, $f_t$ is strictly increasing with $\sqrt{\varepsilon} < f_t(\varepsilon) < \sqrt{2\varepsilon}$,
$f_t(\varepsilon) \to 0$ as $\varepsilon \to 0^+$, $f_t(\varepsilon) \to 1$ as $\varepsilon \to 1^-$,
and $f_t(\varepsilon) / \sqrt{2\varepsilon} \to 1$ as $\varepsilon \to 0^+$.

### 3. Canonical toroidal angular momentum and banana orbit width

Axisymmetry guarantees conservation of the canonical toroidal angular momentum
$$P_\phi = m R v_\parallel - \frac{e}{c} \psi(r),$$
where $\psi$ is the poloidal magnetic flux per radian, locally satisfying
$\psi(r) - \psi(r_0) = R_0 B_\theta (r - r_0)$ near a reference flux surface $r_0$ (since
$B_\theta = R_0^{-1} \partial\psi/\partial r$). Comparing the outboard midplane passages
$(r_\pm, R_0, \pm v|\lambda|)$ with the bounce tip $(r_0, R_b, 0)$ where $v_\parallel = 0$
immediately yields the radial excursion
$$r_+ - r_0 = r_0 - r_- = \frac{m c v |\lambda|}{e B_\theta}
  = \frac{q}{\varepsilon} \rho_L |\lambda| = \rho_\theta |\lambda|,$$
where $q = \frac{r_0 B_0}{R_0 B_\theta}$ is the safety factor, $\Omega_0 = \frac{e B_0}{m c}$
is the cyclotron frequency, $\rho_L = v / \Omega_0$ is the Larmor radius, and
$\rho_\theta = \frac{q}{\varepsilon}\rho_L$ is the poloidal Larmor radius. The full banana
width is $\Delta r_b = r_+ - r_- = 2 \rho_\theta |\lambda|$. For marginally trapped particles
($|\lambda| = \sqrt{2\varepsilon/(1+\varepsilon)}$), the exact maximum banana width is
$$\Delta r_{b,\max} = \frac{2\sqrt{2}\, q \rho_L}{\sqrt{\varepsilon(1 + \varepsilon)}}
  \sim 2\sqrt{2}\, q \rho_L \varepsilon^{-1/2} \qquad (\varepsilon \to 0^+),$$
which strictly exceeds the Larmor radius ($\rho_L < 2 q \rho_L < \Delta r_{b,\max}$) for all
$q \ge 1$ and $0 < \varepsilon < 1$.

### 4. Effective detrapping frequency and Galeev–Sagdeev banana diffusion

Because pitch-angle scattering is diffusive in $\lambda$ with diffusivity $\nu$, scattering
across the trapped cone of angular width $\Delta\lambda \sim \sqrt{\varepsilon}$ takes time
$\tau_{\mathrm{eff}} \sim (\Delta\lambda)^2 / \nu = \varepsilon / \nu$, giving the enhanced
**effective detrapping frequency** $\nu_{\mathrm{eff}} = \nu / \varepsilon$. A random walk in
which a fraction $f_t \sim \sqrt{\varepsilon}$ of particles take steps of size
$\Delta r_b \sim q \rho_L / \sqrt{\varepsilon}$ at rate $\nu_{\mathrm{eff}}$ produces the
celebrated **Galeev–Sagdeev banana diffusion coefficient**:
$$D_B = f_t \, \nu_{\mathrm{eff}} \, (\Delta r_b)^2
  = q^2 \varepsilon^{-3/2} \nu \rho_L^2
  = q^2 \left(\frac{R}{r}\right)^{3/2} D_{\mathrm{cl}},$$
which exceeds the Pfirsch–Schlüter scaling $D_{\mathrm{PS}} = q^2 D_{\mathrm{cl}}$ by the
toroidal amplification factor $(R/r)^{3/2} > 1$. Using the unapproximated trapping-cone
quantities $f_t(\varepsilon) = \sqrt{2\varepsilon/(1+\varepsilon)}$,
$\nu_{\mathrm{eff}}^{\mathrm{exact}} = \nu / \lambda_c^2$, and
$\delta r_{b,\max} = \rho_\theta \lambda_c$ yields
$D_B^{\mathrm{exact}} = \sqrt{2}(1+\varepsilon)^{-1/2} D_B$, matching the $\varepsilon^{-3/2}$
scaling as $\varepsilon \to 0^+$.

### 5. The three neoclassical collisionality regimes (Banana, Plateau, Pfirsch–Schlüter)

Comparing the effective detrapping rate $\nu_{\mathrm{eff}} = \nu / \varepsilon$ with the
trapped-particle bounce frequency $\omega_b = \sqrt{\varepsilon}\, v_T / (q R)$ defines the
dimensionless **neoclassical collisionality**
$$\nu_* = \frac{\nu_{\mathrm{eff}}}{\omega_b} = \frac{\nu q R}{\varepsilon^{3/2} v_T},$$
with passing-particle transit frequency $\omega_t = v_T / (q R)$. Galeev and Sagdeev identify
three transport regimes separated by $\nu_1 = \varepsilon^{3/2} \omega_t$ ($\nu_* = 1$) and
$\nu_2 = \omega_t$ ($\nu_* = \varepsilon^{-3/2}$):

1. **Banana regime** ($\nu < \nu_1$, $\nu_* < 1$): $D_B(\nu) = q^2 \varepsilon^{-3/2} \nu \rho_L^2$.
2. **Plateau regime** ($\nu_1 \le \nu \le \nu_2$, $1 \le \nu_* \le \varepsilon^{-3/2}$):
   $D_P = \frac{q v_T \rho_L^2}{R}$, strictly independent of $\nu$ across a logarithmic span
   $\nu_2 / \nu_1 = \varepsilon^{-3/2} = (R/r)^{3/2}$.
3. **Pfirsch–Schlüter regime** ($\nu > \nu_2$, $\nu_* > \varepsilon^{-3/2}$):
   $D_{\mathrm{PS}}(\nu) = q^2 \nu \rho_L^2$.

The three expressions match identically at both boundaries ($D_B(\nu_1) = D_P = D_{\mathrm{PS}}(\nu_2)$)
and satisfy $D_{\mathrm{neo}}(\nu) = \max(D_{\mathrm{PS}}(\nu), \min(D_B(\nu), D_P))$ on
$[0, \infty)$, proving that the Galeev–Sagdeev neoclassical diffusivity curve is globally
continuous and monotonically non-decreasing in $\nu$.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Toroidal field positivity & extrema $B(0) \le B(\theta) \le B(\pi)$ | `toroidalB_pos`, `toroidalB_bounds` | proved |
| Mirror ratio $(1+\varepsilon)/(1-\varepsilon)$ & trapping threshold $2\varepsilon/(1+\varepsilon)$ (both models) | `toroidal_mirror_ratio` | proved |
| $v_\parallel^2(\theta)$ from $\mathcal{E}$ and $\mu$ conservation | `vParSq_from_invariants` | proved |
| Passing particles ($v_\parallel^2(\theta) > 0$ globally) & trapping iff $\lambda^2 < \lambda_c^2$ | `passing_particle_vParSq_pos`, `trapped_iff_inboard_neg` | proved |
| Unique bounce angle $\theta_b \in (0, \pi)$ and sign change of $v_\parallel^2(\theta)$ | `trapped_particle_bounce_angle` | proved |
| Isotropic trapped fraction $f_t(\varepsilon) = \sqrt{2\varepsilon/(1+\varepsilon)}$ via interval integral | `trappedFraction_eq` | proved |
| Bounds $\sqrt{\varepsilon} < f_t < \sqrt{2\varepsilon}$, monotonicity, limits $0, 1$, and small-$\varepsilon$ asymptotic | `trappedFraction_bounds`, `trappedFraction_strictMono`, `trappedFraction_limits`, `trappedFraction_small_eps_asymptotic` | proved |
| Banana half-width $\rho_\theta |\lambda|$ and full width $2\rho_\theta |\lambda|$ from $P_\phi$ conservation | `banana_radial_excursion_from_canonical_momentum` | proved |
| Maximum banana width $\Delta r_{b,\max} = 2\sqrt{2} q \rho_L / \sqrt{\varepsilon(1+\varepsilon)}$, scaling, and $> \rho_L$ | `maxBananaWidth_eq`, `maxBananaWidth_small_eps_asymptotic`, `maxBananaWidth_gt_larmor` | proved |
| Banana diffusion $D_B = q^2 \varepsilon^{-3/2} \nu \rho_L^2 = q^2(R/r)^{3/2} D_{\mathrm{cl}}$ & enhancement over $D_{\mathrm{PS}}$ | `bananaDiff_from_random_walk`, `bananaDiff_enhancement_ratios` | proved |
| Exact trapping-cone banana diffusion $D_B^{\mathrm{exact}} = \sqrt{2}(1+\varepsilon)^{-1/2} D_B$ & small-$\varepsilon$ limit | `exactBananaDiff_eq`, `exactBananaDiff_small_eps_asymptotic` | proved |
| Collisionality $\nu_* = \nu q R / (\varepsilon^{3/2} v_T)$ and regime boundaries $\nu_1, \nu_2$ | `collisionality_eq`, `regime_boundaries_characterization` | proved |
| Exact matching at $\nu_1, \nu_2$ and strict ordering across all three regimes | `regime_boundary_matching`, `regime_ordering` | proved |
| Minimax identity, global continuity, monotonicity, and constant plateau of $D_{\mathrm{neo}}(\nu)$ | `neoclassicalDiff_eq_max_min`, `neoclassicalDiff_continuous_monotone_and_plateau` | proved |

## How the formal statements match the paper

- **Exact $1/R$ vs. linearized toroidal field:** The formalization works with the exact
  axisymmetric $1/R$ field $B(\theta) = B_0 / (1 + \varepsilon \cos\theta)$—which preserves
  strict positivity for all $\varepsilon \in (0, 1)$ and yields the exact closed-form bounce
  angle $\cos\theta_b = 1 - \frac{1+\varepsilon}{\varepsilon}\lambda^2$—while explicitly
  verifying in `toroidal_mirror_ratio` that the linearized model
  $B_{\mathrm{lin}}(\theta) = B_0(1 - \varepsilon\cos\theta)$ shares the exact same mirror
  ratio and trapping threshold.
- **Poloidal flux normalization:** In axisymmetric toroidal coordinates with poloidal flux per
  radian $\psi = -R A_\phi$, $B_\theta = R^{-1} \partial\psi/\partial r$, so near the flux
  surface $r_0$ the flux variation is $\psi(r) - \psi(r_0) = R_0 B_\theta (r - r_0)$. This
  cancels the factor of $R_0$ in $P_\phi = m R v_\parallel - (e/c)\psi$ and yields the exact
  banana half-width $\delta r = m c |v_{\parallel 0}| / (e B_\theta) = (q / \varepsilon) \rho_L |\lambda|$.
- **Kinetic numerical prefactors:** Galeev and Sagdeev's paper also solves the drift-kinetic
  equation with the linearized pitch-angle collision operator to compute the $O(1)$ numerical
  coefficients in front of the banana, plateau, and Pfirsch–Schlüter particle and heat fluxes
  (e.g., $\sqrt{\pi}/2$ on the plateau and $O(1)$ integral factors in the banana regime). The
  Lean module formalizes the exact single-particle orbit geometry, trapped fraction, random-walk
  derivations, scaling laws, and continuous regime matching; the full drift-kinetic boundary
  layer calculation for the $O(1)$ numerical prefactors is not formalized here.

## To check

- Exact Russian title wording on the original *ZhETF* 53 (1967), no. 1, p. 348 print scan:
  bibliographies most commonly give «Явления переноса в разреженной плазме в тороидальных
  магнитных ловушках», while the English translation (*Sov. Phys. JETP* 26, 233) renders it as
  "Transport phenomena in a collisionless plasma in a toroidal magnetic system" (sometimes
  back-translated into Russian as «Явления переноса в бесстолкновительной плазме в тороидальной
  магнитной системе»).
- Exact equation numbers in *ZhETF* 53, pp. 348–359 (1967) for the banana, plateau, and
  Pfirsch–Schlüter particle diffusion and ion thermal conductivity formulas.
