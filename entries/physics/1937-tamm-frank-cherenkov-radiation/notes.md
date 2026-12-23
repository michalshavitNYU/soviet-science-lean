## Background

In 1934, P. A. Cherenkov (working under S. I. Vavilov at the Lebedev Physical Institute in Moscow)
discovered a faint, strongly polarized, bluish visible glow emitted by pure liquids under
$\gamma$-ray bombardment that could not be attributed to ordinary luminescence. Three years later,
in 1937, I. E. Tamm and I. M. Frank published «Когерентное излучение быстрого электрона в среде»
("Coherent visible radiation of fast electrons passing through matter") in *Doklady Akademii Nauk
SSSR* **14**, no. 3, 107–112 (with a concurrent English edition in *C. R. (Doklady) Acad. Sci.
URSS* **14**, no. 3, 109–114), providing the complete classical electrodynamic explanation of the
effect. Cherenkov, Frank, and Tamm were jointly awarded the 1958 Nobel Prize in Physics.

Whereas an electron moving uniformly in vacuum cannot radiate, Tamm and Frank showed that in a
refractive medium of index $n(\omega) > 1$ the phase velocity of light drops to $c / n(\omega)$.
Whenever a charged particle travels with uniform speed $v > c / n(\omega)$—still strictly
subluminal ($v < c$) in relativity—the elementary electromagnetic waves induced along its track
interfere constructively along a sharp forward Mach cone making the exact angle
$$\cos\theta_C = \frac{1}{\beta n}, \qquad \beta = \frac{v}{c},$$
with the velocity vector. Solving Maxwell's macroscopic equations in cylindrical coordinates by
Fourier transformation in time, they derived the celebrated **Frank–Tamm formula** for the
spectral energy radiated per unit path length:
$$\frac{d^2 E}{dz\,d\omega} = \frac{q^2}{c^2}\,\omega\left(1 - \frac{1}{\beta^2 n(\omega)^2}\right)
  = \frac{q^2}{c^2}\,\omega\,\sin^2\theta_C(\omega) \qquad (\beta n(\omega) > 1),$$
which underpins modern Cherenkov detectors across particle physics, astrophysics, and nuclear
engineering (Super-Kamiokande, IceCube, RICH detectors at CERN, and nuclear reactor monitoring).

Because the 1937 paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the kinematic threshold and emission
cone geometry, the 3D Huygens–Cherenkov wavefront envelope, the cylindrical Fourier–Maxwell radial
wavenumber dichotomy, the Frank–Tamm energy-loss and photon-yield formulas, and V. L. Ginzburg's
(1940) exact relativistic quantum-recoil refinement.

## Mathematical summary

### 1. Kinematic threshold and emission angle (§1)

For a particle moving at speed $v$ ($c > 0$, $\beta = v / c$) through a dielectric medium of
refractive index $n > 0$, define
$$\cos\theta_C = \frac{1}{\beta n}, \qquad \theta_C = \arccos\!\left(\frac{1}{\beta n}\right).$$

1. **Threshold equivalence:** $\beta n > 1 \iff v > c / n \iff (\beta n)^{-1} \in (0, 1)$.
2. **Impossibility in vacuum:** For any medium with $n \le 1$ and subluminal particle $0 < v < c$,
   $\beta n < 1$, so no Cherenkov radiation can occur.
3. **Angle range and trigonometric identities:** Whenever $\beta n > 1$,
   $$\theta_C \in \left(0, \frac{\pi}{2}\right), \qquad
     \cos\theta_C = \frac{1}{\beta n}, \qquad
     \sin^2\theta_C = 1 - \frac{1}{\beta^2 n^2}.$$
4. **Monotonicity and limits:** $\theta_C(\beta, n)$ is strictly increasing in both $\beta$ and
   $n$, closes smoothly to $\theta_C \to 0$ as $\beta \to (1/n)^+$, and saturates at the
   ultrarelativistic maximum cone angle $\theta_C \to \arccos(1/n)$ as $\beta \to 1^-$.

### 2. Exact 3D Huygens–Cherenkov wavefront envelope cone (§1)

At $t = 0$, a particle moving along the $z$-axis at speed $v > 0$ sits at the origin $(0,0,0)$.
The spherical electromagnetic wavefront emitted at past time $-\tau$ ($\tau > 0$) is centered at
$(0, 0, -v\tau)$ with radius $(c/n)\tau$, corresponding to the zero set of
$$F(\tau; \rho, z) = \rho^2 + (z + v\tau)^2 - \left(\frac{c}{n}\tau\right)^2.$$

1. **Envelope existence and cone equation:** Eliminating $\tau > 0$ from $F(\tau) = 0$ and
   $\partial F / \partial\tau = 2v(z + v\tau) - 2(c/n)^2\tau = 0$ yields a real tangency time
   $\tau = -vz / (v^2 - (c/n)^2) > 0$ for $\rho > 0$ **if and only if**
   $$v > \frac{c}{n}, \qquad z < 0, \qquad
     \frac{\rho}{-z} = \frac{1}{\sqrt{(vn/c)^2 - 1}}.$$
2. **Cone geometry and normal vector:** On this envelope cone,
   $$\frac{\rho}{-z} = \cot\theta_C = \tan\alpha, \qquad
     \alpha = \frac{\pi}{2} - \theta_C, \qquad
     \sin\alpha = \frac{c}{n v}, \qquad
     \rho\sin\theta_C + z\cos\theta_C = 0,$$
   proving that the cone has half-aperture $\alpha = \pi/2 - \theta_C$ and that its outward unit
   normal $(\sin\theta_C, \cos\theta_C)$ makes exact angle $\theta_C$ with the $+z$ velocity axis.
3. **Subluminal nesting:** When $0 \le v \le c / n$, earlier open wavefront balls strictly contain
   later ones ($\tau_1 < \tau_2 \implies B(\tau_1) \subsetneq B(\tau_2)$), so no envelope cone
   can form.

### 3. Fourier–Maxwell cylindrical wave equation & radial wavenumber dichotomy (§2, Eqs. (3)–(9))

Transforming the macroscopic Maxwell equations for a point charge $q$ moving along $z = vt$ into
temporal frequency $\omega$ fixes the axial phase dependence $e^{i\omega(z/v - t)}$, i.e., axial
wavenumber $k_z = \omega / v$, and reduces the cylindrical wave operator $(\nabla^2 + n^2\omega^2/c^2)$
to a radial Bessel/Helmholtz equation with squared radial wavenumber
$$s^2 = \left(\frac{\omega}{v}\right)^2\!\left[\left(\frac{vn}{c}\right)^2 - 1\right]
     = \left(\frac{n\omega}{c}\right)^2 - \left(\frac{\omega}{v}\right)^2.$$

1. **Exact sign dichotomy:** For $\omega \neq 0$ and $v, c, n > 0$,
   $$s^2 < 0 \iff v < \frac{c}{n}, \qquad
     s^2 = 0 \iff v = \frac{c}{n}, \qquad
     s^2 > 0 \iff v > \frac{c}{n}.$$
   Below threshold ($s^2 < 0$), the radial potential decays exponentially as the modified Bessel
   function $K_0(|s|\rho)$ with zero Poynting flux to infinity; above threshold ($s^2 > 0$), it
   becomes an outgoing cylindrical Hankel wave $H_0^{(1)}(s\rho)$ with real radial wavenumber
   $k_\rho = s = (\omega/v)\sqrt{(vn/c)^2 - 1}$.
2. **Medium light-cone dispersion and direction:** For $v > c/n$ and $\omega > 0$,
   $$k_z^2 + k_\rho^2 = \left(\frac{n\omega}{c}\right)^2, \qquad
     \frac{k_z}{\sqrt{k_z^2 + k_\rho^2}} = \frac{1}{\beta n} = \cos\theta_C, \qquad
     \frac{k_\rho}{\sqrt{k_z^2 + k_\rho^2}} = \sin\theta_C.$$

### 4. The Frank–Tamm spectral energy-loss formula (§2, Eq. (14))

Computing the radial Poynting flux through an infinite cylinder around the trajectory yields the
**Frank–Tamm formula** (Gaussian CGS units):
$$\frac{d^2 E}{dz\,d\omega} =
  \begin{cases}
    \dfrac{q^2}{c^2}\,\omega\left(1 - \dfrac{1}{(\beta n(\omega))^2}\right), & \beta n(\omega) > 1,\\[8pt]
    0, & \beta n(\omega) \le 1.
  \end{cases}$$

1. **Geometric form, positivity, and monotonicity:** Above threshold,
   $d^2E/(dz\,d\omega) = (q^2/c^2)\,\omega\sin^2\theta_C(\omega)$. It is nonnegative for all
   $\omega \ge 0$, strictly positive (for $q \neq 0, \omega > 0$) iff $v n(\omega) > c$, and
   monotonically increasing in both $v$ and $n(\omega)$.
2. **Constant-index band integrals and blue spectrum:** Over a transparent frequency interval
   $[\omega_1, \omega_2]$ ($0 < \omega_1 \le \omega_2$) where $n(\omega) \equiv n_0$ with
   $\beta n_0 > 1$,
   $$\frac{dE}{dz} = \frac{q^2}{2c^2}(\omega_2^2 - \omega_1^2)\!\left(1 - \frac{1}{\beta^2 n_0^2}\right),
     \qquad
     \frac{dN}{dz} = \int_{\omega_1}^{\omega_2}\!\frac{1}{\hbar\omega}\frac{d^2 E}{dz\,d\omega}\,d\omega
       = \frac{q^2}{\hbar c^2}(\omega_2 - \omega_1)\!\left(1 - \frac{1}{\beta^2 n_0^2}\right).$$
   Rewriting in wavelength $\lambda = 2\pi c/\omega$ and fine-structure constant
   $\alpha = q^2/(\hbar c)$ gives the classic detector yield
   $$\frac{dN}{dz} = 2\pi\alpha\left(\frac{1}{\lambda_2} - \frac{1}{\lambda_1}\right)\sin^2\theta_C.$$
   Because the photon spectrum is flat in $\omega$ (intensity $\propto \omega\,d\omega \propto d\lambda/\lambda^3$),
   Cherenkov radiation is strongly weighted toward short wavelengths—explaining its vivid blue color.
3. **Ultraviolet convergence requires dispersion:** Without dispersion ($n(\omega) \equiv n_0 > 1/\beta$),
   $\int_0^\Omega (d^2 E / (dz\,d\omega))\,d\omega = C\Omega^2 \to +\infty$ as $\Omega \to +\infty$.
   Physical high-frequency dispersion ($n(\omega) \to 1$ as $\omega \to \infty$) is thus essential
   for finite total radiation loss.

### 5. Relativistic energy–momentum conservation & quantum recoil (Ginzburg 1940)

In 1940, V. L. Ginzburg gave a complementary quantum derivation by applying exact relativistic
energy–momentum conservation to a particle of rest mass $m$, momentum $p$, and energy $E$
($E^2 - p^2 c^2 = m^2 c^4$, $\beta = pc/E$) emitting a medium photon of energy $\hbar\omega$ and
Minkowski momentum $p_\gamma = n\hbar\omega / c$ at angle $\theta$:
$$E' = E - \hbar\omega, \qquad
  p'^2 = p^2 + p_\gamma^2 - 2p p_\gamma\cos\theta, \qquad
  E'^2 - p'^2 c^2 = m^2 c^4.$$
Eliminating $E'$ and $p'$ gives the exact quantum Cherenkov angle relation
$$\cos\theta = \frac{1}{\beta n} + \frac{\hbar\omega\,(n^2 - 1)}{2 p c n}.$$
For any refractive medium ($n > 1$), the recoil correction is strictly positive (slightly
narrowing the cone and raising the effective threshold, so $\beta n > 1$ remains strictly
necessary), and in the classical limit $\hbar \to 0$ it recovers the exact Tamm–Frank law
$\cos\theta \to 1 / (\beta n)$.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Cherenkov threshold equivalence ($\beta n > 1 \iff v > c/n \iff \cos\theta_C \in (0,1)$) | `cherenkov_threshold_iff` | proved |
| Impossibility in vacuum / $n \le 1$ for $0 < v < c$ | `cherenkov_vacuum_impossible` | proved |
| Range $\theta_C \in (0,\pi/2)$, $\cos\theta_C = 1/(\beta n)$, $\sin^2\theta_C = 1 - 1/(\beta n)^2$ | `cherenkovAngle_mem_Ioo` | proved |
| Strict monotonicity of $\theta_C$ in $\beta$ and in $n$ | `cherenkovAngle_strictMono_beta`, `cherenkovAngle_strictMono_n` | proved |
| Threshold limit $\theta_C \to 0$ and ultrarelativistic limit $\theta_C \to \arccos(1/n)$ | `cherenkovAngle_threshold_limit`, `cherenkovAngle_ultrarelativistic_limit` | proved |
| Exact 3D Huygens–Cherenkov wavefront envelope existence & cone equation | `huygens_envelope_exists_iff` | proved |
| Cone slope $\cot\theta_C$, half-aperture $\sin\alpha = c/(nv)$, normal orthogonality | `huygens_cone_angle_eq_cherenkov` | proved |
| Strict nesting of subluminal spherical wavefronts ($v \le c/n$) | `subluminal_wavefronts_nested` | proved |
| Radial Helmholtz dispersion $s^2 = (n\omega/c)^2 - (\omega/v)^2$ & sign dichotomy | `radialWavenumberSq_eq_dispersion`, `radialWavenumberSq_sign_dichotomy` | proved |
| Wavevector light-cone dispersion & direction cosines $(\cos\theta_C, \sin\theta_C)$ | `cherenkov_wavevector_identities` | proved |
| Frank–Tamm $\sin^2\theta_C$ identity, nonnegativity, and strict positivity criterion | `frankTammSpectral_eq_sin_sq`, `frankTammSpectral_nonneg`, `frankTammSpectral_pos_iff` | proved |
| Monotonicity of Frank–Tamm spectrum in $v$ and $n(\omega)$ | `frankTammSpectral_mono_v`, `frankTammSpectral_mono_n` | proved |
| Integrated energy loss & photon yield (frequency and wavelength forms) | `frankTamm_integrated_energy`, `frankTamm_photon_yield`, `frankTamm_photon_yield_wavelength` | proved |
| Ultraviolet divergence of nondispersive Frank–Tamm integral as $\Omega \to +\infty$ | `frankTamm_requires_dispersion` | proved |
| Relativistic quantum Cherenkov cosine (Ginzburg 1940) & positive recoil shift | `quantum_cherenkov_cos`, `quantum_recoil_pos`, `quantum_cherenkov_requires_superluminal` | proved |
| Classical Frank–Tamm limit as $\hbar \to 0$ | `quantumCherenkovCos_tendsto_classical` | proved |

## How the formal statements match the paper

- **Gaussian CGS units:** Following Tamm and Frank (1937, §2, Eq. (14)), the spectral energy loss
  is written in Gaussian CGS units as $(q^2/c^2)\,\omega(1 - 1/(\beta n(\omega))^2)$ with particle
  charge $q$ (electron charge $e$ in the original paper).
- **Huygens cone and cylindrical Maxwell derivation:** Sections 1–3 formalize both the geometric
  wavefront-envelope argument of §1 (`huygens_envelope_exists_iff`,
  `huygens_cone_angle_eq_cherenkov`, `subluminal_wavefronts_nested`) and the exact Fourier-space
  wavevector/Helmholtz parameter structure of §2 (`radialWavenumberSq_sign_dichotomy`,
  `cherenkov_wavevector_identities`).
- **Quantum recoil (Ginzburg 1940):** Section 5 formalizes the exact relativistic Minkowski-photon
  conservation law $\cos\theta = 1/(\beta n) + \hbar\omega(n^2 - 1)/(2pcn)$ (which also equals
  $1/(\beta n) + (\hbar\omega / (2E))(n^2 - 1)/(\beta n)$ via $p = E\beta/c$) and proves its
  exact convergence to the classical Tamm–Frank formula as $\hbar \to 0$.
