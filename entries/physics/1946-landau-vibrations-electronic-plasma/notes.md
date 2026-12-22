## Background

In 1938, A. A. Vlasov formulated the collisionless kinetic equation for an electron plasma and
computed a dispersion relation for longitudinal electrostatic waves by taking the Cauchy principal
value of a singular velocity integral, obtaining real oscillation frequencies with zero damping.
Eight years later, in his 1946 *ZhETF* paper (published simultaneously in *J. Phys. USSR*),
L. D. Landau pointed out that Vlasov's integral along the real velocity axis is mathematically
ambiguous without solving the **initial-value problem**.

Applying the Laplace transform in time (with transform variable $p$ in the right half-plane
$\operatorname{Re} p > 0$, equivalently complex frequency $\omega = i p$ in the upper half-plane
$\operatorname{Im} \omega > 0$) and analytically continuing the dispersion function across the
real axis by deforming the velocity contour below the resonant pole $v = \omega / k$, Landau
made one of the foundational discoveries of twentieth-century theoretical physics: **collisionless
Landau damping**. Even though the Vlasov–Poisson system is strictly time-reversible and conserves
phase-space density along characteristics, macroscopic electrostatic waves in a Maxwellian plasma
decay exponentially in time as energy is transferred to resonant electrons moving near the wave
phase velocity $v_\phi = \omega / k$, where the velocity distribution has negative slope
$f_0'(v_\phi) < 0$.

Landau derived both the long-wavelength thermal dispersion relation
$\omega^2 \approx \omega_p^2(1 + 3 k^2 \lambda_D^2)$ (later popularized with Bohm and Gross) and
the classic exponentially small damping decrement
$$\gamma_L = -\sqrt{\frac{\pi}{8}}\,\frac{\omega_p}{(k \lambda_D)^3}
  \exp\!\left(-\frac{1}{2 (k \lambda_D)^2} - \frac{3}{2}\right),$$
noting explicitly the crucial thermal correction factor $e^{-3/2}$ arising from inserting
$\omega^2 = \omega_p^2(1 + 3 k^2 \lambda_D^2)$ into the resonant Maxwellian exponent.

Because Landau's 1946 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of free-streaming phase mixing,
the Landau–Gardner stability theorem, exact Maxwellian moments and the long-wavelength asymptotic
expansion, the Sokhotski–Plemelj boundary limit, and Landau's damping formula.

## Mathematical summary

We work in 1D velocity space with wavenumber $k > 0$, electron plasma frequency $\omega_p > 0$,
thermal speed $v_T = \sqrt{T / m} > 0$, Debye length $\lambda_D = v_T / \omega_p$, and Fourier–Laplace
convention $e^{i(k x - \omega t)}$ (so $\omega = \omega_r + i \gamma$ corresponds to Landau's
Laplace variable $p = -i \omega$ with $\operatorname{Re} p = \gamma = \operatorname{Im} \omega$).

### 1. Free-streaming Vlasov dynamics and phase mixing (§1)

Neglecting the self-consistent electric field in the linearized Vlasov equation yields the
free-streaming evolution for a spatial Fourier mode $k$:
$$\frac{\partial f}{\partial t} + i k v f = 0, \qquad f(0, v) = g(v).$$
1. **Exact solution & microscopic reversibility:** $f(t, v) = g(v)\,e^{-i k v t}$ solves the PDE
   exactly and preserves the phase-space amplitude pointwise, $|f(t, v)| = |g(v)|$ for all
   $t, v \in \mathbb{R}$—there is no microscopic dissipation.
2. **Macroscopic decay by phase mixing:** Despite pointwise amplitude conservation, the velocity
   integral (macroscopic perturbed charge density)
   $$\rho(t) = \int_{-\infty}^{\infty} g(v)\,e^{-i k v t}\,dv \longrightarrow 0 \qquad (t \to \infty)$$
   for every $k \ne 0$ and every $g \in L^1(\mathbb{R}, \mathbb{C})$ by the Riemann–Lebesgue lemma.
3. **Exact Maxwellian decay:** For a Gaussian initial perturbation
   $g(v) = e^{-v^2 / (2 v_T^2)}$, the Fourier integral evaluates in closed form to
   $$\rho(t) = \sqrt{2\pi}\,v_T \exp\!\left(-\frac{k^2 v_T^2 t^2}{2}\right),$$
   exhibiting super-exponential decay in time.

### 2. Landau dispersion function and the Landau–Gardner stability theorem (§1–§2)

For a spatially homogeneous equilibrium with velocity derivative $f_0' \in L^1(\mathbb{R})$,
Landau's longitudinal plasma dielectric function in the upper half-plane $\operatorname{Im}\omega > 0$
is
$$D(k, \omega) = 1 - \frac{\omega_p^2}{k^2} \int_{-\infty}^{\infty} \frac{f_0'(v)}{v - \omega / k}\,dv.$$
Writing $\omega / k = u + i \eta$ with $\eta = \operatorname{Im}\omega / k > 0$, the Cauchy kernel
decomposes into
$$\frac{1}{v - (u + i \eta)} = \frac{v - u}{(v - u)^2 + \eta^2} + i\,\frac{\eta}{(v - u)^2 + \eta^2},$$
giving
$$\operatorname{Re} D(k, \omega) = 1 - \frac{\omega_p^2}{k^2} \int_{-\infty}^{\infty}
  \frac{(v - u)\,f_0'(v)}{(v - u)^2 + \eta^2}\,dv, \qquad
  \operatorname{Im} D(k, \omega) = -\frac{\omega_p^2}{k^2} \int_{-\infty}^{\infty}
  \frac{\eta\,f_0'(v)}{(v - u)^2 + \eta^2}\,dv.$$

**Landau–Gardner no-instability theorem:** Suppose $f_0'$ is single-peaked around some velocity
$v_0$, meaning $(v - v_0) f_0'(v) \le 0$ for all $v \in \mathbb{R}$. If $D(k, \omega) = 0$ with
$\operatorname{Im} \omega > 0$ (and $\omega_p \ne 0$), then $\operatorname{Im} D = 0$ forces
$\int f_0'(v) / ((v - u)^2 + \eta^2)\,dv = 0$; adding $(u - v_0)$ times this vanishing integral to
$\operatorname{Re} D = 0$ yields
$$1 = \frac{\omega_p^2}{k^2} \int_{-\infty}^{\infty}
  \frac{(v - v_0)\,f_0'(v)}{(v - u)^2 + \eta^2}\,dv \le 0,$$
a contradiction. Thus $D(k, \omega) \ne 0$ throughout $\operatorname{Im}\omega > 0$: no
single-peaked equilibrium—and in particular no normalized 1D Maxwellian
$f_M(v) = (\sqrt{2\pi}\,v_T)^{-1} e^{-v^2 / (2 v_T^2)}$ with $f_M'(v) = -(v / v_T^2) f_M(v)$—can
support exponentially growing electrostatic modes.

### 3. Exact Maxwellian moments, asymptotic expansion, and Bohm–Gross dispersion (§2)

Using improper integration by parts $\int_{-\infty}^{\infty} \frac{d}{dx}[x^{2m+1} e^{-b x^2}]\,dx = 0$
together with the Gaussian integral $\int_{-\infty}^\infty e^{-b x^2}\,dx = \sqrt{\pi / b}$ and
odd symmetry, the normalized Maxwellian moments satisfy
$$\int f_M = 1, \qquad \int v f_M = 0, \qquad \int v^2 f_M = v_T^2, \qquad
  \int v^3 f_M = 0, \qquad \int v^4 f_M = 3 v_T^4.$$
Applying the exact algebraic identity
$$\frac{v}{v - z} = -\frac{v}{z} - \frac{v^2}{z^2} - \frac{v^3}{z^3} - \frac{v^4}{z^4}
  + \frac{v^5}{z^4 (v - z)} \qquad (z = \omega / k)$$
to $f_M'(v) = -(v / v_T^2) f_M(v)$ produces the exact decomposition
$$D_M(k, \omega) = 1 - \frac{\omega_p^2}{\omega^2}\!\left(1 + \frac{3 k^2 v_T^2}{\omega^2}\right)
  + \frac{\omega_p^2 k^2}{v_T^2 \omega^4} \int_{-\infty}^{\infty} \frac{v^5 f_M(v)}{v - \omega / k}\,dv.$$
Setting the principal part to zero yields Landau's Eq. (13),
$1 = (\omega_p^2 / \omega^2)(1 + 3 k^2 v_T^2 / \omega^2)$, whose exact positive root is
$\omega^2 = \frac{1}{2}\omega_p^2(1 + \sqrt{1 + 12 k^2 \lambda_D^2})$ and whose $O(k^2 \lambda_D^2)$
expansion is the **Bohm–Gross dispersion relation**
$$\omega_{\text{BG}}(k) = \sqrt{\omega_p^2 + 3 k^2 v_T^2}
  = \omega_p \sqrt{1 + 3 (k \lambda_D)^2} > \omega_p, \qquad
  v_g = \frac{d\omega_{\text{BG}}}{dk} = \frac{3 k v_T^2}{\omega_{\text{BG}}(k)}.$$

### 4. Sokhotski–Plemelj boundary limit and Landau's damping rate (§2)

Changing variables $v = u + \eta x$ in the Poisson kernel integral and applying dominated
convergence against $M (1 + x^2)^{-1}$ (with $\int_{-\infty}^\infty (1 + x^2)^{-1}\,dx = \pi$)
yields the exact **Sokhotski–Plemelj imaginary-part limit** for any bounded continuous $h$:
$$\lim_{\eta \to 0^+} \int_{-\infty}^{\infty} h(v)\,\frac{\eta}{(v - u)^2 + \eta^2}\,dv = \pi h(u).$$
Consequently, approaching the real axis from $\operatorname{Im}\omega > 0$ (Landau's contour),
$$\lim_{\gamma \to 0^+} \operatorname{Im} D(k, \omega_r + i \gamma)
  = -\pi \frac{\omega_p^2}{k^2} f_0'\!\left(\frac{\omega_r}{k}\right).$$
Expanding $D(k, \omega_r + i \gamma) \approx i \operatorname{Im} D(k, \omega_r + i 0^+)
+ i \gamma \,\partial_\omega \operatorname{Re} D|_{\omega_p} = 0$ with
$\partial_\omega(1 - \omega_p^2 / \omega^2)|_{\omega_p} = 2 / \omega_p$ gives the general
weak-damping rate
$$\gamma = -\frac{\operatorname{Im} D(k, \omega_r + i 0^+)}{2 / \omega_p}
  = \frac{\pi}{2}\,\frac{\omega_p^3}{k^2}\,f_0'\!\left(\frac{\omega_r}{k}\right),$$
establishing the **sign theorem**: $\gamma < 0$ (Landau damping) iff $f_0'(\omega_r / k) < 0$,
while $\gamma > 0$ (inverse Landau damping / bump-on-tail instability) iff $f_0'(\omega_r / k) > 0$.

Specializing to the Maxwellian $f_M'$ at the Bohm–Gross frequency $\omega_r = \omega_{\text{BG}}$
substitutes $-\omega_{\text{BG}}^2 / (2 k^2 v_T^2) = -1 / (2 (k \lambda_D)^2) - 3 / 2$, yielding
$$\gamma(\omega_{\text{BG}}) = \sqrt{1 + 3 (k \lambda_D)^2}\,\gamma_L, \qquad
  \gamma_L = -\sqrt{\frac{\pi}{8}}\,\frac{\omega_p}{(k \lambda_D)^3}
    \exp\!\left(-\frac{1}{2 (k \lambda_D)^2} - \frac{3}{2}\right) < 0.$$
In the cold-plasma / long-wavelength limit $k \lambda_D \to 0^+$, the essential singularity
$e^{-1/(2(k \lambda_D)^2)}$ dominates $(k \lambda_D)^{-3}$, so $\gamma_L \to 0$ super-exponentially.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Free-streaming Vlasov solution $\partial_t f + i k v f = 0$ | `freeStreaming_solves_vlasov` | proved |
| Pointwise phase-space norm conservation $\|f(t, v)\| = \|g(v)\|$ | `freeStreaming_norm_conserved` | proved |
| Macroscopic density decay $\rho(t) \to 0$ (Riemann–Lebesgue) | `phase_mixing_density_decay` | proved |
| Exact Maxwellian free-streaming Gaussian decay | `maxwellian_free_streaming_decay` | proved |
| Cauchy kernel real & imaginary parts | `cauchy_kernel_re`, `cauchy_kernel_im` | proved |
| Real & imaginary parts of $D(k, \omega)$ for $\operatorname{Im}\omega > 0$ | `landauDielectric_re`, `landauDielectric_im` | proved |
| Landau–Gardner stability for single-peaked equilibria | `no_growing_modes_of_single_peaked` | proved |
| Maxwellian derivative, single-peakedness & no growing modes | `maxwellian_hasDerivAt`, `maxwellian_single_peaked`, `maxwellian_no_growing_modes` | proved |
| Exact Maxwellian velocity moments ($0$th through $4$th) | `maxwellian_moment_zero`, `maxwellian_moment_two`, `maxwellian_moment_four` | proved |
| Exact asymptotic expansion of $D_M(k, \omega)$ with remainder | `maxwellian_dielectric_asymptotic_expansion` | proved |
| Bohm–Gross dispersion $\omega_{\text{BG}} > \omega_p$ & group velocity | `bohmGrossFreq_gt_plasmaFreq`, `bohmGross_group_velocity` | proved |
| Exact positive root of Landau's Eq. (13) quartic truncation | `truncated_dispersion_exact_root` | proved |
| Sokhotski–Plemelj / Poisson-kernel imaginary-part limit | `sokhotski_plemelj_im` | proved |
| Boundary limit $\lim_{\gamma \to 0^+} \operatorname{Im} D(k, \omega_r + i\gamma)$ | `landauDielectric_im_tendsto`, `maxwellian_landauDielectric_im_tendsto` | proved |
| Landau damping vs. bump-on-tail instability sign criterion | `landau_damping_sign` | proved |
| Landau's 1946 Maxwellian damping rate (at $\omega_p$ and $\omega_{\text{BG}}$) | `landau_damping_rate_maxwellian_at_plasmaFreq`, `landau_damping_rate_maxwellian` | proved |
| Strict negativity & super-exponential $k \lambda_D \to 0^+$ limit | `landauDampingMaxwellian_neg`, `landauDampingMaxwellian_tendsto_zero` | proved |

## How the formal statements match the paper

- **Laplace vs. complex-frequency convention:** Landau (1946) works with the Laplace transform
  variable $p$ in $\operatorname{Re} p > 0$ ($e^{pt}$). The Lean module uses the standard modern
  plasma-physics convention $\omega = i p$ in $\operatorname{Im} \omega > 0$ ($e^{-i \omega t}$),
  so $\operatorname{Re} p > 0 \iff \operatorname{Im} \omega > 0$ and damping corresponds to
  $\gamma = \operatorname{Im} \omega < 0$.
- **Unconditional Riemann–Lebesgue statement:** Because Mathlib's `Real.tendsto_integral_exp_smul_cocompact`
  holds for every function $g : \mathbb{R} \to \mathbb{C}$ (non-integrable functions have zero
  Bochner integral), `phase_mixing_density_decay` requires only $k \ne 0$ and applies in
  particular to every $g \in L^1(\mathbb{R}, \mathbb{C})$.
- **Exact asymptotic remainder:** Rather than asserting an informal truncation,
  `maxwellian_dielectric_asymptotic_expansion` proves an exact complex identity for every
  $\operatorname{Im} \omega > 0$ expressing $D_M(k, \omega)$ as the Landau Eq. (13) principal
  part $1 - (\omega_p^2/\omega^2)(1 + 3 k^2 v_T^2 / \omega^2)$ plus the explicit fifth-moment
  Cauchy integral remainder.
- **Role of the Bohm–Gross $e^{-3/2}$ factor:** Comparing
  `landau_damping_rate_maxwellian_at_plasmaFreq` and `landau_damping_rate_maxwellian` makes
  transparent why Landau's Eq. (14) carries the $O(1)$ factor $e^{-3/2}$: substituting
  $\omega_{\text{BG}}^2 = \omega_p^2(1 + 3 k^2 \lambda_D^2)$ into the exponential shifts the
  exponent by $-3/2$ independently of $k \lambda_D$, whereas the prefactor ratio
  $\sqrt{1 + 3 k^2 \lambda_D^2} = 1 + O(k^2 \lambda_D^2)$ tends to $1$ in the long-wavelength
  regime $k \lambda_D \ll 1$.
