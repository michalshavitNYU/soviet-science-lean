## Background

In July 1960, Roald Z. Sagdeev and Vitaly D. Shafranov published a concise four-page paper in
*Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki* (ZhETF **39**, 181–184; English translation
in *Soviet Physics JETP* **12** (1), 130–132, 1961) establishing one of the foundational results
of kinetic plasma physics: **the electromagnetic cyclotron instability of a magnetized plasma
with temperature anisotropy**.

Prior fluid and hydrodynamic studies (such as the firehose and mirror instabilities in
Chew–Goldberger–Low theory) had shown that a magnetized plasma with $T_\perp \neq T_\parallel$
becomes unstable only when the pressure anisotropy exceeds a finite threshold controlled by the
plasma beta ($\beta \sim 1$). Sagdeev and Shafranov showed that in kinetic Vlasov–Maxwell theory,
**this threshold disappears completely**: for parallel-propagating circularly polarized
electromagnetic waves ($\mathbf{k} \parallel \mathbf{B}_0$), *any* excess of perpendicular over
parallel temperature ($T_\perp > T_\parallel$), no matter how small, destabilizes an open band of
frequencies below the cyclotron frequency $\Omega$ through cyclotron resonance with particles in
the velocity tail.

Because the original paper remains in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of the dispersion, kinetic
pitch-angle resonance, instability criterion, and asymptotic tail-scaling theorems.

## What the paper does

### 1. Cyclotron resonance and the parallel dispersion branch

Consider a circularly polarized electromagnetic wave with frequency $\omega \in (0, \Omega)$ and
wavenumber $k > 0$ propagating parallel to a uniform magnetic field $\mathbf{B}_0$ in a magnetized
species with cyclotron frequency $\Omega > 0$ and plasma frequency $\omega_p > 0$ (describing,
for instance, right-hand electron whistlers with $\Omega = |\Omega_e|$ or left-hand ion-cyclotron
waves with $\Omega = \Omega_i$).

Particles whose parallel velocity $v_\parallel$ satisfies the Doppler-shifted cyclotron resonance
condition $\omega - k v_\parallel = \Omega$ have resonant velocity
$$v_{\mathrm{res}}(\omega, k, \Omega) = \frac{\omega - \Omega}{k}.$$
For $0 < \omega < \Omega$ and $k > 0$, $v_{\mathrm{res}} < 0$: resonant particles travel opposite
to the wave so that the wave frequency is Doppler-upshifted into their cyclotron frequency. As
$\omega \to \Omega^-$, $|v_{\mathrm{res}}| \to 0$.

In the weak-growth / tail-resonance regime ($|v_{\mathrm{res}}| \gg v_{T\parallel}$), the real
part of the dispersion relation reduces to the cold-plasma parallel branch
$$D(\omega, k) = c^2 k^2 - \omega^2 - \frac{\omega_p^2 \omega}{\Omega - \omega} = 0.$$
For every $\omega \in (0, \Omega)$, there is a unique positive wavenumber
$$k(\omega) = \frac{1}{c}\sqrt{\omega^2 + \frac{\omega_p^2 \omega}{\Omega - \omega}} > 0,$$
which increases strictly from $0$ (as $\omega \to 0^+$) to $+\infty$ (at the cyclotron resonance
cutoff $\omega \to \Omega^-$). Its frequency derivative is strictly negative,
$$\frac{\partial D}{\partial \omega} = -\left(2\omega + \frac{\omega_p^2 \Omega}{(\Omega - \omega)^2}\right) =: -W(\omega) < 0,$$
confirming strictly positive wave energy $W(\omega) > 0$. Moreover, both the phase velocity
$v_\phi(\omega) = \omega / k(\omega)$ and the group velocity
$v_g(\omega) = (dk/d\omega)^{-1} = 2 c^2 k(\omega) / W(\omega)$ are strictly subluminal
($0 < v_\phi, v_g < c$) throughout $(0, \Omega)$.

### 2. Bi-Maxwellian pitch-angle operator and free-energy geometry

In linearized Vlasov–Maxwell theory, the anti-Hermitian (Landau-pole residue) contribution to
the transverse dispersion function is governed by the kinetic pitch-angle differential operator
$$\mathcal{L}_{\omega, k}[f_0](v_z, v_\perp)
  = \left(1 - \frac{k v_z}{\omega}\right)\frac{\partial f_0}{\partial v_\perp}
    + \frac{k v_\perp}{\omega}\frac{\partial f_0}{\partial v_z}$$
evaluated at $v_z = v_{\mathrm{res}}$. For a bi-Maxwellian equilibrium
$$f_0(v_z, v_\perp) = C \exp\!\left(-\frac{v_z^2}{v_{T\parallel}^2} - \frac{v_\perp^2}{v_{T\perp}^2}\right), \qquad
  \frac{T_\perp}{T_\parallel} = \frac{v_{T\perp}^2}{v_{T\parallel}^2},$$
differentiating directly and evaluating at $v_z = (\omega - \Omega)/k$ gives the exact identity
$$\mathcal{L}_{\omega, k}[f_0](v_{\mathrm{res}}, v_\perp)
  = \frac{2 v_\perp}{\omega v_{T\perp}^2}\, f_0(v_{\mathrm{res}}, v_\perp)
    \left[\left(\frac{T_\perp}{T_\parallel} - 1\right)(\Omega - \omega) - \omega\right].$$
Geometrically, the tangent vector $\mathbf{t} = (v_\perp, \omega/k - v_z)$ of $\mathcal{L}_{\omega, k}$
is orthogonal to $\nabla E_{\mathrm{wf}}$ where
$E_{\mathrm{wf}}(v_z, v_\perp) = \frac{1}{2}\bigl((v_z - \omega/k)^2 + v_\perp^2\bigr)$ is the
specific kinetic energy in the wave frame, while along $\mathbf{t}$ the lab-frame energy
$E_{\mathrm{lab}}(v_z, v_\perp) = \frac{1}{2}(v_z^2 + v_\perp^2)$ increases at rate
$(\omega/k) v_\perp > 0$. Thus $\mathcal{L}_{\omega, k}[f_0] > 0$ signals a population inversion
along constant-$E_{\mathrm{wf}}$ pitch-angle diffusion circles, allowing resonant particles to
release perpendicular kinetic energy into the wave.

### 3. Exact Sagdeev–Shafranov instability criterion and absence of threshold

Integrating the Landau residue over $v_\perp$ gives the imaginary part of the dispersion function
$$\operatorname{Im} D(\omega, k)
  = \frac{\sqrt{\pi}\,\omega_p^2}{k v_{T\parallel}}
    \left[\left(\frac{T_\perp}{T_\parallel} - 1\right)(\Omega - \omega) - \omega\right]
    \exp\!\left(-\frac{(\omega - \Omega)^2}{k^2 v_{T\parallel}^2}\right),$$
and the weak-growth perturbation rate $\gamma = -\operatorname{Im} D / \partial_\omega D_{\mathrm{cold}} = \operatorname{Im} D / W(\omega)$.
Using the algebraic identity
$$\left(\frac{T_\perp}{T_\parallel} - 1\right)(\Omega - \omega) - \omega
  = \frac{T_\perp}{T_\parallel}\left[\left(1 - \frac{T_\parallel}{T_\perp}\right)\Omega - \omega\right]
  = A\Omega - (A + 1)\omega, \qquad A := \frac{T_\perp}{T_\parallel} - 1,$$
together with positivity of the prefactor and wave energy $W(\omega) > 0$, yields the exact
**Sagdeev–Shafranov instability criterion** for every $\omega \in (0, \Omega)$:
$$\gamma(\omega) > 0 \iff \frac{\omega}{\Omega} < 1 - \frac{T_\parallel}{T_\perp} = \frac{A}{A + 1}.$$
Two sharp consequences follow immediately:

1. **Absence of an anisotropy threshold:** For *every* $T_\perp > T_\parallel > 0$, the marginal
   cutoff frequency $\omega_{\max} = \Omega(1 - T_\parallel / T_\perp)$ lies strictly in
   $(0, \Omega)$, and every parallel mode in the nonempty open band $(0, \omega_{\max})$ is
   strictly unstable ($\gamma(\omega) > 0$).
2. **Universal cyclotron damping for $T_\perp \le T_\parallel$:** Whenever $0 < T_\perp \le T_\parallel$
   (including an isotropic Maxwellian $T_\perp = T_\parallel$), $\gamma(\omega) < 0$ for every
   $\omega \in (0, \Omega)$.

### 4. Resonant energy exponent and exponential smallness at weak anisotropy

Along the cold dispersion branch $k = k(\omega)$, the dimensionless resonant energy exponent
$\zeta(\omega) = (\Omega - \omega)^2 / (k(\omega)^2 v_{T\parallel}^2)$ simplifies to
$$\zeta(\omega)
  = \frac{c^2 (\Omega - \omega)^3}{\omega\bigl(\omega_p^2 + \omega(\Omega - \omega)\bigr) v_{T\parallel}^2}
  = \frac{\omega_p^2}{\omega_p^2 + \omega(\Omega - \omega)}\,\zeta_{\mathrm{whistler}}(\omega),$$
where $\beta_\parallel = \omega_p^2 v_{T\parallel}^2 / (c^2 \Omega^2)$ is the parallel plasma beta
and $\zeta_{\mathrm{whistler}}(\omega) = (\Omega - \omega)^3 / (\beta_\parallel \omega \Omega^2)$
is the dense-plasma whistler limit ($\omega_p^2 \gg \omega \Omega$). The exponent $\zeta(\omega)$
is strictly decreasing on $(0, \Omega)$, and at the upper cutoff $\omega_{\max} = \Omega A/(A+1)$,
$$\zeta_{\mathrm{whistler}}(\omega_{\max}) = \frac{1}{\beta_\parallel A (A + 1)^2}.$$
Hence throughout the entire unstable band $\omega \in (0, \omega_{\max})$, the Boltzmann tail
factor is bounded above by $\exp\!\left(-1 / (\beta_\parallel A (A + 1)^2)\right)$, which vanishes
faster than every power $A^n$ as $A \to 0^+$. This explains why fluid expansions—which only
capture polynomial terms in the anisotropy—miss the Sagdeev–Shafranov tail instability.

## What the Lean file proves

| Paper / Mathematics | Lean | Status |
|---|---|---|
| Cyclotron resonance $\omega - k v_{\mathrm{res}} = \Omega$, $v_{\mathrm{res}} < 0$, $|v_{\mathrm{res}}| \to 0$ | `resonantVelocity_spec`, `resonantVelocity_neg`, `resonantVelocity_abs_tendsto_zero` | proved |
| Unique cold dispersion branch $k(\omega)$ on $(0, \Omega)$ | `coldDispersion_eq_zero_iff`, `coldDispersion_existsUnique_pos` | proved |
| Exact $\partial_\omega D = -W(\omega)$ and positive wave energy $W(\omega) > 0$ | `coldDispersion_hasDerivAt`, `waveEnergyFactor_pos` | proved |
| Monotonicity, group velocity $dk/d\omega = 1/v_g$, and limits of $k(\omega)$ | `coldWavenumber_strictMonoOn`, `coldWavenumber_hasDerivAt`, `coldWavenumber_tendsto_zero`, `coldWavenumber_tendsto_atTop` | proved |
| Subluminal phase and group velocities $0 < v_\phi, v_g < c$ | `coldPhaseVelocity_lt_c`, `coldGroupVelocity_lt_c` | proved |
| Equivalence of Sagdeev–Shafranov anisotropy sign forms | `anisotropyFactor_eq_margin`, `anisotropyFactor_eq_A` | proved |
| Bi-Maxwellian pitch-angle operator at cyclotron resonance | `biMaxwellian_pitchAngleOperator_at_resonance` | proved |
| Wave-frame energy conservation & lab-frame energy slope along tangent | `waveFrameEnergy_tangent_identities` | proved |
| Landau perturbation identity $\gamma = -\operatorname{Im} D / \partial_\omega D_{\mathrm{cold}}$ | `growthRate_eq_landau_perturbation` | proved |
| Exact Sagdeev–Shafranov instability, damping, and marginal criteria | `sagdeev_shafranov_instability_iff`, `_anisotropy`, `sagdeev_shafranov_damping_iff`, `sagdeev_shafranov_marginal_iff` | proved |
| Absence of anisotropy threshold for every $T_\perp > T_\parallel > 0$ | `no_anisotropy_threshold` | proved |
| Universal cyclotron damping for $0 < T_\perp \le T_\parallel$ | `universal_damping_of_Tperp_le_Tpar` | proved |
| Exact cold-branch exponent $\zeta(\omega)$, strict antitonicity, and whistler relation | `coldResonanceExponent_eq`, `coldResonanceExponent_strictAntiOn`, `coldResonanceExponent_eq_whistler_mul` | proved |
| Marginal whistler exponent $\zeta_{\mathrm{whistler}}(\omega_{\max}) = (\beta_\parallel A (A+1)^2)^{-1}$ | `whistlerResonanceExponent_at_marginal` | proved |
| Uniform exponential tail bound and flatness $e^{-1/(\beta_\parallel A(A+1)^2)}/A^n \to 0$ | `whistler_tail_exponential_bound_on_unstable_band`, `whistler_marginal_exp_flat_as_anisotropy_zero` | proved |

## How the formal statements match the paper

- **Explicit weak-growth kinetic model:** The real part of the parallel transverse dispersion
  relation is modeled by the cold-plasma branch $D(\omega, k) = c^2 k^2 - \omega^2 - \omega_p^2 \omega / (\Omega - \omega)$,
  and the imaginary part by the Landau-pole residue $\operatorname{Im} D(\omega, k)$ of a
  single resonant magnetized bi-Maxwellian species (applicable both to electron whistlers and to
  electromagnetic ion-cyclotron waves with a neutralizing background).
- **First-principles derivation of the sign factor:** Rather than taking the anisotropy factor
  $[(T_\perp/T_\parallel - 1)(\Omega - \omega) - \omega]$ as an unexplained ansatz,
  `biMaxwellian_pitchAngleOperator_at_resonance` derives it directly via Mathlib's `HasDerivAt`
  from the bi-Maxwellian distribution $f_0(v_z, v_\perp) = C \exp(-v_z^2/v_{T\parallel}^2 - v_\perp^2/v_{T\perp}^2)$,
  and `waveFrameEnergy_tangent_identities` establishes the underlying wave-frame energy-contour
  geometry.
- **Thermal-speed convention:** We use the standard Gaussian convention
  $v_{T\parallel}^2 = 2 T_\parallel / m$, $v_{T\perp}^2 = 2 T_\perp / m$ (so
  $T_\perp / T_\parallel = v_{T\perp}^2 / v_{T\parallel}^2$ and the Boltzmann exponent is
  $-(\Omega - \omega)^2 / (k^2 v_{T\parallel}^2)$).

## To check

- Exact equation numbering and species notation (electron vs. ion cyclotron notation $\omega_H$ /
  $\omega_0$ in the original Russian print of *ZhETF* **39**, pp. 181–184) should be verified
  against a scan of the 1960 issue.
- Sagdeev & Shafranov (1960) also discuss the two-species case and the opposite anisotropy regime
  ($T_\parallel > T_\perp$, where oblique / low-frequency firehose and cyclotron modes arise for
  a two-component electron–ion plasma); the present Lean module focuses on the parallel
  single-species cyclotron-resonance instability driven by $T_\perp > T_\parallel$.
