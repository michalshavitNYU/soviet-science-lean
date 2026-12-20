## Background

In 1962, V. N. Oraevskii and R. Z. Sagdeev published a short, landmark paper in *Zhurnal
Tekhnicheskoi Fiziki* (*ЖТФ* **32**, no. 11, pp. 1291–1296; English translation in *Soviet Physics
– Technical Physics* **7**, no. 11, pp. 955–958, 1963) introducing the **three-wave parametric decay
instability** (*распадная неустойчивость*) of finite-amplitude waves in nonlinear dispersive media.
Registered later as USSR Scientific Discovery No. 235, their work showed that a steady monochromatic
wave of frequency $\omega_0$ and wavevector $\mathbf{k}_0$ is generically unstable against resonant
decay into two lower-frequency daughter waves satisfying the phase-matching conditions
$$\omega_0 = \omega_1 + \omega_2, \qquad \mathbf{k}_0 = \mathbf{k}_1 + \mathbf{k}_2,$$
whereas waves whose dispersion spectrum admits no such resonant triad—or that couple only via
up-conversion $\omega_0 + \omega_1 = \omega_2$—are stable at lowest nonlinear order. Together with
Galeev–Karpman (1963) and Zakharov's subsequent weak-turbulence and wave-collapse theories, this
paper became a cornerstone of nonlinear plasma physics, nonlinear optics, and wave turbulence.

Because the 1962 paper remains in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the dispersion-spectrum criteria,
linearized parametric instability and stability theorems, and the nonlinear resonant three-wave
system.

## Mathematical structure of the paper

### 1. Decay vs. non-decay dispersion spectra

A single-branch dispersion relation $\omega(k)$ allows collinear three-wave decay of a pump mode
$k_0 = k_1 + k_2$ ($k_1, k_2 > 0$) only if $\omega(k_1 + k_2) = \omega(k_1) + \omega(k_2)$.

1. **General non-decay criterion:** Whenever the phase velocity $v_{\mathrm{ph}}(k) = \omega(k)/k$
   is strictly decreasing on $(0, \infty)$—in particular, whenever $\omega$ is strictly concave on
   $[0, \infty)$ with $\omega(0) \ge 0$—the dispersion relation is **strictly subadditive**:
   $$\omega(k_1 + k_2) < \omega(k_1) + \omega(k_2) \qquad (k_1, k_2 > 0),$$
   so collinear self-decay is impossible. If in addition $\omega$ is monotone on $[0, \infty)$,
   then by the triangle inequality $\|\mathbf{k}_1 + \mathbf{k}_2\| \le \|\mathbf{k}_1\| +
   \|\mathbf{k}_2\|$, even **non-collinear** isotropic decay in any dimension (in particular
   $\mathbb{R}^3$) is strictly impossible:
   $$\omega(\|\mathbf{k}_1 + \mathbf{k}_2\|) \le \omega(\|\mathbf{k}_1\| + \|\mathbf{k}_2\|)
     < \omega(\|\mathbf{k}_1\|) + \omega(\|\mathbf{k}_2\|) \qquad (\mathbf{k}_1, \mathbf{k}_2 \neq 0).$$

2. **Stability of dispersive ion-acoustic waves:** For longitudinal ion-acoustic oscillations in a
   plasma with sound speed $c_s > 0$ and electron Debye length $\lambda_D > 0$,
   $$\omega_s(k) = \frac{c_s k}{\sqrt{1 + k^2 \lambda_D^2}},$$
   the phase velocity $c_s / \sqrt{1 + k^2 \lambda_D^2}$ is strictly decreasing on $(0, \infty)$
   and $\omega_s$ is strictly increasing on $[0, \infty)$. Consequently, ion-acoustic waves are
   strictly non-decaying against self-decay into two ion-acoustic waves in both 1D and 3D—the
   headline stability result of Oraevskii and Sagdeev (1962).

3. **Instability of Langmuir waves ($L \to L' + s$):** By contrast, an electron Langmuir wave can
   decay into a lower-frequency Langmuir wave plus an ion-acoustic wave:
   $$\omega_L(k_0) = \omega_L(k_1) + \omega_s(k_2), \qquad k_0 = k_1 + k_2.$$
   - In the **Bohm–Gross approximation**
     $\omega_L(k) = \omega_{pe} + \frac{3 v_{Te}^2}{2 \omega_{pe}} k^2$ coupled to
     $\omega_s(k) = c_s |k|$, there exists a nontrivial ($k_2 \neq 0$) collinear decay resonance
     for $k_0 > 0$ **if and only if** the pump wavenumber exceeds the exact threshold
     $$k_* = \frac{c_s \omega_{pe}}{3 v_{Te}^2} \qquad \Longleftrightarrow \qquad
       v_g(k_0) = \frac{3 v_{Te}^2}{\omega_{pe}} k_0 > c_s,$$
     i.e., the Langmuir group velocity exceeds the ion-acoustic speed. Above threshold, the
     resonant daughter wavenumbers are uniquely determined:
     $$k_2 = 2(k_0 - k_*) > 0, \qquad k_1 = 2 k_* - k_0.$$
     In particular, for $k_* < k_0 < 2 k_*$ the daughter Langmuir wave is co-propagating ($k_1 > 0$),
     while for $k_0 > 2 k_*$ it is backscattered ($k_1 < 0$).
   - For the **exact square-root Langmuir dispersion**
     $\omega_L^{\mathrm{ex}}(k) = \sqrt{\omega_{pe}^2 + 3 v_{Te}^2 k^2}$, the exact group velocity
     $v_g^{\mathrm{ex}}(k) = 3 v_{Te}^2 k / \sqrt{\omega_{pe}^2 + 3 v_{Te}^2 k^2}$ is strictly
     increasing and bounded above by $\sqrt{3}\, v_{Te}$. Exceeding $c_s$ requires
     $c_s < \sqrt{3}\, v_{Te}$ and $k_0 > k_*^{\mathrm{ex}}$, where
     $$k_*^{\mathrm{ex}} = \frac{c_s \omega_{pe}}{\sqrt{3 v_{Te}^2 (3 v_{Te}^2 - c_s^2)}}.$$
     Using the Intermediate Value Theorem (existence) and the Mean Value Theorem (non-existence
     below threshold), resonant decay into linear ion-acoustic waves exists iff
     $c_s^2 < 3 v_{Te}^2$ and $k_0 > k_*^{\mathrm{ex}}$, and IVT further yields exact resonant
     decay solutions into full dispersive ion-acoustic waves $\omega_s(k) = c_s k / \sqrt{1 + k^2 \lambda_D^2}$.

### 2. Linearized parametric coupled-mode equations

Holding the pump wave amplitude $a_0$ constant in the small-perturbation regime, the two daughter
amplitudes $(a_1, a_2)$ satisfy two qualitatively opposite linear systems depending on whether the
resonance is of decay type or up-conversion type:

- **Decay coupling** ($\omega_0 \approx \omega_1 + \omega_2$, mismatch
  $\Delta = \omega_0 - \omega_1 - \omega_2$):
  $$\dot{a}_1 = V a_0 \bar{a}_2 e^{-i \Delta t}, \qquad
    \dot{a}_2 = V a_0 \bar{a}_1 e^{-i \Delta t}.$$
  Transforming to the rotating frame $b_1(t) = a_1(t) e^{i (\Delta/2) t}$,
  $b_2(t) = \bar{a}_2(t) e^{-i (\Delta/2) t}$ produces an autonomous $2 \times 2$ system with
  characteristic equation
  $$\lambda^2 = \gamma_0^2 - \left(\frac{\Delta}{2}\right)^2, \qquad \gamma_0 = |V a_0|.$$
  A positive real growth rate $\gamma = \sqrt{\gamma_0^2 - (\Delta/2)^2} > 0$ exists **if and
  only if** $|\Delta| < 2 \gamma_0$, attaining its maximum $\gamma = \gamma_0 = |V a_0|$ at exact
  resonance $\Delta = 0$. Inside the unstable band $|\Delta| < 2 \gamma_0$, the explicit eigenmode
  $$a_1(t) = c (V a_0) e^{(\gamma - i \Delta/2) t}, \qquad
    a_2(t) = c \!\left(\gamma + i \frac{\Delta}{2}\right) e^{(\gamma - i \Delta/2) t}$$
  solves the exact coupled ODEs and grows exponentially: $|a_1(t)| = |a_2(t)| = c \gamma_0 e^{\gamma t} \to +\infty$.
  Conversely, off resonance ($|\Delta| > 2 \gamma_0$), the rotating-frame quadratic form
  $$Q(t) = \frac{\Delta}{2} \left(|b_1(t)|^2 + |b_2(t)|^2\right) + 2 \operatorname{Im}\!\left(V a_0 \bar{b}_1(t) b_2(t)\right)$$
  is exactly conserved and positive/negative definite, yielding the global uniform bound
  $$|a_1(t)|^2 + |a_2(t)|^2 \le \frac{|\Delta| + 2 \gamma_0}{|\Delta| - 2 \gamma_0}
    \left(|a_1(0)|^2 + |a_2(0)|^2\right) \qquad \forall t \in \mathbb{R}.$$

- **Non-decay / up-conversion coupling** ($\omega_0 + \omega_1 \approx \omega_2$, mismatch
  $\Delta = \omega_0 + \omega_1 - \omega_2$):
  $$\dot{a}_1 = -\overline{V a_0}\, a_2 e^{i \Delta t}, \qquad
    \dot{a}_2 = V a_0\, a_1 e^{-i \Delta t}.$$
  Here the total perturbation wave action $|a_1(t)|^2 + |a_2(t)|^2$ is **identically conserved**
  for all $t \in \mathbb{R}$, regardless of the pump amplitude $|a_0|$ or mismatch $\Delta$, and
  the rotating-frame characteristic equation is $\lambda^2 = -(\gamma_0^2 + (\Delta/2)^2) \le 0$
  (purely imaginary spectrum): up-conversion is unconditionally Lyapunov stable.

### 3. Full nonlinear three-wave system and Manley–Rowe relations

Including pump depletion at exact resonance ($\Delta = 0$) gives the canonical Hamiltonian
three-wave ODE system
$$\dot{a}_0 = -i V a_1 a_2, \qquad
  \dot{a}_1 = -i \bar{V} a_0 \bar{a}_2, \qquad
  \dot{a}_2 = -i \bar{V} a_0 \bar{a}_1.$$
Writing wave actions $N_j(t) = |a_j(t)|^2$, the system admits:

1. **Manley–Rowe invariants:** $\frac{d}{dt}(N_0 + N_1) = 0$, $\frac{d}{dt}(N_0 + N_2) = 0$,
   and $\frac{d}{dt}(N_1 - N_2) = 0$.
2. **Wave-energy conservation:** Whenever $\omega_0 = \omega_1 + \omega_2$,
   $\frac{d}{dt}(\omega_0 N_0 + \omega_1 N_1 + \omega_2 N_2) = 0$.
3. **Hamiltonian conservation:** $H(t) = 2 \operatorname{Re}(V \bar{a}_0 a_1 a_2)$ satisfies
   $\frac{dH}{dt} = 0$.
4. **Exact pump-depletion $\operatorname{sech}/\tanh$ soliton-in-time:** On the symmetric manifold
   $N_1 = N_2$ with $H = 0$, for any $V \neq 0$ and $A > 0$,
   $$a_0(t) = -i \frac{V}{|V|} A \tanh(A |V| t), \qquad
     a_1(t) = a_2(t) = A \operatorname{sech}(A |V| t)$$
   solves the full nonlinear ODEs exactly, with $N_0(t) + N_1(t) = A^2$, asymptotic pure-pump
   states $N_0(\pm \infty) = A^2$, $N_1(\pm \infty) = 0$, and complete pump depletion
   $N_0(0) = 0$, $N_1(0) = N_2(0) = A^2$ at $t = 0$.

## What the Lean file proves

| Paper / Topic | Lean | Status |
|---|---|---|
| Decreasing $\omega(k)/k$ / strict concavity $\implies$ collinear non-decay | `strict_subadditive_of_strictAnti_phaseVelocity`, `nondecay_collinear_of_strictAnti_phaseVelocity`, `nondecay_collinear_of_strictConcave` | proved |
| Monotone + decreasing $\omega(k)/k$ $\implies$ 3D / isotropic non-decay | `nondecay_isotropic_of_monotone_strictAnti_phaseVelocity` | proved |
| Ion-acoustic wave stability (1D & 3D self-decay impossible) | `ionAcousticDisp_phaseVelocity_strictAnti`, `ionAcoustic_strictly_subadditive`, `ionAcoustic_nondecay_1D`, `ionAcoustic_nondecay_isotropic` | proved |
| Bohm–Gross Langmuir decay threshold, unique wavenumbers & backscatter | `langmuirBG_groupVelocity_gt_iff`, `langmuirBG_decay_solution`, `langmuirBG_decay_unique_iff`, `langmuirBG_decay_exists_iff`, `langmuirBG_decay_direction` | proved |
| Exact $\sqrt{\omega_{pe}^2 + 3 v_{Te}^2 k^2}$ Langmuir decay (IVT + MVT, linear & dispersive $\omega_s$) | `langmuirExact_groupVel_gt_iff`, `langmuirExact_decay_exists_ivt`, `langmuirExact_decay_exists_iff`, `langmuirExact_dispersiveIonAcoustic_decay_exists_ivt` | proved |
| Linearized decay: rotating frame, characteristic eq., instability iff $\|\Delta\| < 2\|V a_0\|$ | `decay_rotating_frame_ode`, `decay_characteristic_eq`, `decay_instability_criterion`, `decayGrowthRate_le_and_resonance` | proved |
| Linearized decay: explicit growing eigenmode & exponential blowup | `decayEigenmode_solves_ode`, `decayEigenmode_exponential_growth` | proved |
| Linearized decay: off-resonance conserved form & uniform bound | `decay_linear_quadForm_conserved`, `decay_linear_bounded_off_resonance` | proved |
| Up-conversion stability: conserved action & purely imaginary spectrum | `upconversion_action_conserved`, `upconversion_characteristic_eq`, `upconversion_eigenvalue_purely_imaginary` | proved |
| Nonlinear 3-wave system: Manley–Rowe, energy, and Hamiltonian invariants | `manley_rowe_conservation`, `threeWave_energy_conserved`, `threeWave_hamiltonian_conserved` | proved |
| Nonlinear pump-depletion $\operatorname{sech}/\tanh$ soliton, saturation & asymptotics | `threeWaveSoliton_solves_ode`, `threeWaveSoliton_depletion_and_saturation`, `threeWaveSoliton_asymptotics` | proved |

## How the formal statements match the paper

- **Notation:** Because `λ` is reserved syntax in Lean 4, the electron Debye length $\lambda_D$ in
  `ionAcousticDisp` is named `lD`, and the eigenvalue variable in characteristic polynomials is
  written `μ`.
- **Complex coupling convention:** For up-conversion coupling, the skew-Hermitian adjoint of
  $V a_0$ is written $-\overline{V a_0}$ (`-conj (V * a₀)`), which specializes to $-V \bar{a}_0$
  whenever the coupling matrix element $V$ is real (as in the original fluid-plasma calculation)
  and ensures exact action conservation for arbitrary complex $V \in \mathbb{C}$.
- **Dimension-independent isotropic non-decay:** `ionAcoustic_nondecay_isotropic` is proved over
  an arbitrary `NormedAddCommGroup E`, so it covers 3D Euclidean wavevectors (`ℝ³`) as well as
  general $d$-dimensional isotropic media in one statement.
- **Physical derivation vs. mathematical core:** The formalization takes the plasma dispersion
  relations and envelope coupled-mode equations as explicit definitions and proves every
  algebraic, spectral, calculus, and stability/instability deduction completely in Lean without
  `sorry` or custom axioms.
