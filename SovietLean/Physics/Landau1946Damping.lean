module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Landau (1946), *On the vibrations of the electronic plasma*

Entry: `entries/physics/1946-landau-vibrations-electronic-plasma/`.

This module formalizes the mathematical core of L. D. Landau's landmark 1946 paper
(«О колебаниях электронной плазмы», *ЖЭТФ* **16**, вып. 7, 574–586 (1946); simultaneous English
publication: *J. Phys. USSR* **10** (1), 25–33 (1946)), which discovered **collisionless Landau
damping** of longitudinal electrostatic plasma oscillations:

1. **Linearized Vlasov–Poisson Free-Streaming & Phase Mixing (§1)**:
   - Exact solution `f(t, v) = g(v) exp(-i k v t)` of the free-streaming linearized Vlasov equation
     `∂f/∂t + i k v f = 0`, preserving pointwise phase-space amplitude `‖f(t, v)‖ = ‖g(v)‖` (zero
     microscopic dissipation).
   - Macroscopic charge-density decay `ρ(t) = ∫ g(v) exp(-i k v t) dv → 0` as `t → ∞` for every
     `g ∈ L¹(ℝ, ℂ)` and `k ≠ 0` via the Riemann–Lebesgue lemma (`phase_mixing_density_decay`).
   - Exact super-exponential Gaussian decay `ρ(t) = √(2 π) v_T exp(-k² v_T² t² / 2)` for a
     Maxwellian perturbation (`maxwellian_free_streaming_decay`).

2. **Landau Dispersion Function & Landau–Gardner Stability Theorem (§1–§2)**:
   - Landau plasma dielectric function in the upper half-plane `Im(ω) > 0` (equivalent to Landau's
     Laplace half-plane `Re(p) > 0` under `p = -i ω`):
     `D(k, ω) = 1 - (ω_p² / k²) ∫ f₀'(v) / (v - ω / k) dv`.
   - Exact real and imaginary parts via the Cauchy kernel decomposition.
   - **Landau–Gardner no-instability theorem (`no_growing_modes_of_single_peaked`)**: for any
     integrable single-peaked equilibrium `(v - v₀) f₀'(v) ≤ 0`, `D(k, ω) ≠ 0` throughout the
     entire upper half-plane `Im(ω) > 0` (no exponentially growing modes).
   - Specialization to the Maxwellian equilibrium (`maxwellian_single_peaked`,
     `maxwellian_no_growing_modes`).

3. **Exact Maxwellian Moments, Asymptotic Expansion & Bohm–Gross Dispersion (§2)**:
   - Exact Maxwellian moments `∫ f_M = 1`, `∫ v f_M = 0`, `∫ v² f_M = v_T²`, `∫ v³ f_M = 0`,
     `∫ v⁴ f_M = 3 v_T⁴` proved directly from `integral_gaussian` and improper integration by parts.
   - Exact algebraic-integral decomposition of `D(k, ω)` exposing the truncated long-wavelength
     dispersion relation `1 = (ω_p² / ω²)(1 + 3 k² v_T² / ω²)` plus explicit fifth-moment
     remainder (`maxwellian_dielectric_asymptotic_expansion`).
   - Bohm–Gross frequency `ω_BG = √(ω_p² + 3 k² v_T²) = ω_p √(1 + 3 k² λ_D²) > ω_p`, exact group
     velocity `dω_BG/dk = 3 k v_T² / ω_BG`, and exact positive root of the quartic truncation.

4. **Sokhotski–Plemelj Residue & Landau's Weak-Damping Formula (§2)**:
   - Exact Poisson-kernel / Sokhotski–Plemelj limit
     `∫ h(v) η / ((v - u)² + η²) dv → π h(u)` as `η → 0⁺` (`sokhotski_plemelj_im`), yielding
     `Im D(k, ω_r + i 0⁺) = -π (ω_p² / k²) f₀'(ω_r / k)` (`landauDielectric_im_tendsto`).
   - General weak-damping rate `γ = (π / 2)(ω_p³ / k²) f₀'(ω_r / k)` and sign criterion
     `γ < 0 ↔ f₀'(ω_r / k) < 0` (`landau_damping_sign`, capturing both Landau damping and
     bump-on-tail instability).
   - Landau's classic 1946 Maxwellian damping rate
     `γ_L = -√(π / 8) (ω_p / (k λ_D)³) exp(-1 / (2 (k λ_D)²) - 3/2)`, strictly negative for all
     `k > 0` and vanishing super-exponentially in the cold-plasma limit `k λ_D → 0⁺`.

| Topic | Lean | Status |
|---|---|---|
| Free-streaming Vlasov solution | `freeStreaming_solves_vlasov` | proved |
| Pointwise phase-space norm conservation | `freeStreaming_norm_conserved` | proved |
| Phase-mixing density decay (`L¹` Riemann–Lebesgue) | `phase_mixing_density_decay` | proved |
| Exact Maxwellian free-streaming Gaussian decay | `maxwellian_free_streaming_decay` | proved |
| Cauchy kernel real & imaginary parts | `cauchy_kernel_re`, `cauchy_kernel_im` | proved |
| Landau–Gardner stability (single-peaked) | `no_growing_modes_of_single_peaked` | proved |
| Maxwellian no-growing-modes theorem | `maxwellian_no_growing_modes` | proved |
| Exact Maxwellian moments (`0`th through `4`th) | `maxwellian_moment_zero`, `maxwellian_moment_two`, `maxwellian_moment_four` | proved |
| Exact Maxwellian dielectric asymptotic expansion | `maxwellian_dielectric_asymptotic_expansion` | proved |
| Bohm–Gross frequency & group velocity | `bohmGrossFreq_gt_plasmaFreq`, `bohmGross_group_velocity` | proved |
| Sokhotski–Plemelj / Poisson kernel limit | `sokhotski_plemelj_im` | proved |
| Dielectric imaginary-part boundary limit | `landauDielectric_im_tendsto` | proved |
| Landau damping / instability sign theorem | `landau_damping_sign` | proved |
| Landau 1946 Maxwellian damping rate & `k λ_D → 0⁺` limit | `landau_damping_rate_maxwellian`, `landauDampingMaxwellian_tendsto_zero` | proved |
-/

@[expose] public section

open Real Set Filter MeasureTheory Complex
open scoped Topology FourierTransform

namespace SovietLean.Landau1946

/-! ## Section 1: Linearized Vlasov–Poisson Free-Streaming & Phase Mixing (Landau 1946, §1) -/

/-- Free-streaming solution `f(t, v) = g(v) exp(-i k v t)` of the linearized collisionless
Vlasov equation `∂f/∂t + i k v f = 0` with initial perturbation `g(v)`. -/
noncomputable def freeStreaming (k : ℝ) (g : ℝ → ℂ) (t v : ℝ) : ℂ :=
  g v * Complex.exp (-Complex.I * (k : ℂ) * (v : ℂ) * (t : ℂ))

/-- At `t = 0`, the free-streaming solution equals the initial perturbation `g(v)`. -/
theorem freeStreaming_initial (k : ℝ) (g : ℝ → ℂ) (v : ℝ) :
    freeStreaming k g 0 v = g v := by
  simp [freeStreaming]

/-- Exact solution of the free-streaming linearized Vlasov equation `∂f/∂t + i k v f = 0`:
for every wavenumber `k`, initial profile `g`, time `t`, and velocity `v`,
`∂/∂t [freeStreaming k g t v] = -i k v · freeStreaming k g t v`. -/
theorem freeStreaming_solves_vlasov (k : ℝ) (g : ℝ → ℂ) (t v : ℝ) :
    HasDerivAt (fun τ : ℝ => freeStreaming k g τ v)
      (-Complex.I * (k : ℂ) * (v : ℂ) * freeStreaming k g t v) t := by
  unfold freeStreaming
  have hlin : HasDerivAt (fun τ : ℝ => (-Complex.I * (k : ℂ) * (v : ℂ)) * (τ : ℂ))
      (-Complex.I * (k : ℂ) * (v : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul
      (-Complex.I * (k : ℂ) * (v : ℂ))
  have hexp : HasDerivAt
      (fun τ : ℝ => Complex.exp ((-Complex.I * (k : ℂ) * (v : ℂ)) * (τ : ℂ)))
      (Complex.exp ((-Complex.I * (k : ℂ) * (v : ℂ)) * (t : ℂ)) *
        (-Complex.I * (k : ℂ) * (v : ℂ))) t :=
    hlin.cexp
  have hmul := hexp.const_mul (g v)
  convert hmul using 1
  ring

/-- Pointwise conservation of phase-space amplitude: `‖f(t, v)‖ = ‖g(v)‖` for all `t, v ∈ ℝ`.
Free streaming introduces no microscopic dissipation in phase space. -/
theorem freeStreaming_norm_conserved (k : ℝ) (g : ℝ → ℂ) (t v : ℝ) :
    ‖freeStreaming k g t v‖ = ‖g v‖ := by
  unfold freeStreaming
  rw [norm_mul]
  have hre : (-Complex.I * (k : ℂ) * (v : ℂ) * (t : ℂ)).re = 0 := by
    simp [mul_re]
  rw [Complex.norm_exp, hre, Real.exp_zero, mul_one]

/-- Macroscopic perturbed charge density `ρ(t) = ∫ f(t, v) dv = ∫ g(v) exp(-i k v t) dv`
associated with the free-streaming solution. -/
noncomputable def freeStreamingDensity (k : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  ∫ v : ℝ, freeStreaming k g t v

/-- **Phase-mixing density decay (Landau 1946, §1):** although `‖f(t, v)‖ = ‖g(v)‖` is strictly
conserved pointwise, velocity-space phase mixing drives the macroscopic charge density
`ρ(t) = ∫ g(v) exp(-i k v t) dv` to `0` as `t → ∞` for every `k ≠ 0` and every `g : ℝ → ℂ`
(in particular every `g ∈ L¹(ℝ, ℂ)`), by the Riemann–Lebesgue lemma. -/
theorem phase_mixing_density_decay {k : ℝ} (hk : k ≠ 0) (g : ℝ → ℂ) :
    Tendsto (freeStreamingDensity k g) atTop (𝓝 0) := by
  have hRL := Real.tendsto_integral_exp_smul_cocompact g
  have hscale : Tendsto (fun t : ℝ => (k / (2 * Real.pi)) * t) atTop (cocompact ℝ) := by
    rcases lt_or_gt_of_ne hk with hk_neg | hk_pos
    · have hneg : k / (2 * Real.pi) < 0 := div_neg_of_neg_of_pos hk_neg (by positivity)
      have hbot : Tendsto (fun t : ℝ => (k / (2 * Real.pi)) * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg hneg tendsto_id
      exact hbot.mono_right atBot_le_cocompact
    · have hpos : 0 < k / (2 * Real.pi) := div_pos hk_pos (by positivity)
      have htop : Tendsto (fun t : ℝ => (k / (2 * Real.pi)) * t) atTop atTop :=
        Tendsto.const_mul_atTop hpos tendsto_id
      exact htop.mono_right atTop_le_cocompact
  have hcomp := hRL.comp hscale
  refine hcomp.congr (fun t => ?_)
  simp only [Function.comp_apply, freeStreamingDensity, freeStreaming]
  congr 1 with v
  rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul, mul_comm]
  congr 1
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hreal : 2 * Real.pi * -(v * (k / (2 * Real.pi) * t)) = -(k * v * t) := by
    field_simp [hpi]
  rw [hreal]
  push_cast
  ring_nf

/-- **Exact Gaussian free-streaming decay:** for a Maxwellian initial perturbation
`g(v) = exp(-v² / (2 v_T²))` with thermal speed `v_T > 0`, the macroscopic charge density decays
super-exponentially as `ρ(t) = √(2 π) v_T exp(-k² v_T² t² / 2)`. -/
theorem maxwellian_free_streaming_decay {v_T : ℝ} (hv : 0 < v_T) (k t : ℝ) :
    freeStreamingDensity k (fun v => (Real.exp (-v ^ 2 / (2 * v_T ^ 2)) : ℂ)) t =
      ((Real.sqrt (2 * Real.pi) * v_T : ℝ) : ℂ) *
        Complex.exp (-((k ^ 2 * v_T ^ 2 * t ^ 2 / 2 : ℝ) : ℂ)) := by
  unfold freeStreamingDensity freeStreaming
  let b : ℂ := ((1 / (2 * v_T ^ 2) : ℝ) : ℂ)
  have hb : 0 < b.re := by
    simp only [b, Complex.ofReal_re]
    positivity
  have hfg := fourierIntegral_gaussian hb (-((k * t : ℝ) : ℂ))
  have hlhs : (∫ v : ℝ, (Real.exp (-v ^ 2 / (2 * v_T ^ 2)) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (v : ℂ) * (t : ℂ))) =
      ∫ v : ℝ, Complex.exp (Complex.I * (-((k * t : ℝ) : ℂ)) * (v : ℂ)) *
        Complex.exp (-b * (v : ℂ) ^ 2) := by
    congr 1 with v
    rw [mul_comm]
    congr 1
    · congr 1
      push_cast
      ring
    · rw [Complex.ofReal_exp]
      congr 1
      simp only [b]
      push_cast
      ring
  rw [hlhs, hfg]
  have hsqrt : ((Real.pi : ℂ) / b) ^ (1 / 2 : ℂ) = ((Real.sqrt (2 * Real.pi) * v_T : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / b = (((2 * Real.pi) * v_T ^ 2 : ℝ) : ℂ) := by
      simp only [b]
      push_cast
      have hv0 : (v_T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
      field_simp [hv0]
    rw [hdiv]
    have hnonneg : (0 : ℝ) ≤ 2 * Real.pi * v_T ^ 2 := by positivity
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow hnonneg, ← Real.sqrt_eq_rpow]
    congr 1
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hv.le]
  rw [hsqrt]
  congr 2
  simp only [b]
  push_cast
  have hv0 : (v_T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  field_simp [hv0]
  ring

/-! ## Section 2: Landau Dispersion Function & Landau–Gardner Stability Theorem (§1–§2) -/

/-- Landau's longitudinal plasma dielectric (dispersion) function in the upper half-plane
`Im(ω) > 0` (matching Landau's Laplace variable `p = -i ω` in `Re(p) > 0`):
`D(k, ω) = 1 - (ω_p² / k²) ∫ f₀'(v) / (v - ω / k) dv`. -/
noncomputable def landauDielectric (ω_p k : ℝ) (f₀' : ℝ → ℝ) (ω : ℂ) : ℂ :=
  1 - ((ω_p ^ 2 / k ^ 2 : ℝ) : ℂ) * ∫ v : ℝ, ((f₀' v : ℂ) / ((v : ℂ) - ω / (k : ℂ)))

/-- Exact real part of the Cauchy kernel `1 / (v - (u + i η))`. -/
lemma cauchy_kernel_re (v u η : ℝ) :
    (1 / ((v : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I))).re = (v - u) / ((v - u) ^ 2 + η ^ 2) := by
  have h1 : (v : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I) = ⟨v - u, -η⟩ := by
    apply Complex.ext <;> simp
  rw [h1, one_div, Complex.inv_re, Complex.normSq_mk]
  ring

/-- Exact imaginary part of the Cauchy kernel `1 / (v - (u + i η))`. -/
lemma cauchy_kernel_im (v u η : ℝ) :
    (1 / ((v : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I))).im = η / ((v - u) ^ 2 + η ^ 2) := by
  have h1 : (v : ℂ) - ((u : ℂ) + (η : ℂ) * Complex.I) = ⟨v - u, -η⟩ := by
    apply Complex.ext <;> simp
  rw [h1, one_div, Complex.inv_im, Complex.normSq_mk]
  ring

/-- Helper: rewriting `ω / k` in real and imaginary parts for real `k`. -/
private lemma div_ofReal_eq_mk (k : ℝ) (ω : ℂ) :
    ω / (k : ℂ) = ((ω.re / k : ℝ) : ℂ) + ((ω.im / k : ℝ) : ℂ) * Complex.I := by
  apply Complex.ext
  · simp [Complex.div_ofReal_re]
  · simp [Complex.div_ofReal_im]

/-- Lower bound on the denominator `‖v - ω / k‖ ≥ ω.im / k` for `ω.im > 0`, `k > 0`. -/
private lemma cauchy_denom_ge {k : ℝ} (hk : 0 < k) {ω : ℂ} (hω : 0 < ω.im) (v : ℝ) :
    ω.im / k ≤ ‖(v : ℂ) - ω / (k : ℂ)‖ := by
  have him : ((v : ℂ) - ω / (k : ℂ)).im = -(ω.im / k) := by
    simp [Complex.div_ofReal_im]
  calc ω.im / k = |-(ω.im / k)| := by rw [abs_neg, abs_of_pos (div_pos hω hk)]
    _ = |((v : ℂ) - ω / (k : ℂ)).im| := by rw [him]
    _ ≤ ‖(v : ℂ) - ω / (k : ℂ)‖ := Complex.abs_im_le_norm _

/-- For `k > 0`, `Im(ω) > 0`, and any integrable `f₀' : ℝ → ℝ`, the complex Cauchy integrand
`v ↦ f₀'(v) / (v - ω / k)` is integrable on `ℝ`. -/
lemma cauchy_integrand_integrable {k : ℝ} (hk : 0 < k) {f₀' : ℝ → ℝ} (hf : Integrable f₀')
    {ω : ℂ} (hω : 0 < ω.im) :
    Integrable (fun v : ℝ => (f₀' v : ℂ) / ((v : ℂ) - ω / (k : ℂ))) := by
  have hη : 0 < ω.im / k := div_pos hω hk
  have hmeas_num : AEStronglyMeasurable (fun v : ℝ => (f₀' v : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf.aestronglyMeasurable
  have hmeas_den : Continuous (fun v : ℝ => ((v : ℂ) - ω / (k : ℂ))⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.sub continuous_const) (fun v => ?_)
    intro h0
    have := cauchy_denom_ge hk hω v
    rw [h0, norm_zero] at this
    linarith
  have hmeas : AEStronglyMeasurable (fun v : ℝ => (f₀' v : ℂ) / ((v : ℂ) - ω / (k : ℂ))) volume := by
    refine (hmeas_num.mul hmeas_den.aestronglyMeasurable).congr (Eventually.of_forall fun v => ?_)
    simp [div_eq_mul_inv]
  refine (hf.norm.const_mul (ω.im / k)⁻¹).mono' hmeas (Eventually.of_forall fun v => ?_)
  rw [norm_div, Complex.norm_real]
  calc ‖f₀' v‖ / ‖(v : ℂ) - ω / (k : ℂ)‖
      ≤ ‖f₀' v‖ / (ω.im / k) :=
        div_le_div_of_nonneg_left (norm_nonneg _) hη (cauchy_denom_ge hk hω v)
    _ = (ω.im / k)⁻¹ * ‖f₀' v‖ := by rw [div_eq_inv_mul]

/-- Exact real part of `landauDielectric` in the upper half-plane `Im(ω) > 0`. -/
theorem landauDielectric_re {ω_p k : ℝ} (hk : 0 < k) {f₀' : ℝ → ℝ} (hf : Integrable f₀')
    {ω : ℂ} (hω : 0 < ω.im) :
    (landauDielectric ω_p k f₀' ω).re =
      1 - (ω_p ^ 2 / k ^ 2) *
        ∫ v : ℝ, f₀' v * ((v - ω.re / k) / ((v - ω.re / k) ^ 2 + (ω.im / k) ^ 2)) := by
  unfold landauDielectric
  have hint := cauchy_integrand_integrable hk hf hω
  rw [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  have hre : (∫ v : ℝ, (f₀' v : ℂ) / ((v : ℂ) - ω / (k : ℂ))).re =
      ∫ v : ℝ, ((f₀' v : ℂ) / ((v : ℂ) - ω / (k : ℂ))).re := by
    simpa using (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  congr 2
  congr 1 with v
  rw [div_ofReal_eq_mk k ω, div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, ← one_div, cauchy_kernel_re]

/-- Exact imaginary part of `landauDielectric` in the upper half-plane `Im(ω) > 0`. -/
theorem landauDielectric_im {ω_p k : ℝ} (hk : 0 < k) {f₀' : ℝ → ℝ} (hf : Integrable f₀')
    {ω : ℂ} (hω : 0 < ω.im) :
    (landauDielectric ω_p k f₀' ω).im =
      -(ω_p ^ 2 / k ^ 2) *
        ∫ v : ℝ, f₀' v * ((ω.im / k) / ((v - ω.re / k) ^ 2 + (ω.im / k) ^ 2)) := by
  unfold landauDielectric
  have hint := cauchy_integrand_integrable hk hf hω
  rw [Complex.sub_im, Complex.one_im, zero_sub, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  have him : (∫ v : ℝ, (f₀' v : ℂ) / ((v : ℂ) - ω / (k : ℂ))).im =
      ∫ v : ℝ, ((f₀' v : ℂ) / ((v : ℂ) - ω / (k : ℂ))).im := by
    simpa using (Complex.imCLM.integral_comp_comm hint).symm
  rw [him, neg_mul]
  congr 2
  congr 1 with v
  rw [div_ofReal_eq_mk k ω, div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, add_zero, ← one_div, cauchy_kernel_im]

/-- **Landau–Gardner No-Instability Theorem (Landau 1946, §1–§2):**
If the equilibrium velocity derivative `f₀' : ℝ → ℝ` is integrable and satisfies the
single-peaked condition `∀ v, (v - v₀) * f₀'(v) ≤ 0` around some peak velocity `v₀`, then for
every `k > 0` and every `ω ∈ ℂ` with `Im(ω) > 0`, the Landau dielectric function cannot vanish:
`D(k, ω) ≠ 0`. Hence no single-peaked collisionless plasma supports exponentially growing
electrostatic modes. -/
theorem no_growing_modes_of_single_peaked {ω_p k v₀ : ℝ} (hk : 0 < k) {f₀' : ℝ → ℝ}
    (hf : Integrable f₀') (hpeak : ∀ v : ℝ, (v - v₀) * f₀' v ≤ 0)
    {ω : ℂ} (hω : 0 < ω.im) :
    landauDielectric ω_p k f₀' ω ≠ 0 := by
  intro hD0
  by_cases hωp : ω_p = 0
  · simp [landauDielectric, hωp] at hD0
  have hc_pos : 0 < ω_p ^ 2 / k ^ 2 := by positivity
  set u : ℝ := ω.re / k
  set η : ℝ := ω.im / k
  have hη : 0 < η := div_pos hω hk
  have hint_c := cauchy_integrand_integrable hk hf hω
  have hint_re : Integrable (fun v : ℝ => f₀' v * ((v - u) / ((v - u) ^ 2 + η ^ 2))) := by
    have h1 := (Complex.reCLM.integrable_comp hint_c)
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [Complex.reCLM_apply]
    rw [div_ofReal_eq_mk k ω, div_eq_mul_inv, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, ← one_div, cauchy_kernel_re]
  have hint_im : Integrable (fun v : ℝ => f₀' v * (η / ((v - u) ^ 2 + η ^ 2))) := by
    have h1 := (Complex.imCLM.integrable_comp hint_c)
    refine h1.congr (Eventually.of_forall fun v => ?_)
    simp only [Complex.imCLM_apply]
    rw [div_ofReal_eq_mk k ω, div_eq_mul_inv, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, ← one_div, cauchy_kernel_im]
  have hre0 : (landauDielectric ω_p k f₀' ω).re = 0 := by rw [hD0]; simp
  have him0 : (landauDielectric ω_p k f₀' ω).im = 0 := by rw [hD0]; simp
  rw [landauDielectric_re hk hf hω] at hre0
  rw [landauDielectric_im hk hf hω] at him0
  -- From Im(D) = 0, obtain ∫ f₀'(v) * η / ((v - u)² + η²) = 0.
  have hI_im : ∫ v : ℝ, f₀' v * (η / ((v - u) ^ 2 + η ^ 2)) = 0 := by
    have hneg : -(ω_p ^ 2 / k ^ 2) ≠ 0 := neg_ne_zero.mpr hc_pos.ne'
    exact (mul_eq_zero.mp him0).resolve_left hneg
  -- Combine Re(D) = 0 with ((u - v₀) / η) * Im-integral = 0 to shift (v - u) to (v - v₀).
  have hshift_int :
      ∫ v : ℝ, f₀' v * ((v - u) / ((v - u) ^ 2 + η ^ 2)) =
      ∫ v : ℝ, (v - v₀) * f₀' v / ((v - u) ^ 2 + η ^ 2) := by
    have hscaled : Integrable (fun v : ℝ => ((u - v₀) / η) * (f₀' v * (η / ((v - u) ^ 2 + η ^ 2)))) :=
      hint_im.const_mul ((u - v₀) / η)
    have hadd := integral_add hint_re hscaled
    rw [integral_const_mul, hI_im, mul_zero, add_zero] at hadd
    rw [← hadd]
    congr 1 with v
    have hden : (v - u) ^ 2 + η ^ 2 ≠ 0 := by positivity
    field_simp [hη.ne', hden]
    ring
  have hnonpos : ∫ v : ℝ, (v - v₀) * f₀' v / ((v - u) ^ 2 + η ^ 2) ≤ 0 := by
    refine integral_nonpos (fun v => ?_)
    exact div_nonpos_of_nonpos_of_nonneg (hpeak v) (by positivity)
  have hone_eq : 1 = (ω_p ^ 2 / k ^ 2) * ∫ v : ℝ, (v - v₀) * f₀' v / ((v - u) ^ 2 + η ^ 2) := by
    rw [← hshift_int]
    linarith
  have hle : (ω_p ^ 2 / k ^ 2) * ∫ v : ℝ, (v - v₀) * f₀' v / ((v - u) ^ 2 + η ^ 2) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hc_pos.le hnonpos
  linarith

/-- Normalized 1D Maxwellian velocity distribution
`f_M(v) = (√(2 π) v_T)⁻¹ exp(-v² / (2 v_T²))` with thermal speed `v_T > 0`. -/
noncomputable def maxwellian (v_T v : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi) * v_T)⁻¹ * Real.exp (-v ^ 2 / (2 * v_T ^ 2))

/-- Velocity derivative of the 1D Maxwellian distribution:
`f_M'(v) = -(v / v_T²) f_M(v)`. -/
noncomputable def maxwellianDeriv (v_T v : ℝ) : ℝ :=
  -(v / v_T ^ 2) * maxwellian v_T v

/-- Pointwise positivity of the Maxwellian distribution for `v_T > 0`. -/
lemma maxwellian_pos {v_T : ℝ} (hv : 0 < v_T) (v : ℝ) : 0 < maxwellian v_T v := by
  unfold maxwellian
  positivity

/-- Exact derivative of the 1D Maxwellian distribution:
`d/dv [f_M(v)] = f_M'(v) = -(v / v_T²) f_M(v)`. -/
theorem maxwellian_hasDerivAt {v_T : ℝ} (hv : 0 < v_T) (v : ℝ) :
    HasDerivAt (maxwellian v_T) (maxwellianDeriv v_T v) v := by
  unfold maxwellianDeriv maxwellian
  have h1 : HasDerivAt (fun x : ℝ => -x ^ 2 / (2 * v_T ^ 2)) (-v / v_T ^ 2) v := by
    have hsq : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * v)) v := by
      have h := (hasDerivAt_pow 2 v).neg
      convert h using 1
      ring
    have hdiv := hsq.div_const (2 * v_T ^ 2)
    convert hdiv using 1
    field_simp [hv.ne']
  have h2 := h1.exp.const_mul (Real.sqrt (2 * Real.pi) * v_T)⁻¹
  convert h2 using 1
  ring

/-- Helper: polynomial-times-Gaussian `x^n exp(-b x²)` is dominated by `C exp(-(b/2) x²)` for all
`b > 0`, `n : ℕ`. -/
private lemma pow_mul_exp_neg_mul_sq_bound {b : ℝ} (hb : 0 < b) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |x ^ n * Real.exp (-b * x ^ 2)| ≤ C * Real.exp (-(b / 2) * x ^ 2) := by
  refine ⟨1 + (2 / b) ^ n * (n.factorial : ℝ), by positivity, fun x => ?_⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos _), abs_pow]
  have hsplit : Real.exp (-b * x ^ 2) =
      Real.exp (-(b / 2) * x ^ 2) * Real.exp (-(b / 2) * x ^ 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  have habs_le : |x| ^ n ≤ 1 + (x ^ 2) ^ n := by
    rcases le_or_gt |x| 1 with hle | hgt
    · calc |x| ^ n ≤ 1 ^ n := pow_le_pow_left₀ (abs_nonneg x) hle n
        _ = 1 := one_pow n
        _ ≤ 1 + (x ^ 2) ^ n := le_add_of_nonneg_right (by positivity)
    · have h1 : |x| ≤ x ^ 2 := by
        rw [← sq_abs]
        nlinarith
      calc |x| ^ n ≤ (x ^ 2) ^ n := pow_le_pow_left₀ (abs_nonneg x) h1 n
        _ ≤ 1 + (x ^ 2) ^ n := le_add_of_nonneg_left zero_le_one
  have hexp_ge : ((b / 2) * x ^ 2) ^ n / (n.factorial : ℝ) ≤ Real.exp ((b / 2) * x ^ 2) :=
    Real.pow_div_factorial_le_exp ((b / 2) * x ^ 2) (by positivity) n
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_le : (x ^ 2) ^ n ≤ (2 / b) ^ n * (n.factorial : ℝ) * Real.exp ((b / 2) * x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_right hexp_ge hfac_pos.le
    rw [div_mul_cancel₀ _ hfac_pos.ne'] at hmul
    rw [mul_pow] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (pow_nonneg (by positivity : (0 : ℝ) ≤ 2 / b) n)
    have hcancel : (2 / b) ^ n * (b / 2) ^ n = 1 := by
      rw [← mul_pow]
      have : (2 / b) * (b / 2) = 1 := by field_simp [hb.ne']
      rw [this, one_pow]
    calc (x ^ 2) ^ n = ((2 / b) ^ n * (b / 2) ^ n) * (x ^ 2) ^ n := by rw [hcancel, one_mul]
      _ = (2 / b) ^ n * ((b / 2) ^ n * (x ^ 2) ^ n) := by ring
      _ ≤ (2 / b) ^ n * (Real.exp ((b / 2) * x ^ 2) * (n.factorial : ℝ)) := hmul2
      _ = (2 / b) ^ n * (n.factorial : ℝ) * Real.exp ((b / 2) * x ^ 2) := by ring
  have h1_le : (1 : ℝ) ≤ Real.exp ((b / 2) * x ^ 2) := Real.one_le_exp (by positivity)
  have htot : |x| ^ n ≤ (1 + (2 / b) ^ n * (n.factorial : ℝ)) * Real.exp ((b / 2) * x ^ 2) := by
    linarith
  have hmul_exp := mul_le_mul_of_nonneg_right htot (Real.exp_pos (-(b / 2) * x ^ 2)).le
  calc |x| ^ n * Real.exp (-(b / 2) * x ^ 2)
      ≤ (1 + (2 / b) ^ n * (n.factorial : ℝ)) * Real.exp ((b / 2) * x ^ 2) *
          Real.exp (-(b / 2) * x ^ 2) := hmul_exp
    _ = 1 + (2 / b) ^ n * (n.factorial : ℝ) := by
        rw [mul_assoc, ← Real.exp_add]
        have : (b / 2) * x ^ 2 + -(b / 2) * x ^ 2 = 0 := by ring
        rw [this, Real.exp_zero, mul_one]

/-- Integrability of `x ↦ x^n exp(-b x²)` on `ℝ` for every `b > 0` and `n : ℕ`. -/
lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by
  obtain ⟨C, _, hC⟩ := pow_mul_exp_neg_mul_sq_bound hb n
  have hcont : Continuous (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) := by fun_prop
  refine ((integrable_exp_neg_mul_sq (half_pos hb)).const_mul C).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hC x

/-- Vanishing of `x^n exp(-b x²)` as `x → +∞` for every `b > 0` and `n : ℕ`. -/
private lemma tendsto_pow_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := pow_mul_exp_neg_mul_sq_bound hb n
  have hsq : Tendsto (fun x : ℝ => (b / 2) * x ^ 2) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hb) (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hexp0 : Tendsto (fun x : ℝ => C * Real.exp (-(b / 2) * x ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => Real.exp (-((b / 2) * x ^ 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp hsq
    simpa [neg_mul, mul_zero] using h1.const_mul C
  refine squeeze_zero_norm (fun x => ?_) hexp0
  simpa [Real.norm_eq_abs] using hC x

/-- Vanishing of `x^n exp(-b x²)` as `x → -∞` for every `b > 0` and `n : ℕ`. -/
private lemma tendsto_pow_mul_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) (n : ℕ) :
    Tendsto (fun x : ℝ => x ^ n * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  have htop := tendsto_pow_mul_exp_neg_mul_sq_atTop hb n
  have hcomp := (htop.comp tendsto_neg_atBot_atTop).const_mul ((-1 : ℝ) ^ n)
  rw [mul_zero] at hcomp
  refine hcomp.congr (fun x => ?_)
  simp only [Function.comp_apply, neg_sq]
  have : (-1 : ℝ) ^ n * (-x) ^ n = x ^ n := by
    rw [← mul_pow]
    simp
  linarith [congrArg (· * Real.exp (-b * x ^ 2)) this]

/-- Integrability of `v ↦ v^n f_M(v)` for every `n : ℕ` and `v_T > 0`. -/
lemma integrable_pow_mul_maxwellian {v_T : ℝ} (hv : 0 < v_T) (n : ℕ) :
    Integrable (fun v : ℝ => v ^ n * maxwellian v_T v) := by
  have hb : 0 < (2 * v_T ^ 2)⁻¹ := by positivity
  have h := (integrable_pow_mul_exp_neg_mul_sq hb n).const_mul (Real.sqrt (2 * Real.pi) * v_T)⁻¹
  refine h.congr (Eventually.of_forall fun v => ?_)
  dsimp only
  unfold maxwellian
  have hexp : -v ^ 2 / (2 * v_T ^ 2) = -(2 * v_T ^ 2)⁻¹ * v ^ 2 := by ring
  rw [hexp]
  ring

/-- The Maxwellian velocity derivative `f_M'` is integrable on `ℝ` for every `v_T > 0`. -/
theorem maxwellianDeriv_integrable {v_T : ℝ} (hv : 0 < v_T) :
    Integrable (maxwellianDeriv v_T) := by
  have h := (integrable_pow_mul_maxwellian hv 1).const_mul (-(v_T ^ 2)⁻¹)
  refine h.congr (Eventually.of_forall fun v => ?_)
  unfold maxwellianDeriv
  ring

/-- The Maxwellian distribution is strictly single-peaked around `v₀ = 0`:
`v * f_M'(v) ≤ 0` for all `v ∈ ℝ`. -/
theorem maxwellian_single_peaked {v_T : ℝ} (hv : 0 < v_T) (v : ℝ) :
    v * maxwellianDeriv v_T v ≤ 0 := by
  unfold maxwellianDeriv
  have hf := maxwellian_pos hv v
  have : v * (-(v / v_T ^ 2) * maxwellian v_T v) = -(v ^ 2 / v_T ^ 2 * maxwellian v_T v) := by
    ring
  rw [this]
  exact neg_nonpos.mpr (by positivity)

/-- **Maxwellian No-Instability Theorem (Landau 1946, §1–§2):**
For a Maxwellian electron plasma (`v_T > 0`, `k > 0`), the Landau dielectric function has no zeros
in the upper half-plane `Im(ω) > 0`. -/
theorem maxwellian_no_growing_modes {ω_p k v_T : ℝ} (hk : 0 < k) (hv : 0 < v_T)
    {ω : ℂ} (hω : 0 < ω.im) :
    landauDielectric ω_p k (maxwellianDeriv v_T) ω ≠ 0 :=
  no_growing_modes_of_single_peaked (v₀ := 0) hk (maxwellianDeriv_integrable hv)
    (fun v => by simpa using maxwellian_single_peaked hv v) hω

/-! ## Section 3: Exact Maxwellian Moments, Asymptotic Expansion & Bohm–Gross Dispersion (§2) -/

/-- Gaussian moment recurrence via improper integration by parts:
`∫ x^(2m+2) exp(-b x²) dx = ((2m + 1) / (2 b)) ∫ x^(2m) exp(-b x²) dx`. -/
private lemma integral_pow_two_add_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    ∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-b * x ^ 2) =
      ((2 * m + 1 : ℝ) / (2 * b)) * ∫ x : ℝ, x ^ (2 * m) * Real.exp (-b * x ^ 2) := by
  let F : ℝ → ℝ := fun x => x ^ (2 * m + 1) * Real.exp (-b * x ^ 2)
  let F' : ℝ → ℝ := fun x =>
    ((2 * m + 1 : ℝ) * (x ^ (2 * m) * Real.exp (-b * x ^ 2)) -
      (2 * b) * (x ^ (2 * m + 2) * Real.exp (-b * x ^ 2)))
  have hderiv : ∀ x : ℝ, HasDerivAt F (F' x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => y ^ (2 * m + 1)) (((2 * m + 1 : ℕ) : ℝ) * x ^ (2 * m)) x :=
      hasDerivAt_pow (2 * m + 1) x
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-b * (2 * x))) x := by
      have harg : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-b * (2 * x)) x := by
        simpa using (hasDerivAt_pow 2 x).const_mul (-b)
      exact harg.exp
    have hmul := h1.mul h2
    convert hmul using 1
    simp only [F', Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    have hpow : x ^ (2 * m + 2) = x ^ (2 * m + 1) * x := by ring
    rw [hpow]
    ring
  have hint1 : Integrable (fun x : ℝ => (2 * m + 1 : ℝ) * (x ^ (2 * m) * Real.exp (-b * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb (2 * m)).const_mul _
  have hint2 : Integrable (fun x : ℝ => (2 * b) * (x ^ (2 * m + 2) * Real.exp (-b * x ^ 2))) :=
    (integrable_pow_mul_exp_neg_mul_sq hb (2 * m + 2)).const_mul _
  have hFTC := integral_of_hasDerivAt_of_tendsto hderiv (hint1.sub hint2)
    (tendsto_pow_mul_exp_neg_mul_sq_atBot hb (2 * m + 1))
    (tendsto_pow_mul_exp_neg_mul_sq_atTop hb (2 * m + 1))
  rw [sub_self] at hFTC
  have hsplit : ∫ x : ℝ, F' x =
      (2 * m + 1 : ℝ) * (∫ x : ℝ, x ^ (2 * m) * Real.exp (-b * x ^ 2)) -
      (2 * b) * (∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-b * x ^ 2)) := by
    simp only [F']
    rw [integral_sub hint1 hint2, integral_const_mul, integral_const_mul]
  rw [hsplit] at hFTC
  have h2b : (2 * b : ℝ) ≠ 0 := by positivity
  have hlin : (2 * b) * (∫ x : ℝ, x ^ (2 * m + 2) * Real.exp (-b * x ^ 2)) =
      (2 * m + 1 : ℝ) * (∫ x : ℝ, x ^ (2 * m) * Real.exp (-b * x ^ 2)) := by linarith
  rw [div_mul_eq_mul_div, ← hlin, mul_div_cancel_left₀ _ h2b]

/-- Odd Gaussian moments vanish by symmetry `v ↦ -v`. -/
private lemma integral_odd_pow_mul_maxwellian {v_T : ℝ} (m : ℕ) :
    ∫ v : ℝ, v ^ (2 * m + 1) * maxwellian v_T v = 0 := by
  have hneg := Measure.integral_comp_mul_left (fun v : ℝ => v ^ (2 * m + 1) * maxwellian v_T v) (-1)
  have hodd : ∀ v : ℝ, (-1 * v) ^ (2 * m + 1) * maxwellian v_T (-1 * v) =
      -(v ^ (2 * m + 1) * maxwellian v_T v) := fun v => by
    unfold maxwellian
    rw [neg_one_mul, neg_sq, Odd.neg_pow ⟨m, rfl⟩]
    ring
  simp_rw [hodd, integral_neg, inv_neg, inv_one, abs_neg, abs_one, one_smul] at hneg
  linarith

/-- Exact zeroth moment (normalization) of the 1D Maxwellian distribution: `∫ f_M(v) dv = 1`. -/
theorem maxwellian_moment_zero {v_T : ℝ} (hv : 0 < v_T) :
    ∫ v : ℝ, maxwellian v_T v = 1 := by
  unfold maxwellian
  rw [integral_const_mul]
  have hexp : (fun v : ℝ => Real.exp (-v ^ 2 / (2 * v_T ^ 2))) =
      (fun v : ℝ => Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2)) := by
    ext v; congr 1; ring
  rw [hexp, integral_gaussian]
  have hsqrt : Real.sqrt (Real.pi / (2 * v_T ^ 2)⁻¹) = Real.sqrt (2 * Real.pi) * v_T := by
    rw [div_inv_eq_mul, show Real.pi * (2 * v_T ^ 2) = (2 * Real.pi) * v_T ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hv.le]
  rw [hsqrt, inv_mul_cancel₀ (by positivity)]

/-- Exact first moment of the 1D Maxwellian distribution: `∫ v f_M(v) dv = 0`. -/
theorem maxwellian_moment_one (v_T : ℝ) :
    ∫ v : ℝ, v * maxwellian v_T v = 0 := by
  simpa using integral_odd_pow_mul_maxwellian (v_T := v_T) 0

/-- Exact second moment (thermal variance) of the 1D Maxwellian: `∫ v² f_M(v) dv = v_T²`. -/
theorem maxwellian_moment_two {v_T : ℝ} (hv : 0 < v_T) :
    ∫ v : ℝ, v ^ 2 * maxwellian v_T v = v_T ^ 2 := by
  have hb : 0 < (2 * v_T ^ 2)⁻¹ := by positivity
  have hrec := integral_pow_two_add_mul_exp_neg_mul_sq hb 0
  have h0 : ∫ v : ℝ, Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2) = Real.sqrt (2 * Real.pi) * v_T := by
    rw [integral_gaussian, div_inv_eq_mul,
      show Real.pi * (2 * v_T ^ 2) = (2 * Real.pi) * v_T ^ 2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hv.le]
  have h2 : ∫ v : ℝ, v ^ 2 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2) =
      v_T ^ 2 * (Real.sqrt (2 * Real.pi) * v_T) := by
    simp only [Nat.mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero] at hrec
    rw [hrec, h0]
    field_simp [hv.ne']
    norm_num
  have heq : (fun v : ℝ => v ^ 2 * maxwellian v_T v) =
      (fun v : ℝ => (Real.sqrt (2 * Real.pi) * v_T)⁻¹ *
        (v ^ 2 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2))) := by
    ext v; unfold maxwellian
    have : -v ^ 2 / (2 * v_T ^ 2) = -(2 * v_T ^ 2)⁻¹ * v ^ 2 := by ring
    rw [this]; ring
  rw [heq, integral_const_mul, h2, ← mul_assoc, mul_comm _ (v_T ^ 2), mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

/-- Exact third moment of the 1D Maxwellian distribution: `∫ v³ f_M(v) dv = 0`. -/
theorem maxwellian_moment_three (v_T : ℝ) :
    ∫ v : ℝ, v ^ 3 * maxwellian v_T v = 0 := by
  simpa using integral_odd_pow_mul_maxwellian (v_T := v_T) 1

/-- Exact fourth moment (kurtosis) of the 1D Maxwellian: `∫ v⁴ f_M(v) dv = 3 v_T⁴`. -/
theorem maxwellian_moment_four {v_T : ℝ} (hv : 0 < v_T) :
    ∫ v : ℝ, v ^ 4 * maxwellian v_T v = 3 * v_T ^ 4 := by
  have hb : 0 < (2 * v_T ^ 2)⁻¹ := by positivity
  have hrec := integral_pow_two_add_mul_exp_neg_mul_sq hb 1
  have h2 : ∫ v : ℝ, v ^ 2 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2) =
      (Real.sqrt (2 * Real.pi) * v_T) * v_T ^ 2 := by
    have hm2 := maxwellian_moment_two hv
    have heq : (fun v : ℝ => v ^ 2 * maxwellian v_T v) =
        (fun v : ℝ => (Real.sqrt (2 * Real.pi) * v_T)⁻¹ *
          (v ^ 2 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2))) := by
      ext v; unfold maxwellian
      have : -v ^ 2 / (2 * v_T ^ 2) = -(2 * v_T ^ 2)⁻¹ * v ^ 2 := by ring
      rw [this]; ring
    rw [heq, integral_const_mul] at hm2
    have hpos : (Real.sqrt (2 * Real.pi) * v_T) ≠ 0 := by positivity
    calc ∫ v : ℝ, v ^ 2 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2)
        = (Real.sqrt (2 * Real.pi) * v_T) *
            ((Real.sqrt (2 * Real.pi) * v_T)⁻¹ *
              ∫ v : ℝ, v ^ 2 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2)) := by
            rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
      _ = (Real.sqrt (2 * Real.pi) * v_T) * v_T ^ 2 := by rw [hm2]
  have h4 : ∫ v : ℝ, v ^ 4 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2) =
      3 * v_T ^ 4 * (Real.sqrt (2 * Real.pi) * v_T) := by
    simp only [mul_one, Nat.cast_one] at hrec
    rw [hrec, h2]
    field_simp [hv.ne']
    ring
  have heq : (fun v : ℝ => v ^ 4 * maxwellian v_T v) =
      (fun v : ℝ => (Real.sqrt (2 * Real.pi) * v_T)⁻¹ *
        (v ^ 4 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2))) := by
    ext v; unfold maxwellian
    have : -v ^ 2 / (2 * v_T ^ 2) = -(2 * v_T ^ 2)⁻¹ * v ^ 2 := by ring
    rw [this]; ring
  rw [heq, integral_const_mul, h4, ← mul_assoc, mul_comm _ (3 * v_T ^ 4), mul_assoc,
    inv_mul_cancel₀ (by positivity), mul_one]

/-- **Exact long-wavelength asymptotic expansion of Landau's Maxwellian dielectric function (§2):**
For every `k > 0`, `v_T > 0`, and `ω ∈ ℂ` with `Im(ω) > 0`, expanding `v / (v - ω / k)` to fourth
order and substituting the exact Maxwellian moments yields
`D(k, ω) = 1 - (ω_p² / ω²)(1 + 3 k² v_T² / ω²) + (ω_p² k² / (v_T² ω⁴)) ∫ v⁵ f_M(v) / (v - ω/k) dv`.
Setting the principal part to zero gives Landau's Eq. (13) and the Bohm–Gross dispersion. -/
theorem maxwellian_dielectric_asymptotic_expansion {ω_p k v_T : ℝ} (hk : 0 < k) (hv : 0 < v_T)
    {ω : ℂ} (hω : 0 < ω.im) :
    landauDielectric ω_p k (maxwellianDeriv v_T) ω =
      1 - ((ω_p ^ 2 : ℝ) : ℂ) / ω ^ 2 * (1 + 3 * ((k ^ 2 * v_T ^ 2 : ℝ) : ℂ) / ω ^ 2) +
        ((ω_p ^ 2 * k ^ 2 / v_T ^ 2 : ℝ) : ℂ) / ω ^ 4 *
          ∫ v : ℝ, ((v ^ 5 * maxwellian v_T v : ℝ) : ℂ) / ((v : ℂ) - ω / (k : ℂ)) := by
  set z : ℂ := ω / (k : ℂ)
  have hω_ne : ω ≠ 0 := by
    intro h0; rw [h0] at hω; simp at hω
  have hk_ne : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  have hv_ne : (v_T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
  have hz_ne : z ≠ 0 := div_ne_zero hω_ne hk_ne
  -- Pointwise algebraic decomposition of v * f_M(v) / (v - z).
  have hpt : ∀ v : ℝ,
      ((maxwellianDeriv v_T v : ℝ) : ℂ) / ((v : ℂ) - z) =
      -(1 / ((v_T ^ 2 : ℝ) : ℂ)) *
        ((-(1 / z)) * ((v * maxwellian v_T v : ℝ) : ℂ) +
         (-(1 / z ^ 2)) * ((v ^ 2 * maxwellian v_T v : ℝ) : ℂ) +
         (-(1 / z ^ 3)) * ((v ^ 3 * maxwellian v_T v : ℝ) : ℂ) +
         (-(1 / z ^ 4)) * ((v ^ 4 * maxwellian v_T v : ℝ) : ℂ) +
         (1 / z ^ 4) * (((v ^ 5 * maxwellian v_T v : ℝ) : ℂ) / ((v : ℂ) - z))) := by
    intro v
    have hden_ne : (v : ℂ) - z ≠ 0 := by
      intro h0
      have := cauchy_denom_ge hk hω v
      rw [show (v : ℂ) - ω / (k : ℂ) = 0 from h0, norm_zero] at this
      linarith [div_pos hω hk]
    unfold maxwellianDeriv
    push_cast
    field_simp [hv_ne, hz_ne, hden_ne]
    ring
  -- Integrability of each piece.
  have hint_m : ∀ n : ℕ, Integrable (fun v : ℝ => ((v ^ n * maxwellian v_T v : ℝ) : ℂ)) :=
    fun n => (integrable_pow_mul_maxwellian hv n).ofReal
  have hint_rem : Integrable (fun v : ℝ => ((v ^ 5 * maxwellian v_T v : ℝ) : ℂ) / ((v : ℂ) - z)) :=
    cauchy_integrand_integrable hk (integrable_pow_mul_maxwellian hv 5) hω
  have hi1 : Integrable (fun v : ℝ => (-(1 / z)) * ((v * maxwellian v_T v : ℝ) : ℂ)) := by
    simpa [pow_one] using (hint_m 1).const_mul (-(1 / z))
  have hi2 : Integrable (fun v : ℝ => (-(1 / z ^ 2)) * ((v ^ 2 * maxwellian v_T v : ℝ) : ℂ)) :=
    (hint_m 2).const_mul _
  have hi3 : Integrable (fun v : ℝ => (-(1 / z ^ 3)) * ((v ^ 3 * maxwellian v_T v : ℝ) : ℂ)) :=
    (hint_m 3).const_mul _
  have hi4 : Integrable (fun v : ℝ => (-(1 / z ^ 4)) * ((v ^ 4 * maxwellian v_T v : ℝ) : ℂ)) :=
    (hint_m 4).const_mul _
  have hi5 : Integrable (fun v : ℝ => (1 / z ^ 4) *
      (((v ^ 5 * maxwellian v_T v : ℝ) : ℂ) / ((v : ℂ) - z))) :=
    hint_rem.const_mul _
  -- Evaluate the integral term by term using exact Maxwellian moments.
  have hi12 : Integrable (fun v : ℝ =>
      (-(1 / z)) * ((v * maxwellian v_T v : ℝ) : ℂ) +
      (-(1 / z ^ 2)) * ((v ^ 2 * maxwellian v_T v : ℝ) : ℂ)) := hi1.add hi2
  have hi123 : Integrable (fun v : ℝ =>
      ((-(1 / z)) * ((v * maxwellian v_T v : ℝ) : ℂ) +
       (-(1 / z ^ 2)) * ((v ^ 2 * maxwellian v_T v : ℝ) : ℂ)) +
      (-(1 / z ^ 3)) * ((v ^ 3 * maxwellian v_T v : ℝ) : ℂ)) := hi12.add hi3
  have hi1234 : Integrable (fun v : ℝ =>
      (((-(1 / z)) * ((v * maxwellian v_T v : ℝ) : ℂ) +
        (-(1 / z ^ 2)) * ((v ^ 2 * maxwellian v_T v : ℝ) : ℂ)) +
       (-(1 / z ^ 3)) * ((v ^ 3 * maxwellian v_T v : ℝ) : ℂ)) +
      (-(1 / z ^ 4)) * ((v ^ 4 * maxwellian v_T v : ℝ) : ℂ)) := hi123.add hi4
  have hint_eval :
      ∫ v : ℝ, ((maxwellianDeriv v_T v : ℝ) : ℂ) / ((v : ℂ) - z) =
      -(1 / ((v_T ^ 2 : ℝ) : ℂ)) *
        ((-(1 / z ^ 2)) * ((v_T ^ 2 : ℝ) : ℂ) +
         (-(1 / z ^ 4)) * ((3 * v_T ^ 4 : ℝ) : ℂ) +
         (1 / z ^ 4) * ∫ v : ℝ, ((v ^ 5 * maxwellian v_T v : ℝ) : ℂ) / ((v : ℂ) - z)) := by
    simp_rw [hpt]
    rw [integral_const_mul,
      integral_add hi1234 hi5,
      integral_add hi123 hi4,
      integral_add hi12 hi3,
      integral_add hi1 hi2,
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul]
    have hofR : ∀ (f : ℝ → ℝ), Integrable f → (∫ a : ℝ, (f a : ℂ)) = ((∫ a : ℝ, f a : ℝ) : ℂ) :=
      fun f hf => by simpa using (Complex.ofRealCLM.integral_comp_comm hf)
    have hm1_int : Integrable (fun v : ℝ => v * maxwellian v_T v) := by
      simpa [pow_one] using integrable_pow_mul_maxwellian hv 1
    rw [hofR _ hm1_int, maxwellian_moment_one,
      hofR _ (integrable_pow_mul_maxwellian hv 2), maxwellian_moment_two hv,
      hofR _ (integrable_pow_mul_maxwellian hv 3), maxwellian_moment_three,
      hofR _ (integrable_pow_mul_maxwellian hv 4), maxwellian_moment_four hv]
    simp only [Complex.ofReal_zero, mul_zero, zero_add, add_zero]
  unfold landauDielectric
  rw [hint_eval]
  simp only [z]
  push_cast
  field_simp [hk_ne, hv_ne, hω_ne]
  ring

/-- Electron Debye shielding length `λ_D = v_T / ω_p`. -/
noncomputable def debyeLength (ω_p v_T : ℝ) : ℝ := v_T / ω_p

/-- Bohm–Gross thermal plasma oscillation frequency `ω_BG(k) = √(ω_p² + 3 k² v_T²)`. -/
noncomputable def bohmGrossFreq (ω_p v_T k : ℝ) : ℝ :=
  Real.sqrt (ω_p ^ 2 + 3 * k ^ 2 * v_T ^ 2)

/-- Exact squared Bohm–Gross dispersion relation `ω_BG² = ω_p² + 3 k² v_T²`. -/
theorem bohmGrossFreq_sq (ω_p v_T k : ℝ) :
    (bohmGrossFreq ω_p v_T k) ^ 2 = ω_p ^ 2 + 3 * k ^ 2 * v_T ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Dimensionless Debye-length form `ω_BG² = ω_p² (1 + 3 (k λ_D)²)`. -/
theorem bohmGrossFreq_eq_debye {ω_p : ℝ} (hω : 0 < ω_p) (v_T k : ℝ) :
    (bohmGrossFreq ω_p v_T k) ^ 2 = ω_p ^ 2 * (1 + 3 * (k * debyeLength ω_p v_T) ^ 2) := by
  rw [bohmGrossFreq_sq, debyeLength]
  field_simp [hω.ne']

/-- Thermal pressure strictly raises the Langmuir wave frequency above the cold plasma frequency:
`ω_BG(k) > ω_p` whenever `ω_p > 0`, `v_T > 0`, and `k > 0`. -/
theorem bohmGrossFreq_gt_plasmaFreq {ω_p v_T k : ℝ} (hω : 0 < ω_p) (hv : 0 < v_T) (hk : 0 < k) :
    ω_p < bohmGrossFreq ω_p v_T k := by
  unfold bohmGrossFreq
  conv_lhs => rw [← Real.sqrt_sq hω.le]
  exact Real.sqrt_lt_sqrt (by positivity)
    (by nlinarith [mul_pos (sq_pos_of_pos hk) (sq_pos_of_pos hv)])

/-- Exact Bohm–Gross group velocity `dω_BG/dk = 3 k v_T² / ω_BG(k)`. -/
theorem bohmGross_group_velocity {ω_p v_T : ℝ} (hω : 0 < ω_p) (k : ℝ) :
    HasDerivAt (bohmGrossFreq ω_p v_T) (3 * k * v_T ^ 2 / bohmGrossFreq ω_p v_T k) k := by
  unfold bohmGrossFreq
  have hpos : ω_p ^ 2 + 3 * k ^ 2 * v_T ^ 2 ≠ 0 := by positivity
  have hinner : HasDerivAt (fun κ : ℝ => ω_p ^ 2 + 3 * κ ^ 2 * v_T ^ 2) (6 * k * v_T ^ 2) k := by
    have h1 : HasDerivAt (fun κ : ℝ => 3 * κ ^ 2 * v_T ^ 2) (3 * (2 * k) * v_T ^ 2) k := by
      simpa using ((hasDerivAt_pow 2 k).const_mul 3).mul_const (v_T ^ 2)
    convert h1.const_add (ω_p ^ 2) using 1
    ring
  have hsqrt := hinner.sqrt hpos
  convert hsqrt using 1
  ring

/-- Exact positive root of Landau's truncated quartic dispersion relation (Landau 1946, Eq. 13)
`1 = (ω_p² / ω²)(1 + 3 k² v_T² / ω²)`, confirming `ω² > ω_p²` for `k > 0`, `v_T > 0`. -/
theorem truncated_dispersion_exact_root {ω_p v_T k : ℝ} (hω : 0 < ω_p) :
    let ω_sq := ω_p ^ 2 * (1 + Real.sqrt (1 + 12 * (k * debyeLength ω_p v_T) ^ 2)) / 2
    0 < ω_sq ∧ 1 = (ω_p ^ 2 / ω_sq) * (1 + 3 * k ^ 2 * v_T ^ 2 / ω_sq) := by
  set κ := k * debyeLength ω_p v_T
  set s := Real.sqrt (1 + 12 * κ ^ 2)
  set ω_sq := ω_p ^ 2 * (1 + s) / 2
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hωsq_pos : 0 < ω_sq := by positivity
  refine ⟨hωsq_pos, ?_⟩
  have hs_sq : s ^ 2 = 1 + 12 * κ ^ 2 := Real.sq_sqrt (by positivity)
  have hkv : 3 * k ^ 2 * v_T ^ 2 = 3 * ω_p ^ 2 * κ ^ 2 := by
    simp only [κ, debyeLength]
    field_simp [hω.ne']
  rw [hkv]
  have h1s : (1 + s) ≠ 0 := by linarith
  simp only [ω_sq]
  field_simp [hω.ne', h1s]
  nlinarith [hs_sq]

/-! ## Section 4: Sokhotski–Plemelj Residue & Landau's Weak-Damping Formula (§2) -/

/-- **Sokhotski–Plemelj / Poisson kernel limit:**
For any bounded continuous function `h : ℝ → ℝ` and any point `u ∈ ℝ`,
`lim_{η → 0⁺} ∫ h(v) · η / ((v - u)² + η²) dv = π · h(u)`. -/
theorem sokhotski_plemelj_im {h : ℝ → ℝ} (hcont : Continuous h) {M : ℝ} (hbd : ∀ v, |h v| ≤ M)
    (u : ℝ) :
    Tendsto (fun η : ℝ => ∫ v : ℝ, h v * (η / ((v - u) ^ 2 + η ^ 2)))
      (nhdsWithin 0 (Ioi 0)) (𝓝 (Real.pi * h u)) := by
  -- Change variables v = u + η * x for η > 0 to eliminate the singular kernel.
  have hcov : ∀ η : ℝ, 0 < η →
      (∫ v : ℝ, h v * (η / ((v - u) ^ 2 + η ^ 2))) =
      ∫ x : ℝ, h (u + η * x) * (1 + x ^ 2)⁻¹ := fun η hη => by
    have hshift := integral_add_left_eq_self (μ := volume)
      (fun v : ℝ => h v * (η / ((v - u) ^ 2 + η ^ 2))) u
    rw [← hshift]
    have hscale := Measure.integral_comp_mul_left
      (fun y : ℝ => h (u + y) * (η / ((u + y - u) ^ 2 + η ^ 2))) η
    rw [abs_of_pos (inv_pos.mpr hη), smul_eq_mul] at hscale
    have hmul : ∫ y : ℝ, h (u + y) * (η / ((u + y - u) ^ 2 + η ^ 2)) =
        η * ∫ x : ℝ, h (u + η * x) * (η / ((u + η * x - u) ^ 2 + η ^ 2)) := by
      have := congrArg (η * ·) hscale
      rw [← mul_assoc, mul_inv_cancel₀ hη.ne', one_mul] at this
      exact this.symm
    rw [hmul, ← integral_const_mul]
    congr 1 with x
    have hden : (1 + x ^ 2) ≠ 0 := by positivity
    field_simp [hη.ne', hden]
    ring
  -- Apply dominated convergence to the rescaled integral along nhdsWithin 0 (Ioi 0).
  have hlim : Tendsto (fun η : ℝ => ∫ x : ℝ, h (u + η * x) * (1 + x ^ 2)⁻¹)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (∫ x : ℝ, h u * (1 + x ^ 2)⁻¹)) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x : ℝ => M * (1 + x ^ 2)⁻¹) ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun η => ?_
      have hc1 : Continuous (fun x : ℝ => h (u + η * x)) :=
        hcont.comp (continuous_const.add (continuous_const.mul continuous_id))
      have hc2 : Continuous (fun x : ℝ => (1 + x ^ 2 : ℝ)⁻¹) :=
        Continuous.inv₀ (continuous_const.add (continuous_pow 2)) (fun x => by positivity)
      exact (hc1.mul hc2).aestronglyMeasurable
    · refine Eventually.of_forall fun η => Eventually.of_forall fun x => ?_
      have hinv_pos : 0 < (1 + x ^ 2 : ℝ)⁻¹ := inv_pos.mpr (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hinv_pos]
      exact mul_le_mul_of_nonneg_right (hbd _) hinv_pos.le
    · exact integrable_inv_one_add_sq.const_mul M
    · refine Eventually.of_forall fun x => ?_
      have harg : Tendsto (fun η : ℝ => u + η * x) (nhdsWithin 0 (Ioi 0)) (𝓝 u) := by
        have h0 : Tendsto (fun η : ℝ => u + η * x) (nhdsWithin 0 (Ioi 0)) (𝓝 (u + 0 * x)) :=
          (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.mul_const x))
        simpa using h0
      exact ((hcont.tendsto u).comp harg).mul_const _
  rw [integral_const_mul, integral_univ_inv_one_add_sq, mul_comm] at hlim
  exact hlim.congr' (eventually_nhdsWithin_of_forall fun η hη => (hcov η hη).symm)

/-- **Boundary value of `Im D(k, ω)` on the real frequency axis (Landau contour):**
For any bounded, continuous, integrable `f₀' : ℝ → ℝ` and `k > 0`,
`lim_{γ → 0⁺} Im D(k, ω_r + i γ) = -π (ω_p² / k²) f₀'(ω_r / k)`. -/
theorem landauDielectric_im_tendsto {ω_p k : ℝ} (hk : 0 < k) {f₀' : ℝ → ℝ}
    (hcont : Continuous f₀') (hint : Integrable f₀') {M : ℝ} (hbd : ∀ v, |f₀' v| ≤ M)
    (ω_r : ℝ) :
    Tendsto (fun γ : ℝ => (landauDielectric ω_p k f₀' ((ω_r : ℂ) + (γ : ℂ) * Complex.I)).im)
      (nhdsWithin 0 (Ioi 0)) (𝓝 (-Real.pi * (ω_p ^ 2 / k ^ 2) * f₀' (ω_r / k))) := by
  have hSP := sokhotski_plemelj_im hcont hbd (ω_r / k)
  have hdiv : Tendsto (fun γ : ℝ => γ / k) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun γ : ℝ => γ / k) (nhdsWithin 0 (Ioi 0)) (𝓝 (0 / k)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).div_const k
      simpa using this
    · exact eventually_nhdsWithin_of_forall fun γ hγ => div_pos hγ hk
  have hcomp := (hSP.comp hdiv).const_mul (-(ω_p ^ 2 / k ^ 2))
  have htarget : -(ω_p ^ 2 / k ^ 2) * (Real.pi * f₀' (ω_r / k)) =
      -Real.pi * (ω_p ^ 2 / k ^ 2) * f₀' (ω_r / k) := by ring
  rw [htarget] at hcomp
  refine hcomp.congr' (eventually_nhdsWithin_of_forall fun γ hγ => ?_)
  dsimp only [Function.comp_apply]
  have hωim : 0 < ((ω_r : ℂ) + (γ : ℂ) * Complex.I).im := by
    simpa using hγ
  rw [landauDielectric_im hk hint hωim]
  simp

/-- Specialization of the Sokhotski–Plemelj boundary limit to the 1D Maxwellian equilibrium:
`lim_{γ → 0⁺} Im D_M(k, ω_r + i γ) = -π (ω_p² / k²) f_M'(ω_r / k)`. -/
theorem maxwellian_landauDielectric_im_tendsto {ω_p k v_T : ℝ} (hk : 0 < k) (hv : 0 < v_T)
    (ω_r : ℝ) :
    Tendsto
      (fun γ : ℝ =>
        (landauDielectric ω_p k (maxwellianDeriv v_T) ((ω_r : ℂ) + (γ : ℂ) * Complex.I)).im)
      (nhdsWithin 0 (Ioi 0))
      (𝓝 (-Real.pi * (ω_p ^ 2 / k ^ 2) * maxwellianDeriv v_T (ω_r / k))) := by
  have hcont : Continuous (maxwellianDeriv v_T) := by
    unfold maxwellianDeriv maxwellian
    fun_prop
  have hb : 0 < (2 * v_T ^ 2)⁻¹ := by positivity
  obtain ⟨C, hC_nn, hC⟩ := pow_mul_exp_neg_mul_sq_bound hb 1
  have hbd : ∀ v : ℝ, |maxwellianDeriv v_T v| ≤
      (v_T ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi) * v_T)⁻¹ * C := fun v => by
    unfold maxwellianDeriv maxwellian
    have heq : -(v / v_T ^ 2) * ((Real.sqrt (2 * Real.pi) * v_T)⁻¹ *
        Real.exp (-v ^ 2 / (2 * v_T ^ 2))) =
        -((v_T ^ 2)⁻¹ * (Real.sqrt (2 * Real.pi) * v_T)⁻¹) *
          (v ^ 1 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2)) := by
      have hexp : -v ^ 2 / (2 * v_T ^ 2) = -(2 * v_T ^ 2)⁻¹ * v ^ 2 := by ring
      rw [hexp]
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos (by positivity)]
    have h1 := hC v
    have hexp_le : Real.exp (-((2 * v_T ^ 2)⁻¹ / 2) * v ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : 0 ≤ (2 * v_T ^ 2)⁻¹ / 2 * v ^ 2 := by positivity
      linarith
    have hle : |v ^ 1 * Real.exp (-(2 * v_T ^ 2)⁻¹ * v ^ 2)| ≤ C :=
      h1.trans (by simpa using mul_le_mul_of_nonneg_left hexp_le hC_nn)
    exact mul_le_mul_of_nonneg_left hle (by positivity)
  exact landauDielectric_im_tendsto hk hcont (maxwellianDeriv_integrable hv) hbd ω_r

/-- General Landau weak-damping / growth rate obtained from
`γ = -Im D(k, ω_r + i 0⁺) / (∂ Re D / ∂ ω |_{ω_p})`:
`γ = (π / 2) (ω_p³ / k²) f₀'(ω_r / k)`. -/
noncomputable def landauWeakDamping (ω_p k : ℝ) (f₀' : ℝ → ℝ) (ω_r : ℝ) : ℝ :=
  (Real.pi / 2) * (ω_p ^ 3 / k ^ 2) * f₀' (ω_r / k)

/-- Exact derivation of `landauWeakDamping` from the Sokhotski–Plemelj imaginary part
`Im D(ω_r + i 0⁺) = -π (ω_p² / k²) f₀'(ω_r / k)` and the cold-plasma frequency slope
`∂(1 - ω_p² / ω²)/∂ω |_{ω = ω_p} = 2 / ω_p`. -/
theorem landauWeakDamping_eq_neg_im_div_deriv {ω_p k : ℝ} (hω : ω_p ≠ 0) (hk : k ≠ 0)
    (f₀' : ℝ → ℝ) (ω_r : ℝ) :
    landauWeakDamping ω_p k f₀' ω_r =
      -(-Real.pi * (ω_p ^ 2 / k ^ 2) * f₀' (ω_r / k)) / (2 / ω_p) := by
  unfold landauWeakDamping
  field_simp [hω, hk]

/-- **Landau Damping / Instability Sign Theorem:**
For `ω_p > 0` and `k ≠ 0`, the wave is collisionlessly damped (`γ < 0`) if and only if the
equilibrium velocity distribution has negative slope at the phase velocity `v_φ = ω_r / k`
(`f₀'(ω_r / k) < 0`), and exhibits inverse Landau damping / bump-on-tail instability (`γ > 0`)
if and only if `f₀'(ω_r / k) > 0`. -/
theorem landau_damping_sign {ω_p k : ℝ} (hω : 0 < ω_p) (hk : k ≠ 0) (f₀' : ℝ → ℝ) (ω_r : ℝ) :
    (landauWeakDamping ω_p k f₀' ω_r < 0 ↔ f₀' (ω_r / k) < 0) ∧
    (0 < landauWeakDamping ω_p k f₀' ω_r ↔ 0 < f₀' (ω_r / k)) := by
  have hc : 0 < (Real.pi / 2) * (ω_p ^ 3 / k ^ 2) := by
    have hk2 : 0 < k ^ 2 := sq_pos_of_ne_zero hk
    positivity
  unfold landauWeakDamping
  constructor
  · exact ⟨fun h => by nlinarith, fun h => mul_neg_of_pos_of_neg hc h⟩
  · exact mul_pos_iff_of_pos_left hc

/-- Landau's 1946 asymptotic damping rate for a Maxwellian plasma (Landau 1946, Eq. 14):
`γ_L = -√(π / 8) · (ω_p / (k λ_D)³) · exp(-1 / (2 (k λ_D)²) - 3 / 2)`. -/
noncomputable def landauDampingMaxwellian (ω_p v_T k : ℝ) : ℝ :=
  -Real.sqrt (Real.pi / 8) * (ω_p / (k * debyeLength ω_p v_T) ^ 3) *
    Real.exp (-(1 / (2 * (k * debyeLength ω_p v_T) ^ 2)) - 3 / 2)

/-- Helper algebraic identity: `(π / 2) * (√(2 π))⁻¹ = √(π / 8)`. -/
private lemma pi_div_two_mul_inv_sqrt_two_pi :
    (Real.pi / 2) * (Real.sqrt (2 * Real.pi))⁻¹ = Real.sqrt (Real.pi / 8) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : 0 ≤ (Real.pi / 2) * (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  have h2 : 0 ≤ Real.sqrt (Real.pi / 8) := Real.sqrt_nonneg _
  rw [← Real.sqrt_sq h1, ← Real.sqrt_sq h2]
  congr 1
  rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [hpi.ne']
  ring

/-- Evaluating the general weak-damping rate on a Maxwellian at the cold-plasma frequency
`ω_r = ω_p` gives the leading exponential factor without the thermal `-3/2` correction. -/
theorem landau_damping_rate_maxwellian_at_plasmaFreq {ω_p v_T k : ℝ}
    (hω : 0 < ω_p) (hv : 0 < v_T) (hk : 0 < k) :
    landauWeakDamping ω_p k (maxwellianDeriv v_T) ω_p =
      -Real.sqrt (Real.pi / 8) * (ω_p / (k * debyeLength ω_p v_T) ^ 3) *
        Real.exp (-(1 / (2 * (k * debyeLength ω_p v_T) ^ 2))) := by
  unfold landauWeakDamping maxwellianDeriv maxwellian debyeLength
  have hexp : -(ω_p / k) ^ 2 / (2 * v_T ^ 2) = -(1 / (2 * (k * (v_T / ω_p)) ^ 2)) := by
    field_simp [hω.ne', hv.ne', hk.ne']
  rw [hexp]
  have hcoeff :
      (Real.pi / 2) * (ω_p ^ 3 / k ^ 2) *
        (-(ω_p / k / v_T ^ 2) * ((Real.sqrt (2 * Real.pi) * v_T)⁻¹)) =
      -Real.sqrt (Real.pi / 8) * (ω_p / (k * (v_T / ω_p)) ^ 3) := by
    rw [mul_inv, ← pi_div_two_mul_inv_sqrt_two_pi]
    field_simp [hω.ne', hv.ne', hk.ne']
  calc (Real.pi / 2) * (ω_p ^ 3 / k ^ 2) *
        (-(ω_p / k / v_T ^ 2) * ((Real.sqrt (2 * Real.pi) * v_T)⁻¹ *
          Real.exp (-(1 / (2 * (k * (v_T / ω_p)) ^ 2)))))
      = ((Real.pi / 2) * (ω_p ^ 3 / k ^ 2) *
          (-(ω_p / k / v_T ^ 2) * (Real.sqrt (2 * Real.pi) * v_T)⁻¹)) *
          Real.exp (-(1 / (2 * (k * (v_T / ω_p)) ^ 2))) := by ring
    _ = -Real.sqrt (Real.pi / 8) * (ω_p / (k * (v_T / ω_p)) ^ 3) *
          Real.exp (-(1 / (2 * (k * (v_T / ω_p)) ^ 2))) := by rw [hcoeff]

/-- **Landau's 1946 Maxwellian Damping Rate Formula (Landau 1946, §2, Eq. 14):**
Evaluating the resonant derivative `f_M'(ω_r / k)` at the Bohm–Gross frequency
`ω_r = ω_BG = ω_p √(1 + 3 (k λ_D)²)` shifts the exponent by the exact thermal constant `-3 / 2`
(Landau's famous `e^{-3/2}` factor), yielding
`landauWeakDamping ω_p k f_M' ω_BG = √(1 + 3 (k λ_D)²) · γ_L(ω_p, v_T, k)`. -/
theorem landau_damping_rate_maxwellian {ω_p v_T k : ℝ}
    (hω : 0 < ω_p) (hv : 0 < v_T) (hk : 0 < k) :
    landauWeakDamping ω_p k (maxwellianDeriv v_T) (bohmGrossFreq ω_p v_T k) =
      Real.sqrt (1 + 3 * (k * debyeLength ω_p v_T) ^ 2) *
        landauDampingMaxwellian ω_p v_T k := by
  have hBG_eq : bohmGrossFreq ω_p v_T k =
      ω_p * Real.sqrt (1 + 3 * (k * debyeLength ω_p v_T) ^ 2) := by
    have hnonneg : 0 ≤ ω_p * Real.sqrt (1 + 3 * (k * debyeLength ω_p v_T) ^ 2) := by positivity
    have hsq : (bohmGrossFreq ω_p v_T k) ^ 2 =
        (ω_p * Real.sqrt (1 + 3 * (k * debyeLength ω_p v_T) ^ 2)) ^ 2 := by
      rw [bohmGrossFreq_eq_debye hω]
      conv_rhs => rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hBG_nn : 0 ≤ bohmGrossFreq ω_p v_T k := Real.sqrt_nonneg _
    nlinarith [hsq]
  have hexp :
      -(bohmGrossFreq ω_p v_T k / k) ^ 2 / (2 * v_T ^ 2) =
      -(1 / (2 * (k * debyeLength ω_p v_T) ^ 2)) - 3 / 2 := by
    rw [div_pow, bohmGrossFreq_eq_debye hω, debyeLength]
    field_simp [hω.ne', hv.ne', hk.ne']
    ring
  unfold landauWeakDamping maxwellianDeriv maxwellian landauDampingMaxwellian
  rw [hexp, hBG_eq]
  unfold debyeLength
  rw [mul_inv, ← pi_div_two_mul_inv_sqrt_two_pi]
  field_simp [hω.ne', hv.ne', hk.ne']

/-- Landau's Maxwellian damping rate is strictly negative for all `ω_p > 0`, `v_T > 0`, `k > 0`. -/
theorem landauDampingMaxwellian_neg {ω_p v_T k : ℝ} (hω : 0 < ω_p) (hv : 0 < v_T) (hk : 0 < k) :
    landauDampingMaxwellian ω_p v_T k < 0 := by
  unfold landauDampingMaxwellian debyeLength
  have h1 : 0 < Real.sqrt (Real.pi / 8) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < ω_p / (k * (v_T / ω_p)) ^ 3 := by positivity
  have h3 : 0 < Real.exp (-(1 / (2 * (k * (v_T / ω_p)) ^ 2)) - 3 / 2) := Real.exp_pos _
  nlinarith [mul_pos (mul_pos h1 h2) h3]

/-- **Super-exponential vanishing in the cold-plasma / long-wavelength limit `k λ_D → 0⁺`:**
`γ_L(κ) = -√(π / 8) (ω_p / κ³) exp(-1 / (2 κ²) - 3/2) → 0` as `κ = k λ_D → 0⁺`. -/
theorem landauDampingMaxwellian_tendsto_zero_param (ω_p : ℝ) :
    Tendsto (fun κ : ℝ => -Real.sqrt (Real.pi / 8) * (ω_p / κ ^ 3) *
        Real.exp (-(1 / (2 * κ ^ 2)) - 3 / 2))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  -- Compare 1 / κ³ * exp(-1 / (2 κ²)) with 4 * u² * exp(-u) where u = 1 / (2 κ²) → +∞.
  have hu : Tendsto (fun κ : ℝ => 1 / (2 * κ ^ 2)) (nhdsWithin 0 (Ioi 0)) atTop := by
    have hden : Tendsto (fun κ : ℝ => 2 * κ ^ 2) (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have : Tendsto (fun κ : ℝ => 2 * κ ^ 2) (nhdsWithin 0 (Ioi 0)) (𝓝 (2 * 0 ^ 2)) :=
          ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).pow 2).const_mul 2
        simpa using this
      · exact eventually_nhdsWithin_of_forall fun κ hκ => by
          have hκ' : 0 < κ := hκ
          exact mul_pos two_pos (sq_pos_of_pos hκ')
    exact (tendsto_inv_nhdsGT_zero.comp hden).congr fun κ => by simp [one_div]
  have hcore : Tendsto (fun κ : ℝ => (1 / κ ^ 3) * Real.exp (-(1 / (2 * κ ^ 2))))
      (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
    have hupper : Tendsto (fun κ : ℝ => 4 * ((1 / (2 * κ ^ 2)) ^ 2 *
        Real.exp (-(1 / (2 * κ ^ 2))))) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
      simpa [mul_zero] using
        ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp hu).const_mul 4
    refine squeeze_zero' ?_ ?_ hupper
    · exact eventually_nhdsWithin_of_forall fun κ hκ => by
        have hκ' : 0 < κ := hκ
        positivity
    · have hlt1 : ∀ᶠ κ : ℝ in nhdsWithin 0 (Ioi 0), κ < 1 :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id (Iio_mem_nhds zero_lt_one)
      refine (hlt1.and self_mem_nhdsWithin).mono fun κ ⟨hκ1, hκ0⟩ => ?_
      have hκ_pos : 0 < κ := hκ0
      have hpow : κ ^ 4 ≤ κ ^ 3 := by
        have : κ ^ 4 = κ ^ 3 * κ := by ring
        rw [this]
        nlinarith [pow_pos hκ_pos 3]
      have hinv : 1 / κ ^ 3 ≤ 1 / κ ^ 4 :=
        one_div_le_one_div_of_le (pow_pos hκ_pos 4) hpow
      have hfour : 1 / κ ^ 4 = 4 * (1 / (2 * κ ^ 2)) ^ 2 := by
        field_simp [hκ_pos.ne']
        ring
      rw [hfour] at hinv
      calc (1 / κ ^ 3) * Real.exp (-(1 / (2 * κ ^ 2)))
          ≤ (4 * (1 / (2 * κ ^ 2)) ^ 2) * Real.exp (-(1 / (2 * κ ^ 2))) :=
            mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
        _ = 4 * ((1 / (2 * κ ^ 2)) ^ 2 * Real.exp (-(1 / (2 * κ ^ 2)))) := by ring
  have hscaled := hcore.const_mul (-Real.sqrt (Real.pi / 8) * ω_p * Real.exp (-(3 / 2)))
  rw [mul_zero] at hscaled
  refine hscaled.congr (fun κ => ?_)
  rw [sub_eq_add_neg, Real.exp_add]
  ring

/-- Super-exponential vanishing of `landauDampingMaxwellian ω_p v_T k` as `k → 0⁺`. -/
theorem landauDampingMaxwellian_tendsto_zero {ω_p v_T : ℝ} (hω : 0 < ω_p) (hv : 0 < v_T) :
    Tendsto (landauDampingMaxwellian ω_p v_T) (nhdsWithin 0 (Ioi 0)) (𝓝 0) := by
  have hL : 0 < debyeLength ω_p v_T := div_pos hv hω
  have hmap : Tendsto (fun k : ℝ => k * debyeLength ω_p v_T)
      (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun k : ℝ => k * debyeLength ω_p v_T)
          (nhdsWithin 0 (Ioi 0)) (𝓝 (0 * debyeLength ω_p v_T)) :=
        (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const _
      simpa using this
    · exact eventually_nhdsWithin_of_forall fun k hk => mul_pos hk hL
  exact (landauDampingMaxwellian_tendsto_zero_param ω_p).comp hmap

end SovietLean.Landau1946
