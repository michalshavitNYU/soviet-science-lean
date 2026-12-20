module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sagdeev (1964), *Collective Processes and Shock Waves in a Rarefied Plasma*

Entry: `entries/physics/1964-sagdeev-collisionless-shocks/`.

This module formalizes the mathematical centerpiece of R. Z. Sagdeev's landmark 1964 review
«Коллективные процессы и ударные волны в разреженной плазме» (*Вопросы теории плазмы*,
вып. 4, с. 20–80, Атомиздат, Москва, 1964; English translation in *Reviews of Plasma Physics*,
Vol. 4, pp. 23–91, Consultants Bureau, 1966):

1. **Ion-acoustic plasma equations & Sagdeev pseudopotential**:
   In dimensionless units (`φ = eΦ / T_e`, `ξ = x / λ_D`, Mach number `M = u / c_s > 0`),
   Boltzmann electrons `n_e(φ) = e^φ` and cold fluid ions (`n_i v_i = M`, `½ v_i² + φ = ½ M²`)
   give `v_i(φ) = √(M² - 2φ)` and `n_i(φ) = (1 - 2φ/M²)^(-1/2)` for `φ < M²/2`.
   Poisson's equation `φ'' = n_e(φ) - n_i(φ)` takes the mechanical form `φ'' = -V_M'(φ)` with the
   **Sagdeev pseudopotential**
   `V_M(φ) = 1 - e^φ + M² (1 - √(1 - 2φ/M²))`,
   yielding the exact energy first integral `½ (φ')² + V_M(φ) = 0` for waves vanishing upstream.

2. **Supersonic lower bound, rarefactive exclusion, and well geometry**:
   Locally `V_M''(0) = -(M² - 1)/M² < 0 ↔ M > 1`. Globally, for subsonic/sonic `0 < M ≤ 1`,
   `V_M(φ) > 0` on all of `(0, M²/2]`, ruling out compressive solitons; for `M ≥ 1`, `V_M(φ) < 0`
   on all of `(-∞, 0)`, ruling out rarefactive solitons. For every supersonic `M > 1`, `V_M` has a
   unique negative minimum `φ₀ ∈ (0, M²/2)` (where `n_i(φ₀) = n_e(φ₀) > 1`), strictly decreasing
   on `[0, φ₀]` and strictly increasing on `[φ₀, M²/2]`.

3. **Exact critical Mach number `M_* ≈ 1.5852` and Sagdeev existence window**:
   Evaluating at the ion-reflection barrier `φ = M²/2` gives `V_M(M²/2) = 1 + M² - e^(M²/2)`.
   There is a unique `M_* > 1` solving `e^(M_*²/2) = 1 + M_*²`, certified to satisfy
   `1.585 < M_* < 1.586`. Smooth compressive ion-acoustic solitons exist if and only if
   `1 < M < M_*` (with a unique non-degenerate turning point `φ_max ∈ (0, M²/2)` and strictly
   positive crest ion velocity `v_i(φ_max) > 0`); at `M = M_*`, `v_i(φ_max) = 0` (exact ion
   reflection threshold); for `M > M_*`, `V_M < 0` throughout `(0, M²/2]` (wave breaking).

4. **Small-amplitude KdV limit**:
   Expanding `V_M` at `φ = 0` gives `V_M''(0) = -(M² - 1)/M²` and `V_M'''(0) = (3 - M⁴)/M⁴`
   (which equals `2` at `M = 1`), recovering the cubic KdV pseudopotential
   `V_{KdV,δ}(φ) = -δ φ² + (1/3) φ³` (`δ = M - 1 > 0`). Its exact soliton
   `φ_{KdV}(ξ) = 3δ sech²(√(δ/2) ξ)` satisfies both the energy integral and second-order ODE,
   with peak amplitude `3δ` and characteristic width `√(2/δ)`.

5. **Collisionless shock with weak dissipation**:
   Adding weak dissipation `ν > 0` to Poisson's equation (`φ'' + ν φ' = -V_M'(φ)`) turns the
   pseudopotential energy `E(ξ) = ½ (φ'(ξ))² + V_M(φ(ξ))` into a Lyapunov function with
   `E'(ξ) = -ν (φ'(ξ))² ≤ 0`. Any nontrivial wave originating upstream (`φ, φ' → 0`) loses energy
   strictly (`E < 0`), can never return to `φ = 0`, and once inside the compressive well remains
   permanently trapped in `(0, φ_max)` oscillating around the compressed downstream state `φ₀`.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.Sagdeev1964

/-! ## Section 1: Steady-State Ion-Acoustic Plasma & Sagdeev Pseudopotential -/

/-- Dimensionless Boltzmann electron density `n_e(φ) = e^φ`. -/
noncomputable def boltzmannElectronDensity (φ : ℝ) : ℝ := Real.exp φ

/-- Dimensionless cold-ion velocity `v_i(φ) = √(M² - 2φ)` from ion energy conservation
`½ v_i² + φ = ½ M²`. -/
noncomputable def ionVelocity (M φ : ℝ) : ℝ := Real.sqrt (M ^ 2 - 2 * φ)

/-- Dimensionless cold-ion density `n_i(φ) = (1 - 2φ / M²)^(-1/2)` from ion continuity
`n_i v_i = M` on `φ < M² / 2`. -/
noncomputable def ionDensity (M φ : ℝ) : ℝ := (Real.sqrt (1 - 2 * φ / M ^ 2))⁻¹

/-- The Sagdeev (1964) ion-acoustic pseudopotential
`V_M(φ) = 1 - e^φ + M² (1 - √(1 - 2φ / M²))`. -/
noncomputable def sagdeevPotential (M φ : ℝ) : ℝ :=
  1 - Real.exp φ + M ^ 2 * (1 - Real.sqrt (1 - 2 * φ / M ^ 2))

/-- Mechanical pseudopotential energy `E(φ, φ') = ½ (φ')² + V_M(φ)` in Sagdeev's
particle-in-a-well analogy. -/
noncomputable def sagdeevEnergy (M φ φ' : ℝ) : ℝ :=
  (1 / 2) * φ' ^ 2 + sagdeevPotential M φ

private lemma one_sub_two_mul_div_sq_pos {M φ : ℝ} (hM : M ≠ 0) (hφ : φ < M ^ 2 / 2) :
    0 < 1 - 2 * φ / M ^ 2 := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_ne_zero hM
  rw [sub_pos, div_lt_one hM2]
  linarith

private lemma hasDerivAt_arg (M φ : ℝ) :
    HasDerivAt (fun x ↦ 1 - 2 * x / M ^ 2) (-(2 / M ^ 2)) φ := by
  have h1 : HasDerivAt (fun x ↦ (2 / M ^ 2) * x) (2 / M ^ 2) φ := by
    simpa using (hasDerivAt_id φ).const_mul (2 / M ^ 2)
  have h2 : HasDerivAt (fun x ↦ 1 - (2 / M ^ 2) * x) (0 - 2 / M ^ 2) φ :=
    (hasDerivAt_const φ (1 : ℝ)).fun_sub h1
  convert h2 using 1
  · ext x; ring
  · ring

private lemma hasDerivAt_sqrt_arg {M φ : ℝ} (hM : M ≠ 0) (hφ : φ < M ^ 2 / 2) :
    HasDerivAt (fun x ↦ Real.sqrt (1 - 2 * x / M ^ 2))
      (-(1 / (M ^ 2 * Real.sqrt (1 - 2 * φ / M ^ 2)))) φ := by
  have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hM hφ
  have hsq_pos : 0 < Real.sqrt (1 - 2 * φ / M ^ 2) := Real.sqrt_pos.mpr harg
  have hrpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ))
      ((1 / 2 : ℝ) * (1 - 2 * φ / M ^ 2) ^ ((1 / 2 : ℝ) - 1)) (1 - 2 * φ / M ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl harg.ne')
  have hcomp := hrpow.comp φ (hasDerivAt_arg M φ)
  convert hcomp using 1
  · ext x; exact Real.sqrt_eq_rpow _
  · have hpow : (1 - 2 * φ / M ^ 2) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (1 - 2 * φ / M ^ 2))⁻¹ := by
      rw [show ((1 / 2 : ℝ) - 1) = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg harg.le,
        ← Real.sqrt_eq_rpow]
    rw [hpow]
    have hsq : Real.sqrt (1 - 2 * φ / M ^ 2) ≠ 0 := hsq_pos.ne'
    field_simp

/-- Cold-ion continuity `n_i(φ) v_i(φ) = M`, energy conservation `½ v_i(φ)² + φ = ½ M²`,
and the explicit power form `n_i(φ) = (1 - 2φ / M²)^(-1/2)` on `φ < M² / 2`. -/
theorem ion_continuity_and_energy {M φ : ℝ} (hM : 0 < M) (hφ : φ < M ^ 2 / 2) :
    ionDensity M φ * ionVelocity M φ = M ∧
    (1 / 2) * (ionVelocity M φ) ^ 2 + φ = (1 / 2) * M ^ 2 ∧
    ionDensity M φ = (1 - 2 * φ / M ^ 2) ^ (-(1 / 2 : ℝ)) := by
  have hM0 : M ≠ 0 := hM.ne'
  have hsub : 0 < M ^ 2 - 2 * φ := by linarith
  have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hM0 hφ
  refine ⟨?_, ?_, ?_⟩
  · unfold ionDensity ionVelocity
    have heq : 1 - 2 * φ / M ^ 2 = (M ^ 2 - 2 * φ) / M ^ 2 := by field_simp
    rw [heq, Real.sqrt_div hsub.le, Real.sqrt_sq hM.le]
    have hsq : Real.sqrt (M ^ 2 - 2 * φ) ≠ 0 := (Real.sqrt_pos.mpr hsub).ne'
    field_simp
  · unfold ionVelocity
    rw [Real.sq_sqrt hsub.le]
    ring
  · unfold ionDensity
    rw [Real.rpow_neg harg.le, Real.sqrt_eq_rpow]

/-- The Sagdeev pseudopotential vanishes at the undisturbed equilibrium `φ = 0`. -/
theorem sagdeevPotential_zero (M : ℝ) : sagdeevPotential M 0 = 0 := by
  simp [sagdeevPotential]

/-- At the ion-reflection barrier `φ = M² / 2`, `V_M(M² / 2) = 1 + M² - e^(M² / 2)`. -/
theorem sagdeevPotential_endpoint {M : ℝ} (hM : M ≠ 0) :
    sagdeevPotential M (M ^ 2 / 2) = 1 + M ^ 2 - Real.exp (M ^ 2 / 2) := by
  unfold sagdeevPotential
  have h0 : 1 - 2 * (M ^ 2 / 2) / M ^ 2 = 0 := by
    field_simp
    ring
  rw [h0, Real.sqrt_zero]
  ring

/-- The Sagdeev pseudopotential is continuous everywhere on `ℝ`. -/
theorem continuous_sagdeevPotential (M : ℝ) : Continuous (sagdeevPotential M) := by
  unfold sagdeevPotential
  fun_prop

/-- First derivative of the Sagdeev pseudopotential: for `φ < M² / 2`,
`V_M'(φ) = n_i(φ) - n_e(φ) = (1 - 2φ / M²)^(-1/2) - e^φ`, so Poisson's equation
`φ'' = n_e(φ) - n_i(φ)` is Newton's equation `φ'' = -V_M'(φ)`. -/
theorem hasDerivAt_sagdeevPotential {M φ : ℝ} (hM : M ≠ 0) (hφ : φ < M ^ 2 / 2) :
    HasDerivAt (sagdeevPotential M)
      (ionDensity M φ - boltzmannElectronDensity φ) φ := by
  have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hM hφ
  have hsq : Real.sqrt (1 - 2 * φ / M ^ 2) ≠ 0 := (Real.sqrt_pos.mpr harg).ne'
  have h1 : HasDerivAt (fun x ↦ 1 - Real.exp x) (0 - Real.exp φ) φ :=
    (hasDerivAt_const φ (1 : ℝ)).fun_sub (Real.hasDerivAt_exp φ)
  have h2 : HasDerivAt (fun x ↦ 1 - Real.sqrt (1 - 2 * x / M ^ 2))
      (0 - -(1 / (M ^ 2 * Real.sqrt (1 - 2 * φ / M ^ 2)))) φ :=
    (hasDerivAt_const φ (1 : ℝ)).fun_sub (hasDerivAt_sqrt_arg hM hφ)
  have h3 : HasDerivAt (fun x ↦ M ^ 2 * (1 - Real.sqrt (1 - 2 * x / M ^ 2)))
      (M ^ 2 * (0 - -(1 / (M ^ 2 * Real.sqrt (1 - 2 * φ / M ^ 2))))) φ :=
    h2.const_mul (M ^ 2)
  have h4 := h1.fun_add h3
  convert h4 using 1
  · ext x; rfl
  · unfold ionDensity boltzmannElectronDensity
    field_simp
    ring

/-- The first derivative of `V_M` vanishes at the undisturbed equilibrium `φ = 0`. -/
theorem sagdeevPotential_deriv_zero {M : ℝ} (hM : M ≠ 0) :
    deriv (sagdeevPotential M) 0 = 0 := by
  have h0 : (0 : ℝ) < M ^ 2 / 2 := by positivity
  rw [(hasDerivAt_sagdeevPotential hM h0).deriv]
  simp [ionDensity, boltzmannElectronDensity]

/-- Along any solution of Poisson's equation `φ'' = n_e(φ) - n_i(φ)`, the Sagdeev mechanical
energy `E(ξ) = ½ (φ'(ξ))² + V_M(φ(ξ))` has zero derivative. -/
theorem sagdeev_energy_hasDerivAt {M ξ : ℝ} {φ φ' : ℝ → ℝ} (hM : M ≠ 0)
    (hφ : φ ξ < M ^ 2 / 2)
    (hdφ : HasDerivAt φ (φ' ξ) ξ)
    (hdφ' : HasDerivAt φ' (boltzmannElectronDensity (φ ξ) - ionDensity M (φ ξ)) ξ) :
    HasDerivAt (fun x ↦ sagdeevEnergy M (φ x) (φ' x)) 0 ξ := by
  have hkin : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (φ' x) ^ 2)
      ((1 / 2 : ℝ) * (2 * (φ' ξ) ^ (2 - 1) *
        (boltzmannElectronDensity (φ ξ) - ionDensity M (φ ξ)))) ξ :=
    (hdφ'.pow 2).const_mul (1 / 2)
  have hpot : HasDerivAt (fun x ↦ sagdeevPotential M (φ x))
      ((ionDensity M (φ ξ) - boltzmannElectronDensity (φ ξ)) * φ' ξ) ξ :=
    (hasDerivAt_sagdeevPotential hM hφ).comp ξ hdφ
  have hsum := hkin.fun_add hpot
  convert hsum using 1
  · ext x; rfl
  · ring

/-- **Exact Sagdeev energy first integral**: every global `C²` solution of Poisson's equation
`φ'' = e^φ - (1 - 2φ / M²)^(-1/2)` with `φ(ξ) < M² / 2` and upstream boundary conditions
`φ(ξ) → 0`, `φ'(ξ) → 0` as `ξ → -∞` satisfies `½ (φ'(ξ))² + V_M(φ(ξ)) = 0` for all `ξ ∈ ℝ`. -/
theorem sagdeev_energy_first_integral {M : ℝ} {φ φ' : ℝ → ℝ} (hM : M ≠ 0)
    (hbound : ∀ ξ, φ ξ < M ^ 2 / 2)
    (hdφ : ∀ ξ, HasDerivAt φ (φ' ξ) ξ)
    (hdφ' : ∀ ξ, HasDerivAt φ' (boltzmannElectronDensity (φ ξ) - ionDensity M (φ ξ)) ξ)
    (hφ_lim : Tendsto φ atBot (𝓝 0))
    (hφ'_lim : Tendsto φ' atBot (𝓝 0)) :
    ∀ ξ, (1 / 2) * (φ' ξ) ^ 2 + sagdeevPotential M (φ ξ) = 0 := by
  set E : ℝ → ℝ := fun x ↦ sagdeevEnergy M (φ x) (φ' x)
  have hE_deriv : ∀ x, HasDerivAt E 0 x :=
    fun x ↦ sagdeev_energy_hasDerivAt hM (hbound x) (hdφ x) (hdφ' x)
  have hE_const : ∀ x, E x = E 0 := fun x ↦
    is_const_of_deriv_eq_zero (fun y ↦ (hE_deriv y).differentiableAt)
      (fun y ↦ (hE_deriv y).deriv) x 0
  have hE_lim : Tendsto E atBot (𝓝 0) := by
    have hpot : Tendsto (fun x ↦ sagdeevPotential M (φ x)) atBot (𝓝 0) := by
      have hct := (continuous_sagdeevPotential M).continuousAt (x := (0 : ℝ)).tendsto
      rw [sagdeevPotential_zero] at hct
      exact hct.comp hφ_lim
    have hkin : Tendsto (fun x ↦ (1 / 2 : ℝ) * (φ' x) ^ 2) atBot (𝓝 0) := by
      simpa using ((hφ'_lim.pow 2).const_mul (1 / 2 : ℝ))
    simpa [E, sagdeevEnergy] using hkin.add hpot
  have hE0 : E 0 = 0 := by
    have hE_eq : E = fun _ ↦ E 0 := funext hE_const
    rw [hE_eq] at hE_lim
    exact tendsto_nhds_unique tendsto_const_nhds hE_lim
  intro ξ
  have h := hE_const ξ
  rw [hE0] at h
  exact h

/-! ## Section 2: Local Stability, Subsonic & Rarefactive Exclusion, and Well Geometry -/

/-- Second derivative of the Sagdeev pseudopotential on `φ < M² / 2`:
`V_M''(φ) = 1 / (M² (1 - 2φ / M²) √(1 - 2φ / M²)) - e^φ`. -/
theorem hasDerivAt_sagdeevPotential_deriv {M φ : ℝ} (hM : M ≠ 0) (hφ : φ < M ^ 2 / 2) :
    HasDerivAt (fun x ↦ ionDensity M x - boltzmannElectronDensity x)
      (1 / (M ^ 2 * (1 - 2 * φ / M ^ 2) * Real.sqrt (1 - 2 * φ / M ^ 2)) - Real.exp φ) φ := by
  have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hM hφ
  have hsq_pos : 0 < Real.sqrt (1 - 2 * φ / M ^ 2) := Real.sqrt_pos.mpr harg
  have hinv : HasDerivAt (fun x ↦ (Real.sqrt (1 - 2 * x / M ^ 2))⁻¹)
      (-(-(1 / (M ^ 2 * Real.sqrt (1 - 2 * φ / M ^ 2)))) /
        (Real.sqrt (1 - 2 * φ / M ^ 2)) ^ 2) φ :=
    (hasDerivAt_sqrt_arg hM hφ).fun_inv hsq_pos.ne'
  have hsub := hinv.fun_sub (Real.hasDerivAt_exp φ)
  convert hsub using 1
  · ext x; rfl
  · rw [Real.sq_sqrt harg.le]
    have hsq : Real.sqrt (1 - 2 * φ / M ^ 2) ≠ 0 := hsq_pos.ne'
    have harg0 : 1 - 2 * φ / M ^ 2 ≠ 0 := harg.ne'
    field_simp

/-- At `φ = 0`, `V_M''(0) = 1 / M² - 1 = -(M² - 1) / M²`. -/
theorem sagdeevPotential_secondDeriv_zero {M : ℝ} (hM : M ≠ 0) :
    HasDerivAt (fun x ↦ ionDensity M x - boltzmannElectronDensity x)
      (-(M ^ 2 - 1) / M ^ 2) 0 := by
  have h0 : (0 : ℝ) < M ^ 2 / 2 := by positivity
  convert hasDerivAt_sagdeevPotential_deriv hM h0 using 1
  simp only [mul_zero, zero_div, sub_zero, Real.sqrt_one, mul_one, Real.exp_zero]
  field_simp
  ring

/-- Local supersonic necessity: the origin `φ = 0` is a local maximum (`V_M''(0) < 0`)
if and only if the wave is strictly supersonic (`M > 1`). -/
theorem supersonic_necessity_local {M : ℝ} (hM : 0 < M) :
    -(M ^ 2 - 1) / M ^ 2 < 0 ↔ 1 < M := by
  have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM
  rw [div_lt_iff₀ hM2, zero_mul, neg_lt_zero, sub_pos]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-! ### Auxiliary log-ratio analysis in the ion-velocity variable `s = √(1 - 2φ / M²)` -/

/-- The log density ratio `h_M(s) = -log s - (M² / 2) (1 - s²)` whose sign equals the sign of
`V_M'(φ) = n_i(φ) - n_e(φ)` under `s = √(1 - 2φ / M²)`. -/
private noncomputable def logDensityRatio (M s : ℝ) : ℝ :=
  -Real.log s - (M ^ 2 / 2) * (1 - s ^ 2)

private lemma hasDerivAt_logDensityRatio (M : ℝ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (logDensityRatio M) ((M ^ 2 * s ^ 2 - 1) / s) s := by
  have h1 : HasDerivAt (fun x ↦ -Real.log x) (-(s⁻¹)) s :=
    (Real.hasDerivAt_log hs.ne').fun_neg
  have h2 : HasDerivAt (fun x ↦ (M ^ 2 / 2) * (1 - x ^ 2))
      ((M ^ 2 / 2) * (0 - 2 * s ^ (2 - 1))) s :=
    ((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_pow 2 s)).const_mul (M ^ 2 / 2)
  have h3 := h1.fun_sub h2
  convert h3 using 1
  · ext x; rfl
  · have hs0 : s ≠ 0 := hs.ne'
    field_simp
    ring

private lemma logDensityRatio_one (M : ℝ) : logDensityRatio M 1 = 0 := by
  simp [logDensityRatio]

private lemma deriv_sign_eq_logDensityRatio {M φ : ℝ} (hM : M ≠ 0) (hφ : φ < M ^ 2 / 2) :
    let s := Real.sqrt (1 - 2 * φ / M ^ 2)
    (0 < ionDensity M φ - boltzmannElectronDensity φ ↔ 0 < logDensityRatio M s) ∧
    (ionDensity M φ - boltzmannElectronDensity φ < 0 ↔ logDensityRatio M s < 0) ∧
    (ionDensity M φ - boltzmannElectronDensity φ = 0 ↔ logDensityRatio M s = 0) := by
  intro s
  have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hM hφ
  have hs : 0 < s := Real.sqrt_pos.mpr harg
  have hsq : s ^ 2 = 1 - 2 * φ / M ^ 2 := Real.sq_sqrt harg.le
  have hφ_eq : φ = (M ^ 2 / 2) * (1 - s ^ 2) := by
    rw [hsq]
    field_simp
    ring
  have hni : ionDensity M φ = Real.exp (-Real.log s) := by
    unfold ionDensity
    rw [Real.exp_neg, Real.exp_log hs]
  have hne : boltzmannElectronDensity φ = Real.exp ((M ^ 2 / 2) * (1 - s ^ 2)) := by
    unfold boltzmannElectronDensity
    rw [hφ_eq]
  rw [hni, hne]
  refine ⟨?_, ?_, ?_⟩
  · rw [sub_pos, Real.exp_lt_exp, logDensityRatio, sub_pos]
  · rw [sub_lt_zero, Real.exp_lt_exp, logDensityRatio, sub_lt_zero]
  · rw [sub_eq_zero, Real.exp_eq_exp, logDensityRatio, sub_eq_zero]

/-- **Subsonic and sonic exclusion**: for `0 < M ≤ 1`, the Sagdeev pseudopotential is strictly
positive throughout `(0, M² / 2]`, so no compressive ion-acoustic solitary wave can exist. -/
theorem no_subsonic_compressive_soliton {M : ℝ} (hM0 : 0 < M) (hM1 : M ≤ 1) :
    ∀ φ ∈ Ioc 0 (M ^ 2 / 2), 0 < sagdeevPotential M φ := by
  have hMne : M ≠ 0 := hM0.ne'
  have hderiv_pos : ∀ φ ∈ Ioo 0 (M ^ 2 / 2),
      0 < ionDensity M φ - boltzmannElectronDensity φ := by
    intro φ hφ
    rw [(deriv_sign_eq_logDensityRatio hMne hφ.2).1]
    set s := Real.sqrt (1 - 2 * φ / M ^ 2)
    have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hMne hφ.2
    have harg_lt : 1 - 2 * φ / M ^ 2 < 1 := by
      have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
      have : 0 < 2 * φ / M ^ 2 := by positivity [hφ.1]
      linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr harg
    have hs_lt : s < 1 := by
      have : s ^ 2 < 1 ^ 2 := by rw [Real.sq_sqrt harg.le]; linarith
      nlinarith
    have hanti : StrictAntiOn (logDensityRatio M) (Icc s 1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc s 1)
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le hs_pos hx.1
        exact (hasDerivAt_logDensityRatio M hxpos).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < x := lt_trans hs_pos hx.1
        rw [(hasDerivAt_logDensityRatio M hxpos).deriv]
        apply div_neg_of_neg_of_pos _ hxpos
        have hM2 : M ^ 2 ≤ 1 := by nlinarith
        have hx2 : x ^ 2 < 1 := by nlinarith [hx.2]
        nlinarith
    have hgt := hanti (left_mem_Icc.mpr hs_lt.le) (right_mem_Icc.mpr hs_lt.le) hs_lt
    rwa [logDensityRatio_one] at hgt
  have hmono : StrictMonoOn (sagdeevPotential M) (Icc 0 (M ^ 2 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 (M ^ 2 / 2))
    · exact (continuous_sagdeevPotential M).continuousOn
    · intro φ hφ
      rw [interior_Icc] at hφ
      rw [(hasDerivAt_sagdeevPotential hMne hφ.2).deriv]
      exact hderiv_pos φ hφ
  intro φ hφ
  have hM2 : (0 : ℝ) ≤ M ^ 2 / 2 := by positivity
  have hlt := hmono (left_mem_Icc.mpr hM2) ⟨hφ.1.le, hφ.2⟩ hφ.1
  rwa [sagdeevPotential_zero] at hlt

/-- **Rarefactive exclusion**: for every `M ≥ 1` and every negative potential `φ < 0`,
`V_M(φ) < 0` strictly. Thus the pseudopotential has no negative turning point and no
rarefactive ion-acoustic solitary wave can exist. -/
theorem no_rarefactive_soliton {M : ℝ} (hM : 1 ≤ M) :
    ∀ φ < 0, sagdeevPotential M φ < 0 := by
  have hM0 : 0 < M := by linarith
  have hMne : M ≠ 0 := hM0.ne'
  have hderiv_pos : ∀ φ < 0, 0 < ionDensity M φ - boltzmannElectronDensity φ := by
    intro φ hφ
    have hφ_lt : φ < M ^ 2 / 2 := lt_trans hφ (by positivity)
    rw [(deriv_sign_eq_logDensityRatio hMne hφ_lt).1]
    set s := Real.sqrt (1 - 2 * φ / M ^ 2)
    have harg_gt : 1 < 1 - 2 * φ / M ^ 2 := by
      have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
      have : 2 * φ / M ^ 2 < 0 := div_neg_of_neg_of_pos (by linarith) hM2
      linarith
    have hs_gt : 1 < s :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (1 - 2 * φ / M ^ 2) := Real.sqrt_lt_sqrt zero_le_one harg_gt
    have hmono : StrictMonoOn (logDensityRatio M) (Icc 1 s) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 1 s)
      · intro x hx
        have hxpos : 0 < x := lt_of_lt_of_le zero_lt_one hx.1
        exact (hasDerivAt_logDensityRatio M hxpos).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hxpos : 0 < x := lt_trans zero_lt_one hx.1
        rw [(hasDerivAt_logDensityRatio M hxpos).deriv]
        apply div_pos _ hxpos
        have hM2 : 1 ≤ M ^ 2 := by nlinarith
        have hx2 : 1 < x ^ 2 := by nlinarith [hx.1]
        nlinarith
    have hlt := hmono (left_mem_Icc.mpr hs_gt.le) (right_mem_Icc.mpr hs_gt.le) hs_gt
    rwa [logDensityRatio_one] at hlt
  intro φ hφ
  have hmono : StrictMonoOn (sagdeevPotential M) (Icc φ 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc φ 0)
    · exact (continuous_sagdeevPotential M).continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      have hx_lt : x < M ^ 2 / 2 := lt_trans hx.2 (by positivity)
      rw [(hasDerivAt_sagdeevPotential hMne hx_lt).deriv]
      exact hderiv_pos x hx.2
  have hlt := hmono (left_mem_Icc.mpr hφ.le) (right_mem_Icc.mpr hφ.le) hφ
  rwa [sagdeevPotential_zero] at hlt

/-- **Supersonic potential-well geometry**: for every supersonic Mach number `M > 1`,
there exists a unique `φ₀ ∈ (0, M² / 2)` where `n_i(φ₀) = n_e(φ₀) > 1` (the downstream
compressed equilibrium), such that `V_M` is strictly decreasing on `[0, φ₀]` down to
`V_M(φ₀) < 0` and strictly increasing on `[φ₀, M² / 2]`. -/
theorem supersonic_well_structure {M : ℝ} (hM : 1 < M) :
    ∃! φ₀ : ℝ, φ₀ ∈ Ioo 0 (M ^ 2 / 2) ∧
      ionDensity M φ₀ = boltzmannElectronDensity φ₀ ∧
      1 < boltzmannElectronDensity φ₀ ∧
      sagdeevPotential M φ₀ < 0 ∧
      StrictAntiOn (sagdeevPotential M) (Icc 0 φ₀) ∧
      StrictMonoOn (sagdeevPotential M) (Icc φ₀ (M ^ 2 / 2)) ∧
      (∀ φ ∈ Ioo 0 φ₀, ionDensity M φ - boltzmannElectronDensity φ < 0) ∧
      (∀ φ ∈ Ioo φ₀ (M ^ 2 / 2), 0 < ionDensity M φ - boltzmannElectronDensity φ) := by
  have hM0 : 0 < M := by linarith
  have hMne : M ≠ 0 := hM0.ne'
  have hinv_pos : 0 < M⁻¹ := inv_pos.mpr hM0
  have hinv_lt : M⁻¹ < 1 := inv_lt_one_of_one_lt₀ hM
  -- Monotonicity of logDensityRatio on (0, M⁻¹] and [M⁻¹, 1]
  have hanti_s : StrictAntiOn (logDensityRatio M) (Ioc 0 M⁻¹) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 M⁻¹)
    · intro x hx
      exact (hasDerivAt_logDensityRatio M hx.1).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_logDensityRatio M hx.1).deriv]
      apply div_neg_of_neg_of_pos _ hx.1
      have hMx : M * x < 1 := by
        calc M * x < M * M⁻¹ := mul_lt_mul_of_pos_left hx.2 hM0
        _ = 1 := mul_inv_cancel₀ hMne
      nlinarith [mul_pos hM0 hx.1]
  have hmono_s : StrictMonoOn (logDensityRatio M) (Icc M⁻¹ 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc M⁻¹ 1)
    · intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hinv_pos hx.1
      exact (hasDerivAt_logDensityRatio M hxpos).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have hxpos : 0 < x := lt_trans hinv_pos hx.1
      rw [(hasDerivAt_logDensityRatio M hxpos).deriv]
      apply div_pos _ hxpos
      have hMx : 1 < M * x := by
        calc (1 : ℝ) = M * M⁻¹ := (mul_inv_cancel₀ hMne).symm
        _ < M * x := mul_lt_mul_of_pos_left hx.1 hM0
      nlinarith [mul_pos hM0 hxpos]
  -- At s = M⁻¹, logDensityRatio < 0; at s₁ = exp(-M²), logDensityRatio > 0
  have hneg_inv : logDensityRatio M M⁻¹ < 0 := by
    have := hmono_s (left_mem_Icc.mpr hinv_lt.le) (right_mem_Icc.mpr hinv_lt.le) hinv_lt
    rwa [logDensityRatio_one] at this
  set s₁ : ℝ := Real.exp (-(M ^ 2))
  have hs₁_pos : 0 < s₁ := Real.exp_pos _
  have hs₁_lt : s₁ < M⁻¹ := by
    have hexp : M < Real.exp (M ^ 2) := by
      have h1 : M ^ 2 + 1 ≤ Real.exp (M ^ 2) := Real.add_one_le_exp (M ^ 2)
      nlinarith
    calc s₁ = (Real.exp (M ^ 2))⁻¹ := Real.exp_neg (M ^ 2)
    _ < M⁻¹ := inv_strictAnti₀ hM0 hexp
  have hpos_s₁ : 0 < logDensityRatio M s₁ := by
    unfold logDensityRatio
    rw [Real.log_exp]
    have hsq_pos : 0 < s₁ ^ 2 := sq_pos_of_pos hs₁_pos
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
    nlinarith
  -- Apply IVT on [s₁, M⁻¹] to get s₀ ∈ (s₁, M⁻¹) with logDensityRatio M s₀ = 0
  have hcont_s : ContinuousOn (logDensityRatio M) (Icc s₁ M⁻¹) := by
    intro x hx
    have hxpos : 0 < x := lt_of_lt_of_le hs₁_pos hx.1
    exact (hasDerivAt_logDensityRatio M hxpos).continuousAt.continuousWithinAt
  obtain ⟨s₀, hs₀_mem, hs₀_eq⟩ :=
    intermediate_value_Ioo' hs₁_lt.le hcont_s ⟨hneg_inv, hpos_s₁⟩
  have hs₀_pos : 0 < s₀ := lt_trans hs₁_pos hs₀_mem.1
  have hs₀_lt1 : s₀ < 1 := lt_trans hs₀_mem.2 hinv_lt
  -- Sign of logDensityRatio on (0, s₀) and (s₀, 1)
  have hlog_pos : ∀ s ∈ Ioo 0 s₀, 0 < logDensityRatio M s := by
    intro s hs
    have hlt := hanti_s ⟨hs.1, le_of_lt (lt_trans hs.2 hs₀_mem.2)⟩ ⟨hs₀_pos, hs₀_mem.2.le⟩ hs.2
    rwa [hs₀_eq] at hlt
  have hlog_neg : ∀ s ∈ Ioo s₀ 1, logDensityRatio M s < 0 := by
    intro s hs
    by_cases hsm : s ≤ M⁻¹
    · have hlt := hanti_s ⟨hs₀_pos, hs₀_mem.2.le⟩ ⟨lt_trans hs₀_pos hs.1, hsm⟩ hs.1
      rwa [hs₀_eq] at hlt
    · push Not at hsm
      have hlt := hmono_s ⟨hsm.le, hs.2.le⟩ (right_mem_Icc.mpr hinv_lt.le) hs.2
      rwa [logDensityRatio_one] at hlt
  -- Map s₀ to φ₀ = (M² / 2) * (1 - s₀²)
  set φ₀ : ℝ := (M ^ 2 / 2) * (1 - s₀ ^ 2)
  have hφ₀_pos : 0 < φ₀ := by
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
    have : 0 < 1 - s₀ ^ 2 := by nlinarith
    positivity
  have hφ₀_lt : φ₀ < M ^ 2 / 2 := by
    dsimp only [φ₀]
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
    have : 0 < s₀ ^ 2 := sq_pos_of_pos hs₀_pos
    nlinarith
  have hs_at_φ₀ : Real.sqrt (1 - 2 * φ₀ / M ^ 2) = s₀ := by
    have heq : 1 - 2 * φ₀ / M ^ 2 = s₀ ^ 2 := by
      dsimp only [φ₀]
      field_simp
      ring
    rw [heq, Real.sqrt_sq hs₀_pos.le]
  have hderiv_φ₀ : ionDensity M φ₀ - boltzmannElectronDensity φ₀ = 0 := by
    rw [(deriv_sign_eq_logDensityRatio hMne hφ₀_lt).2.2, hs_at_φ₀]
    exact hs₀_eq
  have hderiv_neg : ∀ φ ∈ Ioo 0 φ₀, ionDensity M φ - boltzmannElectronDensity φ < 0 := by
    intro φ hφ
    have hφ_lt : φ < M ^ 2 / 2 := lt_trans hφ.2 hφ₀_lt
    rw [(deriv_sign_eq_logDensityRatio hMne hφ_lt).2.1]
    apply hlog_neg
    have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hMne hφ_lt
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
    have hgt : s₀ ^ 2 < 1 - 2 * φ / M ^ 2 := by
      have : 1 - 2 * φ₀ / M ^ 2 = s₀ ^ 2 := by dsimp only [φ₀]; field_simp; ring
      rw [← this]
      have : 2 * φ / M ^ 2 < 2 * φ₀ / M ^ 2 := by
        apply div_lt_div_of_pos_right _ hM2; linarith [hφ.2]
      linarith
    have hlt1 : 1 - 2 * φ / M ^ 2 < 1 := by
      have : 0 < 2 * φ / M ^ 2 := by positivity [hφ.1]
      linarith
    constructor
    · calc s₀ = Real.sqrt (s₀ ^ 2) := (Real.sqrt_sq hs₀_pos.le).symm
      _ < Real.sqrt (1 - 2 * φ / M ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg s₀) hgt
    · calc Real.sqrt (1 - 2 * φ / M ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt harg.le hlt1
      _ = 1 := Real.sqrt_one
  have hderiv_pos : ∀ φ ∈ Ioo φ₀ (M ^ 2 / 2), 0 < ionDensity M φ - boltzmannElectronDensity φ := by
    intro φ hφ
    rw [(deriv_sign_eq_logDensityRatio hMne hφ.2).1]
    apply hlog_pos
    have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hMne hφ.2
    have hM2 : 0 < M ^ 2 := sq_pos_of_pos hM0
    have hlt : 1 - 2 * φ / M ^ 2 < s₀ ^ 2 := by
      have : 1 - 2 * φ₀ / M ^ 2 = s₀ ^ 2 := by dsimp only [φ₀]; field_simp; ring
      rw [← this]
      have : 2 * φ₀ / M ^ 2 < 2 * φ / M ^ 2 := by
        apply div_lt_div_of_pos_right _ hM2; linarith [hφ.1]
      linarith
    constructor
    · exact Real.sqrt_pos.mpr harg
    · calc Real.sqrt (1 - 2 * φ / M ^ 2) < Real.sqrt (s₀ ^ 2) := Real.sqrt_lt_sqrt harg.le hlt
      _ = s₀ := Real.sqrt_sq hs₀_pos.le
  have hanti_V : StrictAntiOn (sagdeevPotential M) (Icc 0 φ₀) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc 0 φ₀)
    · exact (continuous_sagdeevPotential M).continuousOn
    · intro φ hφ
      rw [interior_Icc] at hφ
      rw [(hasDerivAt_sagdeevPotential hMne (lt_trans hφ.2 hφ₀_lt)).deriv]
      exact hderiv_neg φ hφ
  have hmono_V : StrictMonoOn (sagdeevPotential M) (Icc φ₀ (M ^ 2 / 2)) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc φ₀ (M ^ 2 / 2))
    · exact (continuous_sagdeevPotential M).continuousOn
    · intro φ hφ
      rw [interior_Icc] at hφ
      rw [(hasDerivAt_sagdeevPotential hMne hφ.2).deriv]
      exact hderiv_pos φ hφ
  have hV_neg : sagdeevPotential M φ₀ < 0 := by
    have := hanti_V (left_mem_Icc.mpr hφ₀_pos.le) (right_mem_Icc.mpr hφ₀_pos.le) hφ₀_pos
    rwa [sagdeevPotential_zero] at this
  refine ⟨φ₀, ⟨⟨hφ₀_pos, hφ₀_lt⟩, sub_eq_zero.mp hderiv_φ₀,
    Real.one_lt_exp_iff.mpr hφ₀_pos, hV_neg, hanti_V, hmono_V, hderiv_neg, hderiv_pos⟩, ?_⟩
  -- Uniqueness: any other φ₁ with n_i(φ₁) = n_e(φ₁) in (0, M²/2) must equal φ₀
  intro φ₁ hφ₁
  rcases lt_trichotomy φ₁ φ₀ with hlt | heq | hgt
  · have := hderiv_neg φ₁ ⟨hφ₁.1.1, hlt⟩
    linarith [hφ₁.2.1]
  · exact heq
  · have := hderiv_pos φ₁ ⟨hgt, hφ₁.1.2⟩
    linarith [hφ₁.2.1]

/-! ## Section 3: Exact Critical Mach Number `M_* ≈ 1.5852` & Sagdeev Soliton Window -/

/-- Endpoint function `f(x) = 1 + 2x - e^x`, so `V_M(M² / 2) = f(M² / 2)`. -/
private noncomputable def endpointFn (x : ℝ) : ℝ := 1 + 2 * x - Real.exp x

private lemma hasDerivAt_endpointFn (x : ℝ) :
    HasDerivAt endpointFn (2 - Real.exp x) x := by
  have h1 : HasDerivAt (fun t ↦ 1 + 2 * t) (0 + 2 * 1) x :=
    (hasDerivAt_const x (1 : ℝ)).fun_add ((hasDerivAt_id x).const_mul 2)
  have h2 := h1.fun_sub (Real.hasDerivAt_exp x)
  convert h2 using 1
  · ext t; rfl
  · ring

private lemma continuous_endpointFn : Continuous endpointFn :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_endpointFn x).continuousAt

private lemma endpointFn_zero : endpointFn 0 = 0 := by
  simp [endpointFn]

private lemma endpointFn_strictMonoOn : StrictMonoOn endpointFn (Iic (Real.log 2)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic (Real.log 2))
  · exact continuous_endpointFn.continuousOn
  · intro x hx
    rw [interior_Iic] at hx
    rw [(hasDerivAt_endpointFn x).deriv, sub_pos]
    calc Real.exp x < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr hx
    _ = 2 := Real.exp_log (by norm_num)

private lemma endpointFn_strictAntiOn : StrictAntiOn endpointFn (Ici (Real.log 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Ici (Real.log 2))
  · exact continuous_endpointFn.continuousOn
  · intro x hx
    rw [interior_Ici] at hx
    rw [(hasDerivAt_endpointFn x).deriv, sub_lt_zero]
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ < Real.exp x := Real.exp_lt_exp.mpr hx

private lemma log_two_lt_lo : Real.log 2 < (1.585 : ℝ) ^ 2 / 2 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := Real.add_one_le_exp ((1.585 : ℝ) ^ 2 / 2)
  norm_num at h ⊢
  linarith

private lemma endpointFn_lo_pos : 0 < endpointFn ((1.585 : ℝ) ^ 2 / 2) := by
  -- Use exp(x₁) = (exp(x₁ / 2))² and Real.exp_bound at y = x₁ / 2 = 0.62805625 ≤ 1 with n = 7.
  unfold endpointFn
  set y : ℝ := (1.585 : ℝ) ^ 2 / 4
  have hy_abs : |y| ≤ 1 := by
    rw [abs_of_nonneg (by positivity)]
    norm_num [y]
  have hbd := Real.exp_bound hy_abs (n := 7) (by norm_num)
  have hle : Real.exp y ≤ (∑ m ∈ Finset.range 7, y ^ m / (m.factorial : ℝ)) +
      |y| ^ 7 * (((7 : ℕ) + 1 : ℝ) / ((7 : ℕ).factorial * (7 : ℕ))) := by
    linarith [(abs_le.mp hbd).2]
  have hy_nonneg : 0 ≤ y := by positivity
  have hexp_y_lt : Real.exp y < 1.874 := by
    have hnum : (∑ m ∈ Finset.range 7, y ^ m / (m.factorial : ℝ)) +
        |y| ^ 7 * (((7 : ℕ) + 1 : ℝ) / ((7 : ℕ).factorial * (7 : ℕ))) < 1.874 := by
      rw [abs_of_nonneg hy_nonneg]
      simp [Finset.sum_range_succ, Nat.factorial, y]
      norm_num
    linarith
  have hexp_eq : Real.exp ((1.585 : ℝ) ^ 2 / 2) = (Real.exp y) ^ 2 := by
    calc Real.exp ((1.585 : ℝ) ^ 2 / 2) = Real.exp (y + y) := by
          congr 1; dsimp only [y]; ring
    _ = Real.exp y * Real.exp y := Real.exp_add y y
    _ = (Real.exp y) ^ 2 := (sq _).symm
  rw [hexp_eq]
  have hexp_pos : 0 < Real.exp y := Real.exp_pos y
  have hsq_lt : (Real.exp y) ^ 2 < (1.874 : ℝ) ^ 2 := by gcongr
  have hnum2 : (1.874 : ℝ) ^ 2 < 1 + 2 * ((1.585 : ℝ) ^ 2 / 2) := by norm_num
  linarith

private lemma endpointFn_hi_neg : endpointFn ((1.586 : ℝ) ^ 2 / 2) < 0 := by
  unfold endpointFn
  set x : ℝ := (1.586 : ℝ) ^ 2 / 2
  change 1 + 2 * x - Real.exp x < 0
  have hsum : ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) ≤ Real.exp x :=
    Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ x) 8
  have hnum : 1 + 2 * x < ∑ m ∈ Finset.range 8, x ^ m / (m.factorial : ℝ) := by
    simp [Finset.sum_range_succ, Nat.factorial, x]
    norm_num
  exact sub_neg.mpr (lt_of_lt_of_le hnum hsum)

/-- **Existence and uniqueness of the critical ion-acoustic Mach number**:
there is a unique `M_* > 1` satisfying Sagdeev's transcendental equation
`e^(M_*² / 2) = 1 + M_*²`. -/
theorem existsUnique_criticalMach :
    ∃! M : ℝ, 1 < M ∧ Real.exp (M ^ 2 / 2) = 1 + M ^ 2 := by
  set x₁ : ℝ := (1.585 : ℝ) ^ 2 / 2
  set x₂ : ℝ := (1.586 : ℝ) ^ 2 / 2
  have hx12 : x₁ ≤ x₂ := by norm_num [x₁, x₂]
  have hcont : ContinuousOn endpointFn (Icc x₁ x₂) := continuous_endpointFn.continuousOn
  obtain ⟨x, hx_mem, hx_eq⟩ :=
    intermediate_value_Ioo' hx12 hcont ⟨endpointFn_hi_neg, endpointFn_lo_pos⟩
  have hx_pos : 0 < x := lt_trans (by norm_num [x₁]) hx_mem.1
  set M : ℝ := Real.sqrt (2 * x)
  have hM_sq : M ^ 2 = 2 * x := Real.sq_sqrt (by linarith)
  have hM_gt : 1 < M := by
    have : (1 : ℝ) ^ 2 < M ^ 2 := by
      rw [hM_sq]; have := hx_mem.1; norm_num [x₁] at this; linarith
    have hM0 : 0 ≤ M := Real.sqrt_nonneg _
    nlinarith
  have hM_eq : Real.exp (M ^ 2 / 2) = 1 + M ^ 2 := by
    have hx' : 1 + 2 * x - Real.exp x = 0 := hx_eq
    rw [hM_sq]
    have : 2 * x / 2 = x := by ring
    rw [this]
    linarith
  refine ⟨M, ⟨hM_gt, hM_eq⟩, ?_⟩
  intro M' ⟨hM'1, hM'eq⟩
  have hf_eq : endpointFn (M' ^ 2 / 2) = 0 := by
    unfold endpointFn
    linarith
  have hfM_eq : endpointFn (M ^ 2 / 2) = 0 := by
    unfold endpointFn
    linarith
  have hM'_gt_log : Real.log 2 < M' ^ 2 / 2 := by
    by_contra hle
    push Not at hle
    have hpos : 0 < M' ^ 2 / 2 := by positivity
    have hlt := endpointFn_strictMonoOn (by positivity : (0 : ℝ) ≤ Real.log 2) hle hpos
    rw [endpointFn_zero] at hlt
    linarith
  have hM_gt_log : Real.log 2 < M ^ 2 / 2 := by
    rw [hM_sq, show 2 * x / 2 = x by ring]
    exact lt_trans log_two_lt_lo hx_mem.1
  have hsq_eq : M' ^ 2 / 2 = M ^ 2 / 2 := by
    rcases lt_trichotomy (M' ^ 2 / 2) (M ^ 2 / 2) with hlt | heq | hgt
    · have := endpointFn_strictAntiOn hM'_gt_log.le hM_gt_log.le hlt
      linarith
    · exact heq
    · have := endpointFn_strictAntiOn hM_gt_log.le hM'_gt_log.le hgt
      linarith
  nlinarith

/-- Sagdeev's critical ion-acoustic Mach number `M_* ≈ 1.5852`, the unique solution `M_* > 1`
of `e^(M_*² / 2) = 1 + M_*²`. -/
noncomputable def criticalMach : ℝ :=
  Classical.choose existsUnique_criticalMach.exists

/-- Defining properties of the critical Mach number `M_*`: `1 < M_*` and
`e^(M_*² / 2) = 1 + M_*²`. -/
theorem criticalMach_spec :
    1 < criticalMach ∧ Real.exp (criticalMach ^ 2 / 2) = 1 + criticalMach ^ 2 :=
  Classical.choose_spec existsUnique_criticalMach.exists

/-- Uniqueness characterization of `criticalMach`. -/
theorem criticalMach_unique {M : ℝ} (hM : 1 < M) (heq : Real.exp (M ^ 2 / 2) = 1 + M ^ 2) :
    M = criticalMach :=
  existsUnique_criticalMach.unique ⟨hM, heq⟩ criticalMach_spec

/-- **Certified numerical bounds** on Sagdeev's critical Mach number: `1.585 < M_* < 1.586`. -/
theorem criticalMach_bounds : (1.585 : ℝ) < criticalMach ∧ criticalMach < 1.586 := by
  have hspec := criticalMach_spec
  have hf_zero : endpointFn (criticalMach ^ 2 / 2) = 0 := by
    unfold endpointFn; linarith [hspec.2]
  have hgt_log : Real.log 2 < criticalMach ^ 2 / 2 := by
    by_contra hle
    push Not at hle
    have hpos : 0 < criticalMach ^ 2 / 2 := by nlinarith [hspec.1]
    have hlt := endpointFn_strictMonoOn (by positivity : (0 : ℝ) ≤ Real.log 2) hle hpos
    rw [endpointFn_zero] at hlt
    linarith
  have hlo_sq : (1.585 : ℝ) ^ 2 / 2 < criticalMach ^ 2 / 2 := by
    by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := endpointFn_lo_pos; rw [← heq] at this; linarith
    · have := endpointFn_strictAntiOn hgt_log.le log_two_lt_lo.le hlt
      linarith [endpointFn_lo_pos]
  have hhi_sq : criticalMach ^ 2 / 2 < (1.586 : ℝ) ^ 2 / 2 := by
    by_contra hle
    push Not at hle
    have hlog_hi : Real.log 2 < (1.586 : ℝ) ^ 2 / 2 :=
      lt_trans log_two_lt_lo (by norm_num)
    rcases eq_or_lt_of_le hle with heq | hlt
    · have := endpointFn_hi_neg; rw [heq] at this; linarith
    · have := endpointFn_strictAntiOn hlog_hi.le hgt_log.le hlt
      linarith [endpointFn_hi_neg]
  constructor <;> nlinarith [hspec.1]

private lemma endpoint_pos_of_lt_criticalMach {M : ℝ} (hM1 : 1 < M) (hM2 : M < criticalMach) :
    0 < sagdeevPotential M (M ^ 2 / 2) := by
  have hMne : M ≠ 0 := by linarith
  rw [sagdeevPotential_endpoint hMne]
  have heq : 1 + M ^ 2 - Real.exp (M ^ 2 / 2) = endpointFn (M ^ 2 / 2) := by
    unfold endpointFn; ring
  rw [heq]
  have hspec := criticalMach_spec
  have hMstar_log : Real.log 2 < criticalMach ^ 2 / 2 :=
    lt_trans log_two_lt_lo (by nlinarith [criticalMach_bounds.1])
  have hf_star : endpointFn (criticalMach ^ 2 / 2) = 0 := by
    unfold endpointFn; linarith [hspec.2]
  by_cases hle : M ^ 2 / 2 ≤ Real.log 2
  · have hlt := endpointFn_strictMonoOn (by positivity : (0 : ℝ) ≤ Real.log 2) hle (by positivity)
    rwa [endpointFn_zero] at hlt
  · push Not at hle
    have hlt_sq : M ^ 2 / 2 < criticalMach ^ 2 / 2 := by nlinarith
    have hlt := endpointFn_strictAntiOn hle.le hMstar_log.le hlt_sq
    rwa [hf_star] at hlt

private lemma endpoint_neg_of_gt_criticalMach {M : ℝ} (hM : criticalMach < M) :
    sagdeevPotential M (M ^ 2 / 2) < 0 := by
  have hspec := criticalMach_spec
  have hMne : M ≠ 0 := by linarith [hspec.1]
  rw [sagdeevPotential_endpoint hMne]
  have heq : 1 + M ^ 2 - Real.exp (M ^ 2 / 2) = endpointFn (M ^ 2 / 2) := by
    unfold endpointFn; ring
  rw [heq]
  have hMstar_log : Real.log 2 < criticalMach ^ 2 / 2 :=
    lt_trans log_two_lt_lo (by nlinarith [criticalMach_bounds.1])
  have hf_star : endpointFn (criticalMach ^ 2 / 2) = 0 := by
    unfold endpointFn; linarith [hspec.2]
  have hlt_sq : criticalMach ^ 2 / 2 < M ^ 2 / 2 := by nlinarith [hspec.1]
  have hlt := endpointFn_strictAntiOn hMstar_log.le (lt_trans hMstar_log hlt_sq).le hlt_sq
  rwa [hf_star] at hlt

/-- **Unique smooth soliton turning point**: for every Mach number in Sagdeev's existence
window `1 < M < M_*`, there is a unique interior turning point `φ_max ∈ (0, M² / 2)` where
`V_M(φ_max) = 0`. Moreover, `V_M < 0` on `(0, φ_max)`, the turning point is non-degenerate
(`V_M'(φ_max) > 0`), and the ion crest velocity `v_i(φ_max)` is strictly positive. -/
theorem soliton_turning_point_unique {M : ℝ} (hM1 : 1 < M) (hM2 : M < criticalMach) :
    ∃! φ_max : ℝ, φ_max ∈ Ioo 0 (M ^ 2 / 2) ∧ sagdeevPotential M φ_max = 0 ∧
      (∀ φ ∈ Ioo 0 φ_max, sagdeevPotential M φ < 0) ∧
      0 < ionDensity M φ_max - boltzmannElectronDensity φ_max ∧
      0 < ionVelocity M φ_max := by
  obtain ⟨φ₀, ⟨hφ₀_mem, _, _, hVφ₀_neg, hanti, hmono, _, hderiv_pos⟩, _⟩ :=
    supersonic_well_structure hM1
  have hend_pos : 0 < sagdeevPotential M (M ^ 2 / 2) :=
    endpoint_pos_of_lt_criticalMach hM1 hM2
  have hcont : ContinuousOn (sagdeevPotential M) (Icc φ₀ (M ^ 2 / 2)) :=
    (continuous_sagdeevPotential M).continuousOn
  obtain ⟨φ_max, hφm_mem, hφm_eq⟩ :=
    intermediate_value_Ioo hφ₀_mem.2.le hcont ⟨hVφ₀_neg, hend_pos⟩
  have hφm_in : φ_max ∈ Ioo 0 (M ^ 2 / 2) := ⟨lt_trans hφ₀_mem.1 hφm_mem.1, hφm_mem.2⟩
  have hV_neg_on : ∀ φ ∈ Ioo 0 φ_max, sagdeevPotential M φ < 0 := by
    intro φ hφ
    by_cases hle : φ ≤ φ₀
    · have := hanti (left_mem_Icc.mpr hφ₀_mem.1.le) ⟨hφ.1.le, hle⟩ hφ.1
      rwa [sagdeevPotential_zero] at this
    · push Not at hle
      have := hmono ⟨hle.le, (lt_trans hφ.2 hφm_mem.2).le⟩ ⟨hφm_mem.1.le, hφm_mem.2.le⟩ hφ.2
      rwa [hφm_eq] at this
  have hvel_pos : 0 < ionVelocity M φ_max := by
    unfold ionVelocity
    exact Real.sqrt_pos.mpr (by linarith [hφm_mem.2])
  refine ⟨φ_max, ⟨hφm_in, hφm_eq, hV_neg_on, hderiv_pos φ_max hφm_mem, hvel_pos⟩, ?_⟩
  intro φ₁ hφ₁
  have hφ₁_gt : φ₀ < φ₁ := by
    by_contra hle
    push Not at hle
    have := hanti (left_mem_Icc.mpr hφ₀_mem.1.le) ⟨hφ₁.1.1.le, hle⟩ hφ₁.1.1
    rw [sagdeevPotential_zero] at this
    linarith [hφ₁.2.1]
  rcases lt_trichotomy φ₁ φ_max with hlt | heq | hgt
  · have := hmono ⟨hφ₁_gt.le, hφ₁.1.2.le⟩ ⟨hφm_mem.1.le, hφm_mem.2.le⟩ hlt
    linarith [hφ₁.2.1, hφm_eq]
  · exact heq
  · have := hmono ⟨hφm_mem.1.le, hφm_mem.2.le⟩ ⟨hφ₁_gt.le, hφ₁.1.2.le⟩ hgt
    linarith [hφ₁.2.1, hφm_eq]

/-- **Supercritical wave breaking**: for `M > M_*`, `V_M(φ) < 0` on all of `(0, M² / 2]`,
so no compressive solitary wave exists (ions are reflected before the potential can turn). -/
theorem supercritical_no_soliton {M : ℝ} (hM : criticalMach < M) :
    ∀ φ ∈ Ioc 0 (M ^ 2 / 2), sagdeevPotential M φ < 0 := by
  have hM1 : 1 < M := lt_trans criticalMach_spec.1 hM
  obtain ⟨φ₀, ⟨hφ₀_mem, _, _, _, hanti, hmono, _, _⟩, _⟩ := supersonic_well_structure hM1
  have hend_neg : sagdeevPotential M (M ^ 2 / 2) < 0 := endpoint_neg_of_gt_criticalMach hM
  intro φ hφ
  by_cases hle : φ ≤ φ₀
  · have := hanti (left_mem_Icc.mpr hφ₀_mem.1.le) ⟨hφ.1.le, hle⟩ hφ.1
    rwa [sagdeevPotential_zero] at this
  · push Not at hle
    have hle_end : sagdeevPotential M φ ≤ sagdeevPotential M (M ^ 2 / 2) :=
      hmono.monotoneOn ⟨hle.le, hφ.2⟩ (right_mem_Icc.mpr hφ₀_mem.2.le) hφ.2
    linarith

/-- **Exact ion-reflection threshold at `M = M_*`**: the pseudopotential reaches zero precisely
at the barrier `φ_max = M_*² / 2`, remains strictly negative on `(0, M_*² / 2)`, and the ion
velocity drops to zero at the crest (`v_i(M_*² / 2) = 0`). -/
theorem critical_mach_reflection_threshold :
    sagdeevPotential criticalMach (criticalMach ^ 2 / 2) = 0 ∧
    (∀ φ ∈ Ioo 0 (criticalMach ^ 2 / 2), sagdeevPotential criticalMach φ < 0) ∧
    ionVelocity criticalMach (criticalMach ^ 2 / 2) = 0 := by
  have hspec := criticalMach_spec
  have hMne : criticalMach ≠ 0 := by linarith [hspec.1]
  have hend : sagdeevPotential criticalMach (criticalMach ^ 2 / 2) = 0 := by
    rw [sagdeevPotential_endpoint hMne]
    linarith [hspec.2]
  obtain ⟨φ₀, ⟨hφ₀_mem, _, _, _, hanti, hmono, _, _⟩, _⟩ := supersonic_well_structure hspec.1
  refine ⟨hend, ?_, ?_⟩
  · intro φ hφ
    by_cases hle : φ ≤ φ₀
    · have := hanti (left_mem_Icc.mpr hφ₀_mem.1.le) ⟨hφ.1.le, hle⟩ hφ.1
      rwa [sagdeevPotential_zero] at this
    · push Not at hle
      have := hmono ⟨hle.le, hφ.2.le⟩ (right_mem_Icc.mpr hφ₀_mem.2.le) hφ.2
      rwa [hend] at this
  · unfold ionVelocity
    have : criticalMach ^ 2 - 2 * (criticalMach ^ 2 / 2) = 0 := by ring
    rw [this, Real.sqrt_zero]

/-- **Sagdeev's exact ion-acoustic soliton existence window**: for `M > 0`, the pseudopotential
admits a smooth interior turning point `φ_max ∈ (0, M² / 2)` with `V_M(φ_max) = 0` if and only if
`1 < M < M_*`. -/
theorem ion_acoustic_soliton_window_iff {M : ℝ} (hM : 0 < M) :
    (∃ φ_max ∈ Ioo 0 (M ^ 2 / 2), sagdeevPotential M φ_max = 0) ↔
      1 < M ∧ M < criticalMach := by
  constructor
  · rintro ⟨φ_max, hφ_mem, hφ_eq⟩
    constructor
    · by_contra hle
      push Not at hle
      have := no_subsonic_compressive_soliton hM hle φ_max ⟨hφ_mem.1, hφ_mem.2.le⟩
      linarith
    · by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · have := critical_mach_reflection_threshold.2.1 φ_max hφ_mem
        linarith
      · have := supercritical_no_soliton hgt φ_max ⟨hφ_mem.1, hφ_mem.2.le⟩
        linarith
  · rintro ⟨hM1, hM2⟩
    obtain ⟨φ_max, ⟨hmem, heq, _, _, _⟩, _⟩ := soliton_turning_point_unique hM1 hM2
    exact ⟨φ_max, hmem, heq⟩

/-! ## Section 4: Small-Amplitude KdV Limit & Explicit `sech²` Soliton -/

/-- Third derivative of the Sagdeev pseudopotential on `φ < M² / 2`:
`V_M'''(φ) = 3 / (M⁴ (1 - 2φ / M²)² √(1 - 2φ / M²)) - e^φ`. -/
theorem hasDerivAt_sagdeevPotential_secondDeriv {M φ : ℝ} (hM : M ≠ 0) (hφ : φ < M ^ 2 / 2) :
    HasDerivAt
      (fun x ↦ 1 / (M ^ 2 * (1 - 2 * x / M ^ 2) * Real.sqrt (1 - 2 * x / M ^ 2)) - Real.exp x)
      (3 / (M ^ 4 * (1 - 2 * φ / M ^ 2) ^ 2 * Real.sqrt (1 - 2 * φ / M ^ 2)) - Real.exp φ) φ := by
  have harg : 0 < 1 - 2 * φ / M ^ 2 := one_sub_two_mul_div_sq_pos hM hφ
  have hsq_pos : 0 < Real.sqrt (1 - 2 * φ / M ^ 2) := Real.sqrt_pos.mpr harg
  have h1 := hasDerivAt_arg M φ
  have h2 := hasDerivAt_sqrt_arg hM hφ
  have hprod : HasDerivAt (fun x ↦ M ^ 2 * (1 - 2 * x / M ^ 2))
      (M ^ 2 * (-(2 / M ^ 2))) φ := h1.const_mul (M ^ 2)
  have hden := hprod.fun_mul h2
  have hden_ne : M ^ 2 * (1 - 2 * φ / M ^ 2) * Real.sqrt (1 - 2 * φ / M ^ 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hM) harg.ne') hsq_pos.ne'
  have hinv := (hasDerivAt_const φ (1 : ℝ)).fun_div hden hden_ne
  have hsub := hinv.fun_sub (Real.hasDerivAt_exp φ)
  convert hsub using 1
  set u : ℝ := 1 - 2 * φ / M ^ 2
  set s : ℝ := Real.sqrt u
  have hs : s ≠ 0 := hsq_pos.ne'
  have hs2 : s ^ 2 = u := Real.sq_sqrt harg.le
  have hu : u ≠ 0 := harg.ne'
  field_simp
  rw [show s ^ 3 = s ^ 2 * s by ring, hs2]
  ring

/-- At `φ = 0`, `V_M'''(0) = (3 - M⁴) / M⁴`. At the sonic threshold `M = 1`, `V₁'''(0) = 2`,
so the cubic Taylor term `(1 / 6) V₁'''(0) φ³` equals `(1 / 3) φ³`. -/
theorem sagdeevPotential_thirdDeriv_zero {M : ℝ} (hM : M ≠ 0) :
    HasDerivAt
      (fun x ↦ 1 / (M ^ 2 * (1 - 2 * x / M ^ 2) * Real.sqrt (1 - 2 * x / M ^ 2)) - Real.exp x)
      ((3 - M ^ 4) / M ^ 4) 0 := by
  have h0 : (0 : ℝ) < M ^ 2 / 2 := by positivity
  convert hasDerivAt_sagdeevPotential_secondDeriv hM h0 using 1
  simp only [mul_zero, zero_div, sub_zero, one_pow, Real.sqrt_one, mul_one, Real.exp_zero]
  field_simp

/-- Small-amplitude KdV cubic pseudopotential `V_{KdV,δ}(φ) = -δ φ² + (1/3) φ³`
for `δ = M - 1 > 0` (matching the leading Taylor expansion of `V_M(φ)` as `M → 1⁺`). -/
noncomputable def kdvPseudopotential (δ φ : ℝ) : ℝ :=
  -δ * φ ^ 2 + (1 / 3) * φ ^ 3

/-- Explicit small-amplitude KdV ion-acoustic soliton
`φ_{KdV}(ξ) = 3δ sech²(√(δ/2) ξ) = 3δ / cosh²(√(δ/2) ξ)`. -/
noncomputable def kdvSoliton (δ ξ : ℝ) : ℝ :=
  3 * δ / (Real.cosh (Real.sqrt (δ / 2) * ξ)) ^ 2

private lemma hasDerivAt_cosh_real (x : ℝ) : HasDerivAt Real.cosh (Real.sinh x) x := by
  have heq : Real.cosh = fun t ↦ (Real.exp t + Real.exp (-t)) / 2 := funext Real.cosh_eq
  rw [heq]
  have hneg : HasDerivAt (fun t ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg
  have hsum := ((Real.hasDerivAt_exp x).fun_add hneg).div_const 2
  convert hsum using 1
  rw [Real.sinh_eq]
  ring

private lemma hasDerivAt_sinh_real (x : ℝ) : HasDerivAt Real.sinh (Real.cosh x) x := by
  have heq : Real.sinh = fun t ↦ (Real.exp t - Real.exp (-t)) / 2 := funext Real.sinh_eq
  rw [heq]
  have hneg : HasDerivAt (fun t ↦ Real.exp (-t)) (Real.exp (-x) * (-1)) x :=
    (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_id x).fun_neg
  have hsub := ((Real.hasDerivAt_exp x).fun_sub hneg).div_const 2
  convert hsub using 1
  rw [Real.cosh_eq]
  ring

/-- First derivative of the explicit KdV ion-acoustic soliton. -/
theorem kdvSoliton_hasDerivAt {δ : ℝ} (ξ : ℝ) :
    HasDerivAt (kdvSoliton δ)
      (-(6 * δ * Real.sqrt (δ / 2) * Real.sinh (Real.sqrt (δ / 2) * ξ)) /
        (Real.cosh (Real.sqrt (δ / 2) * ξ)) ^ 3) ξ := by
  set k : ℝ := Real.sqrt (δ / 2)
  have hu : HasDerivAt (fun x ↦ k * x) k ξ := by
    simpa using (hasDerivAt_id ξ).const_mul k
  have hc : HasDerivAt (fun x ↦ Real.cosh (k * x)) (Real.sinh (k * ξ) * k) ξ :=
    (hasDerivAt_cosh_real (k * ξ)).comp ξ hu
  have hc2 : HasDerivAt (fun x ↦ (Real.cosh (k * x)) ^ 2)
      (2 * (Real.cosh (k * ξ)) ^ (2 - 1) * (Real.sinh (k * ξ) * k)) ξ :=
    hc.pow 2
  have hcpos : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos (k * ξ)).ne'
  have hdiv := (hasDerivAt_const ξ (3 * δ)).fun_div hc2 (pow_ne_zero 2 hcpos)
  convert hdiv using 1
  · ext x; rfl
  · field_simp
    ring

/-- **KdV energy first integral**: for `δ > 0`, the explicit `sech²` soliton satisfies
`½ (φ_{KdV}')² + V_{KdV,δ}(φ_{KdV}) = 0` identically on `ℝ`. -/
theorem kdvSoliton_energy_integral {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    (1 / 2) * (deriv (kdvSoliton δ) ξ) ^ 2 + kdvPseudopotential δ (kdvSoliton δ ξ) = 0 := by
  rw [(kdvSoliton_hasDerivAt ξ).deriv]
  unfold kdvPseudopotential kdvSoliton
  set k : ℝ := Real.sqrt (δ / 2)
  have hk2 : k ^ 2 = δ / 2 := Real.sq_sqrt (by linarith)
  have hcpos : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos (k * ξ)).ne'
  have hsinh2 : Real.sinh (k * ξ) ^ 2 = Real.cosh (k * ξ) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (k * ξ)]
  field_simp
  rw [hk2, hsinh2]
  ring

/-- **KdV second-order soliton ODE**: for `δ > 0`, the explicit `sech²` soliton satisfies
`φ_{KdV}'' = 2δ φ_{KdV} - φ_{KdV}² = -V_{KdV,δ}'(φ_{KdV})`. -/
theorem kdvSoliton_ode {δ : ℝ} (hδ : 0 < δ) (ξ : ℝ) :
    HasDerivAt (deriv (kdvSoliton δ))
      (2 * δ * kdvSoliton δ ξ - (kdvSoliton δ ξ) ^ 2) ξ := by
  set k : ℝ := Real.sqrt (δ / 2)
  have hfun : deriv (kdvSoliton δ) = fun x ↦
      -(6 * δ * k * Real.sinh (k * x)) / (Real.cosh (k * x)) ^ 3 := by
    ext x
    exact (kdvSoliton_hasDerivAt x).deriv
  rw [hfun]
  have hu : HasDerivAt (fun x ↦ k * x) k ξ := by
    simpa using (hasDerivAt_id ξ).const_mul k
  have hs : HasDerivAt (fun x ↦ Real.sinh (k * x)) (Real.cosh (k * ξ) * k) ξ :=
    (hasDerivAt_sinh_real (k * ξ)).comp ξ hu
  have hnum : HasDerivAt (fun x ↦ -(6 * δ * k * Real.sinh (k * x)))
      (-(6 * δ * k * (Real.cosh (k * ξ) * k))) ξ :=
    (hs.const_mul (6 * δ * k)).fun_neg
  have hc : HasDerivAt (fun x ↦ Real.cosh (k * x)) (Real.sinh (k * ξ) * k) ξ :=
    (hasDerivAt_cosh_real (k * ξ)).comp ξ hu
  have hc3 : HasDerivAt (fun x ↦ (Real.cosh (k * x)) ^ 3)
      (3 * (Real.cosh (k * ξ)) ^ (3 - 1) * (Real.sinh (k * ξ) * k)) ξ :=
    hc.pow 3
  have hcpos : Real.cosh (k * ξ) ≠ 0 := (Real.cosh_pos (k * ξ)).ne'
  have hdiv := hnum.fun_div hc3 (pow_ne_zero 3 hcpos)
  convert hdiv using 1
  unfold kdvSoliton
  change 2 * δ * (3 * δ / Real.cosh (k * ξ) ^ 2) - (3 * δ / Real.cosh (k * ξ) ^ 2) ^ 2 = _
  have hk2 : k ^ 2 = δ / 2 := Real.sq_sqrt (by linarith)
  have hsinh2 : Real.sinh (k * ξ) ^ 2 = Real.cosh (k * ξ) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (k * ξ)]
  rw [show (3 - 1 : ℕ) = 2 by rfl]
  field_simp
  rw [hk2, hsinh2]
  ring

/-- Peak amplitude `φ_{KdV}(0) = 3δ = 3(M - 1)` and positivity/upper bound
`0 < φ_{KdV}(ξ) ≤ 3δ` for the small-amplitude KdV ion-acoustic soliton. -/
theorem kdvSoliton_peak_and_bounds {δ : ℝ} (hδ : 0 < δ) :
    kdvSoliton δ 0 = 3 * δ ∧
    ∀ ξ, 0 < kdvSoliton δ ξ ∧ kdvSoliton δ ξ ≤ 3 * δ := by
  constructor
  · simp [kdvSoliton]
  · intro ξ
    unfold kdvSoliton
    have hc2 : 1 ≤ (Real.cosh (Real.sqrt (δ / 2) * ξ)) ^ 2 := by
      have hcs := Real.cosh_sq_sub_sinh_sq (Real.sqrt (δ / 2) * ξ)
      nlinarith [sq_nonneg (Real.sinh (Real.sqrt (δ / 2) * ξ))]
    constructor
    · positivity
    · exact div_le_self (by positivity) hc2

/-! ## Section 5: Collisionless Shock Wave via Weak Dissipation -/

/-- **Dissipative energy decay rate**: along a solution of the damped ion-acoustic equation
`φ'' + ν φ' = -V_M'(φ) = n_e(φ) - n_i(φ)`, the mechanical energy
`E(ξ) = ½ (φ'(ξ))² + V_M(φ(ξ))` satisfies `E'(ξ) = -ν (φ'(ξ))²`. -/
theorem dissipative_energy_hasDerivAt {M ν ξ : ℝ} {φ φ' : ℝ → ℝ} (hM : M ≠ 0)
    (hφ : φ ξ < M ^ 2 / 2)
    (hdφ : HasDerivAt φ (φ' ξ) ξ)
    (hdφ' : HasDerivAt φ' (boltzmannElectronDensity (φ ξ) - ionDensity M (φ ξ) - ν * φ' ξ) ξ) :
    HasDerivAt (fun x ↦ sagdeevEnergy M (φ x) (φ' x)) (-ν * (φ' ξ) ^ 2) ξ := by
  have hkin : HasDerivAt (fun x ↦ (1 / 2 : ℝ) * (φ' x) ^ 2)
      ((1 / 2 : ℝ) * (2 * (φ' ξ) ^ (2 - 1) *
        (boltzmannElectronDensity (φ ξ) - ionDensity M (φ ξ) - ν * φ' ξ))) ξ :=
    (hdφ'.pow 2).const_mul (1 / 2)
  have hpot : HasDerivAt (fun x ↦ sagdeevPotential M (φ x))
      ((ionDensity M (φ ξ) - boltzmannElectronDensity (φ ξ)) * φ' ξ) ξ :=
    (hasDerivAt_sagdeevPotential hM hφ).comp ξ hdφ
  have hsum := hkin.fun_add hpot
  convert hsum using 1
  · ext x; rfl
  · ring

/-- **Monotonic energy dissipation**: for `ν ≥ 0`, the pseudopotential energy `E(ξ)` is
antitone (monotonically non-increasing) along every solution of `φ'' + ν φ' = -V_M'(φ)`. -/
theorem dissipative_energy_antitone {M ν : ℝ} {φ φ' : ℝ → ℝ} (hM : M ≠ 0) (hν : 0 ≤ ν)
    (hbound : ∀ ξ, φ ξ < M ^ 2 / 2)
    (hdφ : ∀ ξ, HasDerivAt φ (φ' ξ) ξ)
    (hdφ' : ∀ ξ, HasDerivAt φ'
      (boltzmannElectronDensity (φ ξ) - ionDensity M (φ ξ) - ν * φ' ξ) ξ) :
    Antitone (fun ξ ↦ sagdeevEnergy M (φ ξ) (φ' ξ)) := by
  apply antitone_of_deriv_nonpos
  · intro ξ
    exact (dissipative_energy_hasDerivAt hM (hbound ξ) (hdφ ξ) (hdφ' ξ)).differentiableAt
  · intro ξ
    rw [(dissipative_energy_hasDerivAt hM (hbound ξ) (hdφ ξ) (hdφ' ξ)).deriv]
    nlinarith [sq_nonneg (φ' ξ)]

/-- **Sagdeev's collisionless shock trapping theorem**: for `1 < M < M_*` and weak dissipation
`ν > 0`, consider a global solution of `φ'' + ν φ' = n_e(φ) - n_i(φ)` originating from the
undisturbed upstream state (`φ, φ' → 0` as `ξ → -∞`) with nontrivial variation (`φ'(ξ₀) ≠ 0`).
Then:
1. For all `ξ > ξ₀`, the mechanical energy is strictly negative (`E(ξ) < 0`), hence
   `V_M(φ(ξ)) < 0` and `φ(ξ) ≠ 0` — the trajectory can **never** return to the upstream state.
2. Letting `φ_max ∈ (0, M² / 2)` be the unique soliton turning point, if the wave enters the
   compressive potential well at some `ξ₁ > ξ₀` (`0 < φ(ξ₁) < φ_max`), then `0 < φ(ξ) < φ_max`
   for **all** `ξ ≥ ξ₁`: the trajectory is permanently trapped inside the potential well,
   forming an oscillatory collisionless shock around the compressed downstream state `φ₀`. -/
theorem dissipative_shock_trapping {M ν ξ₀ : ℝ} {φ φ' : ℝ → ℝ}
    (hM1 : 1 < M) (_hM2 : M < criticalMach) (hν : 0 < ν)
    (hbound : ∀ ξ, φ ξ < M ^ 2 / 2)
    (hdφ : ∀ ξ, HasDerivAt φ (φ' ξ) ξ)
    (hdφ' : ∀ ξ, HasDerivAt φ'
      (boltzmannElectronDensity (φ ξ) - ionDensity M (φ ξ) - ν * φ' ξ) ξ)
    (hφ_lim : Tendsto φ atBot (𝓝 0))
    (hφ'_lim : Tendsto φ' atBot (𝓝 0))
    (hnt : φ' ξ₀ ≠ 0) :
    (∀ ξ > ξ₀, sagdeevEnergy M (φ ξ) (φ' ξ) < 0 ∧
      sagdeevPotential M (φ ξ) < 0 ∧ φ ξ ≠ 0) ∧
    (∀ φ_max ∈ Ioo 0 (M ^ 2 / 2), sagdeevPotential M φ_max = 0 →
      ∀ ξ₁ > ξ₀, 0 < φ ξ₁ → φ ξ₁ < φ_max →
        ∀ ξ ≥ ξ₁, 0 < φ ξ ∧ φ ξ < φ_max) := by
  have hMne : M ≠ 0 := by linarith
  set E : ℝ → ℝ := fun x ↦ sagdeevEnergy M (φ x) (φ' x)
  have hE_anti : Antitone E :=
    dissipative_energy_antitone hMne hν.le hbound hdφ hdφ'
  have hE_lim : Tendsto E atBot (𝓝 0) := by
    have hpot : Tendsto (fun x ↦ sagdeevPotential M (φ x)) atBot (𝓝 0) := by
      have hct := (continuous_sagdeevPotential M).continuousAt (x := (0 : ℝ)).tendsto
      rw [sagdeevPotential_zero] at hct
      exact hct.comp hφ_lim
    have hkin : Tendsto (fun x ↦ (1 / 2 : ℝ) * (φ' x) ^ 2) atBot (𝓝 0) := by
      simpa using ((hφ'_lim.pow 2).const_mul (1 / 2 : ℝ))
    simpa [E, sagdeevEnergy] using hkin.add hpot
  -- For every ξ, E(ξ) ≤ 0 (since E is antitone and tends to 0 at -∞)
  have hE_nonpos : ∀ ξ, E ξ ≤ 0 := by
    intro ξ
    have hev : ∀ᶠ x in atBot, E ξ ≤ E x := by
      filter_upwards [eventually_le_atBot ξ] with x hx
      exact hE_anti hx
    exact ge_of_tendsto hE_lim hev
  -- For every ξ > ξ₀, E(ξ) < E(ξ₀) ≤ 0
  have hE_neg : ∀ ξ > ξ₀, E ξ < 0 := by
    intro ξ hξ
    have hle : E ξ ≤ E ξ₀ := hE_anti hξ.le
    have hlt : E ξ < E ξ₀ := by
      rcases lt_or_eq_of_le hle with h | heq
      · exact h
      · -- If E(ξ) = E(ξ₀), then E is constant on [ξ₀, ξ], contradicting E'(ξ₀) = -ν(φ' ξ₀)² < 0
        exfalso
        have hconst : ∀ t ∈ Icc ξ₀ ξ, E t = E ξ₀ := fun t ht ↦
          le_antisymm (hE_anti ht.1) (heq ▸ hE_anti ht.2)
        have h0_within : HasDerivWithinAt E 0 (Icc ξ₀ ξ) ξ₀ := by
          have hc : HasDerivWithinAt (fun _ : ℝ ↦ E ξ₀) 0 (Icc ξ₀ ξ) ξ₀ :=
            hasDerivWithinAt_const ξ₀ (Icc ξ₀ ξ) (E ξ₀)
          exact hc.congr hconst (hconst ξ₀ (left_mem_Icc.mpr hξ.le))
        have hd_within : HasDerivWithinAt E (-ν * (φ' ξ₀) ^ 2) (Icc ξ₀ ξ) ξ₀ :=
          (dissipative_energy_hasDerivAt hMne (hbound ξ₀) (hdφ ξ₀) (hdφ' ξ₀)).hasDerivWithinAt
        have hu : UniqueDiffWithinAt ℝ (Icc ξ₀ ξ) ξ₀ :=
          uniqueDiffOn_Icc hξ ξ₀ (left_mem_Icc.mpr hξ.le)
        have hderiv_eq : -ν * (φ' ξ₀) ^ 2 = 0 := by
          rw [← hd_within.derivWithin hu, h0_within.derivWithin hu]
        have hsq : 0 < (φ' ξ₀) ^ 2 := sq_pos_of_ne_zero hnt
        nlinarith
    linarith [hE_nonpos ξ₀]
  have hpart1 : ∀ ξ > ξ₀, E ξ < 0 ∧ sagdeevPotential M (φ ξ) < 0 ∧ φ ξ ≠ 0 := by
    intro ξ hξ
    have hEn := hE_neg ξ hξ
    have hVn : sagdeevPotential M (φ ξ) < 0 := by
      have : 0 ≤ (1 / 2 : ℝ) * (φ' ξ) ^ 2 := by positivity
      dsimp only [E, sagdeevEnergy] at hEn
      linarith
    have hne0 : φ ξ ≠ 0 := by
      intro h0
      rw [h0, sagdeevPotential_zero] at hVn
      exact lt_irrefl 0 hVn
    exact ⟨hEn, hVn, hne0⟩
  refine ⟨hpart1, ?_⟩
  intro φ_max _ hV_max ξ₁ hξ₁ hφ1_pos hφ1_lt ξ hξ
  have hcont : Continuous φ :=
    continuous_iff_continuousAt.mpr (fun x ↦ (hdφ x).continuousAt)
  constructor
  · by_contra hle
    push Not at hle
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc' hξ hcont.continuousOn ⟨hle, hφ1_pos.le⟩
    exact (hpart1 t (lt_of_lt_of_le hξ₁ ht_mem.1)).2.2 ht_eq
  · by_contra hge
    push Not at hge
    obtain ⟨t, ht_mem, ht_eq⟩ :=
      intermediate_value_Icc hξ hcont.continuousOn ⟨hφ1_lt.le, hge⟩
    have hVn := (hpart1 t (lt_of_lt_of_le hξ₁ ht_mem.1)).2.1
    rw [ht_eq, hV_max] at hVn
    exact lt_irrefl 0 hVn

end SovietLean.Sagdeev1964
