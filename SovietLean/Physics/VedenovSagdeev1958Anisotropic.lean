module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Vedenov and Sagdeev (1958), *Some properties of a plasma with an anisotropic ion velocity
distribution in a magnetic field*

Entry: `entries/physics/1958-vedenov-sagdeev-anisotropic-plasma/`.

Original publication: A. A. Vedenov and R. Z. Sagdeev, «О некоторых свойствах плазмы с
анизотропным распределением скоростей ионов в магнитном поле», *Физика плазмы и проблема
управляемых термоядерных реакций* (ed. M. A. Leontovich), Vol. 3, pp. 278–284 (Izd-vo AN SSSR,
Moscow, 1958); English translation in *Plasma Physics and the Problem of Controlled Thermonuclear
Reactions*, Vol. 3, pp. 332–339 (Pergamon Press, 1959).

This module formalizes the mathematical core of Vedenov and Sagdeev's (1958) stability theory
for a collisionless magnetized plasma with anisotropic pressures `(P_par, P_perp)` (bi-Maxwellian
temperatures `T_par, T_perp`) in Gaussian (CGS) units:

1. **Plasma parameters**: Magnetic pressure `P_B = B₀² / (8π)`, parallel and perpendicular plasma
   betas `β_par = 8π P_par / B₀²`, `β_perp = 8π P_perp / B₀²`, Alfvén speed squared
   `v_A² = B₀² / (4π ρ)`, and pressure/temperature anisotropy `A = P_perp / P_par - 1`.
2. **Alfvén / firehose instability**: From the low-frequency dispersion relation
   `ω² = k_par² (v_A² + (P_perp - P_par) / ρ) = k_par² v_A² (1 + (β_perp - β_par) / 2)`, we prove
   the exact firehose criterion `ω² < 0 ↔ P_par - P_perp > B₀² / (4π) ↔ β_par - β_perp > 2`,
   stability of isotropic plasmas and low-`β_par` (`β_par ≤ 2`) plasmas, and the exact growth rate
   `γ = |k_par| √((P_par - P_perp) / ρ - v_A²)`.
3. **Bi-Maxwellian perpendicular velocity moments**: Using exact improper integrals on `(0, ∞)`,
   we evaluate the normalized exponential moments `∫₀^∞ u^k e^{-u} du` (`k = 0, 1, 2`) and the
   cylindrical 2D Maxwellian velocity moments `⟨v_perp^0⟩ = 1`, `⟨v_perp^2⟩ = 1 / a`,
   `⟨v_perp^4⟩ = 2 / a²` (for `a = m / (2 T_perp)`), proving the exact fourth-to-second moment
   ratio `⟨v_perp^4⟩ / ⟨v_perp^2⟩² = 2` and deriving the kinetic mirror marginal-stability parameter
   `Λ = 1 + β_perp (1 - T_perp / T_par)` from perpendicular pressure balance.
4. **Kinetic mirror instability (Vedenov–Sagdeev 1958 threshold)**: We prove the exact criterion
   `Λ < 0 ↔ P_perp² / P_par - P_perp > B₀² / (8π) ↔ β_perp (T_perp / T_par - 1) > 1`, necessity
   of `T_perp > T_par`, monotonicity in `β_perp` and `T_perp / T_par`, and the oblique-propagation
   threshold `Λ + (k_par / k_perp)² (1 + (β_perp - β_par) / 2) < 0`.
5. **Exact kinetic vs. CGL double-adiabatic discrepancy**: From the linearized Chew–Goldberger–Low
   (CGL) double-adiabatic equations and parallel force balance, we derive the fluid parameter
   `Λ_CGL = 1 + β_perp (1 - P_perp / (6 P_par))`, prove
   `Λ_CGL - Λ = (5/6) β_perp (P_perp / P_par) > 0`, characterize the exact parameter band
   `1 + 1/β_perp < T_perp/T_par ≤ 6(1 + 1/β_perp)` where the plasma is CGL-stable yet kinetically
   mirror-unstable, and show that for `1 < T_perp/T_par ≤ 6` CGL predicts unconditional stability
   at all `β_perp > 0` while kinetic theory predicts instability above
   `β_perp = 1 / (T_perp / T_par - 1)`.
6. **Full `(β_par, β_perp)` low-frequency stability diagram**: We prove that the firehose- and
   mirror-unstable regions are disjoint and strictly separated by the isotropic diagonal
   `β_perp = β_par`, characterize the exact stability wedge
   `1 - 2 / β_par ≤ T_perp / T_par ≤ 1 + 1 / β_perp` together with the sharp upper bound
   `T_perp / T_par ≤ (1 + √(1 + 4 / β_par)) / 2`, and prove high-`β` isotropization:
   `T_perp / T_par → 1` as `β_par → ∞` for any family of low-frequency stable plasmas.

## Formal version and how it matches the paper

| Paper | Lean |
|---|---|
| Beta & Alfvén | `beta_ratio_eq_pressure_ratio`, `pressure_diff_div_rho_eq_alfven_beta` |
| Firehose dispersion | `firehoseOmegaSq_eq_beta` |
| Firehose thresholds | `firehose_instability_iff_pressure`, `firehose_instability_iff_beta` |
| Firehose stability | `firehose_stable_isotropic`, `no_firehose_of_betaPar_le_two` |
| Firehose growth rate | `firehose_growthRate_sq`, `firehose_growthRate_eq_beta` |
| Moment ratio `= 2` | `expMoment_ratio_two`, `biMaxwell_fourth_to_second_moment_ratio` |
| Kinetic mirror response | `kinetic_mirror_pressure_response` |
| Mirror thresholds | `mirror_instability_iff_pressure`, `mirror_instability_iff_beta` |
| Necessity & monotonicity | `mirror_requires_perp_gt_par`, `mirrorLambda_strictAnti_in_ratio` |
| Oblique mirror angle | `mirror_oblique_instability_iff` |
| CGL derivation & gap | `cgl_mirror_from_double_adiabatic`, `cgl_minus_kinetic_mirrorLambda` |
| CGL vs. kinetic band | `cgl_stable_yet_kinetic_unstable_iff` |
| Disjoint unstable zones | `firehose_mirror_disjoint` |
| Stability wedge | `low_freq_stability_wedge_iff`, `low_freq_stable_sharp_upper_bound` |
| High-`β` isotropization | `low_freq_stable_anisotropy_envelope`, `high_beta_isotropization` |
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SovietLean.VedenovSagdeev1958

/-! ## Section 1: Plasma Beta, Alfvén Speed, and Anisotropy Parameters -/

/-- Magnetic field pressure `P_B = B₀² / (8π)` in Gaussian (CGS) units. -/
noncomputable def magneticPressure (B₀ : ℝ) : ℝ := B₀ ^ 2 / (8 * Real.pi)

/-- Parallel plasma beta `β_par = 8π P_par / B₀²` in Gaussian (CGS) units. -/
noncomputable def betaPar (B₀ P_par : ℝ) : ℝ := 8 * Real.pi * P_par / B₀ ^ 2

/-- Perpendicular plasma beta `β_perp = 8π P_perp / B₀²` in Gaussian (CGS) units. -/
noncomputable def betaPerp (B₀ P_perp : ℝ) : ℝ := 8 * Real.pi * P_perp / B₀ ^ 2

/-- Squared Alfvén speed `v_A² = B₀² / (4π ρ)` in Gaussian (CGS) units. -/
noncomputable def alfvenSpeedSq (B₀ ρ : ℝ) : ℝ := B₀ ^ 2 / (4 * Real.pi * ρ)

/-- Pressure/temperature anisotropy parameter `A = P_perp / P_par - 1`. -/
noncomputable def anisotropy (P_par P_perp : ℝ) : ℝ := P_perp / P_par - 1

theorem magneticPressure_pos {B₀ : ℝ} (hB : 0 < B₀) : 0 < magneticPressure B₀ := by
  unfold magneticPressure; positivity

theorem betaPar_pos {B₀ P_par : ℝ} (hB : 0 < B₀) (hP : 0 < P_par) : 0 < betaPar B₀ P_par := by
  unfold betaPar; positivity

theorem betaPerp_pos {B₀ P_perp : ℝ} (hB : 0 < B₀) (hP : 0 < P_perp) : 0 < betaPerp B₀ P_perp := by
  unfold betaPerp; positivity

theorem alfvenSpeedSq_pos {B₀ ρ : ℝ} (hB : 0 < B₀) (hρ : 0 < ρ) : 0 < alfvenSpeedSq B₀ ρ := by
  unfold alfvenSpeedSq; positivity

/-- Both parallel and perpendicular plasma betas equal the ratio of kinetic pressure
to magnetic pressure `P_B = B₀² / (8π)`. -/
theorem beta_eq_pressure_div_magneticPressure {B₀ P_par P_perp : ℝ} (hB : 0 < B₀) :
    betaPar B₀ P_par = P_par / magneticPressure B₀ ∧
    betaPerp B₀ P_perp = P_perp / magneticPressure B₀ := by
  unfold betaPar betaPerp magneticPressure
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBne : B₀ ≠ 0 := hB.ne'
  constructor <;> field_simp

/-- The ratio of perpendicular to parallel beta equals the pressure ratio `P_perp / P_par`. -/
theorem beta_ratio_eq_pressure_ratio {B₀ P_par P_perp : ℝ} (hB : 0 < B₀) (hP : P_par ≠ 0) :
    betaPerp B₀ P_perp / betaPar B₀ P_par = P_perp / P_par := by
  unfold betaPerp betaPar
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBne : B₀ ≠ 0 := hB.ne'
  field_simp

/-- For an ideal bi-Maxwellian ion species with number density `n > 0` and pressures
`P_par = n T_par`, `P_perp = n T_perp`, the pressure ratio and anisotropy depend only
on the temperature ratio `T_perp / T_par`. -/
theorem pressure_ratio_eq_temp_ratio {n T_par T_perp : ℝ} (hn : 0 < n) :
    (n * T_perp) / (n * T_par) = T_perp / T_par ∧
    anisotropy (n * T_par) (n * T_perp) = T_perp / T_par - 1 := by
  unfold anisotropy
  have hne : n ≠ 0 := hn.ne'
  constructor
  · exact mul_div_mul_left T_perp T_par hne
  · rw [mul_div_mul_left T_perp T_par hne]

/-- Exact relation expressing the pressure-anisotropy acceleration `(P_perp - P_par) / ρ`
in terms of the Alfvén speed squared and the beta difference `(β_perp - β_par) / 2`. -/
theorem pressure_diff_div_rho_eq_alfven_beta {B₀ ρ P_par P_perp : ℝ} (hB : 0 < B₀) (hρ : 0 < ρ) :
    (P_perp - P_par) / ρ = alfvenSpeedSq B₀ ρ * ((betaPerp B₀ P_perp - betaPar B₀ P_par) / 2) := by
  unfold alfvenSpeedSq betaPerp betaPar
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBne : B₀ ≠ 0 := hB.ne'
  have hρne : ρ ≠ 0 := hρ.ne'
  field_simp
  ring

/-! ## Section 2: Alfvén / Firehose Dispersion Relation and Instability Criterion -/

/-- Squared frequency `ω²` of the low-frequency Alfvén / firehose mode in a magnetized plasma
with anisotropic pressure: `ω² = k_par² (v_A² + (P_perp - P_par) / ρ)`. -/
noncomputable def firehoseOmegaSq (B₀ ρ P_par P_perp k_par : ℝ) : ℝ :=
  k_par ^ 2 * (alfvenSpeedSq B₀ ρ + (P_perp - P_par) / ρ)

/-- Growth rate `γ = |k_par| √((P_par - P_perp) / ρ - v_A²)` of an unstable firehose mode. -/
noncomputable def firehoseGrowthRate (B₀ ρ P_par P_perp k_par : ℝ) : ℝ :=
  |k_par| * Real.sqrt ((P_par - P_perp) / ρ - alfvenSpeedSq B₀ ρ)

/-- **Firehose dispersion relation in beta form**:
`ω² = k_par² v_A² (1 + (β_perp - β_par) / 2)`. -/
theorem firehoseOmegaSq_eq_beta {B₀ ρ P_par P_perp k_par : ℝ} (hB : 0 < B₀) (hρ : 0 < ρ) :
    firehoseOmegaSq B₀ ρ P_par P_perp k_par =
      k_par ^ 2 * alfvenSpeedSq B₀ ρ * (1 + (betaPerp B₀ P_perp - betaPar B₀ P_par) / 2) := by
  unfold firehoseOmegaSq
  rw [pressure_diff_div_rho_eq_alfven_beta hB hρ]
  ring

/-- **Firehose instability criterion (pressure form)**:
for `B₀ > 0`, `ρ > 0`, `k_par ≠ 0`, the Alfvén mode is unstable (`ω² < 0`) if and only if
`P_par - P_perp > B₀² / (4π)`. -/
theorem firehose_instability_iff_pressure {B₀ ρ P_par P_perp k_par : ℝ}
    (hρ : 0 < ρ) (hk : k_par ≠ 0) :
    firehoseOmegaSq B₀ ρ P_par P_perp k_par < 0 ↔ P_par - P_perp > B₀ ^ 2 / (4 * Real.pi) := by
  unfold firehoseOmegaSq alfvenSpeedSq
  have hk2 : 0 < k_par ^ 2 := sq_pos_of_ne_zero hk
  have hid : B₀ ^ 2 / (4 * Real.pi * ρ) + (P_perp - P_par) / ρ =
      (B₀ ^ 2 / (4 * Real.pi) + (P_perp - P_par)) / ρ := by ring
  rw [hid, mul_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩)
    · have hnum : B₀ ^ 2 / (4 * Real.pi) + (P_perp - P_par) < 0 := by
        rwa [div_lt_iff₀ hρ, zero_mul] at h
      linarith
    · linarith
  · intro h
    left
    refine ⟨hk2, ?_⟩
    rw [div_lt_iff₀ hρ, zero_mul]
    linarith

/-- **Firehose instability criterion (beta form)**:
for `B₀ > 0`, `ρ > 0`, `k_par ≠ 0`, `ω² < 0 ↔ β_par - β_perp > 2`. -/
theorem firehose_instability_iff_beta {B₀ ρ P_par P_perp k_par : ℝ}
    (hB : 0 < B₀) (hρ : 0 < ρ) (hk : k_par ≠ 0) :
    firehoseOmegaSq B₀ ρ P_par P_perp k_par < 0 ↔ betaPar B₀ P_par - betaPerp B₀ P_perp > 2 := by
  rw [firehoseOmegaSq_eq_beta hB hρ]
  have hpos : 0 < k_par ^ 2 * alfvenSpeedSq B₀ ρ :=
    mul_pos (sq_pos_of_ne_zero hk) (alfvenSpeedSq_pos hB hρ)
  rw [mul_neg_iff]
  constructor
  · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
  · intro h
    left
    exact ⟨hpos, by linarith⟩

/-- **Isotropic firehose stability**: when `P_par = P_perp`, the dispersion relation reduces
to the shear Alfvén wave `ω² = k_par² v_A² > 0`. -/
theorem firehose_stable_isotropic {B₀ ρ P k_par : ℝ}
    (hB : 0 < B₀) (hρ : 0 < ρ) (hk : k_par ≠ 0) :
    firehoseOmegaSq B₀ ρ P P k_par = k_par ^ 2 * alfvenSpeedSq B₀ ρ ∧
    0 < firehoseOmegaSq B₀ ρ P P k_par := by
  unfold firehoseOmegaSq
  have heq : k_par ^ 2 * (alfvenSpeedSq B₀ ρ + (P - P) / ρ) =
      k_par ^ 2 * alfvenSpeedSq B₀ ρ := by ring
  refine ⟨heq, ?_⟩
  rw [heq]
  exact mul_pos (sq_pos_of_ne_zero hk) (alfvenSpeedSq_pos hB hρ)

/-- Whenever `P_perp ≥ P_par`, the Alfvén / firehose mode is strictly stable (`ω² > 0`). -/
theorem firehose_stable_of_perp_ge_par {B₀ ρ P_par P_perp k_par : ℝ}
    (hB : 0 < B₀) (hρ : 0 < ρ) (hk : k_par ≠ 0) (hle : P_par ≤ P_perp) :
    0 < firehoseOmegaSq B₀ ρ P_par P_perp k_par := by
  unfold firehoseOmegaSq
  have h1 : 0 < k_par ^ 2 := sq_pos_of_ne_zero hk
  have h2 : 0 < alfvenSpeedSq B₀ ρ := alfvenSpeedSq_pos hB hρ
  have h3 : 0 ≤ (P_perp - P_par) / ρ := div_nonneg (sub_nonneg.mpr hle) hρ.le
  positivity

/-- **Low-beta immunity to firehose instability**: if `β_par ≤ 2` and `P_perp > 0`, the plasma
is strictly firehose-stable (`ω² > 0`) regardless of how small `P_perp` is. -/
theorem no_firehose_of_betaPar_le_two {B₀ ρ P_par P_perp k_par : ℝ}
    (hB : 0 < B₀) (hρ : 0 < ρ) (hPperp : 0 < P_perp) (hk : k_par ≠ 0)
    (hβ : betaPar B₀ P_par ≤ 2) :
    0 < firehoseOmegaSq B₀ ρ P_par P_perp k_par := by
  rw [firehoseOmegaSq_eq_beta hB hρ]
  have hpos : 0 < k_par ^ 2 * alfvenSpeedSq B₀ ρ :=
    mul_pos (sq_pos_of_ne_zero hk) (alfvenSpeedSq_pos hB hρ)
  have hβperp : 0 < betaPerp B₀ P_perp := betaPerp_pos hB hPperp
  have hfac : 0 < 1 + (betaPerp B₀ P_perp - betaPar B₀ P_par) / 2 := by linarith
  exact mul_pos hpos hfac

/-- **Exact firehose growth rate**: in the unstable regime (`ω² < 0`), the growth rate
`γ = |k_par| √((P_par - P_perp) / ρ - v_A²)` is strictly positive and satisfies `γ² = -ω²`. -/
theorem firehose_growthRate_sq {B₀ ρ P_par P_perp k_par : ℝ}
    (hρ : 0 < ρ) (hk : k_par ≠ 0)
    (hunst : firehoseOmegaSq B₀ ρ P_par P_perp k_par < 0) :
    0 < firehoseGrowthRate B₀ ρ P_par P_perp k_par ∧
    (firehoseGrowthRate B₀ ρ P_par P_perp k_par) ^ 2 =
      -firehoseOmegaSq B₀ ρ P_par P_perp k_par := by
  have hP : P_par - P_perp > B₀ ^ 2 / (4 * Real.pi) :=
    (firehose_instability_iff_pressure hρ hk).mp hunst
  have hrad : 0 < (P_par - P_perp) / ρ - alfvenSpeedSq B₀ ρ := by
    unfold alfvenSpeedSq
    have h1 : 0 < (P_par - P_perp) - B₀ ^ 2 / (4 * Real.pi) := by linarith
    have h2 : 0 < ((P_par - P_perp) - B₀ ^ 2 / (4 * Real.pi)) / ρ := div_pos h1 hρ
    convert h2 using 1
    ring
  unfold firehoseGrowthRate firehoseOmegaSq
  constructor
  · exact mul_pos (abs_pos.mpr hk) (Real.sqrt_pos.mpr hrad)
  · rw [mul_pow, sq_abs, Real.sq_sqrt hrad.le]
    ring

/-- **Firehose growth rate in beta form**:
`γ = |k_par| v_A √((β_par - β_perp) / 2 - 1)` where `v_A = √(v_A²)`. -/
theorem firehose_growthRate_eq_beta {B₀ ρ P_par P_perp k_par : ℝ}
    (hB : 0 < B₀) (hρ : 0 < ρ) :
    firehoseGrowthRate B₀ ρ P_par P_perp k_par =
      |k_par| * Real.sqrt (alfvenSpeedSq B₀ ρ) *
        Real.sqrt ((betaPar B₀ P_par - betaPerp B₀ P_perp) / 2 - 1) := by
  unfold firehoseGrowthRate
  have harg : (P_par - P_perp) / ρ - alfvenSpeedSq B₀ ρ =
      alfvenSpeedSq B₀ ρ * ((betaPar B₀ P_par - betaPerp B₀ P_perp) / 2 - 1) := by
    have h := pressure_diff_div_rho_eq_alfven_beta (B₀ := B₀) (ρ := ρ) (P_par := P_par)
      (P_perp := P_perp) hB hρ
    linarith [show (P_par - P_perp) / ρ = -((P_perp - P_par) / ρ) by ring]
  rw [harg, Real.sqrt_mul (alfvenSpeedSq_pos hB hρ).le, mul_assoc]

/-! ## Section 3: Bi-Maxwellian Velocity Moments and Kinetic Derivation of Mirror Susceptibility -/

/-- The `k`-th dimensionless exponential moment `I_k = ∫₀^∞ u^k e^{-u} du`, corresponding
to the perpendicular kinetic energy variable `u = m v_perp² / (2 T_perp)`. -/
noncomputable def expMoment (k : ℕ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), u ^ k * Real.exp (-u)

/-- The `k`-th perpendicular velocity moment `⟨v_perp^k⟩ = ∫₀^∞ (2 a v) v^k e^{-a v²} dv`
for a 2D Maxwellian distribution with inverse squared thermal speed `a = m / (2 T_perp) > 0`. -/
noncomputable def biMaxwellPerpMoment (k : ℕ) (a : ℝ) : ℝ :=
  ∫ v in Ioi (0 : ℝ), (2 * a * v) * v ^ k * Real.exp (-a * v ^ 2)

private lemma tendsto_pow_mul_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (n : ℕ) :
    Tendsto (fun v : ℝ => v ^ n * Real.exp (-a * v ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ => t ^ n * Real.exp (-t)) atTop (𝓝 0) := by
    simpa [Real.exp_neg, div_eq_mul_inv] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
  have hscale : Tendsto (fun v : ℝ => a * v ^ 2) atTop atTop :=
    Filter.Tendsto.const_mul_atTop ha (Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hcomp : Tendsto (fun v : ℝ => (a * v ^ 2) ^ n * Real.exp (-(a * v ^ 2))) atTop (𝓝 0) :=
    h1.comp hscale
  have hbound : Tendsto (fun v : ℝ => (1 / a ^ n) * ((a * v ^ 2) ^ n * Real.exp (-(a * v ^ 2))))
      atTop (𝓝 0) := by
    simpa using hcomp.const_mul (1 / a ^ n)
  refine squeeze_zero' ?_ ?_ hbound
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
    positivity
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with v hv
    have ha_ne : a ^ n ≠ 0 := pow_ne_zero n ha.ne'
    have hpow : v ^ n ≤ (v ^ 2) ^ n := by
      apply pow_le_pow_left₀ (by linarith)
      nlinarith
    have hsimp : (1 / a ^ n) * ((a * v ^ 2) ^ n * Real.exp (-(a * v ^ 2))) =
        (v ^ 2) ^ n * Real.exp (-a * v ^ 2) := by
      rw [mul_pow]
      have : -(a * v ^ 2) = -a * v ^ 2 := by ring
      rw [this]
      field_simp
    rw [hsimp]
    exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

/-- Zeroth exponential moment: `∫₀^∞ e^{-u} du = 1` (normalization). -/
theorem expMoment_zero : expMoment 0 = 1 := by
  unfold expMoment
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -Real.exp (-x)) (u ^ 0 * Real.exp (-u)) u := by
    intro u _
    have h := (hasDerivAt_neg u).exp.neg
    convert h using 1
    ring
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-x)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_neg_atTop_nhds_zero).neg
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ 0 * Real.exp (-u) := fun u _ => by positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simpa using hint

/-- First exponential moment: `∫₀^∞ u e^{-u} du = 1`. -/
theorem expMoment_one : expMoment 1 = 1 := by
  unfold expMoment
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(x + 1) * Real.exp (-x)) (u ^ 1 * Real.exp (-u)) u := by
    intro u _
    have h1 : HasDerivAt (fun x : ℝ => -(x + 1)) (-1) u := by
      exact ((hasDerivAt_id u).add_const (1 : ℝ)).neg
    have h2 : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      convert (hasDerivAt_neg u).exp using 1
      ring
    convert h1.mul h2 using 1
    ring
  have hlim : Tendsto (fun x : ℝ => -(x + 1) * Real.exp (-x)) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have ht0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hsum : Tendsto (fun x : ℝ => -(x * Real.exp (-x) + Real.exp (-x))) atTop (𝓝 0) := by
      simpa using (ht1.add ht0).neg
    refine hsum.congr (fun x => by ring)
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ 1 * Real.exp (-u) := fun u hu => by
    have : 0 < u := hu; positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simpa using hint

/-- Second exponential moment: `∫₀^∞ u² e^{-u} du = 2`. -/
theorem expMoment_two : expMoment 2 = 2 := by
  unfold expMoment
  have hderiv : ∀ u ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(x ^ 2 + 2 * x + 2) * Real.exp (-x))
        (u ^ 2 * Real.exp (-u)) u := by
    intro u _
    have hpoly : HasDerivAt (fun x : ℝ => -(x ^ 2 + 2 * x + 2)) (-(2 * u + 2)) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        convert hasDerivAt_pow 2 u using 1
        ring
      have hlin : HasDerivAt (fun x : ℝ => 2 * x) 2 u := by
        simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
      exact ((hsq.add hlin).add_const (2 : ℝ)).neg
    have hexp : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
      convert (hasDerivAt_neg u).exp using 1
      ring
    convert hpoly.mul hexp using 1
    ring
  have hlim : Tendsto (fun x : ℝ => -(x ^ 2 + 2 * x + 2) * Real.exp (-x)) atTop (𝓝 0) := by
    have ht2 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have ht1 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
    have ht0 : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have hsum : Tendsto (fun x : ℝ =>
        -(x ^ 2 * Real.exp (-x) + 2 * (x * Real.exp (-x)) + 2 * Real.exp (-x))) atTop (𝓝 0) := by
      simpa using ((ht2.add (ht1.const_mul 2)).add (ht0.const_mul 2)).neg
    refine hsum.congr (fun x => by ring)
  have hnonneg : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ u ^ 2 * Real.exp (-u) := fun u _ => by positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simpa using hint

/-- **Exponential fourth-to-second kinetic-energy moment identity**:
`∫₀^∞ u² e^{-u} du = 2 (∫₀^∞ u e^{-u} du)²`. -/
theorem expMoment_ratio_two : expMoment 2 = 2 * (expMoment 1) ^ 2 := by
  rw [expMoment_two, expMoment_one]
  norm_num

/-- Normalization of the cylindrical 2D Maxwellian perpendicular speed distribution:
`∫₀^∞ (2 a v) e^{-a v²} dv = 1` for `a > 0`. -/
theorem biMaxwellPerpMoment_zero {a : ℝ} (ha : 0 < a) :
    biMaxwellPerpMoment 0 a = 1 := by
  unfold biMaxwellPerpMoment
  have hderiv : ∀ v ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -Real.exp (-a * x ^ 2))
        ((2 * a * v) * v ^ 0 * Real.exp (-a * v ^ 2)) v := by
    intro v _
    have harg : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-a * (2 * v)) v := by
      convert (hasDerivAt_pow 2 v).const_mul (-a) using 1
      ring
    convert harg.exp.neg using 1
    ring
  have hlim : Tendsto (fun x : ℝ => -Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have h0 := tendsto_pow_mul_exp_neg_mul_sq ha 0
    simpa using h0.neg
  have hnonneg : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ (2 * a * v) * v ^ 0 * Real.exp (-a * v ^ 2) :=
    fun v hv => by have : 0 < v := hv; positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simpa using hint

/-- Second perpendicular velocity moment of a bi-Maxwellian distribution:
`⟨v_perp²⟩ = ∫₀^∞ (2 a v) v² e^{-a v²} dv = 1 / a` (equals `2 T_perp / m` for
`a = m / (2 T_perp)`). -/
theorem biMaxwellPerpMoment_two {a : ℝ} (ha : 0 < a) :
    biMaxwellPerpMoment 2 a = 1 / a := by
  unfold biMaxwellPerpMoment
  have ha_ne : a ≠ 0 := ha.ne'
  have hderiv : ∀ v ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(x ^ 2 + 1 / a) * Real.exp (-a * x ^ 2))
        ((2 * a * v) * v ^ 2 * Real.exp (-a * v ^ 2)) v := by
    intro v _
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * v) v := by
      convert hasDerivAt_pow 2 v using 1
      ring
    have hpoly : HasDerivAt (fun x : ℝ => -(x ^ 2 + 1 / a)) (-(2 * v)) v :=
      (hsq.add_const (1 / a)).neg
    have harg : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-a * (2 * v)) v := by
      convert (hasDerivAt_pow 2 v).const_mul (-a) using 1
      ring
    convert hpoly.mul harg.exp using 1
    field_simp
    ring
  have hlim : Tendsto (fun x : ℝ => -(x ^ 2 + 1 / a) * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have ht2 := tendsto_pow_mul_exp_neg_mul_sq ha 2
    have ht0 := tendsto_pow_mul_exp_neg_mul_sq ha 0
    have hsum : Tendsto (fun x : ℝ =>
        -(x ^ 2 * Real.exp (-a * x ^ 2) + (1 / a) * (x ^ 0 * Real.exp (-a * x ^ 2))))
        atTop (𝓝 0) := by
      simpa using (ht2.add (ht0.const_mul (1 / a))).neg
    refine hsum.congr (fun x => by ring)
  have hnonneg : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ (2 * a * v) * v ^ 2 * Real.exp (-a * v ^ 2) :=
    fun v hv => by have : 0 < v := hv; positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simpa using hint

/-- Fourth perpendicular velocity moment of a bi-Maxwellian distribution:
`⟨v_perp⁴⟩ = ∫₀^∞ (2 a v) v⁴ e^{-a v²} dv = 2 / a²`. -/
theorem biMaxwellPerpMoment_four {a : ℝ} (ha : 0 < a) :
    biMaxwellPerpMoment 4 a = 2 / a ^ 2 := by
  unfold biMaxwellPerpMoment
  have ha_ne : a ≠ 0 := ha.ne'
  have hderiv : ∀ v ∈ Ici (0 : ℝ),
      HasDerivAt (fun x => -(x ^ 4 + (2 / a) * x ^ 2 + 2 / a ^ 2) * Real.exp (-a * x ^ 2))
        ((2 * a * v) * v ^ 4 * Real.exp (-a * v ^ 2)) v := by
    intro v _
    have h4 : HasDerivAt (fun x : ℝ => x ^ 4) (4 * v ^ 3) v := by
      simpa using hasDerivAt_pow 4 v
    have h2 : HasDerivAt (fun x : ℝ => (2 / a) * x ^ 2) ((2 / a) * (2 * v)) v := by
      convert (hasDerivAt_pow 2 v).const_mul (2 / a) using 1
      ring
    have hpoly : HasDerivAt (fun x : ℝ => -(x ^ 4 + (2 / a) * x ^ 2 + 2 / a ^ 2))
        (-(4 * v ^ 3 + (2 / a) * (2 * v))) v :=
      ((h4.add h2).add_const (2 / a ^ 2)).neg
    have harg : HasDerivAt (fun x : ℝ => -a * x ^ 2) (-a * (2 * v)) v := by
      convert (hasDerivAt_pow 2 v).const_mul (-a) using 1
      ring
    convert hpoly.mul harg.exp using 1
    field_simp
    ring
  have hlim : Tendsto (fun x : ℝ =>
      -(x ^ 4 + (2 / a) * x ^ 2 + 2 / a ^ 2) * Real.exp (-a * x ^ 2)) atTop (𝓝 0) := by
    have ht4 := tendsto_pow_mul_exp_neg_mul_sq ha 4
    have ht2 := tendsto_pow_mul_exp_neg_mul_sq ha 2
    have ht0 := tendsto_pow_mul_exp_neg_mul_sq ha 0
    have hsum : Tendsto (fun x : ℝ =>
        -(x ^ 4 * Real.exp (-a * x ^ 2) + (2 / a) * (x ^ 2 * Real.exp (-a * x ^ 2)) +
          (2 / a ^ 2) * (x ^ 0 * Real.exp (-a * x ^ 2)))) atTop (𝓝 0) := by
      simpa using ((ht4.add (ht2.const_mul (2 / a))).add (ht0.const_mul (2 / a ^ 2))).neg
    refine hsum.congr (fun x => by ring)
  have hnonneg : ∀ v ∈ Ioi (0 : ℝ), 0 ≤ (2 * a * v) * v ^ 4 * Real.exp (-a * v ^ 2) :=
    fun v hv => by have : 0 < v := hv; positivity
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simpa using hint

/-- **Bi-Maxwellian fourth-to-second perpendicular moment ratio**:
`⟨v_perp⁴⟩ / ⟨v_perp²⟩² = 2` for every `a = m / (2 T_perp) > 0`.
This exact factor of `2` produces the kinetic mirror susceptibility coefficient
`2 (1 - T_perp / T_par)` in Vedenov and Sagdeev (1958). -/
theorem biMaxwell_fourth_to_second_moment_ratio {a : ℝ} (ha : 0 < a) :
    biMaxwellPerpMoment 4 a / (biMaxwellPerpMoment 2 a) ^ 2 = 2 := by
  rw [biMaxwellPerpMoment_four ha, biMaxwellPerpMoment_two ha]
  have ha_ne : a ≠ 0 := ha.ne'
  field_simp

/-- **Kinetic mirror pressure response from bi-Maxwellian velocity moments**:
In a quasi-static magnetic perturbation `δB_par`, conservation of magnetic moment `μ` and energy
yields the linearized bi-Maxwellian perpendicular pressure response
`δP_perp / (δB_par / B₀) = (n m² / 4) (1 / T_perp - 1 / T_par) ⟨v_perp⁴⟩`.
Evaluating `⟨v_perp⁴⟩ = biMaxwellPerpMoment 4 (m / (2 T_perp))` and adding the magnetic pressure
response `B₀² / (4π)` yields the exact Vedenov–Sagdeev marginal-stability parameter
`Λ = 1 + β_perp (1 - T_perp / T_par)`. -/
theorem kinetic_mirror_pressure_response {B₀ n m T_par T_perp : ℝ}
    (hB : 0 < B₀) (hm : 0 < m) (hTpar : 0 < T_par) (hTperp : 0 < T_perp) :
    B₀ ^ 2 / (4 * Real.pi) +
      (n * m ^ 2 / 4) * (1 / T_perp - 1 / T_par) * biMaxwellPerpMoment 4 (m / (2 * T_perp)) =
    (B₀ ^ 2 / (4 * Real.pi)) * (1 + betaPerp B₀ (n * T_perp) * (1 - T_perp / T_par)) := by
  have ha : 0 < m / (2 * T_perp) := by positivity
  rw [biMaxwellPerpMoment_four ha]
  unfold betaPerp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBne : B₀ ≠ 0 := hB.ne'
  have hmne : m ≠ 0 := hm.ne'
  have hTpar_ne : T_par ≠ 0 := hTpar.ne'
  have hTperp_ne : T_perp ≠ 0 := hTperp.ne'
  field_simp
  ring

/-! ## Section 4: Vedenov–Sagdeev (1958) Kinetic Mirror Instability Criterion -/

/-- The Vedenov–Sagdeev (1958) kinetic mirror marginal-stability parameter in beta coordinates:
`Λ(β_par, β_perp) = 1 + β_perp (1 - β_perp / β_par)`. -/
noncomputable def mirrorLambda (β_par β_perp : ℝ) : ℝ :=
  1 + β_perp * (1 - β_perp / β_par)

/-- The Vedenov–Sagdeev (1958) kinetic mirror marginal-stability parameter in pressure coordinates:
`Λ = 1 + (8π P_perp / B₀²) (1 - P_perp / P_par)`. -/
noncomputable def mirrorLambdaOfPressures (B₀ P_par P_perp : ℝ) : ℝ :=
  1 + betaPerp B₀ P_perp * (1 - P_perp / P_par)

/-- Oblique low-frequency mirror-mode dispersion parameter including magnetic field-line bending:
`Λ_obl = Λ + (k_par / k_perp)² (1 + (β_perp - β_par) / 2)`. -/
noncomputable def mirrorLambdaOblique (β_par β_perp k_par k_perp : ℝ) : ℝ :=
  mirrorLambda β_par β_perp + (k_par / k_perp) ^ 2 * (1 + (β_perp - β_par) / 2)

/-- Agreement between the pressure-coordinate and beta-coordinate mirror parameters. -/
theorem mirrorLambdaOfPressures_eq {B₀ P_par P_perp : ℝ} (hB : 0 < B₀) (hP : P_par ≠ 0) :
    mirrorLambdaOfPressures B₀ P_par P_perp =
      mirrorLambda (betaPar B₀ P_par) (betaPerp B₀ P_perp) := by
  unfold mirrorLambdaOfPressures mirrorLambda
  rw [beta_ratio_eq_pressure_ratio hB hP]

/-- **Vedenov–Sagdeev (1958) kinetic mirror instability criterion (beta form)**:
`Λ < 0 ↔ β_perp (β_perp / β_par - 1) > 1`. -/
theorem mirror_instability_iff_beta {β_par β_perp : ℝ} :
    mirrorLambda β_par β_perp < 0 ↔ β_perp * (β_perp / β_par - 1) > 1 := by
  unfold mirrorLambda
  constructor <;> intro h <;> linarith

/-- **Vedenov–Sagdeev (1958) kinetic mirror instability criterion (pressure form)**:
for `B₀ > 0`, `P_par > 0`, `Λ < 0 ↔ P_perp² / P_par - P_perp > B₀² / (8π)`. -/
theorem mirror_instability_iff_pressure {B₀ P_par P_perp : ℝ}
    (hB : 0 < B₀) (hPpar : 0 < P_par) :
    mirrorLambdaOfPressures B₀ P_par P_perp < 0 ↔
      P_perp ^ 2 / P_par - P_perp > B₀ ^ 2 / (8 * Real.pi) := by
  unfold mirrorLambdaOfPressures betaPerp
  have hPB : 0 < B₀ ^ 2 / (8 * Real.pi) := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBne : B₀ ≠ 0 := hB.ne'
  have hPne : P_par ≠ 0 := hPpar.ne'
  have hid : 1 + 8 * Real.pi * P_perp / B₀ ^ 2 * (1 - P_perp / P_par) =
      (B₀ ^ 2 / (8 * Real.pi) - (P_perp ^ 2 / P_par - P_perp)) / (B₀ ^ 2 / (8 * Real.pi)) := by
    field_simp
    ring
  rw [hid, div_lt_iff₀ hPB, zero_mul]
  constructor <;> intro h <;> linarith

/-- **Vedenov–Sagdeev (1958) kinetic mirror instability criterion (temperature form)**:
for `P_par = n T_par`, `P_perp = n T_perp` with `n > 0`,
`Λ < 0 ↔ β_perp (T_perp / T_par - 1) > 1`. -/
theorem mirror_instability_iff_temp {B₀ n T_par T_perp : ℝ} (hn : 0 < n) :
    mirrorLambdaOfPressures B₀ (n * T_par) (n * T_perp) < 0 ↔
      betaPerp B₀ (n * T_perp) * (T_perp / T_par - 1) > 1 := by
  unfold mirrorLambdaOfPressures
  rw [(pressure_ratio_eq_temp_ratio hn).1]
  constructor <;> intro h <;> linarith

/-- **Necessity of `T_perp > T_par` for mirror instability**:
if `β_perp ≤ β_par` (i.e. `T_perp ≤ T_par`), then `Λ ≥ 1 > 0` (mirror-stable);
consequently, mirror instability strictly requires `β_perp > β_par`. -/
theorem mirror_requires_perp_gt_par {β_par β_perp : ℝ} (hpar : 0 < β_par) (hperp : 0 < β_perp) :
    (β_perp ≤ β_par → 1 ≤ mirrorLambda β_par β_perp) ∧
    (mirrorLambda β_par β_perp < 0 → β_par < β_perp) := by
  have h1 : β_perp ≤ β_par → 1 ≤ mirrorLambda β_par β_perp := by
    intro hle
    unfold mirrorLambda
    have hrat : β_perp / β_par ≤ 1 := (div_le_one hpar).mpr hle
    have hnn : 0 ≤ β_perp * (1 - β_perp / β_par) := mul_nonneg hperp.le (by linarith)
    linarith
  refine ⟨h1, ?_⟩
  intro hlt
  by_contra hnot
  push Not at hnot
  linarith [h1 hnot]

/-- **Monotonicity in temperature ratio `R = T_perp / T_par`**: at fixed `β_perp > 0`,
increasing `R` strictly decreases `Λ = 1 + β_perp (1 - R)`. -/
theorem mirrorLambda_strictAnti_in_ratio {β_perp R₁ R₂ : ℝ} (hβ : 0 < β_perp) (hR : R₁ < R₂) :
    1 + β_perp * (1 - R₂) < 1 + β_perp * (1 - R₁) := by
  nlinarith

/-- **Monotonicity in perpendicular beta `β_perp`**: at fixed anisotropy ratio `R > 1`,
increasing `β_perp` strictly decreases `Λ = 1 + β_perp (1 - R)`. -/
theorem mirrorLambda_strictAnti_in_betaPerp {β₁ β₂ R : ℝ} (hR : 1 < R) (hβ : β₁ < β₂) :
    1 + β₂ * (1 - R) < 1 + β₁ * (1 - R) := by
  nlinarith

/-- **Oblique mirror-mode propagation angle threshold**:
when `β_perp > β_par`, magnetic field-line bending `(k_par / k_perp)² (1 + (β_perp - β_par)/2)`
is stabilizing (`Λ_obl ≥ Λ`), so oblique instability requires `Λ < 0`; and oblique modes are
unstable if and only if `(k_par / k_perp)² < (-Λ) / (1 + (β_perp - β_par) / 2)`. -/
theorem mirror_oblique_instability_iff {β_par β_perp k_par k_perp : ℝ}
    (hgt : β_par < β_perp) :
    mirrorLambda β_par β_perp ≤ mirrorLambdaOblique β_par β_perp k_par k_perp ∧
    (mirrorLambdaOblique β_par β_perp k_par k_perp < 0 ↔
      (k_par / k_perp) ^ 2 < (-mirrorLambda β_par β_perp) / (1 + (β_perp - β_par) / 2)) := by
  have htens : 0 < 1 + (β_perp - β_par) / 2 := by linarith
  unfold mirrorLambdaOblique
  constructor
  · have hnn : 0 ≤ (k_par / k_perp) ^ 2 * (1 + (β_perp - β_par) / 2) :=
      mul_nonneg (sq_nonneg _) htens.le
    linarith
  · rw [lt_div_iff₀ htens]
    constructor <;> intro h <;> linarith

/-! ## Section 5: Exact Kinetic vs. CGL Double-Adiabatic Discrepancy (Factor of 6) -/

/-- The naive Chew–Goldberger–Low (CGL) double-adiabatic slow-mode mirror parameter in beta form:
`Λ_CGL(β_par, β_perp) = 1 + β_perp (1 - β_perp / (6 β_par))`. -/
noncomputable def cglMirrorLambda (β_par β_perp : ℝ) : ℝ :=
  1 + β_perp * (1 - β_perp / (6 * β_par))

/-- The CGL double-adiabatic mirror parameter in pressure coordinates:
`Λ_CGL = 1 + (8π P_perp / B₀²) (1 - P_perp / (6 P_par))`. -/
noncomputable def cglMirrorLambdaOfPressures (B₀ P_par P_perp : ℝ) : ℝ :=
  1 + betaPerp B₀ P_perp * (1 - P_perp / (6 * P_par))

theorem cglMirrorLambdaOfPressures_eq {B₀ P_par P_perp : ℝ} (hB : 0 < B₀) (hP : P_par ≠ 0) :
    cglMirrorLambdaOfPressures B₀ P_par P_perp =
      cglMirrorLambda (betaPar B₀ P_par) (betaPerp B₀ P_perp) := by
  unfold cglMirrorLambdaOfPressures cglMirrorLambda
  have h := beta_ratio_eq_pressure_ratio (B₀ := B₀) (P_par := P_par) (P_perp := P_perp) hB hP
  have h6 : betaPerp B₀ P_perp / (6 * betaPar B₀ P_par) = P_perp / (6 * P_par) := by
    rw [div_mul_eq_div_div_swap, h, div_mul_eq_div_div_swap]
  rw [h6]

/-- **First-principles derivation of the CGL mirror parameter (factor of 1/6)**:
From the linearized double-adiabatic laws `δP_perp/P_perp = δρ/ρ + δB/B₀` and
`δP_par/P_par = 3 δρ/ρ - 2 δB/B₀`, together with quasi-static parallel force balance
`δP_par + (P_perp - P_par) δB/B₀ = 0`, the total linearized perpendicular pressure perturbation
is `(B₀² / (4π)) Λ_CGL (δB / B₀)` with `Λ_CGL = 1 + β_perp (1 - P_perp / (6 P_par))`. -/
theorem cgl_mirror_from_double_adiabatic {B₀ P_par P_perp δρ δP_par δP_perp δB : ℝ}
    (hB : 0 < B₀) (hPpar : 0 < P_par)
    (hCGL_perp : δP_perp = δρ + δB)
    (hCGL_par : δP_par = 3 * δρ - 2 * δB)
    (hpar_bal : P_par * δP_par + (P_perp - P_par) * δB = 0) :
    P_perp * δP_perp + (B₀ ^ 2 / (4 * Real.pi)) * δB =
      (B₀ ^ 2 / (4 * Real.pi)) * cglMirrorLambdaOfPressures B₀ P_par P_perp * δB := by
  have hPne : P_par ≠ 0 := hPpar.ne'
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBne : B₀ ≠ 0 := hB.ne'
  have hδρ : δρ = (1 - P_perp / (3 * P_par)) * δB := by
    have h1 : 3 * P_par * δρ = (3 * P_par - P_perp) * δB := by
      linarith [show P_par * (3 * δρ - 2 * δB) + (P_perp - P_par) * δB = 0 by
        rwa [← hCGL_par]]
    field_simp
    linarith
  rw [hCGL_perp, hδρ]
  unfold cglMirrorLambdaOfPressures betaPerp
  field_simp
  ring

/-- **CGL mirror instability criterion (pressure form)**:
`Λ_CGL < 0 ↔ P_perp² / (6 P_par) - P_perp > B₀² / (8π)`. -/
theorem cgl_mirror_instability_iff_pressure {B₀ P_par P_perp : ℝ}
    (hB : 0 < B₀) (hPpar : 0 < P_par) :
    cglMirrorLambdaOfPressures B₀ P_par P_perp < 0 ↔
      P_perp ^ 2 / (6 * P_par) - P_perp > B₀ ^ 2 / (8 * Real.pi) := by
  unfold cglMirrorLambdaOfPressures betaPerp
  have hPB : 0 < B₀ ^ 2 / (8 * Real.pi) := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hBne : B₀ ≠ 0 := hB.ne'
  have hPne : P_par ≠ 0 := hPpar.ne'
  have hid : 1 + 8 * Real.pi * P_perp / B₀ ^ 2 * (1 - P_perp / (6 * P_par)) =
      (B₀ ^ 2 / (8 * Real.pi) - (P_perp ^ 2 / (6 * P_par) - P_perp)) /
        (B₀ ^ 2 / (8 * Real.pi)) := by
    field_simp
    ring
  rw [hid, div_lt_iff₀ hPB, zero_mul]
  constructor <;> intro h <;> linarith

/-- **Exact kinetic vs. CGL discrepancy identity**:
`Λ_CGL - Λ_kin = (5 / 6) β_perp (β_perp / β_par) > 0`, so `Λ_kin < Λ_CGL` strictly for every
positive-pressure magnetized plasma. -/
theorem cgl_minus_kinetic_mirrorLambda {β_par β_perp : ℝ} (hpar : 0 < β_par) (hperp : 0 < β_perp) :
    cglMirrorLambda β_par β_perp - mirrorLambda β_par β_perp =
      (5 / 6 : ℝ) * β_perp * (β_perp / β_par) ∧
    mirrorLambda β_par β_perp < cglMirrorLambda β_par β_perp := by
  unfold cglMirrorLambda mirrorLambda
  have hpar_ne : β_par ≠ 0 := hpar.ne'
  have hdiff : 1 + β_perp * (1 - β_perp / (6 * β_par)) - (1 + β_perp * (1 - β_perp / β_par)) =
      (5 / 6 : ℝ) * β_perp * (β_perp / β_par) := by
    field_simp
    ring
  refine ⟨hdiff, ?_⟩
  have hpos : 0 < (5 / 6 : ℝ) * β_perp * (β_perp / β_par) := by positivity
  linarith

/-- CGL instability strictly implies kinetic mirror instability (`Λ_CGL < 0 → Λ_kin < 0`). -/
theorem cgl_unstable_implies_kinetic_unstable {β_par β_perp : ℝ}
    (hpar : 0 < β_par) (hperp : 0 < β_perp)
    (hcgl : cglMirrorLambda β_par β_perp < 0) :
    mirrorLambda β_par β_perp < 0 :=
  lt_trans (cgl_minus_kinetic_mirrorLambda hpar hperp).2 hcgl

/-- **Exact characterization of the CGL–kinetic discrepancy band**:
a plasma is CGL-stable (`Λ_CGL ≥ 0`) yet kinetically mirror-unstable (`Λ_kin < 0`) if and only if
`1 + 1 / β_perp < β_perp / β_par ≤ 6 (1 + 1 / β_perp)`. -/
theorem cgl_stable_yet_kinetic_unstable_iff {β_par β_perp : ℝ}
    (hpar : 0 < β_par) (hperp : 0 < β_perp) :
    (0 ≤ cglMirrorLambda β_par β_perp ∧ mirrorLambda β_par β_perp < 0) ↔
      (1 + 1 / β_perp < β_perp / β_par ∧ β_perp / β_par ≤ 6 * (1 + 1 / β_perp)) := by
  unfold cglMirrorLambda mirrorLambda
  have hperp_ne : β_perp ≠ 0 := hperp.ne'
  have hpar_ne : β_par ≠ 0 := hpar.ne'
  have h1 : 1 + β_perp * (1 - β_perp / β_par) < 0 ↔ 1 + 1 / β_perp < β_perp / β_par := by
    have heq : 1 + β_perp * (1 - β_perp / β_par) =
        β_perp * (1 + 1 / β_perp - β_perp / β_par) := by field_simp; ring
    rw [heq, mul_neg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
    · intro h; left; exact ⟨hperp, by linarith⟩
  have h2 : 0 ≤ 1 + β_perp * (1 - β_perp / (6 * β_par)) ↔
      β_perp / β_par ≤ 6 * (1 + 1 / β_perp) := by
    have heq : 1 + β_perp * (1 - β_perp / (6 * β_par)) =
        (β_perp / 6) * (6 * (1 + 1 / β_perp) - β_perp / β_par) := by field_simp; ring
    rw [heq, mul_nonneg_iff]
    have hpos : 0 < β_perp / 6 := by positivity
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
    · intro h; left; exact ⟨hpos.le, by linarith⟩
  rw [h1, h2]
  tauto

/-- **Factor-of-6 failure of CGL fluid theory**:
for any anisotropy ratio `R = β_perp / β_par ∈ (1, 6]`, CGL predicts strict stability
(`Λ_CGL > 0`) for ALL `β_perp > 0`, whereas kinetic theory predicts mirror instability
(`Λ_kin < 0`) whenever `β_perp > 1 / (R - 1)`. -/
theorem cgl_stable_for_ratio_le_six_kinetic_unstable {β_par β_perp : ℝ}
    (hperp : 0 < β_perp)
    (hgt : 1 < β_perp / β_par) (hle6 : β_perp / β_par ≤ 6) :
    0 < cglMirrorLambda β_par β_perp ∧
    (1 / (β_perp / β_par - 1) < β_perp → mirrorLambda β_par β_perp < 0) := by
  constructor
  · unfold cglMirrorLambda
    have hdiv : β_perp / (6 * β_par) ≤ 1 := by
      have : β_perp / (6 * β_par) = (β_perp / β_par) / 6 := by ring
      rw [this]
      linarith
    have hnn : 0 ≤ β_perp * (1 - β_perp / (6 * β_par)) := mul_nonneg hperp.le (by linarith)
    linarith
  · intro hβ
    rw [mirror_instability_iff_beta]
    have hpos : 0 < β_perp / β_par - 1 := by linarith
    have hmul := (div_lt_iff₀ hpos).mp hβ
    linarith

/-! ## Section 6: Low-Frequency `(β_par, β_perp)` Stability Diagram & High-`β` Isotropization -/

/-- Firehose instability predicate in `(β_par, β_perp)` space: `β_par - β_perp > 2`. -/
def IsFirehoseUnstable (β_par β_perp : ℝ) : Prop :=
  β_par - β_perp > 2

/-- Kinetic mirror instability predicate in `(β_par, β_perp)` space: `Λ(β_par, β_perp) < 0`. -/
def IsMirrorUnstable (β_par β_perp : ℝ) : Prop :=
  mirrorLambda β_par β_perp < 0

/-- Low-frequency electromagnetic stability (stable to both firehose and kinetic mirror modes). -/
def IsLowFreqStable (β_par β_perp : ℝ) : Prop :=
  ¬ IsFirehoseUnstable β_par β_perp ∧ ¬ IsMirrorUnstable β_par β_perp

/-- **Disjointness of firehose and mirror regions**:
firehose instability forces `β_perp < β_par` while mirror instability forces `β_par < β_perp`.
Thus the two unstable regions are disjoint and strictly separated by the isotropic diagonal
`β_perp = β_par`. -/
theorem firehose_mirror_disjoint {β_par β_perp : ℝ} (hpar : 0 < β_par) (hperp : 0 < β_perp) :
    (IsFirehoseUnstable β_par β_perp → β_perp < β_par) ∧
    (IsMirrorUnstable β_par β_perp → β_par < β_perp) ∧
    ¬ (IsFirehoseUnstable β_par β_perp ∧ IsMirrorUnstable β_par β_perp) := by
  have hf : IsFirehoseUnstable β_par β_perp → β_perp < β_par := by
    intro h; unfold IsFirehoseUnstable at h; linarith
  have hm : IsMirrorUnstable β_par β_perp → β_par < β_perp :=
    (mirror_requires_perp_gt_par hpar hperp).2
  refine ⟨hf, hm, ?_⟩
  rintro ⟨h1, h2⟩
  linarith [hf h1, hm h2]

/-- **Isotropic plasmas are low-frequency stable**: for every `β > 0`, the point `(β, β)` lies
strictly inside the stable region (`β - β = 0 ≤ 2` and `Λ(β, β) = 1 > 0`). -/
theorem isotropic_low_freq_stable {β : ℝ} (hβ : 0 < β) :
    IsLowFreqStable β β := by
  unfold IsLowFreqStable IsFirehoseUnstable IsMirrorUnstable mirrorLambda
  have hne : β ≠ 0 := hβ.ne'
  rw [div_self hne]
  constructor <;> linarith

/-- **Exact low-frequency stability wedge**:
for `β_par > 0` and `β_perp > 0`, a plasma is stable to both firehose and kinetic mirror modes
if and only if
`1 - 2 / β_par ≤ β_perp / β_par ≤ 1 + 1 / β_perp`. -/
theorem low_freq_stability_wedge_iff {β_par β_perp : ℝ} (hpar : 0 < β_par) (hperp : 0 < β_perp) :
    IsLowFreqStable β_par β_perp ↔
      (1 - 2 / β_par ≤ β_perp / β_par ∧ β_perp / β_par ≤ 1 + 1 / β_perp) := by
  unfold IsLowFreqStable IsFirehoseUnstable IsMirrorUnstable mirrorLambda
  push Not
  have hpar_ne : β_par ≠ 0 := hpar.ne'
  have hperp_ne : β_perp ≠ 0 := hperp.ne'
  have hfire : β_par - β_perp ≤ 2 ↔ 1 - 2 / β_par ≤ β_perp / β_par := by
    have : 1 - 2 / β_par = (β_par - 2) / β_par := by field_simp
    rw [this, div_le_div_iff_of_pos_right hpar]
    constructor <;> intro h <;> linarith
  have hmir : 0 ≤ 1 + β_perp * (1 - β_perp / β_par) ↔ β_perp / β_par ≤ 1 + 1 / β_perp := by
    have heq : 1 + β_perp * (1 - β_perp / β_par) =
        β_perp * (1 + 1 / β_perp - β_perp / β_par) := by field_simp; ring
    rw [heq, mul_nonneg_iff]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> linarith
    · intro h; left; exact ⟨hperp.le, by linarith⟩
  rw [hfire, hmir]

/-- **Sharp quadratic upper bound on anisotropy in terms of `β_par`**:
every low-frequency stable plasma satisfies
`β_perp / β_par ≤ (1 + √(1 + 4 / β_par)) / 2`. -/
theorem low_freq_stable_sharp_upper_bound {β_par β_perp : ℝ}
    (hpar : 0 < β_par)
    (hstab : IsLowFreqStable β_par β_perp) :
    β_perp / β_par ≤ (1 + Real.sqrt (1 + 4 / β_par)) / 2 := by
  have hmir : 0 ≤ mirrorLambda β_par β_perp := by
    have h := hstab.2
    unfold IsMirrorUnstable at h
    linarith
  unfold mirrorLambda at hmir
  have hpar_ne : β_par ≠ 0 := hpar.ne'
  set R : ℝ := β_perp / β_par
  have hβperp : β_perp = R * β_par := by
    simp only [R]; field_simp
  have hquad : (2 * R - 1) ^ 2 ≤ 1 + 4 / β_par := by
    have h1 : R * (R - 1) ≤ 1 / β_par := by
      have h2 : β_par * (R * (R - 1)) ≤ 1 := by
        have hid : 1 + β_perp * (1 - β_perp / β_par) = 1 - β_par * (R * (R - 1)) := by
          rw [hβperp]; field_simp; ring
        linarith
      exact (le_div_iff₀ hpar).mpr (by linarith)
    have h4 : 4 * (R * (R - 1)) ≤ 4 / β_par := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 4)
      convert this using 1
      ring
    nlinarith
  have hsqrt : 2 * R - 1 ≤ Real.sqrt (1 + 4 / β_par) := by
    calc 2 * R - 1 ≤ |2 * R - 1| := le_abs_self _
      _ = Real.sqrt ((2 * R - 1) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 + 4 / β_par) := Real.sqrt_le_sqrt hquad
  linarith

/-- **Explicit `β_par`-only stability envelope**:
every low-frequency stable plasma with `β_par > 0`, `β_perp > 0` satisfies
`1 - 2 / β_par ≤ β_perp / β_par ≤ 1 + 1 / β_par`, and in particular
`|β_perp / β_par - 1| ≤ 2 / β_par`. -/
theorem low_freq_stable_anisotropy_envelope {β_par β_perp : ℝ}
    (hpar : 0 < β_par) (hperp : 0 < β_perp)
    (hstab : IsLowFreqStable β_par β_perp) :
    (1 - 2 / β_par ≤ β_perp / β_par ∧ β_perp / β_par ≤ 1 + 1 / β_par) ∧
    |β_perp / β_par - 1| ≤ 2 / β_par := by
  obtain ⟨hlo, hhi⟩ := (low_freq_stability_wedge_iff hpar hperp).mp hstab
  have hhi_par : β_perp / β_par ≤ 1 + 1 / β_par := by
    by_cases hle : β_perp ≤ β_par
    · have h1 : β_perp / β_par ≤ 1 := (div_le_one hpar).mpr hle
      have h2 : 0 < 1 / β_par := by positivity
      linarith
    · push Not at hle
      have hinv : 1 / β_perp ≤ 1 / β_par := one_div_le_one_div_of_le hpar hle.le
      linarith
  refine ⟨⟨hlo, hhi_par⟩, ?_⟩
  rw [abs_le]
  have hpos : 0 < 1 / β_par := by positivity
  have h2 : 2 / β_par = 2 * (1 / β_par) := by ring
  constructor <;> linarith

/-- **High-`β` isotropization**: along any filter `l` where `β_par → +∞` and the plasma remains
low-frequency stable (neither firehose- nor mirror-unstable), the pressure/temperature ratio
`β_perp / β_par = T_perp / T_par` is forced to converge to `1`. -/
theorem high_beta_isotropization {ι : Type*} {l : Filter ι} {β_par β_perp : ι → ℝ}
    (hpar_pos : ∀ᶠ i in l, 0 < β_par i)
    (hperp_pos : ∀ᶠ i in l, 0 < β_perp i)
    (hstab : ∀ᶠ i in l, IsLowFreqStable (β_par i) (β_perp i))
    (hhigh : Tendsto β_par l atTop) :
    Tendsto (fun i => β_perp i / β_par i) l (𝓝 1) := by
  have hlo_lim : Tendsto (fun i => 1 - 2 / β_par i) l (𝓝 1) := by
    have hinv : Tendsto (fun i => (β_par i)⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hhigh
    have h2 : Tendsto (fun i => 2 * (β_par i)⁻¹) l (𝓝 0) := by
      simpa using hinv.const_mul (2 : ℝ)
    simpa [div_eq_mul_inv] using tendsto_const_nhds.sub h2
  have hhi_lim : Tendsto (fun i => 1 + 1 / β_par i) l (𝓝 1) := by
    have hinv : Tendsto (fun i => (β_par i)⁻¹) l (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hhigh
    simpa [one_div] using tendsto_const_nhds.add hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [hpar_pos, hperp_pos, hstab] with i hp hq hs
    exact (low_freq_stable_anisotropy_envelope hp hq hs).1.1
  · filter_upwards [hpar_pos, hperp_pos, hstab] with i hp hq hs
    exact (low_freq_stable_anisotropy_envelope hp hq hs).1.2

end SovietLean.VedenovSagdeev1958
