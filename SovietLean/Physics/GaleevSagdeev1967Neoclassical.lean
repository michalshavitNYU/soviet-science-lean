module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Galeev & Sagdeev (1967), Neoclassical Transport in Toroidal Magnetic Systems

Entry: `entries/physics/1967-galeev-sagdeev-neoclassical-transport/`.

This module formalizes the mathematical core of A. A. Galeev and R. Z. Sagdeev's foundational
1967 *ZhETF* paper founding the **neoclassical theory of transport** in axisymmetric toroidal
magnetic confinement systems (tokamaks and stellarators):

* Original Russian: А. А. Галеев, Р. З. Сагдеев, «Явления переноса в разреженной плазме в
  тороидальных магнитных ловушках», *Журнал экспериментальной и теоретической физики* (ЖЭТФ)
  **53**, вып. 1 (7), с. 348–359 (1967).
* English translation: A. A. Galeev and R. Z. Sagdeev, "Transport phenomena in a collisionless
  plasma in a toroidal magnetic system," *Soviet Physics JETP* **26** (1), 233–240 (1968).

## Mathematical results formalized

1. **Toroidal field geometry, adiabatic invariants, and trapped/passing dichotomy:**
   In an axisymmetric toroidal magnetic field `B(θ) = B₀ / (1 + ε cos θ)` with inverse aspect
   ratio `ε = r / R₀ ∈ (0, 1)`, the field attains its minimum `B_min = B₀ / (1 + ε)` at the
   outboard midplane `θ = 0` and its maximum `B_max = B₀ / (1 - ε)` at the inboard midplane
   `θ = π`, giving mirror ratio `B_max / B_min = (1 + ε) / (1 - ε)` (identical to the
   linearized large-aspect-ratio model `B_lin(θ) = B₀ (1 - ε cos θ)`). Conservation of kinetic
   energy `E = (1/2) m v²` and magnetic moment `μ = m v² (1 - λ²) / (2 B_min)` yields
   `v_∥²(θ) = v² [1 - (1 - λ²)(1 + ε) / (1 + ε cos θ)]`, producing a sharp dichotomy at
   `λ_c² = 2ε / (1 + ε)`:
   * **Passing** (`λ² > 2ε / (1 + ε)`): `v_∥²(θ) > 0` for all `θ ∈ ℝ`.
   * **Trapped** (`0 < λ² < 2ε / (1 + ε)`): unique bounce angle `θ_b ∈ (0, π)` solving
     `cos θ_b = 1 - ((1 + ε)/ε) λ²`, with `v_∥²(θ) > 0` for `|θ| < θ_b`, `v_∥²(±θ_b) = 0`, and
     `v_∥²(θ) < 0` for `θ_b < |θ| ≤ π`.

2. **Exact trapped-particle fraction:**
   For an isotropic velocity distribution (uniform in pitch-angle cosine `λ ∈ [-1, 1]`),
   `f_t(ε) = (1/2) ∫_{-λ_c}^{λ_c} 1 dλ = √(2ε / (1 + ε))`, strictly increasing on `(0, 1)`
   with `√ε < f_t(ε) < √(2ε)`, `f_t(ε) → 0` as `ε → 0⁺`, `f_t(ε) → 1` as `ε → 1⁻`, and
   `f_t(ε) / √(2ε) → 1` as `ε → 0⁺`.

3. **Canonical toroidal angular momentum and banana orbit width:**
   From conservation of `P_φ = m R v_∥ - (e/c) ψ(r)` with local poloidal flux relation
   `ψ(r) - ψ(r₀) = R₀ B_θ (r - r₀)`, safety factor `q = r₀ B₀ / (R₀ B_θ)`, cyclotron frequency
   `Ω₀ = e B₀ / (m c)`, and poloidal Larmor radius `ρ_θ = (q / ε) ρ_L`, a trapped orbit has
   radial half-width `ρ_θ |λ|` and full banana width `Δr_b = 2 ρ_θ |λ|`. The marginally trapped
   maximum banana width is `Δr_{b,max} = 2√2 q ρ_L / √(ε(1 + ε))`, which satisfies
   `Δr_{b,max} / (2√2 q ρ_L ε^{-1/2}) → 1` as `ε → 0⁺` and `Δr_{b,max} > 2 q ρ_L > ρ_L` for
   `q ≥ 1`, `0 < ε < 1`.

4. **Effective detrapping frequency and Galeev–Sagdeev banana diffusion:**
   Pitch-angle diffusion across the trapped cone yields effective detrapping frequency
   `ν_eff = ν / ε` and the Galeev–Sagdeev banana diffusion scaling
   `D_banana = f_t ν_eff (Δr_b)² = q² ε^{-3/2} ν ρ_L² = q² (R/r)^{3/2} D_cl`, exceeding
   Pfirsch–Schlüter diffusion `D_PS = q² D_cl` by `(R/r)^{3/2} > 1`. The unapproximated
   trapping-cone version gives `D_banana^{exact} = √2 (1 + ε)^{-1/2} q² ε^{-3/2} ν ρ_L²`,
   matching the `ε^{-3/2}` asymptotic as `ε → 0⁺`.

5. **The three neoclassical collisionality regimes (Banana, Plateau, Pfirsch–Schlüter):**
   With bounce frequency `ω_b = √ε v_T / (q R)`, transit frequency `ω_t = v_T / (q R)`, and
   collisionality `ν_* = ν_eff / ω_b = ν q R / (ε^{3/2} v_T)`, the banana diffusivity `D_B`,
   collision-independent plateau diffusivity `D_P = q v_T ρ_L² / R`, and Pfirsch–Schlüter
   diffusivity `D_PS = q² ν ρ_L²` match continuously at `ν₁ = ε^{3/2} v_T / (q R)` (`ν_* = 1`)
   and `ν₂ = v_T / (q R)` (`ν_* = ε^{-3/2}`), yielding a globally continuous, monotonically
   non-decreasing piecewise diffusivity curve `D_neo(ν)` on `[0, ∞)` with a flat plateau of
   width ratio `ν₂ / ν₁ = ε^{-3/2}`.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.GaleevSagdeev1967

/-! ## Section 1: Toroidal Magnetic Field Geometry and Trapped/Passing Dichotomy -/

/-- Exact axisymmetric `1/R` toroidal magnetic field `B(θ) = B₀ / (1 + ε cos θ)`. -/
noncomputable def toroidalB (B₀ ε θ : ℝ) : ℝ := B₀ / (1 + ε * Real.cos θ)

/-- Linearized large-aspect-ratio toroidal magnetic field `B_lin(θ) = B₀ (1 - ε cos θ)`. -/
noncomputable def linearToroidalB (B₀ ε θ : ℝ) : ℝ := B₀ * (1 - ε * Real.cos θ)

/-- Kinetic energy `E = (1/2) m v²`. -/
noncomputable def kineticEnergy (m v : ℝ) : ℝ := (1 / 2 : ℝ) * m * v ^ 2

/-- First adiabatic invariant (magnetic moment) `μ = m v² (1 - λ²) / (2 B_min)`. -/
noncomputable def magneticMoment (m v lam Bmin : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * v ^ 2 * (1 - lam ^ 2) / Bmin

/-- Parallel velocity squared along a field line in the exact `1/R` toroidal field:
`v_∥²(θ) = v² [1 - (1 - λ²) (1 + ε) / (1 + ε cos θ)]`. -/
noncomputable def vParSq (v lam ε θ : ℝ) : ℝ :=
  v ^ 2 * (1 - (1 - lam ^ 2) * (1 + ε) / (1 + ε * Real.cos θ))

/-- Squared critical trapping pitch-angle cosine `λ_c² = 2ε / (1 + ε)`. -/
noncomputable def trappingCosineSq (ε : ℝ) : ℝ := 2 * ε / (1 + ε)

/-- Critical trapping pitch-angle cosine `λ_c = √(2ε / (1 + ε))`. -/
noncomputable def trappingCosine (ε : ℝ) : ℝ := Real.sqrt (trappingCosineSq ε)

lemma one_add_eps_cos_pos {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    0 < 1 + ε * Real.cos θ := by
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  nlinarith

/-- The exact toroidal magnetic field is strictly positive for `B₀ > 0` and `ε ∈ (0, 1)`. -/
theorem toroidalB_pos {B₀ ε : ℝ} (hB₀ : 0 < B₀) (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    0 < toroidalB B₀ ε θ := by
  unfold toroidalB
  exact div_pos hB₀ (one_add_eps_cos_pos hε0 hε1 θ)

/-- **Field extrema**: `B(θ)` attains its minimum `B₀ / (1 + ε)` at the outboard midplane
`θ = 0` and its maximum `B₀ / (1 - ε)` at the inboard midplane `θ = π`. -/
theorem toroidalB_bounds {B₀ ε : ℝ} (hB₀ : 0 < B₀) (hε0 : 0 < ε) (hε1 : ε < 1) (θ : ℝ) :
    toroidalB B₀ ε 0 ≤ toroidalB B₀ ε θ ∧ toroidalB B₀ ε θ ≤ toroidalB B₀ ε Real.pi := by
  unfold toroidalB
  rw [Real.cos_zero, Real.cos_pi]
  have hden : 0 < 1 + ε * Real.cos θ := one_add_eps_cos_pos hε0 hε1 θ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hcos_ge : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  constructor
  · exact div_le_div_of_nonneg_left hB₀.le hden (by nlinarith)
  · exact div_le_div_of_nonneg_left hB₀.le (by linarith) (by nlinarith)

/-- **Exact mirror ratio and trapping threshold**: both the exact `1/R` toroidal field and the
linearized model `B₀ (1 - ε cos θ)` share the exact same mirror ratio `(1 + ε) / (1 - ε)` and
trapping parameter `1 - B_min / B_max = 2ε / (1 + ε)`. -/
theorem toroidal_mirror_ratio {B₀ ε : ℝ} (hB₀ : B₀ ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1) :
    toroidalB B₀ ε Real.pi / toroidalB B₀ ε 0 = (1 + ε) / (1 - ε) ∧
    1 - toroidalB B₀ ε 0 / toroidalB B₀ ε Real.pi = trappingCosineSq ε ∧
    linearToroidalB B₀ ε Real.pi / linearToroidalB B₀ ε 0 = (1 + ε) / (1 - ε) ∧
    1 - linearToroidalB B₀ ε 0 / linearToroidalB B₀ ε Real.pi = trappingCosineSq ε := by
  unfold toroidalB linearToroidalB trappingCosineSq
  rw [Real.cos_zero, Real.cos_pi]
  have h1 : 1 - ε ≠ 0 := by linarith
  have h2 : 1 + ε ≠ 0 := by linarith
  have h3 : 1 + ε * -1 = 1 - ε := by ring
  have h4 : 1 - ε * -1 = 1 + ε := by ring
  have h5 : 1 + ε * 1 = 1 + ε := by ring
  have h6 : 1 - ε * 1 = 1 - ε := by ring
  rw [h3, h4, h5, h6]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

/-- **Adiabatic invariant derivation of `v_∥²(θ)`**: conservation of kinetic energy
`E = (1/2) m v_∥² + μ B(θ)` and magnetic moment `μ = m v² (1 - λ²) / (2 B(0))` uniquely
determines `v_∥²(θ) = vParSq v lam ε θ`. -/
theorem vParSq_from_invariants {m v lam B₀ ε θ vPar : ℝ}
    (hm : m ≠ 0) (hB₀ : B₀ ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hE : (1 / 2 : ℝ) * m * vPar ^ 2 +
        magneticMoment m v lam (toroidalB B₀ ε 0) * toroidalB B₀ ε θ =
        kineticEnergy m v) :
    vPar ^ 2 = vParSq v lam ε θ := by
  unfold magneticMoment toroidalB kineticEnergy vParSq at *
  rw [Real.cos_zero] at hE
  have hden : 1 + ε * Real.cos θ ≠ 0 := (one_add_eps_cos_pos hε0 hε1 θ).ne'
  have h1 : 1 + ε ≠ 0 := by linarith
  have hE' : (1 / 2 : ℝ) * m * vPar ^ 2 =
      (1 / 2 : ℝ) * m * v ^ 2 * (1 - (1 - lam ^ 2) * (1 + ε) / (1 + ε * Real.cos θ)) := by
    have hsub : (1 / 2 : ℝ) * m * vPar ^ 2 =
        (1 / 2 : ℝ) * m * v ^ 2 -
        (1 / 2 : ℝ) * m * v ^ 2 * (1 - lam ^ 2) / (B₀ / (1 + ε * 1)) *
          (B₀ / (1 + ε * Real.cos θ)) := by
      linarith
    rw [hsub]
    field_simp
  have hm2 : (1 / 2 : ℝ) * m ≠ 0 := mul_ne_zero (by norm_num) hm
  exact mul_left_cancel₀ hm2 (by linarith)

/-- **Passing particles**: whenever `λ² > 2ε / (1 + ε)` (and `v ≠ 0`), `v_∥²(θ) > 0` for all
poloidal angles `θ ∈ ℝ`, so the particle circulates freely around the torus. -/
theorem passing_particle_vParSq_pos {v lam ε : ℝ} (hv : v ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hpass : trappingCosineSq ε < lam ^ 2) (θ : ℝ) :
    0 < vParSq v lam ε θ := by
  unfold vParSq trappingCosineSq at *
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have hden : 0 < 1 + ε * Real.cos θ := one_add_eps_cos_pos hε0 hε1 θ
  have h1 : 0 < 1 + ε := by linarith
  have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hlam : 2 * ε < lam ^ 2 * (1 + ε) := (div_lt_iff₀ h1).mp hpass
  have hfactor : 0 < 1 - (1 - lam ^ 2) * (1 + ε) / (1 + ε * Real.cos θ) := by
    rw [sub_pos, div_lt_one hden]
    nlinarith
  exact mul_pos hv2 hfactor

/-- **Trapping criterion**: a particle encounters a turning point (`∃ θ, v_∥²(θ) < 0`,
equivalently `v_∥²(π) < 0`) if and only if `λ² < 2ε / (1 + ε)`. -/
theorem trapped_iff_inboard_neg {v lam ε : ℝ} (hv : v ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (∃ θ : ℝ, vParSq v lam ε θ < 0) ↔ lam ^ 2 < trappingCosineSq ε := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have h1p : 0 < 1 + ε := by linarith
  have h1m : 0 < 1 - ε := by linarith
  constructor
  · rintro ⟨θ, hθ⟩
    unfold vParSq at hθ
    unfold trappingCosineSq
    have hfac : 1 - (1 - lam ^ 2) * (1 + ε) / (1 + ε * Real.cos θ) < 0 :=
      (mul_neg_iff.mp hθ).resolve_right (fun h => not_lt_of_ge hv2.le h.1) |>.2
    have hden : 0 < 1 + ε * Real.cos θ := one_add_eps_cos_pos hε0 hε1 θ
    have hgt : 1 + ε * Real.cos θ < (1 - lam ^ 2) * (1 + ε) := by
      have : 1 < (1 - lam ^ 2) * (1 + ε) / (1 + ε * Real.cos θ) := by linarith
      exact (one_lt_div hden).mp this
    have hcos : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    rw [lt_div_iff₀ h1p]
    nlinarith
  · intro htrap
    refine ⟨Real.pi, ?_⟩
    unfold vParSq
    unfold trappingCosineSq at htrap
    rw [Real.cos_pi]
    have hlam : lam ^ 2 * (1 + ε) < 2 * ε := (lt_div_iff₀ h1p).mp htrap
    have hfac : 1 - (1 - lam ^ 2) * (1 + ε) / (1 + ε * -1) < 0 := by
      have hden : 0 < 1 + ε * -1 := by linarith
      rw [sub_neg, one_lt_div hden]
      nlinarith
    exact mul_neg_of_pos_of_neg hv2 hfac

/-- **Trapped particles and unique bounce angle**: for `0 < λ² < 2ε / (1 + ε)`, there exists a
unique bounce angle `θ_b ∈ (0, π)` solving `cos θ_b = 1 - ((1 + ε) / ε) λ²`, such that
`v_∥²(±θ_b) = 0`, `v_∥²(θ) > 0` for `|θ| < θ_b`, and `v_∥²(θ) < 0` for `θ_b < |θ| ≤ π`. -/
theorem trapped_particle_bounce_angle {v lam ε : ℝ} (hv : v ≠ 0) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hlam0 : 0 < lam ^ 2) (htrap : lam ^ 2 < trappingCosineSq ε) :
    ∃! θb : ℝ, θb ∈ Set.Ioo 0 Real.pi ∧
      Real.cos θb = 1 - (1 + ε) / ε * lam ^ 2 ∧
      vParSq v lam ε θb = 0 ∧
      vParSq v lam ε (-θb) = 0 ∧
      (∀ θ : ℝ, |θ| < θb → 0 < vParSq v lam ε θ) ∧
      (∀ θ : ℝ, θb < |θ| → |θ| ≤ Real.pi → vParSq v lam ε θ < 0) := by
  have hv2 : 0 < v ^ 2 := sq_pos_of_ne_zero hv
  have h1p : 0 < 1 + ε := by linarith
  unfold trappingCosineSq at htrap
  set c : ℝ := 1 - (1 + ε) / ε * lam ^ 2
  have hc_lt_one : c < 1 := by
    have : 0 < (1 + ε) / ε * lam ^ 2 := by positivity
    linarith
  have hc_gt_neg_one : -1 < c := by
    have hlam : lam ^ 2 * (1 + ε) < 2 * ε := (lt_div_iff₀ h1p).mp htrap
    have hlt2 : (1 + ε) / ε * lam ^ 2 < 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hε0]
      linarith
    linarith
  set θb : ℝ := Real.arccos c
  have hcos_θb : Real.cos θb = c := Real.cos_arccos hc_gt_neg_one.le hc_lt_one.le
  have hθb_pos : 0 < θb := Real.arccos_pos.mpr hc_lt_one
  have hθb_lt_pi : θb < Real.pi := Real.arccos_lt_pi.mpr hc_gt_neg_one
  have h_eq_num : (1 - lam ^ 2) * (1 + ε) = 1 + ε * c := by
    simp only [c]
    field_simp
    ring
  have h_sign : ∀ θ : ℝ,
      vParSq v lam ε θ = v ^ 2 * (ε * (Real.cos θ - c)) / (1 + ε * Real.cos θ) := by
    intro θ
    unfold vParSq
    have hden : 1 + ε * Real.cos θ ≠ 0 := (one_add_eps_cos_pos hε0 hε1 θ).ne'
    rw [h_eq_num]
    field_simp
    ring
  refine ⟨θb, ⟨⟨hθb_pos, hθb_lt_pi⟩, hcos_θb, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [h_sign, hcos_θb, sub_self, mul_zero, mul_zero, zero_div]
  · rw [h_sign, Real.cos_neg, hcos_θb, sub_self, mul_zero, mul_zero, zero_div]
  · intro θ hθ
    rw [h_sign]
    have hden : 0 < 1 + ε * Real.cos θ := one_add_eps_cos_pos hε0 hε1 θ
    have hcos_eq : Real.cos θ = Real.cos |θ| := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    have hcos_gt : c < Real.cos θ := by
      rw [hcos_eq, ← hcos_θb]
      exact Real.strictAntiOn_cos ⟨abs_nonneg θ, (hθ.trans hθb_lt_pi).le⟩
        ⟨hθb_pos.le, hθb_lt_pi.le⟩ hθ
    have hnum : 0 < v ^ 2 * (ε * (Real.cos θ - c)) := by
      have : 0 < Real.cos θ - c := sub_pos.mpr hcos_gt
      positivity
    exact div_pos hnum hden
  · intro θ hθ1 hθ2
    rw [h_sign]
    have hden : 0 < 1 + ε * Real.cos θ := one_add_eps_cos_pos hε0 hε1 θ
    have hcos_eq : Real.cos θ = Real.cos |θ| := by
      rcases le_or_gt 0 θ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    have hcos_lt : Real.cos θ < c := by
      rw [hcos_eq, ← hcos_θb]
      exact Real.strictAntiOn_cos ⟨hθb_pos.le, hθb_lt_pi.le⟩
        ⟨(hθb_pos.trans hθ1).le, hθ2⟩ hθ1
    have hnum : v ^ 2 * (ε * (Real.cos θ - c)) < 0 := by
      have hneg : Real.cos θ - c < 0 := sub_neg.mpr hcos_lt
      exact mul_neg_of_pos_of_neg hv2 (mul_neg_of_pos_of_neg hε0 hneg)
    exact div_neg_of_neg_of_pos hnum hden
  · rintro θ' ⟨⟨hθ'0, hθ'pi⟩, hcos', -⟩
    have hinj : Real.cos θ' = Real.cos θb := by rw [hcos', hcos_θb]
    exact Real.injOn_cos ⟨hθ'0.le, hθ'pi.le⟩ ⟨hθb_pos.le, hθb_lt_pi.le⟩ hinj

/-! ## Section 2: Exact Trapped-Particle Fraction -/

/-- Fraction of trapped particles in an isotropic velocity distribution (uniform in pitch-angle
cosine `λ ∈ [-1, 1]`): `f_t(ε) = (1/2) ∫_{-λ_c}^{λ_c} 1 dλ`. -/
noncomputable def trappedFraction (ε : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ _lam in (-trappingCosine ε)..(trappingCosine ε), (1 : ℝ)

/-- **Exact trapped-particle fraction**: `f_t(ε) = √(2ε / (1 + ε))`. -/
theorem trappedFraction_eq (ε : ℝ) :
    trappedFraction ε = Real.sqrt (2 * ε / (1 + ε)) := by
  unfold trappedFraction trappingCosine trappingCosineSq
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

/-- **Bounds on the trapped-particle fraction**: for `0 < ε < 1`,
`0 < √ε < f_t(ε) < √(2ε)` and `f_t(ε) < 1`. -/
theorem trappedFraction_bounds {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    0 < trappedFraction ε ∧
    trappedFraction ε < 1 ∧
    Real.sqrt ε < trappedFraction ε ∧
    trappedFraction ε < Real.sqrt (2 * ε) := by
  rw [trappedFraction_eq]
  have h1p : 0 < 1 + ε := by linarith
  have hpos : 0 < 2 * ε / (1 + ε) := by positivity
  have hlt1 : 2 * ε / (1 + ε) < 1 := by
    rw [div_lt_one h1p]; linarith
  have hgt_eps : ε < 2 * ε / (1 + ε) := by
    rw [lt_div_iff₀ h1p]; nlinarith
  have hlt_2eps : 2 * ε / (1 + ε) < 2 * ε := by
    rw [div_lt_iff₀ h1p]; nlinarith
  refine ⟨Real.sqrt_pos.mpr hpos, ?_, Real.sqrt_lt_sqrt hε0.le hgt_eps,
    Real.sqrt_lt_sqrt hpos.le hlt_2eps⟩
  calc Real.sqrt (2 * ε / (1 + ε)) < Real.sqrt 1 := Real.sqrt_lt_sqrt hpos.le hlt1
    _ = 1 := Real.sqrt_one

/-- `f_t(ε)` is strictly increasing on `(0, 1)`. -/
theorem trappedFraction_strictMono : StrictMonoOn trappedFraction (Set.Ioo 0 1) := by
  intro a ha b hb hab
  rw [trappedFraction_eq, trappedFraction_eq]
  have ha0 : 0 < a := ha.1
  have ha1 : 0 < 1 + a := by linarith
  have hb1 : 0 < 1 + b := by linarith [hb.1]
  have hlt : 2 * a / (1 + a) < 2 * b / (1 + b) := by
    rw [div_lt_div_iff₀ ha1 hb1]
    nlinarith
  exact Real.sqrt_lt_sqrt (by positivity) hlt

/-- **Trapped-fraction limits**: `f_t(ε) → 0` as `ε → 0⁺` and `f_t(ε) → 1` as `ε → 1⁻`. -/
theorem trappedFraction_limits :
    Tendsto trappedFraction (𝓝[>] 0) (𝓝 0) ∧
    Tendsto trappedFraction (𝓝[<] 1) (𝓝 1) := by
  have hfun : trappedFraction = fun ε => Real.sqrt (2 * ε / (1 + ε)) :=
    funext trappedFraction_eq
  rw [hfun]
  constructor
  · have hcont : ContinuousAt (fun ε : ℝ => Real.sqrt (2 * ε / (1 + ε))) 0 := by
      refine Real.continuous_sqrt.continuousAt.comp ?_
      exact ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num))
    simpa using hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  · have hcont : ContinuousAt (fun ε : ℝ => Real.sqrt (2 * ε / (1 + ε))) 1 := by
      refine Real.continuous_sqrt.continuousAt.comp ?_
      exact ((continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.add continuousAt_id) (by norm_num))
    have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    norm_num at ht
    exact ht

/-- **Small-aspect-ratio asymptotic of the trapped fraction**: `f_t(ε) / √(2ε) → 1` as `ε → 0⁺`. -/
theorem trappedFraction_small_eps_asymptotic :
    Tendsto (fun ε => trappedFraction ε / Real.sqrt (2 * ε)) (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ε => trappedFraction ε / Real.sqrt (2 * ε)) =ᶠ[𝓝[>] 0]
      (fun ε => 1 / Real.sqrt (1 + ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [trappedFraction_eq, Real.sqrt_div (by positivity)]
    have hs : Real.sqrt (2 * ε) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt (fun ε : ℝ => 1 / Real.sqrt (1 + ε)) 0 := by
    refine continuousAt_const.div ?_ (by norm_num)
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ht

/-! ## Section 3: Canonical Toroidal Angular Momentum and Exact Banana Orbit Width -/

/-- Safety factor `q = r B₀ / (R₀ B_θ)`. -/
noncomputable def safetyFactor (r R₀ B₀ Bθ : ℝ) : ℝ := r * B₀ / (R₀ * Bθ)

/-- Cyclotron (Larmor) frequency `Ω₀ = e B₀ / (m c)`. -/
noncomputable def cyclotronFreq (e B₀ m c : ℝ) : ℝ := e * B₀ / (m * c)

/-- Larmor radius `ρ_L = v / Ω₀`. -/
noncomputable def larmorRadius (v Ω₀ : ℝ) : ℝ := v / Ω₀

/-- Poloidal Larmor radius `ρ_θ = (q / ε) ρ_L`. -/
noncomputable def poloidalLarmorRadius (q ε ρL : ℝ) : ℝ := (q / ε) * ρL

/-- Canonical toroidal angular momentum `P_φ = m R v_∥ - (e / c) ψ`. -/
noncomputable def canonicalMomentum (m R vPar e c psi : ℝ) : ℝ :=
  m * R * vPar - (e / c) * psi

/-- Full banana orbit width `Δr_b = 2 ρ_θ |λ| = 2 (q / ε) ρ_L |λ|`. -/
noncomputable def bananaWidth (q ε ρL lam : ℝ) : ℝ :=
  2 * poloidalLarmorRadius q ε ρL * |lam|

/-- Radial half-width of a marginally trapped banana orbit: `δr_{b,max} = ρ_θ √(2ε / (1 + ε))`. -/
noncomputable def maxBananaHalfWidth (q ε ρL : ℝ) : ℝ :=
  poloidalLarmorRadius q ε ρL * trappingCosine ε

/-- Full banana orbit width of a marginally trapped particle:
`Δr_{b,max} = 2 ρ_θ √(2ε / (1 + ε))`. -/
noncomputable def maxBananaWidth (q ε ρL : ℝ) : ℝ :=
  bananaWidth q ε ρL (trappingCosine ε)

/-- **Banana orbit width from canonical angular momentum conservation**:
between the outboard midplane `(r_±, R₀, ±v |λ|)` and the bounce tip `(r₀, R_b, 0)` where
`v_∥ = 0`, conservation of `P_φ = m R v_∥ - (e/c) ψ` together with the local poloidal flux
relation `ψ(r) - ψ(r₀) = R₀ B_θ (r - r₀)` yields radial half-width `ρ_θ |λ|` and full banana
width `r₊ - r₋ = 2 ρ_θ |λ| = bananaWidth q ε ρ_L λ`. -/
theorem banana_radial_excursion_from_canonical_momentum
    {m R₀ R_b r₀ rPlus rMinus v lam e c B₀ Bθ psi₀ psiPlus psiMinus : ℝ}
    (hm : 0 < m) (hR₀ : 0 < R₀) (hr₀ : 0 < r₀) (hv : 0 < v)
    (he : 0 < e) (hc : 0 < c) (hB₀ : 0 < B₀) (hBθ : 0 < Bθ)
    (hPPlus : canonicalMomentum m R₀ (v * |lam|) e c psiPlus =
        canonicalMomentum m R_b 0 e c psi₀)
    (hPMinus : canonicalMomentum m R₀ (-(v * |lam|)) e c psiMinus =
        canonicalMomentum m R_b 0 e c psi₀)
    (hpsiPlus : psiPlus - psi₀ = R₀ * Bθ * (rPlus - r₀))
    (hpsiMinus : psiMinus - psi₀ = R₀ * Bθ * (rMinus - r₀)) :
    let ε := r₀ / R₀
    let q := safetyFactor r₀ R₀ B₀ Bθ
    let ρL := larmorRadius v (cyclotronFreq e B₀ m c)
    rPlus - r₀ = poloidalLarmorRadius q ε ρL * |lam| ∧
    r₀ - rMinus = poloidalLarmorRadius q ε ρL * |lam| ∧
    rPlus - rMinus = bananaWidth q ε ρL lam := by
  intro ε q ρL
  unfold canonicalMomentum at hPPlus hPMinus
  have h1 : (e / c) * (psiPlus - psi₀) = m * R₀ * (v * |lam|) := by linarith
  have h2 : (e / c) * (psiMinus - psi₀) = -(m * R₀ * (v * |lam|)) := by linarith
  rw [hpsiPlus] at h1
  rw [hpsiMinus] at h2
  have hρ_eq : poloidalLarmorRadius q ε ρL * |lam| = m * c * (v * |lam|) / (e * Bθ) := by
    simp only [poloidalLarmorRadius, q, ε, ρL, safetyFactor, larmorRadius, cyclotronFreq]
    field_simp
  have hcoef : (e / c) * (R₀ * Bθ) ≠ 0 := by positivity
  have hrP : rPlus - r₀ = poloidalLarmorRadius q ε ρL * |lam| := by
    rw [hρ_eq]
    have hmul : (rPlus - r₀) * ((e / c) * (R₀ * Bθ)) = m * R₀ * (v * |lam|) := by linarith
    have : rPlus - r₀ = m * R₀ * (v * |lam|) / ((e / c) * (R₀ * Bθ)) := eq_div_of_mul_eq hcoef hmul
    rw [this]
    field_simp
  have hrM : r₀ - rMinus = poloidalLarmorRadius q ε ρL * |lam| := by
    rw [hρ_eq]
    have hmul : (r₀ - rMinus) * ((e / c) * (R₀ * Bθ)) = m * R₀ * (v * |lam|) := by linarith
    have : r₀ - rMinus = m * R₀ * (v * |lam|) / ((e / c) * (R₀ * Bθ)) := eq_div_of_mul_eq hcoef hmul
    rw [this]
    field_simp
  refine ⟨hrP, hrM, ?_⟩
  unfold bananaWidth
  linarith

/-- **Exact maximum banana width**: for marginally trapped particles (`|λ| = √(2ε / (1 + ε))`),
`Δr_{b,max} = 2√2 q ρ_L / √(ε (1 + ε))`. -/
theorem maxBananaWidth_eq {q ε ρL : ℝ} (hε0 : 0 < ε) :
    maxBananaWidth q ε ρL = 2 * Real.sqrt 2 * q * ρL / Real.sqrt (ε * (1 + ε)) := by
  unfold maxBananaWidth bananaWidth poloidalLarmorRadius trappingCosine trappingCosineSq
  rw [abs_of_nonneg (Real.sqrt_nonneg _)]
  have h1p : 0 < 1 + ε := by linarith
  rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num), Real.sqrt_mul hε0.le]
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
  have hs1 : Real.sqrt (1 + ε) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  field_simp
  rw [Real.sq_sqrt hε0.le]
  ring

/-- **Small-aspect-ratio asymptotic of the maximum banana width**:
`Δr_{b,max} / (2√2 q ρ_L ε^{-1/2}) → 1` as `ε → 0⁺`. -/
theorem maxBananaWidth_small_eps_asymptotic {q ρL : ℝ} (hq : 0 < q) (hρL : 0 < ρL) :
    Tendsto (fun ε => maxBananaWidth q ε ρL / (2 * Real.sqrt 2 * q * ρL * ε ^ (-(1 / 2 : ℝ))))
      (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ε => maxBananaWidth q ε ρL / (2 * Real.sqrt 2 * q * ρL * ε ^ (-(1 / 2 : ℝ))))
      =ᶠ[𝓝[>] 0] (fun ε => 1 / Real.sqrt (1 + ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [maxBananaWidth_eq hε, Real.sqrt_mul hε.le]
    have hpow : ε ^ (-(1 / 2 : ℝ)) = (Real.sqrt ε)⁻¹ := by
      rw [Real.rpow_neg hε.le, ← Real.sqrt_eq_rpow]
    rw [hpow]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
    have hs1 : Real.sqrt (1 + ε) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
    field_simp
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt (fun ε : ℝ => 1 / Real.sqrt (1 + ε)) 0 := by
    refine continuousAt_const.div ?_ (by norm_num)
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ht

/-- **Banana width exceeds the Larmor radius**: for `0 < ε < 1`, `q ≥ 1`, and `ρ_L > 0`,
`ρ_L < 2 q ρ_L < Δr_{b,max}`. -/
theorem maxBananaWidth_gt_larmor {q ε ρL : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hq : 1 ≤ q) (hρL : 0 < ρL) :
    ρL < 2 * q * ρL ∧ 2 * q * ρL < maxBananaWidth q ε ρL := by
  constructor
  · nlinarith
  · rw [maxBananaWidth_eq hε0]
    have hprod : ε * (1 + ε) < 2 := by nlinarith
    have hs_pos : 0 < Real.sqrt (ε * (1 + ε)) := Real.sqrt_pos.mpr (by positivity)
    have hs_lt : Real.sqrt (ε * (1 + ε)) < Real.sqrt 2 :=
      Real.sqrt_lt_sqrt (by positivity) hprod
    rw [lt_div_iff₀ hs_pos]
    have h2qρ : 0 < 2 * q * ρL := by positivity
    calc 2 * q * ρL * Real.sqrt (ε * (1 + ε))
        < 2 * q * ρL * Real.sqrt 2 := mul_lt_mul_of_pos_left hs_lt h2qρ
      _ = 2 * Real.sqrt 2 * q * ρL := by ring

/-! ## Section 4: Effective Detrapping Frequency and Galeev–Sagdeev Banana Diffusion -/

/-- Classical cylindrical cross-field diffusion coefficient `D_cl = ν ρ_L²`. -/
noncomputable def classicalDiff (ν ρL : ℝ) : ℝ := ν * ρL ^ 2

/-- Pfirsch–Schlüter collisional toroidal diffusion scaling `D_PS = q² ν ρ_L²`. -/
noncomputable def pfirschSchluterDiff (q ν ρL : ℝ) : ℝ := q ^ 2 * classicalDiff ν ρL

/-- Effective pitch-angle detrapping frequency `ν_eff = ν / ε` (scaling form). -/
noncomputable def effCollisionFreq (ν ε : ℝ) : ℝ := ν / ε

/-- Exact effective detrapping frequency `ν_eff^{exact} = ν / λ_c² = ((1 + ε) / (2ε)) ν`. -/
noncomputable def exactEffCollisionFreq (ν ε : ℝ) : ℝ := ν / trappingCosineSq ε

/-- Standard Galeev–Sagdeev banana step size scaling `Δr_b = q ρ_L / √ε`. -/
noncomputable def bananaStepScaling (q ε ρL : ℝ) : ℝ := q * ρL / Real.sqrt ε

/-- Random-walk diffusion estimate `D = f_t ν_eff (Δr)²`. -/
noncomputable def randomWalkDiff (ft νeff Δr : ℝ) : ℝ := ft * νeff * Δr ^ 2

/-- **Galeev–Sagdeev banana-regime diffusion coefficient**:
`D_banana = q² ε^{-3/2} ν ρ_L²`. -/
noncomputable def bananaDiff (q ε ν ρL : ℝ) : ℝ :=
  q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ν * ρL ^ 2

/-- Unapproximated trapping-cone banana diffusion using the exact `f_t`, `ν_eff`, and
half-width `δr_{b,max}`: `D_banana^{exact} = f_t(ε) · (ν / λ_c²) · δr_{b,max}²`. -/
noncomputable def exactBananaDiff (q ε ν ρL : ℝ) : ℝ :=
  randomWalkDiff (trappedFraction ε) (exactEffCollisionFreq ν ε) (maxBananaHalfWidth q ε ρL)

/-- **Galeev–Sagdeev banana diffusion from random walk**:
combining `f_t = √ε`, `ν_eff = ν / ε`, and `Δr_b = q ρ_L / √ε` yields
`D_banana = q² ε^{-3/2} ν ρ_L²`, and for `ε = r / R`,
`D_banana = q² (R / r)^{3/2} D_cl`. -/
theorem bananaDiff_from_random_walk {q ε ν ρL : ℝ} (hε0 : 0 < ε) :
    randomWalkDiff (Real.sqrt ε) (effCollisionFreq ν ε) (bananaStepScaling q ε ρL) =
      bananaDiff q ε ν ρL := by
  unfold randomWalkDiff effCollisionFreq bananaStepScaling bananaDiff
  have hsq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε0.le
  have hpow : ε ^ (-(3 / 2 : ℝ)) = Real.sqrt ε / ε ^ 2 := by
    rw [Real.rpow_neg hε0.le, Real.sqrt_eq_rpow]
    have h1 : (3 / 2 : ℝ) = (2 : ℝ) - (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_sub hε0, inv_div, Real.rpow_two]
  rw [div_pow, hsq, hpow]
  field_simp

/-- **Aspect-ratio form and neoclassical enhancement**: for `0 < r < R` and positive `q, ν, ρ_L`,
`D_banana = q² (R / r)^{3/2} D_cl`, `D_banana / D_cl = q² (R / r)^{3/2}`,
`D_banana / D_PS = (R / r)^{3/2}`, and `D_PS < D_banana`. -/
theorem bananaDiff_enhancement_ratios {q r R ν ρL : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r < R) (hq : 0 < q) (hν : 0 < ν) (hρL : 0 < ρL) :
    bananaDiff q (r / R) ν ρL = q ^ 2 * (R / r) ^ (3 / 2 : ℝ) * classicalDiff ν ρL ∧
    bananaDiff q (r / R) ν ρL / classicalDiff ν ρL = q ^ 2 * (R / r) ^ (3 / 2 : ℝ) ∧
    bananaDiff q (r / R) ν ρL / pfirschSchluterDiff q ν ρL = (R / r) ^ (3 / 2 : ℝ) ∧
    pfirschSchluterDiff q ν ρL < bananaDiff q (r / R) ν ρL := by
  have hε : 0 < r / R := div_pos hr hR
  have hinv : (r / R) ^ (-(3 / 2 : ℝ)) = (R / r) ^ (3 / 2 : ℝ) := by
    rw [Real.rpow_neg hε.le, ← Real.inv_rpow hε.le, inv_div]
  have hDcl : 0 < classicalDiff ν ρL := by unfold classicalDiff; positivity
  have hDPS : 0 < pfirschSchluterDiff q ν ρL := by
    unfold pfirschSchluterDiff classicalDiff; positivity
  have heq : bananaDiff q (r / R) ν ρL = q ^ 2 * (R / r) ^ (3 / 2 : ℝ) * classicalDiff ν ρL := by
    unfold bananaDiff classicalDiff
    rw [hinv]
    ring
  refine ⟨heq, ?_, ?_, ?_⟩
  · rw [heq, mul_div_cancel_right₀ _ hDcl.ne']
  · rw [heq]
    unfold pfirschSchluterDiff
    have hq2 : q ^ 2 ≠ 0 := by positivity
    field_simp
  · rw [heq]
    unfold pfirschSchluterDiff
    have hgt1 : 1 < (R / r) ^ (3 / 2 : ℝ) :=
      Real.one_lt_rpow ((one_lt_div hr).mpr hrR) (by norm_num)
    have hpos : 0 < q ^ 2 * classicalDiff ν ρL := by positivity
    calc q ^ 2 * classicalDiff ν ρL
        = 1 * (q ^ 2 * classicalDiff ν ρL) := (one_mul _).symm
      _ < (R / r) ^ (3 / 2 : ℝ) * (q ^ 2 * classicalDiff ν ρL) :=
          mul_lt_mul_of_pos_right hgt1 hpos
      _ = q ^ 2 * (R / r) ^ (3 / 2 : ℝ) * classicalDiff ν ρL := by ring

/-- **Exact trapping-cone banana diffusion**: using the unapproximated `f_t(ε)`,
`ν_eff^{exact}`, and `δr_{b,max}`,
`D_banana^{exact} = √2 (1 + ε)^{-1/2} q² ε^{-3/2} ν ρ_L²`. -/
theorem exactBananaDiff_eq {q ε ν ρL : ℝ} (hε0 : 0 < ε) :
    exactBananaDiff q ε ν ρL =
      Real.sqrt 2 * (1 + ε) ^ (-(1 / 2 : ℝ)) * bananaDiff q ε ν ρL := by
  unfold exactBananaDiff randomWalkDiff exactEffCollisionFreq maxBananaHalfWidth
    poloidalLarmorRadius trappingCosine bananaDiff
  rw [trappedFraction_eq]
  unfold trappingCosineSq
  have h1p : 0 < 1 + ε := by linarith
  have hsq : (Real.sqrt (2 * ε / (1 + ε))) ^ 2 = 2 * ε / (1 + ε) :=
    Real.sq_sqrt (by positivity)
  rw [mul_pow, hsq, Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num)]
  have hpow1 : (1 + ε) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (1 + ε))⁻¹ := by
    rw [Real.rpow_neg h1p.le, ← Real.sqrt_eq_rpow]
  have hpow2 : ε ^ (-(3 / 2 : ℝ)) = Real.sqrt ε / ε ^ 2 := by
    rw [Real.rpow_neg hε0.le, Real.sqrt_eq_rpow]
    have h1 : (3 / 2 : ℝ) = (2 : ℝ) - (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_sub hε0, inv_div, Real.rpow_two]
  rw [hpow1, hpow2]
  have hne : 2 * ε / (1 + ε) ≠ 0 := by positivity
  have hs1 : Real.sqrt (1 + ε) ≠ 0 := (Real.sqrt_pos.mpr h1p).ne'
  field_simp

/-- **Small-`ε` asymptotic matching**: `D_banana^{exact} / (√2 D_banana) → 1` as `ε → 0⁺`. -/
theorem exactBananaDiff_small_eps_asymptotic {q ν ρL : ℝ}
    (hq : 0 < q) (hν : 0 < ν) (hρL : 0 < ρL) :
    Tendsto (fun ε => exactBananaDiff q ε ν ρL / (Real.sqrt 2 * bananaDiff q ε ν ρL))
      (𝓝[>] 0) (𝓝 1) := by
  have hev : (fun ε => exactBananaDiff q ε ν ρL / (Real.sqrt 2 * bananaDiff q ε ν ρL))
      =ᶠ[𝓝[>] 0] (fun ε => 1 / Real.sqrt (1 + ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [exactBananaDiff_eq hε]
    have h1p : 0 < 1 + ε := by linarith
    have hpow : (1 + ε) ^ (-(1 / 2 : ℝ)) = 1 / Real.sqrt (1 + ε) := by
      rw [Real.rpow_neg h1p.le, ← Real.sqrt_eq_rpow, one_div]
    rw [hpow]
    have hDb : bananaDiff q ε ν ρL ≠ 0 := by
      unfold bananaDiff
      have : 0 < ε ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hε _
      positivity
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt (fun ε : ℝ => 1 / Real.sqrt (1 + ε)) 0 := by
    refine continuousAt_const.div ?_ (by norm_num)
    exact Real.continuous_sqrt.continuousAt.comp (continuousAt_const.add continuousAt_id)
  have ht := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa using ht

/-! ## Section 5: The Three Neoclassical Collisionality Regimes -/

/-- Passing-particle transit frequency `ω_t = v_T / (q R)`. -/
noncomputable def transitFreq (vT q R : ℝ) : ℝ := vT / (q * R)

/-- Trapped-particle bounce frequency `ω_b = √ε v_T / (q R)`. -/
noncomputable def bounceFreq (ε vT q R : ℝ) : ℝ := Real.sqrt ε * vT / (q * R)

/-- Dimensionless neoclassical collisionality `ν_* = ν_eff / ω_b`. -/
noncomputable def collisionality (ν ε vT q R : ℝ) : ℝ :=
  effCollisionFreq ν ε / bounceFreq ε vT q R

/-- Banana–plateau boundary collision frequency `ν₁ = ε^{3/2} v_T / (q R)` (`ν_* = 1`). -/
noncomputable def bananaPlateauBoundary (ε vT q R : ℝ) : ℝ :=
  ε ^ (3 / 2 : ℝ) * transitFreq vT q R

/-- Plateau–Pfirsch–Schlüter boundary collision frequency `ν₂ = v_T / (q R)`
(`ν_* = ε^{-3/2}`). -/
noncomputable def plateauPSBoundary (vT q R : ℝ) : ℝ := transitFreq vT q R

/-- Galeev–Sagdeev plateau diffusion coefficient `D_P = q v_T ρ_L² / R`
(strictly independent of collision frequency `ν`). -/
noncomputable def plateauDiff (q vT ρL R : ℝ) : ℝ := q * vT * ρL ^ 2 / R

/-- Piecewise Galeev–Sagdeev neoclassical diffusivity `D_neo(ν)` across the Banana, Plateau,
and Pfirsch–Schlüter regimes. -/
noncomputable def neoclassicalDiff (q ε vT R ρL ν : ℝ) : ℝ :=
  if ν ≤ bananaPlateauBoundary ε vT q R then
    bananaDiff q ε ν ρL
  else if ν ≤ plateauPSBoundary vT q R then
    plateauDiff q vT ρL R
  else
    pfirschSchluterDiff q ν ρL

/-- **Dimensionless collisionality formula**: `ν_* = ν q R / (ε^{3/2} v_T)`. -/
theorem collisionality_eq {ν ε vT q R : ℝ} (hε0 : 0 < ε) (hvT : 0 < vT) (hq : 0 < q) (hR : 0 < R) :
    collisionality ν ε vT q R = ν * q * R / (ε ^ (3 / 2 : ℝ) * vT) := by
  unfold collisionality effCollisionFreq bounceFreq
  have hpow : ε ^ (3 / 2 : ℝ) = ε * Real.sqrt ε := by
    rw [Real.sqrt_eq_rpow]
    have h1 : (3 / 2 : ℝ) = 1 + (1 / 2 : ℝ) := by norm_num
    rw [h1, Real.rpow_add hε0, Real.rpow_one]
  rw [hpow]
  have hsε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
  field_simp

/-- **Characterization of the two regime boundaries**:
at `ν₁ = ε^{3/2} v_T / (q R)` we have `ν_* = 1`; at `ν₂ = v_T / (q R)` we have
`ν_* = ε^{-3/2}`; moreover `0 < ν₁ < ν₂` and the plateau width ratio is `ν₂ / ν₁ = ε^{-3/2}`. -/
theorem regime_boundaries_characterization {ε vT q R : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hvT : 0 < vT) (hq : 0 < q) (hR : 0 < R) :
    collisionality (bananaPlateauBoundary ε vT q R) ε vT q R = 1 ∧
    collisionality (plateauPSBoundary vT q R) ε vT q R = ε ^ (-(3 / 2 : ℝ)) ∧
    bananaPlateauBoundary ε vT q R < plateauPSBoundary vT q R ∧
    plateauPSBoundary vT q R / bananaPlateauBoundary ε vT q R = ε ^ (-(3 / 2 : ℝ)) := by
  have hpow_pos : 0 < ε ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hε0 _
  have hpow_lt1 : ε ^ (3 / 2 : ℝ) < 1 := Real.rpow_lt_one hε0.le hε1 (by norm_num)
  have hwt : 0 < transitFreq vT q R := by unfold transitFreq; positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [collisionality_eq hε0 hvT hq hR]
    unfold bananaPlateauBoundary transitFreq
    field_simp
  · rw [collisionality_eq hε0 hvT hq hR]
    unfold plateauPSBoundary transitFreq
    rw [Real.rpow_neg hε0.le]
    field_simp
  · unfold bananaPlateauBoundary plateauPSBoundary
    calc ε ^ (3 / 2 : ℝ) * transitFreq vT q R
        < 1 * transitFreq vT q R := mul_lt_mul_of_pos_right hpow_lt1 hwt
      _ = transitFreq vT q R := one_mul _
  · unfold bananaPlateauBoundary plateauPSBoundary
    rw [Real.rpow_neg hε0.le]
    field_simp

/-- **Exact matching at both regime boundaries**:
`D_B(ν₁) = D_P` at the banana–plateau boundary and `D_PS(ν₂) = D_P` at the
plateau–Pfirsch–Schlüter boundary. -/
theorem regime_boundary_matching {ε vT q R ρL : ℝ}
    (hε0 : 0 < ε) (hq : 0 < q) (hR : 0 < R) :
    bananaDiff q ε (bananaPlateauBoundary ε vT q R) ρL = plateauDiff q vT ρL R ∧
    pfirschSchluterDiff q (plateauPSBoundary vT q R) ρL = plateauDiff q vT ρL R := by
  constructor
  · unfold bananaDiff bananaPlateauBoundary transitFreq plateauDiff
    have hmul : ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hε0, neg_add_cancel, Real.rpow_zero]
    have h1 : q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * (ε ^ (3 / 2 : ℝ) * (vT / (q * R))) * ρL ^ 2 =
        q ^ 2 * (ε ^ (-(3 / 2 : ℝ)) * ε ^ (3 / 2 : ℝ)) * (vT / (q * R)) * ρL ^ 2 := by ring
    rw [h1, hmul, mul_one]
    field_simp
  · unfold pfirschSchluterDiff classicalDiff plateauPSBoundary transitFreq plateauDiff
    field_simp

/-- **Strict diffusivity ordering across the three regimes**:
* Banana (`ν < ν₁`): `D_B(ν) < D_P`,
* Plateau (`ν₁ < ν < ν₂`): `D_PS(ν) < D_P < D_B(ν)`,
* Pfirsch–Schlüter (`ν₂ < ν`): `D_P < D_PS(ν)`. -/
theorem regime_ordering {ε vT q R ρL ν : ℝ}
    (hε0 : 0 < ε) (hq : 0 < q) (hR : 0 < R) (hρL : 0 < ρL) :
    (ν < bananaPlateauBoundary ε vT q R →
      bananaDiff q ε ν ρL < plateauDiff q vT ρL R) ∧
    (bananaPlateauBoundary ε vT q R < ν → ν < plateauPSBoundary vT q R →
      pfirschSchluterDiff q ν ρL < plateauDiff q vT ρL R ∧
      plateauDiff q vT ρL R < bananaDiff q ε ν ρL) ∧
    (plateauPSBoundary vT q R < ν →
      plateauDiff q vT ρL R < pfirschSchluterDiff q ν ρL) := by
  have ⟨hmatch1, hmatch2⟩ := regime_boundary_matching (vT := vT) (ρL := ρL) hε0 hq hR
  have hBcoef : 0 < q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2 := by
    have : 0 < ε ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hε0 _
    positivity
  have hPcoef : 0 < q ^ 2 * ρL ^ 2 := by positivity
  have hB_eq : ∀ x, bananaDiff q ε x ρL = (q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2) * x := by
    intro x; unfold bananaDiff; ring
  have hPS_eq : ∀ x, pfirschSchluterDiff q x ρL = (q ^ 2 * ρL ^ 2) * x := by
    intro x; unfold pfirschSchluterDiff classicalDiff; ring
  refine ⟨?_, ?_, ?_⟩
  · intro hlt
    rw [← hmatch1, hB_eq, hB_eq]
    exact mul_lt_mul_of_pos_left hlt hBcoef
  · intro hgt hlt
    constructor
    · rw [← hmatch2, hPS_eq, hPS_eq]
      exact mul_lt_mul_of_pos_left hlt hPcoef
    · rw [← hmatch1, hB_eq, hB_eq]
      exact mul_lt_mul_of_pos_left hgt hBcoef
  · intro hgt
    rw [← hmatch2, hPS_eq, hPS_eq]
    exact mul_lt_mul_of_pos_left hgt hPcoef

/-- **Minimax representation of the neoclassical diffusivity curve**: for `ν ≥ 0`,
`D_neo(ν) = max(D_PS(ν), min(D_B(ν), D_P))`. -/
theorem neoclassicalDiff_eq_max_min {ε vT q R ρL ν : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hq : 0 < q) (hR : 0 < R) (hρL : 0 < ρL)
    (hν : 0 ≤ ν) :
    neoclassicalDiff q ε vT R ρL ν =
      max (pfirschSchluterDiff q ν ρL)
        (min (bananaDiff q ε ν ρL) (plateauDiff q vT ρL R)) := by
  have ⟨hmatch1, hmatch2⟩ := regime_boundary_matching (vT := vT) (ρL := ρL) hε0 hq hR
  have hBcoef : 0 < q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2 := by
    have : 0 < ε ^ (-(3 / 2 : ℝ)) := Real.rpow_pos_of_pos hε0 _
    positivity
  have hPcoef : 0 < q ^ 2 * ρL ^ 2 := by positivity
  have hB_eq : ∀ x, bananaDiff q ε x ρL = (q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2) * x := by
    intro x; unfold bananaDiff; ring
  have hPS_eq : ∀ x, pfirschSchluterDiff q x ρL = (q ^ 2 * ρL ^ 2) * x := by
    intro x; unfold pfirschSchluterDiff classicalDiff; ring
  have hPS_le_B : pfirschSchluterDiff q ν ρL ≤ bananaDiff q ε ν ρL := by
    rw [hPS_eq, hB_eq]
    have hgt1 : 1 ≤ ε ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg hε0.le]
      exact (one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)).mpr
        (Real.rpow_lt_one hε0.le hε1 (by norm_num)).le
    have hle : q ^ 2 * ρL ^ 2 ≤ q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2 := by
      have hqρ : 0 ≤ q ^ 2 * ρL ^ 2 := by positivity
      calc q ^ 2 * ρL ^ 2 = 1 * (q ^ 2 * ρL ^ 2) := (one_mul _).symm
        _ ≤ ε ^ (-(3 / 2 : ℝ)) * (q ^ 2 * ρL ^ 2) := mul_le_mul_of_nonneg_right hgt1 hqρ
        _ = q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2 := by ring
    exact mul_le_mul_of_nonneg_right hle hν
  unfold neoclassicalDiff
  by_cases h1 : ν ≤ bananaPlateauBoundary ε vT q R
  · simp only [h1, ↓reduceIte]
    have hBleP : bananaDiff q ε ν ρL ≤ plateauDiff q vT ρL R := by
      rw [← hmatch1, hB_eq, hB_eq]
      exact mul_le_mul_of_nonneg_left h1 hBcoef.le
    rw [min_eq_left hBleP, max_eq_right hPS_le_B]
  · simp only [h1, ↓reduceIte]
    have h1lt : bananaPlateauBoundary ε vT q R < ν := lt_of_not_ge h1
    have hPleB : plateauDiff q vT ρL R ≤ bananaDiff q ε ν ρL := by
      rw [← hmatch1, hB_eq, hB_eq]
      exact mul_le_mul_of_nonneg_left h1lt.le hBcoef.le
    rw [min_eq_right hPleB]
    by_cases h2 : ν ≤ plateauPSBoundary vT q R
    · simp only [h2, ↓reduceIte]
      have hPSleP : pfirschSchluterDiff q ν ρL ≤ plateauDiff q vT ρL R := by
        rw [← hmatch2, hPS_eq, hPS_eq]
        exact mul_le_mul_of_nonneg_left h2 hPcoef.le
      rw [max_eq_right hPSleP]
    · simp only [h2, ↓reduceIte]
      have h2lt : plateauPSBoundary vT q R < ν := lt_of_not_ge h2
      have hPlePS : plateauDiff q vT ρL R ≤ pfirschSchluterDiff q ν ρL := by
        rw [← hmatch2, hPS_eq, hPS_eq]
        exact mul_le_mul_of_nonneg_left h2lt.le hPcoef.le
      rw [max_eq_left hPlePS]

/-- **Global continuity and monotonicity of the Galeev–Sagdeev neoclassical diffusivity curve**:
`D_neo(ν)` is continuous and monotonically non-decreasing on `[0, ∞)`, and takes the constant
collision-independent value `D_P = q v_T ρ_L² / R` on the plateau `[ν₁, ν₂]`. -/
theorem neoclassicalDiff_continuous_monotone_and_plateau {ε vT q R ρL : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hq : 0 < q) (hR : 0 < R) (hρL : 0 < ρL) :
    ContinuousOn (neoclassicalDiff q ε vT R ρL) (Set.Ici 0) ∧
    MonotoneOn (neoclassicalDiff q ε vT R ρL) (Set.Ici 0) ∧
    (∀ ν ∈ Set.Icc (bananaPlateauBoundary ε vT q R) (plateauPSBoundary vT q R),
      neoclassicalDiff q ε vT R ρL ν = plateauDiff q vT ρL R) := by
  let g : ℝ → ℝ := fun ν =>
    max (pfirschSchluterDiff q ν ρL)
      (min (bananaDiff q ε ν ρL) (plateauDiff q vT ρL R))
  have heq : Set.EqOn (neoclassicalDiff q ε vT R ρL) g (Set.Ici 0) :=
    fun ν hν => neoclassicalDiff_eq_max_min hε0 hε1 hq hR hρL hν
  have hBcoef : 0 ≤ q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2 := by
    have : 0 ≤ ε ^ (-(3 / 2 : ℝ)) := (Real.rpow_pos_of_pos hε0 _).le
    positivity
  have hPcoef : 0 ≤ q ^ 2 * ρL ^ 2 := by positivity
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousOn.congr ?_ heq
    have hcPS : Continuous (fun ν => pfirschSchluterDiff q ν ρL) := by
      unfold pfirschSchluterDiff classicalDiff; fun_prop
    have hcB : Continuous (fun ν => bananaDiff q ε ν ρL) := by
      unfold bananaDiff; fun_prop
    exact (hcPS.max (hcB.min continuous_const)).continuousOn
  · intro x hx y hy hxy
    rw [heq hx, heq hy]
    have hPS : pfirschSchluterDiff q x ρL ≤ pfirschSchluterDiff q y ρL := by
      unfold pfirschSchluterDiff classicalDiff
      have : (q ^ 2 * ρL ^ 2) * x ≤ (q ^ 2 * ρL ^ 2) * y :=
        mul_le_mul_of_nonneg_left hxy hPcoef
      linarith
    have hB : bananaDiff q ε x ρL ≤ bananaDiff q ε y ρL := by
      unfold bananaDiff
      have : (q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2) * x ≤
          (q ^ 2 * ε ^ (-(3 / 2 : ℝ)) * ρL ^ 2) * y :=
        mul_le_mul_of_nonneg_left hxy hBcoef
      linarith
    exact max_le_max hPS (min_le_min hB le_rfl)
  · intro ν ⟨h1, h2⟩
    unfold neoclassicalDiff
    by_cases hlt : ν ≤ bananaPlateauBoundary ε vT q R
    · have hν_eq : ν = bananaPlateauBoundary ε vT q R := le_antisymm hlt h1
      simp only [hlt, ↓reduceIte]
      rw [hν_eq]
      exact (regime_boundary_matching hε0 hq hR).1
    · simp only [hlt, h2, ↓reduceIte]

end SovietLean.GaleevSagdeev1967
