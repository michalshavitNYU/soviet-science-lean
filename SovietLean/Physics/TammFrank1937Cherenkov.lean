module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tamm & Frank (1937), *Coherent visible radiation of fast electrons passing through matter*

Entry: `entries/physics/1937-tamm-frank-cherenkov-radiation/`.

This module formalizes the mathematical core of I. E. Tamm and I. M. Frank's Nobel Prize-winning
1937 theory of Cherenkov radiation («Когерентное излучение быстрого электрона в среде», *Доклады
АН СССР* **14** (1937), № 3, 107–112; English edition: *C. R. (Doklady) Acad. Sci. URSS* **14**
(1937), no. 3, 109–114), together with V. L. Ginzburg's (1940) relativistic quantum-recoil
refinement:

1. **Cherenkov kinematic threshold & emission angle (§1)**:
   - Dimensionless Cherenkov cosine `cherenkovCos β n = (β n)⁻¹` and angle
     `cherenkovAngle β n = arccos((β n)⁻¹)`.
   - Exact threshold equivalence `β n > 1 ↔ v > c / n` and `cherenkovCos β n ∈ (0, 1) ↔ β n > 1`.
   - Impossibility of Cherenkov radiation in vacuum (`n ≤ 1`, `0 < v < c` implies `β n < 1`).
   - Exact range `θ_C ∈ (0, π / 2)` with `cos θ_C = 1 / (β n)` and `sin² θ_C = 1 - 1 / (β n)²`.
   - Strict monotonicity of `θ_C` in `β` and in `n`, threshold limit `θ_C → 0` as `β → (1 / n)⁺`,
     and ultrarelativistic saturation limit `θ_C → arccos(1 / n)` as `β → 1⁻`.

2. **Exact 3D Huygens–Cherenkov wavefront envelope cone geometry (§1)**:
   - Spherical wavefront emitted at past time `-τ` (`τ > 0`):
     `F(τ) = ρ² + (z + v τ)² - ((c / n) τ)²`.
   - Exact envelope theorem: eliminating `τ > 0` from `F(τ) = 0` and `∂F/∂τ = 0` has a solution
     for `ρ > 0` if and only if `v > c / n`, `z < 0`, and `ρ / (-z) = 1 / √((v n / c)² - 1)`.
   - Equivalence with the Cherenkov angle: `ρ / (-z) = cot θ_C = tan(π/2 - θ_C)`, cone
     half-aperture `sin α = c / (n v)`, and normal orthogonality `ρ sin θ_C + z cos θ_C = 0`.
   - Subluminal nesting: for `0 ≤ v ≤ c / n`, all open wavefront balls are strictly nested
     (`τ₁ < τ₂ ⇒ ball(τ₁) ⊂ ball(τ₂)`), so no envelope cone can form.

3. **Fourier–Maxwell cylindrical wave equation & radial wavenumber dichotomy (§2, Eqs. (3)–(9))**:
   - Reduced radial Helmholtz parameter `s² = (ω / v)² ((v n / c)² - 1) = (n ω / c)² - (ω / v)²`.
   - Exact sign dichotomy: `s² < 0 ↔ v < c / n` (evanescent modified Bessel field `K₀(|s| ρ)`),
     `s² = 0 ↔ v = c / n` (threshold), `s² > 0 ↔ v > c / n` (outgoing propagating cylindrical
     wave `H₀⁽¹⁾(s ρ)`).
   - Exact wavevector identities: `k_z² + k_ρ² = (n ω / c)²` (medium light cone),
     `k_z / |k| = 1 / (β n) = cos θ_C`, and `k_ρ / |k| = sin θ_C`.

4. **The Frank–Tamm spectral energy-loss formula (§2, Eq. (14))**:
   - Spectral energy loss per unit path length and unit angular frequency (Gaussian CGS units):
     `d²E / (dz dω) = (q² / c²) ω (1 - 1 / (β n(ω))²)` for `β n(ω) > 1`, and `0` otherwise.
   - Exact equivalence with `(q² / c²) ω sin² θ_C`, nonnegativity, strict positivity criterion
     `v n(ω) > c`, and monotonicity in `v` and `n(ω)`.
   - Exact integrated energy loss `(q² / (2 c²)) (ω₂² - ω₁²) (1 - 1 / (β n₀)²)` and photon yield
     `(q² / (ℏ c²)) (ω₂ - ω₁) (1 - 1 / (β n₀)²) = 2π α (1/λ₂ - 1/λ₁) sin² θ_C` over a constant-index
     band `[ω₁, ω₂]`.
   - Ultraviolet divergence without dispersion: for constant `n₀ > 1 / β`, the integrated energy
     loss diverges to `+∞` as the upper cutoff `Ω → +∞`.

5. **Relativistic energy–momentum conservation & quantum recoil correction (Ginzburg 1940)**:
   - Exact derivation from relativistic mass-shell and Minkowski photon momentum `p_γ = n ℏ ω / c`:
     `cos θ = 1 / (β n) + ℏ ω (n² - 1) / (2 p c n)`.
   - Positivity of the recoil shift for `n > 1`, necessity of the superluminal condition `β n > 1`,
     and exact recovery of the classical Frank–Tamm cosine `1 / (β n)` in the limit `ℏ → 0`.

| Topic | Lean | Status |
|---|---|---|
| Cherenkov threshold equivalence | `cherenkov_threshold_iff` | proved |
| Impossibility in vacuum (`n ≤ 1`) | `cherenkov_vacuum_impossible` | proved |
| Emission angle range & trig identities | `cherenkovAngle_mem_Ioo` | proved |
| Monotonicity of `θ_C` in `β` and `n` | `cherenkovAngle_strictMono_beta`, `cherenkovAngle_strictMono_n` | proved |
| Threshold & ultrarelativistic limits | `cherenkovAngle_threshold_limit`, `cherenkovAngle_ultrarelativistic_limit` | proved |
| Huygens–Cherenkov envelope existence | `huygens_envelope_exists_iff` | proved |
| Cone half-aperture & normal angle | `huygens_cone_angle_eq_cherenkov` | proved |
| Subluminal nested wavefront balls | `subluminal_wavefronts_nested` | proved |
| Radial wavenumber sign dichotomy | `radialWavenumberSq_sign_dichotomy` | proved |
| Wavevector dispersion & direction | `cherenkov_wavevector_identities` | proved |
| Frank–Tamm `sin² θ_C` & positivity | `frankTammSpectral_eq_sin_sq`, `frankTammSpectral_pos_iff` | proved |
| Monotonicity in `v` and `n(ω)` | `frankTammSpectral_mono_v`, `frankTammSpectral_mono_n` | proved |
| Integrated energy loss & photon yield | `frankTamm_integrated_energy`, `frankTamm_photon_yield` | proved |
| Wavelength / fine-structure yield | `frankTamm_photon_yield_wavelength` | proved |
| UV divergence without dispersion | `frankTamm_requires_dispersion` | proved |
| Quantum Cherenkov recoil formula | `quantum_cherenkov_cos` | proved |
| Classical Frank–Tamm limit (`ℏ → 0`) | `quantumCherenkovCos_tendsto_classical` | proved |
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SovietLean.TammFrank1937

/-! ## Section 1: Cherenkov Kinematic Threshold & Emission Angle (1937, §1) -/

/-- Cosine of the Cherenkov emission angle `cos θ_C = 1 / (β n)` for dimensionless particle speed
`β = v / c` and medium refractive index `n` (Tamm & Frank 1937, §1, Eq. (1)). -/
noncomputable def cherenkovCos (β n : ℝ) : ℝ :=
  (β * n)⁻¹

/-- Cherenkov emission angle `θ_C = arccos(1 / (β n))` between the particle velocity and the
emitted wavevector (Tamm & Frank 1937, §1, Eq. (1)). -/
noncomputable def cherenkovAngle (β n : ℝ) : ℝ :=
  Real.arccos (cherenkovCos β n)

/-- Cherenkov kinematic threshold equivalence (Tamm & Frank 1937, §1): for `c > 0` and `n > 0`,
`β n > 1` holds iff the particle speed `v` exceeds the phase velocity `c / n` of light in the
medium, and equivalently iff `cherenkovCos (v / c) n ∈ (0, 1)`. -/
theorem cherenkov_threshold_iff {v c n : ℝ} (hc : 0 < c) (hn : 0 < n) :
    ((v / c) * n > 1 ↔ v > c / n) ∧
    (cherenkovCos (v / c) n ∈ Set.Ioo 0 1 ↔ (v / c) * n > 1) := by
  constructor
  · rw [gt_iff_lt, gt_iff_lt, div_mul_eq_mul_div, one_lt_div hc, div_lt_iff₀ hn]
  · unfold cherenkovCos
    constructor
    · rintro ⟨h0, h1⟩
      have hpos : 0 < (v / c) * n := inv_pos.mp h0
      exact (inv_lt_one_iff₀.mp h1).resolve_left (not_le_of_gt hpos)
    · intro hgt
      have hpos : 0 < (v / c) * n := lt_trans zero_lt_one hgt
      exact ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hgt⟩

/-- Impossibility of Cherenkov radiation in vacuum or any medium with `n ≤ 1`: a subluminal
particle (`0 < v < c`) always satisfies `(v / c) * n < 1`. -/
theorem cherenkov_vacuum_impossible {v c n : ℝ} (hv0 : 0 < v) (hvc : v < c) (hn : n ≤ 1) :
    (v / c) * n < 1 := by
  have hc : 0 < c := lt_trans hv0 hvc
  have hβ0 : 0 < v / c := div_pos hv0 hc
  have hβ1 : v / c < 1 := (div_lt_one hc).mpr hvc
  calc
    (v / c) * n ≤ (v / c) * 1 := mul_le_mul_of_nonneg_left hn (le_of_lt hβ0)
    _ = v / c := mul_one _
    _ < 1 := hβ1

/-- Above the Cherenkov threshold (`β n > 1`), the emission angle `θ_C` lies strictly in
`(0, π / 2)` and satisfies `cos θ_C = 1 / (β n)` and `sin² θ_C = 1 - 1 / (β n)²`. -/
theorem cherenkovAngle_mem_Ioo {β n : ℝ} (hbn : 1 < β * n) :
    cherenkovAngle β n ∈ Set.Ioo 0 (Real.pi / 2) ∧
    Real.cos (cherenkovAngle β n) = 1 / (β * n) ∧
    Real.sin (cherenkovAngle β n) ^ 2 = 1 - 1 / (β * n) ^ 2 := by
  have hpos : 0 < β * n := lt_trans zero_lt_one hbn
  have hc0 : 0 < cherenkovCos β n := inv_pos.mpr hpos
  have hc1 : cherenkovCos β n < 1 := inv_lt_one_of_one_lt₀ hbn
  have hcm1 : -1 ≤ cherenkovCos β n := by linarith
  have hcos : Real.cos (cherenkovAngle β n) = 1 / (β * n) := by
    unfold cherenkovAngle
    rw [Real.cos_arccos hcm1 (le_of_lt hc1)]
    unfold cherenkovCos
    rw [one_div]
  have hmem : cherenkovAngle β n ∈ Set.Ioo 0 (Real.pi / 2) := by
    unfold cherenkovAngle
    exact ⟨Real.arccos_pos.mpr hc1, Real.arccos_lt_pi_div_two.mpr hc0⟩
  have hsin2 : Real.sin (cherenkovAngle β n) ^ 2 = 1 - 1 / (β * n) ^ 2 := by
    rw [Real.sin_sq, hcos, div_pow, one_pow]
  exact ⟨hmem, hcos, hsin2⟩

/-- Exact formula `sin θ_C = √(1 - 1 / (β n)²)` above the Cherenkov threshold (`β n > 1`). -/
theorem cherenkovAngle_sin_eq_sqrt {β n : ℝ} (hbn : 1 < β * n) :
    Real.sin (cherenkovAngle β n) = Real.sqrt (1 - 1 / (β * n) ^ 2) := by
  have ⟨hmem, _, hsin2⟩ := cherenkovAngle_mem_Ioo hbn
  have hsin_nonneg : 0 ≤ Real.sin (cherenkovAngle β n) :=
    le_of_lt (Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_trans hmem.2 (half_lt_self Real.pi_pos)))
  rw [← hsin2, Real.sqrt_sq hsin_nonneg]

/-- Strict monotonicity of the Cherenkov emission angle in the particle speed `β`: faster particles
above threshold emit at a strictly wider angle `θ_C`. -/
theorem cherenkovAngle_strictMono_beta {β₁ β₂ n : ℝ} (hn : 0 < n) (h1 : 1 ≤ β₁ * n)
    (hlt : β₁ < β₂) : cherenkovAngle β₁ n < cherenkovAngle β₂ n := by
  have hp1 : 0 < β₁ * n := lt_of_lt_of_le zero_lt_one h1
  have hmul : β₁ * n < β₂ * n := mul_lt_mul_of_pos_right hlt hn
  have hp2 : 0 < β₂ * n := lt_trans hp1 hmul
  have hinv : (β₂ * n)⁻¹ < (β₁ * n)⁻¹ := inv_strictAnti₀ hp1 hmul
  have hc1_le : (β₁ * n)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hc2_ge : -1 ≤ (β₂ * n)⁻¹ := by
    have : 0 < (β₂ * n)⁻¹ := inv_pos.mpr hp2
    linarith
  have hc1_ge : -1 ≤ (β₁ * n)⁻¹ := le_trans hc2_ge (le_of_lt hinv)
  have hc2_le : (β₂ * n)⁻¹ ≤ 1 := le_trans (le_of_lt hinv) hc1_le
  exact Real.strictAntiOn_arccos ⟨hc2_ge, hc2_le⟩ ⟨hc1_ge, hc1_le⟩ hinv

/-- Strict monotonicity of the Cherenkov emission angle in the refractive index `n`: optically
denser media produce a strictly wider emission cone. -/
theorem cherenkovAngle_strictMono_n {β n₁ n₂ : ℝ} (hβ : 0 < β) (h1 : 1 ≤ β * n₁)
    (hlt : n₁ < n₂) : cherenkovAngle β n₁ < cherenkovAngle β n₂ := by
  have hp1 : 0 < β * n₁ := lt_of_lt_of_le zero_lt_one h1
  have hmul : β * n₁ < β * n₂ := mul_lt_mul_of_pos_left hlt hβ
  have hp2 : 0 < β * n₂ := lt_trans hp1 hmul
  have hinv : (β * n₂)⁻¹ < (β * n₁)⁻¹ := inv_strictAnti₀ hp1 hmul
  have hc1_le : (β * n₁)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hc2_ge : -1 ≤ (β * n₂)⁻¹ := by
    have : 0 < (β * n₂)⁻¹ := inv_pos.mpr hp2
    linarith
  have hc1_ge : -1 ≤ (β * n₁)⁻¹ := le_trans hc2_ge (le_of_lt hinv)
  have hc2_le : (β * n₂)⁻¹ ≤ 1 := le_trans (le_of_lt hinv) hc1_le
  exact Real.strictAntiOn_arccos ⟨hc2_ge, hc2_le⟩ ⟨hc1_ge, hc1_le⟩ hinv

/-- Threshold limit: as the particle speed approaches the phase velocity from above
(`β → (1 / n)⁺`), the Cherenkov cone closes smoothly to zero (`θ_C → 0`). -/
theorem cherenkovAngle_threshold_limit {n : ℝ} (hn : 0 < n) :
    Tendsto (fun β => cherenkovAngle β n) (𝓝[>] (1 / n)) (𝓝 0) := by
  have hmul : Tendsto (fun β => β * n) (𝓝 (1 / n)) (𝓝 1) := by
    have hmul0 : Tendsto (fun β : ℝ => β * n) (𝓝 (1 / n)) (𝓝 ((1 / n) * n)) :=
      tendsto_id.mul_const n
    rwa [one_div_mul_cancel (ne_of_gt hn)] at hmul0
  have hinv : Tendsto (fun β => cherenkovCos β n) (𝓝 (1 / n)) (𝓝 1) := by
    simpa [cherenkovCos] using hmul.inv₀ one_ne_zero
  have harc : Tendsto (fun β => cherenkovAngle β n) (𝓝 (1 / n)) (𝓝 0) := by
    simpa [cherenkovAngle, Function.comp_def, Real.arccos_one] using
      (Real.continuous_arccos.tendsto 1).comp hinv
  exact harc.mono_left nhdsWithin_le_nhds

/-- Ultrarelativistic limit: as `β → 1⁻`, the Cherenkov angle approaches its maximum possible value
`arccos(1 / n)` for a medium of refractive index `n > 0`. -/
theorem cherenkovAngle_ultrarelativistic_limit {n : ℝ} (hn : 0 < n) :
    Tendsto (fun β => cherenkovAngle β n) (𝓝[<] 1) (𝓝 (Real.arccos (1 / n))) := by
  have hmul : Tendsto (fun β => β * n) (𝓝 1) (𝓝 n) := by
    simpa using (tendsto_id : Tendsto (fun β : ℝ => β) (𝓝 (1 : ℝ)) (𝓝 1)).mul_const n
  have hinv : Tendsto (fun β => cherenkovCos β n) (𝓝 1) (𝓝 (1 / n)) := by
    simpa [cherenkovCos, one_div] using hmul.inv₀ (ne_of_gt hn)
  have harc : Tendsto (fun β => cherenkovAngle β n) (𝓝 1) (𝓝 (Real.arccos (1 / n))) := by
    simpa [cherenkovAngle, Function.comp_def] using
      (Real.continuous_arccos.tendsto (1 / n)).comp hinv
  exact harc.mono_left nhdsWithin_le_nhds

/-! ## Section 2: Exact 3D Huygens–Cherenkov Wavefront Envelope Cone Geometry (1937, §1) -/

/-- Signed squared distance from a cylindrical point `(ρ, z)` at `t = 0` to the spherical Huygens
wavefront emitted at past time `-τ` (`τ > 0`) from `(0, 0, -v τ)` with radius `(c / n) τ`:
`F(τ) = ρ² + (z + v τ)² - ((c / n) τ)²`. -/
noncomputable def wavefrontDistSq (v c n τ ρ z : ℝ) : ℝ :=
  ρ ^ 2 + (z + v * τ) ^ 2 - (c / n * τ) ^ 2

/-- Time derivative `∂F/∂τ = 2 v (z + v τ) - 2 (c / n)² τ` of `wavefrontDistSq` with respect to
the emission delay `τ`. -/
noncomputable def wavefrontDistSqDeriv (v c n τ z : ℝ) : ℝ :=
  2 * v * (z + v * τ) - 2 * (c / n) ^ 2 * τ

/-- Exact derivative of the Huygens wavefront function `τ ↦ wavefrontDistSq v c n τ ρ z`. -/
theorem hasDerivAt_wavefrontDistSq (v c n τ ρ z : ℝ) :
    HasDerivAt (fun t => wavefrontDistSq v c n t ρ z) (wavefrontDistSqDeriv v c n τ z) τ := by
  have h1 : HasDerivAt (fun t => z + v * t) v τ := by
    simpa using ((hasDerivAt_id τ).const_mul v).const_add z
  have h2 : HasDerivAt (fun t => (z + v * t) ^ 2) (2 * (z + v * τ) * v) τ := by
    simpa [pow_one] using h1.fun_pow 2
  have h3 : HasDerivAt (fun t => c / n * t) (c / n) τ := by
    simpa using (hasDerivAt_id τ).const_mul (c / n)
  have h4 : HasDerivAt (fun t => (c / n * t) ^ 2) (2 * (c / n * τ) * (c / n)) τ := by
    simpa [pow_one] using h3.fun_pow 2
  have h5 : HasDerivAt (fun t => ρ ^ 2 + (z + v * t) ^ 2 - (c / n * t) ^ 2)
      (2 * (z + v * τ) * v - 2 * (c / n * τ) * (c / n)) τ :=
    (h2.const_add (ρ ^ 2)).sub h4
  unfold wavefrontDistSq wavefrontDistSqDeriv
  convert h5 using 1
  ring

/-- Exact 3D Huygens–Cherenkov envelope existence theorem (Tamm & Frank 1937, §1):
for `v, c, n, ρ > 0`, a positive emission delay `τ > 0` solving the envelope equations `F(τ) = 0`
and `∂F/∂τ = 0` exists if and only if the particle is superluminal (`v > c / n`), the point lies
behind the particle (`z < 0`), and `(ρ, z)` lies on the exact Mach–Cherenkov cone
`ρ / (-z) = 1 / √((v n / c)² - 1)`. -/
theorem huygens_envelope_exists_iff {v c n ρ z : ℝ}
    (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) (hρ : 0 < ρ) :
    (∃ τ > 0, wavefrontDistSq v c n τ ρ z = 0 ∧
      HasDerivAt (fun t => wavefrontDistSq v c n t ρ z) 0 τ) ↔
    (v > c / n ∧ z < 0 ∧ ρ / (-z) = 1 / Real.sqrt ((v * n / c) ^ 2 - 1)) := by
  have hcn : 0 < c / n := div_pos hc hn
  constructor
  · rintro ⟨τ, hτ, hF, hd⟩
    have hderiv_eq : wavefrontDistSqDeriv v c n τ z = 0 :=
      (hasDerivAt_wavefrontDistSq v c n τ ρ z).unique hd
    have hlin : (v ^ 2 - (c / n) ^ 2) * τ + v * z = 0 := by
      unfold wavefrontDistSqDeriv at hderiv_eq
      linarith
    have hF_exp : (v ^ 2 - (c / n) ^ 2) * τ ^ 2 + 2 * v * z * τ + (ρ ^ 2 + z ^ 2) = 0 := by
      unfold wavefrontDistSq at hF
      linarith
    have hred : ρ ^ 2 + z ^ 2 + v * z * τ = 0 := by
      have hid : (v ^ 2 - (c / n) ^ 2) * τ ^ 2 + 2 * v * z * τ + (ρ ^ 2 + z ^ 2) =
          τ * ((v ^ 2 - (c / n) ^ 2) * τ + v * z) + (ρ ^ 2 + z ^ 2 + v * z * τ) := by ring
      rw [hlin, mul_zero, zero_add] at hid
      linarith
    have helim : (v ^ 2 - (c / n) ^ 2) * ρ ^ 2 - (c / n) ^ 2 * z ^ 2 = 0 := by
      have hmul : (v ^ 2 - (c / n) ^ 2) * (ρ ^ 2 + z ^ 2 + v * z * τ) -
          v * z * ((v ^ 2 - (c / n) ^ 2) * τ + v * z) =
          (v ^ 2 - (c / n) ^ 2) * ρ ^ 2 - (c / n) ^ 2 * z ^ 2 := by ring
      rw [hred, hlin] at hmul
      linarith
    have hv_gt : c / n < v := by
      by_contra hle
      push Not at hle
      have hsq : v ^ 2 - (c / n) ^ 2 ≤ 0 := by nlinarith
      have hρ2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ
      have hcn2 : 0 < (c / n) ^ 2 := sq_pos_of_pos hcn
      have hz2 : 0 ≤ z ^ 2 := sq_nonneg z
      rcases lt_or_eq_of_le hsq with hlt | heq
      · nlinarith
      · have hz0 : z = 0 := by nlinarith
        rw [hz0] at hred
        nlinarith
    have hdiff_pos : 0 < v ^ 2 - (c / n) ^ 2 := by nlinarith
    have hz_neg : z < 0 := by nlinarith
    have hnz_pos : 0 < -z := neg_pos.mpr hz_neg
    have hratio_sq : ((v * n / c) ^ 2 - 1) * (ρ / (-z)) ^ 2 = 1 := by
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have hn_ne : n ≠ 0 := ne_of_gt hn
      have hz_ne : z ≠ 0 := ne_of_lt hz_neg
      have helim' : (v ^ 2 * n ^ 2 - c ^ 2) * ρ ^ 2 = c ^ 2 * z ^ 2 := by
        have h1 : (v ^ 2 - (c / n) ^ 2) * ρ ^ 2 = (c / n) ^ 2 * z ^ 2 := by linarith
        have h2 := congrArg (fun x => x * n ^ 2) h1
        field_simp [hn_ne] at h2
        linarith
      simp only [div_pow, neg_sq]
      field_simp [hc_ne, hz_ne]
      linarith
    have hrad_pos : 0 < (v * n / c) ^ 2 - 1 := by
      have h1 : 1 < v * n / c := by
        rw [one_lt_div hc]
        exact (div_lt_iff₀ hn).mp hv_gt
      nlinarith
    have hsqrt_pos : 0 < Real.sqrt ((v * n / c) ^ 2 - 1) := Real.sqrt_pos.mpr hrad_pos
    have hcone : ρ / (-z) = 1 / Real.sqrt ((v * n / c) ^ 2 - 1) := by
      have hsq_eq : (ρ / (-z)) ^ 2 = (1 / Real.sqrt ((v * n / c) ^ 2 - 1)) ^ 2 := by
        rw [one_div_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
        have hrad_ne : (v * n / c) ^ 2 - 1 ≠ 0 := ne_of_gt hrad_pos
        exact eq_one_div_of_mul_eq_one_right hratio_sq
      have hLHS_nonneg : 0 ≤ ρ / (-z) := le_of_lt (div_pos hρ hnz_pos)
      have hRHS_nonneg : 0 ≤ 1 / Real.sqrt ((v * n / c) ^ 2 - 1) :=
        le_of_lt (one_div_pos.mpr hsqrt_pos)
      nlinarith
    exact ⟨hv_gt, hz_neg, hcone⟩
  · rintro ⟨hv_gt, hz_neg, hcone⟩
    have hdiff_pos : 0 < v ^ 2 - (c / n) ^ 2 := by nlinarith
    have hnz_pos : 0 < -z := neg_pos.mpr hz_neg
    have hvn_gt : c < v * n := (div_lt_iff₀ hn).mp hv_gt
    have hvnc_pos : 0 < v ^ 2 * n ^ 2 - c ^ 2 := by nlinarith
    have hvnc_ne : v ^ 2 * n ^ 2 - c ^ 2 ≠ 0 := ne_of_gt hvnc_pos
    refine ⟨-v * z / (v ^ 2 - (c / n) ^ 2), ?_, ?_, ?_⟩
    · exact div_pos (by nlinarith) hdiff_pos
    · have hrad_pos : 0 < (v * n / c) ^ 2 - 1 := by
        have h1 : 1 < v * n / c := (one_lt_div hc).mpr hvn_gt
        nlinarith
      have hρsq : ρ ^ 2 = z ^ 2 / ((v * n / c) ^ 2 - 1) := by
        have hsq := congrArg (fun x => x ^ 2) hcone
        rw [div_pow, neg_sq, one_div_pow, Real.sq_sqrt (le_of_lt hrad_pos)] at hsq
        have hz2_ne : z ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_lt hz_neg)
        have hrad_ne : (v * n / c) ^ 2 - 1 ≠ 0 := ne_of_gt hrad_pos
        exact (div_eq_iff hz2_ne).mp hsq |>.trans (by ring)
      have hc_ne : c ≠ 0 := ne_of_gt hc
      have hn_ne : n ≠ 0 := ne_of_gt hn
      have hdiff_ne : v ^ 2 - (c / n) ^ 2 ≠ 0 := ne_of_gt hdiff_pos
      have hrad_ne : (v * n / c) ^ 2 - 1 ≠ 0 := ne_of_gt hrad_pos
      unfold wavefrontDistSq
      rw [hρsq]
      field_simp [hc_ne, hn_ne, hdiff_ne, hrad_ne, hvnc_ne]
      ring
    · convert hasDerivAt_wavefrontDistSq v c n (-v * z / (v ^ 2 - (c / n) ^ 2)) ρ z using 1
      unfold wavefrontDistSqDeriv
      have hn_ne : n ≠ 0 := ne_of_gt hn
      have hdiff_ne : v ^ 2 - (c / n) ^ 2 ≠ 0 := ne_of_gt hdiff_pos
      field_simp [hn_ne, hdiff_ne, hvnc_ne]
      ring

/-- Exact equivalence between the Huygens envelope cone geometry and the Cherenkov angle `θ_C`:
the cone slope `ρ / (-z)` equals `cot θ_C = tan α` where `α = π/2 - θ_C` is the half-aperture
angle with `sin α = c / (n v)`, and the cone surface satisfies `ρ sin θ_C + z cos θ_C = 0`
(so its outward normal makes exact angle `θ_C` with the `+z` velocity axis). -/
theorem huygens_cone_angle_eq_cherenkov {v c n ρ z : ℝ}
    (hv : 0 < v) (hc : 0 < c) (hn : 0 < n)
    (hcone : v > c / n ∧ z < 0 ∧ ρ / (-z) = 1 / Real.sqrt ((v * n / c) ^ 2 - 1)) :
    let θ := cherenkovAngle (v / c) n
    let α := Real.pi / 2 - θ
    ρ / (-z) = Real.cos θ / Real.sin θ ∧
    ρ / (-z) = Real.tan α ∧
    Real.sin α = c / (n * v) ∧
    ρ * Real.sin θ + z * Real.cos θ = 0 := by
  rcases hcone with ⟨hv_gt, hz_neg, hslope⟩
  have hbn : 1 < (v / c) * n := (cherenkov_threshold_iff hc hn).1.mpr hv_gt
  have ⟨hmem, hcos, _⟩ := cherenkovAngle_mem_Ioo hbn
  have hsin : Real.sin (cherenkovAngle (v / c) n) = Real.sqrt (1 - 1 / ((v / c) * n) ^ 2) :=
    cherenkovAngle_sin_eq_sqrt hbn
  have hsin_pos : 0 < Real.sin (cherenkovAngle (v / c) n) :=
    Real.sin_pos_of_pos_of_lt_pi hmem.1 (lt_trans hmem.2 (half_lt_self Real.pi_pos))
  have hbn_eq : (v / c) * n = v * n / c := div_mul_eq_mul_div v c n
  have hbn_pos : 0 < v * n / c := by
    rw [← hbn_eq]
    exact lt_trans zero_lt_one hbn
  have hcot : Real.cos (cherenkovAngle (v / c) n) / Real.sin (cherenkovAngle (v / c) n) =
      1 / Real.sqrt ((v * n / c) ^ 2 - 1) := by
    rw [hcos, hsin, hbn_eq]
    have hrad : 0 ≤ (v * n / c) ^ 2 - 1 := by
      have : 1 < v * n / c := by rwa [← hbn_eq]
      nlinarith
    have hsq : 1 - 1 / (v * n / c) ^ 2 = ((v * n / c) ^ 2 - 1) / (v * n / c) ^ 2 := by
      field_simp [ne_of_gt hbn_pos]
    rw [hsq, Real.sqrt_div hrad, Real.sqrt_sq (le_of_lt hbn_pos)]
    field_simp [ne_of_gt hbn_pos]
  have h1 : ρ / (-z) = Real.cos (cherenkovAngle (v / c) n) /
      Real.sin (cherenkovAngle (v / c) n) := hslope.trans hcot.symm
  have h2 : ρ / (-z) = Real.tan (Real.pi / 2 - cherenkovAngle (v / c) n) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub]
    exact h1
  have h3 : Real.sin (Real.pi / 2 - cherenkovAngle (v / c) n) = c / (n * v) := by
    rw [Real.sin_pi_div_two_sub, hcos]
    field_simp [ne_of_gt hc, ne_of_gt hn, ne_of_gt hv]
  have h4 : ρ * Real.sin (cherenkovAngle (v / c) n) +
      z * Real.cos (cherenkovAngle (v / c) n) = 0 := by
    have hnz_ne : -z ≠ 0 := ne_of_gt (neg_pos.mpr hz_neg)
    have hsin_ne : Real.sin (cherenkovAngle (v / c) n) ≠ 0 := ne_of_gt hsin_pos
    have hcross : ρ * Real.sin (cherenkovAngle (v / c) n) =
        Real.cos (cherenkovAngle (v / c) n) * (-z) :=
      (div_eq_div_iff hnz_ne hsin_ne).mp h1
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-- Open spherical wavefront ball at `t = 0` emitted at past time `-τ` (`τ ≥ 0`), represented in
cylindrical coordinates `(ρ, z)`. -/
def wavefrontBall (v c n τ : ℝ) : Set (ℝ × ℝ) :=
  {p | wavefrontDistSq v c n τ p.1 p.2 < 0}

/-- Subluminal wavefront nesting (Tamm & Frank 1937, §1): when `0 ≤ v ≤ c / n`, the open spherical
wavefronts emitted at earlier times strictly contain those emitted at later times
(`τ₁ < τ₂ ⇒ ball(τ₁) ⊂ ball(τ₂)`), precluding any constructive envelope cone. -/
theorem subluminal_wavefronts_nested {v c n τ₁ τ₂ : ℝ}
    (hv0 : 0 ≤ v) (hv : v ≤ c / n) (hc : 0 < c) (hn : 0 < n)
    (hτ₁ : 0 ≤ τ₁) (hτ : τ₁ < τ₂) :
    wavefrontBall v c n τ₁ ⊂ wavefrontBall v c n τ₂ := by
  have hcn : 0 < c / n := div_pos hc hn
  rw [Set.ssubset_iff_subset_ne]
  constructor
  · rintro ⟨ρ, z⟩ hp
    change wavefrontDistSq v c n τ₁ ρ z < 0 at hp
    change wavefrontDistSq v c n τ₂ ρ z < 0
    unfold wavefrontDistSq at hp ⊢
    set a := z + v * τ₁
    set d := v * (τ₂ - τ₁)
    set r₁ := (c / n) * τ₁
    set Δr := (c / n) * (τ₂ - τ₁)
    have hr₁ : 0 ≤ r₁ := mul_nonneg (le_of_lt hcn) hτ₁
    have hd0 : 0 ≤ d := mul_nonneg hv0 (sub_nonneg.mpr (le_of_lt hτ))
    have hd_le : d ≤ Δr := mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr (le_of_lt hτ))
    have ha_lt : a < r₁ := by nlinarith [sq_nonneg ρ]
    have hshift : z + v * τ₂ = a + d := by simp [a, d]; ring
    have hr2 : (c / n) * τ₂ = r₁ + Δr := by simp [r₁, Δr]; ring
    rw [hshift, hr2]
    nlinarith
  · intro heq
    set z₀ : ℝ := -v * τ₂ - (c / n) * ((τ₁ + τ₂) / 2)
    have hmid_gt : τ₁ < (τ₁ + τ₂) / 2 := by linarith
    have hmid_lt : (τ₁ + τ₂) / 2 < τ₂ := by linarith
    have hmid_pos : 0 < (τ₁ + τ₂) / 2 := by linarith
    have hmem2 : ((0 : ℝ), z₀) ∈ wavefrontBall v c n τ₂ := by
      change wavefrontDistSq v c n τ₂ 0 z₀ < 0
      unfold wavefrontDistSq
      have hz2 : z₀ + v * τ₂ = -((c / n) * ((τ₁ + τ₂) / 2)) := by simp [z₀]; ring
      rw [hz2]
      have hlt : (c / n) * ((τ₁ + τ₂) / 2) < (c / n) * τ₂ :=
        mul_lt_mul_of_pos_left hmid_lt hcn
      have hpos : 0 < (c / n) * ((τ₁ + τ₂) / 2) := mul_pos hcn hmid_pos
      nlinarith
    have hnot1 : ((0 : ℝ), z₀) ∉ wavefrontBall v c n τ₁ := by
      change ¬ wavefrontDistSq v c n τ₁ 0 z₀ < 0
      unfold wavefrontDistSq
      have hz1 : -(z₀ + v * τ₁) = v * (τ₂ - τ₁) + (c / n) * ((τ₁ + τ₂) / 2) := by
        simp [z₀]; ring
      have hgt : (c / n) * τ₁ < -(z₀ + v * τ₁) := by
        rw [hz1]
        have h1 : 0 ≤ v * (τ₂ - τ₁) := mul_nonneg hv0 (sub_nonneg.mpr (le_of_lt hτ))
        have h2 : (c / n) * τ₁ < (c / n) * ((τ₁ + τ₂) / 2) :=
          mul_lt_mul_of_pos_left hmid_gt hcn
        linarith
      have hnonneg : 0 ≤ (c / n) * τ₁ := mul_nonneg (le_of_lt hcn) hτ₁
      nlinarith
    rw [← heq] at hmem2
    exact hnot1 hmem2

/-! ## Section 3: Fourier–Maxwell Cylindrical Wave Equation & Radial Wavenumber Dichotomy
(1937, §2, Eqs. (3)–(9)) -/

/-- Squared radial Helmholtz wavenumber `s² = (ω / v)² ((v n / c)² - 1)` arising from Fourier
transforming Maxwell's equations in cylindrical coordinates `(ρ, φ, z)` for a charge moving
uniformly along `z = v t` (Tamm & Frank 1937, §2, Eqs. (5)–(9)). -/
noncomputable def radialWavenumberSq (ω v c n : ℝ) : ℝ :=
  (ω / v) ^ 2 * ((v * n / c) ^ 2 - 1)

/-- Axial wavevector component `k_z = ω / v` fixed by phase-matching to the moving charge
`e^{i ω (z / v - t)}`. -/
noncomputable def axialWavenumber (ω v : ℝ) : ℝ :=
  ω / v

/-- Radial wavevector component `k_ρ = s = √(s²)` in the radiative regime (`v > c / n`). -/
noncomputable def radialWavenumber (ω v c n : ℝ) : ℝ :=
  Real.sqrt (radialWavenumberSq ω v c n)

/-- Dispersion identity `s² = (n ω / c)² - (ω / v)²` linking the cylindrical radial Helmholtz
parameter directly to the medium wave operator `(∇² + n² ω² / c²)`. -/
theorem radialWavenumberSq_eq_dispersion {ω v c n : ℝ} (hv : v ≠ 0) :
    radialWavenumberSq ω v c n = (n * ω / c) ^ 2 - (ω / v) ^ 2 := by
  unfold radialWavenumberSq
  field_simp [hv]

/-- Exact evanescent-vs-radiative dichotomy for the radial Helmholtz parameter `s²` (Tamm & Frank
1937, §2): for `ω ≠ 0` and `v, c, n > 0`:
- `s² < 0 ↔ v < c / n` (evanescent modified Bessel field `K₀(|s| ρ)`, zero radiation),
- `s² = 0 ↔ v = c / n` (Cherenkov threshold),
- `s² > 0 ↔ v > c / n` (outgoing propagating cylindrical wave `H₀⁽¹⁾(s ρ)`). -/
theorem radialWavenumberSq_sign_dichotomy {ω v c n : ℝ}
    (hω : ω ≠ 0) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) :
    (radialWavenumberSq ω v c n < 0 ↔ v < c / n) ∧
    (radialWavenumberSq ω v c n = 0 ↔ v = c / n) ∧
    (radialWavenumberSq ω v c n > 0 ↔ v > c / n) := by
  have hfac : 0 < (ω / v) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hω (ne_of_gt hv))
  have hratio_pos : 0 < v * n / c := div_pos (mul_pos hv hn) hc
  have hlt_iff : v * n / c < 1 ↔ v < c / n := by
    rw [div_lt_one hc, lt_div_iff₀ hn]
  have heq_iff : v * n / c = 1 ↔ v = c / n := by
    rw [div_eq_one_iff_eq (ne_of_gt hc), eq_div_iff (ne_of_gt hn)]
  have hgt_iff : 1 < v * n / c ↔ c / n < v := by
    rw [one_lt_div hc, div_lt_iff₀ hn]
  refine ⟨?_, ?_, ?_⟩
  · unfold radialWavenumberSq
    rw [mul_neg_iff]
    constructor
    · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
      · exact hlt_iff.mp (by nlinarith)
      · linarith
    · intro hlt
      have h1 : v * n / c < 1 := hlt_iff.mpr hlt
      exact Or.inl ⟨hfac, by nlinarith⟩
  · unfold radialWavenumberSq
    rw [mul_eq_zero]
    constructor
    · rintro (h0 | h0)
      · linarith
      · exact heq_iff.mp (by nlinarith)
    · intro heq
      have h1 : v * n / c = 1 := heq_iff.mpr heq
      exact Or.inr (by nlinarith)
  · unfold radialWavenumberSq
    rw [gt_iff_lt, gt_iff_lt, mul_pos_iff]
    constructor
    · rintro (⟨_, hpos⟩ | ⟨hneg, _⟩)
      · exact hgt_iff.mp (by nlinarith)
      · linarith
    · intro hgt
      have h1 : 1 < v * n / c := hgt_iff.mpr hgt
      exact Or.inl ⟨hfac, by nlinarith⟩

/-- Exact wavevector dispersion and direction identities in the radiative regime (`v > c / n`,
`ω > 0`): the emitted wavevector `(k_ρ, k_z)` lies on the medium light cone
`k_z² + k_ρ² = (n ω / c)²`, has radial component `k_ρ = (ω / v) √((v n / c)² - 1)`, and satisfies
`k_z / |k| = 1 / (β n) = cos θ_C` and `k_ρ / |k| = sin θ_C`. -/
theorem cherenkov_wavevector_identities {ω v c n : ℝ}
    (hω : 0 < ω) (hv : 0 < v) (hc : 0 < c) (hn : 0 < n) (hth : v > c / n) :
    let kz := axialWavenumber ω v
    let kρ := radialWavenumber ω v c n
    let θ := cherenkovAngle (v / c) n
    kz ^ 2 + kρ ^ 2 = (n * ω / c) ^ 2 ∧
    kρ = (ω / v) * Real.sqrt ((v * n / c) ^ 2 - 1) ∧
    kz / Real.sqrt (kz ^ 2 + kρ ^ 2) = 1 / ((v / c) * n) ∧
    kz / Real.sqrt (kz ^ 2 + kρ ^ 2) = Real.cos θ ∧
    kρ / Real.sqrt (kz ^ 2 + kρ ^ 2) = Real.sin θ := by
  have hs2_pos : 0 < radialWavenumberSq ω v c n :=
    (radialWavenumberSq_sign_dichotomy (ne_of_gt hω) hv hc hn).2.2.mpr hth
  have hdisp : radialWavenumberSq ω v c n = (n * ω / c) ^ 2 - (ω / v) ^ 2 :=
    radialWavenumberSq_eq_dispersion (ne_of_gt hv)
  have hlight : axialWavenumber ω v ^ 2 + radialWavenumber ω v c n ^ 2 = (n * ω / c) ^ 2 := by
    unfold axialWavenumber radialWavenumber
    rw [Real.sq_sqrt (le_of_lt hs2_pos), hdisp]
    ring
  have hkrho : radialWavenumber ω v c n = (ω / v) * Real.sqrt ((v * n / c) ^ 2 - 1) := by
    unfold radialWavenumber radialWavenumberSq
    rw [Real.sqrt_mul (sq_nonneg (ω / v)), Real.sqrt_sq (le_of_lt (div_pos hω hv))]
  have hknorm : Real.sqrt (axialWavenumber ω v ^ 2 + radialWavenumber ω v c n ^ 2) = n * ω / c := by
    rw [hlight, Real.sqrt_sq (le_of_lt (div_pos (mul_pos hn hω) hc))]
  have hbn : 1 < (v / c) * n := (cherenkov_threshold_iff hc hn).1.mpr hth
  have ⟨_, hcos, _⟩ := cherenkovAngle_mem_Ioo hbn
  have hsin := cherenkovAngle_sin_eq_sqrt hbn
  have hkz_ratio : axialWavenumber ω v /
      Real.sqrt (axialWavenumber ω v ^ 2 + radialWavenumber ω v c n ^ 2) = 1 / ((v / c) * n) := by
    rw [hknorm]
    unfold axialWavenumber
    field_simp [ne_of_gt hω, ne_of_gt hv, ne_of_gt hc, ne_of_gt hn]
  have hkrho_ratio : radialWavenumber ω v c n /
      Real.sqrt (axialWavenumber ω v ^ 2 + radialWavenumber ω v c n ^ 2) =
      Real.sin (cherenkovAngle (v / c) n) := by
    rw [hknorm, hkrho, hsin]
    have hbn_pos : 0 < (v / c) * n := lt_trans zero_lt_one hbn
    have hbn_eq : (v / c) * n = v * n / c := div_mul_eq_mul_div v c n
    have hrad_nonneg : 0 ≤ (v * n / c) ^ 2 - 1 := by
      have : 1 < v * n / c := by rwa [← hbn_eq]
      nlinarith
    have hsq : 1 - 1 / ((v / c) * n) ^ 2 = ((v * n / c) ^ 2 - 1) / (v * n / c) ^ 2 := by
      rw [hbn_eq]
      field_simp [ne_of_gt (by rwa [← hbn_eq] : 0 < v * n / c)]
    rw [hsq, Real.sqrt_div hrad_nonneg,
      Real.sqrt_sq (le_of_lt (by rwa [← hbn_eq] : 0 < v * n / c))]
    field_simp [ne_of_gt hω, ne_of_gt hv, ne_of_gt hc, ne_of_gt hn]
  exact ⟨hlight, hkrho, hkz_ratio, hkz_ratio.trans hcos.symm, hkrho_ratio⟩

/-! ## Section 4: The Frank–Tamm Spectral Energy-Loss Formula (1937, §2, Eq. (14)) -/

/-- Frank–Tamm spectral energy loss per unit path length and unit angular frequency
`d²E / (dz dω)` in Gaussian CGS units (Tamm & Frank 1937, §2, Eq. (14)):
`(q² / c²) ω (1 - 1 / ((v / c) n(ω))²)` when `(v / c) n(ω) > 1`, and `0` otherwise. -/
noncomputable def frankTammSpectral (q v c : ℝ) (n : ℝ → ℝ) (ω : ℝ) : ℝ :=
  if 1 < (v / c) * n ω then
    (q ^ 2 / c ^ 2) * ω * (1 - 1 / ((v / c) * n ω) ^ 2)
  else 0

/-- Above the Cherenkov threshold at frequency `ω`, the Frank–Tamm spectral density equals
`(q² / c²) ω sin² θ_C(ω)`. -/
theorem frankTammSpectral_eq_sin_sq {q v c : ℝ} {n : ℝ → ℝ} {ω : ℝ}
    (hth : 1 < (v / c) * n ω) :
    frankTammSpectral q v c n ω =
      (q ^ 2 / c ^ 2) * ω * Real.sin (cherenkovAngle (v / c) (n ω)) ^ 2 := by
  simp only [frankTammSpectral, hth, ↓reduceIte, (cherenkovAngle_mem_Ioo hth).2.2]

/-- The Frank–Tamm spectral energy-loss density is nonnegative for all `ω ≥ 0`. -/
theorem frankTammSpectral_nonneg {q v c : ℝ} {n : ℝ → ℝ} {ω : ℝ} (hω : 0 ≤ ω) :
    0 ≤ frankTammSpectral q v c n ω := by
  unfold frankTammSpectral
  split_ifs with hth
  · have hsq : 1 < ((v / c) * n ω) ^ 2 := by nlinarith
    have hfac : 0 < 1 - 1 / ((v / c) * n ω) ^ 2 := by
      have : 1 / ((v / c) * n ω) ^ 2 < 1 := (div_lt_one (lt_trans zero_lt_one hsq)).mpr hsq
      linarith
    exact mul_nonneg (mul_nonneg (div_nonneg (sq_nonneg q) (sq_nonneg c)) hω) (le_of_lt hfac)
  · exact le_rfl

/-- Strict positivity criterion for the Frank–Tamm spectrum: for a nonzero charge `q ≠ 0`, `c > 0`,
and positive frequency `ω > 0`, Cherenkov radiation is emitted at frequency `ω` if and only if
`v n(ω) > c`. -/
theorem frankTammSpectral_pos_iff {q v c : ℝ} {n : ℝ → ℝ} {ω : ℝ}
    (hq : q ≠ 0) (hc : 0 < c) (hω : 0 < ω) :
    0 < frankTammSpectral q v c n ω ↔ v * n ω > c := by
  have hcond : 1 < (v / c) * n ω ↔ v * n ω > c := by
    rw [gt_iff_lt, div_mul_eq_mul_div, one_lt_div hc]
  unfold frankTammSpectral
  split_ifs with hth
  · have hsq : 1 < ((v / c) * n ω) ^ 2 := by nlinarith
    have hfac : 0 < 1 - 1 / ((v / c) * n ω) ^ 2 := by
      have : 1 / ((v / c) * n ω) ^ 2 < 1 := (div_lt_one (lt_trans zero_lt_one hsq)).mpr hsq
      linarith
    have hpos : 0 < (q ^ 2 / c ^ 2) * ω * (1 - 1 / ((v / c) * n ω) ^ 2) :=
      mul_pos (mul_pos (div_pos (sq_pos_of_ne_zero hq) (sq_pos_of_pos hc)) hω) hfac
    exact ⟨fun _ => hcond.mp hth, fun _ => hpos⟩
  · exact ⟨fun h => absurd h (lt_irrefl 0), fun h => absurd (hcond.mpr h) hth⟩

/-- Monotonicity of the Frank–Tamm spectral density in the particle velocity `v`. -/
theorem frankTammSpectral_mono_v {q v₁ v₂ c : ℝ} {n : ℝ → ℝ} {ω : ℝ}
    (hc : 0 < c) (hn : 0 < n ω) (hω : 0 ≤ ω) (hv : v₁ ≤ v₂) :
    frankTammSpectral q v₁ c n ω ≤ frankTammSpectral q v₂ c n ω := by
  by_cases h1 : 1 < (v₁ / c) * n ω
  · have hle : (v₁ / c) * n ω ≤ (v₂ / c) * n ω :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv (le_of_lt hc)) (le_of_lt hn)
    have h2 : 1 < (v₂ / c) * n ω := lt_of_lt_of_le h1 hle
    simp only [frankTammSpectral, h1, h2, ↓reduceIte]
    have hp1 : 0 < ((v₁ / c) * n ω) ^ 2 := sq_pos_of_pos (lt_trans zero_lt_one h1)
    have hsq : ((v₁ / c) * n ω) ^ 2 ≤ ((v₂ / c) * n ω) ^ 2 := by nlinarith
    have hinv : 1 / ((v₂ / c) * n ω) ^ 2 ≤ 1 / ((v₁ / c) * n ω) ^ 2 :=
      one_div_le_one_div_of_le hp1 hsq
    have hfac : 1 - 1 / ((v₁ / c) * n ω) ^ 2 ≤ 1 - 1 / ((v₂ / c) * n ω) ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left hfac
      (mul_nonneg (div_nonneg (sq_nonneg q) (sq_nonneg c)) hω)
  · simp only [frankTammSpectral, h1, ↓reduceIte]
    exact frankTammSpectral_nonneg hω

/-- Monotonicity of the Frank–Tamm spectral density in the refractive index `n(ω)`. -/
theorem frankTammSpectral_mono_n {q v c : ℝ} {n₁ n₂ : ℝ → ℝ} {ω : ℝ}
    (hv : 0 < v) (hc : 0 < c) (hω : 0 ≤ ω) (hn : n₁ ω ≤ n₂ ω) :
    frankTammSpectral q v c n₁ ω ≤ frankTammSpectral q v c n₂ ω := by
  by_cases h1 : 1 < (v / c) * n₁ ω
  · have hle : (v / c) * n₁ ω ≤ (v / c) * n₂ ω :=
      mul_le_mul_of_nonneg_left hn (le_of_lt (div_pos hv hc))
    have h2 : 1 < (v / c) * n₂ ω := lt_of_lt_of_le h1 hle
    simp only [frankTammSpectral, h1, h2, ↓reduceIte]
    have hp1 : 0 < ((v / c) * n₁ ω) ^ 2 := sq_pos_of_pos (lt_trans zero_lt_one h1)
    have hsq : ((v / c) * n₁ ω) ^ 2 ≤ ((v / c) * n₂ ω) ^ 2 := by nlinarith
    have hinv : 1 / ((v / c) * n₂ ω) ^ 2 ≤ 1 / ((v / c) * n₁ ω) ^ 2 :=
      one_div_le_one_div_of_le hp1 hsq
    have hfac : 1 - 1 / ((v / c) * n₁ ω) ^ 2 ≤ 1 - 1 / ((v / c) * n₂ ω) ^ 2 := by linarith
    exact mul_le_mul_of_nonneg_left hfac
      (mul_nonneg (div_nonneg (sq_nonneg q) (sq_nonneg c)) hω)
  · simp only [frankTammSpectral, h1, ↓reduceIte]
    exact frankTammSpectral_nonneg hω

/-- Exact integrated Cherenkov energy loss per unit path length over a transparent frequency band
`[ω₁, ω₂]` of constant refractive index `n₀` above threshold (`(v / c) n₀ > 1`):
`dE / dz = (q² / (2 c²)) (ω₂² - ω₁²) (1 - 1 / ((v / c) n₀)²)`. -/
theorem frankTamm_integrated_energy {q v c n₀ ω₁ ω₂ : ℝ} (hth : 1 < (v / c) * n₀) :
    ∫ ω in ω₁..ω₂, frankTammSpectral q v c (fun _ => n₀) ω =
      (q ^ 2 / (2 * c ^ 2)) * (ω₂ ^ 2 - ω₁ ^ 2) * (1 - 1 / ((v / c) * n₀) ^ 2) := by
  have heq : (fun ω => frankTammSpectral q v c (fun _ => n₀) ω) =
      fun ω => ((q ^ 2 / c ^ 2) * (1 - 1 / ((v / c) * n₀) ^ 2)) * ω := by
    ext ω
    simp only [frankTammSpectral, hth, ↓reduceIte]
    ring
  have hid : ∫ ω in ω₁..ω₂, ω = (ω₂ ^ 2 - ω₁ ^ 2) / 2 := by
    have hderiv : ∀ x ∈ Set.uIcc ω₁ ω₂, HasDerivAt (fun t : ℝ => t ^ 2 / 2) x x := by
      intro x _
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
        simpa [pow_one] using (hasDerivAt_id x).fun_pow 2
      simpa using hsq.div_const 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuous_id.intervalIntegrable ω₁ ω₂)]
    ring
  rw [heq, intervalIntegral.integral_const_mul, hid]
  ring

/-- Exact Cherenkov photon yield per unit path length over a transparent frequency band `[ω₁, ω₂]`
(`0 < ω₁ ≤ ω₂`) of constant refractive index `n₀` above threshold:
`dN / dz = ∫_{ω₁}^{ω₂} (1 / (ℏ ω)) (d²E / (dz dω)) dω = (q² / (ℏ c²)) (ω₂ - ω₁) (1 - 1 / (β n₀)²)`.
Because `dN / (dz dω)` is flat in frequency `ω`, the intensity per unit wavelength scales as
`∝ 1 / λ³` (and photon number as `∝ 1 / λ²`), explaining the characteristic blue glow of Cherenkov
radiation. -/
theorem frankTamm_photon_yield {q v c n₀ ℏ ω₁ ω₂ : ℝ}
    (hℏ : ℏ ≠ 0) (hω₁ : 0 < ω₁) (hω : ω₁ ≤ ω₂) (hth : 1 < (v / c) * n₀) :
    ∫ ω in ω₁..ω₂, frankTammSpectral q v c (fun _ => n₀) ω / (ℏ * ω) =
      (q ^ 2 / (ℏ * c ^ 2)) * (ω₂ - ω₁) * (1 - 1 / ((v / c) * n₀) ^ 2) := by
  have hcongr : Set.EqOn
      (fun ω => frankTammSpectral q v c (fun _ => n₀) ω / (ℏ * ω))
      (fun _ => (q ^ 2 / (ℏ * c ^ 2)) * (1 - 1 / ((v / c) * n₀) ^ 2))
      (Set.uIcc ω₁ ω₂) := by
    intro ω hωmem
    rw [Set.uIcc_of_le hω] at hωmem
    have hω_ne : ω ≠ 0 := ne_of_gt (lt_of_lt_of_le hω₁ hωmem.1)
    dsimp only
    simp only [frankTammSpectral, hth, ↓reduceIte]
    field_simp [hℏ, hω_ne]
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Wavelength / fine-structure-constant form of the Cherenkov photon yield: over a wavelength
interval `[l₂, l₁]` (`0 < l₂ ≤ l₁`) with `ωᵢ = 2π c / lᵢ`,
`dN / dz = 2π (q² / (ℏ c)) (1 / l₂ - 1 / l₁) sin² θ_C`. -/
theorem frankTamm_photon_yield_wavelength {q v c n₀ ℏ l₁ l₂ : ℝ}
    (hc : 0 < c) (hℏ : ℏ ≠ 0) (hl₂ : 0 < l₂) (hl : l₂ ≤ l₁) (hth : 1 < (v / c) * n₀) :
    ∫ ω in (2 * Real.pi * c / l₁)..(2 * Real.pi * c / l₂),
      frankTammSpectral q v c (fun _ => n₀) ω / (ℏ * ω) =
      2 * Real.pi * (q ^ 2 / (ℏ * c)) * (1 / l₂ - 1 / l₁) *
        Real.sin (cherenkovAngle (v / c) n₀) ^ 2 := by
  have hl₁ : 0 < l₁ := lt_of_lt_of_le hl₂ hl
  have hω₁ : 0 < 2 * Real.pi * c / l₁ := div_pos (mul_pos (mul_pos two_pos Real.pi_pos) hc) hl₁
  have hω : 2 * Real.pi * c / l₁ ≤ 2 * Real.pi * c / l₂ :=
    div_le_div_of_nonneg_left (le_of_lt (mul_pos (mul_pos two_pos Real.pi_pos) hc)) hl₂ hl
  rw [frankTamm_photon_yield hℏ hω₁ hω hth, (cherenkovAngle_mem_Ioo hth).2.2]
  field_simp [ne_of_gt hc, hℏ, ne_of_gt hl₁, ne_of_gt hl₂]

/-- Ultraviolet convergence requirement (Tamm & Frank 1937, §2): in an idealized nondispersive
medium with constant refractive index `n₀` above threshold (`(v / c) n₀ > 1`), the total Cherenkov
energy loss `∫₀^Ω (d²E / (dz dω)) dω` diverges to `+∞` as `Ω → +∞`. Realistic high-frequency
dispersion (`n(ω) → 1` as `ω → ∞`) is therefore essential for finite total energy loss. -/
theorem frankTamm_requires_dispersion {q v c n₀ : ℝ}
    (hq : q ≠ 0) (hc : 0 < c) (hth : 1 < (v / c) * n₀) :
    Tendsto (fun Ω => ∫ ω in (0 : ℝ)..Ω, frankTammSpectral q v c (fun _ => n₀) ω)
      atTop atTop := by
  have hsimp : (fun Ω => ∫ ω in (0 : ℝ)..Ω, frankTammSpectral q v c (fun _ => n₀) ω) =
      fun Ω => ((q ^ 2 / (2 * c ^ 2)) * (1 - 1 / ((v / c) * n₀) ^ 2)) * Ω ^ 2 := by
    ext Ω
    rw [frankTamm_integrated_energy hth]
    ring
  rw [hsimp]
  have hsq : 1 < ((v / c) * n₀) ^ 2 := by nlinarith
  have hfac : 0 < 1 - 1 / ((v / c) * n₀) ^ 2 := by
    have : 1 / ((v / c) * n₀) ^ 2 < 1 := (div_lt_one (lt_trans zero_lt_one hsq)).mpr hsq
    linarith
  have hC : 0 < (q ^ 2 / (2 * c ^ 2)) * (1 - 1 / ((v / c) * n₀) ^ 2) :=
    mul_pos (div_pos (sq_pos_of_ne_zero hq) (mul_pos two_pos (sq_pos_of_pos hc))) hfac
  have hpow : Tendsto (fun Ω : ℝ => Ω ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)
  exact hpow.const_mul_atTop hC

/-! ## Section 5: Relativistic Energy–Momentum Conservation & Quantum Recoil Correction
(Ginzburg 1940) -/

/-- Exact relativistic quantum Cherenkov cosine (Ginzburg 1940) for a particle of momentum `p`
and dimensionless velocity `β = p c / E` emitting a medium photon of energy `ℏ ω` and Minkowski
momentum `p_γ = n ℏ ω / c`:
`cos θ = 1 / (β n) + ℏ ω (n² - 1) / (2 p c n)`. -/
noncomputable def quantumCherenkovCos (β p c n ℏ ω : ℝ) : ℝ :=
  cherenkovCos β n + ℏ * ω * (n ^ 2 - 1) / (2 * p * c * n)

/-- Exact quantum Cherenkov angle formula from relativistic energy–momentum conservation
(Ginzburg 1940): for a relativistic particle on the mass shell `E² - p² c² = m² c⁴` emitting a
medium photon of energy `ℏ ω` and Minkowski momentum `p_γ = n ℏ ω / c` at angle `θ`, exact
conservation `E' = E - ℏ ω`, `p'² = p² + p_γ² - 2 p p_γ cos θ`, and `E'² - p'² c² = m² c⁴`
forces `cos θ = 1 / (β n) + ℏ ω (n² - 1) / (2 p c n)` with `β = p c / E`. -/
theorem quantum_cherenkov_cos {m p E c n ℏ ω p' E' cosθ : ℝ}
    (hp : 0 < p) (hE : 0 < E) (hc : 0 < c) (hn : 0 < n) (hℏ : 0 < ℏ) (hω : 0 < ω)
    (hmass : E ^ 2 - p ^ 2 * c ^ 2 = m ^ 2 * c ^ 4)
    (hmass' : E' ^ 2 - p' ^ 2 * c ^ 2 = m ^ 2 * c ^ 4)
    (hE' : E' = E - ℏ * ω)
    (hp' : p' ^ 2 = p ^ 2 + (n * ℏ * ω / c) ^ 2 - 2 * p * (n * ℏ * ω / c) * cosθ) :
    cosθ = quantumCherenkovCos (p * c / E) p c n ℏ ω := by
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hp_ne : p ≠ 0 := ne_of_gt hp
  have hE_ne : E ≠ 0 := ne_of_gt hE
  have hn_ne : n ≠ 0 := ne_of_gt hn
  have hℏ_ne : ℏ ≠ 0 := ne_of_gt hℏ
  have hω_ne : ω ≠ 0 := ne_of_gt hω
  have hdiff : E' ^ 2 - p' ^ 2 * c ^ 2 = E ^ 2 - p ^ 2 * c ^ 2 := hmass'.trans hmass.symm
  rw [hE', hp'] at hdiff
  have hlin : 2 * p * c * n * (ℏ * ω) * cosθ =
      2 * E * (ℏ * ω) + (n ^ 2 - 1) * (ℏ * ω) ^ 2 := by
    have hmul : (n * ℏ * ω / c) ^ 2 * c ^ 2 = n ^ 2 * (ℏ * ω) ^ 2 := by
      field_simp [hc_ne]
    have hmul2 : 2 * p * (n * ℏ * ω / c) * cosθ * c ^ 2 =
        2 * p * c * n * (ℏ * ω) * cosθ := by
      field_simp [hc_ne]
    have hexp : (E - ℏ * ω) ^ 2 -
        (p ^ 2 + (n * ℏ * ω / c) ^ 2 - 2 * p * (n * ℏ * ω / c) * cosθ) * c ^ 2 =
        E ^ 2 - 2 * E * (ℏ * ω) + (ℏ * ω) ^ 2 - p ^ 2 * c ^ 2 -
        (n * ℏ * ω / c) ^ 2 * c ^ 2 + 2 * p * (n * ℏ * ω / c) * cosθ * c ^ 2 := by ring
    rw [hexp, hmul, hmul2] at hdiff
    linarith
  unfold quantumCherenkovCos cherenkovCos
  have hden : 2 * p * c * n * (ℏ * ω) ≠ 0 := by positivity
  apply mul_left_cancel₀ hden
  rw [hlin]
  field_simp [hp_ne, hE_ne, hc_ne, hn_ne, hℏ_ne, hω_ne]

/-- In any optically refractive medium (`n > 1`), the quantum recoil shift is strictly positive,
increasing `cos θ` above the classical Frank–Tamm value `1 / (β n)` (hence narrowing the emission
cone slightly). -/
theorem quantum_recoil_pos {β p c n ℏ ω : ℝ}
    (hp : 0 < p) (hc : 0 < c) (hn : 1 < n) (hℏ : 0 < ℏ) (hω : 0 < ω) :
    cherenkovCos β n < quantumCherenkovCos β p c n ℏ ω := by
  unfold quantumCherenkovCos
  have hnum : 0 < ℏ * ω * (n ^ 2 - 1) := mul_pos (mul_pos hℏ hω) (by nlinarith)
  have hden : 0 < 2 * p * c * n := by positivity
  linarith [div_pos hnum hden]

/-- Quantum Cherenkov emission (`cos θ ≤ 1`) in a medium with `n > 1` still strictly requires
the superluminal Cherenkov condition `β n > 1`. -/
theorem quantum_cherenkov_requires_superluminal {β p c n ℏ ω : ℝ}
    (hβ : 0 < β) (hp : 0 < p) (hc : 0 < c) (hn : 1 < n) (hℏ : 0 < ℏ) (hω : 0 < ω)
    (hreal : quantumCherenkovCos β p c n ℏ ω ≤ 1) : 1 < β * n := by
  have hlt : cherenkovCos β n < 1 := lt_of_lt_of_le (quantum_recoil_pos hp hc hn hℏ hω) hreal
  have hpos : 0 < β * n := mul_pos hβ (lt_trans zero_lt_one hn)
  exact (inv_lt_one_iff₀.mp hlt).resolve_left (not_le_of_gt hpos)

/-- Exact classical Frank–Tamm limit: as `ℏ → 0`, the relativistic quantum Cherenkov cosine
converges to the classical Tamm–Frank cosine `cherenkovCos β n = 1 / (β n)`. -/
theorem quantumCherenkovCos_tendsto_classical (β p c n ω : ℝ) :
    Tendsto (fun ℏ => quantumCherenkovCos β p c n ℏ ω) (𝓝 0) (𝓝 (cherenkovCos β n)) := by
  have hcont : Continuous (fun ℏ => quantumCherenkovCos β p c n ℏ ω) := by
    unfold quantumCherenkovCos
    exact continuous_const.add
      (((continuous_id.mul continuous_const).mul continuous_const).div_const _)
  have h0 : quantumCherenkovCos β p c n 0 ω = cherenkovCos β n := by
    unfold quantumCherenkovCos
    simp
  simpa [h0] using hcont.tendsto 0

end SovietLean.TammFrank1937
