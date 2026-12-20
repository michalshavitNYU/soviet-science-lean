module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Zakharov & Sagdeev (1970), *Spectrum of Acoustic Turbulence*

Entry: `entries/turbulence/1970-zakharov-sagdeev-acoustic-turbulence/`.

This module formalizes the core mathematical results of V. E. Zakharov and R. Z. Sagdeev,
*О спектре акустической турбулентности* (*Doklady Akademii Nauk SSSR* **192** (1970), no. 2,
297–300; English translation: *Soviet Physics – Doklady* **15** (1970), no. 5, 439–441),
establishing the stationary weak-turbulence spectrum of three-dimensional isotropic sound waves:

1. **Isotropic 3D acoustic wave kinetic equation & homogeneity**:
   With linear dispersion `ω(k) = c k` and 3-wave resonant matrix element
   `|V(k, k₁, k₂)|² = γ k k₁ k₂` (homogeneous of degree `3`), angle integration of the 3D
   collinear resonant phase space yields the isotropic collision kernel `K(k₁, k₂) = k₁² k₂²`
   (homogeneous of degree `4`) and the 3-wave collision operator
   `St[n](k) = ∫_{0}^{k} I_dec(n, k, k₁) dk₁ - 2 ∫_{k}^{∞} I_mrg(n, k, k₁) dk₁`.

2. **Rayleigh–Jeans thermodynamic equilibrium (`n(k) = A k⁻¹`, `E(k) = 4π c A k²`)**:
   The 3-wave bracket `Δ_n(k, k₁, k₂) = n(k₁) n(k₂) - n(k)(n(k₁) + n(k₂))` vanishes identically
   on both the decay (`k = k₁ + k₂`) and merging (`k₁ = k + k₂`) resonant manifolds, giving
   `St[A k⁻¹](k) = 0` and energy equipartition per mode `E(k) ∝ k²`.

3. **Zakharov conformal transformation & exact `k⁻⁹/²` (`E(k) ∝ k⁻³/²`) spectrum**:
   The two Zakharov conformal involutions `φ₁(k, q) = k² / q` and `φ₂(k, q) = k² / (k - q)`
   map `(0, k)` bijectively onto `(k, ∞)` and fold the matched-cutoff collision integral
   `St_ε[n_ν](k)` for ANY real exponent `ν` into `∫_{ε}^{k-ε} J_ν(k, q) dq`, where
   `J_ν(k, q) = I_dec(n_ν, k, q) · [1 - (k/q)^(8 - 2ν) - (k/(k-q))^(8 - 2ν)]`.
   The Zakharov bracket vanishes iff `ν = 9/2`, yielding the exact Zakharov–Sagdeev cascade
   spectrum `n(k) ∝ k⁻⁹/²`, `E(k) = 4π c k³ n(k) ∝ k⁻³/²`. Combined with `Δ_{n_ν} = 0 ↔ ν = 1`,
   this yields the complete classification: `ν = 1` (Rayleigh–Jeans) and `ν = 9/2`
   (Zakharov–Sagdeev) are the ONLY power-law stationary spectra.

4. **Exact locality window `ν ∈ (4, 5)` & forward energy cascade**:
   For `ν ≠ 1`, the Zakharov-folded integrand `J_ν(k, ·)` is Lebesgue integrable on `(0, k)`
   if and only if `4 < ν < 5`, placing `ν = 9/2` at the exact midpoint of the locality window.
   On `(4, 5)`, the folded collision integral changes sign strictly across `ν = 9/2`, proving
   that the energy flux `P_k(ν) = -∫_0^k 4π c k'³ St_Zak[n_ν](k') dk'` is strictly positive
   for `ν ∈ (4, 9/2)` and converges as `ν → (9/2)⁻` to a strictly positive, `k`-independent
   stationary flux constant `P_ZS > 0` (direct/forward cascade from large to small scales).

5. **Exact energy conservation**:
   By Fubini's theorem on the triangle `0 < k₁ < k` and reflection symmetry `k₁ ↦ k - k₁`,
   `∫_0^∞ 4π c k³ St[n](k) dk = 0` under a single weighted integrability condition on `0 < k₁ < k`.

6. **Dimensional analysis (volume & per-unit-mass forms, contrasting with Kolmogorov K41)**:
   From `(M, L, T)`-scale covariance of the energy spectrum `E(ρ, P, c, k)` and the 3-wave
   weak-turbulence scaling `E ∝ P^(1/2)`, dimensional analysis uniquely forces
   `E(ρ, P, c, k) = C (ρ P c)^(1/2) k^(-3/2)` (and per unit mass,
   `E_m(ε_m, c, k) = C (ε_m c)^(1/2) k^(-3/2)`), directly contrasting with Kolmogorov's
   `c`-independent strong-turbulence law `E_m(ε_m, k) = C_K ε_m^(2/3) k^(-5/3)`.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SovietLean.ZakharovSagdeev1970

/-! ## Section 1: 3D Acoustic Wave Kinetic Equation, Collision Bracket & Homogeneity -/

/-- Linear acoustic dispersion relation `ω(k) = c k`. -/
def acousticDispersion (c k : ℝ) : ℝ := c * k

/-- Squared 3-wave acoustic interaction matrix element `|V(k, k₁, k₂)|² = γ k k₁ k₂`. -/
def matrixElemSq (γ k k₁ k₂ : ℝ) : ℝ := γ * k * k₁ * k₂

/-- Angle-integrated 3D isotropic acoustic collision kernel `K(k₁, k₂) = k₁² k₂²`,
obtained from the 3D phase-space factor `(k₁ k₂ / k)` times `|V(k, k₁, k₂)|² ∝ k k₁ k₂`. -/
def collisionKernel (k₁ k₂ : ℝ) : ℝ := k₁ ^ 2 * k₂ ^ 2

/-- The 3-wave kinetic collision bracket `Δ_n(k, k₁, k₂) = n(k₁) n(k₂) - n(k)(n(k₁) + n(k₂))`. -/
def collisionBracket (n : ℝ → ℝ) (k k₁ k₂ : ℝ) : ℝ :=
  n k₁ * n k₂ - n k * (n k₁ + n k₂)

/-- Decay-channel collision integrand `I_dec(n, k, k₁) = k₁² (k - k₁)² Δ_n(k, k₁, k - k₁)`
for `k₁ ∈ (0, k)`. -/
def decayIntegrand (n : ℝ → ℝ) (k k₁ : ℝ) : ℝ :=
  collisionKernel k₁ (k - k₁) * collisionBracket n k k₁ (k - k₁)

/-- Merging-channel collision integrand `I_mrg(n, k, k₁) = k₁² (k₁ - k)² Δ_n(k₁, k, k₁ - k)`
for `k₁ ∈ (k, ∞)`. -/
def mergingIntegrand (n : ℝ → ℝ) (k k₁ : ℝ) : ℝ :=
  collisionKernel k₁ (k₁ - k) * collisionBracket n k₁ k (k₁ - k)

/-- The isotropic 3D acoustic 3-wave collision integral
`St[n](k) = ∫_{k₁ ∈ (0, k)} I_dec(n, k, k₁) dk₁ - 2 ∫_{k₁ ∈ (k, ∞)} I_mrg(n, k, k₁) dk₁`. -/
noncomputable def collisionIntegral (n : ℝ → ℝ) (k : ℝ) : ℝ :=
  (∫ k₁ in Ioo 0 k, decayIntegrand n k k₁) - 2 * ∫ k₁ in Ioi k, mergingIntegrand n k k₁

/-- 1D isotropic acoustic energy spectrum `E(k) = 4π k² · (c k) · n(k) = 4π c k³ n(k)`. -/
noncomputable def energySpectrum (c : ℝ) (n : ℝ → ℝ) (k : ℝ) : ℝ :=
  4 * π * c * k ^ 3 * n k

/-- Power-law wave-action spectrum `n_ν(k) = C k^(-ν)`. -/
noncomputable def powerSpectrum (C ν : ℝ) (k : ℝ) : ℝ :=
  C * k ^ (-ν)

/-- **Homogeneity of the 3-wave acoustic matrix element**:
`|V(λ k, λ k₁, λ k₂)|² = λ³ |V(k, k₁, k₂)|²`. -/
theorem matrixElemSq_homogeneous (γ lam k k₁ k₂ : ℝ) :
    matrixElemSq γ (lam * k) (lam * k₁) (lam * k₂) = lam ^ 3 * matrixElemSq γ k k₁ k₂ := by
  unfold matrixElemSq
  ring

/-- **Homogeneity of the 3D isotropic collision kernel**:
`K(λ k₁, λ k₂) = λ⁴ K(k₁, k₂)`. -/
theorem collisionKernel_homogeneous (lam k₁ k₂ : ℝ) :
    collisionKernel (lam * k₁) (lam * k₂) = lam ^ 4 * collisionKernel k₁ k₂ := by
  unfold collisionKernel
  ring

/-- Symmetry of the 3-wave collision bracket in its last two arguments. -/
theorem collisionBracket_symm (n : ℝ → ℝ) (k k₁ k₂ : ℝ) :
    collisionBracket n k k₁ k₂ = collisionBracket n k k₂ k₁ := by
  unfold collisionBracket
  ring

/-- Reflection symmetry of the decay integrand under `k₁ ↦ k - k₁`. -/
theorem decayIntegrand_symm (n : ℝ → ℝ) (k k₁ : ℝ) :
    decayIntegrand n k (k - k₁) = decayIntegrand n k k₁ := by
  unfold decayIntegrand collisionKernel collisionBracket
  rw [sub_sub_cancel]
  ring

/-- **Homogeneity of the 3-wave bracket on power-law spectra**:
for `λ, k, k₁, k₂ > 0`, `Δ_{n_ν}(λ k, λ k₁, λ k₂) = λ^(-2ν) Δ_{n_ν}(k, k₁, k₂)`. -/
theorem collisionBracket_powerSpectrum_homogeneous {C ν lam k k₁ k₂ : ℝ}
    (hlam : 0 < lam) (hk : 0 < k) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    collisionBracket (powerSpectrum C ν) (lam * k) (lam * k₁) (lam * k₂) =
      lam ^ (-2 * ν) * collisionBracket (powerSpectrum C ν) k k₁ k₂ := by
  unfold collisionBracket powerSpectrum
  rw [mul_rpow hlam.le hk.le, mul_rpow hlam.le hk₁.le, mul_rpow hlam.le hk₂.le]
  have h2 : lam ^ (-ν) * lam ^ (-ν) = lam ^ (-2 * ν) := by
    rw [← rpow_add hlam]
    congr 1
    ring
  calc
    C * (lam ^ (-ν) * k₁ ^ (-ν)) * (C * (lam ^ (-ν) * k₂ ^ (-ν))) -
        C * (lam ^ (-ν) * k ^ (-ν)) *
          (C * (lam ^ (-ν) * k₁ ^ (-ν)) + C * (lam ^ (-ν) * k₂ ^ (-ν)))
      = (lam ^ (-ν) * lam ^ (-ν)) *
          (C * k₁ ^ (-ν) * (C * k₂ ^ (-ν)) -
            C * k ^ (-ν) * (C * k₁ ^ (-ν) + C * k₂ ^ (-ν))) := by ring
    _ = lam ^ (-2 * ν) *
          (C * k₁ ^ (-ν) * (C * k₂ ^ (-ν)) -
            C * k ^ (-ν) * (C * k₁ ^ (-ν) + C * k₂ ^ (-ν))) := by rw [h2]

/-! ## Section 2: Rayleigh–Jeans Thermal Equilibrium (`n(k) = A k⁻¹`, `E(k) ∝ k²`) -/

/-- **Rayleigh–Jeans decay bracket vanishes identically**:
for `n(r) = A r⁻¹` (`ν = 1`) and `0 < k₁ < k`, `Δ_n(k, k₁, k - k₁) = 0`. -/
theorem rayleighJeans_decay_bracket_zero {A k k₁ : ℝ} (hk₁ : 0 < k₁) (hk₁k : k₁ < k) :
    collisionBracket (powerSpectrum A 1) k k₁ (k - k₁) = 0 := by
  have hk : 0 < k := lt_trans hk₁ hk₁k
  have hk₂ : 0 < k - k₁ := sub_pos.mpr hk₁k
  unfold collisionBracket powerSpectrum
  simp only [rpow_neg_one]
  field_simp [hk.ne', hk₁.ne', hk₂.ne']
  ring

/-- **Rayleigh–Jeans merging bracket vanishes identically**:
for `n(r) = A r⁻¹` (`ν = 1`) and `0 < k < k₁`, `Δ_n(k₁, k, k₁ - k) = 0`. -/
theorem rayleighJeans_merging_bracket_zero {A k k₁ : ℝ} (hk : 0 < k) (hkk₁ : k < k₁) :
    collisionBracket (powerSpectrum A 1) k₁ k (k₁ - k) = 0 :=
  rayleighJeans_decay_bracket_zero hk hkk₁

/-- **Rayleigh–Jeans thermodynamic equilibrium**:
`n(r) = A r⁻¹` is an exact zero of the 3D isotropic acoustic collision integral for all `k > 0`. -/
theorem rayleighJeans_collisionIntegral_zero {A k : ℝ} (hk : 0 < k) :
    collisionIntegral (powerSpectrum A 1) k = 0 := by
  unfold collisionIntegral
  have hdec : ∫ k₁ in Ioo 0 k, decayIntegrand (powerSpectrum A 1) k k₁ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun k₁ hk₁ => ?_
    unfold decayIntegrand
    rw [rayleighJeans_decay_bracket_zero hk₁.1 hk₁.2, mul_zero]
  have hmrg : ∫ k₁ in Ioi k, mergingIntegrand (powerSpectrum A 1) k k₁ = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun k₁ hk₁ => ?_
    unfold mergingIntegrand
    rw [rayleighJeans_merging_bracket_zero hk hk₁, mul_zero]
  rw [hdec, hmrg]
  ring

/-- **Rayleigh–Jeans energy equipartition spectrum**:
for `n(r) = A r⁻¹` and `k > 0`, `E(k) = 4π c A k²`. -/
theorem rayleighJeans_energySpectrum {c A k : ℝ} (hk : 0 < k) :
    energySpectrum c (powerSpectrum A 1) k = 4 * π * c * A * k ^ 2 := by
  unfold energySpectrum powerSpectrum
  rw [rpow_neg_one]
  field_simp [hk.ne']

/-! ## Section 3: Zakharov Conformal Transformation & Exact `k⁻⁹/²` Spectrum -/

/-- First Zakharov conformal map `φ₁(k, q) = k² / q`, mapping `(0, k)` bijectively onto `(k, ∞)`. -/
noncomputable def zakharovMap1 (k q : ℝ) : ℝ := k ^ 2 / q

/-- Second Zakharov conformal map `φ₂(k, q) = k² / (k - q)`, mapping `(0, k)` bijectively
onto `(k, ∞)`. -/
noncomputable def zakharovMap2 (k q : ℝ) : ℝ := k ^ 2 / (k - q)

/-- The Zakharov conformal factor `1 - (k/q)^(8 - 2ν) - (k/(k-q))^(8 - 2ν)`. -/
noncomputable def zakharovFactor (ν k q : ℝ) : ℝ :=
  1 - (k / q) ^ (8 - 2 * ν) - (k / (k - q)) ^ (8 - 2 * ν)

/-- The Zakharov-transformed combined collision integrand on `q ∈ (0, k)`. -/
noncomputable def zakharovIntegrand (C ν k q : ℝ) : ℝ :=
  decayIntegrand (powerSpectrum C ν) k q * zakharovFactor ν k q

/-- Matched-cutoff regularized collision integral
`St_ε[n](k) = ∫_{ε}^{k-ε} I_dec(n, k, q) dq - 2 ∫_{k²/(k-ε)}^{k²/ε} I_mrg(n, k, k₁) dk₁`. -/
noncomputable def cutoffCollisionIntegral (n : ℝ → ℝ) (k ε : ℝ) : ℝ :=
  (∫ q in Ioo ε (k - ε), decayIntegrand n k q) -
    2 * ∫ k₁ in Ioo (k ^ 2 / (k - ε)) (k ^ 2 / ε), mergingIntegrand n k k₁

/-- The Zakharov-folded collision integral on `(0, k)` for power-law spectra. -/
noncomputable def zakharovCollisionIntegral (C ν k : ℝ) : ℝ :=
  ∫ q in Ioo 0 k, zakharovIntegrand C ν k q

/-- **First Zakharov map is a bijection `(0, k) → (k, ∞)`**. -/
theorem zakharovMap1_bijOn {k : ℝ} (hk : 0 < k) :
    BijOn (zakharovMap1 k) (Ioo 0 k) (Ioi k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    change k < k ^ 2 / q
    rw [lt_div_iff₀ hq.1, sq]
    exact mul_lt_mul_of_pos_left hq.2 hk
  · intro q₁ hq₁ q₂ hq₂ heq
    unfold zakharovMap1 at heq
    have h1 : k ^ 2 * q₂ = k ^ 2 * q₁ := by
      have := (div_eq_div_iff hq₁.1.ne' hq₂.1.ne').mp heq
      linarith
    exact (mul_left_cancel₀ (pow_ne_zero 2 hk.ne') h1).symm
  · intro y hy
    have hy0 : 0 < y := lt_trans hk hy
    refine ⟨k ^ 2 / y, ⟨div_pos (sq_pos_of_pos hk) hy0, ?_⟩, ?_⟩
    · rw [div_lt_iff₀ hy0, sq]
      exact mul_lt_mul_of_pos_left hy hk
    · unfold zakharovMap1
      field_simp [hk.ne', hy0.ne']

/-- **Second Zakharov map is a bijection `(0, k) → (k, ∞)`**. -/
theorem zakharovMap2_bijOn {k : ℝ} (hk : 0 < k) :
    BijOn (zakharovMap2 k) (Ioo 0 k) (Ioi k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q hq
    change k < k ^ 2 / (k - q)
    have hkq : 0 < k - q := sub_pos.mpr hq.2
    rw [lt_div_iff₀ hkq, sq]
    exact mul_lt_mul_of_pos_left (by linarith [hq.1]) hk
  · intro q₁ hq₁ q₂ hq₂ heq
    unfold zakharovMap2 at heq
    have h1 : k ^ 2 * (k - q₂) = k ^ 2 * (k - q₁) := by
      have := (div_eq_div_iff (sub_pos.mpr hq₁.2).ne' (sub_pos.mpr hq₂.2).ne').mp heq
      linarith
    have h2 : k - q₂ = k - q₁ := mul_left_cancel₀ (pow_ne_zero 2 hk.ne') h1
    linarith
  · intro y hy
    have hy0 : 0 < y := lt_trans hk hy
    refine ⟨k - k ^ 2 / y, ⟨?_, ?_⟩, ?_⟩
    · rw [sub_pos, div_lt_iff₀ hy0, sq]
      exact mul_lt_mul_of_pos_left hy hk
    · rw [sub_lt_self_iff]
      exact div_pos (sq_pos_of_pos hk) hy0
    · unfold zakharovMap2
      have hsub : k - (k - k ^ 2 / y) = k ^ 2 / y := by ring
      rw [hsub]
      field_simp [hk.ne', hy0.ne']

/-- **Exact pointwise Zakharov identity (first map)**:
under `k₁ = k² / q` with Jacobian `k² / q²`,
`I_mrg(n_ν, k, k²/q) · (k²/q²) = (k/q)^(8 - 2ν) · I_dec(n_ν, k, q)`. -/
theorem zakharovMap1_merging_eq {C ν k q : ℝ} (hq : 0 < q) (hqk : q < k) :
    mergingIntegrand (powerSpectrum C ν) k (zakharovMap1 k q) * (k ^ 2 / q ^ 2) =
      (k / q) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q := by
  have hk : 0 < k := lt_trans hq hqk
  have hkq : 0 < k - q := sub_pos.mpr hqk
  have hlam : 0 < k / q := div_pos hk hq
  have h1 : zakharovMap1 k q = (k / q) * k := by
    unfold zakharovMap1; field_simp [hq.ne']
  have h2 : k = (k / q) * q := by field_simp [hq.ne']
  have h3 : zakharovMap1 k q - k = (k / q) * (k - q) := by
    unfold zakharovMap1; field_simp [hq.ne']
  unfold mergingIntegrand decayIntegrand
  rw [h3, h1]
  have hbr : collisionBracket (powerSpectrum C ν) (k / q * k) k (k / q * (k - q)) =
      (k / q) ^ (-2 * ν) * collisionBracket (powerSpectrum C ν) k q (k - q) := by
    have heq := collisionBracket_powerSpectrum_homogeneous (C := C) (ν := ν) hlam hk hq hkq
    rwa [← h2] at heq
  rw [hbr]
  have hker : collisionKernel (k / q * k) (k / q * (k - q)) * (k ^ 2 / q ^ 2) =
      (k / q) ^ (8 : ℝ) * collisionKernel q (k - q) := by
    unfold collisionKernel
    rw [show (k / q) ^ (8 : ℝ) = (k / q) ^ 8 by norm_cast]
    field_simp [hq.ne']
  have hexp : (k / q) ^ (8 : ℝ) * (k / q) ^ (-2 * ν) = (k / q) ^ (8 - 2 * ν) := by
    rw [← rpow_add hlam]
    congr 1
    ring
  calc
    collisionKernel (k / q * k) (k / q * (k - q)) *
        ((k / q) ^ (-2 * ν) * collisionBracket (powerSpectrum C ν) k q (k - q)) *
        (k ^ 2 / q ^ 2)
      = (collisionKernel (k / q * k) (k / q * (k - q)) * (k ^ 2 / q ^ 2)) *
          (k / q) ^ (-2 * ν) * collisionBracket (powerSpectrum C ν) k q (k - q) := by ring
    _ = ((k / q) ^ (8 : ℝ) * (k / q) ^ (-2 * ν)) *
          (collisionKernel q (k - q) * collisionBracket (powerSpectrum C ν) k q (k - q)) := by
        rw [hker]; ring
    _ = (k / q) ^ (8 - 2 * ν) *
          (collisionKernel q (k - q) * collisionBracket (powerSpectrum C ν) k q (k - q)) := by
        rw [hexp]

/-- **Exact pointwise Zakharov identity (second map)**:
under `k₁ = k² / (k - q)` with Jacobian `k² / (k - q)²`,
`I_mrg(n_ν, k, k²/(k-q)) · (k²/(k-q)²) = (k/(k-q))^(8 - 2ν) · I_dec(n_ν, k, q)`. -/
theorem zakharovMap2_merging_eq {C ν k q : ℝ} (hq : 0 < q) (hqk : q < k) :
    mergingIntegrand (powerSpectrum C ν) k (zakharovMap2 k q) * (k ^ 2 / (k - q) ^ 2) =
      (k / (k - q)) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q := by
  have hkq : 0 < k - q := sub_pos.mpr hqk
  have hkqk : k - q < k := by linarith
  have hmap : zakharovMap2 k q = zakharovMap1 k (k - q) := rfl
  rw [hmap, zakharovMap1_merging_eq hkq hkqk, decayIntegrand_symm]

private lemma zakharovMap1_image_Ioo {k ε : ℝ} (hε : 0 < ε) (hεk : ε < k / 2) :
    zakharovMap1 k '' Ioo ε (k - ε) = Ioo (k ^ 2 / (k - ε)) (k ^ 2 / ε) := by
  have hk : 0 < k := by linarith
  have hkε : 0 < k - ε := by linarith
  ext y
  constructor
  · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩
    have hq0 : 0 < q := lt_trans hε hq1
    unfold zakharovMap1
    exact ⟨div_lt_div_of_pos_left (by positivity) hq0 hq2,
      div_lt_div_of_pos_left (by positivity) hε hq1⟩
  · rintro ⟨hy1, hy2⟩
    have hy0 : 0 < y := lt_trans (by positivity) hy1
    refine ⟨k ^ 2 / y, ⟨?_, ?_⟩, ?_⟩
    · rw [lt_div_iff₀ hy0]
      have := (lt_div_iff₀ hε).mp hy2
      linarith
    · rw [div_lt_iff₀ hy0]
      have := (div_lt_iff₀ hkε).mp hy1
      linarith
    · unfold zakharovMap1
      field_simp [hk.ne', hy0.ne']

private lemma zakharovMap2_image_Ioo {k ε : ℝ} (hε : 0 < ε) (hεk : ε < k / 2) :
    zakharovMap2 k '' Ioo ε (k - ε) = Ioo (k ^ 2 / (k - ε)) (k ^ 2 / ε) := by
  have hsub : (fun q => k - q) '' Ioo ε (k - ε) = Ioo ε (k - ε) := by
    ext x
    constructor
    · rintro ⟨q, ⟨hq1, hq2⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨hx1, hx2⟩; exact ⟨k - x, ⟨by linarith, by linarith⟩, by ring⟩
  have hcomp : zakharovMap2 k '' Ioo ε (k - ε) =
      zakharovMap1 k '' ((fun q => k - q) '' Ioo ε (k - ε)) := by
    rw [image_image]; rfl
  rw [hcomp, hsub, zakharovMap1_image_Ioo hε hεk]

private lemma zakharovMap1_hasDerivWithinAt {k q : ℝ} (hq : q ≠ 0) :
    HasDerivWithinAt (zakharovMap1 k) (-(k ^ 2 / q ^ 2)) (Ioo 0 k) q := by
  have h : HasDerivAt (fun x : ℝ => k ^ 2 * x⁻¹) (k ^ 2 * (-(q ^ 2)⁻¹)) q :=
    (hasDerivAt_inv hq).const_mul (k ^ 2)
  have h' : HasDerivAt (zakharovMap1 k) (-(k ^ 2 / q ^ 2)) q := by
    convert h using 1
    · ext x; unfold zakharovMap1; rw [div_eq_mul_inv]
    · ring
  exact h'.hasDerivWithinAt

private lemma zakharovMap2_hasDerivWithinAt {k q : ℝ} (hq : k - q ≠ 0) :
    HasDerivWithinAt (zakharovMap2 k) (k ^ 2 / (k - q) ^ 2) (Ioo 0 k) q := by
  have hsub : HasDerivAt (fun x : ℝ => k - x) (-1) q :=
    (hasDerivAt_id q).const_sub k
  have hinv : HasDerivAt (fun x : ℝ => (k - x)⁻¹) (-(-1) / (k - q) ^ 2) q :=
    hsub.inv hq
  have h : HasDerivAt (fun x : ℝ => k ^ 2 * (k - x)⁻¹)
      (k ^ 2 * (-(-1) / (k - q) ^ 2)) q := hinv.const_mul (k ^ 2)
  have h' : HasDerivAt (zakharovMap2 k) (k ^ 2 / (k - q) ^ 2) q := by
    convert h using 1
    · ext x; unfold zakharovMap2; rw [div_eq_mul_inv]
    · ring
  exact h'.hasDerivWithinAt

private lemma integral_merging_eq_zakharovMap1 {n : ℝ → ℝ} {k ε : ℝ}
    (hε : 0 < ε) (hεk : ε < k / 2) :
    ∫ k₁ in Ioo (k ^ 2 / (k - ε)) (k ^ 2 / ε), mergingIntegrand n k k₁ =
      ∫ q in Ioo ε (k - ε), mergingIntegrand n k (zakharovMap1 k q) * (k ^ 2 / q ^ 2) := by
  have hk : 0 < k := by linarith
  have hsub : Ioo ε (k - ε) ⊆ Ioo 0 k := fun q hq => ⟨lt_trans hε hq.1, by linarith [hq.2]⟩
  rw [← zakharovMap1_image_Ioo hε hεk]
  have hinj : InjOn (zakharovMap1 k) (Ioo ε (k - ε)) := (zakharovMap1_bijOn hk).injOn.mono hsub
  have hderiv : ∀ q ∈ Ioo ε (k - ε),
      HasDerivWithinAt (zakharovMap1 k) (-(k ^ 2 / q ^ 2)) (Ioo ε (k - ε)) q := fun q hq =>
    (zakharovMap1_hasDerivWithinAt (lt_trans hε hq.1).ne').mono hsub
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
  have hq0 : 0 < q := lt_trans hε hq.1
  rw [smul_eq_mul, abs_neg, abs_of_pos (by positivity), mul_comm]

private lemma integral_merging_eq_zakharovMap2 {n : ℝ → ℝ} {k ε : ℝ}
    (hε : 0 < ε) (hεk : ε < k / 2) :
    ∫ k₁ in Ioo (k ^ 2 / (k - ε)) (k ^ 2 / ε), mergingIntegrand n k k₁ =
      ∫ q in Ioo ε (k - ε), mergingIntegrand n k (zakharovMap2 k q) * (k ^ 2 / (k - q) ^ 2) := by
  have hk : 0 < k := by linarith
  have hsub : Ioo ε (k - ε) ⊆ Ioo 0 k := fun q hq => ⟨lt_trans hε hq.1, by linarith [hq.2]⟩
  rw [← zakharovMap2_image_Ioo hε hεk]
  have hinj : InjOn (zakharovMap2 k) (Ioo ε (k - ε)) := (zakharovMap2_bijOn hk).injOn.mono hsub
  have hderiv : ∀ q ∈ Ioo ε (k - ε),
      HasDerivWithinAt (zakharovMap2 k) (k ^ 2 / (k - q) ^ 2) (Ioo ε (k - ε)) q := fun q hq =>
    (zakharovMap2_hasDerivWithinAt (by linarith [hq.2] : k - q ≠ 0)).mono hsub
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
  have hkq : 0 < k - q := by linarith [hq.2]
  rw [smul_eq_mul, abs_of_pos (by positivity), mul_comm]

private lemma continuousOn_decayIntegrand_powerSpectrum (C ν k : ℝ) :
    ContinuousOn (decayIntegrand (powerSpectrum C ν) k) (Ioo 0 k) := by
  unfold decayIntegrand collisionKernel collisionBracket powerSpectrum
  have hq : ContinuousOn (fun q : ℝ => q ^ (-ν)) (Ioo 0 k) :=
    ContinuousOn.rpow_const continuousOn_id fun q hq => Or.inl hq.1.ne'
  have hkq : ContinuousOn (fun q : ℝ => (k - q) ^ (-ν)) (Ioo 0 k) :=
    ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
      fun q hq => Or.inl (sub_pos.mpr hq.2).ne'
  fun_prop (disch := assumption)

private lemma continuousOn_zakharovFactor (ν : ℝ) {k : ℝ} (hk : 0 < k) :
    ContinuousOn (zakharovFactor ν k) (Ioo 0 k) := by
  unfold zakharovFactor
  have h1 : ContinuousOn (fun q : ℝ => (k / q) ^ (8 - 2 * ν)) (Ioo 0 k) :=
    ContinuousOn.rpow_const (continuousOn_const.div continuousOn_id fun q hq => hq.1.ne')
      fun q hq => Or.inl (div_pos hk hq.1).ne'
  have h2 : ContinuousOn (fun q : ℝ => (k / (k - q)) ^ (8 - 2 * ν)) (Ioo 0 k) :=
    ContinuousOn.rpow_const
      (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
        fun q hq => (sub_pos.mpr hq.2).ne')
      fun q hq => Or.inl (div_pos hk (sub_pos.mpr hq.2)).ne'
  exact (continuousOn_const.sub h1).sub h2

private lemma continuousOn_zakharovIntegrand (C ν : ℝ) {k : ℝ} (hk : 0 < k) :
    ContinuousOn (zakharovIntegrand C ν k) (Ioo 0 k) :=
  (continuousOn_decayIntegrand_powerSpectrum C ν k).mul (continuousOn_zakharovFactor ν hk)

/-- **Exact cutoff Zakharov integral transformation** (valid for EVERY `ν ∈ ℝ`):
folding the two copies of the merging integral on `(k²/(k-ε), k²/ε)` onto `(ε, k - ε)` via
`φ₁(q) = k²/q` and `φ₂(q) = k²/(k-q)` transforms the matched-cutoff collision integral into
`∫_{ε}^{k-ε} J_ν(k, q) dq`, without requiring separate convergence of the decay and merging
integrals. -/
theorem cutoff_zakharov_transformation (C ν : ℝ) {k ε : ℝ} (hε : 0 < ε) (hεk : ε < k / 2) :
    cutoffCollisionIntegral (powerSpectrum C ν) k ε =
      ∫ q in Ioo ε (k - ε), zakharovIntegrand C ν k q := by
  have hk : 0 < k := by linarith
  have hsub : Icc ε (k - ε) ⊆ Ioo 0 k := fun q hq => ⟨lt_of_lt_of_le hε hq.1, by linarith [hq.2]⟩
  have hdec_int : IntegrableOn (decayIntegrand (powerSpectrum C ν) k) (Ioo ε (k - ε)) :=
    ((continuousOn_decayIntegrand_powerSpectrum C ν k).mono hsub).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  have hm1_cont : ContinuousOn
      (fun q => (k / q) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q)
      (Icc ε (k - ε)) := by
    have h1 : ContinuousOn (fun q : ℝ => (k / q) ^ (8 - 2 * ν)) (Ioo 0 k) :=
      ContinuousOn.rpow_const (continuousOn_const.div continuousOn_id fun q hq => hq.1.ne')
        fun q hq => Or.inl (div_pos hk hq.1).ne'
    exact (h1.mul (continuousOn_decayIntegrand_powerSpectrum C ν k)).mono hsub
  have hm2_cont : ContinuousOn
      (fun q => (k / (k - q)) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q)
      (Icc ε (k - ε)) := by
    have h2 : ContinuousOn (fun q : ℝ => (k / (k - q)) ^ (8 - 2 * ν)) (Ioo 0 k) :=
      ContinuousOn.rpow_const
        (continuousOn_const.div (continuousOn_const.sub continuousOn_id)
          fun q hq => (sub_pos.mpr hq.2).ne')
        fun q hq => Or.inl (div_pos hk (sub_pos.mpr hq.2)).ne'
    exact (h2.mul (continuousOn_decayIntegrand_powerSpectrum C ν k)).mono hsub
  have hm1_int : IntegrableOn
      (fun q => (k / q) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q)
      (Ioo ε (k - ε)) := hm1_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hm2_int : IntegrableOn
      (fun q => (k / (k - q)) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q)
      (Ioo ε (k - ε)) := hm2_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hI1 : ∫ k₁ in Ioo (k ^ 2 / (k - ε)) (k ^ 2 / ε),
      mergingIntegrand (powerSpectrum C ν) k k₁ =
      ∫ q in Ioo ε (k - ε), (k / q) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q := by
    rw [integral_merging_eq_zakharovMap1 hε hεk]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    exact zakharovMap1_merging_eq (lt_trans hε hq.1) (by linarith [hq.2])
  have hI2 : ∫ k₁ in Ioo (k ^ 2 / (k - ε)) (k ^ 2 / ε),
      mergingIntegrand (powerSpectrum C ν) k k₁ =
      ∫ q in Ioo ε (k - ε),
        (k / (k - q)) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q := by
    rw [integral_merging_eq_zakharovMap2 hε hεk]
    refine setIntegral_congr_fun measurableSet_Ioo fun q hq => ?_
    exact zakharovMap2_merging_eq (lt_trans hε hq.1) (by linarith [hq.2])
  have hsum_int : IntegrableOn
      (fun q => (k / q) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q +
        (k / (k - q)) ^ (8 - 2 * ν) * decayIntegrand (powerSpectrum C ν) k q)
      (Ioo ε (k - ε)) := hm1_int.add hm2_int
  unfold cutoffCollisionIntegral
  rw [two_mul]
  nth_rw 1 [hI1]
  rw [hI2, ← integral_add hm1_int hm2_int, ← integral_sub hdec_int hsum_int]
  refine setIntegral_congr_fun measurableSet_Ioo fun q _ => ?_
  unfold zakharovIntegrand zakharovFactor
  ring

/-- Sign of the Zakharov conformal factor `1 - (k/q)^(8 - 2ν) - (k/(k-q))^(8 - 2ν)`:
strictly negative for `ν < 9/2`. -/
theorem zakharovFactor_neg_of_lt {ν k q : ℝ} (hq : 0 < q) (hqk : q < k) (hν : ν < 9 / 2) :
    zakharovFactor ν k q < 0 := by
  have hk : 0 < k := lt_trans hq hqk
  have hkq : 0 < k - q := sub_pos.mpr hqk
  have h1 : 1 < k / q := (one_lt_div hq).mpr hqk
  have h2 : 1 < k / (k - q) := (one_lt_div hkq).mpr (by linarith)
  have hexp : (-1 : ℝ) < 8 - 2 * ν := by linarith
  have hlt1 : (k / q) ^ (-1 : ℝ) < (k / q) ^ (8 - 2 * ν) := rpow_lt_rpow_of_exponent_lt h1 hexp
  have hlt2 : (k / (k - q)) ^ (-1 : ℝ) < (k / (k - q)) ^ (8 - 2 * ν) :=
    rpow_lt_rpow_of_exponent_lt h2 hexp
  have hsum : (k / q) ^ (-1 : ℝ) + (k / (k - q)) ^ (-1 : ℝ) = 1 := by
    rw [rpow_neg_one, rpow_neg_one, inv_div, inv_div]
    field_simp [hk.ne']
    ring
  unfold zakharovFactor
  linarith

/-- Sign of the Zakharov conformal factor: strictly positive for `ν > 9/2`. -/
theorem zakharovFactor_pos_of_gt {ν k q : ℝ} (hq : 0 < q) (hqk : q < k) (hν : 9 / 2 < ν) :
    0 < zakharovFactor ν k q := by
  have hk : 0 < k := lt_trans hq hqk
  have hkq : 0 < k - q := sub_pos.mpr hqk
  have h1 : 1 < k / q := (one_lt_div hq).mpr hqk
  have h2 : 1 < k / (k - q) := (one_lt_div hkq).mpr (by linarith)
  have hexp : 8 - 2 * ν < (-1 : ℝ) := by linarith
  have hlt1 : (k / q) ^ (8 - 2 * ν) < (k / q) ^ (-1 : ℝ) := rpow_lt_rpow_of_exponent_lt h1 hexp
  have hlt2 : (k / (k - q)) ^ (8 - 2 * ν) < (k / (k - q)) ^ (-1 : ℝ) :=
    rpow_lt_rpow_of_exponent_lt h2 hexp
  have hsum : (k / q) ^ (-1 : ℝ) + (k / (k - q)) ^ (-1 : ℝ) = 1 := by
    rw [rpow_neg_one, rpow_neg_one, inv_div, inv_div]
    field_simp [hk.ne']
    ring
  unfold zakharovFactor
  linarith

/-- **Zakharov–Sagdeev exponent uniqueness**:
for any `0 < q < k`, `1 - (k/q)^(8 - 2ν) - (k/(k-q))^(8 - 2ν) = 0 ↔ ν = 9/2`. -/
theorem zakharovFactor_eq_zero_iff {ν k q : ℝ} (hq : 0 < q) (hqk : q < k) :
    zakharovFactor ν k q = 0 ↔ ν = 9 / 2 := by
  constructor
  · intro h
    rcases lt_trichotomy ν (9 / 2) with hlt | rfl | hgt
    · exact absurd h (zakharovFactor_neg_of_lt hq hqk hlt).ne
    · rfl
    · exact absurd h (zakharovFactor_pos_of_gt hq hqk hgt).ne'
  · rintro rfl
    have hk : 0 < k := lt_trans hq hqk
    unfold zakharovFactor
    have hexp : (8 - 2 * (9 / 2 : ℝ)) = (-1 : ℝ) := by norm_num
    rw [hexp, rpow_neg_one, rpow_neg_one, inv_div, inv_div]
    field_simp [hk.ne']
    ring

private lemma powerBracket_factor {C ν k q : ℝ} (hq : 0 < q) (hqk : q < k) :
    collisionBracket (powerSpectrum C ν) k q (k - q) =
      C ^ 2 * q ^ (-ν) * (k - q) ^ (-ν) * (1 - (q / k) ^ ν - ((k - q) / k) ^ ν) := by
  have hk : 0 < k := lt_trans hq hqk
  have hkq : 0 < k - q := sub_pos.mpr hqk
  unfold collisionBracket powerSpectrum
  rw [div_rpow hq.le hk.le, div_rpow hkq.le hk.le,
    rpow_neg hq.le, rpow_neg hkq.le, rpow_neg hk.le]
  field_simp [(rpow_pos_of_pos hk ν).ne', (rpow_pos_of_pos hq ν).ne', (rpow_pos_of_pos hkq ν).ne']
  ring

/-- Sign of the 3-wave collision bracket on power laws:
for `C ≠ 0` and `0 < q < k`, `Δ_{n_ν}(k, q, k - q) > 0` for `ν > 1`. -/
theorem powerBracket_pos_of_gt_one {C ν k q : ℝ} (hC : C ≠ 0) (hq : 0 < q) (hqk : q < k)
    (hν : 1 < ν) : 0 < collisionBracket (powerSpectrum C ν) k q (k - q) := by
  have hk : 0 < k := lt_trans hq hqk
  have hkq : 0 < k - q := sub_pos.mpr hqk
  have hx1 : q / k < 1 := (div_lt_one hk).mpr hqk
  have hx2 : (k - q) / k < 1 := (div_lt_one hk).mpr (by linarith)
  have hlt1 : (q / k) ^ ν < (q / k) ^ (1 : ℝ) :=
    rpow_lt_rpow_of_exponent_gt (div_pos hq hk) hx1 hν
  have hlt2 : ((k - q) / k) ^ ν < ((k - q) / k) ^ (1 : ℝ) :=
    rpow_lt_rpow_of_exponent_gt (div_pos hkq hk) hx2 hν
  rw [rpow_one] at hlt1 hlt2
  have hsum : (q / k) ^ ν + ((k - q) / k) ^ ν < 1 := by
    have : q / k + (k - q) / k = 1 := by field_simp [hk.ne']; ring
    linarith
  rw [powerBracket_factor hq hqk]
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  have hbr : 0 < 1 - (q / k) ^ ν - ((k - q) / k) ^ ν := by linarith
  positivity

/-- Sign of the 3-wave collision bracket on power laws:
for `C ≠ 0` and `0 < q < k`, `Δ_{n_ν}(k, q, k - q) < 0` for `ν < 1`. -/
theorem powerBracket_neg_of_lt_one {C ν k q : ℝ} (hC : C ≠ 0) (hq : 0 < q) (hqk : q < k)
    (hν : ν < 1) : collisionBracket (powerSpectrum C ν) k q (k - q) < 0 := by
  have hk : 0 < k := lt_trans hq hqk
  have hkq : 0 < k - q := sub_pos.mpr hqk
  have hx1 : q / k < 1 := (div_lt_one hk).mpr hqk
  have hx2 : (k - q) / k < 1 := (div_lt_one hk).mpr (by linarith)
  have hlt1 : (q / k) ^ (1 : ℝ) < (q / k) ^ ν :=
    rpow_lt_rpow_of_exponent_gt (div_pos hq hk) hx1 hν
  have hlt2 : ((k - q) / k) ^ (1 : ℝ) < ((k - q) / k) ^ ν :=
    rpow_lt_rpow_of_exponent_gt (div_pos hkq hk) hx2 hν
  rw [rpow_one] at hlt1 hlt2
  have hsum : 1 < (q / k) ^ ν + ((k - q) / k) ^ ν := by
    have : q / k + (k - q) / k = 1 := by field_simp [hk.ne']; ring
    linarith
  rw [powerBracket_factor hq hqk]
  have hpos : 0 < C ^ 2 * q ^ (-ν) * (k - q) ^ (-ν) := by
    have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
    positivity
  exact mul_neg_of_pos_of_neg hpos (by linarith)

/-- **Uniqueness of the Rayleigh–Jeans zero of the 3-wave bracket**:
for `C ≠ 0` and `0 < q < k`, `Δ_{n_ν}(k, q, k - q) = 0 ↔ ν = 1`. -/
theorem powerBracket_eq_zero_iff {C ν k q : ℝ} (hC : C ≠ 0) (hq : 0 < q) (hqk : q < k) :
    collisionBracket (powerSpectrum C ν) k q (k - q) = 0 ↔ ν = 1 := by
  constructor
  · intro h
    rcases lt_trichotomy ν 1 with hlt | rfl | hgt
    · exact absurd h (powerBracket_neg_of_lt_one hC hq hqk hlt).ne
    · rfl
    · exact absurd h (powerBracket_pos_of_gt_one hC hq hqk hgt).ne'
  · rintro rfl
    exact rayleighJeans_decay_bracket_zero hq hqk

/-- **Exact Zakharov–Sagdeev stationary spectrum (`ν = 9/2`)**:
at `ν = 9/2`, the Zakharov-folded integrand, the matched-cutoff collision integral for every
`ε ∈ (0, k/2)`, and the full Zakharov-folded collision integral all vanish identically. -/
theorem zakharovSagdeev_stationary (C k : ℝ) :
    (∀ q ∈ Ioo 0 k, zakharovIntegrand C (9 / 2) k q = 0) ∧
    (∀ ε, 0 < ε → ε < k / 2 → cutoffCollisionIntegral (powerSpectrum C (9 / 2)) k ε = 0) ∧
    zakharovCollisionIntegral C (9 / 2) k = 0 := by
  have hpt : ∀ q ∈ Ioo 0 k, zakharovIntegrand C (9 / 2) k q = 0 := by
    intro q hq
    unfold zakharovIntegrand
    rw [(zakharovFactor_eq_zero_iff hq.1 hq.2).mpr rfl, mul_zero]
  refine ⟨hpt, ?_, ?_⟩
  · intro ε hε hεk
    rw [cutoff_zakharov_transformation C (9 / 2) hε hεk]
    refine setIntegral_eq_zero_of_forall_eq_zero fun q hq =>
      hpt q ⟨lt_trans hε hq.1, by linarith [hq.2]⟩
  · unfold zakharovCollisionIntegral
    exact setIntegral_eq_zero_of_forall_eq_zero hpt

/-- **Zakharov–Sagdeev `k⁻³/²` acoustic energy spectrum**:
for `n(k) = C k⁻⁹/²` and `k > 0`, `E(k) = 4π c k³ n(k) = 4π c C k⁻³/²`. -/
theorem zakharovSagdeev_energySpectrum {c C k : ℝ} (hk : 0 < k) :
    energySpectrum c (powerSpectrum C (9 / 2)) k = 4 * π * c * C * k ^ (-(3 / 2 : ℝ)) := by
  unfold energySpectrum powerSpectrum
  have hpow : k ^ 3 * k ^ (-(9 / 2 : ℝ)) = k ^ (-(3 / 2 : ℝ)) := by
    rw [show (k ^ 3 : ℝ) = k ^ (3 : ℝ) by norm_cast, ← rpow_add hk]
    congr 1
    norm_num
  calc
    4 * π * c * k ^ 3 * (C * k ^ (-(9 / 2 : ℝ)))
      = 4 * π * c * C * (k ^ 3 * k ^ (-(9 / 2 : ℝ))) := by ring
    _ = 4 * π * c * C * k ^ (-(3 / 2 : ℝ)) := by rw [hpow]

/-- **Complete classification of power-law stationary spectra of 3D acoustic turbulence**:
for `C ≠ 0` and `k > 0`, the Zakharov-folded integrand `J_ν(k, q)` vanishes on `(0, k)`
if and only if `ν = 1` (Rayleigh–Jeans thermal equilibrium, `E(k) ∝ k²`) or `ν = 9/2`
(Zakharov–Sagdeev energy cascade, `E(k) ∝ k⁻³/²`). -/
theorem powerLaw_stationary_classification {C ν k : ℝ} (hC : C ≠ 0) (hk : 0 < k) :
    (∀ q ∈ Ioo 0 k, zakharovIntegrand C ν k q = 0) ↔ ν = 1 ∨ ν = 9 / 2 := by
  constructor
  · intro h
    have hmid : zakharovIntegrand C ν k (k / 2) = 0 := h (k / 2) ⟨by linarith, by linarith⟩
    unfold zakharovIntegrand decayIntegrand collisionKernel at hmid
    have hker : (k / 2) ^ 2 * (k - k / 2) ^ 2 ≠ 0 := by
      have hsub : k - k / 2 = k / 2 := by ring
      rw [hsub]
      positivity
    rcases mul_eq_zero.mp hmid with hdec | hfac
    · rcases mul_eq_zero.mp hdec with hker0 | hbr
      · exact absurd hker0 hker
      · exact Or.inl ((powerBracket_eq_zero_iff hC (by linarith) (by linarith)).mp hbr)
    · exact Or.inr ((zakharovFactor_eq_zero_iff (by linarith) (by linarith)).mp hfac)
  · rintro (rfl | rfl)
    · intro q hq
      unfold zakharovIntegrand decayIntegrand
      rw [rayleighJeans_decay_bracket_zero hq.1 hq.2, mul_zero, zero_mul]
    · exact (zakharovSagdeev_stationary C k).1

/-! ## Section 4: Exact Locality Window `ν ∈ (4, 5)` & Positive Energy Flux -/

/-- Dimensionless Zakharov-folded integrand `J̃_ν(x) = J_ν(1, 1, x)` for `x ∈ (0, 1)`. -/
noncomputable def reducedZakharovIntegrand (ν x : ℝ) : ℝ :=
  zakharovIntegrand 1 ν 1 x

/-- Dimensionless Zakharov collision integral `I(ν) = ∫_0^1 J̃_ν(x) dx`. -/
noncomputable def reducedCollisionConst (ν : ℝ) : ℝ :=
  ∫ x in Ioo 0 1, reducedZakharovIntegrand ν x

/-- Energy flux `P_k(ν) = -∫_0^k 4π c k'³ St_Zak[n_ν](k') dk'` across wavenumber `k`. -/
noncomputable def powerEnergyFlux (c C ν k : ℝ) : ℝ :=
  -∫ k' in Ioo 0 k, 4 * π * c * k' ^ 3 * zakharovCollisionIntegral C ν k'

/-- Exact stationary Zakharov–Sagdeev energy flux constant
`P_ZS = 4π c C² ∫_0^1 I_dec(r⁻⁹/², 1, x) (-x ln x - (1 - x) ln(1 - x)) dx`. -/
noncomputable def zakharovFluxConst (c C : ℝ) : ℝ :=
  4 * π * c * C ^ 2 *
    ∫ x in Ioo 0 1,
      decayIntegrand (powerSpectrum 1 (9 / 2)) 1 x *
        (-(x * Real.log x) - (1 - x) * Real.log (1 - x))

private lemma zakharovIntegrand_symm (C ν k q : ℝ) :
    zakharovIntegrand C ν k (k - q) = zakharovIntegrand C ν k q := by
  unfold zakharovIntegrand zakharovFactor
  rw [decayIntegrand_symm, sub_sub_cancel]
  ring

private lemma Ioo_split_half_ae :
    (Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 : Set ℝ) =ᵐ[volume] Ioo 0 1 := by
  have hdiff : Ioo (0 : ℝ) 1 \ (Ioo 0 (1 / 2) ∪ Ioo (1 / 2) 1) = {1 / 2} := by
    ext x
    simp only [Set.mem_sdiff, mem_Ioo, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      push Not at h3
      have hge : 1 / 2 ≤ x := h3.1 h1
      have hle : x ≤ 1 / 2 := by
        by_contra hlt
        exact absurd h2 (not_lt.mpr (h3.2 (not_le.mp hlt)))
      linarith
    · rintro rfl; norm_num
  have hsub : Ioo (0 : ℝ) (1 / 2) ∪ Ioo (1 / 2) 1 ⊆ Ioo 0 1 :=
    union_subset (Ioo_subset_Ioo_right (by norm_num)) (Ioo_subset_Ioo_left (by norm_num))
  rw [MeasureTheory.ae_eq_set]
  constructor
  · rw [Set.sdiff_eq_empty.mpr hsub]; simp
  · rw [hdiff]; simp

/-- **Scaling of the Zakharov-folded integrand**:
for `k > 0` and `x ∈ (0, 1)`, `J_ν(C, k, k x) = C² k^(4 - 2ν) J̃_ν(x)`. -/
theorem zakharovIntegrand_scaling (C ν : ℝ) {k x : ℝ} (hk : 0 < k) (hx : 0 < x) (hx1 : x < 1) :
    zakharovIntegrand C ν k (k * x) =
      C ^ 2 * k ^ (4 - 2 * ν) * reducedZakharovIntegrand ν x := by
  have hx1' : 0 < 1 - x := sub_pos.mpr hx1
  unfold zakharovIntegrand reducedZakharovIntegrand decayIntegrand zakharovFactor
  have hsub : k - k * x = k * (1 - x) := by ring
  rw [hsub, collisionKernel_homogeneous]
  have hbr : collisionBracket (powerSpectrum C ν) k (k * x) (k * (1 - x)) =
      C ^ 2 * k ^ (-2 * ν) * collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) := by
    have hC_pull : ∀ a b d, collisionBracket (powerSpectrum C ν) a b d =
        C ^ 2 * collisionBracket (powerSpectrum 1 ν) a b d := by
      intro a b d; unfold collisionBracket powerSpectrum; ring
    rw [hC_pull]
    have hhom := collisionBracket_powerSpectrum_homogeneous (C := 1) (ν := ν) hk one_pos hx hx1'
    rw [mul_one] at hhom
    rw [hhom]
    ring
  rw [hbr]
  have hdiv1 : k / (k * x) = 1 / x := by field_simp [hk.ne', hx.ne']
  have hdiv2 : k / (k * (1 - x)) = 1 / (1 - x) := by field_simp [hk.ne', hx1'.ne']
  rw [hdiv1, hdiv2]
  have hexp : k ^ 4 * k ^ (-2 * ν) = k ^ (4 - 2 * ν) := by
    rw [show (k ^ 4 : ℝ) = k ^ (4 : ℝ) by norm_cast, ← rpow_add hk]
    congr 1; ring
  calc
    k ^ 4 * collisionKernel x (1 - x) *
        (C ^ 2 * k ^ (-2 * ν) * collisionBracket (powerSpectrum 1 ν) 1 x (1 - x)) *
        (1 - (1 / x) ^ (8 - 2 * ν) - (1 / (1 - x)) ^ (8 - 2 * ν))
      = C ^ 2 * (k ^ 4 * k ^ (-2 * ν)) *
          (collisionKernel x (1 - x) * collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) *
            (1 - (1 / x) ^ (8 - 2 * ν) - (1 / (1 - x)) ^ (8 - 2 * ν))) := by ring
    _ = C ^ 2 * k ^ (4 - 2 * ν) *
          (collisionKernel x (1 - x) * collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) *
            (1 - (1 / x) ^ (8 - 2 * ν) - (1 / (1 - x)) ^ (8 - 2 * ν))) := by rw [hexp]

/-- **Wavenumber scaling of the Zakharov-folded collision integral**:
for `k > 0`, `St_Zak[n_ν](k) = C² k^(5 - 2ν) I(ν)`. -/
theorem zakharovCollisionIntegral_scaling (C ν : ℝ) {k : ℝ} (hk : 0 < k) :
    zakharovCollisionIntegral C ν k = C ^ 2 * k ^ (5 - 2 * ν) * reducedCollisionConst ν := by
  unfold zakharovCollisionIntegral reducedCollisionConst
  have himg : (fun x : ℝ => k * x) '' Ioo 0 1 = Ioo 0 k := by
    ext q
    constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩
      exact ⟨mul_pos hk hx0, by nlinarith⟩
    · rintro ⟨hq0, hqk⟩
      exact ⟨q / k, ⟨div_pos hq0 hk, (div_lt_one hk).mpr hqk⟩, mul_div_cancel₀ q hk.ne'⟩
  rw [← himg]
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t => k * t) k (Ioo 0 1) x :=
    fun x _ => by simpa using ((hasDerivAt_id x).const_mul k).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => k * t) (Ioo 0 1) := fun a _ b _ h => mul_left_cancel₀ hk.ne' h
  rw [MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hderiv hinj]
  have hcongr : ∫ x in Ioo 0 1, |k| • zakharovIntegrand C ν k (k * x) =
      ∫ x in Ioo 0 1, (C ^ 2 * k ^ (5 - 2 * ν)) * reducedZakharovIntegrand ν x := by
    refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    rw [smul_eq_mul, abs_of_pos hk, zakharovIntegrand_scaling C ν hk hx.1 hx.2]
    have hpow : k * k ^ (4 - 2 * ν) = k ^ (5 - 2 * ν) := by
      rw [mul_comm, ← rpow_add_one hk.ne']
      congr 1; ring
    calc
      k * (C ^ 2 * k ^ (4 - 2 * ν) * reducedZakharovIntegrand ν x)
        = C ^ 2 * (k * k ^ (4 - 2 * ν)) * reducedZakharovIntegrand ν x := by ring
      _ = C ^ 2 * k ^ (5 - 2 * ν) * reducedZakharovIntegrand ν x := by rw [hpow]
  rw [hcongr, integral_const_mul]

/-- Auxiliary MVT bound: for any `α ∈ ℝ` and `x ∈ (0, 1/2]`,
`|(1 - x)^α - 1| ≤ |α| * max 1 ((1/2)^(α - 1)) * x`. -/
private lemma abs_one_sub_rpow_sub_one_le (α : ℝ) {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    |(1 - x) ^ α - 1| ≤ |α| * max 1 ((1 / 2 : ℝ) ^ (α - 1)) * x := by
  let f : ℝ → ℝ := fun t => (1 - t) ^ α
  have hderiv : ∀ t ∈ Icc (0 : ℝ) x, HasDerivAt f (-α * (1 - t) ^ (α - 1)) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    convert hsub.rpow_const (p := α) (Or.inl h1t.ne') using 1
    ring
  have hmvt := exists_hasDerivAt_eq_slope f (fun t => -α * (1 - t) ^ (α - 1)) hx0
    (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hderiv t (Ioo_subset_Icc_self ht))
  rcases hmvt with ⟨c, hc, hslope⟩
  have h1c_lo : (1 / 2 : ℝ) ≤ 1 - c := by linarith [hc.2]
  have h1c_hi : 1 - c ≤ 1 := by linarith [hc.1]
  have h1c_pos : 0 < 1 - c := by linarith
  have hfx : (1 - x) ^ α - 1 = (-α * (1 - c) ^ (α - 1)) * x := by
    have h0 : f 0 = 1 := by simp [f]
    have hmul : (f x - f 0) / (x - 0) * x = f x - f 0 := by
      rw [sub_zero]; exact div_mul_cancel₀ _ hx0.ne'
    rw [← hslope] at hmul
    rw [h0] at hmul
    exact hmul.symm
  rw [hfx, abs_mul, abs_mul, abs_neg, abs_of_pos hx0, abs_of_pos (rpow_pos_of_pos h1c_pos _)]
  have hpow_le : (1 - c) ^ (α - 1) ≤ max 1 ((1 / 2 : ℝ) ^ (α - 1)) := by
    rcases le_or_gt 0 (α - 1) with hα | hα
    · exact le_trans (by simpa using rpow_le_rpow h1c_pos.le h1c_hi hα) (le_max_left _ _)
    · exact le_trans (rpow_le_rpow_of_nonpos (by norm_num) h1c_lo hα.le) (le_max_right _ _)
  gcongr

private lemma integrableOn_rpow_Ioo {a s : ℝ} (ha : 0 < a) (hs : -1 < s) :
    IntegrableOn (fun x : ℝ => x ^ s) (Ioo 0 a) :=
  (intervalIntegral.integrableOn_Ioo_rpow_iff ha).mpr hs

private lemma not_integrableOn_rpow_Ioo {a s : ℝ} (ha : 0 < a) (hs : s ≤ -1) :
    ¬ IntegrableOn (fun x : ℝ => x ^ s) (Ioo 0 a) := by
  rw [intervalIntegral.integrableOn_Ioo_rpow_iff ha]
  exact not_lt.mpr hs

private lemma reducedZakharovIntegrand_integrableOn_half {ν : ℝ} (h4 : 4 < ν) (h5 : ν < 5) :
    IntegrableOn (reducedZakharovIntegrand ν) (Ioo 0 (1 / 2)) := by
  set M1 := |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) + (1 / 2 : ℝ) ^ (-ν) with hM1_def
  set p := 2 * ν - 8 with hp_def
  set M2 := |p| * max 1 ((1 / 2 : ℝ) ^ (p - 1)) with hM2_def
  have hM1_nn : 0 ≤ M1 := by positivity
  have hdom : IntegrableOn (fun x : ℝ => M1 * M2 * x ^ (4 - ν) + M1 * x ^ (ν - 5))
      (Ioo 0 (1 / 2)) := by
    refine ((integrableOn_rpow_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).const_mul _).add
      ((integrableOn_rpow_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by linarith)).const_mul _)
  have hmeas : AEStronglyMeasurable (reducedZakharovIntegrand ν)
      (volume.restrict (Ioo 0 (1 / 2))) :=
    ((continuousOn_zakharovIntegrand 1 ν one_pos).mono
      (Ioo_subset_Ioo_right (by norm_num))).aestronglyMeasurable measurableSet_Ioo
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hx0 : 0 < x := hx.1
  have hx_half : x ≤ 1 / 2 := hx.2.le
  have hx1 : 0 < 1 - x := by linarith
  have hdec_le : |decayIntegrand (powerSpectrum 1 ν) 1 x| ≤ M1 * x ^ (3 - ν) := by
    unfold decayIntegrand collisionKernel collisionBracket powerSpectrum
    simp only [one_mul, one_rpow]
    have hsplit : x ^ (-ν) * (1 - x) ^ (-ν) - (x ^ (-ν) + (1 - x) ^ (-ν)) =
        x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν) := by ring
    rw [hsplit, abs_mul]
    have hker_le : |x ^ 2 * (1 - x) ^ 2| ≤ x ^ 2 := by
      rw [abs_of_pos (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hx1))]
      have h1x_le1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg x]
    have h1x_le : (1 - x) ^ (-ν) ≤ (1 / 2 : ℝ) ^ (-ν) :=
      rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
    have hx_one_le : (1 : ℝ) ≤ x ^ (1 - ν) := by
      simpa [one_rpow] using
        rpow_le_rpow_of_nonpos hx0 (by linarith : x ≤ 1) (by linarith : 1 - ν ≤ 0)
    have hbr_le : |x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν)| ≤ M1 * x ^ (1 - ν) := by
      have htri := abs_sub (x ^ (-ν) * ((1 - x) ^ (-ν) - 1)) ((1 - x) ^ (-ν))
      have hterm1 : |x ^ (-ν) * ((1 - x) ^ (-ν) - 1)| ≤
          |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * x ^ (1 - ν) := by
        rw [abs_mul, abs_of_pos (rpow_pos_of_pos hx0 _)]
        have hm := abs_one_sub_rpow_sub_one_le (-ν) hx0 hx_half
        have hxpow : x ^ (-ν) * x = x ^ (1 - ν) := by
          rw [← rpow_add_one hx0.ne']; congr 1; ring
        calc x ^ (-ν) * |(1 - x) ^ (-ν) - 1|
            ≤ x ^ (-ν) * (|(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * x) :=
              mul_le_mul_of_nonneg_left hm (rpow_pos_of_pos hx0 _).le
          _ = |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * (x ^ (-ν) * x) := by ring
          _ = |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * x ^ (1 - ν) := by rw [hxpow]
      have hterm2 : |(1 - x) ^ (-ν)| ≤ (1 / 2 : ℝ) ^ (-ν) * x ^ (1 - ν) := by
        rw [abs_of_pos (rpow_pos_of_pos hx1 _)]
        calc (1 - x) ^ (-ν) ≤ (1 / 2 : ℝ) ^ (-ν) := h1x_le
          _ = (1 / 2 : ℝ) ^ (-ν) * 1 := (mul_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (-ν) * x ^ (1 - ν) :=
              mul_le_mul_of_nonneg_left hx_one_le (by positivity)
      calc |x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν)|
          ≤ |x ^ (-ν) * ((1 - x) ^ (-ν) - 1)| + |(1 - x) ^ (-ν)| := htri
        _ ≤ |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * x ^ (1 - ν) +
            (1 / 2 : ℝ) ^ (-ν) * x ^ (1 - ν) := add_le_add hterm1 hterm2
        _ = M1 * x ^ (1 - ν) := by rw [hM1_def]; ring
    have hmul := mul_le_mul hker_le hbr_le (abs_nonneg _) (sq_nonneg x)
    have hpow : x ^ 2 * x ^ (1 - ν) = x ^ (3 - ν) := by
      rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← rpow_add hx0]
      congr 1; ring
    calc |x ^ 2 * (1 - x) ^ 2| * |x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν)|
        ≤ x ^ 2 * (M1 * x ^ (1 - ν)) := hmul
      _ = M1 * (x ^ 2 * x ^ (1 - ν)) := by ring
      _ = M1 * x ^ (3 - ν) := by rw [hpow]
  have hfac_le : |zakharovFactor ν 1 x| ≤ M2 * x + x ^ p := by
    unfold zakharovFactor
    have hr1 : (1 / x) ^ (8 - 2 * ν) = x ^ p := by
      rw [one_div, inv_rpow hx0.le, ← rpow_neg hx0.le, hp_def]; congr 1; ring
    have hr2 : (1 / (1 - x)) ^ (8 - 2 * ν) = (1 - x) ^ p := by
      rw [one_div, inv_rpow hx1.le, ← rpow_neg hx1.le, hp_def]; congr 1; ring
    rw [hr1, hr2]
    have hre : 1 - x ^ p - (1 - x) ^ p = (1 - (1 - x) ^ p) - x ^ p := by ring
    rw [hre]
    calc |(1 - (1 - x) ^ p) - x ^ p|
        ≤ |1 - (1 - x) ^ p| + |x ^ p| := abs_sub _ _
      _ = |(1 - x) ^ p - 1| + x ^ p := by
          rw [abs_sub_comm, abs_of_pos (rpow_pos_of_pos hx0 _)]
      _ ≤ M2 * x + x ^ p := by
          have := abs_one_sub_rpow_sub_one_le p hx0 hx_half
          linarith
  rw [Real.norm_eq_abs]
  unfold reducedZakharovIntegrand zakharovIntegrand
  rw [abs_mul]
  have hprod := mul_le_mul hdec_le hfac_le (abs_nonneg _)
    (mul_nonneg hM1_nn (rpow_pos_of_pos hx0 _).le)
  have hp1 : x ^ (3 - ν) * x = x ^ (4 - ν) := by
    rw [← rpow_add_one hx0.ne']; congr 1; ring
  have hp2 : x ^ (3 - ν) * x ^ p = x ^ (ν - 5) := by
    rw [← rpow_add hx0, hp_def]; congr 1; ring
  calc |decayIntegrand (powerSpectrum 1 ν) 1 x| * |zakharovFactor ν 1 x|
      ≤ M1 * x ^ (3 - ν) * (M2 * x + x ^ p) := hprod
    _ = M1 * M2 * (x ^ (3 - ν) * x) + M1 * (x ^ (3 - ν) * x ^ p) := by ring
    _ = M1 * M2 * x ^ (4 - ν) + M1 * x ^ (ν - 5) := by rw [hp1, hp2]

private lemma reducedZakharovIntegrand_integrableOn {ν : ℝ} (h4 : 4 < ν) (h5 : ν < 5) :
    IntegrableOn (reducedZakharovIntegrand ν) (Ioo 0 1) := by
  have hleft : IntegrableOn (reducedZakharovIntegrand ν) (Ioo 0 (1 / 2)) :=
    reducedZakharovIntegrand_integrableOn_half h4 h5
  have hright : IntegrableOn (reducedZakharovIntegrand ν) (Ioo (1 / 2) 1) := by
    have himg : (fun x : ℝ => 1 - x) '' Ioo 0 (1 / 2) = Ioo (1 / 2) 1 := by
      ext y; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
      · rintro ⟨hy0, hy1⟩; exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
    rw [← himg]
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt (fun t : ℝ => 1 - t) (-1)
        (Ioo 0 (1 / 2)) x := fun x _ => ((hasDerivAt_id x).const_sub 1).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ => 1 - t) (Ioo 0 (1 / 2)) := fun a _ b _ h => by linarith
    rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
      hderiv hinj]
    refine MeasureTheory.IntegrableOn.congr_fun hleft (fun x _ => ?_) measurableSet_Ioo
    simp only [abs_neg, abs_one, one_smul]
    exact (zakharovIntegrand_symm 1 ν 1 x).symm
  exact (hleft.union hright).congr_set_ae Ioo_split_half_ae.symm

/-- **Exact locality (integrability) of the Zakharov-folded collision integral for `ν ∈ (4, 5)`**:
for any `C ∈ ℝ`, `k > 0`, and `4 < ν < 5` (with `ν = 9/2` at the exact midpoint),
`J_ν(C, k, ·)` is Lebesgue integrable on `(0, k)`. -/
theorem zakharovIntegrand_integrableOn (C : ℝ) {ν k : ℝ} (hk : 0 < k) (h4 : 4 < ν) (h5 : ν < 5) :
    IntegrableOn (zakharovIntegrand C ν k) (Ioo 0 k) := by
  have himg : (fun x : ℝ => k * x) '' Ioo 0 1 = Ioo 0 k := by
    ext q; constructor
    · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨mul_pos hk hx0, by nlinarith⟩
    · rintro ⟨hq0, hqk⟩
      exact ⟨q / k, ⟨div_pos hq0 hk, (div_lt_one hk).mpr hqk⟩, mul_div_cancel₀ q hk.ne'⟩
  rw [← himg]
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => k * t) k (Ioo 0 1) x :=
    fun x _ => by simpa using ((hasDerivAt_id x).const_mul k).hasDerivWithinAt
  have hinj : InjOn (fun t : ℝ => k * t) (Ioo 0 1) := fun a _ b _ h => mul_left_cancel₀ hk.ne' h
  rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    hderiv hinj]
  have hint : IntegrableOn (fun x => |k| * (C ^ 2 * k ^ (4 - 2 * ν)) * reducedZakharovIntegrand ν x)
      (Ioo 0 1) :=
    (reducedZakharovIntegrand_integrableOn h4 h5).const_mul (|k| * (C ^ 2 * k ^ (4 - 2 * ν)))
  refine MeasureTheory.IntegrableOn.congr_fun hint (fun x hx => ?_) measurableSet_Ioo
  rw [smul_eq_mul, zakharovIntegrand_scaling C ν hk hx.1 hx.2]
  ring

private lemma bracket_lower_bound_gt_one {ν : ℝ} (hν : 1 < ν) :
    ∃ δ c : ℝ, 0 < δ ∧ δ ≤ 1 / 2 ∧ 0 < c ∧
      ∀ x ∈ Ioo 0 δ, c * x ^ (1 - ν) ≤ collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) := by
  have hconv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), ν * x ≤ (1 - x) ^ (-ν) - 1 := by
    intro x hx
    have hderiv : ∀ t ∈ Icc (0 : ℝ) x,
        HasDerivAt (fun s : ℝ => (1 - s) ^ (-ν)) (ν * (1 - t) ^ (-ν - 1)) t := by
      intro t ht
      have h1t : 0 < 1 - t := by linarith [ht.2, hx.2]
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
      convert hsub.rpow_const (p := -ν) (Or.inl h1t.ne') using 1
      ring
    have hmvt := exists_hasDerivAt_eq_slope (fun s : ℝ => (1 - s) ^ (-ν))
      (fun t => ν * (1 - t) ^ (-ν - 1)) hx.1
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => hderiv t (Ioo_subset_Icc_self ht))
    rcases hmvt with ⟨c, hc, hslope⟩
    have h1c_le : 1 - c ≤ 1 := by linarith [hc.1]
    have h1c_pos : 0 < 1 - c := by linarith [hc.2, hx.2]
    have hpow_ge : (1 : ℝ) ≤ (1 - c) ^ (-ν - 1) := by
      simpa [one_rpow] using
        rpow_le_rpow_of_nonpos h1c_pos h1c_le (by linarith : -ν - 1 ≤ 0)
    have hslope' : (1 - x) ^ (-ν) - 1 = ν * (1 - c) ^ (-ν - 1) * x := by
      have hxne : x ≠ 0 := hx.1.ne'
      have hsub0 : ((1 - x) ^ (-ν) - (1 - 0) ^ (-ν)) / (x - 0) * x = (1 - x) ^ (-ν) - 1 := by
        simp [div_mul_cancel₀ _ hxne]
      rw [← hslope] at hsub0
      exact hsub0.symm
    rw [hslope']
    have hνx : 0 ≤ ν * x := mul_nonneg (by linarith) hx.1.le
    nlinarith
  set A := (1 / 2 : ℝ) ^ (-ν) with hA_def
  set δ := min (1 / 2) ((ν / (2 * A)) ^ (1 / (ν - 1))) with hδ_def
  have hA_pos : 0 < A := by positivity
  have hδ_pos : 0 < δ := lt_min (by norm_num) (rpow_pos_of_pos (by positivity) _)
  have hδ_half : δ ≤ 1 / 2 := min_le_left _ _
  refine ⟨δ, ν / 2, hδ_pos, hδ_half, by linarith, fun x hx => ?_⟩
  have hx0 : 0 < x := hx.1
  have hx_half : x < 1 / 2 := lt_of_lt_of_le hx.2 hδ_half
  have h1x_le : (1 - x) ^ (-ν) ≤ A :=
    rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
  have hx_le_pow : x ≤ (ν / (2 * A)) ^ (1 / (ν - 1)) := le_trans hx.2.le (min_le_right _ _)
  have hA_le : A ≤ (ν / 2) * x ^ (1 - ν) := by
    have h1 : x ^ (ν - 1) ≤ ((ν / (2 * A)) ^ (1 / (ν - 1))) ^ (ν - 1) :=
      rpow_le_rpow hx0.le hx_le_pow (by linarith)
    rw [← rpow_mul (by positivity), one_div_mul_cancel (by linarith : ν - 1 ≠ 0), rpow_one] at h1
    have h2 : A * x ^ (ν - 1) ≤ ν / 2 := by
      have := mul_le_mul_of_nonneg_left h1 hA_pos.le
      have hsimp : A * (ν / (2 * A)) = ν / 2 := by field_simp [hA_pos.ne']
      linarith
    have h3 : x ^ (ν - 1) * x ^ (1 - ν) = 1 := by
      rw [← rpow_add hx0]; simp
    have h4 := mul_le_mul_of_nonneg_right h2 (rpow_pos_of_pos hx0 (1 - ν)).le
    calc A = A * (x ^ (ν - 1) * x ^ (1 - ν)) := by rw [h3, mul_one]
      _ = A * x ^ (ν - 1) * x ^ (1 - ν) := by ring
      _ ≤ ν / 2 * x ^ (1 - ν) := h4
  have hbr_eq : collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) =
      x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν) := by
    unfold collisionBracket powerSpectrum; simp only [one_mul, one_rpow]; ring
  rw [hbr_eq]
  have hconv_x : ν * x ≤ (1 - x) ^ (-ν) - 1 := hconv x ⟨hx0, hx_half⟩
  have hmul : ν * x ^ (1 - ν) ≤ x ^ (-ν) * ((1 - x) ^ (-ν) - 1) := by
    have hxpow : x ^ (-ν) * x = x ^ (1 - ν) := by
      rw [← rpow_add_one hx0.ne']; congr 1; ring
    calc ν * x ^ (1 - ν) = x ^ (-ν) * (ν * x) := by rw [← hxpow]; ring
      _ ≤ x ^ (-ν) * ((1 - x) ^ (-ν) - 1) :=
          mul_le_mul_of_nonneg_left hconv_x (rpow_pos_of_pos hx0 _).le
  linarith

/-- **Divergence (non-integrability) outside the locality window `(4, 5)`**:
for `C ≠ 0`, `k > 0`, `ν ≠ 1`, and either `ν ≤ 4` or `ν ≥ 5`, `J_ν(C, k, ·)` is NOT
Lebesgue integrable on `(0, k)`. -/
theorem zakharovIntegrand_not_integrableOn {C ν k : ℝ} (hC : C ≠ 0) (hk : 0 < k)
    (hν1 : ν ≠ 1) (hout : ν ≤ 4 ∨ 5 ≤ ν) :
    ¬ IntegrableOn (zakharovIntegrand C ν k) (Ioo 0 k) := by
  intro hint
  have hred : IntegrableOn (reducedZakharovIntegrand ν) (Ioo 0 1) := by
    have himg : (fun x : ℝ => k * x) '' Ioo 0 1 = Ioo 0 k := by
      ext q; constructor
      · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨mul_pos hk hx0, by nlinarith⟩
      · rintro ⟨hq0, hqk⟩
        exact ⟨q / k, ⟨div_pos hq0 hk, (div_lt_one hk).mpr hqk⟩, mul_div_cancel₀ q hk.ne'⟩
    rw [← himg] at hint
    have hderiv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivWithinAt (fun t : ℝ => k * t) k (Ioo 0 1) x :=
      fun x _ => by simpa using ((hasDerivAt_id x).const_mul k).hasDerivWithinAt
    have hinj : InjOn (fun t : ℝ => k * t) (Ioo 0 1) := fun a _ b _ h => mul_left_cancel₀ hk.ne' h
    rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
      hinj] at hint
    have hfac_ne : |k| * (C ^ 2 * k ^ (4 - 2 * ν)) ≠ 0 := by
      have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
      positivity
    have hscaled : IntegrableOn
        (fun x => (|k| * (C ^ 2 * k ^ (4 - 2 * ν)))⁻¹ *
          (|k| • zakharovIntegrand C ν k (k * x))) (Ioo 0 1) :=
      hint.const_mul (|k| * (C ^ 2 * k ^ (4 - 2 * ν)))⁻¹
    refine MeasureTheory.IntegrableOn.congr_fun hscaled (fun x hx => ?_) measurableSet_Ioo
    rw [smul_eq_mul, zakharovIntegrand_scaling C ν hk hx.1 hx.2]
    field_simp [hfac_ne]
  have hcontra : ∀ {δ c s : ℝ}, 0 < δ → δ ≤ 1 → 0 < c → s ≤ -1 →
      (∀ x ∈ Ioo 0 δ, c * x ^ s ≤ |reducedZakharovIntegrand ν x|) → False := by
    intro δ c s hδ hδ1 hc hs hlb
    have hsub : IntegrableOn (reducedZakharovIntegrand ν) (Ioo 0 δ) :=
      hred.mono_set (Ioo_subset_Ioo_right hδ1)
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ s) (Ioo 0 δ) := by
      have hmeas : AEStronglyMeasurable (fun x : ℝ => x ^ s) (volume.restrict (Ioo 0 δ)) :=
        (ContinuousOn.rpow_const continuousOn_id fun x hx => Or.inl hx.1.ne').aestronglyMeasurable
          measurableSet_Ioo
      refine (hsub.norm.const_mul c⁻¹).mono' hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      rw [Real.norm_eq_abs, abs_of_pos (rpow_pos_of_pos hx.1 s), Real.norm_eq_abs]
      have h1 := hlb x hx
      calc x ^ s = c⁻¹ * (c * x ^ s) := by field_simp [hc.ne']
        _ ≤ c⁻¹ * |reducedZakharovIntegrand ν x| :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
    exact not_integrableOn_rpow_Ioo hδ hs hrpow_int
  rcases hout with hle4 | hge5
  · rcases lt_or_gt_of_ne hν1 with hlt1 | hgt1
    · -- Case 1: ν < 1
      have hlim : Tendsto (fun x : ℝ => collisionBracket (powerSpectrum 1 ν) 1 x (1 - x))
          (𝓝[>] 0) (𝓝 (-1)) := by
        have h_eq : ∀ᶠ x in 𝓝[>] (0 : ℝ),
            collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) =
              x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν) := by
          filter_upwards [self_mem_nhdsWithin] with x _
          unfold collisionBracket powerSpectrum; simp only [one_mul, one_rpow]; ring
        rw [tendsto_congr' h_eq]
        have hterm2 : Tendsto (fun x : ℝ => (1 - x) ^ (-ν)) (𝓝[>] 0) (𝓝 1) := by
          have hc : ContinuousAt (fun x : ℝ => (1 - x) ^ (-ν)) 0 :=
            ((continuousAt_const.sub continuousAt_id).rpow_const (Or.inl (by norm_num)))
          simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
        have hterm1 : Tendsto (fun x : ℝ => x ^ (-ν) * ((1 - x) ^ (-ν) - 1)) (𝓝[>] 0) (𝓝 0) := by
          set M := |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1))
          have hpow0 : Tendsto (fun x : ℝ => M * x ^ (1 - ν)) (𝓝[>] 0) (𝓝 0) := by
            have hc := (Real.continuous_rpow_const (by linarith : 0 ≤ 1 - ν)).continuousAt (x := 0)
            have h0 : (0 : ℝ) ^ (1 - ν) = 0 := zero_rpow (by linarith)
            simpa [h0] using (hc.tendsto.mono_left nhdsWithin_le_nhds).const_mul M
          refine squeeze_zero_norm' ?_ hpow0
          filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with x hx
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (rpow_pos_of_pos hx.1 _)]
          have hm := abs_one_sub_rpow_sub_one_le (-ν) hx.1 hx.2.le
          have hxpow : x ^ (-ν) * x = x ^ (1 - ν) := by
            rw [← rpow_add_one hx.1.ne']; congr 1; ring
          calc x ^ (-ν) * |(1 - x) ^ (-ν) - 1|
              ≤ x ^ (-ν) * (M * x) := mul_le_mul_of_nonneg_left hm (rpow_pos_of_pos hx.1 _).le
            _ = M * (x ^ (-ν) * x) := by ring
            _ = M * x ^ (1 - ν) := by rw [hxpow]
        simpa using hterm1.sub hterm2
      have hev : ∀ᶠ x in 𝓝[>] (0 : ℝ),
          collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) < -(1 / 2 : ℝ) :=
        hlim.eventually (gt_mem_nhds (by norm_num))
      rcases mem_nhdsGT_iff_exists_Ioo_subset.mp hev with ⟨δ₀, hδ₀, hIoo⟩
      set δ := min (1 / 2) δ₀
      have hδ : 0 < δ := lt_min (by norm_num) hδ₀
      refine hcontra hδ (le_trans (min_le_left _ _) (by norm_num))
        (by norm_num : (0 : ℝ) < 1 / 8) (by linarith : 2 * ν - 6 ≤ -1) ?_
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx_half : x < 1 / 2 := lt_of_lt_of_le hx.2 (min_le_left _ _)
      have hx1 : 0 < 1 - x := by linarith
      have hbr_lt : collisionBracket (powerSpectrum 1 ν) 1 x (1 - x) < -(1 / 2) :=
        hIoo ⟨hx0, lt_of_lt_of_le hx.2 (min_le_right _ _)⟩
      have hbr_abs : 1 / 2 ≤ |collisionBracket (powerSpectrum 1 ν) 1 x (1 - x)| := by
        rw [abs_of_neg (by linarith)]; linarith
      have hfac_abs : x ^ (2 * ν - 8) ≤ |zakharovFactor ν 1 x| := by
        unfold zakharovFactor
        have hr1 : (1 / x) ^ (8 - 2 * ν) = x ^ (2 * ν - 8) := by
          rw [one_div, inv_rpow hx0.le, ← rpow_neg hx0.le]; congr 1; ring
        have hr2 : (1 / (1 - x)) ^ (8 - 2 * ν) = (1 - x) ^ (2 * ν - 8) := by
          rw [one_div, inv_rpow hx1.le, ← rpow_neg hx1.le]; congr 1; ring
        rw [hr1, hr2]
        have h1x_ge : (1 : ℝ) ≤ (1 - x) ^ (2 * ν - 8) := by
          simpa [one_rpow] using
            rpow_le_rpow_of_nonpos hx1 (by linarith : 1 - x ≤ 1) (by linarith : 2 * ν - 8 ≤ 0)
        rw [abs_of_neg (by linarith [rpow_pos_of_pos hx0 (2 * ν - 8)])]
        linarith
      unfold reducedZakharovIntegrand zakharovIntegrand decayIntegrand collisionKernel
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hx1))]
      have h1x2 : (1 / 4 : ℝ) * x ^ 2 ≤ x ^ 2 * (1 - x) ^ 2 := by
        have h1x_sq : (1 / 4 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      have hpow : x ^ 2 * x ^ (2 * ν - 8) = x ^ (2 * ν - 6) := by
        rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← rpow_add hx0]; congr 1; ring
      calc (1 / 8 : ℝ) * x ^ (2 * ν - 6)
          = (1 / 4 * x ^ 2) * (1 / 2) * x ^ (2 * ν - 8) := by rw [← hpow]; ring
        _ ≤ (x ^ 2 * (1 - x) ^ 2) * |collisionBracket (powerSpectrum 1 ν) 1 x (1 - x)| *
            |zakharovFactor ν 1 x| := by
            refine mul_le_mul (mul_le_mul h1x2 hbr_abs (by norm_num) (by positivity))
              hfac_abs (by positivity) (by positivity)
    · -- Case 2: 1 < ν ≤ 4
      rcases bracket_lower_bound_gt_one hgt1 with ⟨δ, c, hδ, hδ_half, hc, hbr_lb⟩
      refine hcontra hδ (le_trans hδ_half (by norm_num)) (by positivity : 0 < c / 4)
        (by linarith : ν - 5 ≤ -1) ?_
      intro x hx
      have hx0 : 0 < x := hx.1
      have hx_half : x < 1 / 2 := lt_of_lt_of_le hx.2 hδ_half
      have hx1 : 0 < 1 - x := by linarith
      have hbr_abs : c * x ^ (1 - ν) ≤ |collisionBracket (powerSpectrum 1 ν) 1 x (1 - x)| :=
        le_trans (hbr_lb x hx) (le_abs_self _)
      have hfac_abs : x ^ (2 * ν - 8) ≤ |zakharovFactor ν 1 x| := by
        unfold zakharovFactor
        have hr1 : (1 / x) ^ (8 - 2 * ν) = x ^ (2 * ν - 8) := by
          rw [one_div, inv_rpow hx0.le, ← rpow_neg hx0.le]; congr 1; ring
        have hr2 : (1 / (1 - x)) ^ (8 - 2 * ν) = (1 - x) ^ (2 * ν - 8) := by
          rw [one_div, inv_rpow hx1.le, ← rpow_neg hx1.le]; congr 1; ring
        rw [hr1, hr2]
        have h1x_ge : (1 : ℝ) ≤ (1 - x) ^ (2 * ν - 8) := by
          simpa [one_rpow] using
            rpow_le_rpow_of_nonpos hx1 (by linarith : 1 - x ≤ 1) (by linarith : 2 * ν - 8 ≤ 0)
        rw [abs_of_neg (by linarith [rpow_pos_of_pos hx0 (2 * ν - 8)])]
        linarith
      unfold reducedZakharovIntegrand zakharovIntegrand decayIntegrand collisionKernel
      rw [abs_mul, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hx1))]
      have h1x2 : (1 / 4 : ℝ) * x ^ 2 ≤ x ^ 2 * (1 - x) ^ 2 := by
        have h1x_sq : (1 / 4 : ℝ) ≤ (1 - x) ^ 2 := by nlinarith
        nlinarith [sq_nonneg x]
      have hpow : x ^ 2 * x ^ (1 - ν) * x ^ (2 * ν - 8) = x ^ (ν - 5) := by
        rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← rpow_add hx0, ← rpow_add hx0]
        congr 1; ring
      calc (c / 4) * x ^ (ν - 5)
          = (1 / 4 * x ^ 2) * (c * x ^ (1 - ν)) * x ^ (2 * ν - 8) := by rw [← hpow]; ring
        _ ≤ (x ^ 2 * (1 - x) ^ 2) * |collisionBracket (powerSpectrum 1 ν) 1 x (1 - x)| *
            |zakharovFactor ν 1 x| := by
            refine mul_le_mul (mul_le_mul h1x2 hbr_abs (by positivity) (by positivity))
              hfac_abs (by positivity) (by positivity)
  · -- Case 3: ν ≥ 5
    rcases bracket_lower_bound_gt_one (by linarith : 1 < ν) with ⟨δ, c, hδ, _hδ_half, hc, hbr_lb⟩
    set δ' := min δ (1 / 4)
    have hδ' : 0 < δ' := lt_min hδ (by norm_num)
    refine hcontra hδ' (le_trans (min_le_right _ _) (by norm_num)) (by positivity : 0 < c / 8)
      (by linarith : 4 - ν ≤ -1) ?_
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx_qtr : x < 1 / 4 := lt_of_lt_of_le hx.2 (min_le_right _ _)
    have hx_δ : x ∈ Ioo 0 δ := ⟨hx0, lt_of_lt_of_le hx.2 (min_le_left _ _)⟩
    have hx1 : 0 < 1 - x := by linarith
    have hp : (2 : ℝ) ≤ 2 * ν - 8 := by linarith
    have hbr_abs : c * x ^ (1 - ν) ≤ |collisionBracket (powerSpectrum 1 ν) 1 x (1 - x)| :=
      le_trans (hbr_lb x hx_δ) (le_abs_self _)
    have hfac_lb : (1 / 2 : ℝ) * x ≤ zakharovFactor ν 1 x := by
      unfold zakharovFactor
      have hr1 : (1 / x) ^ (8 - 2 * ν) = x ^ (2 * ν - 8) := by
        rw [one_div, inv_rpow hx0.le, ← rpow_neg hx0.le]; congr 1; ring
      have hr2 : (1 / (1 - x)) ^ (8 - 2 * ν) = (1 - x) ^ (2 * ν - 8) := by
        rw [one_div, inv_rpow hx1.le, ← rpow_neg hx1.le]; congr 1; ring
      rw [hr1, hr2]
      have hx_pow_le : x ^ (2 * ν - 8) ≤ x ^ 2 := by
        simpa [show (x ^ (2 : ℝ)) = x ^ 2 by norm_cast] using
          rpow_le_rpow_of_exponent_ge hx0 (by linarith) hp
      have h1x_pow_le : (1 - x) ^ (2 * ν - 8) ≤ (1 - x) ^ 2 := by
        simpa [show ((1 - x) ^ (2 : ℝ)) = (1 - x) ^ 2 by norm_cast] using
          rpow_le_rpow_of_exponent_ge hx1 (by linarith) hp
      nlinarith
    have hfac_abs : (1 / 2 : ℝ) * x ≤ |zakharovFactor ν 1 x| :=
      le_trans hfac_lb (le_abs_self _)
    unfold reducedZakharovIntegrand zakharovIntegrand decayIntegrand collisionKernel
    rw [abs_mul, abs_mul, abs_of_pos (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hx1))]
    have h1x2 : (1 / 4 : ℝ) * x ^ 2 ≤ x ^ 2 * (1 - x) ^ 2 := by nlinarith [sq_nonneg x]
    have hpow : x ^ 2 * x ^ (1 - ν) * x = x ^ (4 - ν) := by
      rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← rpow_add hx0, ← rpow_add_one hx0.ne']
      congr 1; ring
    calc (c / 8) * x ^ (4 - ν)
        = (1 / 4 * x ^ 2) * (c * x ^ (1 - ν)) * (1 / 2 * x) := by rw [← hpow]; ring
      _ ≤ (x ^ 2 * (1 - x) ^ 2) * |collisionBracket (powerSpectrum 1 ν) 1 x (1 - x)| *
          |zakharovFactor ν 1 x| := by
          refine mul_le_mul (mul_le_mul h1x2 hbr_abs (by positivity) (by positivity))
            hfac_abs (by positivity) (by positivity)

/-- **Complete characterization of the locality window `(4, 5)`**:
for `C ≠ 0`, `k > 0`, and `ν ≠ 1`, the Zakharov-folded collision integrand is Lebesgue integrable
on `(0, k)` if and only if `4 < ν < 5`. -/
theorem zakharov_locality_window_iff {C ν k : ℝ} (hC : C ≠ 0) (hk : 0 < k) (hν1 : ν ≠ 1) :
    IntegrableOn (zakharovIntegrand C ν k) (Ioo 0 k) ↔ 4 < ν ∧ ν < 5 := by
  constructor
  · intro hint
    by_contra h
    push Not at h
    rcases le_or_gt ν 4 with hle4 | hgt4
    · exact zakharovIntegrand_not_integrableOn hC hk hν1 (Or.inl hle4) hint
    · exact zakharovIntegrand_not_integrableOn hC hk hν1 (Or.inr (h hgt4)) hint
  · rintro ⟨h4, h5⟩
    exact zakharovIntegrand_integrableOn C hk h4 h5

/-- **Convergence of the matched-cutoff collision integral to the Zakharov-folded integral**:
for `4 < ν < 5` and `k > 0`, as `ε → 0⁺`, `St_ε[n_ν](k) → St_Zak[n_ν](k)`. -/
theorem cutoffCollisionIntegral_tendsto (C : ℝ) {ν k : ℝ} (hk : 0 < k) (h4 : 4 < ν) (h5 : ν < 5) :
    Tendsto (cutoffCollisionIntegral (powerSpectrum C ν) k) (𝓝[>] 0)
      (𝓝 (zakharovCollisionIntegral C ν k)) := by
  have hint : IntegrableOn (zakharovIntegrand C ν k) (Ioo 0 k) :=
    zakharovIntegrand_integrableOn C hk h4 h5
  have hcongr : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      cutoffCollisionIntegral (powerSpectrum C ν) k ε =
        ∫ q in Ioo 0 k, (Ioo ε (k - ε)).indicator (zakharovIntegrand C ν k) q := by
    filter_upwards [Ioo_mem_nhdsGT (half_pos hk)] with ε hε
    rw [cutoff_zakharov_transformation C ν hε.1 hε.2]
    have hsub : Ioo ε (k - ε) ⊆ Ioo 0 k :=
      fun q hq => ⟨lt_trans hε.1 hq.1, by linarith [hε.1, hq.2]⟩
    rw [MeasureTheory.setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub]
  rw [tendsto_congr' hcongr]
  unfold zakharovCollisionIntegral
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
    (fun q => ‖zakharovIntegrand C ν k q‖) ?_ ?_ hint.norm ?_
  · exact Eventually.of_forall fun ε =>
      hint.aestronglyMeasurable.indicator measurableSet_Ioo
  · exact Eventually.of_forall fun ε => Eventually.of_forall fun q => by
      by_cases hq : q ∈ Ioo ε (k - ε)
      · simp [hq]
      · simp [hq]
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        (Ioo ε (k - ε)).indicator (zakharovIntegrand C ν k) q = zakharovIntegrand C ν k q := by
      have hmin : 0 < min q (k - q) := lt_min hq.1 (sub_pos.mpr hq.2)
      filter_upwards [Ioo_mem_nhdsGT hmin] with ε hε
      have hmem : q ∈ Ioo ε (k - ε) := by
        have h1 : ε < q := lt_of_lt_of_le hε.2 (min_le_left _ _)
        have h2 : ε < k - q := lt_of_lt_of_le hε.2 (min_le_right _ _)
        exact ⟨h1, by linarith⟩
      simp [hmem]
    exact tendsto_const_nhds.congr' (hev.mono fun _ h => h.symm)

/-- **Strict sign of the Zakharov-folded collision integral below `9/2`**:
for `C ≠ 0`, `k > 0`, and `4 < ν < 9/2`, `St_Zak[n_ν](k) < 0`. -/
theorem zakharovCollisionIntegral_neg_of_lt {C ν k : ℝ} (hC : C ≠ 0) (hk : 0 < k)
    (h4 : 4 < ν) (hν : ν < 9 / 2) :
    zakharovCollisionIntegral C ν k < 0 := by
  have hint := zakharovIntegrand_integrableOn C hk h4 (by linarith)
  have hneg : ∀ q ∈ Ioo 0 k, zakharovIntegrand C ν k q < 0 := fun q hq => by
    unfold zakharovIntegrand decayIntegrand collisionKernel
    have hker : 0 < q ^ 2 * (k - q) ^ 2 :=
      mul_pos (sq_pos_of_pos hq.1) (sq_pos_of_pos (sub_pos.mpr hq.2))
    have hbr : 0 < collisionBracket (powerSpectrum C ν) k q (k - q) :=
      powerBracket_pos_of_gt_one hC hq.1 hq.2 (by linarith)
    have hfac : zakharovFactor ν k q < 0 := zakharovFactor_neg_of_lt hq.1 hq.2 hν
    exact mul_neg_of_pos_of_neg (mul_pos hker hbr) hfac
  have hpos : 0 < ∫ q in Ioo 0 k, (-zakharovIntegrand C ν k q) := by
    refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint.neg).mpr ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
      exact neg_nonneg.mpr (hneg q hq).le
    · have hsupp : Ioo 0 k ⊆ Function.support (fun q => -zakharovIntegrand C ν k q) := by
        intro q hq
        simp only [Function.mem_support, neg_ne_zero]
        exact (hneg q hq).ne
      change 0 < volume (Function.support (fun q => -zakharovIntegrand C ν k q) ∩ Ioo 0 k)
      rw [inter_eq_right.mpr hsupp, Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (by linarith)
  unfold zakharovCollisionIntegral
  rw [integral_neg] at hpos
  linarith

/-- **Strict sign of the Zakharov-folded collision integral above `9/2`**:
for `C ≠ 0`, `k > 0`, and `9/2 < ν < 5`, `0 < St_Zak[n_ν](k)`. -/
theorem zakharovCollisionIntegral_pos_of_gt {C ν k : ℝ} (hC : C ≠ 0) (hk : 0 < k)
    (hν : 9 / 2 < ν) (h5 : ν < 5) :
    0 < zakharovCollisionIntegral C ν k := by
  have hint := zakharovIntegrand_integrableOn C hk (by linarith) h5
  have hpos_pt : ∀ q ∈ Ioo 0 k, 0 < zakharovIntegrand C ν k q := fun q hq => by
    unfold zakharovIntegrand decayIntegrand collisionKernel
    have hker : 0 < q ^ 2 * (k - q) ^ 2 :=
      mul_pos (sq_pos_of_pos hq.1) (sq_pos_of_pos (sub_pos.mpr hq.2))
    have hbr : 0 < collisionBracket (powerSpectrum C ν) k q (k - q) :=
      powerBracket_pos_of_gt_one hC hq.1 hq.2 (by linarith)
    have hfac : 0 < zakharovFactor ν k q := zakharovFactor_pos_of_gt hq.1 hq.2 hν
    exact mul_pos (mul_pos hker hbr) hfac
  unfold zakharovCollisionIntegral
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hint).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with q hq
    exact (hpos_pt q hq).le
  · have hsupp : Ioo 0 k ⊆ Function.support (zakharovIntegrand C ν k) := by
      intro q hq; exact (hpos_pt q hq).ne'
    rw [inter_eq_right.mpr hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by linarith)

/-- **Explicit formula for the power-law energy flux**:
for `ν < 9/2` and `k > 0`,
`P_k(ν) = -(4π c C² I(ν) / (9 - 2ν)) k^(9 - 2ν)`. -/
theorem powerEnergyFlux_eq (c C : ℝ) {ν k : ℝ} (hk : 0 < k) (hν : ν < 9 / 2) :
    powerEnergyFlux c C ν k =
      -(4 * π * c * C ^ 2 * reducedCollisionConst ν / (9 - 2 * ν)) * k ^ (9 - 2 * ν) := by
  unfold powerEnergyFlux
  have hcongr : ∫ k' in Ioo 0 k, 4 * π * c * k' ^ 3 * zakharovCollisionIntegral C ν k' =
      ∫ k' in Ioo 0 k, (4 * π * c * C ^ 2 * reducedCollisionConst ν) * k' ^ (8 - 2 * ν) := by
    refine setIntegral_congr_fun measurableSet_Ioo fun k' hk' => ?_
    rw [zakharovCollisionIntegral_scaling C ν hk'.1]
    have hpow : k' ^ 3 * k' ^ (5 - 2 * ν) = k' ^ (8 - 2 * ν) := by
      rw [show (k' ^ 3 : ℝ) = k' ^ (3 : ℝ) by norm_cast, ← rpow_add hk'.1]
      congr 1; ring
    calc
      4 * π * c * k' ^ 3 * (C ^ 2 * k' ^ (5 - 2 * ν) * reducedCollisionConst ν)
        = (4 * π * c * C ^ 2 * reducedCollisionConst ν) * (k' ^ 3 * k' ^ (5 - 2 * ν)) := by ring
      _ = (4 * π * c * C ^ 2 * reducedCollisionConst ν) * k' ^ (8 - 2 * ν) := by rw [hpow]
  rw [hcongr, integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hk.le]
  have hint_rpow : ∫ k' in (0 : ℝ)..k, k' ^ (8 - 2 * ν) = k ^ (9 - 2 * ν) / (9 - 2 * ν) := by
    rw [integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 8 - 2 * ν))]
    have h1 : (8 - 2 * ν + 1 : ℝ) = 9 - 2 * ν := by ring
    rw [h1, zero_rpow (by linarith : 9 - 2 * ν ≠ 0), sub_zero]
  rw [hint_rpow]
  ring

/-- **Forward (direct) energy cascade**:
for `c > 0`, `C ≠ 0`, `k > 0`, and `4 < ν < 9/2`, the energy flux `P_k(ν)` is strictly
positive (directed from large to small scales). -/
theorem powerEnergyFlux_pos {c C ν k : ℝ} (hc : 0 < c) (hC : C ≠ 0) (hk : 0 < k)
    (h4 : 4 < ν) (hν : ν < 9 / 2) : 0 < powerEnergyFlux c C ν k := by
  rw [powerEnergyFlux_eq c C hk hν]
  have hI_neg : reducedCollisionConst ν < 0 := by
    have h := zakharovCollisionIntegral_neg_of_lt one_ne_zero one_pos h4 hν
    rw [zakharovCollisionIntegral_scaling 1 ν one_pos] at h
    simpa using h
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  have hden : 0 < 9 - 2 * ν := by linarith
  have hnum : 0 < -(4 * π * c * C ^ 2 * reducedCollisionConst ν) := by
    have : 4 * π * c * C ^ 2 * reducedCollisionConst ν < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hI_neg
    linarith
  have hfrac : 0 < -(4 * π * c * C ^ 2 * reducedCollisionConst ν / (9 - 2 * ν)) := by
    rw [← neg_div]
    exact div_pos hnum hden
  exact mul_pos hfrac (rpow_pos_of_pos hk _)

private lemma hasDerivAt_const_rpow_aux {t : ℝ} (ht : 0 < t) (s : ℝ) :
    HasDerivAt (fun r : ℝ => t ^ r) (t ^ s * Real.log t) s := by
  have h : HasDerivAt (fun r : ℝ => Real.exp (Real.log t * r))
      (Real.exp (Real.log t * s) * (Real.log t * 1)) s :=
    ((hasDerivAt_id s).const_mul (Real.log t)).exp
  convert h using 1
  · ext r; rw [Real.rpow_def_of_pos ht, mul_comm]
  · rw [Real.rpow_def_of_pos ht, mul_one, mul_comm (Real.log t) s]

/-- Helper bound for `|(t^p - t) / (p - 1)| ≤ t^(4/5) |log t|` on `t ∈ (0, 1)`, `p ∈ [4/5, 6/5]`. -/
private lemma rpow_sub_id_div_le {t p : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hp_lo : (4 / 5 : ℝ) ≤ p) (_hp_hi : p ≤ 6 / 5) :
    |(t ^ p - t) / (p - 1)| ≤ t ^ (4 / 5 : ℝ) * |Real.log t| := by
  by_cases hp1 : p = 1
  · subst hp1; simp [mul_nonneg (rpow_pos_of_pos ht0 _).le (abs_nonneg _)]
  · have hderiv : ∀ s : ℝ, HasDerivAt (fun r : ℝ => t ^ r) (t ^ s * Real.log t) s := fun s =>
      hasDerivAt_const_rpow_aux ht0 s
    rcases lt_or_gt_of_ne hp1 with hlt | hgt
    · have hmvt := exists_hasDerivAt_eq_slope (fun r : ℝ => t ^ r) (fun s => t ^ s * Real.log t) hlt
        (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
      rcases hmvt with ⟨ξ, hξ, hslope⟩
      have h1 : (t ^ p - t) / (p - 1) = t ^ ξ * Real.log t := by
        have : (t ^ (1 : ℝ) - t ^ p) / (1 - p) = (t ^ p - t) / (p - 1) := by
          rw [rpow_one]; field_simp [sub_ne_zero.mpr hp1, sub_ne_zero.mpr (Ne.symm hp1)]; ring
        linarith
      rw [h1, abs_mul, abs_of_pos (rpow_pos_of_pos ht0 ξ)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact rpow_le_rpow_of_exponent_ge ht0 ht1.le (le_trans hp_lo hξ.1.le)
    · have hmvt := exists_hasDerivAt_eq_slope (fun r : ℝ => t ^ r) (fun s => t ^ s * Real.log t) hgt
        (fun s _ => (hderiv s).continuousAt.continuousWithinAt) (fun s _ => hderiv s)
      rcases hmvt with ⟨ξ, hξ, hslope⟩
      have h1 : (t ^ p - t) / (p - 1) = t ^ ξ * Real.log t := by
        simpa [rpow_one] using hslope.symm
      rw [h1, abs_mul, abs_of_pos (rpow_pos_of_pos ht0 ξ)]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      exact rpow_le_rpow_of_exponent_ge ht0 ht1.le (le_trans (by norm_num) hξ.1.le)

/-- Helper bound: for `t ∈ (0, 1)` and `ε > 0`, `|log t| ≤ (1/ε) t^(-ε)`. -/
private lemma abs_log_le_rpow {t ε : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    |Real.log t| ≤ (1 / ε) * t ^ (-ε) := by
  rw [abs_of_neg (Real.log_neg ht0 ht1)]
  have hlog : -Real.log t = Real.log t⁻¹ := (Real.log_inv t).symm
  rw [hlog]
  have h1 : ε * Real.log t⁻¹ = Real.log ((t⁻¹) ^ ε) := (Real.log_rpow (inv_pos.mpr ht0) ε).symm
  have h2 : Real.log ((t⁻¹) ^ ε) ≤ (t⁻¹) ^ ε - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h3 : (t⁻¹) ^ ε = t ^ (-ε) := by rw [inv_rpow ht0.le, rpow_neg ht0.le]
  have h4 : ε * Real.log t⁻¹ ≤ t ^ (-ε) := by linarith
  calc Real.log t⁻¹ = (1 / ε) * (ε * Real.log t⁻¹) := by field_simp [hε.ne']
    _ ≤ (1 / ε) * t ^ (-ε) := mul_le_mul_of_nonneg_left h4 (by positivity)

/-- Helper bound: for `x ∈ (0, 1/2]`, `|log(1 - x)| ≤ 2 x`. -/
private lemma abs_log_one_sub_le {x : ℝ} (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    |Real.log (1 - x)| ≤ 2 * x := by
  have h1x : 0 < 1 - x := by linarith
  rw [abs_of_neg (Real.log_neg h1x (by linarith))]
  have h1 : -Real.log (1 - x) = Real.log (1 - x)⁻¹ := (Real.log_inv _).symm
  rw [h1]
  have h2 : Real.log (1 - x)⁻¹ ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  have h3 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp [h1x.ne']; ring
  have h4 : x / (1 - x) ≤ 2 * x := by
    rw [div_le_iff₀ h1x]; nlinarith
  linarith

/-- **Strict positivity of the exact Zakharov–Sagdeev stationary energy flux constant**:
`P_ZS > 0` whenever `c > 0` and `C ≠ 0`. -/
theorem zakharovFluxConst_pos {c C : ℝ} (hc : 0 < c) (hC : C ≠ 0) :
    0 < zakharovFluxConst c C := by
  unfold zakharovFluxConst
  have hC2 : 0 < C ^ 2 := sq_pos_of_ne_zero hC
  refine mul_pos (by positivity) ?_
  let g : ℝ → ℝ := fun x =>
    decayIntegrand (powerSpectrum 1 (9 / 2)) 1 x *
      (-(x * Real.log x) - (1 - x) * Real.log (1 - x))
  have hg_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < g x := by
    intro x hx
    have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
    have hdec : 0 < decayIntegrand (powerSpectrum 1 (9 / 2)) 1 x := by
      unfold decayIntegrand collisionKernel
      exact mul_pos (mul_pos (sq_pos_of_pos hx.1) (sq_pos_of_pos hx1))
        (powerBracket_pos_of_gt_one one_ne_zero hx.1 hx.2 (by norm_num))
    have hent : 0 < -(x * Real.log x) - (1 - x) * Real.log (1 - x) := by
      have h1 : x * Real.log x < 0 := mul_neg_of_pos_of_neg hx.1 (Real.log_neg hx.1 hx.2)
      have h2 : (1 - x) * Real.log (1 - x) < 0 :=
        mul_neg_of_pos_of_neg hx1 (Real.log_neg hx1 (by linarith [hx.1]))
      linarith
    exact mul_pos hdec hent
  have hg_cont : ContinuousOn g (Ioo 0 1) := by
    have h1 := continuousOn_decayIntegrand_powerSpectrum 1 (9 / 2) 1
    have h2 : ContinuousOn (fun x : ℝ => -(x * Real.log x) - (1 - x) * Real.log (1 - x))
        (Ioo 0 1) := by
      have hl1 : ContinuousOn (fun x : ℝ => Real.log x) (Ioo 0 1) :=
        Real.continuousOn_log.mono fun x hx => hx.1.ne'
      have hl2 : ContinuousOn (fun x : ℝ => Real.log (1 - x)) (Ioo 0 1) :=
        Real.continuousOn_log.comp (continuousOn_const.sub continuousOn_id)
          fun x hx => (sub_pos.mpr hx.2).ne'
      exact (continuousOn_id.mul hl1).neg.sub ((continuousOn_const.sub continuousOn_id).mul hl2)
    exact h1.mul h2
  have hg_half : IntegrableOn g (Ioo 0 (1 / 2)) := by
    set M := |(-(9 / 2 : ℝ))| * max 1 ((1 / 2 : ℝ) ^ (-(9 / 2 : ℝ) - 1)) +
      (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) with hM_def
    have hdom : IntegrableOn (fun x : ℝ => M * (4 * x ^ (-(3 / 4 : ℝ)) + 2 * x ^ (-(1 / 2 : ℝ))))
        (Ioo 0 (1 / 2)) :=
      (((integrableOn_rpow_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).const_mul 4).add
        ((integrableOn_rpow_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).const_mul
          2)).const_mul M
    refine hdom.mono' ((hg_cont.mono (Ioo_subset_Ioo_right (by norm_num))).aestronglyMeasurable
      measurableSet_Ioo) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have hx0 : 0 < x := hx.1
    have hx_half : x ≤ 1 / 2 := hx.2.le
    have hx1 : 0 < 1 - x := by linarith
    have hdec_le : |decayIntegrand (powerSpectrum 1 (9 / 2)) 1 x| ≤ M * x ^ (-(3 / 2 : ℝ)) := by
      unfold decayIntegrand collisionKernel collisionBracket powerSpectrum
      simp only [one_mul, one_rpow]
      have hsplit : x ^ (-(9 / 2 : ℝ)) * (1 - x) ^ (-(9 / 2 : ℝ)) -
          (x ^ (-(9 / 2 : ℝ)) + (1 - x) ^ (-(9 / 2 : ℝ))) =
          x ^ (-(9 / 2 : ℝ)) * ((1 - x) ^ (-(9 / 2 : ℝ)) - 1) - (1 - x) ^ (-(9 / 2 : ℝ)) := by ring
      rw [hsplit, abs_mul]
      have hker_le : |x ^ 2 * (1 - x) ^ 2| ≤ x ^ 2 := by
        rw [abs_of_pos (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hx1))]
        have h1x_le1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg x]
      have h1x_le : (1 - x) ^ (-(9 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) :=
        rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by norm_num)
      have hx_one_le : (1 : ℝ) ≤ x ^ (-(7 / 2 : ℝ)) := by
        rw [← one_rpow (-(7 / 2 : ℝ))]
        exact rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
      have hbr_le : |x ^ (-(9 / 2 : ℝ)) * ((1 - x) ^ (-(9 / 2 : ℝ)) - 1) -
          (1 - x) ^ (-(9 / 2 : ℝ))| ≤ M * x ^ (-(7 / 2 : ℝ)) := by
        have htri := abs_sub (x ^ (-(9 / 2 : ℝ)) * ((1 - x) ^ (-(9 / 2 : ℝ)) - 1))
          ((1 - x) ^ (-(9 / 2 : ℝ)))
        have hterm1 : |x ^ (-(9 / 2 : ℝ)) * ((1 - x) ^ (-(9 / 2 : ℝ)) - 1)| ≤
            |(-(9 / 2 : ℝ))| * max 1 ((1 / 2 : ℝ) ^ (-(9 / 2 : ℝ) - 1)) * x ^ (-(7 / 2 : ℝ)) := by
          rw [abs_mul, abs_of_pos (rpow_pos_of_pos hx0 _)]
          have hm := abs_one_sub_rpow_sub_one_le (-(9 / 2 : ℝ)) hx0 hx_half
          have hxpow : x ^ (-(9 / 2 : ℝ)) * x = x ^ (-(7 / 2 : ℝ)) := by
            rw [← rpow_add_one hx0.ne']; congr 1; norm_num
          calc x ^ (-(9 / 2 : ℝ)) * |(1 - x) ^ (-(9 / 2 : ℝ)) - 1|
              ≤ x ^ (-(9 / 2 : ℝ)) *
                  (|(-(9 / 2 : ℝ))| * max 1 ((1 / 2 : ℝ) ^ (-(9 / 2 : ℝ) - 1)) * x) :=
                mul_le_mul_of_nonneg_left hm (rpow_pos_of_pos hx0 _).le
            _ = |(-(9 / 2 : ℝ))| * max 1 ((1 / 2 : ℝ) ^ (-(9 / 2 : ℝ) - 1)) *
                  (x ^ (-(9 / 2 : ℝ)) * x) := by ring
            _ = |(-(9 / 2 : ℝ))| * max 1 ((1 / 2 : ℝ) ^ (-(9 / 2 : ℝ) - 1)) *
                  x ^ (-(7 / 2 : ℝ)) := by rw [hxpow]
        have hterm2 : |(1 - x) ^ (-(9 / 2 : ℝ))| ≤
            (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) * x ^ (-(7 / 2 : ℝ)) := by
          rw [abs_of_pos (rpow_pos_of_pos hx1 _)]
          calc (1 - x) ^ (-(9 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) := h1x_le
            _ = (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) * 1 := (mul_one _).symm
            _ ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) * x ^ (-(7 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left hx_one_le (by positivity)
        calc _ ≤ _ := htri
          _ ≤ _ := add_le_add hterm1 hterm2
          _ = M * x ^ (-(7 / 2 : ℝ)) := by rw [hM_def]; ring
      have hmul := mul_le_mul hker_le hbr_le (abs_nonneg _) (sq_nonneg x)
      have hpow : x ^ 2 * x ^ (-(7 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
        rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← rpow_add hx0]; congr 1; norm_num
      calc |x ^ 2 * (1 - x) ^ 2| *
            |x ^ (-(9 / 2 : ℝ)) * ((1 - x) ^ (-(9 / 2 : ℝ)) - 1) - (1 - x) ^ (-(9 / 2 : ℝ))|
          ≤ x ^ 2 * (M * x ^ (-(7 / 2 : ℝ))) := hmul
        _ = M * (x ^ 2 * x ^ (-(7 / 2 : ℝ))) := by ring
        _ = M * x ^ (-(3 / 2 : ℝ)) := by rw [hpow]
    have hent_le : |-(x * Real.log x) - (1 - x) * Real.log (1 - x)| ≤
        4 * x ^ (3 / 4 : ℝ) + 2 * x := by
      have h1 : |-(x * Real.log x)| ≤ 4 * x ^ (3 / 4 : ℝ) := by
        rw [abs_neg, abs_mul, abs_of_pos hx0]
        have hlog := abs_log_le_rpow hx0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 4)
        have hxpow : x * x ^ (-(1 / 4 : ℝ)) = x ^ (3 / 4 : ℝ) := by
          rw [mul_comm, ← rpow_add_one hx0.ne']; congr 1; norm_num
        calc x * |Real.log x| ≤ x * ((1 / (1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left hlog hx0.le
          _ = 4 * (x * x ^ (-(1 / 4 : ℝ))) := by ring
          _ = 4 * x ^ (3 / 4 : ℝ) := by rw [hxpow]
      have h2 : |(1 - x) * Real.log (1 - x)| ≤ 2 * x := by
        rw [abs_mul, abs_of_pos hx1]
        calc (1 - x) * |Real.log (1 - x)| ≤ 1 * (2 * x) :=
              mul_le_mul (by linarith) (abs_log_one_sub_le hx0 hx_half) (abs_nonneg _) zero_le_one
          _ = 2 * x := one_mul _
      exact le_trans (abs_sub _ _) (add_le_add h1 h2)
    rw [Real.norm_eq_abs]
    dsimp only [g]
    rw [abs_mul]
    have hM_nn : 0 ≤ M := by positivity
    have hprod := mul_le_mul hdec_le hent_le (abs_nonneg _)
      (mul_nonneg hM_nn (rpow_pos_of_pos hx0 _).le)
    have hp1 : x ^ (-(3 / 2 : ℝ)) * x ^ (3 / 4 : ℝ) = x ^ (-(3 / 4 : ℝ)) := by
      rw [← rpow_add hx0]; congr 1; norm_num
    have hp2 : x ^ (-(3 / 2 : ℝ)) * x = x ^ (-(1 / 2 : ℝ)) := by
      rw [← rpow_add_one hx0.ne']; congr 1; norm_num
    calc |decayIntegrand (powerSpectrum 1 (9 / 2)) 1 x| *
          |-(x * Real.log x) - (1 - x) * Real.log (1 - x)|
        ≤ M * x ^ (-(3 / 2 : ℝ)) * (4 * x ^ (3 / 4 : ℝ) + 2 * x) := hprod
      _ = M * (4 * (x ^ (-(3 / 2 : ℝ)) * x ^ (3 / 4 : ℝ)) +
          2 * (x ^ (-(3 / 2 : ℝ)) * x)) := by ring
      _ = M * (4 * x ^ (-(3 / 4 : ℝ)) + 2 * x ^ (-(1 / 2 : ℝ))) := by rw [hp1, hp2]
  have hg_int : IntegrableOn g (Ioo 0 1) := by
    have hright : IntegrableOn g (Ioo (1 / 2) 1) := by
      have himg : (fun x : ℝ => 1 - x) '' Ioo 0 (1 / 2) = Ioo (1 / 2) 1 := by
        ext y; constructor
        · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
        · rintro ⟨hy0, hy1⟩; exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
      rw [← himg]
      have hderiv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt (fun t : ℝ => 1 - t) (-1)
          (Ioo 0 (1 / 2)) x := fun x _ => ((hasDerivAt_id x).const_sub 1).hasDerivWithinAt
      have hinj : InjOn (fun t : ℝ => 1 - t) (Ioo 0 (1 / 2)) := fun a _ b _ h => by linarith
      rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hderiv
        hinj]
      refine MeasureTheory.IntegrableOn.congr_fun hg_half (fun x _ => ?_) measurableSet_Ioo
      simp only [abs_neg, abs_one, one_smul, g]
      rw [decayIntegrand_symm, sub_sub_cancel]
      ring
    exact (hg_half.union hright).congr_set_ae Ioo_split_half_ae.symm
  refine (MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae ?_ hg_int).mpr ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hg_pos x hx).le
  · have hsupp : Ioo (0 : ℝ) 1 ⊆ Function.support g := fun x hx => (hg_pos x hx).ne'
    rw [inter_eq_right.mpr hsupp, Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (by norm_num)

/-- **Exact stationary energy flux limit at the Zakharov–Sagdeev spectrum (`ν → (9/2)⁻`)**:
for any `c, C ∈ ℝ` and `k > 0`, as `ν → (9/2)⁻`, the power-law energy flux `P_k(ν)` converges
to the `k`-independent stationary flux constant `P_ZS = zakharovFluxConst c C`. -/
theorem powerEnergyFlux_tendsto_zakharovFluxConst (c C : ℝ) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun ν => powerEnergyFlux c C ν k) (𝓝[<] (9 / 2)) (𝓝 (zakharovFluxConst c C)) := by
  let H : ℝ → ℝ := fun x => -(x * Real.log x) - (1 - x) * Real.log (1 - x)
  let g : ℝ → ℝ := fun x => decayIntegrand (powerSpectrum 1 (9 / 2)) 1 x * H x
  let f : ℝ → ℝ → ℝ := fun ν x => -(reducedZakharovIntegrand ν x / (9 - 2 * ν))
  have hlim_int : Tendsto (fun ν => ∫ x in Ioo 0 1, f ν x) (𝓝[<] (9 / 2))
      (𝓝 (∫ x in Ioo 0 1, g x)) := by
    set M_d := (9 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-(11 / 2 : ℝ)) + (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ))
      with hMd_def
    have hMd_nn : 0 ≤ M_d := by positivity
    let bound_half : ℝ → ℝ := fun x => M_d * (10 * x ^ (-(4 / 5 : ℝ)) + 2 * x ^ (-(1 / 2 : ℝ)))
    let bound : ℝ → ℝ := fun x => if x ≤ 1 / 2 then bound_half x else bound_half (1 - x)
    have hbound_half_int : IntegrableOn bound_half (Ioo 0 (1 / 2)) :=
      (((integrableOn_rpow_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).const_mul 10).add
        ((integrableOn_rpow_Ioo (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)).const_mul
          2)).const_mul M_d
    have hbound_int : IntegrableOn bound (Ioo 0 1) := by
      have hleft : IntegrableOn bound (Ioo 0 (1 / 2)) :=
        MeasureTheory.IntegrableOn.congr_fun hbound_half_int
          (fun x hx => by dsimp only [bound]; simp only [hx.2.le, ↓reduceIte]) measurableSet_Ioo
      have hright : IntegrableOn bound (Ioo (1 / 2) 1) := by
        have himg : (fun x : ℝ => 1 - x) '' Ioo 0 (1 / 2) = Ioo (1 / 2) 1 := by
          ext y; constructor
          · rintro ⟨x, ⟨hx0, hx1⟩, rfl⟩; exact ⟨by linarith, by linarith⟩
          · rintro ⟨hy0, hy1⟩; exact ⟨1 - y, ⟨by linarith, by linarith⟩, by ring⟩
        rw [← himg]
        have hderiv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2), HasDerivWithinAt (fun t : ℝ => 1 - t) (-1)
            (Ioo 0 (1 / 2)) x := fun x _ => ((hasDerivAt_id x).const_sub 1).hasDerivWithinAt
        have hinj : InjOn (fun t : ℝ => 1 - t) (Ioo 0 (1 / 2)) := fun a _ b _ h => by linarith
        rw [MeasureTheory.integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
          hderiv hinj]
        refine MeasureTheory.IntegrableOn.congr_fun hbound_half_int (fun x hx => ?_)
          measurableSet_Ioo
        have hnot : ¬ (1 - x ≤ 1 / 2) := by linarith [hx.2]
        dsimp only [bound]
        simp only [abs_neg, abs_one, one_smul, hnot, ↓reduceIte, sub_sub_cancel]
      exact (hleft.union hright).congr_set_ae Ioo_split_half_ae.symm
    have hpt_bound_half : ∀ {ν x : ℝ}, 22 / 5 < ν → ν < 9 / 2 → 0 < x → x ≤ 1 / 2 →
        ‖f ν x‖ ≤ bound_half x := by
      intro ν x hν_lo hν_hi hx0 hx_half
      have hx1 : 0 < 1 - x := by linarith
      have hdec_le : |decayIntegrand (powerSpectrum 1 ν) 1 x| ≤ M_d * x ^ (-(3 / 2 : ℝ)) := by
        unfold decayIntegrand collisionKernel collisionBracket powerSpectrum
        simp only [one_mul, one_rpow]
        have hsplit : x ^ (-ν) * (1 - x) ^ (-ν) - (x ^ (-ν) + (1 - x) ^ (-ν)) =
            x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν) := by ring
        rw [hsplit, abs_mul]
        have hker_le : |x ^ 2 * (1 - x) ^ 2| ≤ x ^ 2 := by
          rw [abs_of_pos (mul_pos (sq_pos_of_pos hx0) (sq_pos_of_pos hx1))]
          have h1x_le1 : (1 - x) ^ 2 ≤ 1 := by nlinarith
          nlinarith [sq_nonneg x]
        have h1x_le : (1 - x) ^ (-ν) ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) := by
          calc (1 - x) ^ (-ν) ≤ (1 / 2 : ℝ) ^ (-ν) :=
                rpow_le_rpow_of_nonpos (by norm_num) (by linarith) (by linarith)
            _ ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) :=
                rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have hmax_le : max (1 : ℝ) ((1 / 2 : ℝ) ^ (-ν - 1)) ≤ (1 / 2 : ℝ) ^ (-(11 / 2 : ℝ)) := by
          refine max_le ?_ ?_
          · rw [← one_rpow (-(11 / 2 : ℝ))]
            exact rpow_le_rpow_of_nonpos (by norm_num) (by norm_num) (by norm_num)
          · exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
        have hm_le : |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) ≤
            (9 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-(11 / 2 : ℝ)) := by
          rw [abs_neg, abs_of_pos (by linarith)]
          exact mul_le_mul hν_hi.le hmax_le (le_trans zero_le_one (le_max_left _ _)) (by norm_num)
        have hx_le_32 : x ^ (1 - ν) ≤ x ^ (-(7 / 2 : ℝ)) :=
          rpow_le_rpow_of_exponent_ge hx0 (by linarith) (by linarith)
        have hx_one_le : (1 : ℝ) ≤ x ^ (-(7 / 2 : ℝ)) := by
          rw [← one_rpow (-(7 / 2 : ℝ))]
          exact rpow_le_rpow_of_nonpos hx0 (by linarith) (by norm_num)
        have hbr_le : |x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν)| ≤
            M_d * x ^ (-(7 / 2 : ℝ)) := by
          have htri := abs_sub (x ^ (-ν) * ((1 - x) ^ (-ν) - 1)) ((1 - x) ^ (-ν))
          have hterm1 : |x ^ (-ν) * ((1 - x) ^ (-ν) - 1)| ≤
              (9 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-(11 / 2 : ℝ)) * x ^ (-(7 / 2 : ℝ)) := by
            rw [abs_mul, abs_of_pos (rpow_pos_of_pos hx0 _)]
            have hm := abs_one_sub_rpow_sub_one_le (-ν) hx0 hx_half
            have hxpow : x ^ (-ν) * x = x ^ (1 - ν) := by
              rw [← rpow_add_one hx0.ne']; congr 1; ring
            calc x ^ (-ν) * |(1 - x) ^ (-ν) - 1|
                ≤ x ^ (-ν) * (|(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * x) :=
                  mul_le_mul_of_nonneg_left hm (rpow_pos_of_pos hx0 _).le
              _ = |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * (x ^ (-ν) * x) := by ring
              _ = |(-ν)| * max 1 ((1 / 2 : ℝ) ^ (-ν - 1)) * x ^ (1 - ν) := by rw [hxpow]
              _ ≤ (9 / 2 : ℝ) * (1 / 2 : ℝ) ^ (-(11 / 2 : ℝ)) * x ^ (-(7 / 2 : ℝ)) :=
                  mul_le_mul hm_le hx_le_32 (rpow_pos_of_pos hx0 _).le (by positivity)
          have hterm2 : |(1 - x) ^ (-ν)| ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) * x ^ (-(7 / 2 : ℝ)) := by
            rw [abs_of_pos (rpow_pos_of_pos hx1 _)]
            calc (1 - x) ^ (-ν) ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) := h1x_le
              _ = (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) * 1 := (mul_one _).symm
              _ ≤ (1 / 2 : ℝ) ^ (-(9 / 2 : ℝ)) * x ^ (-(7 / 2 : ℝ)) :=
                  mul_le_mul_of_nonneg_left hx_one_le (by positivity)
          calc _ ≤ _ := htri
            _ ≤ _ := add_le_add hterm1 hterm2
            _ = M_d * x ^ (-(7 / 2 : ℝ)) := by rw [hMd_def]; ring
        have hmul := mul_le_mul hker_le hbr_le (abs_nonneg _) (sq_nonneg x)
        have hpow : x ^ 2 * x ^ (-(7 / 2 : ℝ)) = x ^ (-(3 / 2 : ℝ)) := by
          rw [show (x ^ 2 : ℝ) = x ^ (2 : ℝ) by norm_cast, ← rpow_add hx0]; congr 1; norm_num
        calc |x ^ 2 * (1 - x) ^ 2| * |x ^ (-ν) * ((1 - x) ^ (-ν) - 1) - (1 - x) ^ (-ν)|
            ≤ x ^ 2 * (M_d * x ^ (-(7 / 2 : ℝ))) := hmul
          _ = M_d * (x ^ 2 * x ^ (-(7 / 2 : ℝ))) := by ring
          _ = M_d * x ^ (-(3 / 2 : ℝ)) := by rw [hpow]
      have hfac_le : |zakharovFactor ν 1 x / (9 - 2 * ν)| ≤
          10 * x ^ (7 / 10 : ℝ) + 2 * x := by
        set p := 2 * ν - 8
        have hp_lo : (4 / 5 : ℝ) ≤ p := by linarith
        have hp_hi : p ≤ 6 / 5 := by linarith
        have hfac_eq : zakharovFactor ν 1 x / (9 - 2 * ν) =
            (x ^ p - x) / (p - 1) + ((1 - x) ^ p - (1 - x)) / (p - 1) := by
          unfold zakharovFactor
          have hr1 : (1 / x) ^ (8 - 2 * ν) = x ^ p := by
            rw [one_div, inv_rpow hx0.le, ← rpow_neg hx0.le]; congr 1; ring
          have hr2 : (1 / (1 - x)) ^ (8 - 2 * ν) = (1 - x) ^ p := by
            rw [one_div, inv_rpow hx1.le, ← rpow_neg hx1.le]; congr 1; ring
          rw [hr1, hr2]
          have h9 : (9 - 2 * ν : ℝ) = -(p - 1) := by ring
          rw [h9]
          field_simp [show p - 1 ≠ 0 by linarith]
          ring
        rw [hfac_eq]
        have h1 : |(x ^ p - x) / (p - 1)| ≤ 10 * x ^ (7 / 10 : ℝ) := by
          have hm := rpow_sub_id_div_le hx0 (by linarith) hp_lo hp_hi
          have hlog := abs_log_le_rpow hx0 (by linarith) (by norm_num : (0 : ℝ) < 1 / 10)
          have hxpow : x ^ (4 / 5 : ℝ) * x ^ (-(1 / 10 : ℝ)) = x ^ (7 / 10 : ℝ) := by
            rw [← rpow_add hx0]; congr 1; norm_num
          calc |(x ^ p - x) / (p - 1)|
              ≤ x ^ (4 / 5 : ℝ) * |Real.log x| := hm
            _ ≤ x ^ (4 / 5 : ℝ) * ((1 / (1 / 10 : ℝ)) * x ^ (-(1 / 10 : ℝ))) :=
                mul_le_mul_of_nonneg_left hlog (rpow_pos_of_pos hx0 _).le
            _ = 10 * (x ^ (4 / 5 : ℝ) * x ^ (-(1 / 10 : ℝ))) := by ring
            _ = 10 * x ^ (7 / 10 : ℝ) := by rw [hxpow]
        have h2 : |((1 - x) ^ p - (1 - x)) / (p - 1)| ≤ 2 * x := by
          have hm := rpow_sub_id_div_le hx1 (by linarith) hp_lo hp_hi
          have hpow1 : (1 - x) ^ (4 / 5 : ℝ) ≤ 1 := by
            simpa [one_rpow] using rpow_le_rpow hx1.le (by linarith : 1 - x ≤ 1) (by norm_num)
          calc |((1 - x) ^ p - (1 - x)) / (p - 1)|
              ≤ (1 - x) ^ (4 / 5 : ℝ) * |Real.log (1 - x)| := hm
            _ ≤ 1 * (2 * x) :=
                mul_le_mul hpow1 (abs_log_one_sub_le hx0 hx_half) (abs_nonneg _) zero_le_one
            _ = 2 * x := one_mul _
        exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
      rw [Real.norm_eq_abs]
      dsimp only [f, reducedZakharovIntegrand, zakharovIntegrand]
      rw [abs_neg, mul_div_assoc, abs_mul]
      have hprod := mul_le_mul hdec_le hfac_le (abs_nonneg _)
        (mul_nonneg hMd_nn (rpow_pos_of_pos hx0 _).le)
      have hp1 : x ^ (-(3 / 2 : ℝ)) * x ^ (7 / 10 : ℝ) = x ^ (-(4 / 5 : ℝ)) := by
        rw [← rpow_add hx0]; congr 1; norm_num
      have hp2 : x ^ (-(3 / 2 : ℝ)) * x = x ^ (-(1 / 2 : ℝ)) := by
        rw [← rpow_add_one hx0.ne']; congr 1; norm_num
      calc |decayIntegrand (powerSpectrum 1 ν) 1 x| * |zakharovFactor ν 1 x / (9 - 2 * ν)|
          ≤ M_d * x ^ (-(3 / 2 : ℝ)) * (10 * x ^ (7 / 10 : ℝ) + 2 * x) := hprod
        _ = M_d * (10 * (x ^ (-(3 / 2 : ℝ)) * x ^ (7 / 10 : ℝ)) +
            2 * (x ^ (-(3 / 2 : ℝ)) * x)) := by ring
        _ = bound_half x := by rw [hp1, hp2]
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ν _
      exact ((continuousOn_zakharovIntegrand 1 ν one_pos).div_const
        (9 - 2 * ν)).neg.aestronglyMeasurable measurableSet_Ioo
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (22 / 5 : ℝ) < 9 / 2)] with ν hν
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      by_cases hle : x ≤ 1 / 2
      · simp only [bound, hle, ↓reduceIte]
        exact hpt_bound_half hν.1 hν.2 hx.1 hle
      · simp only [bound, hle, ↓reduceIte]
        have hsymm : f ν x = f ν (1 - x) := by
          dsimp only [f, reducedZakharovIntegrand]
          rw [zakharovIntegrand_symm]
        rw [hsymm]
        exact hpt_bound_half hν.1 hν.2 (sub_pos.mpr hx.2) (by linarith)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
      have hdec_lim : Tendsto (fun ν => decayIntegrand (powerSpectrum 1 ν) 1 x)
          (𝓝[<] (9 / 2)) (𝓝 (decayIntegrand (powerSpectrum 1 (9 / 2)) 1 x)) := by
        have hc : Continuous (fun ν : ℝ => decayIntegrand (powerSpectrum 1 ν) 1 x) := by
          unfold decayIntegrand collisionKernel collisionBracket powerSpectrum
          fun_prop (disch := positivity)
        exact (hc.continuousAt (x := 9 / 2)).tendsto.mono_left nhdsWithin_le_nhds
      have hfac_lim : Tendsto (fun ν => -(zakharovFactor ν 1 x / (9 - 2 * ν)))
          (𝓝[<] (9 / 2)) (𝓝 (H x)) := by
        have hlin : HasDerivAt (fun ν : ℝ => 8 - 2 * ν) (-2) (9 / 2) := by
          have := ((hasDerivAt_id (9 / 2 : ℝ)).const_mul 2).const_sub 8
          simpa using this
        have hd1 : HasDerivAt (fun ν : ℝ => (1 / x) ^ (8 - 2 * ν))
            ((1 / x) ^ (8 - 2 * (9 / 2 : ℝ)) * Real.log (1 / x) * (-2)) (9 / 2) :=
          (hasDerivAt_const_rpow_aux (one_div_pos.mpr hx0) _).comp (9 / 2) hlin
        have hd2 : HasDerivAt (fun ν : ℝ => (1 / (1 - x)) ^ (8 - 2 * ν))
            ((1 / (1 - x)) ^ (8 - 2 * (9 / 2 : ℝ)) * Real.log (1 / (1 - x)) * (-2)) (9 / 2) :=
          (hasDerivAt_const_rpow_aux (one_div_pos.mpr hx1) _).comp (9 / 2) hlin
        have hd : HasDerivAt (fun ν : ℝ => zakharovFactor ν 1 x) (2 * H x) (9 / 2) := by
          have hcomb := ((hasDerivAt_const (9 / 2 : ℝ) (1 : ℝ)).sub hd1).sub hd2
          convert hcomb using 1
          · ext ν; unfold zakharovFactor; rfl
          · have h9 : (8 - 2 * (9 / 2 : ℝ)) = (-1 : ℝ) := by norm_num
            rw [h9, rpow_neg_one, rpow_neg_one, one_div, inv_inv, one_div, inv_inv,
              Real.log_inv, Real.log_inv]
            dsimp only [H]
            ring
        have hslope_nhds : Tendsto (fun ν => (zakharovFactor ν 1 x - zakharovFactor (9 / 2) 1 x) /
            (ν - 9 / 2)) (𝓝[≠] (9 / 2)) (𝓝 (2 * H x)) := by
          have h := hasDerivAt_iff_tendsto_slope.mp hd
          refine h.congr fun ν => ?_
          simp [slope_def_field]
        have h0 : zakharovFactor (9 / 2) 1 x = 0 := (zakharovFactor_eq_zero_iff hx0 hx.2).mpr rfl
        have hlim2 : Tendsto (fun ν => zakharovFactor ν 1 x / (ν - 9 / 2))
            (𝓝[<] (9 / 2)) (𝓝 (2 * H x)) := by
          have hmono : 𝓝[<] (9 / 2 : ℝ) ≤ 𝓝[≠] (9 / 2 : ℝ) :=
            nhdsWithin_mono (9 / 2) fun y hy => ne_of_lt hy
          have h := hslope_nhds.mono_left hmono
          simpa [h0] using h
        have hlim3 : Tendsto (fun ν => (1 / 2 : ℝ) * (zakharovFactor ν 1 x / (ν - 9 / 2)))
            (𝓝[<] (9 / 2)) (𝓝 (H x)) := by
          have := hlim2.const_mul (1 / 2 : ℝ)
          simpa [mul_assoc] using this
        refine hlim3.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ν hν
        have hne : ν - 9 / 2 ≠ 0 := sub_ne_zero.mpr (ne_of_lt hν)
        have h92 : 9 - 2 * ν = -2 * (ν - 9 / 2) := by ring
        rw [h92]
        field_simp [hne]
      have hprod := hdec_lim.mul hfac_lim
      refine hprod.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ν _
      dsimp only [f, reducedZakharovIntegrand, zakharovIntegrand]
      ring
  have hk_lim : Tendsto (fun ν : ℝ => k ^ (9 - 2 * ν)) (𝓝[<] (9 / 2)) (𝓝 1) := by
    have hc : Continuous (fun ν : ℝ => k ^ (9 - 2 * ν)) := by fun_prop (disch := positivity)
    have h0 : k ^ (9 - 2 * (9 / 2 : ℝ)) = 1 := by norm_num
    have ht : Tendsto (fun ν : ℝ => k ^ (9 - 2 * ν)) (𝓝[<] (9 / 2))
        (𝓝 (k ^ (9 - 2 * (9 / 2 : ℝ)))) :=
      (hc.continuousAt (x := 9 / 2)).tendsto.mono_left nhdsWithin_le_nhds
    rwa [h0] at ht
  have hfinal := ((hlim_int.const_mul (4 * π * c * C ^ 2)).mul hk_lim)
  rw [mul_one] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν hν
  rw [powerEnergyFlux_eq c C hk hν]
  have hf_int : ∫ x in Ioo 0 1, f ν x = -(reducedCollisionConst ν / (9 - 2 * ν)) := by
    dsimp only [f]
    rw [integral_neg, integral_div]
    rfl
  rw [hf_int]
  ring

/-! ## Section 5: Exact Energy Conservation of the 3-Wave Acoustic Kinetic Equation -/

/-- **Exact balance of decay and merging energy transfer rates**:
if `k³ I_dec(n, k, k₁)` is integrable on the triangle `{(k, k₁) | 0 < k₁ < k}`, then
`∫_{k > 0} k³ (∫_0^k I_dec dk₁) dk = 2 ∫_{k > 0} k³ (∫_k^∞ I_mrg dk₁) dk`. -/
theorem acoustic_energy_decay_eq_merging {n : ℝ → ℝ}
    (hint : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ 3 * decayIntegrand n p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}) :
    (∫ k in Ioi 0, k ^ 3 * ∫ k₁ in Ioo 0 k, decayIntegrand n k k₁) =
      2 * ∫ k in Ioi 0, k ^ 3 * ∫ k₁ in Ioi k, mergingIntegrand n k k₁ := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  let F : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 * decayIntegrand n p.1 p.2
  let G : ℝ × ℝ → ℝ := fun p => p.2 ^ 3 * mergingIntegrand n p.2 p.1
  have hGF : ∀ p ∈ T, G p = (p.2 / p.1) * F p := by
    rintro ⟨a, b⟩ ⟨hb, hba⟩
    have ha : 0 < a := lt_trans hb hba
    dsimp only [F, G]
    unfold mergingIntegrand decayIntegrand collisionKernel
    field_simp [ha.ne']
  have hG_int : IntegrableOn G T := by
    have hmeas_ratio : Measurable (fun p : ℝ × ℝ => p.2 / p.1) :=
      measurable_snd.div measurable_fst
    have hG_meas : AEStronglyMeasurable G (volume.restrict T) := by
      refine (hmeas_ratio.aestronglyMeasurable.mul hint.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem hT_meas] with p hp
      exact (hGF p hp).symm
    refine hint.norm.mono' hG_meas ?_
    filter_upwards [ae_restrict_mem hT_meas] with p hp
    rw [hGF p hp, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have ha : 0 < p.1 := lt_trans hp.1 hp.2
    have hle1 : |p.2 / p.1| ≤ 1 := by
      rw [abs_of_pos (div_pos hp.1 ha), div_le_one ha]
      exact hp.2.le
    calc |p.2 / p.1| * |F p| ≤ 1 * |F p| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ = |F p| := one_mul _
  have hF_ind : Integrable (T.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff hT_meas).mpr hint
  have hLHS : (∫ k in Ioi 0, k ^ 3 * ∫ k₁ in Ioo 0 k, decayIntegrand n k k₁) =
      ∫ a : ℝ, ∫ b : ℝ, T.indicator F (a, b) := by
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun a => ?_)
    by_cases ha : 0 < a
    · simp only [mem_Ioi, ha, indicator_of_mem]
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun b => ?_)
      by_cases hb : b ∈ Ioo 0 a
      · have hT : (a, b) ∈ T := ⟨hb.1, hb.2⟩
        simp [hb, hT, F]
      · have hT : (a, b) ∉ T := fun h => hb ⟨h.1, h.2⟩
        simp [hb, hT]
    · simp only [mem_Ioi, ha, not_false_eq_true, indicator_of_notMem]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
      have hT : (a, b) ∉ T := fun h => ha (lt_trans h.1 h.2)
      simp [hT]
  have hG_ind : Integrable (T.indicator G) (volume.prod volume) :=
    (integrable_indicator_iff hT_meas).mpr hG_int
  have hG_unc : Integrable (Function.uncurry fun a b => T.indicator G (a, b))
      (volume.prod volume) := hG_ind
  have hRHS_inner : (∫ k in Ioi 0, k ^ 3 * ∫ k₁ in Ioi k, mergingIntegrand n k k₁) =
      ∫ a : ℝ, ∫ b : ℝ, T.indicator G (a, b) := by
    rw [MeasureTheory.integral_integral_swap hG_unc]
    rw [← MeasureTheory.integral_indicator measurableSet_Ioi]
    refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun b => ?_)
    by_cases hb : 0 < b
    · simp only [mem_Ioi, hb, indicator_of_mem]
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun a => ?_)
      by_cases ha : a ∈ Ioi b
      · have hT : (a, b) ∈ T := ⟨hb, ha⟩
        simp [ha, hT, G]
      · have hT : (a, b) ∉ T := fun h => ha h.2
        simp [ha, hT]
    · simp only [mem_Ioi, hb, not_false_eq_true, indicator_of_notMem]
      symm
      refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
      have hT : (a, b) ∉ T := fun h => hb h.1
      simp [hT]
  rw [hLHS, hRHS_inner, ← integral_const_mul]
  have hG_ae_int : ∀ᵐ a : ℝ, Integrable (fun b => T.indicator G (a, b)) :=
    hG_ind.prod_right_ae
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hG_ae_int] with a ha_int
  by_cases ha : 0 < a
  · -- Rewrite both integrals over b as interval integrals on (0, a) and use reflection b ↦ a - b
    have hF_eq : ∫ b : ℝ, T.indicator F (a, b) = ∫ b in (0 : ℝ)..a, F (a, b) := by
      rw [intervalIntegral.integral_of_le ha.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun b => ?_)
      by_cases hb : b ∈ Ioo 0 a
      · have hT : (a, b) ∈ T := ⟨hb.1, hb.2⟩; simp [hb, hT]
      · have hT : (a, b) ∉ T := fun h => hb ⟨h.1, h.2⟩; simp [hb, hT]
    have hG_eq : ∫ b : ℝ, T.indicator G (a, b) = ∫ b in (0 : ℝ)..a, G (a, b) := by
      rw [intervalIntegral.integral_of_le ha.le, MeasureTheory.integral_Ioc_eq_integral_Ioo,
        ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun b => ?_)
      by_cases hb : b ∈ Ioo 0 a
      · have hT : (a, b) ∈ T := ⟨hb.1, hb.2⟩; simp [hb, hT]
      · have hT : (a, b) ∉ T := fun h => hb ⟨h.1, h.2⟩; simp [hb, hT]
    have hG_ii : IntervalIntegrable (fun b => G (a, b)) volume 0 a := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ha.le]
      have h1 : IntegrableOn (fun b => T.indicator G (a, b)) (Ioo 0 a) := ha_int.integrableOn
      have h2 : IntegrableOn (fun b => G (a, b)) (Ioo 0 a) :=
        MeasureTheory.IntegrableOn.congr_fun h1
          (fun b hb => by have hT : (a, b) ∈ T := ⟨hb.1, hb.2⟩; simp [hT]) measurableSet_Ioo
      exact h2.congr_set_ae Ioo_ae_eq_Ioc.symm
    have hG_ii_refl : IntervalIntegrable (fun b => G (a, a - b)) volume 0 a := by
      simpa using (hG_ii.comp_sub_left a).symm
    have hrefl : ∫ b in (0 : ℝ)..a, G (a, a - b) = ∫ b in (0 : ℝ)..a, G (a, b) := by
      simpa using
        intervalIntegral.integral_comp_sub_left (f := fun b => G (a, b)) (a := 0) (b := a) a
    rw [hF_eq, hG_eq, two_mul]
    nth_rw 2 [← hrefl]
    rw [← intervalIntegral.integral_add hG_ii hG_ii_refl]
    refine intervalIntegral.integral_congr fun b _ => ?_
    dsimp only [F, G]
    unfold mergingIntegrand decayIntegrand collisionKernel collisionBracket
    have hsub : a - (a - b) = b := by ring
    rw [hsub]
    ring
  · have hzeroF : ∫ b : ℝ, T.indicator F (a, b) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun b => by
        have : (a, b) ∉ T := fun h => ha (lt_trans h.1 h.2); simp [this])
    have hzeroG : ∫ b : ℝ, T.indicator G (a, b) = 0 :=
      integral_eq_zero_of_ae (Eventually.of_forall fun b => by
        have : (a, b) ∉ T := fun h => ha (lt_trans h.1 h.2); simp [this])
    rw [hzeroF, hzeroG, mul_zero]

/-- **Exact conservation of total acoustic wave energy**:
under `IntegrableOn (fun p => p.1³ * I_dec(n, p.1, p.2)) {0 < p.2 < p.1}`,
`∫_{k > 0} 4π c k³ St[n](k) dk = 0`. -/
theorem acoustic_energy_conservation (c : ℝ) {n : ℝ → ℝ}
    (hint : IntegrableOn (fun p : ℝ × ℝ => p.1 ^ 3 * decayIntegrand n p.1 p.2)
      {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}) :
    ∫ k in Ioi 0, 4 * π * c * k ^ 3 * collisionIntegral n k = 0 := by
  let T : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 < p.2 ∧ p.2 < p.1}
  have hT_meas : MeasurableSet T :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  let F : ℝ × ℝ → ℝ := fun p => p.1 ^ 3 * decayIntegrand n p.1 p.2
  let G : ℝ × ℝ → ℝ := fun p => p.2 ^ 3 * mergingIntegrand n p.2 p.1
  have hF_ind : Integrable (T.indicator F) (volume.prod volume) :=
    (integrable_indicator_iff hT_meas).mpr hint
  have hGF : ∀ p ∈ T, G p = (p.2 / p.1) * F p := by
    rintro ⟨a, b⟩ ⟨hb, hba⟩
    have ha : 0 < a := lt_trans hb hba
    dsimp only [F, G]; unfold mergingIntegrand decayIntegrand collisionKernel
    field_simp [ha.ne']
  have hG_int : IntegrableOn G T := by
    have hmeas_ratio : Measurable (fun p : ℝ × ℝ => p.2 / p.1) :=
      measurable_snd.div measurable_fst
    have hG_meas : AEStronglyMeasurable G (volume.restrict T) := by
      refine (hmeas_ratio.aestronglyMeasurable.mul hint.aestronglyMeasurable).congr ?_
      filter_upwards [ae_restrict_mem hT_meas] with p hp
      exact (hGF p hp).symm
    refine hint.norm.mono' hG_meas ?_
    filter_upwards [ae_restrict_mem hT_meas] with p hp
    rw [hGF p hp, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
    have ha : 0 < p.1 := lt_trans hp.1 hp.2
    have hle1 : |p.2 / p.1| ≤ 1 := by
      rw [abs_of_pos (div_pos hp.1 ha), div_le_one ha]; exact hp.2.le
    calc |p.2 / p.1| * |F p| ≤ 1 * |F p| := mul_le_mul_of_nonneg_right hle1 (abs_nonneg _)
      _ = |F p| := one_mul _
  have hG_ind : Integrable (T.indicator G) (volume.prod volume) :=
    (integrable_indicator_iff hT_meas).mpr hG_int
  have hdec_int :
      IntegrableOn (fun k => k ^ 3 * ∫ k₁ in Ioo 0 k, decayIntegrand n k k₁) (Ioi 0) := by
    have h1 := hF_ind.integral_prod_left
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Eventually.of_forall fun a => ?_)
    by_cases ha : 0 < a
    · simp only [mem_Ioi, ha, indicator_of_mem]
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioo]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun b => ?_)
      by_cases hb : b ∈ Ioo 0 a
      · have hT : (a, b) ∈ T := ⟨hb.1, hb.2⟩; simp [hb, hT, F]
      · have hT : (a, b) ∉ T := fun h => hb ⟨h.1, h.2⟩; simp [hb, hT]
    · simp only [mem_Ioi, ha, not_false_eq_true, indicator_of_notMem]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun b => ?_)
      have hT : (a, b) ∉ T := fun h => ha (lt_trans h.1 h.2); simp [hT]
  have hmrg_int :
      IntegrableOn (fun k => k ^ 3 * ∫ k₁ in Ioi k, mergingIntegrand n k k₁) (Ioi 0) := by
    have h1 := hG_ind.integral_prod_right
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h1.congr (Eventually.of_forall fun b => ?_)
    by_cases hb : 0 < b
    · simp only [mem_Ioi, hb, indicator_of_mem]
      rw [← integral_const_mul, ← MeasureTheory.integral_indicator measurableSet_Ioi]
      refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun a => ?_)
      by_cases ha : a ∈ Ioi b
      · have hT : (a, b) ∈ T := ⟨hb, ha⟩; simp [ha, hT, G]
      · have hT : (a, b) ∉ T := fun h => ha h.2; simp [ha, hT]
    · simp only [mem_Ioi, hb, not_false_eq_true, indicator_of_notMem]
      refine integral_eq_zero_of_ae (Eventually.of_forall fun a => ?_)
      have hT : (a, b) ∉ T := fun h => hb h.1; simp [hT]
  have hrewrite : ∫ k in Ioi 0, 4 * π * c * k ^ 3 * collisionIntegral n k =
      4 * π * c * ∫ k in Ioi 0,
        ((k ^ 3 * ∫ k₁ in Ioo 0 k, decayIntegrand n k k₁) -
          2 * (k ^ 3 * ∫ k₁ in Ioi k, mergingIntegrand n k k₁)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun k _ => ?_
    unfold collisionIntegral; ring
  rw [hrewrite, integral_sub hdec_int (hmrg_int.const_mul 2), integral_const_mul,
    acoustic_energy_decay_eq_merging hint, sub_self, mul_zero]

/-! ## Section 6: Dimensional Analysis for the Zakharov–Sagdeev Spectrum -/

/-- `(M, L, T)`-dimensional scale covariance for the 1D acoustic energy spectrum per unit volume
`E(ρ, P, c, k)`, where `[ρ] = M L⁻³`, `[P] = M L⁻¹ T⁻³` (energy flux per unit volume),
`[c] = L T⁻¹`, `[k] = L⁻¹`, and `[E] = M T⁻²`. -/
def IsAcousticScaleCovariant (E : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ M L T ρ P c k : ℝ, 0 < M → 0 < L → 0 < T → 0 < ρ → 0 < P → 0 < c → 0 < k →
    E (M * L ^ (-3 : ℝ) * ρ) (M * L ^ (-1 : ℝ) * T ^ (-3 : ℝ) * P) (L * T ^ (-1 : ℝ) * c)
      (L ^ (-1 : ℝ) * k) =
    M * T ^ (-2 : ℝ) * E ρ P c k

/-- Weak 3-wave turbulence quadratic flux scaling `P ∝ E²`, i.e.,
`E(ρ, λ P, c, k) = λ^(1/2) E(ρ, P, c, k)`. -/
def IsWeakThreeWaveFluxScaling (E : ℝ → ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ lam ρ P c k : ℝ, 0 < lam → 0 < ρ → 0 < P → 0 < c → 0 < k →
    E ρ (lam * P) c k = lam ^ (1 / 2 : ℝ) * E ρ P c k

/-- `(L, T)`-dimensional scale covariance for the 1D energy spectrum per unit mass
`E_m(ε_m, c, k)`, where `[ε_m] = L² T⁻³`, `[c] = L T⁻¹`, `[k] = L⁻¹`, and `[E_m] = L³ T⁻²`. -/
def IsPerMassScaleCovariant (E : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ L T ε_m c k : ℝ, 0 < L → 0 < T → 0 < ε_m → 0 < c → 0 < k →
    E (L ^ (2 : ℝ) * T ^ (-3 : ℝ) * ε_m) (L * T ^ (-1 : ℝ) * c) (L ^ (-1 : ℝ) * k) =
    L ^ (3 : ℝ) * T ^ (-2 : ℝ) * E ε_m c k

/-- **Buckingham-Π similarity form for acoustic turbulence**:
`(M, L, T)`-covariance uniquely reduces `E(ρ, P, c, k)` to `(ρ c² / k) · Φ(P / (ρ c³ k))`. -/
theorem acoustic_dimensional_similarity_form {E : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hcov : IsAcousticScaleCovariant E) {ρ P c k : ℝ}
    (hρ : 0 < ρ) (hP : 0 < P) (hc : 0 < c) (hk : 0 < k) :
    E ρ P c k = (ρ * c ^ 2 / k) * E 1 (P / (ρ * c ^ 3 * k)) 1 1 := by
  have hL : 0 < k := hk
  have hT : 0 < k * c := mul_pos hk hc
  have hM : 0 < k ^ 3 / ρ := div_pos (pow_pos hk 3) hρ
  have h := hcov (k ^ 3 / ρ) k (k * c) ρ P c k hM hL hT hρ hP hc hk
  have h1 : k ^ 3 / ρ * k ^ (-3 : ℝ) * ρ = 1 := by
    rw [rpow_neg hk.le, show k ^ (3 : ℝ) = k ^ 3 by norm_cast]
    field_simp [hρ.ne', hk.ne']
  have h2 : k ^ 3 / ρ * k ^ (-1 : ℝ) * (k * c) ^ (-3 : ℝ) * P = P / (ρ * c ^ 3 * k) := by
    rw [rpow_neg_one, rpow_neg hT.le, show (k * c) ^ (3 : ℝ) = (k * c) ^ 3 by norm_cast]
    field_simp [hρ.ne', hc.ne', hk.ne']
  have h3 : k * (k * c) ^ (-1 : ℝ) * c = 1 := by
    rw [rpow_neg_one]; field_simp [hk.ne', hc.ne']
  have h4 : k ^ (-1 : ℝ) * k = 1 := by
    rw [rpow_neg_one]; field_simp [hk.ne']
  have h5 : k ^ 3 / ρ * (k * c) ^ (-2 : ℝ) = k / (ρ * c ^ 2) := by
    rw [rpow_neg hT.le, show (k * c) ^ (2 : ℝ) = (k * c) ^ 2 by norm_cast]
    field_simp [hρ.ne', hc.ne', hk.ne']
  rw [h1, h2, h3, h4, h5] at h
  calc E ρ P c k = (ρ * c ^ 2 / k) * (k / (ρ * c ^ 2) * E ρ P c k) := by
        field_simp [hρ.ne', hc.ne', hk.ne']
    _ = (ρ * c ^ 2 / k) * E 1 (P / (ρ * c ^ 3 * k)) 1 1 := by rw [← h]

/-- **Zakharov–Sagdeev (1970) dimensional law (per unit volume)**:
`(M, L, T)`-scale covariance together with 3-wave weak-turbulence scaling `E ∝ P^(1/2)` uniquely
forces `E(ρ, P, c, k) = C (ρ P c)^(1/2) k^(-3/2)` with `C = E(1, 1, 1, 1)`. -/
theorem zakharov_sagdeev_dimensional_law {E : ℝ → ℝ → ℝ → ℝ → ℝ}
    (hcov : IsAcousticScaleCovariant E) (hweak : IsWeakThreeWaveFluxScaling E)
    {ρ P c k : ℝ} (hρ : 0 < ρ) (hP : 0 < P) (hc : 0 < c) (hk : 0 < k) :
    E ρ P c k = E 1 1 1 1 * (ρ * P * c) ^ (1 / 2 : ℝ) * k ^ (-(3 / 2 : ℝ)) := by
  rw [acoustic_dimensional_similarity_form hcov hρ hP hc hk]
  have hPi : 0 < P / (ρ * c ^ 3 * k) := by positivity
  have hw := hweak (P / (ρ * c ^ 3 * k)) 1 1 1 1 hPi one_pos one_pos one_pos one_pos
  rw [mul_one] at hw
  rw [hw]
  rw [div_rpow hP.le (by positivity), mul_rpow (by positivity) hk.le,
    mul_rpow hρ.le (by positivity), mul_rpow (by positivity) hc.le,
    mul_rpow hρ.le hP.le]
  have hc3 : (c ^ 3) ^ (1 / 2 : ℝ) = c ^ (3 / 2 : ℝ) := by
    rw [show (c ^ 3 : ℝ) = c ^ (3 : ℝ) by norm_cast, ← rpow_mul hc.le]; norm_num
  have hρ_s : ρ / ρ ^ (1 / 2 : ℝ) = ρ ^ (1 / 2 : ℝ) := by
    rw [div_eq_iff (rpow_pos_of_pos hρ _).ne', ← rpow_add hρ]; norm_num
  have hc_s : c ^ 2 / c ^ (3 / 2 : ℝ) = c ^ (1 / 2 : ℝ) := by
    rw [show (c ^ 2 : ℝ) = c ^ (2 : ℝ) by norm_cast, ← rpow_sub hc]; congr 1; norm_num
  have hk_s : (k * k ^ (1 / 2 : ℝ))⁻¹ = k ^ (-(3 / 2 : ℝ)) := by
    rw [mul_comm, ← rpow_add_one hk.ne', ← rpow_neg hk.le]; congr 1; norm_num
  rw [hc3]
  calc
    ρ * c ^ 2 / k * ((P ^ (1 / 2 : ℝ) / (ρ ^ (1 / 2 : ℝ) * c ^ (3 / 2 : ℝ) * k ^ (1 / 2 : ℝ))) *
        E 1 1 1 1)
      = E 1 1 1 1 * ((ρ / ρ ^ (1 / 2 : ℝ)) * P ^ (1 / 2 : ℝ) * (c ^ 2 / c ^ (3 / 2 : ℝ))) *
          (k * k ^ (1 / 2 : ℝ))⁻¹ := by
        field_simp [hρ.ne', hc.ne', hk.ne', (rpow_pos_of_pos hρ _).ne',
          (rpow_pos_of_pos hc _).ne', (rpow_pos_of_pos hk _).ne']
    _ = E 1 1 1 1 * (ρ ^ (1 / 2 : ℝ) * P ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) *
          k ^ (-(3 / 2 : ℝ)) := by rw [hρ_s, hc_s, hk_s]

/-- **Zakharov–Sagdeev (1970) dimensional law (per unit mass)**:
`(L, T)`-scale covariance together with `E_m(λ ε_m, c, k) = λ^(1/2) E_m(ε_m, c, k)` uniquely
forces `E_m(ε_m, c, k) = C (ε_m c)^(1/2) k^(-3/2)`. -/
theorem zakharov_sagdeev_dimensional_law_per_mass {E : ℝ → ℝ → ℝ → ℝ}
    (hcov : IsPerMassScaleCovariant E)
    (hweak : ∀ lam ε_m c k, 0 < lam → 0 < ε_m → 0 < c → 0 < k →
      E (lam * ε_m) c k = lam ^ (1 / 2 : ℝ) * E ε_m c k)
    {ε_m c k : ℝ} (hε : 0 < ε_m) (hc : 0 < c) (hk : 0 < k) :
    E ε_m c k = E 1 1 1 * (ε_m * c) ^ (1 / 2 : ℝ) * k ^ (-(3 / 2 : ℝ)) := by
  have hT : 0 < k * c := mul_pos hk hc
  have h := hcov k (k * c) ε_m c k hk hT hε hc hk
  have h1 : k ^ (2 : ℝ) * (k * c) ^ (-3 : ℝ) * ε_m = ε_m / (c ^ 3 * k) := by
    rw [rpow_neg hT.le, show (k * c) ^ (3 : ℝ) = (k * c) ^ 3 by norm_cast,
      show k ^ (2 : ℝ) = k ^ 2 by norm_cast]
    field_simp [hc.ne', hk.ne']
  have h2 : k * (k * c) ^ (-1 : ℝ) * c = 1 := by
    rw [rpow_neg_one]; field_simp [hk.ne', hc.ne']
  have h3 : k ^ (-1 : ℝ) * k = 1 := by
    rw [rpow_neg_one]; field_simp [hk.ne']
  have h4 : k ^ (3 : ℝ) * (k * c) ^ (-2 : ℝ) = k / c ^ 2 := by
    rw [rpow_neg hT.le, show (k * c) ^ (2 : ℝ) = (k * c) ^ 2 by norm_cast,
      show k ^ (3 : ℝ) = k ^ 3 by norm_cast]
    field_simp [hc.ne', hk.ne']
  rw [h1, h2, h3, h4] at h
  have hw := hweak (ε_m / (c ^ 3 * k)) 1 1 1 (by positivity) one_pos one_pos one_pos
  rw [mul_one] at hw
  rw [hw] at h
  have hE : E ε_m c k = (c ^ 2 / k) * ((ε_m / (c ^ 3 * k)) ^ (1 / 2 : ℝ) * E 1 1 1) := by
    calc E ε_m c k = (c ^ 2 / k) * (k / c ^ 2 * E ε_m c k) := by field_simp [hc.ne', hk.ne']
      _ = (c ^ 2 / k) * ((ε_m / (c ^ 3 * k)) ^ (1 / 2 : ℝ) * E 1 1 1) := by rw [← h]
  rw [hE, div_rpow hε.le (by positivity), mul_rpow (by positivity) hk.le, mul_rpow hε.le hc.le]
  have hc3 : (c ^ 3) ^ (1 / 2 : ℝ) = c ^ (3 / 2 : ℝ) := by
    rw [show (c ^ 3 : ℝ) = c ^ (3 : ℝ) by norm_cast, ← rpow_mul hc.le]; norm_num
  have hc_s : c ^ 2 / c ^ (3 / 2 : ℝ) = c ^ (1 / 2 : ℝ) := by
    rw [show (c ^ 2 : ℝ) = c ^ (2 : ℝ) by norm_cast, ← rpow_sub hc]; congr 1; norm_num
  have hk_s : (k * k ^ (1 / 2 : ℝ))⁻¹ = k ^ (-(3 / 2 : ℝ)) := by
    rw [mul_comm, ← rpow_add_one hk.ne', ← rpow_neg hk.le]; congr 1; norm_num
  rw [hc3]
  calc
    c ^ 2 / k * (ε_m ^ (1 / 2 : ℝ) / (c ^ (3 / 2 : ℝ) * k ^ (1 / 2 : ℝ)) * E 1 1 1)
      = E 1 1 1 * (ε_m ^ (1 / 2 : ℝ) * (c ^ 2 / c ^ (3 / 2 : ℝ))) * (k * k ^ (1 / 2 : ℝ))⁻¹ := by
        field_simp [hc.ne', hk.ne', (rpow_pos_of_pos hc _).ne', (rpow_pos_of_pos hk _).ne']
    _ = E 1 1 1 * (ε_m ^ (1 / 2 : ℝ) * c ^ (1 / 2 : ℝ)) * k ^ (-(3 / 2 : ℝ)) := by
        rw [hc_s, hk_s]

/-- **Contrast with Kolmogorov's K41 `k⁻⁵/³` spectrum**:
under the SAME `(L, T)`-scale covariance, replacing 3-wave scaling (`E_m ∝ ε_m^(1/2)`) by
sound-speed independence (incompressible strong turbulence) uniquely forces
`E_m(ε_m, c, k) = C_K ε_m^(2/3) k^(-5/3)`. -/
theorem kolmogorov_vs_zakharov_sagdeev_dimensional {E : ℝ → ℝ → ℝ → ℝ}
    (hcov : IsPerMassScaleCovariant E)
    (hindep : ∀ ε_m c₁ c₂ k, 0 < ε_m → 0 < c₁ → 0 < c₂ → 0 < k → E ε_m c₁ k = E ε_m c₂ k)
    {ε_m c k : ℝ} (hε : 0 < ε_m) (hc : 0 < c) (hk : 0 < k) :
    E ε_m c k = E 1 1 1 * ε_m ^ (2 / 3 : ℝ) * k ^ (-(5 / 3 : ℝ)) := by
  have hT : 0 < (k ^ 2 * ε_m) ^ (1 / 3 : ℝ) := by positivity
  have h := hcov k ((k ^ 2 * ε_m) ^ (1 / 3 : ℝ)) ε_m c k hk hT hε hc hk
  have h1 : k ^ (2 : ℝ) * ((k ^ 2 * ε_m) ^ (1 / 3 : ℝ)) ^ (-3 : ℝ) * ε_m = 1 := by
    rw [← rpow_mul (by positivity), show (1 / 3 : ℝ) * -3 = -1 by norm_num, rpow_neg_one,
      show k ^ (2 : ℝ) = k ^ 2 by norm_cast]
    field_simp [hk.ne', hε.ne']
  have h3 : k ^ (-1 : ℝ) * k = 1 := by
    rw [rpow_neg_one]; field_simp [hk.ne']
  have h4 : k ^ (3 : ℝ) * ((k ^ 2 * ε_m) ^ (1 / 3 : ℝ)) ^ (-2 : ℝ) =
      ε_m ^ (-(2 / 3 : ℝ)) * k ^ (5 / 3 : ℝ) := by
    rw [← rpow_mul (by positivity), show (1 / 3 : ℝ) * -2 = -(2 / 3 : ℝ) by norm_num,
      mul_rpow (by positivity) hε.le,
      show (k ^ 2 : ℝ) = k ^ (2 : ℝ) by norm_cast, ← rpow_mul hk.le,
      show (2 : ℝ) * -(2 / 3 : ℝ) = -(4 / 3 : ℝ) by norm_num]
    calc k ^ (3 : ℝ) * (k ^ (-(4 / 3 : ℝ)) * ε_m ^ (-(2 / 3 : ℝ)))
        = ε_m ^ (-(2 / 3 : ℝ)) * (k ^ (3 : ℝ) * k ^ (-(4 / 3 : ℝ))) := by ring
      _ = ε_m ^ (-(2 / 3 : ℝ)) * k ^ (5 / 3 : ℝ) := by
          rw [← rpow_add hk]; congr 2; norm_num
  rw [h1, h3, h4] at h
  have hc' : 0 < k * ((k ^ 2 * ε_m) ^ (1 / 3 : ℝ)) ^ (-1 : ℝ) * c := by positivity
  rw [hindep 1 _ 1 1 one_pos hc' one_pos one_pos] at h
  have hε_inv : ε_m ^ (2 / 3 : ℝ) * ε_m ^ (-(2 / 3 : ℝ)) = 1 := by
    rw [← rpow_add hε]; simp
  have hk_inv : k ^ (-(5 / 3 : ℝ)) * k ^ (5 / 3 : ℝ) = 1 := by
    rw [← rpow_add hk]; simp
  calc E ε_m c k
      = (ε_m ^ (2 / 3 : ℝ) * k ^ (-(5 / 3 : ℝ))) *
          (ε_m ^ (-(2 / 3 : ℝ)) * k ^ (5 / 3 : ℝ) * E ε_m c k) := by
        calc E ε_m c k = 1 * 1 * E ε_m c k := by ring
          _ = (ε_m ^ (2 / 3 : ℝ) * ε_m ^ (-(2 / 3 : ℝ))) *
              (k ^ (-(5 / 3 : ℝ)) * k ^ (5 / 3 : ℝ)) * E ε_m c k := by rw [hε_inv, hk_inv]
          _ = _ := by ring
    _ = E 1 1 1 * ε_m ^ (2 / 3 : ℝ) * k ^ (-(5 / 3 : ℝ)) := by rw [← h]; ring

end SovietLean.ZakharovSagdeev1970
