module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Kolmogorov (1941), the three turbulence notes in *Doklady* 30–32 (K41)

Entry: `entries/turbulence/1941-kolmogorov-local-structure-turbulence/`.

This module formalizes the core mathematical deductions of A. N. Kolmogorov's three 1941
*Doklady Akademii Nauk SSSR* notes founding the statistical theory of locally isotropic
turbulence (K41):

1. **Note 1** (*Doklady* 30 (1941), no. 4, 299–303), *The local structure of turbulence in
   incompressible viscous fluid for very large Reynolds numbers*:
   Kolmogorov introduces the microscales of length `η = (ν³ / ε)^(1/4)` (written `λ` in the
   original), velocity `v_η = (ν ε)^(1/4)`, and time `τ_η = (ν / ε)^(1/2)`, states his First
   and Second Similarity Hypotheses, deduces the **2/3 law** `B_{dd}(r) = C (ε r)^(2/3)` in
   the inertial subrange by dimensional analysis, and uses the isotropic incompressibility
   relation `B_{nn}(r) = B_{dd}(r) + (r / 2) B_{dd}'(r)` to obtain the **4/3 ratio**
   `B_{nn}(r) = (4/3) B_{dd}(r)` (and `B_{nn}(r) = 2 B_{dd}(r)` in the dissipative range).

2. **Note 2** (*Doklady* 31 (1941), no. 6, 538–541), *On degeneration of isotropic turbulence
   in an incompressible viscous liquid*:
   Combining Loitsyansky's (1939) conservation law `b(t) L(t)^5 = A = const` with the
   self-similar high-Reynolds-number decay law `db/dt = -c b^(3/2) / L`, Kolmogorov derives
   the **10/7 decay law** `b(t) = b₀ (1 + t/t₀)^(-10/7)` and integral-scale growth
   `L(t) = L₀ (1 + t/t₀)^(2/7)`.

3. **Note 3** (*Doklady* 32 (1941), no. 1, 19–21), *Dissipation of energy in the locally
   isotropic turbulence*:
   Starting from the quasi-stationary Kármán–Howarth equation in structure-function form,
   `6ν (B_{dd}'' + (4/r) B_{dd}') - (B_{ddd}' + (4/r) B_{ddd}) = 4ε`, Kolmogorov integrates
   `d/dr [r⁴ (6ν B_{dd}' - B_{ddd})] = 4ε r⁴` with regularity at `r = 0` to obtain the exact
   integrated Kolmogorov equation `B_{ddd}(r) - 6ν B_{dd}'(r) = -(4/5) ε r`. From this follow
   the **exact 4/5 law** `B_{ddd}(r) / (ε r) → -4/5` (in both the inviscid limit `ν → 0⁺` and
   the inertial-range limit `r / η → ∞`), the **dissipative-range quadratic law**
   `B_{dd}(r) / r² → ε / (15ν)` (Taylor's dissipation relation `ε = 15ν ⟨(∂₁ u₁)²⟩`), and the
   **constant inertial-range skewness** `S = B_{ddd} / B_{dd}^(3/2) = -(4/5) C^(-3/2)`.

## Formal version and how it matches the papers

The physical hypotheses (local isotropy, incompressibility, dimensional covariance,
similarity hypotheses, Loitsyansky conservation, and quasi-stationarity of the
Kármán–Howarth equation) are stated as explicit mathematical assumptions; every algebraic,
dimensional, and calculus deduction from them is fully proved in Lean without `sorry`.

| Paper | Lean | Status |
|---|---|---|
| Note 1: `Re_η = 1`, `v_η = η/τ_η` | `microscale_reynolds_one`, `microscale_velocity_eq` | proved |
| Note 1: Dissipation microscales | `microscale_dissipation_identities` | proved |
| Note 1: First Similarity Hyp. | `first_similarity_law` | proved |
| Note 1: 2/3 law (global & local) | `kolmogorov_two_thirds_law` (+ `_inertial_range`) | proved |
| Note 1: 4/3 & dissipative ratios | `transverse_ratio_two_thirds`, `_dissipative` | proved |
| Note 2: 10/7 verifies ODE | `kolmogorovDecay_loitsyansky`, `_hasDerivAt` | proved |
| Note 2: Loitsyansky ⇒ 10/7 law | `kolmogorov_decay_ten_sevenths_law` | proved |
| Note 3: Flux-deriv K–H eq. | `karman_howarth_flux_deriv` | proved |
| Note 3: Integrated Kolmogorov eq. | `integrated_kolmogorov_equation` | proved |
| Note 3: Exact 4/5 law (3 forms) | `four_fifths_law_inviscid` (+ limits) | proved |
| Note 3: Dissipative `B_{dd}/r²` | `dissipative_range_quadratic_limit` | proved |
| Note 3: Inertial skewness | `inertial_skewness` | proved |
| Note 3: Converse 2/3 from skewness | `two_thirds_from_four_fifths_and_skewness` | proved |

Remarks on notation:
* Kolmogorov denotes the dissipation length microscale by `λ` in Note 1; since `λ` is reserved
  in Lean, we call it `kolmogorovLength` (denoted `η` in modern literature and in the notes).
* In Note 1, the Second Similarity Hypothesis holds physically in the inertial subrange
  `r ≫ η`; we prove both the idealized global-`ν`-independence version
  (`kolmogorov_two_thirds_law`, with constant `C = B_{dd}(1, 1, 1)`) and the physically
  faithful inertial-range version (`kolmogorov_two_thirds_law_inertial_range`, assuming
  `ν`-independence only for `r ≥ ξ₀ η`).
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.Kolmogorov1941Turbulence

/-! ## Note 1: Microscales, Similarity Hypotheses, and the 2/3 Law -/

/-! ### Kolmogorov microscales -/

/-- The Kolmogorov length microscale `η = (ν³ / ε)^(1/4)` (written `λ` in K41 Note 1). -/
noncomputable def kolmogorovLength (ν ε : ℝ) : ℝ := (ν ^ 3 / ε) ^ (1 / 4 : ℝ)

/-- The Kolmogorov velocity microscale `v_η = (ν ε)^(1/4)`. -/
noncomputable def kolmogorovVelocity (ν ε : ℝ) : ℝ := (ν * ε) ^ (1 / 4 : ℝ)

/-- The Kolmogorov time microscale `τ_η = (ν / ε)^(1/2)`. -/
noncomputable def kolmogorovTime (ν ε : ℝ) : ℝ := (ν / ε) ^ (1 / 2 : ℝ)

theorem kolmogorovLength_pos {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    0 < kolmogorovLength ν ε := by
  unfold kolmogorovLength; positivity

theorem kolmogorovVelocity_pos {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    0 < kolmogorovVelocity ν ε := by
  unfold kolmogorovVelocity; positivity

theorem kolmogorovTime_pos {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    0 < kolmogorovTime ν ε := by
  unfold kolmogorovTime; positivity

/-- **Unit microscale Reynolds number**: `Re_η = η · v_η / ν = 1`. -/
theorem microscale_reynolds_one {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    kolmogorovLength ν ε * kolmogorovVelocity ν ε / ν = 1 := by
  unfold kolmogorovLength kolmogorovVelocity
  rw [← mul_rpow (by positivity) (by positivity)]
  have h1 : ν ^ 3 / ε * (ν * ε) = ν ^ 4 := by field_simp
  rw [h1, show (ν ^ 4 : ℝ) = ν ^ (4 : ℝ) by norm_cast, ← rpow_mul hν.le]
  norm_num
  exact hν.ne'

/-- **Microscale velocity–length–time relation**: `v_η = η / τ_η`. -/
theorem microscale_velocity_eq {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    kolmogorovVelocity ν ε = kolmogorovLength ν ε / kolmogorovTime ν ε := by
  unfold kolmogorovVelocity kolmogorovLength kolmogorovTime
  have hτ : (ν / ε) ^ (1 / 2 : ℝ) = ((ν / ε) ^ 2) ^ (1 / 4 : ℝ) := by
    rw [show ((ν / ε) ^ 2 : ℝ) = (ν / ε) ^ (2 : ℝ) by norm_cast, ← rpow_mul (by positivity)]
    norm_num
  rw [hτ, ← div_rpow (by positivity) (by positivity)]
  congr 1
  field_simp

/-- Auxiliary identity: `v_η² = (ν ε)^(1/2)`. -/
theorem kolmogorovVelocity_sq {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    kolmogorovVelocity ν ε ^ 2 = (ν * ε) ^ (1 / 2 : ℝ) := by
  unfold kolmogorovVelocity
  rw [show ((ν * ε) ^ (1 / 4 : ℝ)) ^ 2 = ((ν * ε) ^ (1 / 4 : ℝ)) ^ (2 : ℝ) by norm_cast,
    ← rpow_mul (by positivity)]
  norm_num

/-- **Microscale dissipation identities**:
`ε = ν (v_η / η)² = v_η² / τ_η = η² / τ_η³`. -/
theorem microscale_dissipation_identities {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    ε = ν * (kolmogorovVelocity ν ε / kolmogorovLength ν ε) ^ 2 ∧
    ε = kolmogorovVelocity ν ε ^ 2 / kolmogorovTime ν ε ∧
    ε = kolmogorovLength ν ε ^ 2 / kolmogorovTime ν ε ^ 3 := by
  have hη : 0 < kolmogorovLength ν ε := kolmogorovLength_pos hν hε
  have hτ : 0 < kolmogorovTime ν ε := kolmogorovTime_pos hν hε
  have hv : kolmogorovVelocity ν ε = kolmogorovLength ν ε / kolmogorovTime ν ε :=
    microscale_velocity_eq hν hε
  have h1 : ε = ν / kolmogorovTime ν ε ^ 2 := by
    unfold kolmogorovTime
    rw [show ((ν / ε) ^ (1 / 2 : ℝ)) ^ 2 = ((ν / ε) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) by norm_cast,
      ← rpow_mul (by positivity)]
    norm_num
    field_simp
  have h2 : ε = kolmogorovVelocity ν ε ^ 2 / kolmogorovTime ν ε := by
    rw [kolmogorovVelocity_sq hν hε]
    unfold kolmogorovTime
    rw [← div_rpow (by positivity) (by positivity)]
    have hmul : ν * ε / (ν / ε) = ε ^ 2 := by field_simp
    rw [hmul, show (ε ^ 2 : ℝ) = ε ^ (2 : ℝ) by norm_cast, ← rpow_mul hε.le]
    norm_num
  refine ⟨?_, h2, ?_⟩
  · rw [hv, div_div_cancel_left' hη.ne', inv_pow, ← div_eq_mul_inv]
    exact h1
  · rw [hv, div_pow, div_div] at h2
    convert h2 using 2
    ring

/-- Auxiliary identity: `η² / τ_η = ν`. -/
theorem kolmogorovLength_sq_div_time {ν ε : ℝ} (hν : 0 < ν) (hε : 0 < ε) :
    kolmogorovLength ν ε ^ 2 / kolmogorovTime ν ε = ν := by
  have hre := microscale_reynolds_one hν hε
  have hv := microscale_velocity_eq hν hε
  rw [hv] at hre
  have hν' : ν ≠ 0 := hν.ne'
  rw [div_eq_one_iff_eq hν'] at hre
  calc kolmogorovLength ν ε ^ 2 / kolmogorovTime ν ε
      = kolmogorovLength ν ε * (kolmogorovLength ν ε / kolmogorovTime ν ε) := by ring
    _ = ν := hre

/-! ### First and Second Similarity Hypotheses and the 2/3 Law -/

/-- Dimensional scale covariance of the longitudinal second-order structure function
`B_{dd}(ν, ε, r)` under rescaling of length `L ↦ ℓ L` and time `T ↦ τ T`:
since `[r] = L`, `[ν] = L² T⁻¹`, `[ε] = L² T⁻³`, and `[B_{dd}] = L² T⁻²`,
`B_{dd}(ℓ² τ⁻¹ ν, ℓ² τ⁻³ ε, ℓ r) = ℓ² τ⁻² B_{dd}(ν, ε, r)`. -/
def IsScaleCovariant (Bdd : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ ℓ τ ν ε r : ℝ, 0 < ℓ → 0 < τ → 0 < ν → 0 < ε → 0 < r →
    Bdd (ℓ ^ 2 / τ * ν) (ℓ ^ 2 / τ ^ 3 * ε) (ℓ * r) = ℓ ^ 2 / τ ^ 2 * Bdd ν ε r

/-- The universal dimensionless structure function `β_d(ξ) = B_{dd}(1, 1, ξ)`. -/
def universalBeta (Bdd : ℝ → ℝ → ℝ → ℝ) (ξ : ℝ) : ℝ := Bdd 1 1 ξ

/-- **Kolmogorov's First Similarity Hypothesis (Note 1)**:
any scale-covariant function `B_{dd}(ν, ε, r)` factors as
`B_{dd}(ν, ε, r) = (ν ε)^(1/2) β_d(r / η)`, where `β_d(ξ) = B_{dd}(1, 1, ξ)`. -/
theorem first_similarity_law {Bdd : ℝ → ℝ → ℝ → ℝ} (hcov : IsScaleCovariant Bdd)
    {ν ε r : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hr : 0 < r) :
    Bdd ν ε r = (ν * ε) ^ (1 / 2 : ℝ) * universalBeta Bdd (r / kolmogorovLength ν ε) := by
  have hη : 0 < kolmogorovLength ν ε := kolmogorovLength_pos hν hε
  have hτ : 0 < kolmogorovTime ν ε := kolmogorovTime_pos hν hε
  have h1 := hcov (kolmogorovLength ν ε) (kolmogorovTime ν ε) 1 1
    (r / kolmogorovLength ν ε) hη hτ one_pos one_pos (div_pos hr hη)
  rw [mul_one, mul_one, kolmogorovLength_sq_div_time hν hε,
    ← (microscale_dissipation_identities hν hε).2.2,
    mul_div_cancel₀ r hη.ne'] at h1
  rw [h1, universalBeta]
  congr 1
  rw [← div_pow, ← microscale_velocity_eq hν hε, kolmogorovVelocity_sq hν hε]

/-- **Kolmogorov's 2/3 Law (Note 1, global Second Similarity Hypothesis)**:
if `B_{dd}(ν, ε, r)` is scale-covariant and independent of viscosity `ν`, then
`B_{dd}(ν, ε, r) = C (ε r)^(2/3)` with universal constant `C = B_{dd}(1, 1, 1)`. -/
theorem kolmogorov_two_thirds_law {Bdd : ℝ → ℝ → ℝ → ℝ} (hcov : IsScaleCovariant Bdd)
    (hind : ∀ ν₁ ν₂ ε r : ℝ, 0 < ν₁ → 0 < ν₂ → 0 < ε → 0 < r →
      Bdd ν₁ ε r = Bdd ν₂ ε r)
    {ν ε r : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hr : 0 < r) :
    Bdd ν ε r = Bdd 1 1 1 * (ε * r) ^ (2 / 3 : ℝ) := by
  set νStar : ℝ := (ε * r ^ 4) ^ (1 / 3 : ℝ)
  have hνStar : 0 < νStar := by positivity
  have hηStar : kolmogorovLength νStar ε = r := by
    unfold kolmogorovLength
    have hpow : νStar ^ 3 = ε * r ^ 4 := by
      dsimp only [νStar]
      rw [show ((ε * r ^ 4) ^ (1 / 3 : ℝ)) ^ 3 = ((ε * r ^ 4) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) by norm_cast,
        ← rpow_mul (by positivity)]
      norm_num
    rw [hpow, mul_div_cancel_left₀ _ hε.ne',
      show (r ^ 4 : ℝ) = r ^ (4 : ℝ) by norm_cast, ← rpow_mul hr.le]
    norm_num
  have hvStar : (νStar * ε) ^ (1 / 2 : ℝ) = (ε * r) ^ (2 / 3 : ℝ) := by
    dsimp only [νStar]
    have h1 : (ε * r ^ 4) ^ (1 / 3 : ℝ) * ε = (ε * r) ^ (4 / 3 : ℝ) := by
      rw [mul_rpow hε.le (by positivity), mul_rpow hε.le hr.le,
        show (r ^ 4 : ℝ) = r ^ (4 : ℝ) by norm_cast, ← rpow_mul hr.le]
      have hεpow : ε ^ (1 / 3 : ℝ) * ε = ε ^ (4 / 3 : ℝ) := by
        rw [← rpow_add_one hε.ne']
        norm_num
      calc ε ^ (1 / 3 : ℝ) * r ^ ((4 : ℝ) * (1 / 3)) * ε
          = (ε ^ (1 / 3 : ℝ) * ε) * r ^ (4 / 3 : ℝ) := by norm_num; ring
        _ = ε ^ (4 / 3 : ℝ) * r ^ (4 / 3 : ℝ) := by rw [hεpow]
    rw [h1, ← rpow_mul (by positivity)]
    norm_num
  rw [hind ν νStar ε r hν hνStar hε hr, first_similarity_law hcov hνStar hε hr,
    hηStar, div_self hr.ne', hvStar, universalBeta, mul_comm]

/-- **Kolmogorov's 2/3 Law in the inertial subrange (Note 1, local Second Similarity Hypothesis)**:
assuming `ν`-independence only for separations `r ≥ ξ₀ · η(ν, ε)` (`ξ₀ > 0`), there is a
universal constant `C = ξ₀^(-2/3) β_d(ξ₀)` such that `B_{dd}(ν, ε, r) = C (ε r)^(2/3)`
throughout the inertial range `r ≥ ξ₀ · η(ν, ε)`. -/
theorem kolmogorov_two_thirds_law_inertial_range {Bdd : ℝ → ℝ → ℝ → ℝ}
    (hcov : IsScaleCovariant Bdd) {ξ₀ : ℝ} (hξ₀ : 0 < ξ₀)
    (hind : ∀ ν₁ ν₂ ε r : ℝ, 0 < ν₁ → 0 < ν₂ → 0 < ε → 0 < r →
      ξ₀ * kolmogorovLength ν₁ ε ≤ r → ξ₀ * kolmogorovLength ν₂ ε ≤ r →
      Bdd ν₁ ε r = Bdd ν₂ ε r)
    {ν ε r : ℝ} (hν : 0 < ν) (hε : 0 < ε) (hr : 0 < r)
    (hrange : ξ₀ * kolmogorovLength ν ε ≤ r) :
    Bdd ν ε r = (ξ₀ ^ (-(2 / 3 : ℝ)) * universalBeta Bdd ξ₀) * (ε * r) ^ (2 / 3 : ℝ) := by
  set ν₀ : ℝ := (ε * (r / ξ₀) ^ 4) ^ (1 / 3 : ℝ)
  have hν₀ : 0 < ν₀ := by positivity
  have hη₀ : kolmogorovLength ν₀ ε = r / ξ₀ := by
    unfold kolmogorovLength
    have hpow : ν₀ ^ 3 = ε * (r / ξ₀) ^ 4 := by
      dsimp only [ν₀]
      rw [show ((ε * (r / ξ₀) ^ 4) ^ (1 / 3 : ℝ)) ^ 3 =
          ((ε * (r / ξ₀) ^ 4) ^ (1 / 3 : ℝ)) ^ (3 : ℝ) by norm_cast,
        ← rpow_mul (by positivity)]
      norm_num
    rw [hpow, mul_div_cancel_left₀ _ hε.ne',
      show ((r / ξ₀) ^ 4 : ℝ) = (r / ξ₀) ^ (4 : ℝ) by norm_cast, ← rpow_mul (by positivity)]
    norm_num
  have hrange₀ : ξ₀ * kolmogorovLength ν₀ ε ≤ r := by
    rw [hη₀, mul_div_cancel₀ r hξ₀.ne']
  have hv₀ : (ν₀ * ε) ^ (1 / 2 : ℝ) = ξ₀ ^ (-(2 / 3 : ℝ)) * (ε * r) ^ (2 / 3 : ℝ) := by
    dsimp only [ν₀]
    have h1 : (ε * (r / ξ₀) ^ 4) ^ (1 / 3 : ℝ) * ε =
        (ε * r) ^ (4 / 3 : ℝ) * ξ₀ ^ (-(4 / 3 : ℝ)) := by
      rw [mul_rpow hε.le (by positivity), mul_rpow hε.le hr.le,
        div_pow, div_rpow (by positivity) (by positivity),
        show (r ^ 4 : ℝ) = r ^ (4 : ℝ) by norm_cast,
        show (ξ₀ ^ 4 : ℝ) = ξ₀ ^ (4 : ℝ) by norm_cast,
        ← rpow_mul hr.le, ← rpow_mul hξ₀.le]
      have hεpow : ε ^ (1 / 3 : ℝ) * ε = ε ^ (4 / 3 : ℝ) := by
        rw [← rpow_add_one hε.ne']
        norm_num
      have hξneg : ξ₀ ^ (-(4 / 3 : ℝ)) = (ξ₀ ^ (4 / 3 : ℝ))⁻¹ := rpow_neg hξ₀.le _
      rw [hξneg]
      norm_num
      calc ε ^ (1 / 3 : ℝ) * (r ^ (4 / 3 : ℝ) / ξ₀ ^ (4 / 3 : ℝ)) * ε
          = (ε ^ (1 / 3 : ℝ) * ε) * r ^ (4 / 3 : ℝ) * (ξ₀ ^ (4 / 3 : ℝ))⁻¹ := by ring
        _ = ε ^ (4 / 3 : ℝ) * r ^ (4 / 3 : ℝ) * (ξ₀ ^ (4 / 3 : ℝ))⁻¹ := by rw [hεpow]
    rw [h1, mul_rpow (by positivity) (by positivity),
      ← rpow_mul (by positivity), ← rpow_mul hξ₀.le]
    norm_num
    ring
  rw [hind ν ν₀ ε r hν hν₀ hε hr hrange hrange₀,
    first_similarity_law hcov hν₀ hε hr, hη₀, div_div_cancel₀ hr.ne', hv₀]
  ring

/-! ### Isotropic incompressibility relation and the 4/3 ratio -/

/-- For any power-law longitudinal structure function `B_{dd}(r) = A r^p`, the isotropic
incompressibility relation `B_{nn}(r) = B_{dd}(r) + (r / 2) B_{dd}'(r)` gives
`B_{nn}(r) = (1 + p / 2) B_{dd}(r)`. -/
theorem transverse_ratio_power_law {Bdd Bnn : ℝ → ℝ} {A p r Bdd' : ℝ} (hr : 0 < r)
    (hpow : ∀ s > 0, Bdd s = A * s ^ p)
    (hderiv : HasDerivAt Bdd Bdd' r)
    (hincomp : Bnn r = Bdd r + r / 2 * Bdd') :
    Bnn r = (1 + p / 2) * Bdd r := by
  have hev : Bdd =ᶠ[𝓝 r] fun s ↦ A * s ^ p := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    exact hpow s hs
  have hpowDeriv : HasDerivAt (fun s : ℝ ↦ A * s ^ p) (A * (p * r ^ (p - 1))) r :=
    ((hasDerivAt_id' r).rpow_const (Or.inl hr.ne')).const_mul A |>.congr_deriv (by ring)
  have hBdd' : Bdd' = A * (p * r ^ (p - 1)) :=
    hderiv.unique (hpowDeriv.congr_of_eventuallyEq hev)
  have hrmul : r * r ^ (p - 1) = r ^ p := by
    rw [mul_comm, ← rpow_add_one hr.ne', sub_add_cancel]
  rw [hincomp, hBdd', hpow r hr]
  calc A * r ^ p + r / 2 * (A * (p * r ^ (p - 1)))
      = A * r ^ p + p / 2 * (A * (r * r ^ (p - 1))) := by ring
    _ = A * r ^ p + p / 2 * (A * r ^ p) := by rw [hrmul]
    _ = (1 + p / 2) * (A * r ^ p) := by ring

/-- **Kolmogorov's 4/3 transverse-to-longitudinal ratio (Note 1)**:
for the 2/3 law `B_{dd}(r) = C (ε r)^(2/3)`, isotropic incompressibility forces
`B_{nn}(r) = (4 / 3) B_{dd}(r)`. -/
theorem transverse_ratio_two_thirds {Bdd Bnn : ℝ → ℝ} {C ε r Bdd' : ℝ}
    (hε : 0 < ε) (hr : 0 < r)
    (h23 : ∀ s > 0, Bdd s = C * (ε * s) ^ (2 / 3 : ℝ))
    (hderiv : HasDerivAt Bdd Bdd' r)
    (hincomp : Bnn r = Bdd r + r / 2 * Bdd') :
    Bnn r = (4 / 3 : ℝ) * Bdd r := by
  have hpow : ∀ s > 0, Bdd s = (C * ε ^ (2 / 3 : ℝ)) * s ^ (2 / 3 : ℝ) := by
    intro s hs
    rw [h23 s hs, mul_rpow hε.le hs.le, mul_assoc]
  have h := transverse_ratio_power_law hr hpow hderiv hincomp
  convert h using 2
  norm_num

/-- **Dissipative-range transverse-to-longitudinal ratio (Note 1)**:
for the dissipative quadratic law `B_{dd}(r) = (ε / (15ν)) r²`, isotropic incompressibility
forces `B_{nn}(r) = 2 B_{dd}(r)`. -/
theorem transverse_ratio_dissipative {Bdd Bnn : ℝ → ℝ} {ν ε r Bdd' : ℝ}
    (hdiss : ∀ s, Bdd s = ε / (15 * ν) * s ^ 2)
    (hderiv : HasDerivAt Bdd Bdd' r)
    (hincomp : Bnn r = Bdd r + r / 2 * Bdd') :
    Bnn r = 2 * Bdd r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ ε / (15 * ν) * s ^ 2) (ε / (15 * ν) * (2 * r)) r := by
    have h := (hasDerivAt_pow 2 r).const_mul (ε / (15 * ν))
    simpa using h
  have hBdd' : Bdd' = ε / (15 * ν) * (2 * r) :=
    hderiv.unique (hsq.congr_of_eventuallyEq (Eventually.of_forall hdiss))
  rw [hincomp, hBdd', hdiss r]
  ring

/-! ## Note 2: Decay of Isotropic Turbulence and the Loitsyansky Invariant (10/7 Law) -/

/-- Kolmogorov's 10/7 energy decay profile `b(t) = b₀ (1 + t / t₀)^(-10/7)`. -/
noncomputable def kolmogorovDecayB (b₀ t₀ t : ℝ) : ℝ :=
  b₀ * (1 + t / t₀) ^ (-(10 / 7 : ℝ))

/-- Kolmogorov's 2/7 integral-scale growth profile `L(t) = L₀ (1 + t / t₀)^(2/7)`. -/
noncomputable def kolmogorovDecayL (L₀ t₀ t : ℝ) : ℝ :=
  L₀ * (1 + t / t₀) ^ (2 / 7 : ℝ)

/-- **Loitsyansky conservation** along Kolmogorov's 10/7 and 2/7 profiles:
`b(t) L(t)^5 = b₀ L₀^5` for all `t > -t₀`. -/
theorem kolmogorovDecay_loitsyansky {b₀ L₀ t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : -t₀ < t) :
    kolmogorovDecayB b₀ t₀ t * kolmogorovDecayL L₀ t₀ t ^ 5 = b₀ * L₀ ^ 5 := by
  have hpos : 0 < 1 + t / t₀ := by
    rw [show (1 : ℝ) + t / t₀ = (t₀ + t) / t₀ by field_simp]
    exact div_pos (by linarith) ht₀
  unfold kolmogorovDecayB kolmogorovDecayL
  rw [mul_pow, show ((1 + t / t₀) ^ (2 / 7 : ℝ)) ^ 5 =
      ((1 + t / t₀) ^ (2 / 7 : ℝ)) ^ (5 : ℝ) by norm_cast,
    ← rpow_mul hpos.le]
  calc b₀ * (1 + t / t₀) ^ (-(10 / 7 : ℝ)) * (L₀ ^ 5 * (1 + t / t₀) ^ ((2 / 7 : ℝ) * 5))
      = b₀ * L₀ ^ 5 * ((1 + t / t₀) ^ (-(10 / 7 : ℝ)) * (1 + t / t₀) ^ ((2 / 7 : ℝ) * 5)) := by
          ring
    _ = b₀ * L₀ ^ 5 * (1 + t / t₀) ^ (-(10 / 7 : ℝ) + (2 / 7 : ℝ) * 5) := by
          rw [← rpow_add hpos]
    _ = b₀ * L₀ ^ 5 := by norm_num

/-- **Logarithmic decay rate** of Kolmogorov's 10/7 profile:
`db/dt = -(10/7) b(t) / (t + t₀)` for all `t > -t₀`. -/
theorem kolmogorovDecay_rate_eq {b₀ t₀ t : ℝ} (ht₀ : 0 < t₀) (ht : -t₀ < t) :
    HasDerivAt (kolmogorovDecayB b₀ t₀)
      (-(10 / 7 : ℝ) * kolmogorovDecayB b₀ t₀ t / (t + t₀)) t := by
  have hpos : 0 < 1 + t / t₀ := by
    rw [show (1 : ℝ) + t / t₀ = (t₀ + t) / t₀ by field_simp]
    exact div_pos (by linarith) ht₀
  have hlin : HasDerivAt (fun s : ℝ ↦ 1 + s / t₀) (1 / t₀) t := by
    simpa using ((hasDerivAt_id' t).div_const t₀).const_add (1 : ℝ)
  have hpow := (hlin.rpow_const (p := -(10 / 7 : ℝ)) (Or.inl hpos.ne')).const_mul b₀
  unfold kolmogorovDecayB
  convert hpow using 1
  have hrpow : (1 + t / t₀) ^ (-(10 / 7 : ℝ) - 1) * (1 + t / t₀) =
      (1 + t / t₀) ^ (-(10 / 7 : ℝ)) := by
    rw [← rpow_add_one hpos.ne', sub_add_cancel]
  have hfac : (1 + t / t₀) * t₀ = t + t₀ := by field_simp; ring
  have h1 : (1 + t / t₀) ^ (-(10 / 7 : ℝ) - 1) * (1 / t₀) =
      (1 + t / t₀) ^ (-(10 / 7 : ℝ)) / (t + t₀) := by
    rw [← hrpow, ← hfac, mul_comm (1 + t / t₀) t₀, mul_div_mul_right _ _ hpos.ne']
    ring
  calc -(10 / 7 : ℝ) * (b₀ * (1 + t / t₀) ^ (-(10 / 7 : ℝ))) / (t + t₀)
      = b₀ * (-(10 / 7 : ℝ) * ((1 + t / t₀) ^ (-(10 / 7 : ℝ)) / (t + t₀))) := by ring
    _ = b₀ * (-(10 / 7 : ℝ) * ((1 + t / t₀) ^ (-(10 / 7 : ℝ) - 1) * (1 / t₀))) := by rw [← h1]
    _ = b₀ * (1 / t₀ * -(10 / 7 : ℝ) * (1 + t / t₀) ^ (-(10 / 7 : ℝ) - 1)) := by ring

/-- **Explicit verification of Kolmogorov's decay ODE (Note 2)**:
with `t₀ = 10 L₀ / (7 c b₀^(1/2))`, the 10/7 and 2/7 profiles satisfy
`db/dt = -c b(t)^(3/2) / L(t)` for all `t > -t₀`. -/
theorem kolmogorovDecay_hasDerivAt {b₀ L₀ c t : ℝ} (hb₀ : 0 < b₀) (hL₀ : 0 < L₀)
    (hc : 0 < c) (ht : -(10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))) < t) :
    HasDerivAt (kolmogorovDecayB b₀ (10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))))
      (-c * kolmogorovDecayB b₀ (10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))) t ^ (3 / 2 : ℝ) /
        kolmogorovDecayL L₀ (10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))) t) t := by
  set t₀ : ℝ := 10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))
  have ht₀ : 0 < t₀ := by positivity
  have hpos : 0 < 1 + t / t₀ := by
    rw [show (1 : ℝ) + t / t₀ = (t₀ + t) / t₀ by field_simp]
    exact div_pos (by linarith) ht₀
  have hderiv := kolmogorovDecay_rate_eq (b₀ := b₀) ht₀ ht
  convert hderiv using 1
  unfold kolmogorovDecayB kolmogorovDecayL
  rw [mul_rpow hb₀.le (by positivity), ← rpow_mul hpos.le]
  have hb32 : b₀ ^ (3 / 2 : ℝ) = b₀ * b₀ ^ (1 / 2 : ℝ) := by
    rw [mul_comm, ← rpow_add_one hb₀.ne']
    norm_num
  have hpow : (1 + t / t₀) ^ (-(10 / 7 : ℝ) * (3 / 2 : ℝ)) / (1 + t / t₀) ^ (2 / 7 : ℝ) =
      (1 + t / t₀) ^ (-(10 / 7 : ℝ)) / (1 + t / t₀) := by
    rw [← rpow_sub hpos, ← rpow_sub_one hpos.ne']
    congr 1; norm_num
  have hct₀ : c * b₀ ^ (1 / 2 : ℝ) / L₀ = (10 / 7 : ℝ) / t₀ := by
    dsimp only [t₀]; field_simp
  have hsum : (1 + t / t₀) * t₀ = t + t₀ := by field_simp; ring
  have hsum_ne : t + t₀ ≠ 0 := by linarith
  calc -c * (b₀ ^ (3 / 2 : ℝ) * (1 + t / t₀) ^ (-(10 / 7 : ℝ) * (3 / 2 : ℝ))) /
          (L₀ * (1 + t / t₀) ^ (2 / 7 : ℝ))
      = -(c * b₀ ^ (1 / 2 : ℝ) / L₀) * b₀ *
          ((1 + t / t₀) ^ (-(10 / 7 : ℝ) * (3 / 2 : ℝ)) / (1 + t / t₀) ^ (2 / 7 : ℝ)) := by
          rw [hb32]; ring
    _ = -((10 / 7 : ℝ) / t₀) * b₀ * ((1 + t / t₀) ^ (-(10 / 7 : ℝ)) / (1 + t / t₀)) := by
          rw [hct₀, hpow]
    _ = -(10 / 7 : ℝ) * (b₀ * (1 + t / t₀) ^ (-(10 / 7 : ℝ))) / ((1 + t / t₀) * t₀) := by
          field_simp
    _ = -(10 / 7 : ℝ) * (b₀ * (1 + t / t₀) ^ (-(10 / 7 : ℝ))) / (t + t₀) := by rw [hsum]

/-- **Kolmogorov's 10/7 and 2/7 decay laws (Note 2, derivation from the ODE)**:
any positive solution `(b(t), L(t))` on `[0, ∞)` of Loitsyansky's conservation law
`b(t) L(t)^5 = b₀ L₀^5` and the self-similar decay equation `db/dt = -c b(t)^(3/2) / L(t)`
with `b(0) = b₀ > 0`, `L(0) = L₀ > 0` must equal
`b(t) = b₀ (1 + t/t₀)^(-10/7)` and `L(t) = L₀ (1 + t/t₀)^(2/7)`, where
`t₀ = 10 L₀ / (7 c b₀^(1/2))`. -/
theorem kolmogorov_decay_ten_sevenths_law {b L : ℝ → ℝ} {b₀ L₀ c : ℝ}
    (hb₀ : 0 < b₀) (hL₀ : 0 < L₀) (hc : 0 < c)
    (hb_pos : ∀ s ≥ 0, 0 < b s) (hL_pos : ∀ s ≥ 0, 0 < L s)
    (hb0 : b 0 = b₀)
    (hloit : ∀ s ≥ 0, b s * L s ^ 5 = b₀ * L₀ ^ 5)
    (hode : ∀ s ≥ 0, HasDerivAt b (-c * b s ^ (3 / 2 : ℝ) / L s) s)
    {t : ℝ} (ht : 0 ≤ t) :
    b t = kolmogorovDecayB b₀ (10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))) t ∧
    L t = kolmogorovDecayL L₀ (10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))) t := by
  set t₀ : ℝ := 10 * L₀ / (7 * c * b₀ ^ (1 / 2 : ℝ))
  have ht₀ : 0 < t₀ := by positivity
  set A : ℝ := b₀ * L₀ ^ 5
  have hA : 0 < A := by positivity
  set k : ℝ := (7 / 10 : ℝ) * c * A ^ (-(1 / 5 : ℝ))
  set g : ℝ → ℝ := fun s ↦ b s ^ (-(7 / 10 : ℝ)) - k * s
  -- Along the solution, `L(s) = A^(1/5) b(s)^(-1/5)` and `g'(s) = 0`.
  have hL_eq : ∀ s ≥ 0, L s = A ^ (1 / 5 : ℝ) * b s ^ (-(1 / 5 : ℝ)) := by
    intro s hs
    have hLs : 0 < L s := hL_pos s hs
    have hbs : 0 < b s := hb_pos s hs
    have hpow : L s ^ 5 = (A ^ (1 / 5 : ℝ) * b s ^ (-(1 / 5 : ℝ))) ^ 5 := by
      rw [mul_pow,
        show (A ^ (1 / 5 : ℝ)) ^ 5 = (A ^ (1 / 5 : ℝ)) ^ (5 : ℝ) by norm_cast,
        show (b s ^ (-(1 / 5 : ℝ))) ^ 5 = (b s ^ (-(1 / 5 : ℝ))) ^ (5 : ℝ) by norm_cast,
        ← rpow_mul hA.le, ← rpow_mul hbs.le]
      norm_num
      rw [rpow_neg_one, ← div_eq_mul_inv]
      exact (eq_div_iff hbs.ne').mpr (by rw [mul_comm]; exact hloit s hs)
    have h5 : (5 : ℕ) ≠ 0 := by norm_num
    exact (pow_left_inj₀ hLs.le (by positivity) h5).mp hpow
  have hg_deriv : ∀ s ≥ 0, HasDerivAt g 0 s := by
    intro s hs
    have hbs : 0 < b s := hb_pos s hs
    have h1 := ((hode s hs).rpow_const (p := -(7 / 10 : ℝ)) (Or.inl hbs.ne')).fun_sub
      ((hasDerivAt_id' s).const_mul k)
    dsimp only [g]
    convert h1 using 1
    rw [hL_eq s hs]
    dsimp only [k]
    have hAinv : (A ^ (1 / 5 : ℝ))⁻¹ = A ^ (-(1 / 5 : ℝ)) := (rpow_neg hA.le _).symm
    have hpowb : b s ^ (-(7 / 10 : ℝ) - 1) * (b s ^ (3 / 2 : ℝ) / b s ^ (-(1 / 5 : ℝ))) = 1 := by
      rw [← rpow_sub hbs, ← rpow_add hbs]
      norm_num
    have hstep : -c * b s ^ (3 / 2 : ℝ) / (A ^ (1 / 5 : ℝ) * b s ^ (-(1 / 5 : ℝ))) *
        -(7 / 10 : ℝ) * b s ^ (-(7 / 10 : ℝ) - 1) =
        (7 / 10 : ℝ) * c * A ^ (-(1 / 5 : ℝ)) *
          (b s ^ (-(7 / 10 : ℝ) - 1) * (b s ^ (3 / 2 : ℝ) / b s ^ (-(1 / 5 : ℝ)))) := by
      rw [← hAinv]; ring
    rw [hstep, hpowb, mul_one, sub_self]
  -- Integrate `g' = 0` on `[0, t]`.
  have hconst : g t = g 0 :=
    constant_of_has_deriv_right_zero
      (fun s hs ↦ (hg_deriv s hs.1).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg_deriv s hs.1).hasDerivWithinAt)
      t ⟨ht, le_rfl⟩
  have hbt_inv : b t ^ (-(7 / 10 : ℝ)) = b₀ ^ (-(7 / 10 : ℝ)) * (1 + t / t₀) := by
    have hg0 : g 0 = b₀ ^ (-(7 / 10 : ℝ)) := by simp [g, hb0]
    have hgt : b t ^ (-(7 / 10 : ℝ)) = b₀ ^ (-(7 / 10 : ℝ)) + k * t := by
      dsimp only [g] at hconst; linarith
    have hk : k = b₀ ^ (-(7 / 10 : ℝ)) / t₀ := by
      dsimp only [k, A, t₀]
      rw [mul_rpow hb₀.le (by positivity),
        show (L₀ ^ 5 : ℝ) = L₀ ^ (5 : ℝ) by norm_cast, ← rpow_mul hL₀.le]
      norm_num
      rw [rpow_neg_one]
      have hbpow : b₀ ^ (-(1 / 5 : ℝ)) = b₀ ^ (-(7 / 10 : ℝ)) * b₀ ^ (1 / 2 : ℝ) := by
        rw [← rpow_add hb₀]; norm_num
      rw [hbpow]
      field_simp
    rw [hgt, hk]
    ring
  have h1pos : 0 < 1 + t / t₀ := by positivity
  have hbt : b t = kolmogorovDecayB b₀ t₀ t := by
    have hbs : 0 < b t := hb_pos t ht
    have hraise := congrArg (fun x : ℝ ↦ x ^ (-(10 / 7 : ℝ))) hbt_inv
    rw [← rpow_mul hbs.le, mul_rpow (by positivity) h1pos.le,
      ← rpow_mul hb₀.le] at hraise
    norm_num at hraise
    exact hraise
  refine ⟨hbt, ?_⟩
  have hLt_pos : 0 < L t := hL_pos t ht
  have hL_prof_pos : 0 < kolmogorovDecayL L₀ t₀ t := by
    unfold kolmogorovDecayL; positivity
  have hpowL : L t ^ 5 = kolmogorovDecayL L₀ t₀ t ^ 5 := by
    have h1 := hloit t ht
    have h2 := kolmogorovDecay_loitsyansky (b₀ := b₀) (L₀ := L₀) ht₀ (by linarith : -t₀ < t)
    rw [hbt] at h1
    have hbt_pos : 0 < kolmogorovDecayB b₀ t₀ t := by rw [← hbt]; exact hb_pos t ht
    exact mul_left_cancel₀ hbt_pos.ne' (h1.trans h2.symm)
  exact (pow_left_inj₀ hLt_pos.le hL_prof_pos.le (by norm_num : (5 : ℕ) ≠ 0)).mp hpowL

/-! ## Note 3: Kármán–Howarth Equation, Exact 4/5 Law, Dissipative Limit & Skewness -/

/-- The quasi-stationary Kármán–Howarth equation in structure-function form
(Kolmogorov 1941, Note 3, Eq. (3)):
`6ν (B_{dd}'' + (4/r) B_{dd}') - (B_{ddd}' + (4/r) B_{ddd}) = 4ε`. -/
def karmanHowarthEq (ν ε r Bdd' Bdd'' Bddd Bddd' : ℝ) : Prop :=
  6 * ν * (Bdd'' + 4 / r * Bdd') - (Bddd' + 4 / r * Bddd) = 4 * ε

/-- The radial flux `F(r) = r⁴ (6ν B_{dd}'(r) - B_{ddd}(r))` whose derivative is `4ε r⁴`
under the stationary Kármán–Howarth equation. -/
def kolmogorovFlux (ν : ℝ) (Bdd' Bddd : ℝ → ℝ) (r : ℝ) : ℝ :=
  r ^ 4 * (6 * ν * Bdd' r - Bddd r)

/-- **Flux-derivative form of the Kármán–Howarth equation (Note 3)**:
`d/dr [r⁴ (6ν B_{dd}'(r) - B_{ddd}(r))] = 4ε r⁴` follows from the expanded
Kármán–Howarth equation `6ν (B_{dd}'' + (4/r) B_{dd}') - (B_{ddd}' + (4/r) B_{ddd}) = 4ε`. -/
theorem karman_howarth_flux_deriv {Bdd' Bdd'' Bddd Bddd' : ℝ → ℝ} {ν ε r : ℝ} (hr : r ≠ 0)
    (h1 : HasDerivAt Bdd' (Bdd'' r) r) (h2 : HasDerivAt Bddd (Bddd' r) r)
    (hkh : karmanHowarthEq ν ε r (Bdd' r) (Bdd'' r) (Bddd r) (Bddd' r)) :
    HasDerivAt (kolmogorovFlux ν Bdd' Bddd) (4 * ε * r ^ 4) r := by
  have hprod := (hasDerivAt_pow 4 r).mul ((h1.const_mul (6 * ν)).fun_sub h2)
  unfold kolmogorovFlux
  convert hprod using 1
  unfold karmanHowarthEq at hkh
  have hkh' : r * (6 * ν * Bdd'' r - Bddd' r) + 4 * (6 * ν * Bdd' r - Bddd r) = 4 * ε * r := by
    field_simp at hkh
    linarith
  calc 4 * ε * r ^ 4
      = (4 * ε * r) * r ^ 3 := by ring
    _ = (r * (6 * ν * Bdd'' r - Bddd' r) + 4 * (6 * ν * Bdd' r - Bddd r)) * r ^ 3 := by rw [hkh']
    _ = 4 * r ^ 3 * (6 * ν * Bdd' r - Bddd r) + r ^ 4 * (6 * ν * Bdd'' r - Bddd' r) := by ring

/-- **Integrated Kolmogorov equation (Note 3)**:
if `F(r) = r⁴ (6ν B_{dd}'(r) - B_{ddd}(r))` satisfies `F'(r) = 4ε r⁴` for all `r > 0` and
`F(r) → 0` as `r → 0⁺` (regularity at the origin), then for every `r > 0`:
`B_{ddd}(r) - 6ν B_{dd}'(r) = -(4 / 5) ε r`. -/
theorem integrated_kolmogorov_equation {Bdd' Bddd : ℝ → ℝ} {ν ε : ℝ}
    (hflux : ∀ r > 0, HasDerivAt (kolmogorovFlux ν Bdd' Bddd) (4 * ε * r ^ 4) r)
    (hreg : Tendsto (kolmogorovFlux ν Bdd' Bddd) (𝓝[>] 0) (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Bddd r - 6 * ν * Bdd' r = -(4 / 5 : ℝ) * ε * r := by
  set G : ℝ → ℝ := fun s ↦ kolmogorovFlux ν Bdd' Bddd s - (4 / 5 : ℝ) * ε * s ^ 5
  have hGderiv : ∀ s > 0, HasDerivAt G 0 s := by
    intro s hs
    have hpoly : HasDerivAt (fun x : ℝ ↦ (4 / 5 : ℝ) * ε * x ^ 5) (4 * ε * s ^ 4) s := by
      have h := (hasDerivAt_pow 5 s).const_mul ((4 / 5 : ℝ) * ε)
      convert h using 1
      ring
    have hsub := (hflux s hs).fun_sub hpoly
    simpa [G] using hsub
  -- On every compact interval `[a, r]` with `0 < a ≤ r`, `G` is constant.
  have hGconst : ∀ a, 0 < a → a ≤ r → G a = G r := by
    intro a ha har
    have h := constant_of_has_deriv_right_zero
      (f := G) (a := a) (b := r)
      (fun s hs ↦ (hGderiv s (lt_of_lt_of_le ha hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hGderiv s (lt_of_lt_of_le ha hs.1)).hasDerivWithinAt)
      r ⟨har, le_rfl⟩
    exact h.symm
  -- As `a → 0⁺`, `G a → 0` by regularity, while eventually `G a = G r`.
  have hGzero : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have hpoly0 : Tendsto (fun s : ℝ ↦ (4 / 5 : ℝ) * ε * s ^ 5) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun s : ℝ ↦ (4 / 5 : ℝ) * ε * s ^ 5) := by fun_prop
      have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using ht
    simpa [G] using hreg.sub hpoly0
  have hGval : Tendsto G (𝓝[>] 0) (𝓝 (G r)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with a ha
    exact (hGconst a ha.1 ha.2.le).symm
  have hGr : G r = 0 := tendsto_nhds_unique hGval hGzero
  dsimp only [G, kolmogorovFlux] at hGr
  have hr4 : r ^ 4 ≠ 0 := pow_ne_zero 4 hr.ne'
  have hfac : r ^ 4 * (6 * ν * Bdd' r - Bddd r - (4 / 5 : ℝ) * ε * r) = 0 := by linarith
  have hlin : 6 * ν * Bdd' r - Bddd r - (4 / 5 : ℝ) * ε * r = 0 :=
    (mul_eq_zero.mp hfac).resolve_left hr4
  linarith

/-- **Kármán–Howarth equation ⇒ integrated Kolmogorov equation (Note 3)**:
combines `karman_howarth_flux_deriv` and `integrated_kolmogorov_equation` directly from the
expanded Kármán–Howarth equation on `(0, ∞)` and regularity at the origin. -/
theorem kolmogorov_equation_from_karman_howarth {Bdd' Bdd'' Bddd Bddd' : ℝ → ℝ} {ν ε : ℝ}
    (h1 : ∀ r > 0, HasDerivAt Bdd' (Bdd'' r) r)
    (h2 : ∀ r > 0, HasDerivAt Bddd (Bddd' r) r)
    (hkh : ∀ r > 0, karmanHowarthEq ν ε r (Bdd' r) (Bdd'' r) (Bddd r) (Bddd' r))
    (hreg : Tendsto (kolmogorovFlux ν Bdd' Bddd) (𝓝[>] 0) (𝓝 0))
    {r : ℝ} (hr : 0 < r) :
    Bddd r - 6 * ν * Bdd' r = -(4 / 5 : ℝ) * ε * r :=
  integrated_kolmogorov_equation
    (fun s hs ↦ karman_howarth_flux_deriv hs.ne' (h1 s hs) (h2 s hs) (hkh s hs))
    hreg hr

/-! ### Kolmogorov's Exact 4/5 Law -/

/-- **Kolmogorov's Exact 4/5 Law at `ν = 0` (Note 3)**:
setting viscosity `ν = 0` in the integrated Kolmogorov equation yields `B_{ddd}(r) = -(4/5) ε r`. -/
theorem four_fifths_law_inviscid {Bdd' Bddd : ℝ → ℝ} {ε r : ℝ}
    (heq : Bddd r - 6 * 0 * Bdd' r = -(4 / 5 : ℝ) * ε * r) :
    Bddd r = -(4 / 5 : ℝ) * ε * r := by
  linarith

/-- **Kolmogorov's Exact 4/5 Law in the inviscid limit `ν → 0⁺` (Note 3)**:
at fixed separation `r > 0` and dissipation `ε > 0`, if
`B_{ddd}(ν, r) - 6ν B_{dd}'(ν, r) = -(4/5) ε r` and `B_{dd}'(ν, r)` stays bounded as
`ν → 0⁺`, then `B_{ddd}(ν, r) / (ε r) → -4/5`. -/
theorem four_fifths_law_inviscid_limit {Bdd' Bddd : ℝ → ℝ → ℝ} {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r)
    (heq : ∀ ν > 0, Bddd ν r - 6 * ν * Bdd' ν r = -(4 / 5 : ℝ) * ε * r)
    (hbdd : ∃ M : ℝ, ∀ᶠ ν in 𝓝[>] 0, |Bdd' ν r| ≤ M) :
    Tendsto (fun ν ↦ Bddd ν r / (ε * r)) (𝓝[>] 0) (𝓝 (-(4 / 5 : ℝ))) := by
  obtain ⟨M, hM⟩ := hbdd
  have hvisc : Tendsto (fun ν : ℝ ↦ 6 * ν * Bdd' ν r / (ε * r)) (𝓝[>] 0) (𝓝 0) := by
    have hnu : Tendsto (fun ν : ℝ ↦ 6 * ν * M / (ε * r)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ν : ℝ ↦ 6 * ν * M / (ε * r)) := by fun_prop
      have ht := (hc.continuousAt (x := 0)).tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
      simpa using ht
    have hneg : Tendsto (fun ν : ℝ ↦ -(6 * ν * M / (ε * r))) (𝓝[>] 0) (𝓝 0) := by
      simpa using hnu.neg
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hneg hnu ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hM] with ν (hν : 0 < ν) hle
      have h1 : -M ≤ Bdd' ν r := neg_le_of_abs_le hle
      rw [← neg_div]
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
    · filter_upwards [self_mem_nhdsWithin, hM] with ν (hν : 0 < ν) hle
      have h1 : Bdd' ν r ≤ M := le_of_abs_le hle
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      nlinarith
  have hsum : Tendsto (fun ν : ℝ ↦ -(4 / 5 : ℝ) + 6 * ν * Bdd' ν r / (ε * r))
      (𝓝[>] 0) (𝓝 (-(4 / 5 : ℝ))) := by
    simpa using tendsto_const_nhds.add hvisc
  refine hsum.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ν (hν : 0 < ν)
  have h := heq ν hν
  have hB : Bddd ν r = -(4 / 5 : ℝ) * ε * r + 6 * ν * Bdd' ν r := by linarith
  rw [hB]
  have hεr : ε * r ≠ 0 := (mul_pos hε hr).ne'
  field_simp

/-- **Viscous correction to the 4/5 law under the 2/3 scaling**:
for `B_{dd}(r) = C (ε r)^(2/3)`, the dimensionless viscous term in the Kolmogorov equation is
`6ν B_{dd}'(r) / (ε r) = 4 C (η / r)^(4/3)`. -/
theorem viscous_correction_two_thirds {Bdd : ℝ → ℝ} {C ν ε r Bdd' : ℝ}
    (hν : 0 < ν) (hε : 0 < ε) (hr : 0 < r)
    (h23 : ∀ s > 0, Bdd s = C * (ε * s) ^ (2 / 3 : ℝ))
    (hderiv : HasDerivAt Bdd Bdd' r) :
    6 * ν * Bdd' / (ε * r) = 4 * C * (kolmogorovLength ν ε / r) ^ (4 / 3 : ℝ) := by
  have hev : Bdd =ᶠ[𝓝 r] fun s ↦ (C * ε ^ (2 / 3 : ℝ)) * s ^ (2 / 3 : ℝ) := by
    filter_upwards [eventually_gt_nhds hr] with s hs
    rw [h23 s hs, mul_rpow hε.le hs.le, mul_assoc]
  have hpowDeriv : HasDerivAt (fun s : ℝ ↦ (C * ε ^ (2 / 3 : ℝ)) * s ^ (2 / 3 : ℝ))
      ((C * ε ^ (2 / 3 : ℝ)) * ((2 / 3 : ℝ) * r ^ ((2 / 3 : ℝ) - 1))) r :=
    ((hasDerivAt_id' r).rpow_const (Or.inl hr.ne')).const_mul (C * ε ^ (2 / 3 : ℝ))
      |>.congr_deriv (by ring)
  have hBdd' : Bdd' = C * ε ^ (2 / 3 : ℝ) * ((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ))) := by
    have h := hderiv.unique (hpowDeriv.congr_of_eventuallyEq hev)
    convert h using 3
    norm_num
  have hη43 : kolmogorovLength ν ε ^ (4 / 3 : ℝ) = ν * ε ^ (-(1 / 3 : ℝ)) := by
    unfold kolmogorovLength
    rw [← rpow_mul (by positivity)]
    norm_num
    rw [div_rpow (by positivity) hε.le,
      show (ν ^ 3 : ℝ) = ν ^ (3 : ℝ) by norm_cast, ← rpow_mul hν.le]
    norm_num
    rw [div_eq_mul_inv, rpow_neg hε.le]
  have hεratio : ε ^ (2 / 3 : ℝ) / ε = ε ^ (-(1 / 3 : ℝ)) := by
    rw [← rpow_sub_one hε.ne']
    norm_num
  have hrratio : r ^ (-(1 / 3 : ℝ)) / r = (r ^ (4 / 3 : ℝ))⁻¹ := by
    rw [← rpow_sub_one hr.ne', ← rpow_neg hr.le]
    congr 1; norm_num
  rw [hBdd', div_rpow (kolmogorovLength_pos hν hε).le hr.le, hη43]
  calc 6 * ν * (C * ε ^ (2 / 3 : ℝ) * ((2 / 3 : ℝ) * r ^ (-(1 / 3 : ℝ)))) / (ε * r)
      = 4 * C * ν * (ε ^ (2 / 3 : ℝ) / ε) * (r ^ (-(1 / 3 : ℝ)) / r) := by ring
    _ = 4 * C * ν * ε ^ (-(1 / 3 : ℝ)) * (r ^ (4 / 3 : ℝ))⁻¹ := by rw [hεratio, hrratio]
    _ = 4 * C * (ν * ε ^ (-(1 / 3 : ℝ)) / r ^ (4 / 3 : ℝ)) := by ring

/-- **Kolmogorov's Exact 4/5 Law in the inertial-range limit `r / η → ∞` (Note 3)**:
for fixed `ν > 0` and `ε > 0`, if `B_{dd}(r) = C (ε r)^(2/3)` and
`B_{ddd}(r) - 6ν B_{dd}'(r) = -(4/5) ε r` for all `r > 0`, then
`B_{ddd}(r) / (ε r) → -4/5` as `r → ∞`. -/
theorem four_fifths_law_inertial_limit {Bdd Bdd' Bddd : ℝ → ℝ} {C ν ε : ℝ}
    (hν : 0 < ν) (hε : 0 < ε)
    (h23 : ∀ r > 0, Bdd r = C * (ε * r) ^ (2 / 3 : ℝ))
    (hderiv : ∀ r > 0, HasDerivAt Bdd (Bdd' r) r)
    (heq : ∀ r > 0, Bddd r - 6 * ν * Bdd' r = -(4 / 5 : ℝ) * ε * r) :
    Tendsto (fun r ↦ Bddd r / (ε * r)) atTop (𝓝 (-(4 / 5 : ℝ))) := by
  have hη : 0 < kolmogorovLength ν ε := kolmogorovLength_pos hν hε
  have hdecay : Tendsto (fun r : ℝ ↦ 4 * C * kolmogorovLength ν ε ^ (4 / 3 : ℝ) *
      r ^ (-(4 / 3 : ℝ))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ (-(4 / 3 : ℝ))) atTop (𝓝 0) :=
      tendsto_rpow_neg_atTop (by norm_num)
    simpa using hpow.const_mul (4 * C * kolmogorovLength ν ε ^ (4 / 3 : ℝ))
  have hsum : Tendsto (fun r : ℝ ↦ -(4 / 5 : ℝ) +
      4 * C * kolmogorovLength ν ε ^ (4 / 3 : ℝ) * r ^ (-(4 / 3 : ℝ)))
      atTop (𝓝 (-(4 / 5 : ℝ))) := by
    simpa using tendsto_const_nhds.add hdecay
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hvc := viscous_correction_two_thirds hν hε hr h23 (hderiv r hr)
  have hB : Bddd r = -(4 / 5 : ℝ) * ε * r + 6 * ν * Bdd' r := by linarith [heq r hr]
  have hεr : ε * r ≠ 0 := (mul_pos hε hr).ne'
  have hdiv : Bddd r / (ε * r) = -(4 / 5 : ℝ) + 6 * ν * Bdd' r / (ε * r) := by
    rw [hB]; field_simp
  rw [hdiv, hvc, div_rpow hη.le hr.le, rpow_neg hr.le]
  ring

/-! ### Dissipative-range quadratic law and Taylor's dissipation relation -/

/-- **Dissipative-range derivative limit (Note 3)**:
if `B_{ddd}(r) - 6ν B_{dd}'(r) = -(4/5) ε r` for `r > 0` and `B_{ddd}(r) = o(r)` as `r → 0⁺`,
then `B_{dd}'(r) / r → 2ε / (15ν)` as `r → 0⁺`. -/
theorem dissipative_range_deriv_limit {Bdd' Bddd : ℝ → ℝ} {ν ε : ℝ} (hν : 0 < ν)
    (heq : ∀ r > 0, Bddd r - 6 * ν * Bdd' r = -(4 / 5 : ℝ) * ε * r)
    (ho : Tendsto (fun r ↦ Bddd r / r) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun r ↦ Bdd' r / r) (𝓝[>] 0) (𝓝 (2 * ε / (15 * ν))) := by
  have hlim : Tendsto (fun r ↦ (Bddd r / r + (4 / 5 : ℝ) * ε) / (6 * ν))
      (𝓝[>] 0) (𝓝 ((0 + (4 / 5 : ℝ) * ε) / (6 * ν))) :=
    (ho.add tendsto_const_nhds).div_const (6 * ν)
  have hval : (0 + (4 / 5 : ℝ) * ε) / (6 * ν) = 2 * ε / (15 * ν) := by ring
  rw [hval] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
  have h := heq r hr
  have hν' : ν ≠ 0 := hν.ne'
  have hr' : r ≠ 0 := hr.ne'
  field_simp
  linarith

/-- **Dissipative-range quadratic law and Taylor's dissipation relation (Note 3)**:
under the hypotheses of `dissipative_range_deriv_limit`, if `B_{dd}(0) = 0`, `B_{dd}` is
right-continuous at `0`, and `B_{dd}` has derivative `B_{dd}'` on `(0, ∞)`, then
`B_{dd}(r) / r² → ε / (15ν)` as `r → 0⁺` (equivalently `ε = 15ν ⟨(∂₁ u₁)²⟩`). -/
theorem dissipative_range_quadratic_limit {Bdd Bdd' Bddd : ℝ → ℝ} {ν ε : ℝ} (hν : 0 < ν)
    (heq : ∀ r > 0, Bddd r - 6 * ν * Bdd' r = -(4 / 5 : ℝ) * ε * r)
    (ho : Tendsto (fun r ↦ Bddd r / r) (𝓝[>] 0) (𝓝 0))
    (hcont0 : ContinuousWithinAt Bdd (Ici 0) 0)
    (h0 : Bdd 0 = 0)
    (hderiv : ∀ r > 0, HasDerivAt Bdd (Bdd' r) r) :
    Tendsto (fun r ↦ Bdd r / r ^ 2) (𝓝[>] 0) (𝓝 (ε / (15 * ν))) := by
  have hdl := dissipative_range_deriv_limit hν heq ho
  rw [Metric.tendsto_nhds] at hdl ⊢
  intro δ hδ
  have hdl' := hdl (2 * δ) (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hdl' ⊢
  obtain ⟨ρ, hρ, hρ_bound⟩ := hdl'
  refine ⟨ρ, hρ, fun r hdist hr ↦ ?_⟩
  have hrpos : 0 < r := hr
  have hrlt : r < ρ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hrpos] at hdist
    exact hdist
  set a : ℝ := ε / (15 * ν)
  -- On `(0, r)`, `|Bdd'(s)/s - 2a| < 2δ` implies `(2a - 2δ) s < Bdd'(s) < (2a + 2δ) s`,
  -- so `Bdd(s) - (a - δ) s²` and `(a + δ) s² - Bdd(s)` are strictly increasing on `[0, r]`.
  have hcont_Icc : ContinuousOn Bdd (Icc 0 r) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hspos
    · exact hcont0.mono (fun x hx ↦ hx.1)
    · exact (hderiv s hspos).continuousAt.continuousWithinAt
  have hbound_s : ∀ s ∈ Ioo 0 r, (2 * a - 2 * δ) * s < Bdd' s ∧ Bdd' s < (2 * a + 2 * δ) * s := by
    intro s hs
    have hs_dist : dist s 0 < ρ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
      exact lt_trans hs.2 hrlt
    have hb := hρ_bound hs_dist hs.1
    rw [Real.dist_eq, abs_lt] at hb
    have h2a : 2 * ε / (15 * ν) = 2 * a := by dsimp only [a]; ring
    rw [h2a] at hb
    constructor
    · have := (lt_div_iff₀ hs.1).mp (by linarith : 2 * a - 2 * δ < Bdd' s / s)
      linarith
    · have := (div_lt_iff₀ hs.1).mp (by linarith : Bdd' s / s < 2 * a + 2 * δ)
      linarith
  have hlow : (a - δ) * r ^ 2 < Bdd r := by
    set f : ℝ → ℝ := fun s ↦ Bdd s - (a - δ) * s ^ 2
    have hf_cont : ContinuousOn f (Icc 0 r) :=
      hcont_Icc.sub (by fun_prop)
    have hf_deriv : ∀ s ∈ interior (Icc 0 r), 0 < deriv f s := by
      intro s hs
      rw [interior_Icc] at hs
      have hfs : HasDerivAt f (Bdd' s - (a - δ) * (2 * s)) s := by
        have hsq : HasDerivAt (fun x : ℝ ↦ (a - δ) * x ^ 2) ((a - δ) * (2 * s)) s := by
          simpa using (hasDerivAt_pow 2 s).const_mul (a - δ)
        exact (hderiv s hs.1).fun_sub hsq
      rw [hfs.deriv]
      linarith [(hbound_s s hs).1]
    have hmono : StrictMonoOn f (Icc 0 r) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 r) hf_cont hf_deriv
    have hlt := hmono ⟨le_rfl, hrpos.le⟩ ⟨hrpos.le, le_rfl⟩ hrpos
    dsimp only [f] at hlt
    rw [h0] at hlt
    linarith
  have hhigh : Bdd r < (a + δ) * r ^ 2 := by
    set f : ℝ → ℝ := fun s ↦ (a + δ) * s ^ 2 - Bdd s
    have hf_cont : ContinuousOn f (Icc 0 r) :=
      ContinuousOn.sub (by fun_prop) hcont_Icc
    have hf_deriv : ∀ s ∈ interior (Icc 0 r), 0 < deriv f s := by
      intro s hs
      rw [interior_Icc] at hs
      have hfs : HasDerivAt f ((a + δ) * (2 * s) - Bdd' s) s := by
        have hsq : HasDerivAt (fun x : ℝ ↦ (a + δ) * x ^ 2) ((a + δ) * (2 * s)) s := by
          simpa using (hasDerivAt_pow 2 s).const_mul (a + δ)
        exact hsq.fun_sub (hderiv s hs.1)
      rw [hfs.deriv]
      linarith [(hbound_s s hs).2]
    have hmono : StrictMonoOn f (Icc 0 r) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 r) hf_cont hf_deriv
    have hlt := hmono ⟨le_rfl, hrpos.le⟩ ⟨hrpos.le, le_rfl⟩ hrpos
    dsimp only [f] at hlt
    rw [h0] at hlt
    linarith
  rw [Real.dist_eq, abs_lt]
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hrpos
  constructor
  · have := (lt_div_iff₀ hr2).mpr hlow
    dsimp only [a] at this
    linarith
  · have := (div_lt_iff₀ hr2).mpr hhigh
    dsimp only [a] at this
    linarith

/-! ### Inertial-range skewness relation -/

/-- The longitudinal velocity-increment skewness `S = B_{ddd} / B_{dd}^(3/2)`. -/
noncomputable def skewness (Bdd Bddd : ℝ) : ℝ := Bddd / Bdd ^ (3 / 2 : ℝ)

/-- **Inertial-range skewness relation (Note 3)**:
under the 2/3 law `B_{dd} = C (ε r)^(2/3)` and the exact 4/5 law `B_{ddd} = -(4/5) ε r`,
the skewness `S = B_{ddd} / B_{dd}^(3/2)` equals the universal constant `-(4/5) C^(-3/2)`,
independent of `r`, `ε`, and `ν`. -/
theorem inertial_skewness {C ε r Bdd Bddd : ℝ} (hC : 0 < C) (hε : 0 < ε) (hr : 0 < r)
    (h23 : Bdd = C * (ε * r) ^ (2 / 3 : ℝ)) (h45 : Bddd = -(4 / 5 : ℝ) * ε * r) :
    skewness Bdd Bddd = -(4 / 5 : ℝ) * C ^ (-(3 / 2 : ℝ)) := by
  unfold skewness
  rw [h23, h45, mul_rpow hC.le (by positivity), ← rpow_mul (by positivity)]
  norm_num
  rw [rpow_neg hC.le]
  have hεr : ε * r ≠ 0 := (mul_pos hε hr).ne'
  have hC32 : C ^ (3 / 2 : ℝ) ≠ 0 := (rpow_pos_of_pos hC _).ne'
  field_simp

/-- **Converse skewness deduction (Note 3)**:
given the exact 4/5 law `B_{ddd} = -(4/5) ε r` and a constant negative skewness
`S = B_{ddd} / B_{dd}^(3/2) < 0`, the 2/3 law holds with Kolmogorov constant
`C = (4 / (5 (-S)))^(2/3)`. -/
theorem two_thirds_from_four_fifths_and_skewness {ε r Bdd Bddd S : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hBdd : 0 < Bdd) (hS : S < 0)
    (h45 : Bddd = -(4 / 5 : ℝ) * ε * r) (hskew : skewness Bdd Bddd = S) :
    Bdd = (4 / (5 * (-S))) ^ (2 / 3 : ℝ) * (ε * r) ^ (2 / 3 : ℝ) := by
  unfold skewness at hskew
  have hB32 : Bdd ^ (3 / 2 : ℝ) = 4 / (5 * (-S)) * (ε * r) := by
    have hpos : 0 < Bdd ^ (3 / 2 : ℝ) := rpow_pos_of_pos hBdd _
    have hmul : Bddd = S * Bdd ^ (3 / 2 : ℝ) := (div_eq_iff hpos.ne').mp hskew
    rw [h45] at hmul
    have hS' : S ≠ 0 := hS.ne
    field_simp
    linarith
  have hnegS : 0 < -S := neg_pos.mpr hS
  have hraise := congrArg (fun x : ℝ ↦ x ^ (2 / 3 : ℝ)) hB32
  rw [← rpow_mul hBdd.le, mul_rpow (by positivity) (by positivity),
    show (3 / 2 : ℝ) * (2 / 3 : ℝ) = 1 by norm_num, rpow_one] at hraise
  exact hraise

end SovietLean.Kolmogorov1941Turbulence
