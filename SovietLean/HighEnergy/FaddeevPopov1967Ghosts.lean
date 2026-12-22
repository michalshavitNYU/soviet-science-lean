module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Linear
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
public import Mathlib.LinearAlgebra.ExteriorAlgebra.OfAlternating
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Pi

/-!
# Faddeev & Popov (1967), *Feynman diagrams for the Yang–Mills field*

Entry: `entries/high-energy/1967-faddeev-popov-yang-mills/`.

This module formalizes the mathematical core of L. D. Faddeev and V. N. Popov's foundational
1967 paper (*"Feynman diagrams for the Yang–Mills field"*, *Physics Letters B* **25** (1967),
no. 1, 29–30), which resolved the problem of covariant path-integral quantization of non-Abelian
gauge theories by factoring out the infinite gauge-group volume, introducing the
Faddeev–Popov determinant and anticommuting ghost fields, and laying the foundation for
BRST gauge quantization:

1. **Finite-Dimensional Faddeev–Popov Gauge-Fixing Identity & Gauge Independence (Eqs. (1)–(6))**:
   - **Faddeev–Popov unity identity** (`faddeev_popov_unity`, `faddeev_popov_unity_affine`,
     `faddeev_popov_unity_matrix`): for any bijective differentiable gauge slice `φ : ℝ^k → ℝ^k`
     with Fréchet derivative `φ'` and any normalized gauge-averaging weight `ρ` (`∫ y, ρ y = 1`),
     `∫ g, |(φ' g).det| * ρ (φ g) = 1`.
   - **Exact Gaussian `R_ξ` gauge weight** (`rxiWeight`, `integral_rxiWeight_eq_one`,
     `faddeev_popov_rxi_unity`): for every `ξ > 0`, the `k`-dimensional normalized Gaussian
     `(2 π ξ)^(-k/2) exp(-‖y‖² / (2 ξ))` integrates to `1` and satisfies the unity identity.
   - **Quotient reduction & gauge independence** (`faddeev_popov_quotient_reduction`,
     `faddeev_popov_gauge_independence`, `faddeev_popov_rxi_independence`,
     `faddeev_popov_observable_independence`, `faddeev_popov_volume_factorization`):
     the gauge-fixed partition function reduces identically to the physical quotient integral
     `∫ x, W x`, factoring out the redundant gauge-orbit volume, and physical expectation values
     `⟨O⟩` are strictly independent of both the gauge-fixing condition `F` and the `R_ξ` gauge
     parameter `ξ > 0`.

2. **Faddeev–Popov Ghost Determinant via Grassmann / Exterior Algebra (1967, p. 30)**:
   - **Fermionic ghost anticommutation & Pauli exclusion** (`ghost_sq_zero`,
     `ghost_antighost_anticommute`, `commute_ι_mul_ι`): Grassmann generators in
     `ExteriorAlgebra R M` anticommute and square to zero, while ghost–antighost bilinears are
     central (even).
   - **Exterior-algebra determinant law** (`alternatingMap_map_matrix_smul`,
     `wedge_linear_comb_eq_det`): the `n`-fold wedge product of linear combinations
     `∑_j A i j • ι (e j)` equals `(Matrix.det A) • ∏_i ι (e i)`.
   - **Exact Berezin–Grassmann ghost path integral** (`ghostAction_pow_eq_det`,
     `ghostAction_pow_eq_zero_of_gt`, `berezinIntegral_topForm`, `berezin_exp_ghost_det`):
     for the quadratic ghost–antighost action `Q_M = ∑ i j, M i j • (c̄_i ∧ c_j)` in
     `ExteriorAlgebra R (Fin n ⊕ Fin n → R)`, `Q_M ^ n = (n! * det M) • ∏_i (c̄_i ∧ c_i)` over any
     commutative ring `R`, `Q_M ^ k = 0` for `k > n`, and applying the Berezin integral functional
     `berezinIntegral ℝ n` to `exp(Q_M) = ∑_{k=0}^n (1/k!) Q_M^k` yields **literally `Matrix.det M`**.

3. **Non-Abelian Yang–Mills Gauge Algebra, Ghost Operator, & Exact BRST Nilpotency `s² = 0`**:
   - **Lie algebra & matter representations** (`LieAlgebraData`, `lieBracket_jacobi`, `LieRep`,
     `LieAlgebraData.adjointRep`).
   - **Ghost, matter, Yang–Mills gauge, antighost, and Nakanishi–Lautrup BRST nilpotency**:
     - `brst_nilpotent_ghost` (`s² c = 0` on alternating 3-cochains from the Jacobi identity),
     - `brst_ghostAlgebra_nilpotent` (`s² = 0` on the full Grassmann ghost algebra
       `ExteriorAlgebra ℝ (Fin d → ℝ)` across all ghost numbers `0, …, d`),
     - `brst_nilpotent_matter` (`s² φ = 0` from `[T_a, T_b] = ∑_c f a b c • T_c`),
     - `brst_nilpotent_gauge` (`s² A = 0` for `s A = ∂ c + [A, c]` from the derivation Leibniz
       rule and Jacobi identity),
     - `brst_nilpotent_antighost` (`s² c̄ = 0`) and `brst_nilpotent_aux` (`s² B = 0`).
   - **BRST-exact gauge fixing & Faddeev–Popov operator** (`faddeevPopovOp`,
     `brst_exact_gauge_fixing_invariant`, `brst_invariance_effective_action`,
     `brst_rxi_lorenz_expansion`): for any gauge-fixing fermion `Ψ`, `s (s Ψ) = 0`, establishing
     BRST invariance of `S_eff = S_YM + s Ψ` and recovering both the `R_ξ` gauge-fixing term and
     the Faddeev–Popov ghost term `-c̄ · M_FP(A) c` in Lorenz gauge.

| Topic | Lean | Status |
|---|---|---|
| Faddeev–Popov unity identity (general `C¹` / diff. slice) | `faddeev_popov_unity` | proved |
| Faddeev–Popov unity identity (affine / matrix slices) | `faddeev_popov_unity_affine`, `faddeev_popov_unity_matrix` | proved |
| Normalized Gaussian `R_ξ` gauge weight | `integral_rxiWeight_eq_one`, `faddeev_popov_rxi_unity` | proved |
| Quotient reduction & gauge independence | `faddeev_popov_quotient_reduction`, `faddeev_popov_gauge_independence` | proved |
| `R_ξ` parameter & observable independence | `faddeev_popov_rxi_independence`, `faddeev_popov_observable_independence` | proved |
| Gauge-orbit volume factorization | `faddeev_popov_volume_factorization` | proved |
| Ghost anticommutation & Pauli exclusion | `ghost_sq_zero`, `ghost_antighost_anticommute` | proved |
| Wedge product of linear forms equals determinant | `wedge_linear_comb_eq_det` | proved |
| Ghost action `n`-th power equals `n! det M` | `ghostAction_pow_eq_det` | proved |
| Berezin integral of `exp(c̄ M c)` equals `det M` | `berezin_exp_ghost_det` | proved |
| BRST nilpotency on ghosts (`s² c = 0`, all degrees) | `brst_nilpotent_ghost`, `brst_ghostAlgebra_nilpotent` | proved |
| BRST nilpotency on matter (`s² φ = 0`) | `brst_nilpotent_matter` | proved |
| BRST nilpotency on Yang–Mills connections (`s² A = 0`) | `brst_nilpotent_gauge` | proved |
| BRST nilpotency on antighost & auxiliary field | `brst_nilpotent_antighost`, `brst_nilpotent_aux` | proved |
| BRST-exact gauge fixing & `S_eff = S_YM + s Ψ` invariance | `brst_exact_gauge_fixing_invariant`, `brst_invariance_effective_action` | proved |
| Lorenz `R_ξ` BRST expansion recovers `M_FP(A) = ∂ D` | `brst_rxi_lorenz_expansion` | proved |
-/

@[expose] public section

namespace SovietLean.FaddeevPopov1967

open MeasureTheory BigOperators Matrix

/-! ### Part 1: Finite-Dimensional Faddeev–Popov Gauge-Fixing Identity & Gauge Independence -/

/-- **Faddeev–Popov Unity Identity (general differentiable gauge slice).**
For any bijective differentiable gauge-fixing map `φ : (Fin k → ℝ) → (Fin k → ℝ)` with Fréchet
derivative `φ' g` at every `g`, and any normalized gauge-averaging weight `ρ` with
`∫ y, ρ y = 1` (representing a smoothed Dirac delta or Gaussian `R_ξ` weight),
`∫ g, |(φ' g).det| * ρ (φ g) = 1`. -/
theorem faddeev_popov_unity {k : ℕ}
    {φ : (Fin k → ℝ) → (Fin k → ℝ)}
    {φ' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hφ' : ∀ g, HasFDerivAt φ (φ' g) g)
    (hφ : Function.Bijective φ)
    {ρ : (Fin k → ℝ) → ℝ} (hρ : ∫ y, ρ y = 1) :
    ∫ g, |(φ' g).det| * ρ (φ g) = 1 := by
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul (volume : Measure (Fin k → ℝ))
    MeasurableSet.univ (fun g _ => (hφ' g).hasFDerivWithinAt) hφ.injective.injOn ρ
  have himg : φ '' Set.univ = Set.univ := by
    rw [Set.image_univ]
    exact hφ.surjective.range_eq
  rw [himg, Measure.restrict_univ] at hcov
  simp only [smul_eq_mul] at hcov
  rw [← hcov, hρ]

/-- **Faddeev–Popov Unity Identity (affine continuous-linear-equivalence gauge slice).**
For `φ(g) = L g + b` with `L : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)` and `∫ y, ρ y = 1`,
`∫ g, |L.toContinuousLinearMap.det| * ρ (L g + b) = 1`. -/
theorem faddeev_popov_unity_affine {k : ℕ}
    (L : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ)) (b : Fin k → ℝ)
    {ρ : (Fin k → ℝ) → ℝ} (hρ : ∫ y, ρ y = 1) :
    ∫ g, |L.toContinuousLinearMap.det| * ρ (L g + b) = 1 := by
  refine faddeev_popov_unity
    (φ := fun g => L g + b)
    (φ' := fun _ => L.toContinuousLinearMap) ?_ ?_ hρ
  · intro g
    simpa using (L.toContinuousLinearMap.hasFDerivAt (x := g)).add (hasFDerivAt_const b g)
  · constructor
    · intro g₁ g₂ h
      exact L.injective (add_right_cancel h)
    · intro y
      exact ⟨L.symm (y - b), by simp⟩

/-- **Faddeev–Popov Unity Identity (invertible matrix gauge slice `g ↦ M *ᵥ g + b`).**
For any `M : Matrix (Fin k) (Fin k) ℝ` with `M.det ≠ 0` and any normalized weight `ρ`,
`∫ g, |M.det| * ρ (M *ᵥ g + b) = 1`. -/
theorem faddeev_popov_unity_matrix {k : ℕ}
    (M : Matrix (Fin k) (Fin k) ℝ) (hM : M.det ≠ 0) (b : Fin k → ℝ)
    {ρ : (Fin k → ℝ) → ℝ} (hρ : ∫ y, ρ y = 1) :
    ∫ g, |M.det| * ρ (M *ᵥ g + b) = 1 := by
  let eLin : (Fin k → ℝ) ≃ₗ[ℝ] (Fin k → ℝ) :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (by
        rw [← Matrix.toLin'_mul, Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM),
          Matrix.toLin'_one])
      (by
        rw [← Matrix.toLin'_mul, Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM),
          Matrix.toLin'_one])
  let L : (Fin k → ℝ) ≃L[ℝ] (Fin k → ℝ) := eLin.toContinuousLinearEquiv
  have hdet : L.toContinuousLinearMap.det = M.det := by
    change LinearMap.det (Matrix.toLin' M) = M.det
    exact LinearMap.det_toLin' M
  have hL : ∀ g, L g = M *ᵥ g := fun _ => rfl
  simpa [hdet, hL] using faddeev_popov_unity_affine L b hρ

/-- Normalized `k`-dimensional Gaussian `R_ξ` gauge-averaging weight:
`rxiWeight k ξ y = (2 π ξ)^(-k / 2) exp(- (∑_i y_i²) / (2 ξ))`. -/
noncomputable def rxiWeight (k : ℕ) (ξ : ℝ) (y : Fin k → ℝ) : ℝ :=
  (2 * Real.pi * ξ) ^ (-(k : ℝ) / 2) * Real.exp (-(∑ i : Fin k, (y i) ^ 2) / (2 * ξ))

/-- Product decomposition of the `k`-dimensional `R_ξ` Gaussian gauge weight into `k` independent
1D normalized Gaussians. -/
theorem rxiWeight_eq_prod (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) (y : Fin k → ℝ) :
    rxiWeight k ξ y =
      ∏ i : Fin k, (Real.sqrt (2 * Real.pi * ξ))⁻¹ * Real.exp (-((y i) ^ 2) / (2 * ξ)) := by
  have hpos : 0 < 2 * Real.pi * ξ := by positivity
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← Real.exp_sum]
  have h1 : ((Real.sqrt (2 * Real.pi * ξ))⁻¹) ^ k = (2 * Real.pi * ξ) ^ (-(k : ℝ) / 2) := by
    rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hpos.le,
      ← Real.rpow_neg hpos.le]
    congr 1
    ring
  have h2 : ∑ i : Fin k, -((y i) ^ 2) / (2 * ξ) = -(∑ i : Fin k, (y i) ^ 2) / (2 * ξ) := by
    rw [← Finset.sum_div, Finset.sum_neg_distrib]
  rw [rxiWeight, h1, h2]

/-- The `k`-dimensional Gaussian `R_ξ` gauge-averaging weight integrates to `1` for every `ξ > 0`. -/
theorem integral_rxiWeight_eq_one (k : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ y : Fin k → ℝ, rxiWeight k ξ y = 1 := by
  have hpos : 0 < 2 * Real.pi * ξ := by positivity
  simp_rw [rxiWeight_eq_prod k hξ]
  rw [MeasureTheory.integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin k => ℝ)
    (fun _ t => (Real.sqrt (2 * Real.pi * ξ))⁻¹ * Real.exp (-(t ^ 2) / (2 * ξ)))]
  have h1d :
      ∫ t : ℝ, (Real.sqrt (2 * Real.pi * ξ))⁻¹ * Real.exp (-(t ^ 2) / (2 * ξ)) = 1 := by
    rw [MeasureTheory.integral_const_mul]
    have hexp : ∀ t : ℝ, -(t ^ 2) / (2 * ξ) = -(1 / (2 * ξ)) * t ^ 2 := by
      intro t; ring
    simp_rw [hexp]
    rw [integral_gaussian (1 / (2 * ξ))]
    have hdiv : Real.pi / (1 / (2 * ξ)) = 2 * Real.pi * ξ := by
      field_simp
    rw [hdiv, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr hpos)]
  simp [h1d]

/-- **Faddeev–Popov Unity Identity in `R_ξ` gauge (`ξ > 0`).** -/
theorem faddeev_popov_rxi_unity {k : ℕ}
    {φ : (Fin k → ℝ) → (Fin k → ℝ)}
    {φ' : (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hφ' : ∀ g, HasFDerivAt φ (φ' g) g)
    (hφ : Function.Bijective φ)
    {ξ : ℝ} (hξ : 0 < ξ) :
    ∫ g, |(φ' g).det| * rxiWeight k ξ (φ g) = 1 :=
  faddeev_popov_unity hφ' hφ (integral_rxiWeight_eq_one k hξ)

/-- **Faddeev–Popov Quotient Reduction Theorem (1967, Eqs. (3)–(5)).**
For any gauge-invariant weight `W : (Fin m → ℝ) → ℝ`, any family of bijective differentiable
gauge-fixing slices `g ↦ F x g`, and any normalized gauge-averaging weight `ρ` (`∫ y, ρ y = 1`),
the gauge-fixed integral equals the physical quotient integral `∫ x, W x`. -/
theorem faddeev_popov_quotient_reduction {m k : ℕ}
    (W : (Fin m → ℝ) → ℝ)
    {F : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ)}
    {F' : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hF' : ∀ x g, HasFDerivAt (F x) (F' x g) g)
    (hF : ∀ x, Function.Bijective (F x))
    {ρ : (Fin k → ℝ) → ℝ} (hρ : ∫ y, ρ y = 1) :
    ∫ x, ∫ g, W x * |(F' x g).det| * ρ (F x g) = ∫ x, W x := by
  congr 1
  ext x
  have hmul : ∀ g, W x * |(F' x g).det| * ρ (F x g) = W x * (|(F' x g).det| * ρ (F x g)) :=
    fun g => mul_assoc _ _ _
  simp_rw [hmul]
  rw [MeasureTheory.integral_const_mul, faddeev_popov_unity (hF' x) (hF x) hρ, mul_one]

/-- **Faddeev–Popov Gauge Independence Theorem (1967, Eq. (6)).**
The gauge-fixed partition function is strictly independent of both the gauge-fixing slice
`F₁, F₂` and the normalized gauge-averaging weight `ρ₁, ρ₂`. -/
theorem faddeev_popov_gauge_independence {m k : ℕ}
    (W : (Fin m → ℝ) → ℝ)
    {F₁ F₂ : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ)}
    {F₁' F₂' : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hF₁' : ∀ x g, HasFDerivAt (F₁ x) (F₁' x g) g) (hF₁ : ∀ x, Function.Bijective (F₁ x))
    (hF₂' : ∀ x g, HasFDerivAt (F₂ x) (F₂' x g) g) (hF₂ : ∀ x, Function.Bijective (F₂ x))
    {ρ₁ ρ₂ : (Fin k → ℝ) → ℝ} (hρ₁ : ∫ y, ρ₁ y = 1) (hρ₂ : ∫ y, ρ₂ y = 1) :
    ∫ x, ∫ g, W x * |(F₁' x g).det| * ρ₁ (F₁ x g) =
      ∫ x, ∫ g, W x * |(F₂' x g).det| * ρ₂ (F₂ x g) := by
  rw [faddeev_popov_quotient_reduction W hF₁' hF₁ hρ₁,
    faddeev_popov_quotient_reduction W hF₂' hF₂ hρ₂]

/-- **`R_ξ`-Gauge Parameter Independence Theorem.**
The gauge-fixed partition function is strictly independent of the continuous `R_ξ` gauge parameter
`ξ > 0` as well as the gauge-fixing slice `F`. -/
theorem faddeev_popov_rxi_independence {m k : ℕ}
    (W : (Fin m → ℝ) → ℝ)
    {F₁ F₂ : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ)}
    {F₁' F₂' : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hF₁' : ∀ x g, HasFDerivAt (F₁ x) (F₁' x g) g) (hF₁ : ∀ x, Function.Bijective (F₁ x))
    (hF₂' : ∀ x g, HasFDerivAt (F₂ x) (F₂' x g) g) (hF₂ : ∀ x, Function.Bijective (F₂ x))
    {ξ₁ ξ₂ : ℝ} (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) :
    ∫ x, ∫ g, W x * |(F₁' x g).det| * rxiWeight k ξ₁ (F₁ x g) =
      ∫ x, ∫ g, W x * |(F₂' x g).det| * rxiWeight k ξ₂ (F₂ x g) :=
  faddeev_popov_gauge_independence W hF₁' hF₁ hF₂' hF₂
    (integral_rxiWeight_eq_one k hξ₁) (integral_rxiWeight_eq_one k hξ₂)

/-- **Gauge Independence of Physical Expectation Values.**
For any gauge-invariant observable `O` and action weight `W`, the normalized expectation value
`⟨O⟩` in any gauge `(F, ρ)` equals `(∫ x, O x * W x) / (∫ x, W x)` and is strictly independent
of both the gauge slice and the gauge-averaging weight. -/
theorem faddeev_popov_observable_independence {m k : ℕ}
    (O W : (Fin m → ℝ) → ℝ)
    {F₁ F₂ : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ)}
    {F₁' F₂' : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hF₁' : ∀ x g, HasFDerivAt (F₁ x) (F₁' x g) g) (hF₁ : ∀ x, Function.Bijective (F₁ x))
    (hF₂' : ∀ x g, HasFDerivAt (F₂ x) (F₂' x g) g) (hF₂ : ∀ x, Function.Bijective (F₂ x))
    {ρ₁ ρ₂ : (Fin k → ℝ) → ℝ} (hρ₁ : ∫ y, ρ₁ y = 1) (hρ₂ : ∫ y, ρ₂ y = 1) :
    (∫ x, ∫ g, (O x * W x) * |(F₁' x g).det| * ρ₁ (F₁ x g)) /
        (∫ x, ∫ g, W x * |(F₁' x g).det| * ρ₁ (F₁ x g)) =
      (∫ x, ∫ g, (O x * W x) * |(F₂' x g).det| * ρ₂ (F₂ x g)) /
        (∫ x, ∫ g, W x * |(F₂' x g).det| * ρ₂ (F₂ x g)) := by
  rw [faddeev_popov_quotient_reduction (fun x => O x * W x) hF₁' hF₁ hρ₁,
    faddeev_popov_quotient_reduction W hF₁' hF₁ hρ₁,
    faddeev_popov_quotient_reduction (fun x => O x * W x) hF₂' hF₂ hρ₂,
    faddeev_popov_quotient_reduction W hF₂' hF₂ hρ₂]

/-- **Gauge-Orbit Volume Factorization.**
On a finite-volume gauge domain `G` (`volume G < ∞`, `volume G ≠ 0`), dividing the naive unfixed
integral `∫ x, ∫ g in G, W x` by the gauge-orbit volume `V_G = ∫ g in G, (1 : ℝ)` recovers the
exact Faddeev–Popov gauge-fixed integral. -/
theorem faddeev_popov_volume_factorization {m k : ℕ}
    (W : (Fin m → ℝ) → ℝ)
    {G : Set (Fin k → ℝ)} (hG_ne : volume G ≠ 0) (hG_top : volume G ≠ ⊤)
    {F : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ)}
    {F' : (Fin m → ℝ) → (Fin k → ℝ) → (Fin k → ℝ) →L[ℝ] (Fin k → ℝ)}
    (hF' : ∀ x g, HasFDerivAt (F x) (F' x g) g)
    (hF : ∀ x, Function.Bijective (F x))
    {ρ : (Fin k → ℝ) → ℝ} (hρ : ∫ y, ρ y = 1) :
    (∫ x, ∫ _g in G, W x) / (∫ _g in G, (1 : ℝ)) =
      ∫ x, ∫ g, W x * |(F' x g).det| * ρ (F x g) := by
  rw [faddeev_popov_quotient_reduction W hF' hF hρ]
  have hVG_ne : (volume.real G) ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hG_ne, hG_top⟩
  simp only [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  rw [MeasureTheory.integral_const_mul, mul_div_cancel_left₀ _ hVG_ne]

/-! ### Part 2: Faddeev–Popov Ghost Determinant via Grassmann / Exterior Algebra -/

section GrassmannDeterminant

variable {R : Type*} [CommRing R]

/-- **Pauli exclusion / nilpotency of Grassmann ghost generators**: `c ∧ c = 0`. -/
theorem ghost_sq_zero {M : Type*} [AddCommGroup M] [Module R M] (u : M) :
    ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R u = 0 :=
  ExteriorAlgebra.ι_sq_zero u

/-- **Fermionic anticommutation of Faddeev–Popov ghost/antighost generators**:
`ι u * ι v = -(ι v * ι u)` in `ExteriorAlgebra R M`. -/
theorem ghost_antighost_anticommute {M : Type*} [AddCommGroup M] [Module R M] (u v : M) :
    ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v =
      -(ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R u) := by
  have h := ExteriorAlgebra.ι_sq_zero (R := R) (u + v)
  rw [map_add, mul_add, add_mul, add_mul, ExteriorAlgebra.ι_sq_zero,
    ExteriorAlgebra.ι_sq_zero, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Every degree-2 Grassmann bilinear `ι u * ι v` is central in `ExteriorAlgebra R M`. -/
theorem commute_ι_mul_ι {M : Type*} [AddCommGroup M] [Module R M] (u v : M)
    (x : ExteriorAlgebra R M) :
    Commute (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    exact (Algebra.commutes r _).symm
  | add x y hx hy =>
    exact hx.add_right hy
  | ι_mul y w hy =>
    have hw : Commute (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) (ExteriorAlgebra.ι R w) := by
      change ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w =
        ExteriorAlgebra.ι R w * (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v)
      calc
        ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w
            = ExteriorAlgebra.ι R u * (ExteriorAlgebra.ι R v * ExteriorAlgebra.ι R w) :=
              mul_assoc _ _ _
        _ = ExteriorAlgebra.ι R u * (-(ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R v)) := by
              rw [ghost_antighost_anticommute v w]
        _ = -(ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R v) := by
              rw [mul_neg, mul_assoc]
        _ = -(-(ExteriorAlgebra.ι R w * ExteriorAlgebra.ι R u) * ExteriorAlgebra.ι R v) := by
              rw [ghost_antighost_anticommute u w]
        _ = ExteriorAlgebra.ι R w * (ExteriorAlgebra.ι R u * ExteriorAlgebra.ι R v) := by
              rw [neg_mul, neg_neg, mul_assoc]
    exact hw.mul_right hy

/-- General alternating-map determinant identity: applying any alternating `n`-form `f` to
`i ↦ ∑ j, A i j • v j` multiplies `f v` by `A.det`. -/
theorem alternatingMap_map_matrix_smul {M N : Type*} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] {n : ℕ}
    (f : M [⋀^Fin n]→ₗ[R] N) (A : Matrix (Fin n) (Fin n) R) (v : Fin n → M) :
    f (fun i => ∑ j : Fin n, A i j • v j) = A.det • f v := by
  change f.toMultilinearMap (fun i => ∑ j ∈ (Finset.univ : Finset (Fin n)), A i j • v j) = _
  rw [MultilinearMap.map_sum_finset]
  simp only [MultilinearMap.map_smul_univ]
  change (∑ σ : Fin n → Fin n, (∏ i, A i (σ i)) • f (v ∘ σ)) = A.det • f v
  have hsplit :
      (∑ σ : Fin n → Fin n, (∏ i, A i (σ i)) • f (v ∘ σ)) =
        ∑ σ ∈ Finset.univ.filter Function.Injective, (∏ i, A i (σ i)) • f (v ∘ σ) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hσ : Function.Injective σ
    · simp [hσ]
    · simp only [hσ, ↓reduceIte]
      have h0 : f (v ∘ σ) = 0 := by
        obtain ⟨i, j, hij, hne⟩ : ∃ i j, σ i = σ j ∧ i ≠ j := by
          by_contra h
          push Not at h
          exact hσ fun i j hij => h i j hij
        exact f.map_eq_zero_of_eq (v ∘ σ) (congrArg v hij) hne
      rw [h0, smul_zero]
  rw [hsplit]
  have hbij :
      (∑ σ ∈ Finset.univ.filter Function.Injective, (∏ i, A i (σ i)) • f (v ∘ σ)) =
        ∑ π : Equiv.Perm (Fin n),
          ((Equiv.Perm.sign π : ℤ) • (∏ i, A i (π i))) • f v := by
    refine Finset.sum_bij (fun (π : Equiv.Perm (Fin n)) _ => (π : Fin n → Fin n))
      (fun π _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective⟩)
      (fun π₁ _ π₂ _ h => Equiv.ext (congrFun h))
      (fun σ hσ => by
        have hinj : Function.Injective σ := (Finset.mem_filter.mp hσ).2
        let π : Equiv.Perm (Fin n) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hinj)
        exact ⟨π, Finset.mem_univ _, rfl⟩)
      (fun π _ => by
        rw [f.map_perm v π, Units.smul_def, smul_assoc, smul_comm])
    |>.symm
  rw [hbij, ← Finset.sum_smul]
  congr 1
  rw [← Matrix.det_transpose, Matrix.det_apply']
  refine Finset.sum_congr rfl fun π _ => ?_
  simp [Matrix.transpose_apply]

/-- **Exterior-Algebra Wedge Determinant Theorem.**
In `ExteriorAlgebra R M`, the `n`-fold wedge product of `i ↦ ∑_j A i j • ι (e j)` equals
`A.det • ∏_i ι (e i)`. -/
theorem wedge_linear_comb_eq_det {M : Type*} [AddCommGroup M] [Module R M] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (e : Fin n → M) :
    (List.ofFn fun i : Fin n => ∑ j : Fin n, A i j • ExteriorAlgebra.ι R (e j)).prod =
      A.det • (List.ofFn fun i : Fin n => ExteriorAlgebra.ι R (e i)).prod := by
  have h := alternatingMap_map_matrix_smul (ExteriorAlgebra.ιMulti R n (M := M)) A e
  simpa [ExteriorAlgebra.ιMulti_apply, map_sum, map_smul] using h

/-- The `2n`-generator Grassmann algebra of Faddeev–Popov antighosts `c̄_1, …, c̄_n` and
ghosts `c_1, …, c_n`. -/
abbrev GhostAlgebra (R : Type*) [CommRing R] (n : ℕ) :=
  ExteriorAlgebra R (Fin n ⊕ Fin n → R)

/-- Antighost Grassmann generator `c̄_i` (`i : Fin n`). -/
noncomputable def cBar (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : GhostAlgebra R n :=
  ExteriorAlgebra.ι R (Pi.single (Sum.inl i) (1 : R))

/-- Ghost Grassmann generator `c_i` (`i : Fin n`). -/
noncomputable def cGhost (R : Type*) [CommRing R] {n : ℕ} (i : Fin n) : GhostAlgebra R n :=
  ExteriorAlgebra.ι R (Pi.single (Sum.inr i) (1 : R))

/-- Quadratic Faddeev–Popov ghost–antighost action `Q_M = ∑_{i,j} M_{ij} c̄_i c_j`. -/
noncomputable def ghostAction {n : ℕ} (M : Matrix (Fin n) (Fin n) R) : GhostAlgebra R n :=
  ∑ i : Fin n, ∑ j : Fin n, M i j • (cBar R i * cGhost R j)

/-- Top Grassmann volume form `∏_{i=0}^{n-1} (c̄_i c_i)` in `GhostAlgebra R n`. -/
noncomputable def ghostTopForm (R : Type*) [CommRing R] (n : ℕ) : GhostAlgebra R n :=
  (List.ofFn fun i : Fin n => cBar R i * cGhost R i).prod

private lemma commute_list_map_sum {A : Type*} [Ring A] {ι : Type*}
    (a : ι → A) (hcomm : ∀ i j, Commute (a i) (a j)) (x : ι) :
    ∀ l : List ι, Commute (a x) (l.map a).sum
  | [] => by simp [Commute.zero_right]
  | y :: ys => by
      simp only [List.map_cons, List.sum_cons]
      exact (hcomm x y).add_right (commute_list_map_sum a hcomm x ys)

private lemma commute_list_map_prod {A : Type*} [Ring A] {ι : Type*}
    (a : ι → A) (hcomm : ∀ i j, Commute (a i) (a j)) (x : ι) :
    ∀ l : List ι, Commute (l.map a).prod (a x)
  | [] => by simp [Commute.one_left]
  | y :: ys => by
      simp only [List.map_cons, List.prod_cons]
      exact (hcomm y x).mul_left (commute_list_map_prod a hcomm x ys)

private lemma list_map_prod_mul_mem_eq_zero {A : Type*} [Ring A] {ι : Type*}
    (a : ι → A) (hcomm : ∀ i j, Commute (a i) (a j)) (hsq : ∀ i, a i * a i = 0) :
    ∀ {l : List ι} {y : ι}, y ∈ l → (l.map a).prod * a y = 0
  | [], _, hy => by simp at hy
  | z :: zs, y, hy => by
      simp only [List.mem_cons] at hy
      simp only [List.map_cons, List.prod_cons]
      rcases hy with rfl | hy'
      · rw [mul_assoc, (commute_list_map_prod a hcomm y zs).eq, ← mul_assoc, hsq y, zero_mul]
      · rw [mul_assoc, list_map_prod_mul_mem_eq_zero a hcomm hsq hy', mul_zero]

private lemma list_map_prod_mul_sum_eq_zero {A : Type*} [Ring A] {ι : Type*}
    (a : ι → A) (hcomm : ∀ i j, Commute (a i) (a j)) (hsq : ∀ i, a i * a i = 0)
    (l : List ι) :
    ∀ sub : List ι, (∀ y ∈ sub, y ∈ l) → (l.map a).prod * (sub.map a).sum = 0
  | [], _ => by simp
  | y :: ys, hsub => by
      simp only [List.map_cons, List.sum_cons, mul_add]
      rw [list_map_prod_mul_mem_eq_zero a hcomm hsq (hsub y (by simp)),
        list_map_prod_mul_sum_eq_zero a hcomm hsq l ys (fun z hz => hsub z (by simp [hz])),
        add_zero]

private lemma sum_pow_card_of_commute_sq_zero {A : Type*} [Ring A] {ι : Type*}
    (a : ι → A) (hcomm : ∀ i j, Commute (a i) (a j)) (hsq : ∀ i, a i * a i = 0) :
    ∀ (l : List ι), l.Nodup →
      ((l.map a).sum ^ l.length = (l.length.factorial : A) * (l.map a).prod) ∧
      ((l.map a).sum ^ (l.length + 1) = 0) := by
  intro l
  induction l with
  | nil =>
    intro _
    simp
  | cons x xs ih =>
    intro hnodup
    rw [List.nodup_cons] at hnodup
    obtain ⟨_, hxs_nodup⟩ := hnodup
    obtain ⟨ih_pow, ih_zero⟩ := ih hxs_nodup
    set S : A := (xs.map a).sum
    set m : ℕ := xs.length
    have hcomm_xS : Commute (a x) S := commute_list_map_sum a hcomm x xs
    have hpow_ge2 : ∀ k : ℕ, 2 ≤ k → a x ^ k = 0 := by
      intro k hk
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, pow_two, hsq x, zero_mul]
    have hmain : (a x + S) ^ (m + 1) = ((m + 1).factorial : A) * (a x * (xs.map a).prod) := by
      rw [hcomm_xS.add_pow]
      have hterm : ∀ k ∈ Finset.range (m + 2),
          a x ^ k * S ^ (m + 1 - k) * ((m + 1).choose k : A) =
            if k = 1 then a x * S ^ m * ((m + 1 : ℕ) : A) else 0 := by
        intro k _
        rcases k with _ | _ | k'
        · simp [ih_zero]
        · simp
        · simp [hpow_ge2 (k' + 2) (by omega)]
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_ite_eq', Finset.mem_range, show 1 < m + 2 by omega, ↓reduceIte]
      rw [ih_pow]
      have hnat_comm : Commute ((m + 1 : ℕ) : A) (a x * ((m.factorial : A) * (xs.map a).prod)) :=
        Nat.cast_commute (m + 1) _
      rw [← hnat_comm.eq]
      calc
        ((m + 1 : ℕ) : A) * (a x * ((m.factorial : A) * (xs.map a).prod))
            = ((m + 1 : ℕ) : A) * ((m.factorial : A) * (a x * (xs.map a).prod)) := by
              rw [← mul_assoc (a x), ← (Nat.cast_commute m.factorial (a x)).eq, mul_assoc]
        _ = (((m + 1) * m.factorial : ℕ) : A) * (a x * (xs.map a).prod) := by
              rw [Nat.cast_mul, mul_assoc]
        _ = ((m + 1).factorial : A) * (a x * (xs.map a).prod) := by
              rw [Nat.factorial_succ]
    have hnext : (a x + S) ^ (m + 2) = 0 := by
      rw [pow_succ, hmain]
      have hzero_prod : (a x * (xs.map a).prod) * (a x + S) = 0 := by
        have hcons : ((x :: xs).map a).prod * ((x :: xs).map a).sum = 0 :=
          list_map_prod_mul_sum_eq_zero a hcomm hsq (x :: xs) (x :: xs) (fun _ h => h)
        simpa [S] using hcons
      rw [mul_assoc, hzero_prod, mul_zero]
    exact ⟨by simpa [S, m] using hmain, by simpa [S, m] using hnext⟩

private lemma prod_pairs_eq_sign_mul_prods {M : Type*} [AddCommGroup M] [Module R M] :
    ∀ (k : ℕ) (u v : Fin k → M),
      (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i)).prod =
        ((-1 : R) ^ (k * (k - 1) / 2)) •
          ((List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (u i)).prod *
            (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (v i)).prod) := by
  intro k
  induction k with
  | zero =>
    intro u v
    simp
  | succ k ih =>
    intro u v
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons,
      List.ofFn_succ, List.prod_cons]
    rw [ih (fun i => u i.succ) (fun i => v i.succ)]
    -- Move `ι (v 0)` past the `k` factors `∏_{i : Fin k} ι (u i.succ)`
    have hmove : ∀ (m : ℕ) (w : M) (f : Fin m → M),
        ExteriorAlgebra.ι R w * (List.ofFn fun i : Fin m => ExteriorAlgebra.ι R (f i)).prod =
          ((-1 : R) ^ m) •
            ((List.ofFn fun i : Fin m => ExteriorAlgebra.ι R (f i)).prod *
              ExteriorAlgebra.ι R w) := by
      intro m
      induction m with
      | zero =>
        intro w f
        simp
      | succ m ihm =>
        intro w f
        rw [List.ofFn_succ, List.prod_cons, ← mul_assoc, ghost_antighost_anticommute w (f 0),
          neg_mul, mul_assoc, ihm w (fun i => f i.succ), mul_smul_comm, ← neg_smul,
          ← neg_one_mul, ← pow_succ', mul_assoc]
    have harith : k + k * (k - 1) / 2 = (k + 1) * k / 2 := by
      have h2 : (k + 1) * k = 2 * k + k * (k - 1) := by
        cases k with
        | zero => simp
        | succ m => simp only [Nat.add_sub_cancel]; ring
      rw [h2, Nat.mul_add_div (by omega)]
    calc
      ExteriorAlgebra.ι R (u 0) * ExteriorAlgebra.ι R (v 0) *
          ((-1 : R) ^ (k * (k - 1) / 2) •
            ((List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (u i.succ)).prod *
              (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (v i.succ)).prod))
          = (-1 : R) ^ (k * (k - 1) / 2) •
              (ExteriorAlgebra.ι R (u 0) *
                ((ExteriorAlgebra.ι R (v 0) *
                  (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (u i.succ)).prod) *
                  (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (v i.succ)).prod)) := by
            rw [mul_smul_comm]
            congr 1
            simp only [mul_assoc]
      _ = (-1 : R) ^ (k * (k - 1) / 2) •
              ((-1 : R) ^ k •
                (ExteriorAlgebra.ι R (u 0) *
                  (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (u i.succ)).prod *
                  (ExteriorAlgebra.ι R (v 0) *
                    (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (v i.succ)).prod))) := by
            rw [hmove k (v 0) (fun i => u i.succ)]
            simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
      _ = (-1 : R) ^ ((k + 1) * k / 2) •
              (ExteriorAlgebra.ι R (u 0) *
                (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (u i.succ)).prod *
                (ExteriorAlgebra.ι R (v 0) *
                  (List.ofFn fun i : Fin k => ExteriorAlgebra.ι R (v i.succ)).prod)) := by
            rw [smul_smul, ← pow_add, add_comm (k * (k - 1) / 2) k, harith]

/-- **Faddeev–Popov Grassmann Power Determinant Identity (over any commutative ring `R`).**
For the quadratic ghost–antighost action `Q_M = ∑ i j, M i j • (c̄_i c_j)` in
`ExteriorAlgebra R (Fin n ⊕ Fin n → R)`:
`Q_M ^ n = ((n! : R) * M.det) • ∏_i (c̄_i c_i)`. -/
theorem ghostAction_pow_eq_det {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ghostAction M ^ n = ((n.factorial : R) * M.det) • ghostTopForm R n := by
  let u : Fin n → (Fin n ⊕ Fin n → R) := fun i => Pi.single (Sum.inl i) (1 : R)
  let v : Fin n → (Fin n ⊕ Fin n → R) := fun i => ∑ j : Fin n, M i j • Pi.single (Sum.inr j) (1 : R)
  let a : Fin n → GhostAlgebra R n := fun i => ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i)
  have hQ : ghostAction M = ((List.finRange n).map a).sum := by
    have hsum : ghostAction M = ∑ i : Fin n, a i := by
      unfold ghostAction
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, u, v, cBar, cGhost, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    rw [hsum, ← Fin.sum_univ_def]
  have hcomm : ∀ i j, Commute (a i) (a j) := fun i j => commute_ι_mul_ι (u i) (v i) (a j)
  have hsq : ∀ i, a i * a i = 0 := by
    intro i
    change ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i) *
      (ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i)) = 0
    calc
      ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i) *
          (ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i))
          = ExteriorAlgebra.ι R (u i) * (ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ι R (u i)) *
              ExteriorAlgebra.ι R (v i) := by simp only [mul_assoc]
      _ = ExteriorAlgebra.ι R (u i) * (-(ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i))) *
              ExteriorAlgebra.ι R (v i) := by rw [ghost_antighost_anticommute (v i) (u i)]
      _ = -(ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (u i) *
              ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ι R (v i)) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, neg_zero]
  have hpow := (sum_pow_card_of_commute_sq_zero a hcomm hsq (List.finRange n)
    (List.nodup_finRange n)).1
  rw [List.length_finRange] at hpow
  rw [hQ, hpow]
  have hlist : (List.finRange n).map a = List.ofFn a := (List.ofFn_eq_map).symm
  rw [hlist]
  have hprod : (List.ofFn a).prod = M.det • ghostTopForm R n := by
    have h1 := prod_pairs_eq_sign_mul_prods (R := R) n u v
    have h2 := prod_pairs_eq_sign_mul_prods (R := R) n u
      (fun j => (Pi.single (Sum.inr j) (1 : R) : Fin n ⊕ Fin n → R))
    have hwedge : (List.ofFn fun i : Fin n => ExteriorAlgebra.ι R (v i)).prod =
        M.det • (List.ofFn fun i : Fin n =>
          ExteriorAlgebra.ι R (Pi.single (Sum.inr i) (1 : R) : Fin n ⊕ Fin n → R)).prod := by
      have hw := wedge_linear_comb_eq_det (R := R) M
        (fun j => (Pi.single (Sum.inr j) (1 : R) : Fin n ⊕ Fin n → R))
      simpa [v, map_sum, map_smul] using hw
    change (List.ofFn fun i : Fin n => ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i)).prod =
      M.det • (List.ofFn fun i : Fin n =>
        ExteriorAlgebra.ι R (u i) *
          ExteriorAlgebra.ι R (Pi.single (Sum.inr i) (1 : R) : Fin n ⊕ Fin n → R)).prod
    rw [h1, hwedge, mul_smul_comm, smul_comm, ← h2]
  rw [hprod, ← nsmul_eq_mul, ← smul_assoc, nsmul_eq_mul]

/-- **Exact nilpotency of the ghost action above top degree**: `Q_M ^ k = 0` for all `k > n`,
so the Grassmann exponential `exp(Q_M)` terminates identically at order `n`. -/
theorem ghostAction_pow_eq_zero_of_gt {n k : ℕ} (M : Matrix (Fin n) (Fin n) R) (hk : n < k) :
    ghostAction M ^ k = 0 := by
  let u : Fin n → (Fin n ⊕ Fin n → R) := fun i => Pi.single (Sum.inl i) (1 : R)
  let v : Fin n → (Fin n ⊕ Fin n → R) := fun i => ∑ j : Fin n, M i j • Pi.single (Sum.inr j) (1 : R)
  let a : Fin n → GhostAlgebra R n := fun i => ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i)
  have hQ : ghostAction M = ((List.finRange n).map a).sum := by
    have hsum : ghostAction M = ∑ i : Fin n, a i := by
      unfold ghostAction
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, u, v, cBar, cGhost, map_sum, map_smul, Finset.mul_sum, mul_smul_comm]
    rw [hsum, ← Fin.sum_univ_def]
  have hcomm : ∀ i j, Commute (a i) (a j) := fun i j => commute_ι_mul_ι (u i) (v i) (a j)
  have hsq : ∀ i, a i * a i = 0 := by
    intro i
    change ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i) *
      (ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i)) = 0
    calc
      ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i) *
          (ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i))
          = ExteriorAlgebra.ι R (u i) * (ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ι R (u i)) *
              ExteriorAlgebra.ι R (v i) := by simp only [mul_assoc]
      _ = ExteriorAlgebra.ι R (u i) * (-(ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (v i))) *
              ExteriorAlgebra.ι R (v i) := by rw [ghost_antighost_anticommute (v i) (u i)]
      _ = -(ExteriorAlgebra.ι R (u i) * ExteriorAlgebra.ι R (u i) *
              ExteriorAlgebra.ι R (v i) * ExteriorAlgebra.ι R (v i)) := by
            simp only [mul_neg, neg_mul, mul_assoc]
      _ = 0 := by rw [ExteriorAlgebra.ι_sq_zero, zero_mul, zero_mul, neg_zero]
  have hzero := (sum_pow_card_of_commute_sq_zero a hcomm hsq (List.finRange n)
    (List.nodup_finRange n)).2
  rw [List.length_finRange] at hzero
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [hQ, pow_add, hzero, zero_mul]

/-- Equivalence `Fin (2 * n) ≃ Fin n ⊕ Fin n` interleaving antighosts at even indices `2i` and
ghosts at odd indices `2i + 1`. -/
def interleaveEquiv (n : ℕ) : Fin (2 * n) ≃ Fin n ⊕ Fin n where
  toFun k :=
    if h : k.val % 2 = 0 then Sum.inl ⟨k.val / 2, by omega⟩
    else Sum.inr ⟨k.val / 2, by omega⟩
  invFun s :=
    match s with
    | Sum.inl i => ⟨2 * i.val, by omega⟩
    | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  left_inv k := by
    ext
    dsimp only
    split_ifs with h
    · dsimp only; omega
    · dsimp only; omega
  right_inv s := by
    cases s with
    | inl i =>
      have h : (2 * i.val) % 2 = 0 := by omega
      simp [h]
    | inr i =>
      have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega

/-- Interleaved Grassmann basis `(c̄_0, c_0, c̄_1, c_1, …, c̄_{n-1}, c_{n-1})` of
`Fin n ⊕ Fin n → R`. -/
noncomputable def interleavedBasis (R : Type*) [CommRing R] (n : ℕ) :
    Module.Basis (Fin (2 * n)) R (Fin n ⊕ Fin n → R) :=
  (Pi.basisFun R (Fin n ⊕ Fin n)).reindex (interleaveEquiv n).symm

/-- **Berezin Integral Functional** on the `2n`-generator Grassmann algebra `GhostAlgebra R n`,
constructed rigorously via `ExteriorAlgebra.liftAlternating`: it vanishes on all degrees `d ≠ 2n`
and extracts the coefficient of the top volume form `∏_i (c̄_i c_i)` in degree `2n`. -/
noncomputable def berezinIntegral (R : Type*) [CommRing R] (n : ℕ) :
    GhostAlgebra R n →ₗ[R] R :=
  ExteriorAlgebra.liftAlternating (R := R) fun d =>
    if h : d = 2 * n then
      (interleavedBasis R n).det.domDomCongr (finCongr h.symm)
    else 0

private lemma ghostTopForm_eq_ιMulti_interleavedBasis (R : Type*) [CommRing R] (n : ℕ) :
    ghostTopForm R n = ExteriorAlgebra.ιMulti R (2 * n) (interleavedBasis R n) := by
  unfold ghostTopForm
  rw [ExteriorAlgebra.ιMulti_apply]
  have hlen : ∀ (m : ℕ) (f : Fin m → GhostAlgebra R n) (g : Fin (2 * m) → GhostAlgebra R n),
      (∀ i : Fin m, f i = g ⟨2 * i.val, by omega⟩ * g ⟨2 * i.val + 1, by omega⟩) →
      (List.ofFn f).prod = (List.ofFn g).prod := by
    intro m
    induction m with
    | zero =>
      intro f g _
      simp
    | succ m ihm =>
      intro f g hfg
      rw [List.ofFn_succ, List.prod_cons]
      have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hg_split :
          (List.ofFn g).prod =
            g ⟨0, by omega⟩ * g ⟨1, by omega⟩ *
              (List.ofFn fun j : Fin (2 * m) => g ⟨j.val + 2, by omega⟩).prod := by
        have hcast : (List.ofFn g).prod =
            (List.ofFn fun j : Fin (2 * m + 2) => g ⟨j.val, by omega⟩).prod := by
          have : (List.ofFn g) = List.ofFn (fun j : Fin (2 * m + 2) => g ⟨j.val, by omega⟩) := by
            apply List.ext_getElem
            · simp
            · intro i hi1 hi2
              simp
          rw [this]
        rw [hcast, List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons, mul_assoc]
        rfl
      rw [hg_split]
      have h0 := hfg 0
      simp only [Fin.val_zero, mul_zero, zero_add] at h0
      rw [h0]
      congr 1
      apply ihm (fun i => f i.succ) (fun j => g ⟨j.val + 2, by omega⟩)
      intro i
      have hi := hfg i.succ
      simpa [Fin.val_succ, Nat.mul_add, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
  apply hlen n (fun i => cBar R i * cGhost R i)
    (fun j => ExteriorAlgebra.ι R (interleavedBasis R n j))
  intro i
  have h1 : interleavedBasis R n ⟨2 * i.val, by omega⟩ = Pi.single (Sum.inl i) (1 : R) := by
    simp [interleavedBasis, interleaveEquiv, Pi.basisFun_apply]
  have h2 : interleavedBasis R n ⟨2 * i.val + 1, by omega⟩ = Pi.single (Sum.inr i) (1 : R) := by
    have hdiv : (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin n) = i := by ext; dsimp; omega
    simp [interleavedBasis, interleaveEquiv, Pi.basisFun_apply, hdiv]
  rw [h1, h2]
  rfl

/-- The Berezin integral of the top Grassmann volume form `∏_i (c̄_i c_i)` is `1`. -/
theorem berezinIntegral_topForm (R : Type*) [CommRing R] (n : ℕ) :
    berezinIntegral R n (ghostTopForm R n) = 1 := by
  rw [ghostTopForm_eq_ιMulti_interleavedBasis, berezinIntegral,
    ExteriorAlgebra.liftAlternating_apply_ιMulti]
  simp [Module.Basis.det_self]

private lemma mem_span_ιMulti_mul {M : Type*} [AddCommGroup M] [Module R M] {a b : ℕ}
    {x y : ExteriorAlgebra R M}
    (hx : x ∈ Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R a (M := M))))
    (hy : y ∈ Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R b (M := M)))) :
    x * y ∈ Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R (a + b) (M := M))) := by
  refine Submodule.span_induction₂
    (p := fun u v _ _ =>
      u * v ∈ Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R (a + b) (M := M))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ hx hy
  · rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    rw [ExteriorAlgebra.ιMulti_mul_ιMulti]
    exact Submodule.subset_span ⟨Fin.append u v, rfl⟩
  · intro _ _; simp
  · intro _ _; simp
  · intro _ _ _ _ _ _ h1 h2; rw [add_mul]; exact Submodule.add_mem _ h1 h2
  · intro _ _ _ _ _ _ h1 h2; rw [mul_add]; exact Submodule.add_mem _ h1 h2
  · intro r _ _ _ _ h; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r h
  · intro r _ _ _ _ h; rw [mul_smul_comm]; exact Submodule.smul_mem _ r h

private lemma ghostAction_pow_mem_span_ιMulti {n : ℕ} (M : Matrix (Fin n) (Fin n) R) :
    ∀ k : ℕ, ghostAction M ^ k ∈
      Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R (2 * k) (M := Fin n ⊕ Fin n → R))) := by
  intro k
  induction k with
  | zero =>
    have h1 : (1 : GhostAlgebra R n) = ExteriorAlgebra.ιMulti R 0 Fin.elim0 := by simp
    rw [pow_zero, Nat.mul_zero, h1]
    exact Submodule.subset_span ⟨Fin.elim0, rfl⟩
  | succ k ih =>
    have hQ : ghostAction M ∈
        Submodule.span R (Set.range (ExteriorAlgebra.ιMulti R 2 (M := Fin n ⊕ Fin n → R))) := by
      unfold ghostAction
      refine Submodule.sum_mem _ fun i _ => Submodule.sum_mem _ fun j _ =>
        Submodule.smul_mem _ _ ?_
      have h2 : cBar R i * cGhost R j =
          ExteriorAlgebra.ιMulti R 2
            ![Pi.single (Sum.inl i) (1 : R), Pi.single (Sum.inr j) (1 : R)] := by
        simp [cBar, cGhost, ExteriorAlgebra.ιMulti_apply]
      rw [h2]
      exact Submodule.subset_span ⟨_, rfl⟩
    rw [pow_succ, show 2 * (k + 1) = 2 * k + 2 by omega]
    exact mem_span_ιMulti_mul ih hQ

/-- The Berezin integral vanishes on every power `Q_M ^ k` with `k ≠ n`. -/
theorem berezinIntegral_ghostAction_pow_of_ne {n k : ℕ} (M : Matrix (Fin n) (Fin n) R)
    (hk : k ≠ n) :
    berezinIntegral R n (ghostAction M ^ k) = 0 := by
  have hmem := ghostAction_pow_mem_span_ιMulti M k
  refine Submodule.span_induction (R := R)
    (p := fun x _ => berezinIntegral R n x = 0) ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨v, rfl⟩
    rw [berezinIntegral, ExteriorAlgebra.liftAlternating_apply_ιMulti]
    have hne : 2 * k ≠ 2 * n := by omega
    simp [hne]
  · simp
  · intro _ _ _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro r _ _ hx; rw [map_smul, hx, smul_zero]

/-- Exact Grassmann exponential of the Faddeev–Popov ghost action `Q_M` (truncates identically
at degree `n` since `Q_M ^ k = 0` for `k > n`). -/
noncomputable def ghostExp {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : GhostAlgebra ℝ n :=
  ∑ k ∈ Finset.range (n + 1), ((k.factorial : ℝ)⁻¹) • (ghostAction M) ^ k

/-- **Faddeev–Popov–Berezin Ghost Path-Integral Determinant Theorem (1967, p. 30).**
In `GhostAlgebra ℝ n = ExteriorAlgebra ℝ (Fin n ⊕ Fin n → ℝ)`, the Berezin integral of the
exponential of the quadratic ghost–antighost action `Q_M = ∑ i j, M i j • (c̄_i ∧ c_j)` equals
literally `Matrix.det M`:
`∫ D c̄ D c, exp(c̄ M c) = det M`. -/
theorem berezin_exp_ghost_det {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    berezinIntegral ℝ n (ghostExp M) = M.det := by
  unfold ghostExp
  rw [map_sum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      berezinIntegral ℝ n (((k.factorial : ℝ)⁻¹) • ghostAction M ^ k) =
        if k = n then M.det else 0 := by
    intro k _
    rw [map_smul, smul_eq_mul]
    by_cases hk : k = n
    · subst hk
      rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), ghostAction_pow_eq_det, map_smul,
        berezinIntegral_topForm, smul_eq_mul, mul_one, ← mul_assoc,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), one_mul]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hk),
        berezinIntegral_ghostAction_pow_of_ne M hk, mul_zero]
  rw [Finset.sum_congr rfl hterm]
  simp

end GrassmannDeterminant

/-! ### Part 3: Non-Abelian Yang–Mills Gauge Algebra, Ghost Operator, & Exact BRST Nilpotency -/

/-- Structure constants `f a b c` (`f^c_{ab}`) of a finite-dimensional real Lie algebra `𝔤 = ℝ^d`,
satisfying antisymmetry and the Jacobi identity. -/
structure LieAlgebraData (d : ℕ) where
  /-- Structure constants `f a b c` representing `[T_a, T_b] = ∑_c f a b c • T_c`. -/
  f : Fin d → Fin d → Fin d → ℝ
  /-- Antisymmetry: `f a b c = -f b a c`. -/
  antisymm : ∀ a b c, f a b c = -f b a c
  /-- Jacobi identity: `∑_e (f a b e f e c g + f b c e f e a g + f c a e f e b g) = 0`. -/
  jacobi : ∀ a b c g,
    ∑ e : Fin d, (f a b e * f e c g + f b c e * f e a g + f c a e * f e b g) = 0

/-- The Lie bracket `[u, v]` on `𝔤 = Fin d → ℝ` induced by `L : LieAlgebraData d`. -/
def lieBracket {d : ℕ} (L : LieAlgebraData d) (u v : Fin d → ℝ) : Fin d → ℝ :=
  fun c => ∑ a : Fin d, ∑ b : Fin d, L.f a b c * u a * v b

lemma lieBracket_antisymm {d : ℕ} (L : LieAlgebraData d) (u v : Fin d → ℝ) :
    lieBracket L u v = -lieBracket L v u := by
  ext c
  simp only [lieBracket, Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [L.antisymm b a c]
  ring

lemma lieBracket_self {d : ℕ} (L : LieAlgebraData d) (u : Fin d → ℝ) :
    lieBracket L u u = 0 := by
  ext c
  have h := congrFun (lieBracket_antisymm L u u) c
  simp only [Pi.neg_apply, Pi.zero_apply] at h ⊢
  linarith

lemma lieBracket_add_left {d : ℕ} (L : LieAlgebraData d) (u₁ u₂ v : Fin d → ℝ) :
    lieBracket L (u₁ + u₂) v = lieBracket L u₁ v + lieBracket L u₂ v := by
  ext c
  simp only [lieBracket, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma lieBracket_add_right {d : ℕ} (L : LieAlgebraData d) (u v₁ v₂ : Fin d → ℝ) :
    lieBracket L u (v₁ + v₂) = lieBracket L u v₁ + lieBracket L u v₂ := by
  ext c
  simp only [lieBracket, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma lieBracket_smul_left {d : ℕ} (L : LieAlgebraData d) (r : ℝ) (u v : Fin d → ℝ) :
    lieBracket L (r • u) v = r • lieBracket L u v := by
  ext c
  simp only [lieBracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

lemma lieBracket_smul_right {d : ℕ} (L : LieAlgebraData d) (r : ℝ) (u v : Fin d → ℝ) :
    lieBracket L u (r • v) = r • lieBracket L u v := by
  ext c
  simp only [lieBracket, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Jacobi identity** for the Lie bracket on `Fin d → ℝ`. -/
theorem lieBracket_jacobi {d : ℕ} (L : LieAlgebraData d) (u v w : Fin d → ℝ) :
    lieBracket L (lieBracket L u v) w + lieBracket L (lieBracket L v w) u +
      lieBracket L (lieBracket L w u) v = 0 := by
  ext g
  simp only [Pi.add_apply, Pi.zero_apply, lieBracket]
  have h1 :
      ∑ e, ∑ c, L.f e c g * (∑ a, ∑ b, L.f a b e * u a * v b) * w c =
        ∑ a, ∑ b, ∑ c, (∑ e, L.f a b e * L.f e c g) * (u a * v b * w c) := by
    calc
      ∑ e, ∑ c, L.f e c g * (∑ a, ∑ b, L.f a b e * u a * v b) * w c
          = ∑ e, ∑ c, ∑ a, ∑ b, L.f e c g * (L.f a b e * u a * v b) * w c := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, ∑ e, L.f a b e * L.f e c g * (u a * v b * w c) := by
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext a; rw [Finset.sum_comm]
              arg 2; ext e; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ a, ∑ b, ∑ c, (∑ e, L.f a b e * L.f e c g) * (u a * v b * w c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
  have h2 :
      ∑ e, ∑ a, L.f e a g * (∑ b, ∑ c, L.f b c e * v b * w c) * u a =
        ∑ a, ∑ b, ∑ c, (∑ e, L.f b c e * L.f e a g) * (u a * v b * w c) := by
    calc
      ∑ e, ∑ a, L.f e a g * (∑ b, ∑ c, L.f b c e * v b * w c) * u a
          = ∑ e, ∑ a, ∑ b, ∑ c, L.f e a g * (L.f b c e * v b * w c) * u a := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, ∑ e, L.f b c e * L.f e a g * (u a * v b * w c) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext a; rw [Finset.sum_comm]
              arg 2; ext b; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ a, ∑ b, ∑ c, (∑ e, L.f b c e * L.f e a g) * (u a * v b * w c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
  have h3 :
      ∑ e, ∑ b, L.f e b g * (∑ c, ∑ a, L.f c a e * w c * u a) * v b =
        ∑ a, ∑ b, ∑ c, (∑ e, L.f c a e * L.f e b g) * (u a * v b * w c) := by
    calc
      ∑ e, ∑ b, L.f e b g * (∑ c, ∑ a, L.f c a e * w c * u a) * v b
          = ∑ e, ∑ b, ∑ c, ∑ a, L.f e b g * (L.f c a e * w c * u a) * v b := by
            simp_rw [Finset.mul_sum, Finset.sum_mul]
      _ = ∑ a, ∑ b, ∑ c, ∑ e, L.f c a e * L.f e b g * (u a * v b * w c) := by
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext b; rw [Finset.sum_comm]
              arg 2; ext c; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => by ring
      _ = ∑ a, ∑ b, ∑ c, (∑ e, L.f c a e * L.f e b g) * (u a * v b * w c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
              Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
  rw [h1, h2, h3]
  simp_rw [← Finset.sum_add_distrib, ← add_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  rw [L.jacobi a b c g, zero_mul]

/-- A representation of the gauge Lie algebra `L` on a real vector space `V` of matter fields,
specified by generators `T_a` obeying `[T_a, T_b] = ∑_c f a b c • T_c`. -/
structure LieRep {d : ℕ} (L : LieAlgebraData d) (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Representation generators `T_a : V →ₗ[ℝ] V`. -/
  T : Fin d → (V →ₗ[ℝ] V)
  /-- Commutation relations `[T_a, T_b] = ∑_c f a b c • T_c`. -/
  comm : ∀ a b, (T a).comp (T b) - (T b).comp (T a) = ∑ c : Fin d, L.f a b c • T c

/-- Infinitesimal gauge action `ρ(u) φ = ∑_a u_a T_a φ` on a matter field `φ : V`. -/
def repAct {d : ℕ} {L : LieAlgebraData d} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : LieRep L V) (u : Fin d → ℝ) (φ : V) : V :=
  ∑ a : Fin d, u a • ρ.T a φ

/-- Representation commutator identity `[ρ(u), ρ(v)] φ = ρ([u, v]) φ`. -/
theorem repAct_comm {d : ℕ} {L : LieAlgebraData d} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : LieRep L V) (u v : Fin d → ℝ) (φ : V) :
    repAct ρ u (repAct ρ v φ) - repAct ρ v (repAct ρ u φ) = repAct ρ (lieBracket L u v) φ := by
  unfold repAct lieBracket
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun a b => (v a * u b) • ρ.T a (ρ.T b φ))]
  simp only [← Finset.sum_sub_distrib]
  have h1 : ∀ a b : Fin d,
      (u a * v b) • ρ.T a (ρ.T b φ) - (v b * u a) • ρ.T b (ρ.T a φ) =
        ∑ c : Fin d, (L.f a b c * u a * v b) • ρ.T c φ := by
    intro a b
    have hcomm := LinearMap.congr_fun (ρ.comm a b) φ
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply] at hcomm
    rw [mul_comm (v b) (u a), ← smul_sub, hcomm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [smul_smul]
    congr 1
    ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_comm, Finset.sum_smul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_smul]

/-- The **adjoint representation** of `L : LieAlgebraData d` on `𝔤 = Fin d → ℝ`, constructed
from the Jacobi identity. -/
def LieAlgebraData.adjointRep {d : ℕ} (L : LieAlgebraData d) : LieRep L (Fin d → ℝ) where
  T a :=
    { toFun := fun v c => ∑ b : Fin d, L.f a b c * v b
      map_add' := fun v w => by ext c; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        ext c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => by ring }
  comm a b := by
    refine LinearMap.ext fun v => funext fun g => ?_
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sum_apply, LinearMap.smul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_apply]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm (f := fun e k => L.f a e g * (L.f b k e * v k)),
      Finset.sum_comm (f := fun e k => L.f b e g * (L.f a k e * v k)),
      Finset.sum_comm (f := fun c k => L.f a b c * (L.f c k g * v k))]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hj := L.jacobi a b k g
    have hsum :
        (∑ e, L.f a e g * (L.f b k e * v k)) - (∑ e, L.f b e g * (L.f a k e * v k)) -
          (∑ c, L.f a b c * (L.f c k g * v k)) =
          -(∑ e, (L.f a b e * L.f e k g + L.f b k e * L.f e a g + L.f k a e * L.f e b g)) * v k := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [L.antisymm a e g, L.antisymm k a e, L.antisymm b e g]
      ring
    rw [hj, neg_zero, zero_mul] at hsum
    linarith

/-- Ghost-number-`k` Chevalley–Eilenberg / BRST cochains valued in an `ℝ`-module `M`:
alternating `k`-linear maps `(Fin d → ℝ)^k → M`. -/
abbrev BRSTCochain (d : ℕ) (M : Type*) [AddCommGroup M] [Module ℝ M] (k : ℕ) :=
  (Fin d → ℝ) [⋀^Fin k]→ₗ[ℝ] M

/-- The canonical ghost field `c` as a ghost-number-1 cochain `c(![u]) = u`. -/
def ghostField (d : ℕ) : BRSTCochain d (Fin d → ℝ) 1 where
  toFun u := u 0
  map_update_add' _ i _ _ := by fin_cases i; simp
  map_update_smul' _ i _ _ := by fin_cases i; simp
  map_eq_zero_of_eq' _ i j _ hne := by fin_cases i; fin_cases j; exact absurd rfl hne

/-- First BRST variation of the ghost field `s c = -½ [c, c]` as an alternating 2-cochain
`(s c)(u, v) = -[u, v]`. -/
def brstGhost {d : ℕ} (L : LieAlgebraData d) : BRSTCochain d (Fin d → ℝ) 2 where
  toFun u := -lieBracket L (u 0) (u 1)
  map_update_add' m i x y := by
    have h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide)
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        lieBracket_add_left, neg_add]
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        lieBracket_add_right, neg_add]
  map_update_smul' m i r x := by
    fin_cases i
    · simp [lieBracket_smul_left]
    · simp [lieBracket_smul_right]
  map_eq_zero_of_eq' m i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hne
    · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [hij, lieBracket_self, neg_zero]
    · simp only [Fin.zero_eta, Fin.mk_one] at hij; rw [← hij, lieBracket_self, neg_zero]
    · exact absurd rfl hne

/-- Second BRST variation `s² c` as a ghost-number-3 alternating cochain
`(s² c)(u, v, w) = -(s c)([u, v], w) + (s c)([u, w], v) - (s c)([v, w], u)`. -/
def brstGhostSq {d : ℕ} (L : LieAlgebraData d) : BRSTCochain d (Fin d → ℝ) 3 where
  toFun u :=
    -(brstGhost L ![lieBracket L (u 0) (u 1), u 2]) +
      brstGhost L ![lieBracket L (u 0) (u 2), u 1] -
      brstGhost L ![lieBracket L (u 1) (u 2), u 0]
  map_update_add' m i x y := by
    have h10 : (1 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        Function.update_of_ne h20, brstGhost, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        lieBracket_add_left, lieBracket_add_right, neg_neg, sub_neg_eq_add]
      abel
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h21, brstGhost, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        lieBracket_add_left, lieBracket_add_right, neg_neg, sub_neg_eq_add]
      abel
    · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      simp only [h2, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12,
        brstGhost, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        lieBracket_add_left, lieBracket_add_right, neg_neg, sub_neg_eq_add]
      abel
  map_update_smul' m i r x := by
    have h10 : (1 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h20 : (2 : Fin 3) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h01 : (0 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h21 : (2 : Fin 3) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h02 : (0 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    have h12 : (1 : Fin 3) ≠ 2 := Fin.ne_of_val_ne (by decide)
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        Function.update_of_ne h20, brstGhost, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        lieBracket_smul_left, lieBracket_smul_right, neg_neg, sub_neg_eq_add, smul_add, smul_neg]
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h21, brstGhost, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        lieBracket_smul_left, lieBracket_smul_right, neg_neg, sub_neg_eq_add, smul_add, smul_neg]
    · have h2 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
      simp only [h2, Function.update_self, Function.update_of_ne h02, Function.update_of_ne h12,
        brstGhost, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
        Matrix.cons_val_zero, Matrix.cons_val_one,
        lieBracket_smul_left, lieBracket_smul_right, neg_neg, sub_neg_eq_add, smul_add, smul_neg]
  map_eq_zero_of_eq' m i j hij hne := by
    have h0l : ∀ v, lieBracket L 0 v = 0 := fun v => by
      simpa using lieBracket_smul_left L 0 v v
    have hnl : ∀ a b, lieBracket L (-a) b = -lieBracket L a b := fun a b => by
      simpa using lieBracket_smul_left L (-1) a b
    simp only [brstGhost, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
      Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, sub_neg_eq_add]
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hij hne
    · exact absurd rfl hne
    · rw [hij, lieBracket_self, h0l]; abel
    · change m 0 = m 2 at hij
      rw [hij, lieBracket_self, h0l, lieBracket_antisymm L (m 1) (m 2), hnl]; abel
    · rw [← hij, lieBracket_self, h0l]; abel
    · exact absurd rfl hne
    · change m 1 = m 2 at hij
      rw [hij, lieBracket_self, h0l]; abel
    · change m 2 = m 0 at hij
      rw [hij, lieBracket_self, h0l, lieBracket_antisymm L (m 1) (m 0), hnl]; abel
    · change m 2 = m 1 at hij
      rw [hij, lieBracket_self, h0l]; abel
    · exact absurd rfl hne

/-- **Exact BRST Nilpotency on the Ghost Field (`s² c = 0`).**
Follows directly from the Lie algebra Jacobi identity. -/
theorem brst_nilpotent_ghost {d : ℕ} (L : LieAlgebraData d) :
    brstGhostSq L = 0 := by
  ext u c
  have hswap : -lieBracket L (lieBracket L (u 0) (u 2)) (u 1) =
      lieBracket L (lieBracket L (u 2) (u 0)) (u 1) := by
    rw [lieBracket_antisymm L (u 0) (u 2)]
    have h := lieBracket_smul_left L (-1) (lieBracket L (u 2) (u 0)) (u 1)
    simpa using congrArg Neg.neg h
  have hvec :
      lieBracket L (lieBracket L (u 0) (u 1)) (u 2) +
          -lieBracket L (lieBracket L (u 0) (u 2)) (u 1) +
          lieBracket L (lieBracket L (u 1) (u 2)) (u 0) = 0 := by
    rw [hswap]
    have hgoal := lieBracket_jacobi L (u 0) (u 1) (u 2)
    rw [← hgoal]
    abel
  have hc := congrFun hvec c
  simpa [brstGhostSq, brstGhost, Matrix.cons_val_zero, Matrix.cons_val_one,
    neg_neg, sub_neg_eq_add] using hc

/-- Parity grading automorphism `α(ι v) = -ι v` on the Grassmann ghost algebra
`ExteriorAlgebra ℝ (Fin d → ℝ)`. -/
noncomputable def ghostParityAut (d : ℕ) :
    ExteriorAlgebra ℝ (Fin d → ℝ) →ₐ[ℝ] ExteriorAlgebra ℝ (Fin d → ℝ) :=
  ExteriorAlgebra.lift ℝ ⟨-(ExteriorAlgebra.ι ℝ), fun _ => by simp⟩

lemma ghostParityAut_ι {d : ℕ} (v : Fin d → ℝ) :
    ghostParityAut d (ExteriorAlgebra.ι ℝ v) = -ExteriorAlgebra.ι ℝ v := by
  simp [ghostParityAut]

lemma ghostParityAut_involutive {d : ℕ} (x : ExteriorAlgebra ℝ (Fin d → ℝ)) :
    ghostParityAut d (ghostParityAut d x) = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp
  | add x y hx hy => simp [hx, hy]
  | ι_mul y m hy => simp [ghostParityAut_ι, hy]

/-- Chevalley–Eilenberg / BRST action on a degree-1 ghost generator `v ↦ -(1/2) ∑ a b c,
v a * f b c a • (c_b ∧ c_c)`. -/
noncomputable def brstGhostGen {d : ℕ} (L : LieAlgebraData d) :
    (Fin d → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin d → ℝ) where
  toFun v :=
    ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
      (-(1 / 2 : ℝ) * v a * L.f b c a) •
        (ExteriorAlgebra.ι ℝ (Pi.single b (1 : ℝ)) * ExteriorAlgebra.ι ℝ (Pi.single c (1 : ℝ)))
  map_add' v w := by
    simp only [Pi.add_apply, mul_add, add_mul, add_smul, Finset.sum_add_distrib]
  map_smul' r v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by congr 1; ring

private lemma brstGhostGen_commute {d : ℕ} (L : LieAlgebraData d) (v : Fin d → ℝ)
    (x : ExteriorAlgebra ℝ (Fin d → ℝ)) :
    Commute (brstGhostGen L v) x := by
  unfold brstGhostGen
  simp only [LinearMap.coe_mk, AddHom.coe_mk]
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ =>
    Commute.sum_left _ _ _ fun c _ => ?_
  exact (commute_ι_mul_ι _ _ x).smul_left _

private lemma ghostParityAut_brstGhostGen {d : ℕ} (L : LieAlgebraData d) (v : Fin d → ℝ) :
    ghostParityAut d (brstGhostGen L v) = brstGhostGen L v := by
  unfold brstGhostGen
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, map_mul,
    ghostParityAut_ι, neg_mul_neg]

/-- Upper-triangular `2 × 2` matrix generator map `v ↦ [[-ι v, δ v], [0, ι v]]` used to lift
the graded BRST derivation to all of `ExteriorAlgebra ℝ (Fin d → ℝ)`. -/
noncomputable def brstGhostMatMap {d : ℕ} (L : LieAlgebraData d) :
    (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℝ (Fin d → ℝ)) where
  toFun v := !![-ExteriorAlgebra.ι ℝ v, brstGhostGen L v; 0, ExteriorAlgebra.ι ℝ v]
  map_add' v w := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_add, add_comm]
  map_smul' r v := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [map_smul]

/-- Universal algebra homomorphism `x ↦ [[α x, s x], [0, x]]` into `2 × 2` upper-triangular
matrices over `ExteriorAlgebra ℝ (Fin d → ℝ)`. -/
noncomputable def brstGhostAlgHom {d : ℕ} (L : LieAlgebraData d) :
    ExteriorAlgebra ℝ (Fin d → ℝ) →ₐ[ℝ]
      Matrix (Fin 2) (Fin 2) (ExteriorAlgebra ℝ (Fin d → ℝ)) :=
  ExteriorAlgebra.lift ℝ
    ⟨brstGhostMatMap L, fun v => by
      ext i j
      fin_cases i <;> fin_cases j
      · simp [brstGhostMatMap, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [brstGhostMatMap, Matrix.mul_apply, Fin.sum_univ_two]
        rw [(brstGhostGen_commute L v (ExteriorAlgebra.ι ℝ v)).eq, neg_add_cancel]
      · simp [brstGhostMatMap, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [brstGhostMatMap, Matrix.mul_apply, Fin.sum_univ_two]⟩

private lemma brstGhostAlgHom_diag {d : ℕ} (L : LieAlgebraData d)
    (x : ExteriorAlgebra ℝ (Fin d → ℝ)) :
    brstGhostAlgHom L x 0 0 = ghostParityAut d x ∧
    brstGhostAlgHom L x 1 0 = 0 ∧
    brstGhostAlgHom L x 1 1 = x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y hx hy =>
    simp [map_add, hx.1, hx.2.1, hx.2.2, hy.1, hy.2.1, hy.2.2]
  | ι_mul y m hy =>
    rw [map_mul, map_mul]
    have hm : brstGhostAlgHom L (ExteriorAlgebra.ι ℝ m) =
        !![-ExteriorAlgebra.ι ℝ m, brstGhostGen L m; 0, ExteriorAlgebra.ι ℝ m] := by
      simp [brstGhostAlgHom, brstGhostMatMap]
    refine ⟨?_, ?_, ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hm, hy.1, hy.2.1, ghostParityAut_ι]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hm, hy.2.1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, hm, hy.2.2]

/-- **Full BRST / Chevalley–Eilenberg Graded Differential** on the Grassmann ghost algebra
`ExteriorAlgebra ℝ (Fin d → ℝ)` across all ghost numbers `0, 1, …, d`. -/
noncomputable def brstGhostAlgDiff {d : ℕ} (L : LieAlgebraData d) :
    ExteriorAlgebra ℝ (Fin d → ℝ) →ₗ[ℝ] ExteriorAlgebra ℝ (Fin d → ℝ) where
  toFun x := brstGhostAlgHom L x 0 1
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Graded Leibniz rule `s (x * y) = s x * y + α x * s y` for the BRST differential on
`ExteriorAlgebra ℝ (Fin d → ℝ)`. -/
theorem brstGhostAlgDiff_mul {d : ℕ} (L : LieAlgebraData d)
    (x y : ExteriorAlgebra ℝ (Fin d → ℝ)) :
    brstGhostAlgDiff L (x * y) =
      brstGhostAlgDiff L x * y + ghostParityAut d x * brstGhostAlgDiff L y := by
  have hx := brstGhostAlgHom_diag L x
  have hy := brstGhostAlgHom_diag L y
  change (brstGhostAlgHom L (x * y)) 0 1 = _
  rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, hx.1, hy.2.2, add_comm]
  rfl

lemma brstGhostAlgDiff_ι {d : ℕ} (L : LieAlgebraData d) (v : Fin d → ℝ) :
    brstGhostAlgDiff L (ExteriorAlgebra.ι ℝ v) = brstGhostGen L v := by
  change (brstGhostAlgHom L (ExteriorAlgebra.ι ℝ v)) 0 1 = _
  simp [brstGhostAlgHom, brstGhostMatMap]

private lemma brstGhostAlgDiff_anticomm_parity {d : ℕ} (L : LieAlgebraData d)
    (x : ExteriorAlgebra ℝ (Fin d → ℝ)) :
    brstGhostAlgDiff L (ghostParityAut d x) = -ghostParityAut d (brstGhostAlgDiff L x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h0 : brstGhostAlgDiff L (algebraMap ℝ (ExteriorAlgebra ℝ (Fin d → ℝ)) r) = 0 := by
      change (brstGhostAlgHom L (algebraMap ℝ _ r)) 0 1 = 0
      simp [Algebra.algebraMap_eq_smul_one]
    simp [h0]
  | add x y hx hy =>
    simp only [map_add, hx, hy, neg_add]
  | ι_mul y m hy =>
    change brstGhostAlgDiff L (ghostParityAut d (ExteriorAlgebra.ι ℝ m * y)) =
      -ghostParityAut d (brstGhostAlgDiff L (ExteriorAlgebra.ι ℝ m * y))
    rw [map_mul, ghostParityAut_ι, brstGhostAlgDiff_mul, brstGhostAlgDiff_mul,
      map_add, map_mul, map_mul, map_neg, map_neg, brstGhostAlgDiff_ι,
      ghostParityAut_brstGhostGen, ghostParityAut_involutive, ghostParityAut_ι,
      hy, neg_mul, mul_neg, neg_add, neg_neg]

/-- **Full-Algebra BRST Nilpotency Theorem (`s² = 0` on all ghost numbers `0, …, d`).**
Every element `x` of the Grassmann ghost algebra `ExteriorAlgebra ℝ (Fin d → ℝ)` satisfies
`s (s x) = 0`, deduced from the graded Leibniz rule and the Lie algebra Jacobi identity. -/
theorem brst_ghostAlgebra_nilpotent {d : ℕ} (L : LieAlgebraData d)
    (x : ExteriorAlgebra ℝ (Fin d → ℝ)) :
    brstGhostAlgDiff L (brstGhostAlgDiff L x) = 0 := by
  have hgen : ∀ a : Fin d,
      brstGhostAlgDiff L (brstGhostAlgDiff L (ExteriorAlgebra.ι ℝ (Pi.single a (1 : ℝ)))) = 0 := by
    intro a
    rw [brstGhostAlgDiff_ι]
    set c : Fin d → ExteriorAlgebra ℝ (Fin d → ℝ) :=
      fun i => ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))
    have h1 : brstGhostGen L (Pi.single a (1 : ℝ)) =
        ∑ b : Fin d, ∑ k : Fin d, (-(1 / 2 : ℝ) * L.f b k a) • (c b * c k) := by
      unfold brstGhostGen
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [Finset.sum_eq_single a]
      · simp [c]
      · intro i _ hia
        simp [Pi.single_eq_of_ne hia]
      · intro h; exact absurd (Finset.mem_univ a) h
    rw [h1, map_sum]
    have hstep :
        ∑ b : Fin d, brstGhostAlgDiff L
            (∑ k : Fin d, (-(1 / 2 : ℝ) * L.f b k a) • (c b * c k)) =
          ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d,
            ((1 / 2 : ℝ) * (∑ b : Fin d, L.f p q b * L.f b k a)) • (c p * c q * c k) := by
      have hpa : ∀ b : Fin d, ghostParityAut d (c b) = -c b := fun b => ghostParityAut_ι _
      simp_rw [map_sum, map_smul, brstGhostAlgDiff_mul, hpa, neg_mul, smul_add,
        smul_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]
      have hsame :
          -(∑ b : Fin d, ∑ k : Fin d, (-(1 / 2 : ℝ) * L.f b k a) •
              (c b * brstGhostAlgDiff L (c k))) =
            ∑ b : Fin d, ∑ k : Fin d,
              (-(1 / 2 : ℝ) * L.f b k a) • (brstGhostAlgDiff L (c b) * c k) := by
        rw [Finset.sum_comm]
        simp_rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun k _ => ?_
        have hcb : c k * brstGhostAlgDiff L (c b) = brstGhostAlgDiff L (c b) * c k := by
          rw [brstGhostAlgDiff_ι]
          exact (brstGhostGen_commute L _ _).symm.eq
        rw [hcb, L.antisymm k b a, ← neg_smul]
        congr 1
        ring
      have hneg_norm :
          (∑ b : Fin d, ∑ k : Fin d, (-(1 / 2 : ℝ) * L.f b k a) •
              (brstGhostAlgDiff L (c b) * c k)) +
            -(∑ b : Fin d, ∑ k : Fin d, (-(1 / 2 : ℝ) * L.f b k a) •
              (c b * brstGhostAlgDiff L (c k))) =
          ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d,
            ((1 / 2 : ℝ) * (∑ b : Fin d, L.f p q b * L.f b k a)) • (c p * c q * c k) := by
        rw [hsame]
        have hdouble : ∀ b : Fin d,
            brstGhostAlgDiff L (c b) =
              ∑ p : Fin d, ∑ q : Fin d, (-(1 / 2 : ℝ) * L.f p q b) • (c p * c q) := by
          intro b
          rw [brstGhostAlgDiff_ι]
          unfold brstGhostGen
          simp only [LinearMap.coe_mk, AddHom.coe_mk]
          rw [Finset.sum_eq_single b]
          · simp [c]
          · intro i _ hib; simp [Pi.single_eq_of_ne hib]
          · intro h; exact absurd (Finset.mem_univ b) h
        rw [← Finset.sum_add_distrib]
        simp_rw [← Finset.sum_add_distrib, ← add_smul, hdouble, Finset.sum_mul, Finset.smul_sum,
          smul_mul_assoc, smul_smul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext k; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext p; rw [Finset.sum_comm]
          arg 2; ext b; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
        conv_lhs => arg 2; ext p; arg 2; ext q; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
          Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun b _ => ?_
        congr 1
        ring
      simpa only [neg_mul] using hneg_norm
    rw [hstep]
    set S : ExteriorAlgebra ℝ (Fin d → ℝ) :=
      ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d,
        ((1 / 2 : ℝ) * (∑ b : Fin d, L.f p q b * L.f b k a)) • (c p * c q * c k)
    have hcyc : ∀ p q k : Fin d, c p * c q * c k = c q * c k * c p := by
      intro p q k
      calc
        c p * c q * c k = -(c q * c p) * c k := by rw [ghost_antighost_anticommute]
        _ = -(c q * (c p * c k)) := by rw [neg_mul, mul_assoc]
        _ = -(c q * (-(c k * c p))) := by rw [ghost_antighost_anticommute]
        _ = c q * c k * c p := by rw [mul_neg, neg_neg, mul_assoc]
    have hS2 : S =
        ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d,
          ((1 / 2 : ℝ) * (∑ b : Fin d, L.f k p b * L.f b q a)) • (c p * c q * c k) := by
      dsimp only [S]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hcyc k p q]
    have hS3 : S =
        ∑ p : Fin d, ∑ q : Fin d, ∑ k : Fin d,
          ((1 / 2 : ℝ) * (∑ b : Fin d, L.f q k b * L.f b p a)) • (c p * c q * c k) := by
      rw [hS2]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext q; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
        Finset.sum_congr rfl fun k _ => ?_
      rw [hcyc k p q]
    have h3S : (3 : ℝ) • S = 0 := by
      have h3 : (3 : ℝ) • S = S + S + S := by
        rw [show (3 : ℝ) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
      rw [h3]
      conv_lhs => arg 1; arg 2; rw [hS3]
      conv_lhs => arg 2; rw [hS2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun p _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun q _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [← add_smul, ← add_smul, ← mul_add, ← mul_add,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, L.jacobi p q k a, mul_zero,
        zero_smul]
    have := congrArg (fun z => ((3 : ℝ)⁻¹) • z) h3S
    simpa [smul_smul] using this
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h0 : brstGhostAlgDiff L (algebraMap ℝ (ExteriorAlgebra ℝ (Fin d → ℝ)) r) = 0 := by
      change (brstGhostAlgHom L (algebraMap ℝ _ r)) 0 1 = 0
      simp [Algebra.algebraMap_eq_smul_one]
    rw [h0, map_zero]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, add_zero]
  | ι_mul y v hy =>
    change brstGhostAlgDiff L (brstGhostAlgDiff L (ExteriorAlgebra.ι ℝ v * y)) = 0
    rw [brstGhostAlgDiff_mul, map_add, brstGhostAlgDiff_mul, brstGhostAlgDiff_mul,
      brstGhostAlgDiff_anticomm_parity, ghostParityAut_involutive, hy, mul_zero, add_zero]
    have hv : brstGhostAlgDiff L (brstGhostAlgDiff L (ExteriorAlgebra.ι ℝ v)) = 0 := by
      have hv_eq : v = ∑ a : Fin d, v a • Pi.single a (1 : ℝ) := by
        ext i; simp [Pi.single_apply]
      rw [hv_eq, map_sum, map_sum, map_sum]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [map_smul, map_smul, map_smul, hgen a, smul_zero]
    rw [hv, zero_mul, zero_add, neg_mul, add_neg_cancel]

/-- First BRST variation of a matter field `φ : V`: `(s φ)(u) = ρ(u) φ`. -/
def brstMatter {d : ℕ} {L : LieAlgebraData d} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : LieRep L V) (φ : V) : BRSTCochain d V 1 where
  toFun u := repAct ρ (u 0) φ
  map_update_add' _ i x y := by
    fin_cases i
    simp [repAct, add_smul, Finset.sum_add_distrib]
  map_update_smul' _ i r x := by
    fin_cases i
    simp [repAct, smul_smul, Finset.smul_sum]
  map_eq_zero_of_eq' _ i j _ hne := by fin_cases i; fin_cases j; exact absurd rfl hne

/-- Second BRST variation `s² φ` of a matter field as a ghost-number-2 alternating cochain:
`(s² φ)(u, v) = ρ(u)(ρ(v) φ) - ρ(v)(ρ(u) φ) - ρ([u, v]) φ`. -/
def brstMatterSq {d : ℕ} {L : LieAlgebraData d} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (ρ : LieRep L V) (φ : V) : BRSTCochain d V 2 where
  toFun u :=
    repAct ρ (u 0) (brstMatter ρ φ ![u 1]) -
      repAct ρ (u 1) (brstMatter ρ φ ![u 0]) -
      brstMatter ρ φ ![lieBracket L (u 0) (u 1)]
  map_update_add' m i x y := by
    have h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h1 : ∀ a b w, repAct ρ (a + b) w = repAct ρ a w + repAct ρ b w := fun a b w => by
      simp [repAct, add_smul, Finset.sum_add_distrib]
    have h2 : ∀ u w₁ w₂, repAct ρ u (w₁ + w₂) = repAct ρ u w₁ + repAct ρ u w₂ := fun u w₁ w₂ => by
      simp [repAct, map_add, smul_add, Finset.sum_add_distrib]
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        brstMatter, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        lieBracket_add_left, h1, h2]
      abel
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        brstMatter, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        lieBracket_add_right, h1, h2]
      abel
  map_update_smul' m i r x := by
    have h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have h1 : ∀ u w, repAct ρ (r • u) w = r • repAct ρ u w := fun u w => by
      simp [repAct, smul_smul, Finset.smul_sum]
    have h2 : ∀ u w, repAct ρ u (r • w) = r • repAct ρ u w := fun u w => by
      unfold repAct
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul, smul_comm]
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        brstMatter, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        lieBracket_smul_left, h1, h2, smul_sub]
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        brstMatter, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        lieBracket_smul_right, h1, h2, smul_sub]
  map_eq_zero_of_eq' m i j hij hne := by
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hij hne
    · exact absurd rfl hne
    · simp [brstMatter, hij, lieBracket_self, repAct]
    · simp [brstMatter, ← hij, lieBracket_self, repAct]
    · exact absurd rfl hne

/-- **Exact BRST Nilpotency on Matter Fields (`s² φ = 0`).**
Follows directly from the Lie algebra representation law `[T_a, T_b] = ∑_c f a b c • T_c`. -/
theorem brst_nilpotent_matter {d : ℕ} {L : LieAlgebraData d} {V : Type*}
    [AddCommGroup V] [Module ℝ V] (ρ : LieRep L V) (φ : V) :
    brstMatterSq ρ φ = 0 := by
  ext u
  simp only [brstMatterSq, brstMatter, AlternatingMap.coe_mk, MultilinearMap.coe_mk,
    _root_.zero_apply, Matrix.cons_val_zero]
  rw [repAct_comm ρ (u 0) (u 1) φ, sub_self]

/-- A commutative `ℝ`-algebra `C` of spacetime fields equipped with a derivation `∂ : C →ₗ[ℝ] C`
satisfying the Leibniz rule `∂(x * y) = ∂ x * y + x * ∂ y`. -/
structure GaugeFieldAlgebra (C : Type*) [CommRing C] [Algebra ℝ C] where
  /-- Spacetime derivative operator `∂ : C →ₗ[ℝ] C`. -/
  deriv : C →ₗ[ℝ] C
  /-- Leibniz rule `∂(x * y) = ∂ x * y + x * ∂ y`. -/
  leibniz : ∀ x y : C, deriv (x * y) = deriv x * y + x * deriv y

/-- Pointwise Lie bracket `[u, v]` on `𝔤`-valued fields `Fin d → C`. -/
def gaugeBracket {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (u v : Fin d → C) : Fin d → C :=
  fun c => ∑ a : Fin d, ∑ b : Fin d, L.f a b c • (u a * v b)

/-- Componentwise spacetime derivative `(∂ u)_a = ∂ (u_a)` on `𝔤`-valued fields `Fin d → C`. -/
def gaugeDeriv {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (D : GaugeFieldAlgebra C) (u : Fin d → C) : Fin d → C :=
  fun a => D.deriv (u a)

/-- Gauge covariant derivative `D_A u = ∂ u + [A, u]` on `𝔤`-valued fields. -/
def covariantDeriv {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (D : GaugeFieldAlgebra C) (A u : Fin d → C) : Fin d → C :=
  gaugeDeriv D u + gaugeBracket L A u

/-- **Faddeev–Popov Ghost Operator** in Lorenz/Landau gauge `F(A) = ∂ A`:
`M_FP(A) u = ∂ (D_A u) = ∂ (∂ u + [A, u])`. -/
def faddeevPopovOp {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (D : GaugeFieldAlgebra C) (A u : Fin d → C) : Fin d → C :=
  gaugeDeriv D (covariantDeriv L D A u)

lemma gaugeBracket_antisymm {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (u v : Fin d → C) :
    gaugeBracket L u v = -gaugeBracket L v u := by
  ext c
  simp only [gaugeBracket, Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [L.antisymm b a c, neg_smul, mul_comm (u b) (v a)]

lemma gaugeBracket_self {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (u : Fin d → C) :
    gaugeBracket L u u = 0 := by
  ext c
  have h1 : gaugeBracket L u u c = -gaugeBracket L u u c :=
    congrFun (gaugeBracket_antisymm L u u) c
  have h2 : (2 : ℝ) • gaugeBracket L u u c = 0 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, add_smul, one_smul]
    conv_rhs => rw [← add_neg_cancel (gaugeBracket L u u c)]
    exact congrArg (gaugeBracket L u u c + ·) h1
  have h3 := congrArg (fun z : C => ((2 : ℝ)⁻¹) • z) h2
  simpa [smul_smul] using h3

lemma gaugeBracket_add_left {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (u₁ u₂ v : Fin d → C) :
    gaugeBracket L (u₁ + u₂) v = gaugeBracket L u₁ v + gaugeBracket L u₂ v := by
  ext c
  simp only [gaugeBracket, Pi.add_apply, add_mul, smul_add, Finset.sum_add_distrib]

lemma gaugeBracket_add_right {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (u v₁ v₂ : Fin d → C) :
    gaugeBracket L u (v₁ + v₂) = gaugeBracket L u v₁ + gaugeBracket L u v₂ := by
  ext c
  simp only [gaugeBracket, Pi.add_apply, mul_add, smul_add, Finset.sum_add_distrib]

lemma gaugeBracket_smul_left {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (r : ℝ) (u v : Fin d → C) :
    gaugeBracket L (r • u) v = r • gaugeBracket L u v := by
  ext c
  simp only [gaugeBracket, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [smul_mul_assoc, smul_comm]

lemma gaugeBracket_smul_right {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (r : ℝ) (u v : Fin d → C) :
    gaugeBracket L u (r • v) = r • gaugeBracket L u v := by
  ext c
  simp only [gaugeBracket, Pi.smul_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [mul_smul_comm, smul_comm]

/-- Derivation Leibniz rule for the pointwise Lie bracket: `∂ [u, v] = [∂ u, v] + [u, ∂ v]`. -/
lemma gaugeDeriv_gaugeBracket {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (D : GaugeFieldAlgebra C) (u v : Fin d → C) :
    gaugeDeriv D (gaugeBracket L u v) =
      gaugeBracket L (gaugeDeriv D u) v + gaugeBracket L u (gaugeDeriv D v) := by
  ext c
  simp only [gaugeDeriv, gaugeBracket, Pi.add_apply, map_sum, map_smul, D.leibniz, smul_add,
    Finset.sum_add_distrib]

/-- Jacobi identity for the pointwise Lie bracket on `Fin d → C`. -/
lemma gaugeBracket_jacobi {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (u v w : Fin d → C) :
    gaugeBracket L (gaugeBracket L u v) w + gaugeBracket L (gaugeBracket L v w) u +
      gaugeBracket L (gaugeBracket L w u) v = 0 := by
  ext g
  simp only [Pi.add_apply, Pi.zero_apply, gaugeBracket]
  have h1 :
      ∑ e, ∑ c, L.f e c g • ((∑ a, ∑ b, L.f a b e • (u a * v b)) * w c) =
        ∑ a, ∑ b, ∑ c, (∑ e, L.f a b e * L.f e c g) • (u a * v b * w c) := by
    simp_rw [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext c; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
      arg 2; ext e; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_comm (L.f e c g) (L.f a b e)]
  have h2 :
      ∑ e, ∑ a, L.f e a g • ((∑ b, ∑ c, L.f b c e • (v b * w c)) * u a) =
        ∑ a, ∑ b, ∑ c, (∑ e, L.f b c e * L.f e a g) • (u a * v b * w c) := by
    simp_rw [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
      arg 2; ext b; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_comm (L.f e a g) (L.f b c e)]
    congr 1
    ring
  have h3 :
      ∑ e, ∑ b, L.f e b g • ((∑ c, ∑ a, L.f c a e • (w c * u a)) * v b) =
        ∑ a, ∑ b, ∑ c, (∑ e, L.f c a e * L.f e b g) • (u a * v b * w c) := by
    simp_rw [Finset.sum_mul, Finset.smul_sum, smul_mul_assoc, smul_smul]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext b; rw [Finset.sum_comm]
      arg 2; ext c; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_smul]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [mul_comm (L.f e b g) (L.f c a e)]
    congr 1
    ring
  rw [h1, h2, h3]
  simp_rw [← Finset.sum_add_distrib, ← add_smul, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => ?_
  rw [L.jacobi a b c g, zero_smul]

/-- First BRST variation of a Yang–Mills gauge connection `A`:
`(s A)(u) = D_A u = ∂ u + [A, u]`. -/
def brstGauge {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (D : GaugeFieldAlgebra C) (A : Fin d → C) :
    (Fin d → C) [⋀^Fin 1]→ₗ[ℝ] (Fin d → C) where
  toFun u := covariantDeriv L D A (u 0)
  map_update_add' _ i x y := by
    fin_cases i
    ext a
    simp only [Fin.zero_eta, Function.update_self, covariantDeriv, gaugeDeriv,
      gaugeBracket_add_right, Pi.add_apply, map_add]
    abel
  map_update_smul' _ i r x := by
    fin_cases i
    ext a
    simp only [Fin.zero_eta, Function.update_self, covariantDeriv, gaugeDeriv,
      gaugeBracket_smul_right, Pi.add_apply, Pi.smul_apply, map_smul, smul_add]
  map_eq_zero_of_eq' _ i j _ hne := by fin_cases i; fin_cases j; exact absurd rfl hne

/-- Second BRST variation `s² A` of a Yang–Mills gauge connection as a ghost-number-2
alternating map:
`(s² A)(u, v) = ∂(-[u, v]) + ([s A(u), v] - [s A(v), u]) + [A, -[u, v]]`. -/
def brstGaugeSq {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (D : GaugeFieldAlgebra C) (A : Fin d → C) :
    (Fin d → C) [⋀^Fin 2]→ₗ[ℝ] (Fin d → C) where
  toFun u :=
    gaugeDeriv D (-gaugeBracket L (u 0) (u 1)) +
      (gaugeBracket L (brstGauge L D A ![u 0]) (u 1) -
        gaugeBracket L (brstGauge L D A ![u 1]) (u 0)) +
      gaugeBracket L A (-gaugeBracket L (u 0) (u 1))
  map_update_add' m i x y := by
    have h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have hD_add : ∀ a b : Fin d → C, gaugeDeriv D (a + b) = gaugeDeriv D a + gaugeDeriv D b :=
      fun a b => by ext k; simp [gaugeDeriv, map_add]
    have hD_neg : ∀ a : Fin d → C, gaugeDeriv D (-a) = -gaugeDeriv D a :=
      fun a => by ext k; simp [gaugeDeriv, map_neg]
    have hB_neg : ∀ a b : Fin d → C, gaugeBracket L a (-b) = -gaugeBracket L a b :=
      fun a b => by simpa using gaugeBracket_smul_right L (-1) a b
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        brstGauge, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        covariantDeriv, gaugeBracket_add_left, gaugeBracket_add_right,
        hD_neg, hD_add, hB_neg, neg_add]
      abel
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        brstGauge, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        covariantDeriv, gaugeBracket_add_left, gaugeBracket_add_right,
        hD_neg, hD_add, hB_neg, neg_add]
      abel
  map_update_smul' m i r x := by
    have h10 : (1 : Fin 2) ≠ 0 := Fin.ne_of_val_ne (by decide)
    have h01 : (0 : Fin 2) ≠ 1 := Fin.ne_of_val_ne (by decide)
    have hD_smul : ∀ a : Fin d → C, gaugeDeriv D (r • a) = r • gaugeDeriv D a :=
      fun a => by ext k; simp [gaugeDeriv, map_smul]
    have hD_neg : ∀ a : Fin d → C, gaugeDeriv D (-a) = -gaugeDeriv D a :=
      fun a => by ext k; simp [gaugeDeriv, map_neg]
    have hB_neg : ∀ a b : Fin d → C, gaugeBracket L a (-b) = -gaugeBracket L a b :=
      fun a b => by simpa using gaugeBracket_smul_right L (-1) a b
    fin_cases i
    · simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        brstGauge, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        covariantDeriv, gaugeBracket_smul_left, gaugeBracket_smul_right,
        hD_neg, hD_smul, hB_neg, smul_add, smul_sub, smul_neg]
      rw [← smul_add, gaugeBracket_smul_left]
    · simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        brstGauge, AlternatingMap.coe_mk, MultilinearMap.coe_mk, Matrix.cons_val_zero,
        covariantDeriv, gaugeBracket_smul_right,
        hD_neg, hD_smul, hB_neg, smul_add, smul_sub, smul_neg]
      rw [← smul_add, gaugeBracket_smul_left]
  map_eq_zero_of_eq' m i j hij hne := by
    have hD_zero : gaugeDeriv D (0 : Fin d → C) = 0 := by ext k; simp [gaugeDeriv]
    have hB_zero : ∀ a : Fin d → C, gaugeBracket L a 0 = 0 := fun a => by
      simpa using gaugeBracket_smul_right L 0 a 0
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one] at hij hne
    · exact absurd rfl hne
    · simp [hij, gaugeBracket_self, hD_zero, hB_zero]
    · simp [← hij, gaugeBracket_self, hD_zero, hB_zero]
    · exact absurd rfl hne

/-- **Exact BRST Nilpotency on Yang–Mills Gauge Connections (`s² A = 0`).**
Follows from the exact cancellation between `∂(s c) = -∂[c, c]` (via the derivation Leibniz rule)
and `[∂ c, c]`, together with the Lie algebra Jacobi identity for `[[A, c], c] + [A, [c, c]]`. -/
theorem brst_nilpotent_gauge {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (D : GaugeFieldAlgebra C) (A : Fin d → C) :
    brstGaugeSq L D A = 0 := by
  ext u c
  change (gaugeDeriv D (-gaugeBracket L (u 0) (u 1)) +
      (gaugeBracket L (covariantDeriv L D A (u 0)) (u 1) -
        gaugeBracket L (covariantDeriv L D A (u 1)) (u 0)) +
      gaugeBracket L A (-gaugeBracket L (u 0) (u 1))) c = 0
  have hD_neg : gaugeDeriv D (-gaugeBracket L (u 0) (u 1)) =
      -(gaugeBracket L (gaugeDeriv D (u 0)) (u 1) +
        gaugeBracket L (u 0) (gaugeDeriv D (u 1))) := by
    rw [← gaugeDeriv_gaugeBracket L D (u 0) (u 1)]
    ext a; simp [gaugeDeriv, map_neg]
  have h1 : gaugeBracket L (covariantDeriv L D A (u 0)) (u 1) =
      gaugeBracket L (gaugeDeriv D (u 0)) (u 1) +
        gaugeBracket L (gaugeBracket L A (u 0)) (u 1) :=
    gaugeBracket_add_left L _ _ _
  have h2 : gaugeBracket L (covariantDeriv L D A (u 1)) (u 0) =
      gaugeBracket L (gaugeDeriv D (u 1)) (u 0) +
        gaugeBracket L (gaugeBracket L A (u 1)) (u 0) :=
    gaugeBracket_add_left L _ _ _
  have hanti1 : -gaugeBracket L (gaugeDeriv D (u 1)) (u 0) =
      gaugeBracket L (u 0) (gaugeDeriv D (u 1)) := by
    rw [gaugeBracket_antisymm L (gaugeDeriv D (u 1)) (u 0), neg_neg]
  have hanti2 : -gaugeBracket L (gaugeBracket L A (u 1)) (u 0) =
      gaugeBracket L (gaugeBracket L (u 1) A) (u 0) := by
    rw [gaugeBracket_antisymm L A (u 1)]
    have h := gaugeBracket_smul_left L (-1) (gaugeBracket L (u 1) A) (u 0)
    simpa using congrArg Neg.neg h
  have hanti3 : gaugeBracket L A (-gaugeBracket L (u 0) (u 1)) =
      gaugeBracket L (gaugeBracket L (u 0) (u 1)) A := by
    rw [gaugeBracket_antisymm L A (-gaugeBracket L (u 0) (u 1))]
    have h := gaugeBracket_smul_left L (-1) (gaugeBracket L (u 0) (u 1)) A
    simpa using congrArg Neg.neg h
  have htotal :
      gaugeDeriv D (-gaugeBracket L (u 0) (u 1)) +
        (gaugeBracket L (covariantDeriv L D A (u 0)) (u 1) -
          gaugeBracket L (covariantDeriv L D A (u 1)) (u 0)) +
        gaugeBracket L A (-gaugeBracket L (u 0) (u 1)) =
      gaugeBracket L (gaugeBracket L A (u 0)) (u 1) +
        gaugeBracket L (gaugeBracket L (u 0) (u 1)) A +
        gaugeBracket L (gaugeBracket L (u 1) A) (u 0) := by
    rw [hD_neg, h1, h2, sub_eq_add_neg, neg_add, neg_add, hanti1, hanti2, hanti3]
    abel
  rw [htotal, gaugeBracket_jacobi L A (u 0) (u 1)]
  rfl

/-- Antighost–auxiliary (Nakanishi–Lautrup) doublet `(c̄, B)` forming a contractible BRST pair
with `s c̄ = B` and `s B = 0`. -/
structure BRSTQuartetField (V : Type*) where
  /-- Antighost field `c̄` (ghost number `-1`). -/
  cBar : V
  /-- Nakanishi–Lautrup auxiliary field `B` (ghost number `0`). -/
  auxB : V

/-- BRST differential on the antighost field: `s c̄ = B`. -/
def brstAntighost {V : Type*} (q : BRSTQuartetField V) : V := q.auxB

/-- BRST differential on the Nakanishi–Lautrup auxiliary field: `s B = 0`. -/
def brstAux {V : Type*} [Zero V] (_q : BRSTQuartetField V) : V := 0

/-- **Exact BRST Nilpotency on the Antighost Field (`s² c̄ = s B = 0`).** -/
theorem brst_nilpotent_antighost {V : Type*} [Zero V] (q : BRSTQuartetField V) :
    brstAux ⟨q.cBar, brstAntighost q⟩ = 0 := rfl

/-- **Exact BRST Nilpotency on the Nakanishi–Lautrup Auxiliary Field (`s² B = 0`).** -/
theorem brst_nilpotent_aux {V : Type*} [Zero V] (q : BRSTQuartetField V) :
    brstAux ⟨q.cBar, brstAux q⟩ = 0 := rfl

/-- Abstract graded BRST action on a gauge-fixing fermion `Ψ = ⟨c̄, G⟩` pairing an antighost `c̄`
(ghost number `-1`) with a ghost-number-0 gauge-fixing functional `G` whose BRST variations
`(s G, s² G)` satisfy `s² G = 0`.
Here `s Ψ = ⟨B, G⟩ - ⟨c̄, s G⟩`, and applying `s` a second time gives
`s (s Ψ) = ⟨s B, G⟩ + ⟨B, s G⟩ - ⟨s c̄, s G⟩ + ⟨c̄, s² G⟩`. -/
structure GaugeFixingFermion (V : Type*) [AddCommGroup V] [Module ℝ V] where
  /-- Bilinear field pairing `⟨·, ·⟩ : V →ₗ[ℝ] V →ₗ[ℝ] ℝ`. -/
  pair : V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  /-- Antighost–auxiliary pair `(c̄, B)`. -/
  quartet : BRSTQuartetField V
  /-- Gauge-fixing functional `G(A, B)` (ghost number `0`). -/
  G : V
  /-- First BRST variation `s G` (evaluated on a ghost argument `u`). -/
  sG : V
  /-- Second BRST variation `s² G` (evaluated on `(u, v)`). -/
  s2G : V
  /-- Nilpotency of `s` on the gauge-fixing functional `G`: `s² G = 0`. -/
  s2G_zero : s2G = 0

/-- The BRST-exact gauge-fixing + Faddeev–Popov ghost action `s Ψ = ⟨B, G⟩ - ⟨c̄, s G⟩`. -/
def brstGaugeFixingAction {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ψ : GaugeFixingFermion V) : ℝ :=
  Ψ.pair Ψ.quartet.auxB Ψ.G - Ψ.pair Ψ.quartet.cBar Ψ.sG

/-- Second BRST variation `s (s Ψ)` of a gauge-fixing fermion `Ψ = ⟨c̄, G⟩`:
by the graded Leibniz rule (`s` odd, `c̄` odd, `B` even),
`s (s Ψ) = ⟨s B, G⟩ + ⟨B, s G⟩ - ⟨s c̄, s G⟩ + ⟨c̄, s² G⟩`. -/
def brstGaugeFixingActionVar {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ψ : GaugeFixingFermion V) : ℝ :=
  Ψ.pair (brstAux Ψ.quartet) Ψ.G + Ψ.pair Ψ.quartet.auxB Ψ.sG -
    Ψ.pair (brstAntighost Ψ.quartet) Ψ.sG + Ψ.pair Ψ.quartet.cBar Ψ.s2G

/-- **BRST-Exact Gauge-Fixing Invariance Theorem (`s (s Ψ) = 0`).**
For any gauge-fixing fermion `Ψ = ⟨c̄, G⟩` with `s² G = 0`, the gauge-fixing + ghost action
`S_GF + S_ghost = s Ψ` is identically BRST-invariant. -/
theorem brst_exact_gauge_fixing_invariant {V : Type*} [AddCommGroup V] [Module ℝ V]
    (Ψ : GaugeFixingFermion V) :
    brstGaugeFixingActionVar Ψ = 0 := by
  unfold brstGaugeFixingActionVar brstAux brstAntighost
  rw [Ψ.s2G_zero, map_zero, map_zero, LinearMap.zero_apply, zero_add, sub_self, add_zero]

/-- **BRST Invariance of the Effective Yang–Mills Action (`S_eff = S_YM + s Ψ`).**
If the classical Yang–Mills action is gauge/BRST-invariant (`s S_YM = 0`), then the full
gauge-fixed quantum action `S_eff = S_YM + s Ψ` is BRST-invariant (`s S_eff = 0`). -/
theorem brst_invariance_effective_action {V : Type*} [AddCommGroup V] [Module ℝ V]
    (sSYM : ℝ) (hYM : sSYM = 0) (Ψ : GaugeFixingFermion V) :
    sSYM + brstGaugeFixingActionVar Ψ = 0 := by
  rw [hYM, brst_exact_gauge_fixing_invariant Ψ, add_zero]

/-- **Lorenz / `R_ξ` Gauge-Fixing Fermion Expansion.**
Taking `G(A, B) = ∂ A + (ξ / 2) • B` (so `s G = ∂(D_A c) = M_FP(A) c`, since `s B = 0`)
and `s² G = ∂(s² A) = 0` (by `brst_nilpotent_gauge`), the BRST-exact action `s Ψ` equals
`⟨B, ∂ A⟩ + (ξ / 2) ⟨B, B⟩ - ⟨c̄, M_FP(A) c⟩`, explicitly unifying the `R_ξ` gauge-fixing term
and the Faddeev–Popov ghost action. -/
theorem brst_rxi_lorenz_expansion {d : ℕ} {C : Type*} [CommRing C] [Algebra ℝ C]
    (L : LieAlgebraData d) (D : GaugeFieldAlgebra C)
    (pair : (Fin d → C) →ₗ[ℝ] (Fin d → C) →ₗ[ℝ] ℝ)
    (q : BRSTQuartetField (Fin d → C)) (A u : Fin d → C) (ξ : ℝ) :
    let Ψ : GaugeFixingFermion (Fin d → C) :=
      { pair := pair
        quartet := q
        G := gaugeDeriv D A + (ξ / 2) • q.auxB
        sG := faddeevPopovOp L D A u
        s2G := gaugeDeriv D (brstGaugeSq L D A ![u, u])
        s2G_zero := by rw [brst_nilpotent_gauge L D A]; ext a; simp [gaugeDeriv] }
    brstGaugeFixingAction Ψ =
      pair q.auxB (gaugeDeriv D A) + (ξ / 2) * pair q.auxB q.auxB -
        pair q.cBar (faddeevPopovOp L D A u) := by
  dsimp only [brstGaugeFixingAction]
  rw [map_add, map_smul, smul_eq_mul]

end SovietLean.FaddeevPopov1967
