module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Ya. B. Zel'dovich (1970), *Gravitational instability: An approximate theory for large density perturbations*

Entry: `entries/high-energy/1970-zeldovich-gravitational-instability/`.

This module formalizes the mathematical core of Ya. B. Zel'dovich's landmark 1970 paper
(*Astronomy and Astrophysics* **5** (1970), 84–89; Russian version: *Astrofizika* **6** (1970),
319–335), introducing the **Zel'dovich approximation** and **Zel'dovich pancakes** for nonlinear
cosmological structure formation:

1. **3D Zel'dovich Lagrangian Mapping, Deformation Tensor, and Exact Pancake Density Formula
   (1970, Eqs. (1)–(7)):**
   - Comoving Jacobian matrix `J(b, H) = 1 - b • H` and its determinant `zeldovichJacobian b H`
     for a symmetric `3 × 3` deformation matrix `H` (`H.IsHermitian`, representing the Hessian
     `∂²Φ/∂q_i∂q_j` of the initial velocity potential).
   - **Exact Eigenvalue Product Formula (`zeldovich_jacobian_eigenvalues`)**:
     `det (1 - b • H) = ∏ i : Fin 3, (1 - b * λ_i)` via the real spectral theorem, together with
     the trace identity `H.trace = ∑ i, λ_i` and cubic characteristic expansion.
   - **Zel'dovich Density Formula (`zeldovichDensity`, `zeldovichMatrixDensity`)**:
     positivity before first shell crossing (`zeldovich_density_pos`,
     `zeldovich_jacobian_pos_of_lt_crit`), exact **Linear Perturbation Recovery**
     `(ρ(b)/ρ̄ - 1)/b → λ₁ + λ₂ + λ₃ = Tr(H)` as `b → 0` (`zeldovich_linear_limit`,
     `zeldovich_matrix_linear_limit`).
   - **Zel'dovich Pancake Blow-Up & Generic 2D Sheet Collapse Theorem
     (`zeldovich_pancake_blowup`, `zeldovich_sheet_collapse`)**:
     When `λ₁ > 0` is the unique largest eigenvalue (`λ₁ > λ₂ ≥ λ₃`), at the critical growth time
     `b_c = 1 / λ₁`, the Jacobian is strictly positive and invertible on `[0, b_c)`, the density
     diverges to `+∞` as `b → b_c⁻`, the two transverse eigenvalues `1 - b_c λ₂, 1 - b_c λ₃`
     remain strictly positive, `rank(1 - b_c • H) = 2`, and the kernel is 1-dimensional, spanned
     by the principal eigenvector `v₀` — collapsing a 3D volume element into a 2D **Zel'dovich
     pancake (sheet)** rather than a 1D filament or 0D point.
   - **Void Asymptotics (`zeldovich_void_no_crossing`, `zeldovich_void_tendsto_zero`,
     `zeldovich_void_cubic_decay`)**:
     When all `λ_i ≤ 0`, no shell crossing ever occurs (`0 < ρ(b) ≤ ρ̄` for all `b ≥ 0`); when
     all `λ_i < 0`, `ρ(b)/ρ̄ → 0` as `b → ∞` with exact `O(b⁻³)` decay.

2. **Global Invertibility in 1D & Exact 1D Solution of Full Nonlinear Cosmological Euler–Poisson
   Equations (1970, §2):**
   - **Global 1D Diffeomorphism Before Shell Crossing (`zeldovich1d_strictMono_bijective`)**:
     For `r(q) = q - b ψ(q)` with `∀ q, ψ'(q) ≤ M` and `0 ≤ b`, `b M < 1`, the map `q ↦ r(q)`
     is strictly increasing and bijective on `ℝ` with derivative `∂r/∂q ≥ 1 - b M > 0`.
   - **Exact 1D Continuity Equation (`zeldovich1d_continuity_exact`,
     `zeldovich1d_eulerian_continuity_exact`)**:
     Along every particle trajectory `q = const`, `ρ(q, t) a(t)³ (1 - b(t) ψ'(q))` has derivative
     `0`, and in Eulerian comoving coordinates `(r, t)`,
     `∂ρ/∂t + 3 H ρ + (1/a) ∂(ρ u_pec)/∂r = 0` holds identically.
   - **Exact 1D Euler Momentum Equation (`zeldovich1d_euler_exact`,
     `zeldovich1d_peculiar_euler_exact`)**:
     Whenever `b(t)` solves the linear cosmological growth ODE
     `a b'' + 2 a' b' = 4 π G ρ̄ a b`, the physical trajectory `x(q, t) = a(t)(q - b(t) ψ(q))`
     solves `∂²x/∂t² = (a''/a) x + g` and the peculiar velocity solves `du_pec/dt + H u_pec = g`
     identically.
   - **Exact 1D Poisson Equation (`zeldovich1d_poisson_exact`)**:
     `(1/a) ∂g/∂r = -4 π G (ρ - ρ̄)` holds identically in Eulerian coordinates before shell
     crossing.
   - **Einstein–de Sitter Exact Power-Law Growth Modes (`einstein_de_sitter_growth_mode`)**:
     For `a(t) = (t / t₀)^(2/3)` and `4 π G ρ̄(t) = 2 / (3 t²)`, both `b_+(t) = (t / t₀)^(2/3)`
     (growing mode) and `b_-(t) = (t / t₀)^(-1)` (decaying mode) solve the linear growth ODE
     identically, and `ρ̄(t) a(t)³` is constant.

3. **Burgers / Adhesion Limit & Velocity-Potential Convexity:**
   - **Exact Inviscid Burgers Equation (`zeldovich1d_inviscid_burgers`)**:
     In rescaled time `b`, the Eulerian velocity `v_b(r, b) = -ψ(q(r, b))` solves
     `∂v_b/∂b + v_b ∂v_b/∂r = 0` before shell crossing, is constant along characteristics
     (`zeldovich1d_characteristics_const`), and develops a gradient singularity `-M/(1 - b M) → -∞`
     at shell crossing (`zeldovich1d_burgers_gradient_blowup`).
   - **Velocity-Potential Convexity & Action Principle (`zeldovich1d_potential_strictConvex`,
     `zeldovich1d_action_unique_minimizer`)**:
     Before shell crossing, the modified potential `S(q) = q²/2 - b Φ(q)` is strictly convex on
     `ℝ` with derivative `S'(q) = q - b ψ(q)`, so for every Eulerian position `r` the adhesion
     action `q ↦ q²/2 - b Φ(q) - r q` has a unique global minimizer at the Lagrangian coordinate
     `q` with `q - b ψ(q) = r`.
-/

open scoped Matrix BigOperators Topology
open Matrix Filter

@[expose] public section

noncomputable section

namespace SovietLean.Zeldovich1970

/-! ### Auxiliary lemmas for real symmetric (`IsHermitian`) matrices -/

private lemma real_hermitian_conj_diag {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ * H *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) =
      Matrix.diagonal hH.eigenvalues := by
  have h := hH.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma real_eigenvectorUnitary_mul_conjTranspose {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ = 1 := by
  have h := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma real_eigenvectorUnitary_conjTranspose_mul {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)ᴴ *
      (hH.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have h := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using h

/-! ### Section 1: 3D Zel'dovich Lagrangian Mapping, Deformation Tensor, and Pancake Density -/

/-- The `3 × 3` comoving Zel'dovich Jacobian matrix `J(b, H) = I - b H`, where `b = b(t)` is the
cosmological growing-mode amplitude and `H = ∂²Φ/∂q_i∂q_j` is the symmetric deformation tensor. -/
def zeldovichMatrix (b : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 - b • H

/-- The comoving Zel'dovich Jacobian determinant `det(I - b H)`. -/
def zeldovichJacobian (b : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (zeldovichMatrix b H).det

/-- Zel'dovich density formula in principal-axis eigenvalues `(λ₁, λ₂, λ₃)`:
`ρ(b) = ρ̄ / ((1 - b λ₁)(1 - b λ₂)(1 - b λ₃))` (Zel'dovich 1970, Eq. (5)). -/
def zeldovichDensity (rhoBar b lam₁ lam₂ lam₃ : ℝ) : ℝ :=
  rhoBar / ((1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃))

/-- Zel'dovich density formula directly from the `3 × 3` deformation matrix `H`:
`ρ(b) = ρ̄ / det(I - b H)`. -/
def zeldovichMatrixDensity (rhoBar b : ℝ) (H : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  rhoBar / zeldovichJacobian b H

/-- Orthogonal diagonalization of the Zel'dovich Jacobian matrix `I - b H`. -/
lemma zeldovichMatrix_conj_diag (b : ℝ) {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsHermitian) :
    (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)ᴴ * zeldovichMatrix b H *
      (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.diagonal (fun i => 1 - b * hH.eigenvalues i) := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hUU : Uᴴ * U = 1 := real_eigenvectorUnitary_conjTranspose_mul hH
  have hdiag : Uᴴ * H * U = Matrix.diagonal hH.eigenvalues := real_hermitian_conj_diag hH
  calc
    Uᴴ * (1 - b • H) * U = Uᴴ * U - b • (Uᴴ * H * U) := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_smul, Matrix.smul_mul]
    _ = 1 - b • Matrix.diagonal hH.eigenvalues := by rw [hUU, hdiag]
    _ = Matrix.diagonal (fun i => 1 - b * hH.eigenvalues i) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]

/-- **Exact Eigenvalue Product Formula (Zel'dovich 1970, Eqs. (3)–(5)):**
For any symmetric `3 × 3` deformation tensor `H`, the comoving Jacobian determinant factors
exactly over the principal deformation eigenvalues `λ_i = hH.eigenvalues i`:
`det(I - b H) = ∏ i : Fin 3, (1 - b λ_i)`. -/
theorem zeldovich_jacobian_eigenvalues (b : ℝ) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsHermitian) :
    zeldovichJacobian b H = ∏ i : Fin 3, (1 - b * hH.eigenvalues i) := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hUU : Uᴴ * U = 1 := real_eigenvectorUnitary_conjTranspose_mul hH
  have hdetU : Uᴴ.det * U.det = 1 := by
    rw [← Matrix.det_mul, hUU, Matrix.det_one]
  have hconj := congrArg Matrix.det (zeldovichMatrix_conj_diag b hH)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hconj
  have hmul : Uᴴ.det * (zeldovichMatrix b H).det * U.det = (zeldovichMatrix b H).det := by
    calc
      Uᴴ.det * (zeldovichMatrix b H).det * U.det
          = (Uᴴ.det * U.det) * (zeldovichMatrix b H).det := by ring
      _ = (zeldovichMatrix b H).det := by rw [hdetU, one_mul]
  rw [hmul] at hconj
  exact hconj

/-- The matrix density formula agrees with the principal-axis density formula `zeldovichDensity`. -/
theorem zeldovichMatrixDensity_eq_eigenvalues (rhoBar b : ℝ) {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsHermitian) :
    zeldovichMatrixDensity rhoBar b H =
      zeldovichDensity rhoBar b (hH.eigenvalues 0) (hH.eigenvalues 1) (hH.eigenvalues 2) := by
  unfold zeldovichMatrixDensity zeldovichDensity
  rw [zeldovich_jacobian_eigenvalues b hH, Fin.prod_univ_three]

/-- Trace of the symmetric deformation matrix equals the sum of its three eigenvalues
(`Tr(H) = λ₁ + λ₂ + λ₃ = ΔΦ`). -/
theorem zeldovich_trace_eigenvalues {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsHermitian) :
    H.trace = hH.eigenvalues 0 + hH.eigenvalues 1 + hH.eigenvalues 2 := by
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  have hUU : U * Uᴴ = 1 := real_eigenvectorUnitary_mul_conjTranspose hH
  have hdiag : Uᴴ * H * U = Matrix.diagonal hH.eigenvalues := real_hermitian_conj_diag hH
  have htr : (Uᴴ * H * U).trace = H.trace := by
    calc
      (Uᴴ * H * U).trace = (U * (Uᴴ * H)).trace := Matrix.trace_mul_comm (Uᴴ * H) U
      _ = ((U * Uᴴ) * H).trace := by rw [Matrix.mul_assoc]
      _ = H.trace := by rw [hUU, Matrix.one_mul]
  rw [← htr, hdiag, Matrix.trace_diagonal, Fin.sum_univ_three]

/-- Positivity of the Zel'dovich density before first shell crossing (`b * λ_i < 1` for all `i`). -/
theorem zeldovich_density_pos {rhoBar b lam₁ lam₂ lam₃ : ℝ} (hrho : 0 < rhoBar)
    (h₁ : b * lam₁ < 1) (h₂ : b * lam₂ < 1) (h₃ : b * lam₃ < 1) :
    0 < zeldovichDensity rhoBar b lam₁ lam₂ lam₃ := by
  unfold zeldovichDensity
  have hpos : 0 < (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃) :=
    mul_pos (mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)) (sub_pos.mpr h₃)
  exact div_pos hrho hpos

/-- Positivity and invertibility of the `3 × 3` Zel'dovich Jacobian matrix before first shell
crossing. -/
theorem zeldovich_jacobian_pos_of_lt_crit {b : ℝ} {H : Matrix (Fin 3) (Fin 3) ℝ}
    (hH : H.IsHermitian) (hlt : ∀ i : Fin 3, b * hH.eigenvalues i < 1) :
    0 < zeldovichJacobian b H ∧ IsUnit (zeldovichMatrix b H) := by
  have hpos : 0 < zeldovichJacobian b H := by
    rw [zeldovich_jacobian_eigenvalues b hH]
    exact Finset.prod_pos fun i _ => sub_pos.mpr (hlt i)
  refine ⟨hpos, ?_⟩
  rw [Matrix.isUnit_iff_isUnit_det]
  exact isUnit_iff_ne_zero.mpr (ne_of_gt hpos)

/-- **Linear Perturbation Recovery (Zel'dovich 1970, Eq. (6)):**
As `b → 0`, the nonlinear density contrast `(ρ(b)/ρ̄ - 1) / b` converges to the linear divergence
`λ₁ + λ₂ + λ₃` (matching linear Jeans–Lifshitz perturbation theory `δ = b(t) ΔΦ`). -/
theorem zeldovich_linear_limit {rhoBar : ℝ} (hrho : rhoBar ≠ 0) (lam₁ lam₂ lam₃ : ℝ) :
    Tendsto (fun b => (zeldovichDensity rhoBar b lam₁ lam₂ lam₃ / rhoBar - 1) / b)
      (nhdsWithin 0 {0}ᶜ) (nhds (lam₁ + lam₂ + lam₃)) := by
  let D : ℝ → ℝ := fun b => (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃)
  have hD1 : HasDerivAt (fun b => 1 - b * lam₁) (-lam₁) 0 := by
    have h := (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).mul_const lam₁)
    exact h.congr_deriv (by ring)
  have hD2 : HasDerivAt (fun b => 1 - b * lam₂) (-lam₂) 0 := by
    have h := (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).mul_const lam₂)
    exact h.congr_deriv (by ring)
  have hD3 : HasDerivAt (fun b => 1 - b * lam₃) (-lam₃) 0 := by
    have h := (hasDerivAt_const 0 (1 : ℝ)).sub ((hasDerivAt_id 0).mul_const lam₃)
    exact h.congr_deriv (by ring)
  have hD : HasDerivAt D (-(lam₁ + lam₂ + lam₃)) 0 := by
    have h12 : HasDerivAt (fun b => (1 - b * lam₁) * (1 - b * lam₂)) (-(lam₁ + lam₂)) 0 := by
      have h := hD1.mul hD2
      convert h using 1
      ring
    have h123 := h12.mul hD3
    convert h123 using 1
    ring
  have hD0 : D 0 ≠ 0 := by simp [D]
  have hinv : HasDerivAt (fun b => (D b)⁻¹) (lam₁ + lam₂ + lam₃) 0 := by
    have h := hD.inv hD0
    convert h using 1
    simp [D]
  have htend := (hasDerivAt_iff_tendsto_slope).mp hinv
  have hDinv0 : (D 0)⁻¹ = 1 := by simp [D]
  refine htend.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  have hb0 : b ≠ 0 := hb
  simp only [slope_def_field, sub_zero, hDinv0, zeldovichDensity, D]
  field_simp [hrho, hb0]

/-- Matrix form of linear perturbation recovery: `(ρ(b)/ρ̄ - 1)/b → Tr(H) = ΔΦ` as `b → 0`. -/
theorem zeldovich_matrix_linear_limit {rhoBar : ℝ} (hrho : rhoBar ≠ 0)
    {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsHermitian) :
    Tendsto (fun b => (zeldovichMatrixDensity rhoBar b H / rhoBar - 1) / b)
      (nhdsWithin 0 {0}ᶜ) (nhds H.trace) := by
  rw [zeldovich_trace_eigenvalues hH]
  have h := zeldovich_linear_limit hrho (hH.eigenvalues 0) (hH.eigenvalues 1) (hH.eigenvalues 2)
  refine h.congr fun b => ?_
  rw [zeldovichMatrixDensity_eq_eigenvalues rhoBar b hH]

/-- **Zel'dovich Pancake Density Blow-Up (Zel'dovich 1970, §1):**
If `λ₁ > 0` is the unique largest eigenvalue (`λ₁ > λ₂ ≥ λ₃`), then as the growth factor `b`
approaches the critical pancake time `b_c = 1 / λ₁` from below, the density diverges to `+∞`. -/
theorem zeldovich_pancake_blowup {rhoBar lam₁ lam₂ lam₃ : ℝ}
    (hrho : 0 < rhoBar) (h₁ : 0 < lam₁) (h₂ : lam₂ < lam₁) (h₃ : lam₃ ≤ lam₂) :
    Tendsto (fun b => zeldovichDensity rhoBar b lam₁ lam₂ lam₃)
      (nhdsWithin (1 / lam₁) (Set.Iio (1 / lam₁))) atTop := by
  set bc : ℝ := 1 / lam₁
  let D : ℝ → ℝ := fun b => (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃)
  have hD_cont : Continuous D := by
    unfold D; fun_prop
  have hD_bc : D bc = 0 := by
    simp [D, bc, inv_mul_cancel₀ (ne_of_gt h₁)]
  have hD_tendsto_zero : Tendsto D (nhdsWithin bc (Set.Iio bc)) (nhds 0) := by
    rw [← hD_bc]
    exact (hD_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hD_pos_ev : ∀ᶠ b in nhdsWithin bc (Set.Iio bc), 0 < D b := by
    have hmem : Set.Ioo (0 : ℝ) bc ∈ nhdsWithin bc (Set.Iio bc) := by
      have hbc_pos : 0 < bc := div_pos one_pos h₁
      exact Ioo_mem_nhdsLT hbc_pos
    filter_upwards [hmem] with b hb
    have hb_pos : 0 < b := hb.1
    have hb_lt : b < bc := hb.2
    have hlt1 : b * lam₁ < 1 := by
      calc b * lam₁ < bc * lam₁ := mul_lt_mul_of_pos_right hb_lt h₁
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt h₁)
    have hlt2 : b * lam₂ < 1 := by
      calc b * lam₂ < b * lam₁ := mul_lt_mul_of_pos_left h₂ hb_pos
        _ < 1 := hlt1
    have hlt3 : b * lam₃ < 1 := by
      calc b * lam₃ ≤ b * lam₂ := mul_le_mul_of_nonneg_left h₃ (le_of_lt hb_pos)
        _ < 1 := hlt2
    exact mul_pos (mul_pos (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)) (sub_pos.mpr hlt3)
  have hD_nhdsGT : Tendsto D (nhdsWithin bc (Set.Iio bc)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within D hD_tendsto_zero hD_pos_ev
  have hinv_top : Tendsto (fun b => (D b)⁻¹) (nhdsWithin bc (Set.Iio bc)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hD_nhdsGT
  have hmul_top : Tendsto (fun b => rhoBar * (D b)⁻¹) (nhdsWithin bc (Set.Iio bc)) atTop :=
    Filter.Tendsto.const_mul_atTop hrho hinv_top
  refine hmul_top.congr fun b => ?_
  simp [zeldovichDensity, D, div_eq_mul_inv]

/-- Auxiliary lemma: for any diagonal `3 × 3` matrix `diag d` with exactly one zero entry `d i₀ = 0`
and two nonzero entries `d j ≠ 0` (`j ≠ i₀`), the range has dimension `2` and the kernel has
dimension `1`. -/
private lemma rank_diagonal_one_zero {d : Fin 3 → ℝ} {i₀ : Fin 3}
    (hzero : d i₀ = 0) (hnz : ∀ j : Fin 3, j ≠ i₀ → d j ≠ 0) :
    (Matrix.diagonal d).rank = 2 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.diagonal d).mulVecLin) = 1 := by
  set L := (Matrix.diagonal d).mulVecLin
  have hker_eq : LinearMap.ker L = Submodule.span ℝ {Pi.single i₀ (1 : ℝ)} := by
    ext v
    simp only [LinearMap.mem_ker, L, Matrix.mulVecLin_apply, Submodule.mem_span_singleton]
    constructor
    · intro hv
      refine ⟨v i₀, ?_⟩
      ext j
      by_cases hj : j = i₀
      · subst hj; simp
      · have hvj : d j * v j = 0 := by
          have := congrFun hv j
          simpa [Matrix.mulVec_diagonal] using this
        have hvj0 : v j = 0 := (mul_eq_zero.mp hvj).resolve_left (hnz j hj)
        simp [Pi.single_eq_of_ne hj, hvj0]
    · rintro ⟨c, rfl⟩
      ext j
      rw [Matrix.mulVec_diagonal]
      by_cases hj : j = i₀
      · subst hj; simp [hzero]
      · simp [Pi.single_eq_of_ne hj]
  have hne : (Pi.single i₀ (1 : ℝ) : Fin 3 → ℝ) ≠ 0 := by
    intro h
    have := congrFun h i₀
    simp at this
  have hker_dim : Module.finrank ℝ (LinearMap.ker L) = 1 := by
    rw [hker_eq, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
  rw [hfin, hker_dim] at hrn
  have hrank : (Matrix.diagonal d).rank = 2 := by
    change Module.finrank ℝ (LinearMap.range L) = 2
    omega
  exact ⟨hrank, hker_dim⟩

/-- **Generic 2D Sheet (Zel'dovich Pancake) Collapse Theorem (Zel'dovich 1970, §1):**
Suppose the symmetric `3 × 3` deformation matrix `H` has a unique strictly positive largest
eigenvalue `λ_{i₀} > 0` (`∀ j ≠ i₀, λ_j < λ_{i₀}`). Set the critical growth time
`b_c = 1 / λ_{i₀}` and let `v₀ = hH.eigenvectorBasis i₀` be the principal unit eigenvector. Then:
1. For all `b ∈ [0, b_c)`, `zeldovichJacobian b H > 0` and `J(b, H) = I - b H` is invertible.
2. At `b = b_c`, the two transverse eigenvalues `1 - b_c λ_j` (`j ≠ i₀`) remain strictly positive.
3. At `b = b_c`, `zeldovichJacobian b_c H = 0`, `rank(I - b_c H) = 2`, and the kernel of
   `I - b_c H` is 1-dimensional and spanned by the principal eigenvector `v₀` (compression occurs
   along a single axis into a 2D sheet / pancake, not a 1D filament or 0D point).
4. For any `ρ̄ > 0`, the density `zeldovichMatrixDensity ρ̄ b H → +∞` as `b → b_c⁻`. -/
theorem zeldovich_sheet_collapse {H : Matrix (Fin 3) (Fin 3) ℝ} (hH : H.IsHermitian)
    {i₀ : Fin 3} (hpos : 0 < hH.eigenvalues i₀)
    (hmax : ∀ j : Fin 3, j ≠ i₀ → hH.eigenvalues j < hH.eigenvalues i₀) :
    let bc : ℝ := 1 / hH.eigenvalues i₀
    let v₀ : Fin 3 → ℝ := ⇑(hH.eigenvectorBasis i₀)
    (∀ b ∈ Set.Ico 0 bc, 0 < zeldovichJacobian b H ∧ IsUnit (zeldovichMatrix b H)) ∧
    (∀ j : Fin 3, j ≠ i₀ → 0 < 1 - bc * hH.eigenvalues j) ∧
    zeldovichJacobian bc H = 0 ∧
    (zeldovichMatrix bc H).rank = 2 ∧
    Module.finrank ℝ (LinearMap.ker (zeldovichMatrix bc H).mulVecLin) = 1 ∧
    LinearMap.ker (zeldovichMatrix bc H).mulVecLin = Submodule.span ℝ {v₀} ∧
    (∀ rhoBar > 0, Tendsto (fun b => zeldovichMatrixDensity rhoBar b H)
      (nhdsWithin bc (Set.Iio bc)) atTop) := by
  intro bc v₀
  set U : Matrix (Fin 3) (Fin 3) ℝ := (hH.eigenvectorUnitary : Matrix (Fin 3) (Fin 3) ℝ)
  set d : Fin 3 → ℝ := fun i => 1 - bc * hH.eigenvalues i
  have hUU : U * Uᴴ = 1 := real_eigenvectorUnitary_mul_conjTranspose hH
  have hU'U : Uᴴ * U = 1 := real_eigenvectorUnitary_conjTranspose_mul hH
  have hdi₀ : d i₀ = 0 := by
    simp [d, bc, inv_mul_cancel₀ (ne_of_gt hpos)]
  have htrans : ∀ j : Fin 3, j ≠ i₀ → 0 < d j := by
    intro j hj
    have hlt : bc * hH.eigenvalues j < 1 := by
      have hbc_pos : 0 < bc := div_pos one_pos hpos
      calc bc * hH.eigenvalues j < bc * hH.eigenvalues i₀ :=
            mul_lt_mul_of_pos_left (hmax j hj) hbc_pos
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hpos)
    exact sub_pos.mpr hlt
  -- (1) Positivity & invertibility on [0, bc)
  have h1 : ∀ b ∈ Set.Ico 0 bc, 0 < zeldovichJacobian b H ∧ IsUnit (zeldovichMatrix b H) := by
    intro b hb
    apply zeldovich_jacobian_pos_of_lt_crit hH
    intro j
    have hle : hH.eigenvalues j ≤ hH.eigenvalues i₀ := by
      by_cases hj : j = i₀
      · subst hj; exact le_rfl
      · exact le_of_lt (hmax j hj)
    calc b * hH.eigenvalues j ≤ b * hH.eigenvalues i₀ :=
          mul_le_mul_of_nonneg_left hle hb.1
      _ < bc * hH.eigenvalues i₀ := mul_lt_mul_of_pos_right hb.2 hpos
      _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hpos)
  -- (3a) Determinant vanishes at bc
  have hdet0 : zeldovichJacobian bc H = 0 := by
    rw [zeldovich_jacobian_eigenvalues bc hH]
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) hdi₀
  -- (3b) Rank = 2 and dim ker = 1 via orthogonal similarity Uᴴ * J * U = diag d
  have hconj : Uᴴ * zeldovichMatrix bc H * U = Matrix.diagonal d :=
    zeldovichMatrix_conj_diag bc hH
  have hJ_eq : zeldovichMatrix bc H = U * Matrix.diagonal d * Uᴴ := by
    calc zeldovichMatrix bc H
        = (U * Uᴴ) * zeldovichMatrix bc H * (U * Uᴴ) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = U * (Uᴴ * zeldovichMatrix bc H * U) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * Matrix.diagonal d * Uᴴ := by rw [hconj]
  have hdiag_rk : (Matrix.diagonal d).rank = 2 ∧
      Module.finrank ℝ (LinearMap.ker (Matrix.diagonal d).mulVecLin) = 1 :=
    rank_diagonal_one_zero hdi₀ (fun j hj => ne_of_gt (htrans j hj))
  -- Build the linear equivalence `eU : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ)` from `U`
  let eU : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    LinearEquiv.ofLinearMap U.mulVecLin Uᴴ.mulVecLin
      (LinearMap.ext fun v => by
        change U.mulVec (Uᴴ.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec])
      (LinearMap.ext fun v => by
        change Uᴴ.mulVec (U.mulVec v) = v
        rw [Matrix.mulVec_mulVec, hU'U, Matrix.one_mulVec])
  have hJ_lin : (zeldovichMatrix bc H).mulVecLin =
      eU.toLinearMap.comp ((Matrix.diagonal d).mulVecLin.comp eU.symm.toLinearMap) := by
    refine LinearMap.ext fun v => ?_
    change (zeldovichMatrix bc H).mulVec v = U.mulVec ((Matrix.diagonal d).mulVec (Uᴴ.mulVec v))
    rw [hJ_eq]
    simp [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hrank2 : (zeldovichMatrix bc H).rank = 2 := by
    change Module.finrank ℝ (LinearMap.range (zeldovichMatrix bc H).mulVecLin) = 2
    rw [hJ_lin, LinearMap.range_comp, LinearMap.range_comp]
    have hsurj : LinearMap.range eU.symm.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr eU.symm.surjective
    rw [hsurj, Submodule.map_top, LinearEquiv.finrank_map_eq]
    exact hdiag_rk.1
  have hker1 : Module.finrank ℝ (LinearMap.ker (zeldovichMatrix bc H).mulVecLin) = 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (zeldovichMatrix bc H).mulVecLin
    have hfin : Module.finrank ℝ (Fin 3 → ℝ) = 3 := by simp
    change Module.finrank ℝ (LinearMap.range (zeldovichMatrix bc H).mulVecLin) = 2 at hrank2
    omega
  -- (3c) Principal eigenvector v₀ spans the kernel
  have hv₀_mem : v₀ ∈ LinearMap.ker (zeldovichMatrix bc H).mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    have heig : H.mulVec v₀ = hH.eigenvalues i₀ • v₀ := hH.mulVec_eigenvectorBasis i₀
    simp only [zeldovichMatrix, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, heig,
      smul_smul, bc, div_mul_cancel₀ _ (ne_of_gt hpos), one_smul, sub_self]
  have hv₀_ne : v₀ ≠ 0 := by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i₀
    intro h0
    have h0' : hH.eigenvectorBasis i₀ = 0 := by
      ext j; exact congrFun h0 j
    rw [h0', norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hker_span : LinearMap.ker (zeldovichMatrix bc H).mulVecLin = Submodule.span ℝ {v₀} := by
    symm
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_singleton_le_iff_mem]
      exact hv₀_mem
    · rw [finrank_span_singleton hv₀_ne, hker1]
  -- (4) Density blow-up as b → bc⁻
  have hblow : ∀ rhoBar > 0, Tendsto (fun b => zeldovichMatrixDensity rhoBar b H)
      (nhdsWithin bc (Set.Iio bc)) atTop := by
    intro rhoBar hrho
    -- Permute the three eigenvalues so `λ i₀` is first and the other two are ordered
    let D : ℝ → ℝ := fun b => ∏ i : Fin 3, (1 - b * hH.eigenvalues i)
    have hD_cont : Continuous D := by
      unfold D; fun_prop
    have hD_bc : D bc = 0 := Finset.prod_eq_zero (Finset.mem_univ i₀) hdi₀
    have hD_tendsto_zero : Tendsto D (nhdsWithin bc (Set.Iio bc)) (nhds 0) := by
      rw [← hD_bc]
      exact (hD_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hD_pos_ev : ∀ᶠ b in nhdsWithin bc (Set.Iio bc), 0 < D b := by
      have hmem : Set.Ioo (0 : ℝ) bc ∈ nhdsWithin bc (Set.Iio bc) :=
        Ioo_mem_nhdsLT (div_pos one_pos hpos)
      filter_upwards [hmem] with b hb
      have hjb := (h1 b ⟨le_of_lt hb.1, hb.2⟩).1
      rwa [zeldovich_jacobian_eigenvalues b hH] at hjb
    have hD_nhdsGT : Tendsto D (nhdsWithin bc (Set.Iio bc)) (nhdsWithin 0 (Set.Ioi 0)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within D hD_tendsto_zero hD_pos_ev
    have hmul_top : Tendsto (fun b => rhoBar * (D b)⁻¹)
        (nhdsWithin bc (Set.Iio bc)) atTop :=
      Filter.Tendsto.const_mul_atTop hrho (tendsto_inv_nhdsGT_zero.comp hD_nhdsGT)
    refine hmul_top.congr fun b => ?_
    simp only [zeldovichMatrixDensity, zeldovich_jacobian_eigenvalues b hH, D, div_eq_mul_inv]
  exact ⟨h1, htrans, hdet0, hrank2, hker1, hker_span, hblow⟩

/-- **Void No-Shell-Crossing Theorem:**
In an underdense region with all deformation eigenvalues nonpositive (`λ₁, λ₂, λ₃ ≤ 0`), no shell
crossing ever occurs for any `b ≥ 0`, and the density remains strictly positive and bounded above
by the mean background density (`0 < ρ(b) ≤ ρ̄`). -/
theorem zeldovich_void_no_crossing {rhoBar b lam₁ lam₂ lam₃ : ℝ}
    (hrho : 0 < rhoBar) (hb : 0 ≤ b)
    (h₁ : lam₁ ≤ 0) (h₂ : lam₂ ≤ 0) (h₃ : lam₃ ≤ 0) :
    1 ≤ (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃) ∧
      0 < zeldovichDensity rhoBar b lam₁ lam₂ lam₃ ∧
      zeldovichDensity rhoBar b lam₁ lam₂ lam₃ ≤ rhoBar := by
  have h1 : 1 ≤ 1 - b * lam₁ := by nlinarith
  have h2 : 1 ≤ 1 - b * lam₂ := by nlinarith
  have h3 : 1 ≤ 1 - b * lam₃ := by nlinarith
  have hprod : 1 ≤ (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 h2) h3
  have hpos : 0 < (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃) := lt_of_lt_of_le one_pos hprod
  refine ⟨hprod, div_pos hrho hpos, ?_⟩
  unfold zeldovichDensity
  exact div_le_self (le_of_lt hrho) hprod

/-- **Void Asymptotic Cubic Decay (`O(b⁻³)`):**
In a strictly expanding void (`λ₁, λ₂, λ₃ < 0`), `b³ (ρ(b) / ρ̄)` converges to
`((-λ₁)(-λ₂)(-λ₃))⁻¹` as `b → +∞`, and for every `b > 0`,
`ρ(b) / ρ̄ ≤ 1 / ((-λ₁)(-λ₂)(-λ₃) b³)`. -/
theorem zeldovich_void_cubic_decay {rhoBar lam₁ lam₂ lam₃ : ℝ}
    (hrho : 0 < rhoBar) (h₁ : lam₁ < 0) (h₂ : lam₂ < 0) (h₃ : lam₃ < 0) :
    (∀ b > 0, zeldovichDensity rhoBar b lam₁ lam₂ lam₃ / rhoBar ≤
      1 / ((-lam₁) * (-lam₂) * (-lam₃) * b ^ 3)) ∧
    Tendsto (fun b => b ^ 3 * (zeldovichDensity rhoBar b lam₁ lam₂ lam₃ / rhoBar))
      atTop (nhds (1 / ((-lam₁) * (-lam₂) * (-lam₃)))) := by
  have hp1 : 0 < -lam₁ := neg_pos.mpr h₁
  have hp2 : 0 < -lam₂ := neg_pos.mpr h₂
  have hp3 : 0 < -lam₃ := neg_pos.mpr h₃
  have hprod_pos : 0 < (-lam₁) * (-lam₂) * (-lam₃) := mul_pos (mul_pos hp1 hp2) hp3
  refine ⟨?_, ?_⟩
  · intro b hb
    have hbound : (-lam₁) * (-lam₂) * (-lam₃) * b ^ 3 ≤
        (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃) := by
      have ha : b * (-lam₁) ≤ 1 - b * lam₁ := by linarith
      have hb' : b * (-lam₂) ≤ 1 - b * lam₂ := by linarith
      have hc : b * (-lam₃) ≤ 1 - b * lam₃ := by linarith
      have hba : 0 < b * (-lam₁) := mul_pos hb hp1
      have hbb : 0 < b * (-lam₂) := mul_pos hb hp2
      have hbc : 0 < b * (-lam₃) := mul_pos hb hp3
      have hmul : (b * (-lam₁)) * (b * (-lam₂)) * (b * (-lam₃)) ≤
          (1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃) := by
        nlinarith [mul_le_mul ha hb' (le_of_lt hbb) (by linarith)]
      linarith [show (b * (-lam₁)) * (b * (-lam₂)) * (b * (-lam₃)) =
        (-lam₁) * (-lam₂) * (-lam₃) * b ^ 3 by ring]
    have hsimp : zeldovichDensity rhoBar b lam₁ lam₂ lam₃ / rhoBar =
        1 / ((1 - b * lam₁) * (1 - b * lam₂) * (1 - b * lam₃)) := by
      unfold zeldovichDensity
      field_simp [ne_of_gt hrho]
    rw [hsimp]
    exact one_div_le_one_div_of_le (mul_pos hprod_pos (pow_pos hb 3)) hbound
  · have hinv0 : Tendsto (fun b : ℝ => b⁻¹) atTop (nhds 0) := tendsto_inv_atTop_zero
    have hf1 : Tendsto (fun b : ℝ => b⁻¹ - lam₁) atTop (nhds (-lam₁)) := by
      simpa using hinv0.sub_const lam₁
    have hf2 : Tendsto (fun b : ℝ => b⁻¹ - lam₂) atTop (nhds (-lam₂)) := by
      simpa using hinv0.sub_const lam₂
    have hf3 : Tendsto (fun b : ℝ => b⁻¹ - lam₃) atTop (nhds (-lam₃)) := by
      simpa using hinv0.sub_const lam₃
    have hprod : Tendsto (fun b : ℝ => (b⁻¹ - lam₁) * (b⁻¹ - lam₂) * (b⁻¹ - lam₃))
        atTop (nhds ((-lam₁) * (-lam₂) * (-lam₃))) :=
      (hf1.mul hf2).mul hf3
    have hlim : Tendsto (fun b : ℝ => ((b⁻¹ - lam₁) * (b⁻¹ - lam₂) * (b⁻¹ - lam₃))⁻¹)
        atTop (nhds (((-lam₁) * (-lam₂) * (-lam₃))⁻¹)) :=
      hprod.inv₀ (ne_of_gt hprod_pos)
    rw [one_div]
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
    have hb0 : b ≠ 0 := ne_of_gt hb
    have hrho0 : rhoBar ≠ 0 := ne_of_gt hrho
    unfold zeldovichDensity
    field_simp [hb0, hrho0]

/-- **Void Density Vanishing:**
In a strictly expanding void (`λ₁, λ₂, λ₃ < 0`), `ρ(b) / ρ̄ → 0` as `b → +∞`. -/
theorem zeldovich_void_tendsto_zero {rhoBar lam₁ lam₂ lam₃ : ℝ}
    (hrho : 0 < rhoBar) (h₁ : lam₁ < 0) (h₂ : lam₂ < 0) (h₃ : lam₃ < 0) :
    Tendsto (fun b => zeldovichDensity rhoBar b lam₁ lam₂ lam₃ / rhoBar) atTop (nhds 0) := by
  have hcubic := (zeldovich_void_cubic_decay hrho h₁ h₂ h₃).2
  have hinv3 : Tendsto (fun b : ℝ => (b ^ 3)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
  have hmul := hinv3.mul hcubic
  simp only [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
  have hb3 : b ^ 3 ≠ 0 := ne_of_gt (pow_pos hb 3)
  field_simp [hb3]

/-! ### Section 2: 1D Global Invertibility & Exact Nonlinear Cosmological Euler–Poisson Equations -/

/-- The 1D comoving Zel'dovich Lagrangian-to-Eulerian map `r(q) = q - b ψ(q)`. -/
def zeldovichMap1D (b : ℝ) (ψ : ℝ → ℝ) (q : ℝ) : ℝ :=
  q - b * ψ q

/-- Derivative of the 1D comoving Zel'dovich map: `∂r/∂q = 1 - b ψ'(q)`. -/
lemma zeldovichMap1D_hasDerivAt (b : ℝ) {ψ ψ' : ℝ → ℝ} {q : ℝ}
    (hψ : HasDerivAt ψ (ψ' q) q) :
    HasDerivAt (zeldovichMap1D b ψ) (1 - b * ψ' q) q := by
  unfold zeldovichMap1D
  exact (hasDerivAt_id q).sub (hψ.const_mul b)

/-- **Global 1D Diffeomorphism Before Shell Crossing (Zel'dovich 1970, §2):**
If `ψ : ℝ → ℝ` has bounded compression `∀ q, ψ'(q) ≤ M` and `0 ≤ b`, `b * M < 1`, then the 1D
Zel'dovich map `q ↦ q - b ψ(q)` has uniformly positive derivative `∂r/∂q ≥ 1 - b M > 0`, is
strictly increasing on `ℝ`, and is globally bijective `ℝ → ℝ`. -/
theorem zeldovich1d_strictMono_bijective {b M : ℝ} {ψ ψ' : ℝ → ℝ}
    (hb : 0 ≤ b) (hcrit : b * M < 1)
    (hψ : ∀ q, HasDerivAt ψ (ψ' q) q) (hbound : ∀ q, ψ' q ≤ M) :
    (∀ q, 0 < 1 - b * M ∧ 1 - b * M ≤ 1 - b * ψ' q) ∧
    StrictMono (zeldovichMap1D b ψ) ∧
    Function.Bijective (zeldovichMap1D b ψ) := by
  set f := zeldovichMap1D b ψ
  set c : ℝ := 1 - b * M
  have hc_pos : 0 < c := sub_pos.mpr hcrit
  have hf_deriv : ∀ q, HasDerivAt f (1 - b * ψ' q) q := fun q => zeldovichMap1D_hasDerivAt b (hψ q)
  have hderiv_lb : ∀ q, c ≤ 1 - b * ψ' q := fun q => by
    have : b * ψ' q ≤ b * M := mul_le_mul_of_nonneg_left (hbound q) hb
    linarith
  have hderiv_pos : ∀ q, 0 < 1 - b * ψ' q := fun q => lt_of_lt_of_le hc_pos (hderiv_lb q)
  have hstrict : StrictMono f :=
    strictMono_of_deriv_pos fun q => by
      rw [(hf_deriv q).deriv]
      exact hderiv_pos q
  -- Lower bound on differences via MVT: for q₁ < q₂, c * (q₂ - q₁) ≤ f q₂ - f q₁
  have hdiff_lb : ∀ q₁ q₂, q₁ ≤ q₂ → c * (q₂ - q₁) ≤ f q₂ - f q₁ := by
    intro q₁ q₂ hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · simp
    · have hcont : ContinuousOn f (Set.Icc q₁ q₂) :=
        fun x _ => (hf_deriv x).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo q₁ q₂, HasDerivAt f (1 - b * ψ' x) x :=
        fun x _ => hf_deriv x
      obtain ⟨ξ, _, hξ⟩ := exists_hasDerivAt_eq_slope f (fun x => 1 - b * ψ' x) hlt hcont hdiff
      have hge : c ≤ (f q₂ - f q₁) / (q₂ - q₁) := hξ ▸ hderiv_lb ξ
      have hsub_pos : 0 < q₂ - q₁ := sub_pos.mpr hlt
      exact (le_div_iff₀ hsub_pos).mp hge
  have hcont_f : Continuous f := continuous_iff_continuousAt.mpr fun q => (hf_deriv q).continuousAt
  have hsurj : Function.Surjective f := by
    intro y
    -- Choose q_lo ≤ 0 ≤ q_hi so that f q_lo ≤ y ≤ f q_hi
    let R : ℝ := (|y - f 0| + 1) / c
    have hR_pos : 0 < R := div_pos (by positivity) hc_pos
    have hhi : y ≤ f R := by
      have h := hdiff_lb 0 R (le_of_lt hR_pos)
      have hcR : c * R = |y - f 0| + 1 := mul_div_cancel₀ _ (ne_of_gt hc_pos)
      have hle_abs : y - f 0 ≤ |y - f 0| := le_abs_self _
      linarith
    have hlo : f (-R) ≤ y := by
      have h := hdiff_lb (-R) 0 (by linarith)
      have hcR : c * R = |y - f 0| + 1 := mul_div_cancel₀ _ (ne_of_gt hc_pos)
      have hle_abs : -(y - f 0) ≤ |y - f 0| := neg_le_abs _
      linarith
    have hmem : y ∈ Set.Icc (f (-R)) (f R) := ⟨hlo, hhi⟩
    obtain ⟨q, _, hq⟩ := intermediate_value_Icc (by linarith : -R ≤ R) hcont_f.continuousOn hmem
    exact ⟨q, hq⟩
  exact ⟨fun q => ⟨hc_pos, hderiv_lb q⟩, hstrict, hstrict.injective, hsurj⟩

/-! #### 1D Cosmological Euler–Poisson System (Einstein–de Sitter / FLRW background) -/

/-- Hubble expansion parameter `H(t) = a'(t) / a(t)`. -/
def hubble (a a' : ℝ → ℝ) (t : ℝ) : ℝ :=
  a' t / a t

/-- Physical Eulerian position of particle `q` at time `t`: `x(q, t) = a(t)(q - b(t) ψ(q))`. -/
def physPos1D (a b : ℝ → ℝ) (ψ : ℝ → ℝ) (q t : ℝ) : ℝ :=
  a t * zeldovichMap1D (b t) ψ q

/-- Peculiar velocity of particle `q` at time `t`: `u_pec(q, t) = -a(t) b'(t) ψ(q)`. -/
def pecVel1D (a b' : ℝ → ℝ) (ψ : ℝ → ℝ) (q t : ℝ) : ℝ :=
  -a t * b' t * ψ q

/-- Physical velocity `v(q, t) = ∂x/∂t = a'(t) r(q, t) - a(t) b'(t) ψ(q)`. -/
def physVel1D (a a' b b' : ℝ → ℝ) (ψ : ℝ → ℝ) (q t : ℝ) : ℝ :=
  a' t * zeldovichMap1D (b t) ψ q + pecVel1D a b' ψ q t

/-- Nonlinear 1D cosmological density `ρ(q, t) = ρ̄(t) / (1 - b(t) ψ'(q))`. -/
def density1D (rhoBar b : ℝ → ℝ) (ψ' : ℝ → ℝ) (q t : ℝ) : ℝ :=
  rhoBar t / (1 - b t * ψ' q)

/-- 1D peculiar gravitational acceleration `g(q, t) = -4 π G ρ̄(t) a(t) b(t) ψ(q)`. -/
def gravAccel1D (G : ℝ) (rhoBar a b : ℝ → ℝ) (ψ : ℝ → ℝ) (q t : ℝ) : ℝ :=
  -4 * Real.pi * G * rhoBar t * a t * b t * ψ q

/-- Linear cosmological growth ODE: `a(t) b''(t) + 2 a'(t) b'(t) = 4 π G ρ̄(t) a(t) b(t)`
(equivalently `b'' + 2 H b' - 4 π G ρ̄ b = 0` when `a(t) ≠ 0`). -/
def GrowthODE (G : ℝ) (rhoBar a a' b b' b'' : ℝ → ℝ) (t : ℝ) : Prop :=
  a t * b'' t + 2 * a' t * b' t = 4 * Real.pi * G * rhoBar t * a t * b t

/-- Physical velocity decomposes into Hubble expansion plus peculiar velocity:
`v(q, t) = H(t) x(q, t) + u_pec(q, t)`, and equals `∂x/∂t`. -/
theorem physPos1D_hasDerivAt {a a' b b' : ℝ → ℝ} {ψ : ℝ → ℝ} {q t : ℝ}
    (ha : HasDerivAt a (a' t) t) (hb : HasDerivAt b (b' t) t) (ha0 : a t ≠ 0) :
    HasDerivAt (physPos1D a b ψ q) (physVel1D a a' b b' ψ q t) t ∧
      physVel1D a a' b b' ψ q t = hubble a a' t * physPos1D a b ψ q t + pecVel1D a b' ψ q t := by
  have hr : HasDerivAt (fun s => zeldovichMap1D (b s) ψ q) (-b' t * ψ q) t := by
    unfold zeldovichMap1D
    have h := (hasDerivAt_const t q).sub (hb.mul_const (ψ q))
    convert h using 1
    ring
  have hx : HasDerivAt (physPos1D a b ψ q) (physVel1D a a' b b' ψ q t) t := by
    unfold physPos1D physVel1D pecVel1D
    have h := ha.mul hr
    convert h using 1
    ring
  refine ⟨hx, ?_⟩
  unfold physVel1D physPos1D hubble
  field_simp [ha0]

/-- **Exact 1D Continuity Equation — Lagrangian Form (Zel'dovich 1970, §2):**
Assuming background mass conservation `ρ̄(t) a(t)³ = ρ₀` and non-vanishing Jacobian
`1 - b(t) ψ'(q) ≠ 0`, the Lagrangian mass element `ρ(q, t) a(t)³ (1 - b(t) ψ'(q))` has derivative
zero along every particle trajectory `q = const`. -/
theorem zeldovich1d_continuity_exact {rhoBar a b : ℝ → ℝ} {ψ' : ℝ → ℝ} {rho₀ q t : ℝ}
    (hbg : ∀ s, rhoBar s * a s ^ 3 = rho₀)
    (hb_cont : ContinuousAt b t)
    (hjac : 1 - b t * ψ' q ≠ 0) :
    HasDerivAt (fun s => density1D rhoBar b ψ' q s * a s ^ 3 * (1 - b s * ψ' q)) 0 t := by
  have hjac_cont : ContinuousAt (fun s => 1 - b s * ψ' q) t :=
    continuousAt_const.sub (hb_cont.mul continuousAt_const)
  have hne_ev : ∀ᶠ s in nhds t, 1 - b s * ψ' q ≠ 0 :=
    hjac_cont.eventually_ne hjac
  have heq : (fun s => density1D rhoBar b ψ' q s * a s ^ 3 * (1 - b s * ψ' q)) =ᶠ[nhds t]
      fun _ => rho₀ := by
    filter_upwards [hne_ev] with s hs
    unfold density1D
    calc rhoBar s / (1 - b s * ψ' q) * a s ^ 3 * (1 - b s * ψ' q)
        = rhoBar s * a s ^ 3 := by field_simp [hs]
      _ = rho₀ := hbg s
  exact (hasDerivAt_const t rho₀).congr_of_eventuallyEq heq

/-- **Exact 1D Continuity Equation — Eulerian Comoving PDE Form (Zel'dovich 1970, §2):**
Let `q_inv(r, t)` be the inverse of the 1D comoving Zel'dovich map
(`q_inv r t - b t * ψ(q_inv r t) = r` locally around `(r, t)`). Define the Eulerian density `ρ_E(r, t) = ρ(q_inv r t, t)` and peculiar
velocity `u_E(r, t) = u_pec(q_inv r t, t)`. Then before shell crossing (`1 - b t * ψ' q ≠ 0`),
`ρ_E` and `u_E` satisfy the exact nonlinear Eulerian cosmological continuity equation:
`∂ρ_E/∂t + 3 H(t) ρ_E + (1 / a(t)) ∂(ρ_E u_E)/∂r = 0`. -/
theorem zeldovich1d_eulerian_continuity_exact
    {rhoBar rhoBar' a a' b b' ψ ψ' ψ'' : ℝ → ℝ}
    {q_inv : ℝ → ℝ → ℝ} {r t qt qr : ℝ}
    (ha0 : a t ≠ 0)
    (hrho : HasDerivAt rhoBar (rhoBar' t) t)
    (hbg_deriv : rhoBar' t + 3 * hubble a a' t * rhoBar t = 0)
    (hb : HasDerivAt b (b' t) t)
    (hψ : HasDerivAt ψ (ψ' (q_inv r t)) (q_inv r t))
    (hψ' : HasDerivAt ψ' (ψ'' (q_inv r t)) (q_inv r t))
    (hinv_t : ∀ᶠ s in nhds t, zeldovichMap1D (b s) ψ (q_inv r s) = r)
    (hinv_r : ∀ᶠ r' in nhds r, zeldovichMap1D (b t) ψ (q_inv r' t) = r')
    (hqt : HasDerivAt (fun s => q_inv r s) qt t)
    (hqr : HasDerivAt (fun r' => q_inv r' t) qr r)
    (hjac : 1 - b t * ψ' (q_inv r t) ≠ 0) :
    ∃ drho_dt dflux_dr : ℝ,
      HasDerivAt (fun s => density1D rhoBar b ψ' (q_inv r s) s) drho_dt t ∧
      HasDerivAt (fun r' => density1D rhoBar b ψ' (q_inv r' t) t *
        pecVel1D a b' ψ (q_inv r' t) t) dflux_dr r ∧
      drho_dt + 3 * hubble a a' t * density1D rhoBar b ψ' (q_inv r t) t +
        (1 / a t) * dflux_dr = 0 := by
  set q := q_inv r t
  set J := 1 - b t * ψ' q
  -- Implicitly differentiate `q_inv r s - b s * ψ(q_inv r s) = r` w.r.t. `s` at `t`
  have hcomp_t : HasDerivAt (fun s => q_inv r s - b s * ψ (q_inv r s))
      (qt - (b' t * ψ q + b t * (ψ' q * qt))) t :=
    hqt.sub (hb.mul (hψ.comp t hqt))
  have hcomp_t0 : HasDerivAt (fun s => q_inv r s - b s * ψ (q_inv r s)) 0 t :=
    (hasDerivAt_const t r).congr_of_eventuallyEq hinv_t
  have hqt_eq : qt * J = b' t * ψ q := by
    have h := hcomp_t.unique hcomp_t0
    linarith
  -- Implicitly differentiate `q_inv r' t - b t * ψ(q_inv r' t) = r'` w.r.t. `r'` at `r`
  have hcomp_r : HasDerivAt (fun r' => q_inv r' t - b t * ψ (q_inv r' t))
      (qr - b t * (ψ' q * qr)) r :=
    hqr.sub ((hψ.comp r hqr).const_mul (b t))
  have hcomp_r1 : HasDerivAt (fun r' => q_inv r' t - b t * ψ (q_inv r' t)) 1 r :=
    (hasDerivAt_id r).congr_of_eventuallyEq hinv_r
  have hqr_eq : qr * J = 1 := by
    have h := hcomp_r.unique hcomp_r1
    linarith
  -- Differentiate `s ↦ density1D rhoBar b ψ' (q_inv r s) s` at `t`
  have hJ_t : HasDerivAt (fun s => 1 - b s * ψ' (q_inv r s))
      (-(b' t * ψ' q + b t * (ψ'' q * qt))) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).sub (hb.mul (hψ'.comp t hqt))
    exact h.congr_deriv (by simp only [Function.comp_apply, q]; ring)
  have hrhoE_t : HasDerivAt (fun s => density1D rhoBar b ψ' (q_inv r s) s)
      ((rhoBar' t * J - rhoBar t * (-(b' t * ψ' q + b t * (ψ'' q * qt)))) / J ^ 2) t :=
    hrho.div hJ_t hjac
  -- Differentiate the Eulerian mass flux `r' ↦ ρ_E(r', t) * u_E(r', t)` at `r`
  have hJ_r : HasDerivAt (fun r' => 1 - b t * ψ' (q_inv r' t))
      (-(b t * (ψ'' q * qr))) r := by
    have h := (hasDerivAt_const r (1 : ℝ)).sub ((hψ'.comp r hqr).const_mul (b t))
    exact h.congr_deriv (by ring)
  have hrhoE_r : HasDerivAt (fun r' => density1D rhoBar b ψ' (q_inv r' t) t)
      ((0 * J - rhoBar t * (-(b t * (ψ'' q * qr)))) / J ^ 2) r :=
    (hasDerivAt_const r (rhoBar t)).div hJ_r hjac
  have huE_r : HasDerivAt (fun r' => pecVel1D a b' ψ (q_inv r' t) t)
      ((-a t * b' t) * (ψ' q * qr)) r := by
    unfold pecVel1D
    exact (hψ.comp r hqr).const_mul (-a t * b' t)
  have hflux_r := hrhoE_r.mul huE_r
  refine ⟨_, _, hrhoE_t, hflux_r, ?_⟩
  have hqt_val : qt = b' t * ψ q / J := eq_div_of_mul_eq hjac hqt_eq
  have hqr_val : qr = 1 / J := eq_div_of_mul_eq hjac hqr_eq
  have hrhoBar'_val : rhoBar' t = -3 * hubble a a' t * rhoBar t := by linarith
  simp only [density1D, pecVel1D, hqt_val, hqr_val, hrhoBar'_val]
  change (-3 * hubble a a' t * rhoBar t * J -
      rhoBar t * -(b' t * ψ' q + b t * (ψ'' q * (b' t * ψ q / J)))) / J ^ 2 +
    3 * hubble a a' t * (rhoBar t / J) +
    1 / a t * ((0 * J - rhoBar t * -(b t * (ψ'' q * (1 / J)))) / J ^ 2 * (-a t * b' t * ψ q) +
      rhoBar t / J * (-a t * b' t * (ψ' q * (1 / J)))) = 0
  field_simp [ha0, hjac]
  ring

/-- **Exact 1D Euler Momentum Equation (Zel'dovich 1970, §2):**
Whenever `b(t)` solves the linear cosmological growth ODE `a b'' + 2 a' b' = 4 π G ρ̄ a b`,
the physical trajectory `x(q, t) = a(t)(q - b(t) ψ(q))` satisfies the exact nonlinear Lagrangian
momentum equation `∂²x/∂t² = (a''(t)/a(t)) x(q, t) + g(q, t)`. -/
theorem zeldovich1d_euler_exact {G : ℝ} {rhoBar a a' a'' b b' b'' ψ : ℝ → ℝ} {q t : ℝ}
    (ha0 : a t ≠ 0)
    (ha : HasDerivAt a (a' t) t) (ha' : HasDerivAt a' (a'' t) t)
    (hb : HasDerivAt b (b' t) t) (hb' : HasDerivAt b' (b'' t) t)
    (hgrowth : GrowthODE G rhoBar a a' b b' b'' t) :
    HasDerivAt (physVel1D a a' b b' ψ q)
      ((a'' t / a t) * physPos1D a b ψ q t + gravAccel1D G rhoBar a b ψ q t) t := by
  have hr : HasDerivAt (fun s => zeldovichMap1D (b s) ψ q) (-b' t * ψ q) t := by
    unfold zeldovichMap1D
    have h := (hasDerivAt_const t q).sub (hb.mul_const (ψ q))
    convert h using 1; ring
  have h1 : HasDerivAt (fun s => a' s * zeldovichMap1D (b s) ψ q)
      (a'' t * zeldovichMap1D (b t) ψ q + a' t * (-b' t * ψ q)) t :=
    ha'.mul hr
  have h2 : HasDerivAt (pecVel1D a b' ψ q) (-(a' t * b' t + a t * b'' t) * ψ q) t := by
    unfold pecVel1D
    have h := ((ha.neg).mul hb').mul_const (ψ q)
    exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)
  have hsum : HasDerivAt (physVel1D a a' b b' ψ q)
      (a'' t * zeldovichMap1D (b t) ψ q + a' t * (-b' t * ψ q) +
        -(a' t * b' t + a t * b'' t) * ψ q) t := h1.add h2
  refine hsum.congr_deriv ?_
  unfold physPos1D gravAccel1D
  unfold GrowthODE at hgrowth
  have hmul : a'' t * zeldovichMap1D (b t) ψ q =
      (a'' t / a t) * (a t * zeldovichMap1D (b t) ψ q) := by
    field_simp [ha0]
  have hmul_ψ : (a t * b'' t + 2 * a' t * b' t) * ψ q =
      (4 * Real.pi * G * rhoBar t * a t * b t) * ψ q :=
    congrArg (· * ψ q) hgrowth
  rw [hmul]
  linarith

/-- **Exact 1D Peculiar-Velocity Euler Equation:**
Equivalently, `du_pec/dt + H(t) u_pec = g(q, t)` along every particle trajectory `q = const`. -/
theorem zeldovich1d_peculiar_euler_exact {G : ℝ} {rhoBar a a' b b' b'' ψ : ℝ → ℝ} {q t : ℝ}
    (ha0 : a t ≠ 0)
    (ha : HasDerivAt a (a' t) t) (hb' : HasDerivAt b' (b'' t) t)
    (hgrowth : GrowthODE G rhoBar a a' b b' b'' t) :
    HasDerivAt (pecVel1D a b' ψ q)
      (gravAccel1D G rhoBar a b ψ q t - hubble a a' t * pecVel1D a b' ψ q t) t := by
  have h : HasDerivAt (pecVel1D a b' ψ q) (-(a' t * b' t + a t * b'' t) * ψ q) t := by
    unfold pecVel1D
    have h' := ((ha.neg).mul hb').mul_const (ψ q)
    exact h'.congr_deriv (by simp only [Pi.neg_apply]; ring)
  refine h.congr_deriv ?_
  unfold gravAccel1D hubble pecVel1D
  unfold GrowthODE at hgrowth
  have hh : a' t / a t * (-a t * b' t * ψ q) = -(a' t * b' t * ψ q) := by
    field_simp [ha0]
  have hmul_ψ : (a t * b'' t + 2 * a' t * b' t) * ψ q =
      (4 * Real.pi * G * rhoBar t * a t * b t) * ψ q :=
    congrArg (· * ψ q) hgrowth
  rw [hh]
  linarith

/-- **Exact 1D Poisson Equation (Zel'dovich 1970, §2):**
Let `q_inv` be the local inverse of the 1D comoving Zel'dovich map `q ↦ q - b(t) ψ(q)` at
`r = q - b(t) ψ(q)`. Then before shell crossing (`1 - b(t) ψ'(q) ≠ 0`), the Eulerian gravitational
acceleration `g_E(r') = g(q_inv r', t)` satisfies the exact nonlinear 1D cosmological Poisson
equation `(1 / a(t)) ∂g_E/∂r = -4 π G (ρ(q, t) - ρ̄(t))` identically. -/
theorem zeldovich1d_poisson_exact {G : ℝ} {rhoBar a b ψ ψ' : ℝ → ℝ}
    {q_inv : ℝ → ℝ} {q t : ℝ}
    (ha0 : a t ≠ 0)
    (hψ : HasDerivAt ψ (ψ' q) q)
    (hjac : 1 - b t * ψ' q ≠ 0)
    (hq_inv : q_inv (zeldovichMap1D (b t) ψ q) = q)
    (hright : ∀ᶠ r' in nhds (zeldovichMap1D (b t) ψ q), zeldovichMap1D (b t) ψ (q_inv r') = r')
    (hcont : ContinuousAt q_inv (zeldovichMap1D (b t) ψ q)) :
    HasDerivAt (fun r' => (1 / a t) * gravAccel1D G rhoBar a b ψ (q_inv r') t)
      (-4 * Real.pi * G * (density1D rhoBar b ψ' q t - rhoBar t))
      (zeldovichMap1D (b t) ψ q) := by
  set r := zeldovichMap1D (b t) ψ q
  have hmap_deriv : HasDerivAt (zeldovichMap1D (b t) ψ) (1 - b t * ψ' q) (q_inv r) := by
    rw [hq_inv]
    exact zeldovichMap1D_hasDerivAt (b t) hψ
  have hinv_deriv : HasDerivAt q_inv (1 - b t * ψ' q)⁻¹ r :=
    hmap_deriv.of_local_left_inverse hcont hjac hright
  have hg_q : HasDerivAt (fun q' => (1 / a t) * gravAccel1D G rhoBar a b ψ q' t)
      ((1 / a t) * (-4 * Real.pi * G * rhoBar t * a t * b t * ψ' q)) q := by
    unfold gravAccel1D
    have h := (hψ.const_mul (-4 * Real.pi * G * rhoBar t * a t * b t)).const_mul (1 / a t)
    exact h.congr_deriv (by ring)
  have hg_q' : HasDerivAt (fun q' => (1 / a t) * gravAccel1D G rhoBar a b ψ q' t)
      ((1 / a t) * (-4 * Real.pi * G * rhoBar t * a t * b t * ψ' q)) (q_inv r) := by
    rwa [hq_inv]
  have hg_r := hg_q'.comp r hinv_deriv
  refine hg_r.congr_deriv ?_
  unfold density1D
  field_simp [ha0, hjac]
  ring

/-- **Einstein–de Sitter Exact Power-Law Growth Modes (Zel'dovich 1970, §1–§2):**
In the flat matter-dominated Einstein–de Sitter universe with scale factor
`a(t) = (t / t₀)^(2/3)` and background density `4 π G ρ̄(t) = 2 / (3 t²)` (for `t₀ > 0`, `t > 0`):
1. Background mass conservation holds: `ρ̄(t) a(t)³ = ρ̄(t₀)` is independent of `t`.
2. The growing mode `b_+(t) = (t / t₀)^(2/3)` solves the linear cosmological growth ODE
   `b'' + 2 (a'/a) b' - 4 π G ρ̄ b = 0` (equivalently `GrowthODE`).
3. The decaying mode `b_-(t) = (t / t₀)^(-1)` solves the same growth ODE. -/
theorem einstein_de_sitter_growth_mode {G t₀ : ℝ} (hG : G ≠ 0) (ht₀ : 0 < t₀) :
    let a : ℝ → ℝ := fun t => (t / t₀) ^ ((2 : ℝ) / 3)
    let a' : ℝ → ℝ := fun t => (2 / (3 * t)) * a t
    let rhoBar : ℝ → ℝ := fun t => 2 / (3 * (4 * Real.pi * G) * t ^ 2)
    let bPlus : ℝ → ℝ := fun t => (t / t₀) ^ ((2 : ℝ) / 3)
    let bPlus' : ℝ → ℝ := fun t => (2 / (3 * t)) * bPlus t
    let bPlus'' : ℝ → ℝ := fun t => (-2 / (9 * t ^ 2)) * bPlus t
    let bMinus : ℝ → ℝ := fun t => (t / t₀) ^ (-1 : ℝ)
    let bMinus' : ℝ → ℝ := fun t => (-1 / t) * bMinus t
    let bMinus'' : ℝ → ℝ := fun t => (2 / t ^ 2) * bMinus t
    ∀ t > 0,
      rhoBar t * a t ^ 3 = rhoBar t₀ ∧
      HasDerivAt a (a' t) t ∧
      HasDerivAt bPlus (bPlus' t) t ∧
      HasDerivAt bPlus' (bPlus'' t) t ∧
      GrowthODE G rhoBar a a' bPlus bPlus' bPlus'' t ∧
      HasDerivAt bMinus (bMinus' t) t ∧
      HasDerivAt bMinus' (bMinus'' t) t ∧
      GrowthODE G rhoBar a a' bMinus bMinus' bMinus'' t := by
  intro a a' rhoBar bPlus bPlus' bPlus'' bMinus bMinus' bMinus'' t ht
  have ht0 : t ≠ 0 := ne_of_gt ht
  have ht₀0 : t₀ ≠ 0 := ne_of_gt ht₀
  have hpiG : 4 * Real.pi * G ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) hG
  have hratio_pos : 0 < t / t₀ := div_pos ht ht₀
  -- Helper: derivative of `s ↦ (s / t₀)^p` at `t > 0`
  have hpow_deriv : ∀ p : ℝ,
      HasDerivAt (fun s => (s / t₀) ^ p) ((p / t) * (t / t₀) ^ p) t := by
    intro p
    have hinner : HasDerivAt (fun s => s / t₀) (1 / t₀) t := by
      simpa using (hasDerivAt_id t).div_const t₀
    have hcomp := HasDerivAt.rpow_const (p := p) hinner (Or.inl (ne_of_gt hratio_pos))
    refine hcomp.congr_deriv ?_
    have hrpow : (t / t₀) ^ (p - 1) * (1 / t₀) = (1 / t) * (t / t₀) ^ p := by
      rw [Real.rpow_sub hratio_pos, Real.rpow_one]
      field_simp [ht0, ht₀0]
    calc 1 / t₀ * p * (t / t₀) ^ (p - 1) = p * ((t / t₀) ^ (p - 1) * (1 / t₀)) := by ring
      _ = p * ((1 / t) * (t / t₀) ^ p) := by rw [hrpow]
      _ = (p / t) * (t / t₀) ^ p := by ring
  -- Helper: second derivative of `s ↦ (s / t₀)^p` at `t > 0`
  have hpow_deriv2 : ∀ p : ℝ,
      HasDerivAt (fun s => (p / s) * (s / t₀) ^ p)
        ((p * (p - 1) / t ^ 2) * (t / t₀) ^ p) t := by
    intro p
    have h1 : HasDerivAt (fun s => p / s) (-p / t ^ 2) t := by
      have h := (hasDerivAt_inv ht0).const_mul p
      convert h using 1
      · ext s; simp [div_eq_mul_inv]
      · ring
    have h2 := hpow_deriv p
    have hprod := h1.mul h2
    convert hprod using 1
    field_simp [ht0]
    ring
  -- (1) Background conservation: ρ̄(t) a(t)³ = ρ̄(t₀)
  have ha_cube : a t ^ 3 = (t / t₀) ^ (2 : ℕ) := by
    show ((t / t₀) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (t / t₀) ^ (2 : ℕ)
    rw [← Real.rpow_natCast ((t / t₀) ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul (le_of_lt hratio_pos)]
    norm_num
  have hbg : rhoBar t * a t ^ 3 = rhoBar t₀ := by
    rw [ha_cube]
    simp only [rhoBar]
    field_simp [hpiG, ht0, ht₀0]
  -- (2) Scale factor and growing mode derivatives
  have ha_d : HasDerivAt a (a' t) t := by
    have h := hpow_deriv ((2 : ℝ) / 3)
    convert h using 1
    simp only [a', a]
    ring
  have hbPlus_d : HasDerivAt bPlus (bPlus' t) t := ha_d
  have hbPlus'_d : HasDerivAt bPlus' (bPlus'' t) t := by
    have h := hpow_deriv2 ((2 : ℝ) / 3)
    have hfun : (fun s => ((2 : ℝ) / 3 / s) * (s / t₀) ^ ((2 : ℝ) / 3)) = bPlus' := by
      ext s; simp only [bPlus', bPlus]; ring
    rw [hfun] at h
    convert h using 1
    simp only [bPlus'', bPlus]
    ring
  have hODE_plus : GrowthODE G rhoBar a a' bPlus bPlus' bPlus'' t := by
    unfold GrowthODE
    simp only [a', bPlus', bPlus'', rhoBar]
    field_simp [hpiG, ht0]
    ring
  -- (3) Decaying mode derivatives
  have hbMinus_d : HasDerivAt bMinus (bMinus' t) t := by
    have h := hpow_deriv (-1 : ℝ)
    convert h using 1
  have hbMinus'_d : HasDerivAt bMinus' (bMinus'' t) t := by
    have h := hpow_deriv2 (-1 : ℝ)
    convert h using 1
    simp only [bMinus'', bMinus]
    ring
  have hODE_minus : GrowthODE G rhoBar a a' bMinus bMinus' bMinus'' t := by
    unfold GrowthODE
    simp only [a', bMinus', bMinus'', rhoBar]
    field_simp [hpiG, ht0]
    ring
  exact ⟨hbg, ha_d, hbPlus_d, hbPlus'_d, hODE_plus, hbMinus_d, hbMinus'_d, hODE_minus⟩

/-! ### Section 3: Burgers / Adhesion Limit & Velocity-Potential Convexity -/

/-- Rescaled 1D Eulerian velocity in growing-mode time `b`: `v_b(r, b) = -ψ(q_inv(r, b))`. -/
def burgersVel1D (ψ : ℝ → ℝ) (q_inv : ℝ → ℝ → ℝ) (r b : ℝ) : ℝ :=
  -ψ (q_inv r b)

/-- **Exact 1D Inviscid Burgers Equation (Zel'dovich / Adhesion Limit):**
In rescaled time `b`, let `q_inv(r, b)` invert the Zel'dovich map `r = q - b ψ(q)` locally around
`(r, b)`. Before shell crossing (`1 - b ψ'(q) ≠ 0`), the Eulerian rescaled velocity
`v_b(r, b) = -ψ(q_inv(r, b))` satisfies the exact inviscid Burgers equation:
`∂v_b/∂b + v_b ∂v_b/∂r = 0`. -/
theorem zeldovich1d_inviscid_burgers {ψ ψ' : ℝ → ℝ} {q_inv : ℝ → ℝ → ℝ} {r b qb qr : ℝ}
    (hψ : HasDerivAt ψ (ψ' (q_inv r b)) (q_inv r b))
    (hinv_b : ∀ᶠ b' in nhds b, zeldovichMap1D b' ψ (q_inv r b') = r)
    (hinv_r : ∀ᶠ r' in nhds r, zeldovichMap1D b ψ (q_inv r' b) = r')
    (hqb : HasDerivAt (fun b' => q_inv r b') qb b)
    (hqr : HasDerivAt (fun r' => q_inv r' b) qr r)
    (hjac : 1 - b * ψ' (q_inv r b) ≠ 0) :
    ∃ dv_db dv_dr : ℝ,
      HasDerivAt (fun b' => burgersVel1D ψ q_inv r b') dv_db b ∧
      HasDerivAt (fun r' => burgersVel1D ψ q_inv r' b) dv_dr r ∧
      dv_db + burgersVel1D ψ q_inv r b * dv_dr = 0 := by
  set q := q_inv r b
  set J := 1 - b * ψ' q
  -- Implicitly differentiate `q_inv r b' - b' * ψ(q_inv r b') = r` w.r.t. `b'` at `b`
  have hcomp_b : HasDerivAt (fun b' => q_inv r b' - b' * ψ (q_inv r b'))
      (qb - (1 * ψ q + b * (ψ' q * qb))) b :=
    hqb.sub ((hasDerivAt_id b).mul (hψ.comp b hqb))
  have hcomp_b0 : HasDerivAt (fun b' => q_inv r b' - b' * ψ (q_inv r b')) 0 b :=
    (hasDerivAt_const b r).congr_of_eventuallyEq hinv_b
  have hqb_eq : qb * J = ψ q := by
    have h := hcomp_b.unique hcomp_b0
    linarith
  -- Implicitly differentiate `q_inv r' b - b * ψ(q_inv r' b) = r'` w.r.t. `r'` at `r`
  have hcomp_r : HasDerivAt (fun r' => q_inv r' b - b * ψ (q_inv r' b))
      (qr - b * (ψ' q * qr)) r :=
    hqr.sub ((hψ.comp r hqr).const_mul b)
  have hcomp_r1 : HasDerivAt (fun r' => q_inv r' b - b * ψ (q_inv r' b)) 1 r :=
    (hasDerivAt_id r).congr_of_eventuallyEq hinv_r
  have hqr_eq : qr * J = 1 := by
    have h := hcomp_r.unique hcomp_r1
    linarith
  have hv_b : HasDerivAt (fun b' => burgersVel1D ψ q_inv r b') (-(ψ' q * qb)) b := by
    unfold burgersVel1D
    exact (hψ.comp b hqb).neg
  have hv_r : HasDerivAt (fun r' => burgersVel1D ψ q_inv r' b) (-(ψ' q * qr)) r := by
    unfold burgersVel1D
    exact (hψ.comp r hqr).neg
  refine ⟨-(ψ' q * qb), -(ψ' q * qr), hv_b, hv_r, ?_⟩
  have hqb_val : qb = ψ q / J := eq_div_of_mul_eq hjac hqb_eq
  have hqr_val : qr = 1 / J := eq_div_of_mul_eq hjac hqr_eq
  unfold burgersVel1D
  rw [hqb_val, hqr_val]
  field_simp [hjac]
  ring

/-- **Method of Characteristics:**
Along every particle characteristic `r(b) = q - b ψ(q)`, the velocity `dr/db = -ψ(q)` is constant
in rescaled time `b` (free inertial streaming in comoving coordinates). -/
theorem zeldovich1d_characteristics_const (ψ : ℝ → ℝ) (q b : ℝ) :
    HasDerivAt (fun b' => zeldovichMap1D b' ψ q) (-ψ q) b := by
  unfold zeldovichMap1D
  have h := (hasDerivAt_const b q).sub ((hasDerivAt_id b).mul_const (ψ q))
  exact h.congr_deriv (by ring)

/-- **Burgers Shock / Velocity-Gradient Blow-Up at First Shell Crossing:**
Along the trajectory of a compression maximum `q₀` with `ψ'(q₀) = M > 0`, the Eulerian velocity
gradient `-M / (1 - b M)` diverges to `-∞` as `b → (1/M)⁻`. -/
theorem zeldovich1d_burgers_gradient_blowup {M : ℝ} (hM : 0 < M) :
    Tendsto (fun b => -M / (1 - b * M))
      (nhdsWithin (1 / M) (Set.Iio (1 / M))) atBot := by
  set bc : ℝ := 1 / M
  have hlin_cont : Continuous (fun b : ℝ => 1 - b * M) := by fun_prop
  have hlin_bc : 1 - bc * M = 0 := by simp [bc, inv_mul_cancel₀ (ne_of_gt hM)]
  have hlin_zero : Tendsto (fun b : ℝ => 1 - b * M) (nhdsWithin bc (Set.Iio bc)) (nhds 0) := by
    rw [← hlin_bc]
    exact (hlin_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlin_pos : ∀ᶠ b in nhdsWithin bc (Set.Iio bc), 0 < 1 - b * M := by
    filter_upwards [self_mem_nhdsWithin] with b hb
    have hlt : b * M < 1 := by
      calc b * M < bc * M := mul_lt_mul_of_pos_right hb hM
        _ = 1 := div_mul_cancel₀ 1 (ne_of_gt hM)
    exact sub_pos.mpr hlt
  have hlin_GT : Tendsto (fun b : ℝ => 1 - b * M) (nhdsWithin bc (Set.Iio bc))
      (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlin_zero hlin_pos
  have hinv_top : Tendsto (fun b : ℝ => (1 - b * M)⁻¹) (nhdsWithin bc (Set.Iio bc)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hlin_GT
  have hpos_top : Tendsto (fun b : ℝ => M * (1 - b * M)⁻¹) (nhdsWithin bc (Set.Iio bc)) atTop :=
    Filter.Tendsto.const_mul_atTop hM hinv_top
  have hneg_bot : Tendsto (fun b : ℝ => -(M * (1 - b * M)⁻¹)) (nhdsWithin bc (Set.Iio bc)) atBot :=
    tendsto_neg_atTop_atBot.comp hpos_top
  refine hneg_bot.congr fun b => ?_
  ring

/-- **Velocity-Potential Convexity (Adhesion / Legendre Transform Foundation):**
Let `Φ : ℝ → ℝ` be the initial velocity potential with `Φ' = ψ` and `ψ' ≤ M`. Before shell
crossing (`0 ≤ b`, `b M < 1`), the modified Lagrangian potential `S(q) = q² / 2 - b Φ(q)` is
strictly convex on `ℝ`, with derivative `S'(q) = q - b ψ(q) = zeldovichMap1D b ψ q`. -/
theorem zeldovich1d_potential_strictConvex {b M : ℝ} {Φ ψ ψ' : ℝ → ℝ}
    (hb : 0 ≤ b) (hcrit : b * M < 1)
    (hΦ : ∀ q, HasDerivAt Φ (ψ q) q)
    (hψ : ∀ q, HasDerivAt ψ (ψ' q) q)
    (hbound : ∀ q, ψ' q ≤ M) :
    (∀ q, HasDerivAt (fun x => x ^ 2 / 2 - b * Φ x) (zeldovichMap1D b ψ q) q) ∧
    StrictConvexOn ℝ Set.univ (fun q => q ^ 2 / 2 - b * Φ q) := by
  have hS_deriv : ∀ q, HasDerivAt (fun x => x ^ 2 / 2 - b * Φ x) (zeldovichMap1D b ψ q) q := by
    intro q
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) q q := by
      have h := ((hasDerivAt_pow 2 q).div_const 2)
      convert h using 1; ring
    exact hsq.sub ((hΦ q).const_mul b)
  have hstrict : StrictMono (zeldovichMap1D b ψ) :=
    (zeldovich1d_strictMono_bijective hb hcrit hψ hbound).2.1
  have hS_cont : Continuous (fun q => q ^ 2 / 2 - b * Φ q) :=
    continuous_iff_continuousAt.mpr fun q => (hS_deriv q).continuousAt
  have hderiv_eq : deriv (fun q => q ^ 2 / 2 - b * Φ q) = zeldovichMap1D b ψ := by
    ext q
    exact (hS_deriv q).deriv
  have hconvex : StrictConvexOn ℝ Set.univ (fun q => q ^ 2 / 2 - b * Φ q) := by
    have hstrict_deriv : StrictMono (deriv (fun q => q ^ 2 / 2 - b * Φ q)) := by
      rw [hderiv_eq]; exact hstrict
    exact hstrict_deriv.strictConvexOn_univ_of_deriv hS_cont
  exact ⟨hS_deriv, hconvex⟩

/-- **Unique Adhesion Action Minimizer (Hopf–Lax Principle before Shell Crossing):**
Before shell crossing (`0 ≤ b`, `b M < 1`), for every Eulerian position `r ∈ ℝ`, the adhesion
action `A(q; r, b) = q² / 2 - b Φ(q) - r q` has a unique global minimizer `q* ∈ ℝ`, and `q*` is
precisely the unique Lagrangian coordinate satisfying `q* - b ψ(q*) = r`. -/
theorem zeldovich1d_action_unique_minimizer {b M : ℝ} {Φ ψ ψ' : ℝ → ℝ}
    (hb : 0 ≤ b) (hcrit : b * M < 1)
    (hΦ : ∀ q, HasDerivAt Φ (ψ q) q)
    (hψ : ∀ q, HasDerivAt ψ (ψ' q) q)
    (hbound : ∀ q, ψ' q ≤ M) (r : ℝ) :
    ∃! qStar : ℝ,
      zeldovichMap1D b ψ qStar = r ∧
      ∀ q : ℝ, q ≠ qStar →
        qStar ^ 2 / 2 - b * Φ qStar - r * qStar < q ^ 2 / 2 - b * Φ q - r * q := by
  set A : ℝ → ℝ := fun q => q ^ 2 / 2 - b * Φ q - r * q
  have hbij := (zeldovich1d_strictMono_bijective hb hcrit hψ hbound).2.2
  have hstrict := (zeldovich1d_strictMono_bijective hb hcrit hψ hbound).2.1
  have hS := (zeldovich1d_potential_strictConvex hb hcrit hΦ hψ hbound).1
  have hA_deriv : ∀ q, HasDerivAt A (zeldovichMap1D b ψ q - r) q := fun q =>
    (hS q).sub (((hasDerivAt_id q).const_mul r).congr_deriv (by ring))
  obtain ⟨qStar, hqStar⟩ := hbij.2 r
  refine ⟨qStar, ⟨hqStar, ?_⟩, ?_⟩
  · intro q hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · -- q < qStar: A' < 0 on (q, qStar), so A qStar < A q
      have hcont : ContinuousOn A (Set.Icc q qStar) :=
        fun x _ => (hA_deriv x).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo q qStar, HasDerivAt A (zeldovichMap1D b ψ x - r) x :=
        fun x _ => hA_deriv x
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope A
        (fun x => zeldovichMap1D b ψ x - r) hlt hcont hdiff
      have hneg : zeldovichMap1D b ψ ξ - r < 0 := by
        have := hstrict hξ_mem.2
        linarith
      rw [hξ] at hneg
      have hsub_pos : 0 < qStar - q := sub_pos.mpr hlt
      have hltA : A qStar - A q < 0 := by
        have := (div_lt_iff₀ hsub_pos).mp hneg
        linarith
      dsimp only [A] at hltA
      linarith
    · -- qStar < q: A' > 0 on (qStar, q), so A qStar < A q
      have hcont : ContinuousOn A (Set.Icc qStar q) :=
        fun x _ => (hA_deriv x).continuousAt.continuousWithinAt
      have hdiff : ∀ x ∈ Set.Ioo qStar q, HasDerivAt A (zeldovichMap1D b ψ x - r) x :=
        fun x _ => hA_deriv x
      obtain ⟨ξ, hξ_mem, hξ⟩ := exists_hasDerivAt_eq_slope A
        (fun x => zeldovichMap1D b ψ x - r) hgt hcont hdiff
      have hpos : 0 < zeldovichMap1D b ψ ξ - r := by
        have := hstrict hξ_mem.1
        linarith
      rw [hξ] at hpos
      have hsub_pos : 0 < q - qStar := sub_pos.mpr hgt
      have hltA : 0 < A q - A qStar := by
        have := (lt_div_iff₀ hsub_pos).mp hpos
        linarith
      dsimp only [A] at hltA
      linarith
  · rintro q' ⟨hq', _⟩
    exact hbij.1 (hq'.trans hqStar.symm)

end SovietLean.Zeldovich1970

end
