module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# L. D. Landau (1927), *Das Dämpfungsproblem in der Wellenmechanik*

Entry: `entries/high-energy/1927-landau-daempfungsproblem/`.

In §1 of his 1927 *Zeitschrift für Physik* paper («Das Dämpfungsproblem in der Wellenmechanik»,
*Z. Phys.* **45** (1927), 430–441; English translation in D. ter Haar, ed., *Collected Papers of
L. D. Landau*, Pergamon Press, 1965, pp. 8–18), Lev Landau introduced the **density matrix**
(quantum statistical operator) to describe a quantum subsystem coupled to another system—showing
that a coupled subsystem cannot in general be assigned a wave function, yet all expectation values
of local observables are completely determined by a positive semidefinite unit-trace matrix `ρ`.

This module formalizes the mathematical structure of finite-dimensional density matrices,
Landau's partial-trace derivation for composite quantum systems, and unitary / Liouville–von
Neumann dynamics:

1. **Finite-dimensional density matrices (`DensityMatrix n`):**
   - Positive semidefinite `n × n` complex matrices `ρ` with `trace ρ = 1`.
   - Nonnegativity of eigenvalues `0 ≤ λᵢ ≤ 1`, `∑ λᵢ = 1`, `n > 0`, and the maximally mixed state
     `maxMixed n = (1/n) Iₙ`.
2. **Pure states (`pureState ψ hψ`):**
   - Rank-1 projectors `ρᵢⱼ = ψᵢ ψⱼ*` for unit vectors `∑ ‖ψᵢ‖² = 1`.
   - Validity as a `DensityMatrix n`, idempotence `ρ² = ρ`, unit purity `trace(ρ²) = 1`, and
     global phase invariance.
3. **Purity bounds & pure-state characterization:**
   - Reality of `trace(ρ²)` and the sharp purity bounds `1 / n ≤ trace(ρ²) ≤ 1` (with `0 < trace(ρ²)`).
   - Equivalence of unit purity, idempotence, and purity:
     `purity ρ = 1 ↔ ρ² = ρ ↔ ∃ ψ, IsUnitVec ψ ∧ ρ = pureState ψ`.
   - Lower-bound characterization: `purity ρ = 1 / n ↔ ρ = maxMixed n`.
4. **Convexity & extreme points:**
   - Convex combinations `t • ρ₁ + (1 - t) • ρ₂` (`t ∈ [0, 1]`) form density matrices.
   - Pure states are extreme points of the convex set of density matrices.
5. **Landau expectation values (`expectation ρ A = trace(ρ A)`):**
   - Linearity, normalization `expectation ρ 1 = 1`, pure-state Born formula `⟨ψ|A|ψ⟩`,
     reality for Hermitian observables, nonnegativity for positive semidefinite observables,
     and sharp spectral bounds `m ≤ Re(trace(ρ A)) ≤ M`.
6. **Landau's §1 subsystem reduced density matrix (partial trace):**
   - Given a composite pure state `Ψ : Fin m × Fin k → ℂ`, the reduced matrix
     `(reducedDensity Ψ)ᵢⱼ = ∑_b Ψ(i, b) Ψ(j, b)*` is positive semidefinite with trace `1`.
   - Exact local expectation identity: `trace(reducedDensity(Ψ) * A) = ⟨Ψ | A ⊗ I_k | Ψ⟩`.
   - Product states `Ψ(a, b) = φ(a) χ(b)` yield pure reduced states `pureState φ` of purity `1`.
   - **Landau's no-wavefunction theorem for subsystems**: the two-qubit Bell state
     `(|00⟩ + |11⟩)/√2` has reduced density matrix `(1/2) I₂` of purity `1/2 < 1`, so it cannot
     be represented by any pure wave function `φ`.
7. **Unitary evolution & Liouville–von Neumann equation:**
   - Unitary conjugation `U ρ Uᴴ` preserves `DensityMatrix`, purity, pure states, and satisfies
     Schrödinger–Heisenberg duality `expectation (U ρ Uᴴ) A = expectation ρ (Uᴴ A U)`.
   - Along any differentiable solution of `i ρ'(t) = H ρ(t) - ρ(t) H`, the trace `trace(ρ(t))`,
     purity `trace(ρ(t)²)`, and energy `trace(ρ(t) H)` have derivative zero and are exactly
     conserved; when `H` is Hermitian, the Frobenius norm `trace(Δ(t) Δ(t)ᴴ)` is conserved,
     yielding exact Hermiticity preservation and uniqueness of solutions.
-/

open scoped Matrix ComplexOrder BigOperators
open Matrix

@[expose] public section

namespace SovietLean.Landau1927

/-! ### Auxiliary lemmas on complex numbers and Hermitian / positive semidefinite matrices -/

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

private lemma complex_nonneg_iff (z : ℂ) : (0 : ℂ) ≤ z ↔ 0 ≤ z.re ∧ z.im = 0 := by
  rw [Complex.le_def]
  simp only [Complex.zero_re, Complex.zero_im, eq_comm]

private lemma ofReal_nonneg_complex {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) := by
  rw [complex_nonneg_iff]
  exact ⟨by simpa using hr, by simp⟩

private lemma hermitian_spectral_mul_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ * A *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) =
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) := by
  have h := hA.conjStarAlgAut_star_eigenvectorUnitary
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma hermitian_eq_conj_diag {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    A = (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ := by
  have h := hA.spectral_theorem
  simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using h

private lemma eigenvectorUnitary_mul_conjTranspose {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ = 1 := by
  have h := Unitary.coe_mul_star_self hA.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma eigenvectorUnitary_conjTranspose_mul {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) :
    (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)ᴴ *
      (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ) = 1 := by
  have h := Unitary.coe_star_mul_self hA.eigenvectorUnitary
  simpa [Matrix.star_eq_conjTranspose] using h

private lemma posSemidef_of_eigenvalues_nonneg {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : A.IsHermitian) (hnonneg : ∀ i, 0 ≤ hA.eigenvalues i) : A.PosSemidef := by
  rw [hermitian_eq_conj_diag hA]
  have hD : (Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext i j
      by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
    · simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
      have hsum : ∑ i : Fin n, star (x i) * ((hA.eigenvalues i : ℂ) * x i) =
          ((∑ i : Fin n, hA.eigenvalues i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        calc star (x i) * ((hA.eigenvalues i : ℂ) * x i)
            = (hA.eigenvalues i : ℂ) * (star (x i) * x i) := by ring
          _ = (hA.eigenvalues i : ℂ) * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by rw [complex_star_mul_self]
          _ = ((hA.eigenvalues i : ℂ) * (‖x i‖ : ℂ) ^ 2) := by push_cast; rfl
      rw [hsum]
      exact ofReal_nonneg_complex (Finset.sum_nonneg fun i _ =>
        mul_nonneg (hnonneg i) (sq_nonneg _))
  exact hD.mul_mul_conjTranspose_same (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℂ)

private lemma posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℂ} (hM : M.PosSemidef) (v : Fin n → ℂ)
    (hv : star v ⬝ᵥ M.mulVec v = 0) : M.mulVec v = 0 := by
  have hH : M.IsHermitian := hM.isHermitian
  set U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
  set d : Fin n → ℝ := hH.eigenvalues
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hdecomp : M = U * D * Uᴴ := hermitian_eq_conj_diag hH
  set w : Fin n → ℂ := Uᴴ.mulVec v
  have hquad : star v ⬝ᵥ M.mulVec v = ((∑ i : Fin n, d i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [hdecomp]
    calc star v ⬝ᵥ (U * D * Uᴴ).mulVec v
        = star v ⬝ᵥ U.mulVec (D.mulVec w) := by
            simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = star (Uᴴ.mulVec v) ⬝ᵥ D.mulVec w := by
            rw [Matrix.dotProduct_mulVec]
            congr 1
            ext i
            simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, mul_comm]
      _ = star w ⬝ᵥ D.mulVec w := rfl
      _ = ((∑ i : Fin n, d i * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
            simp only [dotProduct, D, Matrix.mulVec_diagonal, Pi.star_apply]
            push_cast
            refine Finset.sum_congr rfl fun i _ => ?_
            calc star (w i) * ((d i : ℂ) * w i)
                = (d i : ℂ) * (star (w i) * w i) := by ring
              _ = (d i : ℂ) * ((‖w i‖ ^ 2 : ℝ) : ℂ) := by rw [complex_star_mul_self]
              _ = (d i : ℂ) * (‖w i‖ : ℂ) ^ 2 := by push_cast; rfl
  rw [hquad] at hv
  have hsum_zero : ∑ i : Fin n, d i * ‖w i‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hv
  have hterm_zero : ∀ i : Fin n, d i * ‖w i‖ ^ 2 = 0 := by
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      mul_nonneg (hM.eigenvalues_nonneg j) (sq_nonneg _)).mp hsum_zero i (Finset.mem_univ i)
  have hDw : D.mulVec w = 0 := by
    ext i
    simp only [D, Matrix.mulVec_diagonal, Pi.zero_apply]
    rcases mul_eq_zero.mp (hterm_zero i) with hd | hw
    · simp [hd]
    · have : ‖w i‖ = 0 := by nlinarith
      simp [norm_eq_zero.mp this]
  rw [hdecomp]
  calc (U * D * Uᴴ).mulVec v = U.mulVec (D.mulVec w) := by
        simp [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = U.mulVec 0 := by rw [hDw]
    _ = 0 := Matrix.mulVec_zero U

/-! ### 1. Finite-dimensional density matrices -/

/-- A finite-dimensional quantum **density matrix** (Landau 1927, §1): an `n × n` complex matrix
`mat` that is positive semidefinite and has unit trace. -/
structure DensityMatrix (n : ℕ) where
  mat : Matrix (Fin n) (Fin n) ℂ
  posSemidef : mat.PosSemidef
  trace_eq_one : mat.trace = 1

@[ext]
theorem DensityMatrix.ext {n : ℕ} {ρ₁ ρ₂ : DensityMatrix n} (h : ρ₁.mat = ρ₂.mat) :
    ρ₁ = ρ₂ := by
  cases ρ₁; cases ρ₂; congr

/-- Every density matrix is Hermitian (`ρᴴ = ρ`). -/
theorem DensityMatrix.isHermitian {n : ℕ} (ρ : DensityMatrix n) : ρ.mat.IsHermitian :=
  ρ.posSemidef.isHermitian

/-- Every eigenvalue of a density matrix is nonnegative (`λᵢ ≥ 0`). -/
theorem DensityMatrix.eigenvalues_nonneg {n : ℕ} (ρ : DensityMatrix n) (i : Fin n) :
    0 ≤ ρ.isHermitian.eigenvalues i :=
  ρ.posSemidef.eigenvalues_nonneg i

/-- The eigenvalues of a density matrix sum to `1` (`∑ᵢ λᵢ = 1`). -/
theorem DensityMatrix.sum_eigenvalues {n : ℕ} (ρ : DensityMatrix n) :
    ∑ i : Fin n, ρ.isHermitian.eigenvalues i = 1 := by
  have htr : ρ.mat.trace = ∑ i : Fin n, (ρ.isHermitian.eigenvalues i : ℂ) := by
    simpa using ρ.isHermitian.trace_eq_sum_eigenvalues
  rw [ρ.trace_eq_one] at htr
  have hre := congr_arg Complex.re htr
  simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at hre
  exact hre.symm

/-- Every eigenvalue of a density matrix lies in `[0, 1]`. -/
theorem DensityMatrix.eigenvalues_le_one {n : ℕ} (ρ : DensityMatrix n) (i : Fin n) :
    ρ.isHermitian.eigenvalues i ≤ 1 := by
  rw [← ρ.sum_eigenvalues]
  exact Finset.single_le_sum (fun j _ => ρ.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- A density matrix can only exist on a nontrivial Hilbert space (`n > 0`), since the `0 × 0`
matrix has trace `0 ≠ 1`. -/
theorem DensityMatrix.dim_pos {n : ℕ} (ρ : DensityMatrix n) : 0 < n := by
  by_contra h
  have hn : n = 0 := by omega
  subst hn
  have h0 : ρ.mat.trace = 0 := by simp [Matrix.trace]
  rw [ρ.trace_eq_one] at h0
  exact one_ne_zero h0

/-- The diagonal entries of a density matrix are real and lie in `[0, 1]` (occupation probabilities). -/
theorem DensityMatrix.diag_mem_Icc {n : ℕ} (ρ : DensityMatrix n) (i : Fin n) :
    (ρ.mat i i).im = 0 ∧ 0 ≤ (ρ.mat i i).re ∧ (ρ.mat i i).re ≤ 1 := by
  have hnonneg : ∀ j : Fin n, (0 : ℂ) ≤ ρ.mat j j := by
    intro j
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.posSemidef).2 (Pi.single j 1)
    have heq : star (Pi.single j (1 : ℂ)) ⬝ᵥ ρ.mat.mulVec (Pi.single j 1) = ρ.mat j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [heq] at hq
  have hi := (complex_nonneg_iff (ρ.mat i i)).mp (hnonneg i)
  refine ⟨hi.2, hi.1, ?_⟩
  have htr : ∑ j : Fin n, (ρ.mat j j).re = 1 := by
    have h1 := congr_arg Complex.re ρ.trace_eq_one
    simpa [Matrix.trace, Matrix.diag] using h1
  rw [← htr]
  exact Finset.single_le_sum (fun j _ => ((complex_nonneg_iff (ρ.mat j j)).mp (hnonneg j)).1)
    (Finset.mem_univ i)

/-- The **maximally mixed state** `(1 / n) Iₙ` on an `n`-dimensional Hilbert space (`n ≠ 0`). -/
noncomputable def maxMixed (n : ℕ) [NeZero n] : DensityMatrix n where
  mat := ((n : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)
  posSemidef := by
    have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).PosSemidef := Matrix.PosSemidef.one
    have hn : (0 : ℝ) ≤ (n : ℝ)⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg n)
    have hsmul : ((n : ℝ)⁻¹ : ℝ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        ((n : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext i j; simp [Complex.real_smul]
    rw [← hsmul]
    exact h1.smul hn
  trace_eq_one := by
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    simp [Matrix.trace_smul, Matrix.trace_one, hn]

/-! ### 2. Pure state density matrices -/

/-- A normalized state vector (wave function) `ψ` satisfying `∑ᵢ ‖ψᵢ‖² = 1`. -/
def IsUnitVec {ι : Type*} [Fintype ι] (ψ : ι → ℂ) : Prop :=
  ∑ i : ι, ‖ψ i‖ ^ 2 = 1

/-- The rank-1 outer product matrix `|ψ⟩⟨ψ|` with entries `(pureStateMat ψ)ᵢⱼ = ψᵢ ψⱼ*`. -/
def pureStateMat {ι : Type*} (ψ : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

@[simp]
theorem pureStateMat_apply {ι : Type*} (ψ : ι → ℂ) (i j : ι) :
    pureStateMat ψ i j = ψ i * star (ψ j) := rfl

/-- The outer product `|ψ⟩⟨ψ|` is always positive semidefinite. -/
theorem pureStateMat_posSemidef {n : ℕ} (ψ : Fin n → ℂ) : (pureStateMat ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, pureStateMat_apply, mul_comm]
  · set c : ℂ := ∑ j : Fin n, star (ψ j) * x j
    have hquad : star x ⬝ᵥ (pureStateMat ψ).mulVec x = star c * c := by
      simp only [dotProduct, Matrix.mulVec, pureStateMat_apply, Pi.star_apply, c,
        star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hquad, complex_star_mul_self]
    exact ofReal_nonneg_complex (sq_nonneg _)

/-- The trace of `|ψ⟩⟨ψ|` equals the squared norm `∑ᵢ ‖ψᵢ‖²`. -/
theorem pureStateMat_trace {ι : Type*} [Fintype ι] (ψ : ι → ℂ) :
    (pureStateMat ψ).trace = ((∑ i : ι, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, pureStateMat_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [complex_mul_star_self]
  push_cast; rfl

/-- The **pure-state density matrix** `ρ = |ψ⟩⟨ψ|` associated with a unit vector `ψ`. -/
def pureState {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) : DensityMatrix n where
  mat := pureStateMat ψ
  posSemidef := pureStateMat_posSemidef ψ
  trace_eq_one := by
    rw [pureStateMat_trace, hψ]
    simp

/-- A pure state density matrix is idempotent: `ρ² = ρ`. -/
theorem pureState_idempotent {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) :
    (pureState ψ hψ).mat * (pureState ψ hψ).mat = (pureState ψ hψ).mat := by
  ext i j
  simp only [pureState, Matrix.mul_apply, pureStateMat_apply]
  calc ∑ k : Fin n, ψ i * star (ψ k) * (ψ k * star (ψ j))
      = ψ i * (∑ k : Fin n, star (ψ k) * ψ k) * star (ψ j) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = ψ i * ((∑ k : Fin n, ‖ψ k‖ ^ 2 : ℝ) : ℂ) * star (ψ j) := by
          congr 2
          push_cast
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [complex_star_mul_self]
          push_cast; rfl
    _ = ψ i * star (ψ j) := by rw [hψ]; simp

/-- The **purity** `γ(ρ) = Re(trace(ρ²))` of a density matrix `ρ`. -/
def purity {n : ℕ} (ρ : DensityMatrix n) : ℝ :=
  ((ρ.mat * ρ.mat).trace).re

/-- Every pure state has unit purity: `trace(ρ²) = 1`. -/
theorem pureState_purity_complex {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) :
    ((pureState ψ hψ).mat * (pureState ψ hψ).mat).trace = 1 := by
  rw [pureState_idempotent ψ hψ, (pureState ψ hψ).trace_eq_one]

/-- Every pure state has `purity (pureState ψ hψ) = 1`. -/
theorem pureState_purity {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) :
    purity (pureState ψ hψ) = 1 := by
  simp [purity, pureState_purity_complex]

/-- Global phase invariance: multiplying `ψ` by a phase factor `c` with `‖c‖ = 1` leaves the pure
state density matrix unchanged. -/
theorem pureState_phase_invariant {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (ψ : Fin n → ℂ)
    (hψ : IsUnitVec ψ) :
    pureState (c • ψ) (by
      simp only [IsUnitVec, Pi.smul_apply, smul_eq_mul, norm_mul, hc, one_mul]
      exact hψ) = pureState ψ hψ := by
  ext i j
  simp only [pureState, pureStateMat_apply, Pi.smul_apply, smul_eq_mul, star_mul]
  calc c * ψ i * (star (ψ j) * star c)
      = (c * star c) * (ψ i * star (ψ j)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (ψ i * star (ψ j)) := by rw [complex_mul_star_self]
    _ = ψ i * star (ψ j) := by rw [hc]; simp

/-! ### 3. Purity bounds and characterization of pure states -/

/-- Spectral formula for purity: `trace(ρ²) = ∑ᵢ λᵢ²`, which is strictly real. -/
theorem purity_complex_eq_sum_sq_eigenvalues {n : ℕ} (ρ : DensityMatrix n) :
    (ρ.mat * ρ.mat).trace = ((∑ i : Fin n, ρ.isHermitian.eigenvalues i ^ 2 : ℝ) : ℂ) := by
  have hH := ρ.isHermitian
  set U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
  set d : Fin n → ℝ := hH.eigenvalues
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hdecomp : ρ.mat = U * D * Uᴴ := hermitian_eq_conj_diag hH
  have hU1 : Uᴴ * U = 1 := eigenvectorUnitary_conjTranspose_mul hH
  have hsq : ρ.mat * ρ.mat = U * (D * D) * Uᴴ := by
    calc ρ.mat * ρ.mat = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hdecomp]
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU1]; simp [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  simp only [D, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  push_cast
  refine Finset.sum_congr rfl fun i _ => by ring

/-- `trace(ρ²)` has zero imaginary part and real part `∑ᵢ λᵢ²`. -/
theorem purity_im_zero_and_eq_sum_sq {n : ℕ} (ρ : DensityMatrix n) :
    ((ρ.mat * ρ.mat).trace).im = 0 ∧
      purity ρ = ∑ i : Fin n, ρ.isHermitian.eigenvalues i ^ 2 := by
  rw [purity, purity_complex_eq_sum_sq_eigenvalues]
  exact ⟨Complex.ofReal_im _, Complex.ofReal_re _⟩

/-- **Sharp purity bounds**: for every density matrix `ρ` on `ℂⁿ`,
`0 < 1 / n ≤ trace(ρ²) ≤ 1`. -/
theorem purity_bounds {n : ℕ} (ρ : DensityMatrix n) :
    0 < (1 : ℝ) / n ∧ (1 : ℝ) / n ≤ purity ρ ∧ purity ρ ≤ 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr ρ.dim_pos
  have hsum : ∑ i : Fin n, ρ.isHermitian.eigenvalues i = 1 := ρ.sum_eigenvalues
  have hpur : purity ρ = ∑ i : Fin n, ρ.isHermitian.eigenvalues i ^ 2 :=
    (purity_im_zero_and_eq_sum_sq ρ).2
  refine ⟨div_pos one_pos hn, ?_, ?_⟩
  · -- Lower bound `1 / n ≤ ∑ λᵢ²` via Cauchy–Schwarz: `∑ (λᵢ - 1/n)² ≥ 0`
    have hcs : 0 ≤ ∑ i : Fin n, (ρ.isHermitian.eigenvalues i - 1 / (n : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hexp : ∑ i : Fin n, (ρ.isHermitian.eigenvalues i - 1 / (n : ℝ)) ^ 2 =
        (∑ i : Fin n, ρ.isHermitian.eigenvalues i ^ 2) - 1 / (n : ℝ) := by
      have h1 : ∑ i : Fin n, (ρ.isHermitian.eigenvalues i - 1 / (n : ℝ)) ^ 2 =
          (∑ i : Fin n, ρ.isHermitian.eigenvalues i ^ 2) -
          2 * (1 / (n : ℝ)) * (∑ i : Fin n, ρ.isHermitian.eigenvalues i) +
          ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [h1, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn.ne']
      ring
    rw [hpur]
    linarith
  · -- Upper bound `∑ λᵢ² ≤ ∑ λᵢ = 1`
    rw [hpur, ← hsum]
    refine Finset.sum_le_sum fun i _ => ?_
    have h0 := ρ.eigenvalues_nonneg i
    have h1 := ρ.eigenvalues_le_one i
    nlinarith

/-- **Purity characterization of idempotence**: `purity ρ = 1 ↔ ρ² = ρ`. -/
theorem purity_eq_one_iff_idempotent {n : ℕ} (ρ : DensityMatrix n) :
    purity ρ = 1 ↔ ρ.mat * ρ.mat = ρ.mat := by
  constructor
  · intro hpur
    have hH := ρ.isHermitian
    have hsum : ∑ i : Fin n, hH.eigenvalues i = 1 := ρ.sum_eigenvalues
    have hsq : ∑ i : Fin n, hH.eigenvalues i ^ 2 = 1 := by
      rw [← (purity_im_zero_and_eq_sum_sq ρ).2, hpur]
    have hdiff : ∑ i : Fin n, hH.eigenvalues i * (1 - hH.eigenvalues i) = 0 := by
      have : ∑ i : Fin n, hH.eigenvalues i * (1 - hH.eigenvalues i) =
          (∑ i : Fin n, hH.eigenvalues i) - (∑ i : Fin n, hH.eigenvalues i ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have hterm : ∀ i : Fin n, hH.eigenvalues i * (1 - hH.eigenvalues i) = 0 := by
      intro i
      exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (ρ.eigenvalues_nonneg j) (sub_nonneg.mpr (ρ.eigenvalues_le_one j))).mp
          hdiff i (Finset.mem_univ i)
    set U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
    set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))
    have hDD : D * D = D := by
      ext i j
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply]
      split_ifs with hij
      · have hi : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by
          linarith [hterm i]
        exact_mod_cast hi
      · rfl
    have hdecomp : ρ.mat = U * D * Uᴴ := hermitian_eq_conj_diag hH
    have hU1 : Uᴴ * U = 1 := eigenvectorUnitary_conjTranspose_mul hH
    calc ρ.mat * ρ.mat = (U * D * Uᴴ) * (U * D * Uᴴ) := by rw [hdecomp]
      _ = U * D * (Uᴴ * U) * D * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (D * D) * Uᴴ := by rw [hU1]; simp [Matrix.mul_assoc]
      _ = U * D * Uᴴ := by rw [hDD]
      _ = ρ.mat := hdecomp.symm
  · intro hidem
    rw [purity, hidem, ρ.trace_eq_one]
    simp

/-- **Characterization of pure states by unit purity**: `purity ρ = 1` if and only if `ρ` is a
pure state `|ψ⟩⟨ψ|` for some unit vector `ψ`. -/
theorem purity_eq_one_iff_pureState {n : ℕ} (ρ : DensityMatrix n) :
    purity ρ = 1 ↔ ∃ (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ), ρ = pureState ψ hψ := by
  constructor
  · intro hpur
    have hH := ρ.isHermitian
    have hsum : ∑ i : Fin n, hH.eigenvalues i = 1 := ρ.sum_eigenvalues
    have hsq : ∑ i : Fin n, hH.eigenvalues i ^ 2 = 1 := by
      rw [← (purity_im_zero_and_eq_sum_sq ρ).2, hpur]
    have hdiff : ∑ i : Fin n, hH.eigenvalues i * (1 - hH.eigenvalues i) = 0 := by
      have : ∑ i : Fin n, hH.eigenvalues i * (1 - hH.eigenvalues i) =
          (∑ i : Fin n, hH.eigenvalues i) - (∑ i : Fin n, hH.eigenvalues i ^ 2) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    have h01 : ∀ i : Fin n, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_nonneg (ρ.eigenvalues_nonneg j) (sub_nonneg.mpr (ρ.eigenvalues_le_one j))).mp
          hdiff i (Finset.mem_univ i)
      rcases mul_eq_zero.mp hi with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    -- There exists an index `k` with eigenvalue `1`
    have hex : ∃ k : Fin n, hH.eigenvalues k = 1 := by
      by_contra hne
      push Not at hne
      have hall0 : ∀ i : Fin n, hH.eigenvalues i = 0 := fun i =>
        (h01 i).resolve_right (hne i)
      simp [hall0] at hsum
    rcases hex with ⟨k, hk⟩
    -- Every other index `j ≠ k` has eigenvalue `0`
    have hother : ∀ j : Fin n, j ≠ k → hH.eigenvalues j = 0 := by
      intro j hjk
      rcases h01 j with h0 | h1
      · exact h0
      · exfalso
        have hle : hH.eigenvalues k + hH.eigenvalues j ≤
            ∑ i : Fin n, hH.eigenvalues i := by
          have hsub : ({k, j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
          calc hH.eigenvalues k + hH.eigenvalues j
              = ∑ i ∈ ({k, j} : Finset (Fin n)), hH.eigenvalues i := by
                  rw [Finset.sum_pair hjk.symm]
            _ ≤ ∑ i : Fin n, hH.eigenvalues i :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => ρ.eigenvalues_nonneg i
        linarith
    set U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
    let ψ : Fin n → ℂ := fun i => U i k
    have hU1 : Uᴴ * U = 1 := eigenvectorUnitary_conjTranspose_mul hH
    have hψ : IsUnitVec ψ := by
      have hkk := congr_fun (congr_fun hU1 k) k
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hkk
      have hsum' : ∑ i : Fin n, star (U i k) * U i k =
          ((∑ i : Fin n, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
        push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [complex_star_mul_self]
        push_cast; rfl
      rw [hsum'] at hkk
      exact Complex.ofReal_eq_one.mp hkk
    refine ⟨ψ, hψ, ?_⟩
    ext i j
    have hdecomp : ρ.mat = U * Matrix.diagonal (fun l => (hH.eigenvalues l : ℂ)) * Uᴴ :=
      hermitian_eq_conj_diag hH
    rw [hdecomp]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
      pureState, pureStateMat_apply, ψ]
    have hinner : ∀ x : Fin n,
        (∑ l : Fin n, U i l * if l = x then (hH.eigenvalues l : ℂ) else 0) =
          U i x * (hH.eigenvalues x : ℂ) := by
      intro x
      rw [Finset.sum_eq_single x]
      · simp
      · intro l _ hlx; simp [hlx]
      · intro hx; exact absurd (Finset.mem_univ x) hx
    simp_rw [hinner]
    rw [Finset.sum_eq_single k]
    · simp [hk]
    · intro b _ hbk
      simp [hother b hbk]
    · intro hk'
      exact absurd (Finset.mem_univ k) hk'
  · rintro ⟨ψ, hψ, rfl⟩
    exact pureState_purity ψ hψ

/-- **Idempotence characterizes pure states**: `ρ² = ρ ↔ ∃ ψ, IsUnitVec ψ ∧ ρ = pureState ψ`. -/
theorem idempotent_iff_pureState {n : ℕ} (ρ : DensityMatrix n) :
    ρ.mat * ρ.mat = ρ.mat ↔ ∃ (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ), ρ = pureState ψ hψ := by
  rw [← purity_eq_one_iff_idempotent, purity_eq_one_iff_pureState]

/-- **Characterization of the maximally mixed state**: `purity ρ = 1 / n ↔ ρ = maxMixed n`. -/
theorem purity_eq_one_div_iff_maxMixed {n : ℕ} [NeZero n] (ρ : DensityMatrix n) :
    purity ρ = (1 : ℝ) / n ↔ ρ = maxMixed n := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne n))
  constructor
  · intro hpur
    have hH := ρ.isHermitian
    have hsum : ∑ i : Fin n, hH.eigenvalues i = 1 := ρ.sum_eigenvalues
    have hsq : ∑ i : Fin n, hH.eigenvalues i ^ 2 = 1 / (n : ℝ) := by
      rw [← (purity_im_zero_and_eq_sum_sq ρ).2, hpur]
    have hzero : ∑ i : Fin n, (hH.eigenvalues i - 1 / (n : ℝ)) ^ 2 = 0 := by
      have hexp : ∑ i : Fin n, (hH.eigenvalues i - 1 / (n : ℝ)) ^ 2 =
          (∑ i : Fin n, hH.eigenvalues i ^ 2) -
          2 * (1 / (n : ℝ)) * (∑ i : Fin n, hH.eigenvalues i) +
          ∑ _i : Fin n, (1 / (n : ℝ)) ^ 2 := by
        simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1; congr 1
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hexp, hsq, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn.ne']
      ring
    have heig : ∀ i : Fin n, hH.eigenvalues i = (n : ℝ)⁻¹ := by
      intro i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp
        hzero i (Finset.mem_univ i)
      have hi' : hH.eigenvalues i - 1 / (n : ℝ) = 0 := sq_eq_zero_iff.mp hi
      rw [one_div] at hi'
      linarith
    ext i j
    have hdecomp := hermitian_eq_conj_diag hH
    have hdiag : Matrix.diagonal (fun l : Fin n => (hH.eigenvalues l : ℂ)) =
        ((n : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      ext a b
      simp [Matrix.diagonal_apply, Matrix.one_apply, heig]
    rw [hdecomp, hdiag, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      eigenvectorUnitary_mul_conjTranspose hH]
    rfl
  · rintro rfl
    rw [purity]
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    have htr : ((maxMixed n).mat * (maxMixed n).mat).trace = ((n : ℝ)⁻¹ : ℂ) := by
      simp only [maxMixed, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
        Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast
      field_simp [hnC]
    rw [htr]
    simp [one_div]

/-! ### 4. Convexity of density matrices and extremality of pure states -/

/-- Convex combination `t • ρ₁ + (1 - t) • ρ₂` of two density matrices for `t ∈ [0, 1]`. -/
def convexComb {n : ℕ} (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ρ₁ ρ₂ : DensityMatrix n) : DensityMatrix n where
  mat := (t : ℂ) • ρ₁.mat + ((1 - t : ℝ) : ℂ) • ρ₂.mat
  posSemidef := by
    have h1 : (t : ℂ) • ρ₁.mat = t • ρ₁.mat := by ext i j; simp [Complex.real_smul]
    have h2 : ((1 - t : ℝ) : ℂ) • ρ₂.mat = (1 - t) • ρ₂.mat := by ext i j; simp [Complex.real_smul]
    rw [h1, h2]
    exact (ρ₁.posSemidef.smul ht0).add (ρ₂.posSemidef.smul (sub_nonneg.mpr ht1))
  trace_eq_one := by
    simp only [Matrix.trace_add, Matrix.trace_smul, ρ₁.trace_eq_one, ρ₂.trace_eq_one, smul_eq_mul,
      mul_one]
    push_cast
    ring

/-- **Pure states are extreme points** of the convex set of density matrices: if
`pureState ψ hψ = t • ρ₁ + (1 - t) • ρ₂` with `0 < t < 1`, then `ρ₁ = ρ₂ = pureState ψ hψ`. -/
theorem pureState_extreme {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ)
    (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) (ρ₁ ρ₂ : DensityMatrix n)
    (hcomb : pureState ψ hψ = convexComb t ht0.le ht1.le ρ₁ ρ₂) :
    ρ₁ = pureState ψ hψ ∧ ρ₂ = pureState ψ hψ := by
  have hmat : pureStateMat ψ = (t : ℂ) • ρ₁.mat + ((1 - t : ℝ) : ℂ) • ρ₂.mat :=
    congr_arg DensityMatrix.mat hcomb
  -- Step 1: Any vector `v` orthogonal to `ψ` lies in `ker ρ₁`
  have hker : ∀ v : Fin n → ℂ, (∑ j : Fin n, star (ψ j) * v j) = 0 → ρ₁.mat.mulVec v = 0 := by
    intro v hv
    have hPv : star v ⬝ᵥ (pureStateMat ψ).mulVec v = 0 := by
      have hmul : (pureStateMat ψ).mulVec v = 0 := by
        ext i
        simp only [Matrix.mulVec, dotProduct, pureStateMat_apply, Pi.zero_apply]
        calc ∑ j : Fin n, ψ i * star (ψ j) * v j
            = ψ i * ∑ j : Fin n, star (ψ j) * v j := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hv, mul_zero]
      rw [hmul, dotProduct_zero]
    have hsplit : star v ⬝ᵥ (pureStateMat ψ).mulVec v =
        (t : ℂ) * (star v ⬝ᵥ ρ₁.mat.mulVec v) +
          ((1 - t : ℝ) : ℂ) * (star v ⬝ᵥ ρ₂.mat.mulVec v) := by
      rw [hmat, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have hq1 : (0 : ℂ) ≤ star v ⬝ᵥ ρ₁.mat.mulVec v :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ₁.posSemidef).2 v
    have hq2 : (0 : ℂ) ≤ star v ⬝ᵥ ρ₂.mat.mulVec v :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ₂.posSemidef).2 v
    have hq1' := (complex_nonneg_iff _).mp hq1
    have hq2' := (complex_nonneg_iff _).mp hq2
    have hre := congr_arg Complex.re (hPv.symm.trans hsplit)
    simp only [Complex.zero_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at hre
    have h1re : (star v ⬝ᵥ ρ₁.mat.mulVec v).re = 0 := by nlinarith
    have hq1_zero : star v ⬝ᵥ ρ₁.mat.mulVec v = 0 :=
      Complex.ext h1re hq1'.2
    exact posSemidef_mulVec_eq_zero_of_dotProduct_eq_zero ρ₁.posSemidef v hq1_zero
  -- Step 2: `ρ₁ *ᵥ ψ` is a scalar multiple of `ψ`
  have hnormψ : ∑ j : Fin n, star (ψ j) * ψ j = 1 := by
    have : ∑ j : Fin n, star (ψ j) * ψ j = ((∑ j : Fin n, ‖ψ j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [complex_star_mul_self]; push_cast; rfl
    rw [this, hψ]; simp
  set a : ℂ := ∑ j : Fin n, star (ψ j) * (ρ₁.mat.mulVec ψ j)
  have heig : ρ₁.mat.mulVec ψ = a • ψ := by
    let w : Fin n → ℂ := ρ₁.mat.mulVec ψ - a • ψ
    have hw_orth : ∑ j : Fin n, star (ψ j) * w j = 0 := by
      simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have : ∑ j : Fin n, star (ψ j) * (a * ψ j) = a * ∑ j : Fin n, star (ψ j) * ψ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [this, hnormψ, mul_one, sub_self]
    have hρw : ρ₁.mat.mulVec w = 0 := hker w hw_orth
    have hinner : star w ⬝ᵥ w = 0 := by
      have h1 : star w ⬝ᵥ (ρ₁.mat.mulVec ψ) = 0 := by
        have hH : ρ₁.matᴴ = ρ₁.mat := ρ₁.isHermitian
        calc star w ⬝ᵥ ρ₁.mat.mulVec ψ
            = star (ρ₁.matᴴ.mulVec w) ⬝ᵥ ψ := by
                simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
                  star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = star (ρ₁.mat.mulVec w) ⬝ᵥ ψ := by rw [hH]
          _ = 0 := by rw [hρw]; simp
      have h2 : star w ⬝ᵥ (a • ψ) = 0 := by
        calc star w ⬝ᵥ (a • ψ) = a * (star w ⬝ᵥ ψ) := by
              rw [dotProduct_smul, smul_eq_mul]
          _ = a * star (∑ j : Fin n, star (ψ j) * w j) := by
              congr 1
              simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
              refine Finset.sum_congr rfl fun j _ => by ring
          _ = 0 := by rw [hw_orth, star_zero, mul_zero]
      change star w ⬝ᵥ (ρ₁.mat.mulVec ψ - a • ψ) = 0
      rw [dotProduct_sub, h1, h2, sub_zero]
    have hnorm_w : ((∑ j : Fin n, ‖w j‖ ^ 2 : ℝ) : ℂ) = 0 := by
      rw [← hinner]
      simp only [dotProduct, Pi.star_apply]
      push_cast
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [complex_star_mul_self]; push_cast; rfl
    have hsum_w : ∑ j : Fin n, ‖w j‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hnorm_w
    ext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).mp
      hsum_w i (Finset.mem_univ i)
    have hwi : w i = 0 := norm_eq_zero.mp (by nlinarith)
    exact sub_eq_zero.mp hwi
  -- Step 3: For every `x`, `ρ₁ *ᵥ x = a • (P *ᵥ x)`, hence `ρ₁ = a • P`
  have hρ₁_eq_aP : ρ₁.mat = a • pureStateMat ψ := by
    apply Matrix.ext_of_mulVec_single
    intro j
    let x : Fin n → ℂ := Pi.single j 1
    let c : ℂ := ∑ l : Fin n, star (ψ l) * x l
    let v : Fin n → ℂ := x - c • ψ
    have hv_orth : ∑ l : Fin n, star (ψ l) * v l = 0 := by
      simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib]
      have : ∑ l : Fin n, star (ψ l) * (c * ψ l) = c * ∑ l : Fin n, star (ψ l) * ψ l := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ => by ring
      rw [this, hnormψ, mul_one, sub_self]
    have hx : x = c • ψ + v := by simp [v]
    have hPx' : (pureStateMat ψ).mulVec x = c • ψ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, pureStateMat_apply, Pi.smul_apply, smul_eq_mul, c,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => by ring
    calc ρ₁.mat.mulVec x = ρ₁.mat.mulVec (c • ψ + v) := by rw [← hx]
      _ = c • ρ₁.mat.mulVec ψ + ρ₁.mat.mulVec v := by
            rw [Matrix.mulVec_add, Matrix.mulVec_smul]
      _ = c • (a • ψ) + 0 := by rw [heig, hker v hv_orth]
      _ = a • (c • ψ) := by rw [add_zero, smul_comm]
      _ = (a • pureStateMat ψ).mulVec x := by rw [Matrix.smul_mulVec, hPx']
  -- Step 4: Take trace to get `a = 1`, hence `ρ₁ = P` and `ρ₂ = P`
  have ha : a = 1 := by
    have htr := congr_arg Matrix.trace hρ₁_eq_aP
    rw [ρ₁.trace_eq_one, Matrix.trace_smul, pureStateMat_trace, hψ] at htr
    simpa using htr.symm
  have hρ₁ : ρ₁ = pureState ψ hψ := by
    ext i j
    rw [hρ₁_eq_aP, ha, one_smul]
    rfl
  have hρ₂ : ρ₂ = pureState ψ hψ := by
    have h1t : ((1 - t : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (sub_pos.mpr ht1).ne'
    ext i j
    have hij := congr_fun (congr_fun hmat i) j
    have h1ij : ρ₁.mat i j = pureStateMat ψ i j := by
      rw [hρ₁]; rfl
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, h1ij] at hij
    have hdiff : ((1 - t : ℝ) : ℂ) * (ρ₂.mat i j - pureStateMat ψ i j) = 0 := by
      push_cast at hij ⊢
      linear_combination -hij
    exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1t)
  exact ⟨hρ₁, hρ₂⟩

/-! ### 5. Landau expectation value -/

/-- **Landau's expectation value formula** (Landau 1927, §1): the mean value of an observable `A`
in the quantum state `ρ` is `⟨A⟩_ρ = trace(ρ A)`. -/
def expectation {n : ℕ} (ρ : DensityMatrix n) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (ρ.mat * A).trace

theorem expectation_add {n : ℕ} (ρ : DensityMatrix n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    expectation ρ (A + B) = expectation ρ A + expectation ρ B := by
  simp [expectation, Matrix.mul_add, Matrix.trace_add]

theorem expectation_smul {n : ℕ} (ρ : DensityMatrix n) (c : ℂ) (A : Matrix (Fin n) (Fin n) ℂ) :
    expectation ρ (c • A) = c * expectation ρ A := by
  simp [expectation, Matrix.trace_smul]

theorem expectation_one {n : ℕ} (ρ : DensityMatrix n) :
    expectation ρ 1 = 1 := by
  simp [expectation, ρ.trace_eq_one]

/-- For a pure state `ρ = |ψ⟩⟨ψ|`, Landau's trace formula reduces to the standard Born expectation
value `⟨ψ|A|ψ⟩ = ∑_{i,j} ψᵢ* Aᵢⱼ ψⱼ`. -/
theorem expectation_pureState {n : ℕ} (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    expectation (pureState ψ hψ) A = ∑ i : Fin n, ∑ j : Fin n, star (ψ i) * A i j * ψ j := by
  simp only [expectation, pureState, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    pureStateMat_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The expectation value of any Hermitian observable `A = Aᴴ` is real (`Im ⟨A⟩_ρ = 0`). -/
theorem expectation_im_zero_of_isHermitian {n : ℕ} (ρ : DensityMatrix n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) :
    (expectation ρ A).im = 0 := by
  have hstar : star (expectation ρ A) = expectation ρ A := by
    calc star (ρ.mat * A).trace
        = ((ρ.mat * A)ᴴ).trace := (Matrix.trace_conjTranspose (ρ.mat * A)).symm
      _ = (Aᴴ * ρ.matᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (A * ρ.mat).trace := by rw [hA, ρ.isHermitian]
      _ = (ρ.mat * A).trace := Matrix.trace_mul_comm A ρ.mat
  have him := congr_arg Complex.im hstar
  simp only [RCLike.star_def, Complex.conj_im] at him
  linarith

/-- The expectation value of any positive semidefinite observable `A ≥ 0` is nonnegative
(`0 ≤ Re ⟨A⟩_ρ` and `Im ⟨A⟩_ρ = 0`). -/
theorem expectation_re_nonneg_of_posSemidef {n : ℕ} (ρ : DensityMatrix n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.PosSemidef) :
    0 ≤ (expectation ρ A).re := by
  have hH := ρ.isHermitian
  set U : Matrix (Fin n) (Fin n) ℂ := hH.eigenvectorUnitary.1
  set d : Fin n → ℝ := hH.eigenvalues
  set D : Matrix (Fin n) (Fin n) ℂ := Matrix.diagonal (fun i => (d i : ℂ))
  have hdecomp : ρ.mat = U * D * Uᴴ := hermitian_eq_conj_diag hH
  have hexp : expectation ρ A = ∑ i : Fin n, (d i : ℂ) * (Uᴴ * A * U) i i := by
    unfold expectation
    rw [hdecomp]
    calc (U * D * Uᴴ * A).trace
        = (D * (Uᴴ * A * U)).trace := by
            rw [Matrix.mul_assoc U D Uᴴ, Matrix.mul_assoc U (D * Uᴴ) A,
              Matrix.trace_mul_comm U (D * Uᴴ * A)]
            simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin n, (d i : ℂ) * (Uᴴ * A * U) i i := by
            simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply]
  rw [hexp, Complex.re_sum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hB : (Uᴴ * A * U).PosSemidef := hA.conjTranspose_mul_mul_same U
  have hdiag : (0 : ℂ) ≤ (Uᴴ * A * U) i i := by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hB).2 (Pi.single i 1)
    have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * A * U).mulVec (Pi.single i 1) =
        (Uᴴ * A * U) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rwa [heq] at hq
  have hdiag' := (complex_nonneg_iff _).mp hdiag
  rw [Complex.mul_re]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (ρ.eigenvalues_nonneg i) hdiag'.1

/-- **Sharp spectral bounds on expectation values**: if a Hermitian observable `A` has all
eigenvalues in `[m, M]`, then `m ≤ Re ⟨A⟩_ρ ≤ M` for every density matrix `ρ`. -/
theorem expectation_re_bounds_of_eigenvalues {n : ℕ} (ρ : DensityMatrix n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {m M : ℝ}
    (hm : ∀ i : Fin n, m ≤ hA.eigenvalues i) (hM : ∀ i : Fin n, hA.eigenvalues i ≤ M) :
    m ≤ (expectation ρ A).re ∧ (expectation ρ A).re ≤ M := by
  -- Use spectral decomposition of `A` to prove `A - m I ≥ 0` and `M I - A ≥ 0`
  set V : Matrix (Fin n) (Fin n) ℂ := hA.eigenvectorUnitary.1
  have hV1 : V * Vᴴ = 1 := eigenvectorUnitary_mul_conjTranspose hA
  have hAdec : A = V * Matrix.diagonal (fun i => (hA.eigenvalues i : ℂ)) * Vᴴ :=
    hermitian_eq_conj_diag hA
  have hdiag_psd : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) →
      (V * Matrix.diagonal (fun i => (f i : ℂ)) * Vᴴ).PosSemidef := by
    intro f hf
    have hD : (Matrix.diagonal (fun i => (f i : ℂ))).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext i j
        by_cases hij : i = j <;> simp [Matrix.conjTranspose_apply, hij, eq_comm]
      · simp only [dotProduct, Matrix.mulVec_diagonal, Pi.star_apply]
        have hsum : ∑ i : Fin n, star (x i) * ((f i : ℂ) * x i) =
            ((∑ i : Fin n, f i * ‖x i‖ ^ 2 : ℝ) : ℂ) := by
          push_cast
          refine Finset.sum_congr rfl fun i _ => ?_
          calc star (x i) * ((f i : ℂ) * x i)
              = (f i : ℂ) * (star (x i) * x i) := by ring
            _ = (f i : ℂ) * ((‖x i‖ ^ 2 : ℝ) : ℂ) := by rw [complex_star_mul_self]
            _ = (f i : ℂ) * (‖x i‖ : ℂ) ^ 2 := by push_cast; rfl
        rw [hsum]
        exact ofReal_nonneg_complex (Finset.sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _))
    exact hD.mul_mul_conjTranspose_same V
  have hsub_m : (A - (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
    have heq : A - (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        V * Matrix.diagonal (fun i => ((hA.eigenvalues i - m : ℝ) : ℂ)) * Vᴴ := by
      conv_lhs => rw [hAdec]
      have h1 : (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          V * Matrix.diagonal (fun _ : Fin n => (m : ℂ)) * Vᴴ := by
        have hdm : Matrix.diagonal (fun _ : Fin n => (m : ℂ)) =
            (m : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdm, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV1]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      simp [Matrix.diagonal_apply]; split_ifs <;> simp
    rw [heq]
    exact hdiag_psd _ (fun i => sub_nonneg.mpr (hm i))
  have hsub_M : ((M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A).PosSemidef := by
    have heq : (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - A =
        V * Matrix.diagonal (fun i => ((M - hA.eigenvalues i : ℝ) : ℂ)) * Vᴴ := by
      conv_lhs => rw [hAdec]
      have h1 : (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
          V * Matrix.diagonal (fun _ : Fin n => (M : ℂ)) * Vᴴ := by
        have hdM : Matrix.diagonal (fun _ : Fin n => (M : ℂ)) =
            (M : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
          ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
        rw [hdM, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hV1]
      rw [h1, ← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j
      simp [Matrix.diagonal_apply]; split_ifs <;> simp
    rw [heq]
    exact hdiag_psd _ (fun i => sub_nonneg.mpr (hM i))
  have hlo := expectation_re_nonneg_of_posSemidef ρ hsub_m
  have hhi := expectation_re_nonneg_of_posSemidef ρ hsub_M
  have hexp_sub : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
      expectation ρ (X - Y) = expectation ρ X - expectation ρ Y := by
    intro X Y; simp [expectation, Matrix.mul_sub, Matrix.trace_sub]
  rw [hexp_sub, expectation_smul, expectation_one, mul_one, Complex.sub_re,
    Complex.ofReal_re] at hlo hhi
  exact ⟨by linarith, by linarith⟩

/-- Boundedness of Hermitian expectation values by the spectral radius: if `|λᵢ(A)| ≤ M` for all
`i`, then `|Re ⟨A⟩_ρ| ≤ M`. -/
theorem expectation_abs_re_le_of_eigenvalues {n : ℕ} (ρ : DensityMatrix n)
    {A : Matrix (Fin n) (Fin n) ℂ} (hA : A.IsHermitian) {M : ℝ}
    (hM : ∀ i : Fin n, |hA.eigenvalues i| ≤ M) :
    |(expectation ρ A).re| ≤ M := by
  have hbounds := expectation_re_bounds_of_eigenvalues ρ hA
    (fun i => (abs_le.mp (hM i)).1) (fun i => (abs_le.mp (hM i)).2)
  exact abs_le.mpr hbounds

/-! ### 6. Landau's §1 discovery: subsystem reduced density matrix (partial trace) -/

/-- **Landau's reduced density matrix** (partial trace over the environment `Fin k`, Landau 1927,
§1): given a composite wave function `Ψ : Fin m × Fin k → ℂ`,
`(reducedDensityMat Ψ)ᵢⱼ = ∑_b Ψ(i, b) Ψ(j, b)*`. -/
def reducedDensityMat {m k : ℕ} (Ψ : Fin m × Fin k → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => ∑ b : Fin k, Ψ (i, b) * star (Ψ (j, b))

@[simp]
theorem reducedDensityMat_apply {m k : ℕ} (Ψ : Fin m × Fin k → ℂ) (i j : Fin m) :
    reducedDensityMat Ψ i j = ∑ b : Fin k, Ψ (i, b) * star (Ψ (j, b)) := rfl

/-- The reduced density matrix is the sum of the rank-1 positive semidefinite matrices
`pureStateMat (fun i => Ψ (i, b))` over environment basis states `b : Fin k`. -/
theorem reducedDensityMat_eq_sum_pureStateMat {m k : ℕ} (Ψ : Fin m × Fin k → ℂ) :
    reducedDensityMat Ψ = ∑ b : Fin k, pureStateMat (fun i => Ψ (i, b)) := by
  ext i j
  simp [reducedDensityMat_apply, Matrix.sum_apply, pureStateMat_apply]

/-- **Landau's positivity & trace theorem for partial traces**: for any normalized composite wave
function `Ψ`, `reducedDensityMat Ψ` is positive semidefinite and has unit trace. -/
theorem reducedDensity_isDensityMatrix {m k : ℕ} (Ψ : Fin m × Fin k → ℂ) (hΨ : IsUnitVec Ψ) :
    (reducedDensityMat Ψ).PosSemidef ∧ (reducedDensityMat Ψ).trace = 1 := by
  constructor
  · rw [reducedDensityMat_eq_sum_pureStateMat]
    induction (Finset.univ : Finset (Fin k)) using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact Matrix.PosSemidef.zero
    | insert b s hbs ih =>
      rw [Finset.sum_insert hbs]
      exact (pureStateMat_posSemidef (fun i => Ψ (i, b))).add ih
  · rw [reducedDensityMat_eq_sum_pureStateMat, Matrix.trace_sum]
    simp_rw [pureStateMat_trace]
    have hsum : ∑ b : Fin k, ((∑ i : Fin m, ‖Ψ (i, b)‖ ^ 2 : ℝ) : ℂ) =
        ((∑ p : Fin m × Fin k, ‖Ψ p‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      rw [Fintype.sum_prod_type_right]
    rw [hsum, hΨ]
    simp

/-- The **reduced density matrix** `reducedDensity Ψ hΨ : DensityMatrix m` of a subsystem `Fin m`
obtained by tracing out `Fin k` from a composite pure state `Ψ`. -/
def reducedDensity {m k : ℕ} (Ψ : Fin m × Fin k → ℂ) (hΨ : IsUnitVec Ψ) : DensityMatrix m where
  mat := reducedDensityMat Ψ
  posSemidef := (reducedDensity_isDensityMatrix Ψ hΨ).1
  trace_eq_one := (reducedDensity_isDensityMatrix Ψ hΨ).2

/-- A local observable `A ⊗ I_k` acting on the first subsystem `Fin m` and trivially on `Fin k`. -/
def localObservable {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ :=
  Matrix.of fun p q => if p.2 = q.2 then A p.1 q.1 else 0

/-- Full composite-system expectation value `⟨Ψ | O | Ψ⟩ = ∑_{p,q} Ψ(p)* O_{pq} Ψ(q)`. -/
def compositeExpectation {m k : ℕ} (Ψ : Fin m × Fin k → ℂ)
    (O : Matrix (Fin m × Fin k) (Fin m × Fin k) ℂ) : ℂ :=
  ∑ p : Fin m × Fin k, ∑ q : Fin m × Fin k, star (Ψ p) * O p q * Ψ q

/-- **Landau's §1 expectation theorem**: for every local observable `A` on the subsystem `Fin m`,
the density-matrix expectation `trace(reducedDensity(Ψ) * A)` equals the full composite expectation
value `⟨Ψ | A ⊗ I_k | Ψ⟩`. -/
theorem reducedDensity_expectation {m k : ℕ} (Ψ : Fin m × Fin k → ℂ) (hΨ : IsUnitVec Ψ)
    (A : Matrix (Fin m) (Fin m) ℂ) :
    expectation (reducedDensity Ψ hΨ) A = compositeExpectation Ψ (localObservable A) := by
  unfold expectation compositeExpectation localObservable
  simp only [reducedDensity, Matrix.trace, Matrix.diag, Matrix.mul_apply, reducedDensityMat_apply,
    Matrix.of_apply]
  calc ∑ i : Fin m, ∑ j : Fin m, (∑ b : Fin k, Ψ (i, b) * star (Ψ (j, b))) * A j i
      = ∑ j : Fin m, ∑ b : Fin k, ∑ i : Fin m, star (Ψ (j, b)) * A j i * Ψ (i, b) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ p : Fin m × Fin k, ∑ q : Fin m × Fin k,
          star (Ψ p) * (if p.2 = q.2 then A p.1 q.1 else 0) * Ψ q := by
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            simp [hb'.symm]
          · intro hb
            exact absurd (Finset.mem_univ b) hb

/-- A separable (product) composite state `Ψ(a, b) = φ(a) χ(b)`. -/
def prodState {m k : ℕ} (φ : Fin m → ℂ) (χ : Fin k → ℂ) : Fin m × Fin k → ℂ :=
  fun p => φ p.1 * χ p.2

/-- The product of two unit vectors is a unit vector in the composite space. -/
theorem prodState_isUnitVec {m k : ℕ} {φ : Fin m → ℂ} {χ : Fin k → ℂ}
    (hφ : IsUnitVec φ) (hχ : IsUnitVec χ) : IsUnitVec (prodState φ χ) := by
  unfold IsUnitVec prodState at *
  rw [Fintype.sum_prod_type]
  calc ∑ i : Fin m, ∑ b : Fin k, ‖φ i * χ b‖ ^ 2
      = (∑ i : Fin m, ‖φ i‖ ^ 2) * (∑ b : Fin k, ‖χ b‖ ^ 2) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by
            rw [norm_mul, mul_pow]
    _ = 1 := by rw [hφ, hχ, mul_one]

/-- **Product state ⇒ pure reduced state**: tracing out an uncoupled subsystem from a product
state `φ ⊗ χ` recovers the pure state `|φ⟩⟨φ|` with purity `1`. -/
theorem reducedDensity_prodState {m k : ℕ} (φ : Fin m → ℂ) (χ : Fin k → ℂ)
    (hφ : IsUnitVec φ) (hχ : IsUnitVec χ) :
    reducedDensity (prodState φ χ) (prodState_isUnitVec hφ hχ) = pureState φ hφ ∧
      purity (reducedDensity (prodState φ χ) (prodState_isUnitVec hφ hχ)) = 1 := by
  have heq : reducedDensity (prodState φ χ) (prodState_isUnitVec hφ hχ) = pureState φ hφ := by
    ext i j
    simp only [reducedDensity, reducedDensityMat_apply, prodState, pureState, pureStateMat_apply,
      star_mul]
    calc ∑ b : Fin k, φ i * χ b * (star (χ b) * star (φ j))
        = φ i * (∑ b : Fin k, χ b * star (χ b)) * star (φ j) := by
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = φ i * ((∑ b : Fin k, ‖χ b‖ ^ 2 : ℝ) : ℂ) * star (φ j) := by
            congr 2
            push_cast
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [complex_mul_star_self]; push_cast; rfl
      _ = φ i * star (φ j) := by rw [hχ]; simp
  exact ⟨heq, by rw [heq]; exact pureState_purity φ hφ⟩

/-- The two-qubit maximally entangled Bell state `Ψ_Bell = (|00⟩ + |11⟩) / √2`. -/
noncomputable def bellState : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0

/-- The Bell state `(|00⟩ + |11⟩) / √2` is normalized (`IsUnitVec bellState`). -/
theorem bellState_isUnitVec : IsUnitVec bellState := by
  unfold IsUnitVec bellState
  rw [Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, ↓reduceIte, zero_ne_one, one_ne_zero, norm_zero, sq, mul_zero,
    add_zero, zero_add, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg 2)]
  rw [← sq, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- The reduced density matrix of the Bell state is the maximally mixed qubit state `(1/2) I₂`,
with purity `1 / 2`. -/
theorem reducedDensity_bellState :
    reducedDensity bellState bellState_isUnitVec = maxMixed 2 ∧
      purity (reducedDensity bellState bellState_isUnitVec) = 1 / 2 := by
  have heq : reducedDensity bellState bellState_isUnitVec = maxMixed 2 := by
    ext i j
    simp only [reducedDensity, reducedDensityMat_apply, bellState, maxMixed, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, Fin.sum_univ_two]
    have hsq : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
      have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
        exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      rw [← mul_inv, h2]
    fin_cases i <;> fin_cases j <;> simp [hsq]
  have hpur : purity (reducedDensity bellState bellState_isUnitVec) = 1 / 2 := by
    rw [heq]
    have h := (purity_eq_one_div_iff_maxMixed (maxMixed 2)).mpr rfl
    norm_num at h
    exact h
  exact ⟨heq, hpur⟩

/-- **Landau's no-wavefunction theorem for subsystems** (Landau 1927, §1): the reduced state of
a subsystem in an entangled composite system (specifically the Bell state `(|00⟩ + |11⟩) / √2`)
has purity `1/2 < 1` and therefore **cannot** be represented by any pure wave function `φ`. -/
theorem bellState_no_wavefunction :
    ¬ ∃ (φ : Fin 2 → ℂ) (hφ : IsUnitVec φ),
        reducedDensity bellState bellState_isUnitVec = pureState φ hφ := by
  rintro ⟨φ, hφ, heq⟩
  have h1 : purity (reducedDensity bellState bellState_isUnitVec) = 1 := by
    rw [heq]; exact pureState_purity φ hφ
  have h2 : purity (reducedDensity bellState bellState_isUnitVec) = 1 / 2 :=
    reducedDensity_bellState.2
  linarith

/-! ### 7. Unitary evolution and the Liouville–von Neumann equation -/

/-- Unitary conjugation `ρ ↦ U ρ Uᴴ` preserves density matrices. -/
def unitaryConj {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (ρ : DensityMatrix n) : DensityMatrix n where
  mat := U * ρ.mat * Uᴴ
  posSemidef := ρ.posSemidef.mul_mul_conjTranspose_same U
  trace_eq_one := by
    rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, ρ.trace_eq_one]

/-- Unitary evolution preserves purity: `purity (U ρ Uᴴ) = purity ρ`. -/
theorem unitaryConj_purity {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (ρ : DensityMatrix n) :
    purity (unitaryConj U hU ρ) = purity ρ := by
  unfold purity unitaryConj
  dsimp only
  have hsq : U * ρ.mat * Uᴴ * (U * ρ.mat * Uᴴ) = U * (ρ.mat * ρ.mat) * Uᴴ := by
    calc U * ρ.mat * Uᴴ * (U * ρ.mat * Uᴴ)
        = U * ρ.mat * (Uᴴ * U) * ρ.mat * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (ρ.mat * ρ.mat) * Uᴴ := by rw [hU]; simp [Matrix.mul_assoc]
  rw [hsq, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- A unitary matrix maps unit vectors to unit vectors. -/
theorem unitary_mulVec_isUnitVec {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) : IsUnitVec (U.mulVec ψ) := by
  have hdot : star (U.mulVec ψ) ⬝ᵥ U.mulVec ψ = star ψ ⬝ᵥ ψ := by
    calc star (U.mulVec ψ) ⬝ᵥ U.mulVec ψ
        = star ψ ⬝ᵥ (Uᴴ * U).mulVec ψ := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.mul_apply,
              Matrix.conjTranspose_apply, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext l
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring
      _ = star ψ ⬝ᵥ ψ := by rw [hU, Matrix.one_mulVec]
  have hnorm : ∀ v : Fin n → ℂ, star v ⬝ᵥ v = ((∑ i : Fin n, ‖v i‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    simp only [dotProduct, Pi.star_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [complex_star_mul_self]; push_cast; rfl
  rw [hnorm, hnorm] at hdot
  exact (Complex.ofReal_injective hdot).trans hψ

/-- Unitary conjugation acts on pure states by Schrödinger evolution `|ψ⟩⟨ψ| ↦ |Uψ⟩⟨Uψ|`. -/
theorem unitaryConj_pureState {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (ψ : Fin n → ℂ) (hψ : IsUnitVec ψ) :
    unitaryConj U hU (pureState ψ hψ) =
      pureState (U.mulVec ψ) (unitary_mulVec_isUnitVec U hU ψ hψ) := by
  ext i j
  simp only [unitaryConj, pureState, Matrix.mul_apply, pureStateMat_apply,
    Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct, star_sum, star_mul',
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

/-- **Schrödinger–Heisenberg duality**: `⟨A⟩_{U ρ Uᴴ} = ⟨Uᴴ A U⟩_ρ`. -/
theorem unitaryConj_expectation {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) (hU : Uᴴ * U = 1)
    (ρ : DensityMatrix n) (A : Matrix (Fin n) (Fin n) ℂ) :
    expectation (unitaryConj U hU ρ) A = expectation ρ (Uᴴ * A * U) := by
  unfold expectation unitaryConj
  dsimp only
  calc (U * ρ.mat * Uᴴ * A).trace
      = (U * (ρ.mat * Uᴴ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (ρ.mat * Uᴴ * A * U).trace := Matrix.trace_mul_comm U (ρ.mat * Uᴴ * A)
    _ = (ρ.mat * (Uᴴ * A * U)).trace := by simp only [Matrix.mul_assoc]

/-! #### Matrix calculus helpers for the Liouville–von Neumann equation -/

private lemma hasDerivAt_matrix_trace {n : ℕ} {f : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {f' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hf : ∀ i j : Fin n, HasDerivAt (fun s => f s i j) (f' i j) t) :
    HasDerivAt (fun s => (f s).trace) f'.trace t := by
  simpa [Matrix.trace, Matrix.diag] using
    HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hf i i

private lemma hasDerivAt_matrix_mul {n : ℕ}
    {f g : ℝ → Matrix (Fin n) (Fin n) ℂ} {f' g' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hf : ∀ i j : Fin n, HasDerivAt (fun s => f s i j) (f' i j) t)
    (hg : ∀ i j : Fin n, HasDerivAt (fun s => g s i j) (g' i j) t) :
    ∀ i j : Fin n, HasDerivAt (fun s => (f s * g s) i j) ((f' * g t + f t * g') i j) t := by
  intro i j
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun k _ => (hf i k).fun_mul (hg k j)
  have hsum : (f' * g t + f t * g') i j =
      ∑ k : Fin n, (f' i k * g t k j + f t i k * g' k j) := by
    simp only [Matrix.add_apply, Matrix.mul_apply, Finset.sum_add_distrib]
  rw [hsum]
  simpa only [Matrix.mul_apply] using h

private lemma hasDerivAt_matrix_conjTranspose {n : ℕ}
    {f : ℝ → Matrix (Fin n) (Fin n) ℂ} {f' : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hf : ∀ i j : Fin n, HasDerivAt (fun s => f s i j) (f' i j) t) :
    ∀ i j : Fin n, HasDerivAt (fun s => (f s)ᴴ i j) (f'ᴴ i j) t := by
  intro i j
  simpa [Matrix.conjTranspose_apply] using (hf j i).star

/-- **Liouville–von Neumann probability conservation**: along any differentiable matrix curve
satisfying `i ρ'(t) = H ρ(t) - ρ(t) H`, the derivative of `trace(ρ(t))` vanishes identically. -/
theorem lvn_trace_hasDerivAt_zero {n : ℕ}
    {ρ : ℝ → Matrix (Fin n) (Fin n) ℂ} {ρ' H : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hderiv : ∀ i j : Fin n, HasDerivAt (fun s => ρ s i j) (ρ' i j) t)
    (hlvn : Complex.I • ρ' = H * ρ t - ρ t * H) :
    HasDerivAt (fun s => (ρ s).trace) 0 t := by
  have htr : ρ'.trace = 0 := by
    have h1 := congr_arg Matrix.trace hlvn
    rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H (ρ t), sub_self,
      smul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
  rw [← htr]
  exact hasDerivAt_matrix_trace hderiv

/-- **Liouville–von Neumann purity conservation**: along any differentiable matrix curve
satisfying `i ρ'(t) = H ρ(t) - ρ(t) H`, the derivative of `trace(ρ(t)²)` vanishes identically. -/
theorem lvn_purity_hasDerivAt_zero {n : ℕ}
    {ρ : ℝ → Matrix (Fin n) (Fin n) ℂ} {ρ' H : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hderiv : ∀ i j : Fin n, HasDerivAt (fun s => ρ s i j) (ρ' i j) t)
    (hlvn : Complex.I • ρ' = H * ρ t - ρ t * H) :
    HasDerivAt (fun s => (ρ s * ρ s).trace) 0 t := by
  have hd := hasDerivAt_matrix_trace (hasDerivAt_matrix_mul hderiv hderiv)
  have hzero : (ρ' * ρ t + ρ t * ρ').trace = 0 := by
    have hmul : Complex.I * (ρ' * ρ t + ρ t * ρ').trace = 0 := by
      calc Complex.I * (ρ' * ρ t + ρ t * ρ').trace
          = ((Complex.I • ρ') * ρ t + ρ t * (Complex.I • ρ')).trace := by
              rw [Matrix.trace_add, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_add]
        _ = ((H * ρ t - ρ t * H) * ρ t + ρ t * (H * ρ t - ρ t * H)).trace := by rw [hlvn]
        _ = (H * (ρ t * ρ t)).trace - (ρ t * ρ t * H).trace := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
                Matrix.mul_assoc]
              ring
        _ = 0 := by
              rw [Matrix.trace_mul_comm H (ρ t * ρ t), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  rwa [hzero] at hd

/-- **Liouville–von Neumann energy conservation**: along any solution of
`i ρ'(t) = H ρ(t) - ρ(t) H` with time-independent `H`, `d/dt trace(ρ(t) H) = 0`. -/
theorem lvn_energy_hasDerivAt_zero {n : ℕ}
    {ρ : ℝ → Matrix (Fin n) (Fin n) ℂ} {ρ' H : Matrix (Fin n) (Fin n) ℂ} {t : ℝ}
    (hderiv : ∀ i j : Fin n, HasDerivAt (fun s => ρ s i j) (ρ' i j) t)
    (hlvn : Complex.I • ρ' = H * ρ t - ρ t * H) :
    HasDerivAt (fun s => (ρ s * H).trace) 0 t := by
  have hH0 : ∀ i j : Fin n, HasDerivAt (fun _ : ℝ => H i j) ((0 : Matrix (Fin n) (Fin n) ℂ) i j) t :=
    fun i j => hasDerivAt_const t (H i j)
  have hd := hasDerivAt_matrix_trace (hasDerivAt_matrix_mul hderiv hH0)
  simp only [Matrix.mul_zero, add_zero] at hd
  have hzero : (ρ' * H).trace = 0 := by
    have hmul : Complex.I * (ρ' * H).trace = 0 := by
      calc Complex.I * (ρ' * H).trace
          = ((Complex.I • ρ') * H).trace := by
              rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
        _ = ((H * ρ t - ρ t * H) * H).trace := by rw [hlvn]
        _ = (H * (ρ t * H)).trace - (ρ t * H * H).trace := by
              simp only [Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_assoc]
        _ = 0 := by
              rw [Matrix.trace_mul_comm H (ρ t * H), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero
  rwa [hzero] at hd

/-- Global conservation of trace, purity, and energy along a global solution of the
Liouville–von Neumann equation `i ρ'(t) = [H, ρ(t)]`. -/
theorem lvn_conservation_laws {n : ℕ}
    (ρ ρ' : ℝ → Matrix (Fin n) (Fin n) ℂ) (H : Matrix (Fin n) (Fin n) ℂ)
    (hderiv : ∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => ρ s i j) (ρ' t i j) t)
    (hlvn : ∀ t : ℝ, Complex.I • ρ' t = H * ρ t - ρ t * H) (t : ℝ) :
    (ρ t).trace = (ρ 0).trace ∧
      (ρ t * ρ t).trace = (ρ 0 * ρ 0).trace ∧
      (ρ t * H).trace = (ρ 0 * H).trace := by
  have hconst : ∀ (g : ℝ → ℂ), (∀ s : ℝ, HasDerivAt g 0 s) → g t = g 0 := fun g hg =>
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  exact ⟨hconst _ (fun s => lvn_trace_hasDerivAt_zero (hderiv s) (hlvn s)),
    hconst _ (fun s => lvn_purity_hasDerivAt_zero (hderiv s) (hlvn s)),
    hconst _ (fun s => lvn_energy_hasDerivAt_zero (hderiv s) (hlvn s))⟩

/-- **Frobenius-norm conservation for Hermitian `H`**: along any solution of
`i A'(t) = [H, A(t)]` with `H.IsHermitian`, `trace(A(t) A(t)ᴴ)` is constant in time. -/
theorem lvn_frobenius_conserved {n : ℕ}
    (A A' : ℝ → Matrix (Fin n) (Fin n) ℂ) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hderiv : ∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => A s i j) (A' t i j) t)
    (hlvn : ∀ t : ℝ, Complex.I • A' t = H * A t - A t * H) (t : ℝ) :
    (A t * (A t)ᴴ).trace = (A 0 * (A 0)ᴴ).trace := by
  apply is_const_of_deriv_eq_zero (f := fun s => (A s * (A s)ᴴ).trace)
  · intro s
    exact (hasDerivAt_matrix_trace
      (hasDerivAt_matrix_mul (hderiv s) (hasDerivAt_matrix_conjTranspose (hderiv s)))).differentiableAt
  · intro s
    have hd := hasDerivAt_matrix_trace
      (hasDerivAt_matrix_mul (hderiv s) (hasDerivAt_matrix_conjTranspose (hderiv s)))
    rw [hd.deriv]
    have hlvn_adj : Complex.I • (A' s)ᴴ = H * (A s)ᴴ - (A s)ᴴ * H := by
      have h1 := congr_arg Matrix.conjTranspose (hlvn s)
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        hH.eq, RCLike.star_def, Complex.conj_I, neg_smul] at h1
      have h2 := congr_arg Neg.neg h1
      simpa [sub_eq_add_neg, add_comm] using h2
    have hmul : Complex.I * (A' s * (A s)ᴴ + A s * (A' s)ᴴ).trace = 0 := by
      calc Complex.I * (A' s * (A s)ᴴ + A s * (A' s)ᴴ).trace
          = ((Complex.I • A' s) * (A s)ᴴ + A s * (Complex.I • (A' s)ᴴ)).trace := by
              rw [Matrix.trace_add, Matrix.trace_add, Matrix.smul_mul, Matrix.mul_smul,
                Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, mul_add]
        _ = ((H * A s - A s * H) * (A s)ᴴ + A s * (H * (A s)ᴴ - (A s)ᴴ * H)).trace := by
              rw [hlvn s, hlvn_adj]
        _ = (H * (A s * (A s)ᴴ)).trace - (A s * (A s)ᴴ * H).trace := by
              simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add, Matrix.trace_sub,
                Matrix.mul_assoc]
              ring
        _ = 0 := by
              rw [Matrix.trace_mul_comm H (A s * (A s)ᴴ), sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left Complex.I_ne_zero

/-- **Hermiticity preservation under Liouville–von Neumann evolution**: if `H` is Hermitian and
`ρ(0)` is Hermitian, then `ρ(t)` remains Hermitian for all `t : ℝ`. -/
theorem lvn_hermitian_conserved {n : ℕ}
    (ρ ρ' : ℝ → Matrix (Fin n) (Fin n) ℂ) {H : Matrix (Fin n) (Fin n) ℂ} (hH : H.IsHermitian)
    (hderiv : ∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => ρ s i j) (ρ' t i j) t)
    (hlvn : ∀ t : ℝ, Complex.I • ρ' t = H * ρ t - ρ t * H)
    (h0 : (ρ 0).IsHermitian) (t : ℝ) :
    (ρ t).IsHermitian := by
  let Δ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => ρ s - (ρ s)ᴴ
  let Δ' : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => ρ' s - (ρ' s)ᴴ
  have hΔ_deriv : ∀ s : ℝ, ∀ i j : Fin n, HasDerivAt (fun u => Δ u i j) (Δ' s i j) s :=
    fun s i j => (hderiv s i j).sub (hasDerivAt_matrix_conjTranspose (hderiv s) i j)
  have hΔ_lvn : ∀ s : ℝ, Complex.I • Δ' s = H * Δ s - Δ s * H := by
    intro s
    have hlvn_adj : Complex.I • (ρ' s)ᴴ = H * (ρ s)ᴴ - (ρ s)ᴴ * H := by
      have h1 := congr_arg Matrix.conjTranspose (hlvn s)
      simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
        hH.eq, RCLike.star_def, Complex.conj_I, neg_smul] at h1
      have h2 := congr_arg Neg.neg h1
      simpa [sub_eq_add_neg, add_comm] using h2
    simp only [Δ, Δ', smul_sub, hlvn s, hlvn_adj, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hfrob := lvn_frobenius_conserved Δ Δ' hH hΔ_deriv hΔ_lvn t
  have hΔ0 : Δ 0 = 0 := by simp [Δ, h0.eq]
  rw [hΔ0, Matrix.zero_mul, Matrix.trace_zero] at hfrob
  have hnorm : (Δ t * (Δ t)ᴴ).trace =
      ((∑ i : Fin n, ∑ j : Fin n, ‖Δ t i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [complex_mul_star_self]; push_cast; rfl
  rw [hnorm] at hfrob
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖Δ t i j‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hfrob
  have hΔt : Δ t = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (by nlinarith)
  exact (sub_eq_zero.mp hΔt).symm

/-- **Uniqueness of Liouville–von Neumann evolution** for a Hermitian Hamiltonian `H`: two global
solutions with the same initial state `ρ₁ 0 = ρ₂ 0` coincide for all `t : ℝ`. -/
theorem lvn_unique {n : ℕ}
    (ρ₁ ρ₁' ρ₂ ρ₂' : ℝ → Matrix (Fin n) (Fin n) ℂ) {H : Matrix (Fin n) (Fin n) ℂ}
    (hH : H.IsHermitian)
    (hderiv₁ : ∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => ρ₁ s i j) (ρ₁' t i j) t)
    (hderiv₂ : ∀ t : ℝ, ∀ i j : Fin n, HasDerivAt (fun s => ρ₂ s i j) (ρ₂' t i j) t)
    (hlvn₁ : ∀ t : ℝ, Complex.I • ρ₁' t = H * ρ₁ t - ρ₁ t * H)
    (hlvn₂ : ∀ t : ℝ, Complex.I • ρ₂' t = H * ρ₂ t - ρ₂ t * H)
    (h0 : ρ₁ 0 = ρ₂ 0) (t : ℝ) :
    ρ₁ t = ρ₂ t := by
  let Δ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => ρ₁ s - ρ₂ s
  let Δ' : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => ρ₁' s - ρ₂' s
  have hΔ_deriv : ∀ s : ℝ, ∀ i j : Fin n, HasDerivAt (fun u => Δ u i j) (Δ' s i j) s :=
    fun s i j => (hderiv₁ s i j).sub (hderiv₂ s i j)
  have hΔ_lvn : ∀ s : ℝ, Complex.I • Δ' s = H * Δ s - Δ s * H := by
    intro s
    simp only [Δ, Δ', smul_sub, hlvn₁ s, hlvn₂ s, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hfrob := lvn_frobenius_conserved Δ Δ' hH hΔ_deriv hΔ_lvn t
  have hΔ0 : Δ 0 = 0 := by simp [Δ, h0]
  rw [hΔ0, Matrix.zero_mul, Matrix.trace_zero] at hfrob
  have hnorm : (Δ t * (Δ t)ᴴ).trace =
      ((∑ i : Fin n, ∑ j : Fin n, ‖Δ t i j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    push_cast
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [complex_mul_star_self]; push_cast; rfl
  rw [hnorm] at hfrob
  have hsum : ∑ i : Fin n, ∑ j : Fin n, ‖Δ t i j‖ ^ 2 = 0 := Complex.ofReal_eq_zero.mp hfrob
  have hΔt : Δ t = 0 := by
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
      Finset.sum_nonneg fun b _ => sq_nonneg _).mp hsum i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact norm_eq_zero.mp (by nlinarith)
  exact sub_eq_zero.mp hΔt

end SovietLean.Landau1927
