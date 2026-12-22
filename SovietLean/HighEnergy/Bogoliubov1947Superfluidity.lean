module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# N. N. Bogoliubov (1947), *On the theory of superfluidity*

Entry: `entries/high-energy/1947-bogoliubov-theory-superfluidity/`.

This module formalizes the mathematical core of N. N. Bogoliubov's foundational 1947 paper
(«К теории сверхтекучести», *Известия Академии наук СССР. Серия физическая* **11** (1947),
№ 1, 77–90; simultaneous English publication: *Journal of Physics USSR* **11** (1947), 23–32),
introducing the **Bogoliubov canonical transformation**, diagonalizing the weakly interacting
Bose-gas quadratic Hamiltonian, and deriving the **Bogoliubov excitation spectrum** and
**Landau's critical velocity for superfluidity**:

1. **Bosonic Canonical Commutation Relations & Bogoliubov Canonical Transformation (1947, §2):**
   - Abstract `(k, -k)` bosonic mode algebra (`SatisfiesCCR`) over any `ℝ`-algebra (and `ℂ`-algebra)
     and concrete `2×2` para-unitary (`SU(1,1)`) Bogoliubov matrices `bogMatrix u v = !![u, v; v, u]`
     with symplectic form `sympJ = !![1, 0; 0, -1]`.
   - Exact CCR preservation iff characterization: the Bogoliubov transformation
     `b₁ = u • a₁ + v • a₂⁺`, `b₂ = u • a₂ + v • a₁⁺` preserves the bosonic CCR if and only if
     `u² - v² = 1` (`bogoliubov_preserves_ccr`, and `‖u‖² - ‖v‖² = 1` in the complex case
     `bogoliubov_preserves_ccr_complex`), matching the matrix para-unitarity condition
     `Bᵀ J B = J ↔ u² - v² = 1` (`bogMatrix_paraunitary_iff`).
   - Group closure, hyperbolic parameterization `u = cosh θ, v = sinh θ`, and explicit inverse
     `B(u, -v)` (`bogoliubov_group_closure`, `bogoliubov_hyperbolic_ccr`,
     `bogoliubov_hyperbolic_mul`, `bogoliubov_inverse`, `bogoliubov_operator_inverse`).

2. **Exact Diagonalization of the Bogoliubov Quadratic Hamiltonian (1947, §2):**
   - For `0 ≤ B < A` (in particular `A = ε + g`, `B = g` with kinetic energy `ε > 0` and
     condensate interaction `g = n U₀ > 0`), quasiparticle energy `E = √(A² - B²) = √(ε² + 2 g ε)`
     and Bogoliubov coefficients `u = √((A / E + 1) / 2)`, `v = √((A / E - 1) / 2)` satisfying
     `u² - v² = 1`, `u² + v² = A / E`, and `2 u v = B / E`.
   - Exact operator diagonalization in any associative `ℝ`-algebra with CCR
     (`bogoliubov_diagonalization_algebra`, `bogoliubov_diagonalization_bose`):
     `A • (a₁⁺ a₁ + a₂⁺ a₂) + B • (a₁⁺ a₂⁺ + a₂ a₁) = E • (b₁⁺ b₁ + b₂⁺ b₂) + (E - A) • 1`.
   - Concrete `2×2` matrix congruence diagonalization (`bogoliubov_diagonalization_matrix`):
     `B(u, -v)ᵀ * !![A, B; B, A] * B(u, -v) = !![E, 0; 0, E]`.
   - Ground-state energy shift `E - A = √(ε² + 2 g ε) - (ε + g)`: strictly negative
     (`ground_state_shift_neg`), bounded below by `-g² / (2 ε)` (`ground_state_shift_gt`), with
     renormalized remainder `0 < E - A + g² / (2 ε) < g³ / (2 ε²)` and exact UV asymptotic
     `ε² (E - A + g² / (2 ε)) → g³ / 2` (`ground_state_shift_renormalized_bound`,
     `ground_state_shift_renormalized_asymptotics`).
   - Quantum depletion `v² = (A - E) / (2 E)`: strictly positive for every `ε > 0, g > 0`
     (`quantum_depletion_pos`), vanishing at `g = 0` (`quantum_depletion_zero_interaction`),
     decaying as `g² / (4 ε²)` as `ε → ∞` (`quantum_depletion_high_energy`), and diverging as
     `g / (2 √(2 g ε))` as `ε → 0⁺` (`quantum_depletion_low_energy`,
     `quantum_depletion_low_energy_diverges`).

3. **Bogoliubov Excitation Spectrum & Landau's Superfluidity Criterion (1947, §3):**
   - Dispersion `bogoliubovSpectrum m g p = √((p² / (2 m))² + (g / m) p²)` and Bogoliubov sound
     speed `soundSpeed m g = √(g / m)`.
   - Equivalence with `√(ε² + 2 g ε)` at `ε = p² / (2 m)` (`bogoliubovSpectrum_eq_sqrt_eps`).
   - Low-momentum linear phonon branch `E(p) / p → √(g / m)` as `p → 0⁺` (`phonon_asymptotics`).
   - High-momentum free-particle branch `E(p) - p² / (2 m) → g` as `p → ∞`
     (`free_particle_asymptotics`).
   - Strict monotonicity and strict convexity of `p ↦ E(p)` on `[0, ∞)` and strict monotonicity of
     `p ↦ E(p) / p` on `(0, ∞)` (`bogoliubovSpectrum_strictMono`,
     `bogoliubovSpectrum_strictConvex`, `bogoliubovSpectrum_div_strictMono`).
   - Landau's Critical Velocity Theorem (`landau_critical_velocity`): `soundSpeed m g < E(p) / p`
     for all `p > 0` and `sInf { E(p) / p | p > 0 } = √(g / m) > 0`, contrasted with the ideal
     Bose gas (`g = 0`) where `sInf { E(p) / p | p > 0 } = 0`
     (`ideal_bose_gas_zero_critical_velocity`, `superfluidity_requires_repulsion`).

| Topic | Lean | Status |
|---|---|---|
| Bosonic CCR preservation iff `u² - v² = 1` | `bogoliubov_preserves_ccr` | proved |
| Complex CCR preservation iff `‖u‖² - ‖v‖² = 1` | `bogoliubov_preserves_ccr_complex` | proved |
| `2×2` para-unitary matrix iff `u² - v² = 1` | `bogMatrix_paraunitary_iff` | proved |
| Bogoliubov group closure & hyperbolic law | `bogoliubov_group_closure`, `bogoliubov_hyperbolic_mul` | proved |
| Explicit inverse `B(u, -v)` (matrix & operator) | `bogoliubov_inverse`, `bogoliubov_operator_inverse` | proved |
| Exact operator diagonalization of quadratic H | `bogoliubov_diagonalization_algebra` | proved |
| Matrix congruence diagonalization `B(u,-v)ᵀ H B(u,-v)` | `bogoliubov_diagonalization_matrix` | proved |
| Ground-state shift negativity & lower bound | `ground_state_shift_neg`, `ground_state_shift_gt` | proved |
| Renormalized ground-state UV bound & limit | `ground_state_shift_renormalized_bound`, `ground_state_shift_renormalized_asymptotics` | proved |
| Positive quantum depletion & UV/IR asymptotics | `quantum_depletion_pos`, `quantum_depletion_high_energy`, `quantum_depletion_low_energy` | proved |
| Low-momentum linear phonon asymptotics | `phonon_asymptotics` | proved |
| High-momentum free-particle asymptotics | `free_particle_asymptotics` | proved |
| Strict monotonicity & strict convexity of `E(p)` | `bogoliubovSpectrum_strictMono`, `bogoliubovSpectrum_strictConvex` | proved |
| Landau's critical velocity `v_c = √(g / m) > 0` | `landau_critical_velocity` | proved |
| Ideal Bose gas zero critical velocity (`g = 0`) | `ideal_bose_gas_zero_critical_velocity` | proved |
| Repulsive interaction iff `v_c > 0` | `superfluidity_requires_repulsion` | proved |
-/

@[expose] public section

namespace SovietLean.Bogoliubov1947

open scoped Matrix
open Filter Topology

/-!
## 1. Bosonic Canonical Commutation Relations & Bogoliubov Canonical Transformation (1947, §2)
-/

/-- Ring commutator `[x, y] = x * y - y * x`. -/
def comm {𝒜 : Type*} [Ring 𝒜] (x y : 𝒜) : 𝒜 :=
  x * y - y * x

/-- Canonical commutation relations (CCR) for a pair of bosonic momentum modes `(k, -k)` with
annihilation operators `a₁, a₂` and creation operators `a₁dag, a₂dag`:
`[a₁, a₁⁺] = 1`, `[a₂, a₂⁺] = 1`, and all cross-commutators vanish. -/
def SatisfiesCCR {𝒜 : Type*} [Ring 𝒜] (a₁ a₁dag a₂ a₂dag : 𝒜) : Prop :=
  comm a₁ a₁dag = 1 ∧
  comm a₂ a₂dag = 1 ∧
  comm a₁ a₂ = 0 ∧
  comm a₁ a₂dag = 0 ∧
  comm a₁dag a₂ = 0 ∧
  comm a₁dag a₂dag = 0

/-- First Bogoliubov quasiparticle annihilation operator `b₁ = u • a₁ + v • a₂⁺`. -/
def bogB₁ {R 𝒜 : Type*} [SMul R 𝒜] [Add 𝒜] (u v : R) (a₁ a₂dag : 𝒜) : 𝒜 :=
  u • a₁ + v • a₂dag

/-- First Bogoliubov quasiparticle creation operator `b₁⁺ = u • a₁⁺ + v • a₂`. -/
def bogB₁dag {R 𝒜 : Type*} [SMul R 𝒜] [Add 𝒜] (u v : R) (a₁dag a₂ : 𝒜) : 𝒜 :=
  u • a₁dag + v • a₂

/-- Second Bogoliubov quasiparticle annihilation operator `b₂ = u • a₂ + v • a₁⁺`. -/
def bogB₂ {R 𝒜 : Type*} [SMul R 𝒜] [Add 𝒜] (u v : R) (a₂ a₁dag : 𝒜) : 𝒜 :=
  u • a₂ + v • a₁dag

/-- Second Bogoliubov quasiparticle creation operator `b₂⁺ = u • a₂⁺ + v • a₁`. -/
def bogB₂dag {R 𝒜 : Type*} [SMul R 𝒜] [Add 𝒜] (u v : R) (a₂dag a₁ : 𝒜) : 𝒜 :=
  u • a₂dag + v • a₁

private lemma comm_self_zero {𝒜 : Type*} [Ring 𝒜] (x : 𝒜) : comm x x = 0 :=
  sub_self _

private lemma comm_swap {𝒜 : Type*} [Ring 𝒜] (x y : 𝒜) : comm x y = -comm y x := by
  simp only [comm, neg_sub]

private lemma comm_add_left {𝒜 : Type*} [Ring 𝒜] (x y z : 𝒜) :
    comm (x + y) z = comm x z + comm y z := by
  simp only [comm, add_mul, mul_add]
  abel

private lemma comm_add_right {𝒜 : Type*} [Ring 𝒜] (x y z : 𝒜) :
    comm x (y + z) = comm x y + comm x z := by
  simp only [comm, mul_add, add_mul]
  abel

private lemma comm_smul_smul {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    (u v : R) (x y : 𝒜) :
    comm (u • x) (v • y) = (u * v) • comm x y := by
  simp only [comm, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, smul_sub,
    mul_comm v u]

private lemma comm_eq_zero_swap {𝒜 : Type*} [Ring 𝒜] {x y : 𝒜} (h : comm x y = 0) :
    comm y x = 0 := by
  rw [comm_swap, h, neg_zero]

private lemma comm_bogB₁_bogB₁dag {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v u' v' : R) :
    comm (bogB₁ u v a₁ a₂dag) (bogB₁dag u' v' a₁dag a₂) = (u * u' - v * v') • (1 : 𝒜) := by
  rcases hccr with ⟨h1, h2, h12, _, _, h1d2d⟩
  have h2d1d : comm a₂dag a₁dag = 0 := comm_eq_zero_swap h1d2d
  have h2d2 : comm a₂dag a₂ = -1 := by rw [comm_swap, h2]
  simp only [bogB₁, bogB₁dag, comm_add_left, comm_add_right, comm_smul_smul,
    h1, h12, h2d1d, h2d2, smul_zero, add_zero, zero_add, smul_neg, sub_smul]
  rw [sub_eq_add_neg]

private lemma comm_bogB₂_bogB₂dag {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v u' v' : R) :
    comm (bogB₂ u v a₂ a₁dag) (bogB₂dag u' v' a₂dag a₁) = (u * u' - v * v') • (1 : 𝒜) := by
  rcases hccr with ⟨h1, h2, h12, _, _, h1d2d⟩
  have h21 : comm a₂ a₁ = 0 := comm_eq_zero_swap h12
  have h1d1 : comm a₁dag a₁ = -1 := by rw [comm_swap, h1]
  simp only [bogB₂, bogB₂dag, comm_add_left, comm_add_right, comm_smul_smul,
    h2, h21, h1d2d, h1d1, smul_zero, add_zero, zero_add, smul_neg, sub_smul]
  rw [sub_eq_add_neg]

private lemma comm_bogB₁_bogB₂ {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v : R) :
    comm (bogB₁ u v a₁ a₂dag) (bogB₂ u v a₂ a₁dag) = 0 := by
  rcases hccr with ⟨h1, h2, h12, _, _, h1d2d⟩
  have h2d1d : comm a₂dag a₁dag = 0 := comm_eq_zero_swap h1d2d
  have h2d2 : comm a₂dag a₂ = -1 := by rw [comm_swap, h2]
  simp only [bogB₁, bogB₂, comm_add_left, comm_add_right, comm_smul_smul,
    h1, h12, h2d2, h2d1d, smul_zero, add_zero, zero_add, smul_neg, mul_comm v u,
    neg_add_cancel]

private lemma comm_bogB₁_bogB₂dag {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v u' v' : R) :
    comm (bogB₁ u v a₁ a₂dag) (bogB₂dag u' v' a₂dag a₁) = 0 := by
  rcases hccr with ⟨_, _, _, h12d, _, _⟩
  have h2d1 : comm a₂dag a₁ = 0 := comm_eq_zero_swap h12d
  simp only [bogB₁, bogB₂dag, comm_add_left, comm_add_right, comm_smul_smul,
    h12d, h2d1, comm_self_zero, smul_zero, add_zero]

private lemma comm_bogB₁dag_bogB₂ {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v u' v' : R) :
    comm (bogB₁dag u' v' a₁dag a₂) (bogB₂ u v a₂ a₁dag) = 0 := by
  rcases hccr with ⟨_, _, _, _, h1d2, _⟩
  have h21d : comm a₂ a₁dag = 0 := comm_eq_zero_swap h1d2
  simp only [bogB₁dag, bogB₂, comm_add_left, comm_add_right, comm_smul_smul,
    h1d2, h21d, comm_self_zero, smul_zero, add_zero]

private lemma comm_bogB₁dag_bogB₂dag {R 𝒜 : Type*} [CommRing R] [Ring 𝒜] [Algebra R 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u' v' : R) :
    comm (bogB₁dag u' v' a₁dag a₂) (bogB₂dag u' v' a₂dag a₁) = 0 := by
  rcases hccr with ⟨h1, h2, h12, _, _, h1d2d⟩
  have h21 : comm a₂ a₁ = 0 := comm_eq_zero_swap h12
  have h1d1 : comm a₁dag a₁ = -1 := by rw [comm_swap, h1]
  simp only [bogB₁dag, bogB₂dag, comm_add_left, comm_add_right, comm_smul_smul,
    h1d2d, h1d1, h2, h21, smul_zero, add_zero, zero_add, smul_neg, mul_comm v' u',
    add_neg_cancel]

/-- **Bosonic CCR preservation theorem (Bogoliubov 1947, §2):**
Over any nontrivial associative `ℝ`-algebra `𝒜`, the real Bogoliubov transformation
`b₁ = u • a₁ + v • a₂⁺`, `b₂ = u • a₂ + v • a₁⁺` preserves the canonical commutation relations
if and only if `u² - v² = 1`. -/
theorem bogoliubov_preserves_ccr {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜] [Nontrivial 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v : ℝ) :
    SatisfiesCCR (bogB₁ u v a₁ a₂dag) (bogB₁dag u v a₁dag a₂)
      (bogB₂ u v a₂ a₁dag) (bogB₂dag u v a₂dag a₁) ↔ u ^ 2 - v ^ 2 = 1 := by
  constructor
  · intro hb
    have h1 := hb.1
    rw [comm_bogB₁_bogB₁dag hccr] at h1
    have h1' : algebraMap ℝ 𝒜 (u ^ 2 - v ^ 2) = algebraMap ℝ 𝒜 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_one, sq, sq]
      exact h1
    exact (algebraMap ℝ 𝒜).injective h1'
  · intro huv
    have huv' : u * u - v * v = 1 := by simpa [sq] using huv
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [comm_bogB₁_bogB₁dag hccr, huv', one_smul]
    · rw [comm_bogB₂_bogB₂dag hccr, huv', one_smul]
    · exact comm_bogB₁_bogB₂ hccr u v
    · exact comm_bogB₁_bogB₂dag hccr u v u v
    · exact comm_bogB₁dag_bogB₂ hccr u v u v
    · exact comm_bogB₁dag_bogB₂dag hccr u v

/-- **Complex bosonic CCR preservation theorem (`SU(1,1)`):**
Over any nontrivial associative `ℂ`-algebra `𝒜`, the complex Bogoliubov transformation
`b₁ = u • a₁ + v • a₂⁺`, `b₁⁺ = u* • a₁⁺ + v* • a₂`, `b₂ = u • a₂ + v • a₁⁺`,
`b₂⁺ = u* • a₂⁺ + v* • a₁` preserves the bosonic CCR if and only if `‖u‖² - ‖v‖² = 1`. -/
theorem bogoliubov_preserves_ccr_complex {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [Nontrivial 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v : ℂ) :
    SatisfiesCCR (bogB₁ u v a₁ a₂dag) (bogB₁dag (star u) (star v) a₁dag a₂)
      (bogB₂ u v a₂ a₁dag) (bogB₂dag (star u) (star v) a₂dag a₁) ↔
      ‖u‖ ^ 2 - ‖v‖ ^ 2 = 1 := by
  have hnorm : u * star u - v * star v = ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Complex.star_def, Complex.mul_conj', Complex.ofReal_sub, Complex.ofReal_pow]
  constructor
  · intro hb
    have h1 := hb.1
    rw [comm_bogB₁_bogB₁dag hccr, hnorm] at h1
    have h1' : algebraMap ℂ 𝒜 ((‖u‖ ^ 2 - ‖v‖ ^ 2 : ℝ) : ℂ) = algebraMap ℂ 𝒜 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_one]
      exact h1
    have hc := (algebraMap ℂ 𝒜).injective h1'
    exact_mod_cast hc
  · intro huv
    have hc : u * star u - v * star v = 1 := by
      rw [hnorm, huv, Complex.ofReal_one]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [comm_bogB₁_bogB₁dag hccr, hc, one_smul]
    · rw [comm_bogB₂_bogB₂dag hccr, hc, one_smul]
    · exact comm_bogB₁_bogB₂ hccr u v
    · exact comm_bogB₁_bogB₂dag hccr u v (star u) (star v)
    · exact comm_bogB₁dag_bogB₂ hccr u v (star u) (star v)
    · exact comm_bogB₁dag_bogB₂dag hccr (star u) (star v)

/-- Concrete `2×2` Bogoliubov transformation matrix `B(u, v) = !![u, v; v, u]`. -/
def bogMatrix (u v : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u, v; v, u]

/-- Bosonic symplectic (para-unitary) metric `J = diag(1, -1)`. -/
def sympJ : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0; 0, -1]

/-- The Bogoliubov matrix `B(u, v)` is symmetric. -/
lemma bogMatrix_transpose (u v : ℝ) : (bogMatrix u v)ᵀ = bogMatrix u v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bogMatrix]

/-- Determinant of `B(u, v)` is `u² - v²`. -/
theorem bogMatrix_det (u v : ℝ) : (bogMatrix u v).det = u ^ 2 - v ^ 2 := by
  simp [bogMatrix, Matrix.det_fin_two, sq]

/-- **Para-unitarity (`SU(1,1)`) characterization of `2×2` Bogoliubov matrices:**
`B(u, v)ᵀ J B(u, v) = J` if and only if `u² - v² = 1`. -/
theorem bogMatrix_paraunitary_iff (u v : ℝ) :
    (bogMatrix u v)ᵀ * sympJ * bogMatrix u v = sympJ ↔ u ^ 2 - v ^ 2 = 1 := by
  constructor
  · intro h
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [bogMatrix, sympJ, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at h00
    linarith
  · intro huv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [bogMatrix, sympJ, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linarith

/-- Product of two Bogoliubov matrices: `B(u₁, v₁) B(u₂, v₂) = B(u₁ u₂ + v₁ v₂, u₁ v₂ + v₁ u₂)`. -/
theorem bogMatrix_mul (u₁ v₁ u₂ v₂ : ℝ) :
    bogMatrix u₁ v₁ * bogMatrix u₂ v₂ =
      bogMatrix (u₁ * u₂ + v₁ * v₂) (u₁ * v₂ + v₁ * u₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bogMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

/-- **Group closure of the Bogoliubov condition `u² - v² = 1`:**
Composing two canonical Bogoliubov transformations yields a canonical Bogoliubov transformation. -/
theorem bogoliubov_group_closure {u₁ v₁ u₂ v₂ : ℝ}
    (h₁ : u₁ ^ 2 - v₁ ^ 2 = 1) (h₂ : u₂ ^ 2 - v₂ ^ 2 = 1) :
    (u₁ * u₂ + v₁ * v₂) ^ 2 - (u₁ * v₂ + v₁ * u₂) ^ 2 = 1 := by
  have hmul : (u₁ * u₂ + v₁ * v₂) ^ 2 - (u₁ * v₂ + v₁ * u₂) ^ 2 =
      (u₁ ^ 2 - v₁ ^ 2) * (u₂ ^ 2 - v₂ ^ 2) := by ring
  rw [hmul, h₁, h₂, mul_one]

/-- **Hyperbolic parameterization:** `(u, v) = (cosh θ, sinh θ)` satisfies `u² - v² = 1`. -/
theorem bogoliubov_hyperbolic_ccr (θ : ℝ) :
    Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 :=
  Real.cosh_sq_sub_sinh_sq θ

/-- **One-parameter hyperbolic group law:**
`B(cosh θ₁, sinh θ₁) * B(cosh θ₂, sinh θ₂) = B(cosh (θ₁ + θ₂), sinh (θ₁ + θ₂))`. -/
theorem bogoliubov_hyperbolic_mul (θ₁ θ₂ : ℝ) :
    bogMatrix (Real.cosh θ₁) (Real.sinh θ₁) * bogMatrix (Real.cosh θ₂) (Real.sinh θ₂) =
      bogMatrix (Real.cosh (θ₁ + θ₂)) (Real.sinh (θ₁ + θ₂)) := by
  rw [bogMatrix_mul, Real.cosh_add, Real.sinh_add]
  congr 1
  ring

/-- **Explicit matrix inverse:** when `u² - v² = 1`, `B(u, -v)` is the two-sided inverse of
`B(u, v)`. -/
theorem bogoliubov_inverse {u v : ℝ} (huv : u ^ 2 - v ^ 2 = 1) :
    bogMatrix u v * bogMatrix u (-v) = 1 ∧ bogMatrix u (-v) * bogMatrix u v = 1 := by
  have h1 : bogMatrix u v * bogMatrix u (-v) = 1 := by
    rw [bogMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [bogMatrix, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
      linarith
  have h2 : bogMatrix u (-v) * bogMatrix u v = 1 := by
    rw [bogMatrix_mul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [bogMatrix, Matrix.one_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
      linarith
  exact ⟨h1, h2⟩

/-- **Explicit operator inverse:** when `u² - v² = 1`, applying the inverse Bogoliubov
transformation `(u, -v)` to `(b₁, b₁⁺, b₂, b₂⁺)` recovers `(a₁, a₁⁺, a₂, a₂⁺)`. -/
theorem bogoliubov_operator_inverse {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {u v : ℝ} (huv : u ^ 2 - v ^ 2 = 1) (a₁ a₁dag a₂ a₂dag : 𝒜) :
    bogB₁ u (-v) (bogB₁ u v a₁ a₂dag) (bogB₂dag u v a₂dag a₁) = a₁ ∧
    bogB₁dag u (-v) (bogB₁dag u v a₁dag a₂) (bogB₂ u v a₂ a₁dag) = a₁dag ∧
    bogB₂ u (-v) (bogB₂ u v a₂ a₁dag) (bogB₁dag u v a₁dag a₂) = a₂ ∧
    bogB₂dag u (-v) (bogB₂dag u v a₂dag a₁) (bogB₁ u v a₁ a₂dag) = a₂dag := by
  have h1 : ∀ x y : 𝒜, u • (u • x + v • y) + (-v) • (u • y + v • x) = x := by
    intro x y
    calc
      u • (u • x + v • y) + (-v) • (u • y + v • x)
          = (u ^ 2 - v ^ 2) • x + (u * v - v * u) • y := by module
      _ = x := by simp [huv, mul_comm v u]
  exact ⟨h1 a₁ a₂dag, h1 a₁dag a₂, h1 a₂ a₁dag, h1 a₂dag a₁⟩

/-!
## 2. Exact Diagonalization of the Bogoliubov Quadratic Hamiltonian (1947, §2)
-/

/-- Bogoliubov quasiparticle energy `E(A, B) = √(A² - B²)`. For `A = ε + g` and `B = g`, this is
`√(ε² + 2 g ε)`. -/
noncomputable def bogEnergy (A B : ℝ) : ℝ :=
  Real.sqrt (A ^ 2 - B ^ 2)

/-- First Bogoliubov coefficient `u(A, B) = √((A / E + 1) / 2)`. -/
noncomputable def bogU (A B : ℝ) : ℝ :=
  Real.sqrt ((A / bogEnergy A B + 1) / 2)

/-- Second Bogoliubov coefficient `v(A, B) = √((A / E - 1) / 2)`. -/
noncomputable def bogV (A B : ℝ) : ℝ :=
  Real.sqrt ((A / bogEnergy A B - 1) / 2)

/-- Concrete `2×2` quadratic Bogoliubov Hamiltonian matrix `H(A, B) = !![A, B; B, A]`. -/
def bogHamiltonianMatrix (A B : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![A, B; B, A]

private lemma bogEnergy_sub_sq_pos {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) : 0 < A ^ 2 - B ^ 2 := by
  nlinarith

/-- Positivity of the Bogoliubov quasiparticle energy `E = √(A² - B²) > 0` for `0 ≤ B < A`. -/
theorem bogEnergy_pos {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) : 0 < bogEnergy A B :=
  Real.sqrt_pos.mpr (bogEnergy_sub_sq_pos hB hBA)

/-- Exact square of the quasiparticle energy: `E² = A² - B²`. -/
theorem bogEnergy_sq {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    bogEnergy A B ^ 2 = A ^ 2 - B ^ 2 :=
  Real.sq_sqrt (bogEnergy_sub_sq_pos hB hBA).le

/-- For `0 ≤ B < A`, `E ≤ A`. -/
theorem bogEnergy_le {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) : bogEnergy A B ≤ A := by
  have hA : 0 ≤ A := le_trans hB hBA.le
  rw [bogEnergy, Real.sqrt_le_left hA]
  nlinarith

/-- For `0 < B < A`, `E = √(A² - B²) < A`. -/
theorem bogEnergy_lt {A B : ℝ} (hB : 0 < B) (hBA : B < A) : bogEnergy A B < A := by
  rw [bogEnergy, Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Specialization to the weakly interacting Bose gas (`A = ε + g`, `B = g`):
`bogEnergy (ε + g) g = √(ε² + 2 g ε)`. -/
theorem bogEnergy_bose_eq (ε g : ℝ) :
    bogEnergy (ε + g) g = Real.sqrt (ε ^ 2 + 2 * g * ε) := by
  simp only [bogEnergy]
  congr 1
  ring

private lemma one_le_div_bogEnergy {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    1 ≤ A / bogEnergy A B :=
  (one_le_div (bogEnergy_pos hB hBA)).mpr (bogEnergy_le hB hBA)

/-- Exact square `u² = (A / E + 1) / 2`. -/
theorem bogU_sq {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    bogU A B ^ 2 = (A / bogEnergy A B + 1) / 2 := by
  have h1 := one_le_div_bogEnergy hB hBA
  exact Real.sq_sqrt (by linarith)

/-- Exact square `v² = (A / E - 1) / 2`. -/
theorem bogV_sq {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    bogV A B ^ 2 = (A / bogEnergy A B - 1) / 2 := by
  have h1 := one_le_div_bogEnergy hB hBA
  exact Real.sq_sqrt (by linarith)

/-- The Bogoliubov coefficients satisfy the canonical hyperbola identity `u² - v² = 1`. -/
theorem bogUV_ccr {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    bogU A B ^ 2 - bogV A B ^ 2 = 1 := by
  rw [bogU_sq hB hBA, bogV_sq hB hBA]
  ring

/-- The Bogoliubov coefficients satisfy `u² + v² = A / E`. -/
theorem bogUV_sum_sq {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    bogU A B ^ 2 + bogV A B ^ 2 = A / bogEnergy A B := by
  rw [bogU_sq hB hBA, bogV_sq hB hBA]
  ring

/-- The Bogoliubov coefficients satisfy `2 u v = B / E`. -/
theorem bogUV_two_mul {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    2 * bogU A B * bogV A B = B / bogEnergy A B := by
  have hEpos : 0 < bogEnergy A B := bogEnergy_pos hB hBA
  have hEsq : bogEnergy A B ^ 2 = A ^ 2 - B ^ 2 := bogEnergy_sq hB hBA
  have hlhs_nonneg : 0 ≤ 2 * bogU A B * bogV A B :=
    mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  have hrhs_nonneg : 0 ≤ B / bogEnergy A B := div_nonneg hB hEpos.le
  have hsq : (2 * bogU A B * bogV A B) ^ 2 = (B / bogEnergy A B) ^ 2 := by
    have hmul : (2 * bogU A B * bogV A B) ^ 2 = 4 * bogU A B ^ 2 * bogV A B ^ 2 := by ring
    rw [hmul, bogU_sq hB hBA, bogV_sq hB hBA]
    have hEne : bogEnergy A B ≠ 0 := hEpos.ne'
    field_simp
    nlinarith [hEsq]
  nlinarith [sq_nonneg (2 * bogU A B * bogV A B - B / bogEnergy A B)]

/-- Exact operator expansion of the quasiparticle number sum `b₁⁺ b₁ + b₂⁺ b₂` in terms of the
original `(k, -k)` boson operators for any real Bogoliubov parameters `u, v`. -/
theorem bogoliubov_number_sum_identity {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag) (u v : ℝ) :
    bogB₁dag u v a₁dag a₂ * bogB₁ u v a₁ a₂dag +
      bogB₂dag u v a₂dag a₁ * bogB₂ u v a₂ a₁dag =
    (u ^ 2 + v ^ 2) • (a₁dag * a₁ + a₂dag * a₂) +
      (2 * u * v) • (a₁dag * a₂dag + a₂ * a₁) +
      (2 * v ^ 2) • (1 : 𝒜) := by
  rcases hccr with ⟨h1, h2, h12, _, _, h1d2d⟩
  have ha₁ : a₁ * a₁dag = a₁dag * a₁ + 1 := eq_add_of_sub_eq' h1
  have ha₂ : a₂ * a₂dag = a₂dag * a₂ + 1 := eq_add_of_sub_eq' h2
  have ha₁₂ : a₁ * a₂ = a₂ * a₁ := sub_eq_zero.mp h12
  have ha₂d₁d : a₂dag * a₁dag = a₁dag * a₂dag := (sub_eq_zero.mp h1d2d).symm
  simp only [bogB₁, bogB₁dag, bogB₂, bogB₂dag, add_mul, mul_add,
    Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ha₁, ha₂, ha₁₂, ha₂d₁d]
  module

/-- **Exact algebraic diagonalization of the Bogoliubov quadratic Hamiltonian (1947, §2):**
In any associative `ℝ`-algebra with bosonic CCR (`[a₁, a₁⁺] = [a₂, a₂⁺] = 1`, commuting modes),
for any `0 ≤ B < A` with `E = √(A² - B²)`, `u = bogU A B`, `v = bogV A B`:
`A • (a₁⁺ a₁ + a₂⁺ a₂) + B • (a₁⁺ a₂⁺ + a₂ a₁) = E • (b₁⁺ b₁ + b₂⁺ b₂) + (E - A) • 1`. -/
theorem bogoliubov_diagonalization_algebra {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag)
    {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    let E := bogEnergy A B
    let u := bogU A B
    let v := bogV A B
    A • (a₁dag * a₁ + a₂dag * a₂) + B • (a₁dag * a₂dag + a₂ * a₁) =
      E • (bogB₁dag u v a₁dag a₂ * bogB₁ u v a₁ a₂dag +
        bogB₂dag u v a₂dag a₁ * bogB₂ u v a₂ a₁dag) +
      (E - A) • (1 : 𝒜) := by
  intro E u v
  have hEne : E ≠ 0 := (bogEnergy_pos hB hBA).ne'
  have hsum : E * (u ^ 2 + v ^ 2) = A := by
    change bogEnergy A B * (bogU A B ^ 2 + bogV A B ^ 2) = A
    rw [bogUV_sum_sq hB hBA, mul_div_cancel₀ _ hEne]
  have hprod : E * (2 * u * v) = B := by
    change bogEnergy A B * (2 * bogU A B * bogV A B) = B
    rw [bogUV_two_mul hB hBA, mul_div_cancel₀ _ hEne]
  have hshift : E * (2 * v ^ 2) = A - E := by
    change bogEnergy A B * (2 * bogV A B ^ 2) = A - bogEnergy A B
    have hEne' : bogEnergy A B ≠ 0 := hEne
    rw [bogV_sq hB hBA]
    field_simp [hEne']
  rw [bogoliubov_number_sum_identity hccr u v]
  simp only [smul_add, smul_smul, hsum, hprod, hshift]
  module

/-- **Bose-gas quadratic Hamiltonian diagonalization:** specialization of
`bogoliubov_diagonalization_algebra` to `A = ε + g`, `B = g` (`ε > 0, g ≥ 0`), where
`E = √(ε² + 2 g ε)`. -/
theorem bogoliubov_diagonalization_bose {𝒜 : Type*} [Ring 𝒜] [Algebra ℝ 𝒜]
    {a₁ a₁dag a₂ a₂dag : 𝒜} (hccr : SatisfiesCCR a₁ a₁dag a₂ a₂dag)
    {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) :
    let E := Real.sqrt (ε ^ 2 + 2 * g * ε)
    let u := bogU (ε + g) g
    let v := bogV (ε + g) g
    (ε + g) • (a₁dag * a₁ + a₂dag * a₂) + g • (a₁dag * a₂dag + a₂ * a₁) =
      E • (bogB₁dag u v a₁dag a₂ * bogB₁ u v a₁ a₂dag +
        bogB₂dag u v a₂dag a₁ * bogB₂ u v a₂ a₁dag) +
      (E - (ε + g)) • (1 : 𝒜) := by
  have h := bogoliubov_diagonalization_algebra hccr hg (by linarith : g < ε + g)
  simpa only [bogEnergy_bose_eq] using h

/-- **Concrete `2×2` symplectic congruence diagonalization:**
`B(u, -v)ᵀ * !![A, B; B, A] * B(u, -v) = !![E, 0; 0, E]`. -/
theorem bogoliubov_diagonalization_matrix {A B : ℝ} (hB : 0 ≤ B) (hBA : B < A) :
    (bogMatrix (bogU A B) (-(bogV A B)))ᵀ * bogHamiltonianMatrix A B *
      bogMatrix (bogU A B) (-(bogV A B)) =
    !![bogEnergy A B, 0; 0, bogEnergy A B] := by
  have hEpos : 0 < bogEnergy A B := bogEnergy_pos hB hBA
  have hEne : bogEnergy A B ≠ 0 := hEpos.ne'
  have hEsq : bogEnergy A B ^ 2 = A ^ 2 - B ^ 2 := bogEnergy_sq hB hBA
  have hsum : bogU A B ^ 2 + bogV A B ^ 2 = A / bogEnergy A B := bogUV_sum_sq hB hBA
  have hmul : 2 * bogU A B * bogV A B = B / bogEnergy A B := bogUV_two_mul hB hBA
  have hdiag :
      bogU A B * (A * bogU A B + B * -bogV A B) +
        -bogV A B * (B * bogU A B + A * -bogV A B) = bogEnergy A B := by
    have hrew : bogU A B * (A * bogU A B + B * -bogV A B) +
        -bogV A B * (B * bogU A B + A * -bogV A B) =
        A * (bogU A B ^ 2 + bogV A B ^ 2) - B * (2 * bogU A B * bogV A B) := by ring
    rw [hrew, hsum, hmul]
    field_simp
    linarith [hEsq]
  have hoff :
      bogU A B * (A * -bogV A B + B * bogU A B) +
        -bogV A B * (B * -bogV A B + A * bogU A B) = 0 := by
    have hrew : bogU A B * (A * -bogV A B + B * bogU A B) +
        -bogV A B * (B * -bogV A B + A * bogU A B) =
        B * (bogU A B ^ 2 + bogV A B ^ 2) - A * (2 * bogU A B * bogV A B) := by ring
    rw [hrew, hsum, hmul]
    field_simp
    ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [bogMatrix, bogHamiltonianMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith
  · linarith
  · linarith
  · linarith

/-!
### Ground-State Energy Shift & Quantum Depletion
-/

/-- Per-mode Bogoliubov ground-state zero-point energy shift `E - (ε + g) = √(ε² + 2 g ε) - (ε + g)`. -/
noncomputable def groundStateShift (ε g : ℝ) : ℝ :=
  Real.sqrt (ε ^ 2 + 2 * g * ε) - (ε + g)

/-- Per-mode quantum depletion `v_k² = ⟨a_k⁺ a_k⟩₀` out of the Bose–Einstein condensate in the
Bogoliubov ground state. -/
noncomputable def quantumDepletion (ε g : ℝ) : ℝ :=
  bogV (ε + g) g ^ 2

private lemma sqrt_bose_gt_eps {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g) :
    ε < Real.sqrt (ε ^ 2 + 2 * g * ε) := by
  rw [Real.lt_sqrt hε.le]
  nlinarith

private lemma sqrt_bose_lt_add {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g) :
    Real.sqrt (ε ^ 2 + 2 * g * ε) < ε + g := by
  rw [Real.sqrt_lt' (by linarith)]
  nlinarith

/-- Rationalized identity for the ground-state energy shift:
`√(ε² + 2 g ε) - (ε + g) = -g² / (√(ε² + 2 g ε) + ε + g)`. -/
theorem ground_state_shift_eq {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) :
    groundStateShift ε g = -(g ^ 2) / (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g)) := by
  have hden : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g) := by
    have := Real.sqrt_nonneg (ε ^ 2 + 2 * g * ε)
    linarith
  have hsq : Real.sqrt (ε ^ 2 + 2 * g * ε) ^ 2 = ε ^ 2 + 2 * g * ε :=
    Real.sq_sqrt (by nlinarith)
  rw [groundStateShift, eq_div_iff hden.ne']
  nlinarith

/-- **Negative zero-point energy shift:** for `ε > 0` and `g > 0`, `E - (ε + g) < 0`
(the Bogoliubov interaction strictly lowers the ground-state energy per mode). -/
theorem ground_state_shift_neg {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g) :
    groundStateShift ε g < 0 := by
  rw [groundStateShift]
  linarith [sqrt_bose_lt_add hε hg]

/-- **Lower bound on the ground-state shift:** for `ε > 0` and `g > 0`,
`-(g² / (2 ε)) < √(ε² + 2 g ε) - (ε + g)`. -/
theorem ground_state_shift_gt {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g) :
    -(g ^ 2 / (2 * ε)) < groundStateShift ε g := by
  rw [ground_state_shift_eq hε hg.le]
  have hgt : 2 * ε < Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g) := by
    linarith [sqrt_bose_gt_eps hε hg]
  have hdiv : g ^ 2 / (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g)) < g ^ 2 / (2 * ε) :=
    div_lt_div_of_pos_left (sq_pos_of_pos hg) (by linarith) hgt
  linarith [neg_div (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g)) (g ^ 2)]

/-- **UV renormalization bound (Lee–Huang–Yang counterterm):**
Adding the second-order Born counterterm `g² / (2 ε)` to `groundStateShift ε g` leaves a strictly
positive `O(g³ / ε²)` remainder:
`0 < (√(ε² + 2 g ε) - (ε + g)) + g² / (2 ε) < g³ / (2 ε²)`. -/
theorem ground_state_shift_renormalized_bound {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g) :
    0 < groundStateShift ε g + g ^ 2 / (2 * ε) ∧
    groundStateShift ε g + g ^ 2 / (2 * ε) < g ^ 3 / (2 * ε ^ 2) := by
  have hpos : 0 < groundStateShift ε g + g ^ 2 / (2 * ε) := by
    linarith [ground_state_shift_gt hε hg]
  refine ⟨hpos, ?_⟩
  set E := Real.sqrt (ε ^ 2 + 2 * g * ε)
  have hEgt : ε < E := sqrt_bose_gt_eps hε hg
  have hElt : E < ε + g := sqrt_bose_lt_add hε hg
  have hden : 0 < E + (ε + g) := by linarith
  have hident : groundStateShift ε g + g ^ 2 / (2 * ε) =
      g ^ 2 * (E + g - ε) / (2 * ε * (E + (ε + g))) := by
    rw [ground_state_shift_eq hε hg.le]
    dsimp only [E]
    field_simp
    ring
  rw [hident]
  have hnum : g ^ 2 * (E + g - ε) < g ^ 2 * (2 * g) := by
    have : E + g - ε < 2 * g := by linarith
    nlinarith [sq_pos_of_pos hg]
  have hden_gt : 4 * ε ^ 2 < 2 * ε * (E + (ε + g)) := by nlinarith
  have h1 : g ^ 2 * (E + g - ε) / (2 * ε * (E + (ε + g))) <
      g ^ 2 * (2 * g) / (2 * ε * (E + (ε + g))) :=
    div_lt_div_of_pos_right hnum (by positivity)
  have h2 : g ^ 2 * (2 * g) / (2 * ε * (E + (ε + g))) < g ^ 2 * (2 * g) / (4 * ε ^ 2) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) hden_gt
  have h3 : g ^ 2 * (2 * g) / (4 * ε ^ 2) = g ^ 3 / (2 * ε ^ 2) := by
    field_simp
    ring
  linarith

private lemma tendsto_sqrt_bose_div_atTop (g : ℝ) :
    Tendsto (fun ε => Real.sqrt (ε ^ 2 + 2 * g * ε) / ε) atTop (nhds 1) := by
  have h1 : Tendsto (fun ε : ℝ => 1 + 2 * g * ε⁻¹) atTop (nhds 1) := by
    have hinv : Tendsto (fun ε : ℝ => 2 * g * ε⁻¹) atTop (nhds 0) := by
      simpa using (tendsto_inv_atTop_zero.const_mul (2 * g))
    simpa using tendsto_const_nhds.add hinv
  have hsqrt : Tendsto (fun ε : ℝ => Real.sqrt (1 + 2 * g * ε⁻¹)) atTop (nhds 1) := by
    simpa [Function.comp_def, Real.sqrt_one] using (Real.continuous_sqrt.tendsto 1).comp h1
  refine hsqrt.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (-2 * g))] with ε hε
  have hεpos : 0 < ε := lt_of_le_of_lt (le_max_left _ _) hε
  have hεg : -2 * g < ε := lt_of_le_of_lt (le_max_right _ _) hε
  have hrad : 0 ≤ ε ^ 2 + 2 * g * ε := by nlinarith
  have h1pos : 0 ≤ 1 + 2 * g * ε⁻¹ := by
    have hmul : 1 + 2 * g * ε⁻¹ = (ε ^ 2 + 2 * g * ε) / ε ^ 2 := by field_simp
    rw [hmul]
    exact div_nonneg hrad (sq_nonneg ε)
  rw [eq_div_iff hεpos.ne']
  calc Real.sqrt (1 + 2 * g * ε⁻¹) * ε
      = Real.sqrt (1 + 2 * g * ε⁻¹) * Real.sqrt (ε ^ 2) := by rw [Real.sqrt_sq hεpos.le]
    _ = Real.sqrt ((1 + 2 * g * ε⁻¹) * ε ^ 2) := (Real.sqrt_mul h1pos (ε ^ 2)).symm
    _ = Real.sqrt (ε ^ 2 + 2 * g * ε) := by congr 1; field_simp

private lemma tendsto_sqrt_bose_sub_atTop {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun ε => Real.sqrt (ε ^ 2 + 2 * g * ε) - ε) atTop (nhds g) := by
  have hdiv := tendsto_sqrt_bose_div_atTop g
  have hden : Tendsto (fun ε => Real.sqrt (ε ^ 2 + 2 * g * ε) / ε + 1) atTop (nhds 2) := by
    simpa [show (1 : ℝ) + 1 = 2 by norm_num] using hdiv.add (tendsto_const_nhds (x := (1 : ℝ)))
  have hlim : Tendsto (fun ε => 2 * g / (Real.sqrt (ε ^ 2 + 2 * g * ε) / ε + 1))
      atTop (nhds (2 * g / 2)) :=
    tendsto_const_nhds.div hden (by norm_num)
  rw [show 2 * g / 2 = g by ring] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
  have hE : 0 ≤ Real.sqrt (ε ^ 2 + 2 * g * ε) := Real.sqrt_nonneg _
  have hpos : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) + ε := by linarith
  have hsq : Real.sqrt (ε ^ 2 + 2 * g * ε) ^ 2 = ε ^ 2 + 2 * g * ε :=
    Real.sq_sqrt (by nlinarith)
  have hfrac : Real.sqrt (ε ^ 2 + 2 * g * ε) / ε + 1 =
      (Real.sqrt (ε ^ 2 + 2 * g * ε) + ε) / ε := by
    field_simp
  rw [hfrac, div_div_eq_mul_div, div_eq_iff hpos.ne']
  nlinarith

/-- **Exact UV asymptotic expansion of the renormalized ground-state shift:**
`ε² * (groundStateShift ε g + g² / (2 ε)) → g³ / 2` as `ε → ∞`, confirming the exact
`g³ / (2 ε²)` leading order after subtracting the `-g² / (2 ε)` UV divergence. -/
theorem ground_state_shift_renormalized_asymptotics {g : ℝ} (hg : 0 ≤ g) :
    Tendsto (fun ε => ε ^ 2 * (groundStateShift ε g + g ^ 2 / (2 * ε)))
      atTop (nhds (g ^ 3 / 2)) := by
  have hEdiv := tendsto_sqrt_bose_div_atTop g
  have hAdiv : Tendsto (fun ε : ℝ => (ε + g) / ε) atTop (nhds 1) := by
    have h : Tendsto (fun ε : ℝ => 1 + g * ε⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul g)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    field_simp
  have hnum : Tendsto (fun ε => g ^ 2 * ((Real.sqrt (ε ^ 2 + 2 * g * ε) - ε) + g))
      atTop (nhds (g ^ 2 * (g + g))) :=
    ((tendsto_sqrt_bose_sub_atTop hg).add tendsto_const_nhds).const_mul (g ^ 2)
  have hden : Tendsto (fun ε => 2 * (Real.sqrt (ε ^ 2 + 2 * g * ε) / ε + (ε + g) / ε))
      atTop (nhds (2 * (1 + 1))) :=
    (hEdiv.add hAdiv).const_mul 2
  have hquot := hnum.div hden (by norm_num)
  rw [show g ^ 2 * (g + g) / (2 * (1 + 1)) = g ^ 3 / 2 by ring] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
  dsimp only [Pi.div_apply]
  rw [ground_state_shift_eq hε hg]
  have hden1 : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g) := by
    have := Real.sqrt_nonneg (ε ^ 2 + 2 * g * ε)
    linarith
  field_simp [hε.ne', hden1.ne']
  ring

/-- Closed-form expression for the per-mode quantum depletion:
`v² = ((ε + g) - E) / (2 E) = g² / (2 E (E + ε + g))`, where `E = √(ε² + 2 g ε)`. -/
theorem quantum_depletion_eq {ε g : ℝ} (hε : 0 < ε) (hg : 0 ≤ g) :
    quantumDepletion ε g =
      ((ε + g) - Real.sqrt (ε ^ 2 + 2 * g * ε)) / (2 * Real.sqrt (ε ^ 2 + 2 * g * ε)) ∧
    quantumDepletion ε g =
      g ^ 2 / (2 * Real.sqrt (ε ^ 2 + 2 * g * ε) *
        (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g))) := by
  have hBA : g < ε + g := by linarith
  have hEpos : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) := Real.sqrt_pos.mpr (by nlinarith)
  have h1 : quantumDepletion ε g =
      ((ε + g) - Real.sqrt (ε ^ 2 + 2 * g * ε)) / (2 * Real.sqrt (ε ^ 2 + 2 * g * ε)) := by
    rw [quantumDepletion, bogV_sq hg hBA, bogEnergy_bose_eq]
    field_simp
  refine ⟨h1, ?_⟩
  rw [h1]
  have hshift := ground_state_shift_eq hε hg
  rw [groundStateShift] at hshift
  have hdiff : (ε + g) - Real.sqrt (ε ^ 2 + 2 * g * ε) =
      g ^ 2 / (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g)) := by
    linarith [neg_div (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g)) (g ^ 2)]
  rw [hdiff]
  have hsumpos : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g) := by linarith
  field_simp [hEpos.ne', hsumpos.ne']

/-- **Strictly positive quantum depletion:** whenever `g > 0`, every nonzero momentum mode `ε > 0`
has strictly positive ground-state occupation `v_k² > 0` outside the condensate. -/
theorem quantum_depletion_pos {ε g : ℝ} (hε : 0 < ε) (hg : 0 < g) :
    0 < quantumDepletion ε g := by
  rw [(quantum_depletion_eq hε hg.le).2]
  have hEpos : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) := Real.sqrt_pos.mpr (by nlinarith)
  positivity

/-- **Zero quantum depletion in the ideal Bose gas (`g = 0`):** all particles occupy the condensate
at zero temperature when interactions vanish. -/
theorem quantum_depletion_zero_interaction {ε : ℝ} (hε : 0 < ε) :
    quantumDepletion ε 0 = 0 := by
  rw [(quantum_depletion_eq hε le_rfl).2]
  simp

/-- **High-energy (UV) asymptotics of quantum depletion:**
For `g > 0`, `v² < g² / (4 ε²)` for all `ε > 0`, `ε² v² → g² / 4`, and `v² → 0` as `ε → ∞`. -/
theorem quantum_depletion_high_energy {g : ℝ} (hg : 0 < g) :
    (∀ ε > 0, quantumDepletion ε g < g ^ 2 / (4 * ε ^ 2)) ∧
    Tendsto (fun ε => ε ^ 2 * quantumDepletion ε g) atTop (nhds (g ^ 2 / 4)) ∧
    Tendsto (fun ε => quantumDepletion ε g) atTop (nhds 0) := by
  have hbound : ∀ ε > 0, quantumDepletion ε g < g ^ 2 / (4 * ε ^ 2) := by
    intro ε hε
    rw [(quantum_depletion_eq hε hg.le).2]
    have hEgt : ε < Real.sqrt (ε ^ 2 + 2 * g * ε) := sqrt_bose_gt_eps hε hg
    have hden_gt : 4 * ε ^ 2 <
        2 * Real.sqrt (ε ^ 2 + 2 * g * ε) * (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g)) := by
      nlinarith
    exact div_lt_div_of_pos_left (sq_pos_of_pos hg) (by positivity) hden_gt
  have hEdiv := tendsto_sqrt_bose_div_atTop g
  have hAdiv : Tendsto (fun ε : ℝ => (ε + g) / ε) atTop (nhds 1) := by
    have h : Tendsto (fun ε : ℝ => 1 + g * ε⁻¹) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (tendsto_inv_atTop_zero.const_mul g)
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    field_simp
  have hlim_sq : Tendsto (fun ε => ε ^ 2 * quantumDepletion ε g) atTop (nhds (g ^ 2 / 4)) := by
    have hden : Tendsto
        (fun ε => 2 * (Real.sqrt (ε ^ 2 + 2 * g * ε) / ε) *
          (Real.sqrt (ε ^ 2 + 2 * g * ε) / ε + (ε + g) / ε))
        atTop (nhds (2 * 1 * (1 + 1))) :=
      (hEdiv.const_mul 2).mul (hEdiv.add hAdiv)
    have hquot : Tendsto
        (fun ε => g ^ 2 / (2 * (Real.sqrt (ε ^ 2 + 2 * g * ε) / ε) *
          (Real.sqrt (ε ^ 2 + 2 * g * ε) / ε + (ε + g) / ε)))
        atTop (nhds (g ^ 2 / (2 * 1 * (1 + 1)))) :=
      tendsto_const_nhds.div hden (by norm_num)
    rw [show g ^ 2 / (2 * 1 * (1 + 1)) = g ^ 2 / 4 by ring] at hquot
    refine hquot.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    rw [(quantum_depletion_eq hε hg.le).2]
    have hEpos : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) := Real.sqrt_pos.mpr (by nlinarith)
    have hsumpos : 0 < Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g) := by linarith
    field_simp [hε.ne', hEpos.ne', hsumpos.ne']
  have hlim0 : Tendsto (fun ε => quantumDepletion ε g) atTop (nhds 0) := by
    have hinv2 : Tendsto (fun ε : ℝ => (ε ^ 2)⁻¹) atTop (nhds 0) := by
      simpa [inv_pow] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 2
    have hprod : Tendsto (fun ε => (ε ^ 2)⁻¹ * (ε ^ 2 * quantumDepletion ε g))
        atTop (nhds (0 * (g ^ 2 / 4))) :=
      hinv2.mul hlim_sq
    rw [zero_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ε hε
    field_simp [hε.ne']
  exact ⟨hbound, hlim_sq, hlim0⟩

/-- **Infrared (low-energy) asymptotics of quantum depletion:**
As `ε → 0⁺` for `g > 0`, `√ε * v² → g / (2 √(2 g))` (equivalently `v² ~ g / (2 √(2 g ε))`). -/
theorem quantum_depletion_low_energy {g : ℝ} (hg : 0 < g) :
    Tendsto (fun ε => Real.sqrt ε * quantumDepletion ε g)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g / (2 * Real.sqrt (2 * g)))) := by
  have h1 : Tendsto (fun ε : ℝ => Real.sqrt (ε + 2 * g))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (0 + 2 * g))) :=
    (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds
  have h2 : Tendsto (fun ε : ℝ => Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.sqrt (0 ^ 2 + 2 * g * 0) + (0 + g))) :=
    ((Real.continuous_sqrt.comp ((continuous_pow 2).add (continuous_const.mul continuous_id))).add
      (continuous_id.add continuous_const)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  simp only [zero_add, zero_pow two_ne_zero, mul_zero, add_zero, Real.sqrt_zero] at h1 h2
  have hden : Tendsto
      (fun ε : ℝ => 2 * Real.sqrt (ε + 2 * g) * (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * Real.sqrt (2 * g) * g)) :=
    (h1.const_mul 2).mul h2
  have hden_ne : 2 * Real.sqrt (2 * g) * g ≠ 0 := by
    have : 0 < Real.sqrt (2 * g) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hquot : Tendsto
      (fun ε : ℝ => g ^ 2 / (2 * Real.sqrt (ε + 2 * g) *
        (Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g))))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (g ^ 2 / (2 * Real.sqrt (2 * g) * g))) :=
    tendsto_const_nhds.div hden hden_ne
  rw [show g ^ 2 / (2 * Real.sqrt (2 * g) * g) = g / (2 * Real.sqrt (2 * g)) by
    field_simp [hg.ne']] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεpos : 0 < ε := hε
  rw [(quantum_depletion_eq hεpos hg.le).2]
  have hsqrt_prod : Real.sqrt (ε ^ 2 + 2 * g * ε) = Real.sqrt ε * Real.sqrt (ε + 2 * g) := by
    rw [← Real.sqrt_mul hεpos.le]
    congr 1
    ring
  have hsqε : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hεpos).ne'
  have hsq2 : Real.sqrt (ε + 2 * g) ≠ 0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  have hsum : Real.sqrt (ε ^ 2 + 2 * g * ε) + (ε + g) ≠ 0 := by
    have := Real.sqrt_nonneg (ε ^ 2 + 2 * g * ε)
    linarith
  rw [hsqrt_prod]
  field_simp [hsqε, hsq2, hsum]

/-- **Infrared divergence of per-mode quantum depletion:** `v² → +∞` as `ε → 0⁺` for `g > 0`. -/
theorem quantum_depletion_low_energy_diverges {g : ℝ} (hg : 0 < g) :
    Tendsto (fun ε => quantumDepletion ε g) (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hsqrt0 : Tendsto (fun ε : ℝ => Real.sqrt ε)
      (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Real.sqrt_pos.mpr hε
  have hinv : Tendsto (fun ε : ℝ => (Real.sqrt ε)⁻¹) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsqrt0
  have hcpos : 0 < g / (2 * Real.sqrt (2 * g)) := by
    have : 0 < Real.sqrt (2 * g) := Real.sqrt_pos.mpr (by linarith)
    positivity
  have hprod : Tendsto (fun ε : ℝ => (Real.sqrt ε)⁻¹ * (Real.sqrt ε * quantumDepletion ε g))
      (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    Filter.Tendsto.atTop_mul_pos hcpos hinv (quantum_depletion_low_energy hg)
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hsqne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε).ne'
  field_simp [hsqne]

/-!
## 3. Bogoliubov Excitation Spectrum & Landau's Superfluidity Criterion (1947, §3)
-/

/-- Free-particle kinetic energy `ε(p) = p² / (2 m)`. -/
noncomputable def freeEnergy (m p : ℝ) : ℝ :=
  p ^ 2 / (2 * m)

/-- **Bogoliubov excitation spectrum** for a weakly interacting Bose gas of particle mass `m` and
condensate interaction strength `g = n U₀`:
`E(p) = √((p² / (2 m))² + (g / m) p²)`. -/
noncomputable def bogoliubovSpectrum (m g p : ℝ) : ℝ :=
  Real.sqrt ((p ^ 2 / (2 * m)) ^ 2 + (g / m) * p ^ 2)

/-- **Bogoliubov speed of sound** `c = √(g / m) = √(n U₀ / m)`. -/
noncomputable def soundSpeed (m g : ℝ) : ℝ :=
  Real.sqrt (g / m)

/-- Equivalence with the energy-parameterized Bogoliubov formula:
`bogoliubovSpectrum m g p = √(ε² + 2 g ε)` with `ε = freeEnergy m p = p² / (2 m)`. -/
theorem bogoliubovSpectrum_eq_sqrt_eps {m : ℝ} (hm : 0 < m) (g p : ℝ) :
    bogoliubovSpectrum m g p =
      Real.sqrt (freeEnergy m p ^ 2 + 2 * g * freeEnergy m p) := by
  simp only [bogoliubovSpectrum, freeEnergy]
  congr 1
  field_simp [hm.ne']

/-- The Bogoliubov spectrum is gapless at zero momentum (`E(0) = 0`, Goldstone phonon mode). -/
theorem bogoliubovSpectrum_zero (m g : ℝ) : bogoliubovSpectrum m g 0 = 0 := by
  simp [bogoliubovSpectrum]

/-- For `m > 0`, `g ≥ 0`, and `p > 0`, the Bogoliubov excitation energy is strictly positive. -/
theorem bogoliubovSpectrum_pos {m g p : ℝ} (hm : 0 < m) (hg : 0 ≤ g) (hp : 0 < p) :
    0 < bogoliubovSpectrum m g p := by
  rw [bogoliubovSpectrum]
  exact Real.sqrt_pos.mpr (by positivity)

/-- For `m > 0` and `p ≥ 0`, `E(p) = p * √(p² / (4 m²) + g / m)`. -/
theorem bogoliubovSpectrum_eq_mul_sqrt {m g p : ℝ} (hm : 0 < m) (hp : 0 ≤ p) :
    bogoliubovSpectrum m g p = p * Real.sqrt (p ^ 2 / (4 * m ^ 2) + g / m) := by
  calc bogoliubovSpectrum m g p
      = Real.sqrt (p ^ 2 * (p ^ 2 / (4 * m ^ 2) + g / m)) := by
          rw [bogoliubovSpectrum]
          congr 1
          field_simp [hm.ne']
          ring
    _ = Real.sqrt (p ^ 2) * Real.sqrt (p ^ 2 / (4 * m ^ 2) + g / m) :=
          Real.sqrt_mul (sq_nonneg p) _
    _ = p * Real.sqrt (p ^ 2 / (4 * m ^ 2) + g / m) := by
          rw [Real.sqrt_sq hp]

/-- Phase-velocity identity: for `m > 0` and `p > 0`,
`E(p) / p = √(p² / (4 m²) + g / m)`. -/
theorem bogoliubovSpectrum_div_eq {m g p : ℝ} (hm : 0 < m) (hp : 0 < p) :
    bogoliubovSpectrum m g p / p = Real.sqrt (p ^ 2 / (4 * m ^ 2) + g / m) := by
  rw [bogoliubovSpectrum_eq_mul_sqrt hm hp.le, mul_div_cancel_left₀ _ hp.ne']

/-- **Low-momentum linear phonon branch (Bogoliubov 1947, §3):**
As `p → 0⁺`, `E(p) / p → c = √(g / m)`, i.e. long-wavelength excitations are linear sound waves
(phonons) with dispersion `E(p) ≈ c p`. -/
theorem phonon_asymptotics {m g : ℝ} (hm : 0 < m) :
    Tendsto (fun p => bogoliubovSpectrum m g p / p)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (soundSpeed m g)) := by
  have hcont : Continuous (fun p : ℝ => Real.sqrt (p ^ 2 / (4 * m ^ 2) + g / m)) :=
    Real.continuous_sqrt.comp (((continuous_pow 2).div_const (4 * m ^ 2)).add continuous_const)
  have hlim : Tendsto (fun p : ℝ => Real.sqrt (p ^ 2 / (4 * m ^ 2) + g / m))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (soundSpeed m g)) := by
    simpa [soundSpeed] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  exact (bogoliubovSpectrum_div_eq hm hp).symm

/-- **High-momentum free-particle branch (Bogoliubov 1947, §3):**
As `p → ∞`, `E(p) - p² / (2 m) → g`, recovering free-particle quadratic dispersion shifted by the
mean-field interaction energy `g = n U₀`. -/
theorem free_particle_asymptotics {m g : ℝ} (hm : 0 < m) (hg : 0 ≤ g) :
    Tendsto (fun p => bogoliubovSpectrum m g p - freeEnergy m p) atTop (nhds g) := by
  have heps : Tendsto (fun p : ℝ => freeEnergy m p) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by linarith : 0 < 2 * m) (tendsto_pow_atTop two_ne_zero)
  have hcomp := (tendsto_sqrt_bose_sub_atTop hg).comp heps
  refine hcomp.congr (fun p => ?_)
  simp only [Function.comp_apply, bogoliubovSpectrum_eq_sqrt_eps hm g p]

/-- **High-momentum ratio asymptotics:** `E(p) / (p² / (2 m)) → 1` as `p → ∞`. -/
theorem free_particle_ratio_asymptotics {m g : ℝ} (hm : 0 < m) :
    Tendsto (fun p => bogoliubovSpectrum m g p / freeEnergy m p) atTop (nhds 1) := by
  have heps : Tendsto (fun p : ℝ => freeEnergy m p) atTop atTop :=
    Filter.Tendsto.atTop_div_const (by linarith : 0 < 2 * m) (tendsto_pow_atTop two_ne_zero)
  have hcomp := (tendsto_sqrt_bose_div_atTop g).comp heps
  refine hcomp.congr (fun p => ?_)
  simp only [Function.comp_apply, bogoliubovSpectrum_eq_sqrt_eps hm g p]

/-- **Strict monotonicity of the Bogoliubov excitation spectrum** on `[0, ∞)`. -/
theorem bogoliubovSpectrum_strictMono {m g : ℝ} (hm : 0 < m) (hg : 0 ≤ g) :
    StrictMonoOn (bogoliubovSpectrum m g) (Set.Ici 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  have hp₁' : 0 ≤ p₁ := hp₁
  have hsq : p₁ ^ 2 < p₂ ^ 2 := by nlinarith
  have hrad : (p₁ ^ 2 / (2 * m)) ^ 2 + (g / m) * p₁ ^ 2 <
      (p₂ ^ 2 / (2 * m)) ^ 2 + (g / m) * p₂ ^ 2 := by
    have h1 : (p₁ ^ 2 / (2 * m)) ^ 2 < (p₂ ^ 2 / (2 * m)) ^ 2 := by
      have hdiv : p₁ ^ 2 / (2 * m) < p₂ ^ 2 / (2 * m) :=
        div_lt_div_of_pos_right hsq (by linarith)
      have hnonneg : 0 ≤ p₁ ^ 2 / (2 * m) := by positivity
      nlinarith
    have h2 : (g / m) * p₁ ^ 2 ≤ (g / m) * p₂ ^ 2 :=
      mul_le_mul_of_nonneg_left hsq.le (div_nonneg hg hm.le)
    linarith
  exact Real.sqrt_lt_sqrt (by positivity) hrad

/-- **Strict monotonicity of the phase velocity `E(p) / p`** on `(0, ∞)`. -/
theorem bogoliubovSpectrum_div_strictMono {m g : ℝ} (hm : 0 < m) (hg : 0 ≤ g) :
    StrictMonoOn (fun p => bogoliubovSpectrum m g p / p) (Set.Ioi 0) := by
  intro p₁ hp₁ p₂ hp₂ hlt
  dsimp only
  rw [bogoliubovSpectrum_div_eq hm hp₁, bogoliubovSpectrum_div_eq hm hp₂]
  have hp₁' : 0 < p₁ := hp₁
  have hsq : p₁ ^ 2 < p₂ ^ 2 := by nlinarith
  have hrad : p₁ ^ 2 / (4 * m ^ 2) + g / m < p₂ ^ 2 / (4 * m ^ 2) + g / m := by
    have : p₁ ^ 2 / (4 * m ^ 2) < p₂ ^ 2 / (4 * m ^ 2) :=
      div_lt_div_of_pos_right hsq (by positivity)
    linarith
  exact Real.sqrt_lt_sqrt (by positivity) hrad

/-- **Strict convexity of the Bogoliubov excitation spectrum** on `[0, ∞)` (upward-bending
dispersion curve with no roton minimum in the weakly interacting regime). -/
theorem bogoliubovSpectrum_strictConvex {m g : ℝ} (hm : 0 < m) (hg : 0 ≤ g) :
    StrictConvexOn ℝ (Set.Ici 0) (bogoliubovSpectrum m g) := by
  set a : ℝ := 1 / (4 * m ^ 2)
  set b : ℝ := g / m
  have ha : 0 < a := by positivity
  have hb : 0 ≤ b := div_nonneg hg hm.le
  have hcont : ContinuousOn (bogoliubovSpectrum m g) (Set.Ici 0) := by
    refine Continuous.continuousOn ?_
    unfold bogoliubovSpectrum
    exact Real.continuous_sqrt.comp
      ((((continuous_pow 2).div_const (2 * m)).pow 2).add
        (continuous_const.mul (continuous_pow 2)))
  have hrad_pos : ∀ p ∈ Set.Ioi (0 : ℝ), 0 < a * p ^ 2 + b := fun p hp => by
    have : 0 < p := hp
    positivity
  have hderiv1 : ∀ p ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (bogoliubovSpectrum m g)
        ((2 * a * p ^ 2 + b) / Real.sqrt (a * p ^ 2 + b)) p := by
    intro p hp
    have hppos : 0 < p := hp
    have hrad : 0 < a * p ^ 2 + b := hrad_pos p hp
    have hsq_pos : 0 < Real.sqrt (a * p ^ 2 + b) := Real.sqrt_pos.mpr hrad
    have hinner : HasDerivAt (fun q : ℝ => a * q ^ 2 + b) (2 * a * p) p := by
      have h1 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * p ^ (2 - 1)) p := hasDerivAt_pow 2 p
      simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using
        (h1.const_mul a).add_const b
    have hsqrt : HasDerivAt (fun q : ℝ => Real.sqrt (a * q ^ 2 + b))
        (2 * a * p / (2 * Real.sqrt (a * p ^ 2 + b))) p :=
      hinner.sqrt hrad.ne'
    have hmul : HasDerivAt (fun q : ℝ => q * Real.sqrt (a * q ^ 2 + b))
        (1 * Real.sqrt (a * p ^ 2 + b) + p * (2 * a * p / (2 * Real.sqrt (a * p ^ 2 + b)))) p :=
      (hasDerivAt_id p).mul hsqrt
    have heq : (fun q : ℝ => bogoliubovSpectrum m g q) =ᶠ[nhds p]
        (fun q : ℝ => q * Real.sqrt (a * q ^ 2 + b)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with q hq
      rw [bogoliubovSpectrum_eq_mul_sqrt hm (le_of_lt hq)]
      congr 2
      simp only [a, b]
      ring
    have hval : 1 * Real.sqrt (a * p ^ 2 + b) + p * (2 * a * p / (2 * Real.sqrt (a * p ^ 2 + b))) =
        (2 * a * p ^ 2 + b) / Real.sqrt (a * p ^ 2 + b) := by
      have hsq : Real.sqrt (a * p ^ 2 + b) ^ 2 = a * p ^ 2 + b := Real.sq_sqrt hrad.le
      field_simp [hsq_pos.ne']
      linarith [hsq]
    rw [hval] at hmul
    exact hmul.congr_of_eventuallyEq heq
  have hderiv1_eq : ∀ p ∈ Set.Ioi (0 : ℝ),
      deriv (bogoliubovSpectrum m g) p = (2 * a * p ^ 2 + b) / Real.sqrt (a * p ^ 2 + b) :=
    fun p hp => (hderiv1 p hp).deriv
  have hderiv2_pos : ∀ p ∈ interior (Set.Ici (0 : ℝ)),
      0 < deriv^[2] (bogoliubovSpectrum m g) p := by
    intro p hp
    rw [interior_Ici] at hp
    have hppos : 0 < p := hp
    have hrad : 0 < a * p ^ 2 + b := hrad_pos p hp
    have hsq_pos : 0 < Real.sqrt (a * p ^ 2 + b) := Real.sqrt_pos.mpr hrad
    have hnum : HasDerivAt (fun q : ℝ => 2 * a * q ^ 2 + b) (4 * a * p) p := by
      have h1 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * p ^ (2 - 1)) p := hasDerivAt_pow 2 p
      have h2 := (h1.const_mul (2 * a)).add_const b
      convert h2 using 1
      ring
    have hinner : HasDerivAt (fun q : ℝ => a * q ^ 2 + b) (2 * a * p) p := by
      have h1 : HasDerivAt (fun q : ℝ => q ^ 2) (2 * p ^ (2 - 1)) p := hasDerivAt_pow 2 p
      simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using
        (h1.const_mul a).add_const b
    have hden : HasDerivAt (fun q : ℝ => Real.sqrt (a * q ^ 2 + b))
        (2 * a * p / (2 * Real.sqrt (a * p ^ 2 + b))) p :=
      hinner.sqrt hrad.ne'
    have hquot := hnum.div hden hsq_pos.ne'
    have heq : deriv (bogoliubovSpectrum m g) =ᶠ[nhds p]
        (fun q : ℝ => (2 * a * q ^ 2 + b) / Real.sqrt (a * q ^ 2 + b)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hp] with q hq
      exact hderiv1_eq q hq
    have hd2 : HasDerivAt (deriv (bogoliubovSpectrum m g))
        ((4 * a * p * Real.sqrt (a * p ^ 2 + b) -
          (2 * a * p ^ 2 + b) * (2 * a * p / (2 * Real.sqrt (a * p ^ 2 + b)))) /
          Real.sqrt (a * p ^ 2 + b) ^ 2) p :=
      hquot.congr_of_eventuallyEq heq
    have hsimp :
        (4 * a * p * Real.sqrt (a * p ^ 2 + b) -
          (2 * a * p ^ 2 + b) * (2 * a * p / (2 * Real.sqrt (a * p ^ 2 + b)))) /
          Real.sqrt (a * p ^ 2 + b) ^ 2 =
        a * p * (2 * a * p ^ 2 + 3 * b) / ((a * p ^ 2 + b) * Real.sqrt (a * p ^ 2 + b)) := by
      have hsq : Real.sqrt (a * p ^ 2 + b) ^ 2 = a * p ^ 2 + b := Real.sq_sqrt hrad.le
      field_simp [hsq_pos.ne', hrad.ne']
      nlinarith [hsq]
    change 0 < deriv (deriv (bogoliubovSpectrum m g)) p
    rw [hd2.deriv, hsimp]
    positivity
  exact strictConvexOn_of_deriv2_pos (convex_Ici 0) hcont hderiv2_pos

/-- Every nonzero momentum excitation has phase velocity strictly exceeding the Bogoliubov sound
speed: `√(g / m) < E(p) / p` for all `p > 0` (`m > 0, g ≥ 0`). -/
theorem soundSpeed_lt_spectrum_div {m g p : ℝ} (hm : 0 < m) (hg : 0 ≤ g) (hp : 0 < p) :
    soundSpeed m g < bogoliubovSpectrum m g p / p := by
  rw [soundSpeed, bogoliubovSpectrum_div_eq hm hp]
  have hpos : 0 < p ^ 2 / (4 * m ^ 2) := by positivity
  exact Real.sqrt_lt_sqrt (div_nonneg hg hm.le) (by linarith)

/-- **Landau's Critical Velocity Theorem (Bogoliubov 1947, §3):**
For a weakly repulsive Bose gas (`m > 0`, `g > 0`), the Landau critical velocity
`v_c = inf_{p > 0} E(p) / p` equals the Bogoliubov sound speed `√(g / m) > 0`, and every
individual excitation satisfies `v_c < E(p) / p`. Thus flow at speeds `v ≤ √(g / m)` cannot
dissipatively create quasiparticles — establishing superfluidity microscopically. -/
theorem landau_critical_velocity {m g : ℝ} (hm : 0 < m) (hg : 0 < g) :
    0 < soundSpeed m g ∧
    (∀ p > 0, soundSpeed m g < bogoliubovSpectrum m g p / p) ∧
    sInf ((fun p => bogoliubovSpectrum m g p / p) '' Set.Ioi 0) = soundSpeed m g := by
  have hcpos : 0 < soundSpeed m g := Real.sqrt_pos.mpr (div_pos hg hm)
  have hlt : ∀ p > 0, soundSpeed m g < bogoliubovSpectrum m g p / p :=
    fun p hp => soundSpeed_lt_spectrum_div hm hg.le hp
  refine ⟨hcpos, hlt, ?_⟩
  have hne : ((fun p => bogoliubovSpectrum m g p / p) '' Set.Ioi 0).Nonempty :=
    ⟨bogoliubovSpectrum m g 1 / 1, 1, zero_lt_one, rfl⟩
  refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact (hlt p hp).le
  · intro w hw
    have hwpos : 0 < w := lt_trans hcpos hw
    have hdiff : 0 < w ^ 2 - g / m := by
      have hcsq : soundSpeed m g ^ 2 = g / m := Real.sq_sqrt (div_pos hg hm).le
      nlinarith
    set p : ℝ := m * Real.sqrt (w ^ 2 - g / m)
    have hp : 0 < p := mul_pos hm (Real.sqrt_pos.mpr hdiff)
    refine ⟨bogoliubovSpectrum m g p / p, ⟨p, hp, rfl⟩, ?_⟩
    rw [bogoliubovSpectrum_div_eq hm hp, Real.sqrt_lt' hwpos]
    have hpsq : p ^ 2 = m ^ 2 * (w ^ 2 - g / m) := by
      simp only [p, mul_pow, Real.sq_sqrt hdiff.le]
    rw [hpsq]
    have hfrac : m ^ 2 * (w ^ 2 - g / m) / (4 * m ^ 2) = (w ^ 2 - g / m) / 4 := by
      field_simp [hm.ne']
    rw [hfrac]
    linarith

/-- **Non-interacting Bose gas (`g = 0`) has zero Landau critical velocity:**
For `g = 0`, `E(p) = p² / (2 m)` and `inf_{p > 0} E(p) / p = 0`, so an ideal Bose gas is NOT a
superfluid under Landau's criterion. -/
theorem ideal_bose_gas_zero_critical_velocity {m : ℝ} (hm : 0 < m) :
    sInf ((fun p => freeEnergy m p / p) '' Set.Ioi 0) = 0 ∧
    sInf ((fun p => bogoliubovSpectrum m 0 p / p) '' Set.Ioi 0) = 0 := by
  have heq : (fun p => bogoliubovSpectrum m 0 p / p) '' Set.Ioi 0 =
      (fun p => freeEnergy m p / p) '' Set.Ioi 0 := by
    ext x
    simp only [Set.mem_image, Set.mem_Ioi]
    constructor <;> rintro ⟨p, hp, rfl⟩ <;> refine ⟨p, hp, ?_⟩
    · rw [bogoliubovSpectrum_div_eq hm hp]
      simp only [zero_div, add_zero, freeEnergy]
      rw [show p ^ 2 / (4 * m ^ 2) = (p / (2 * m)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      field_simp [hm.ne', hp.ne']
    · rw [bogoliubovSpectrum_div_eq hm hp]
      simp only [zero_div, add_zero, freeEnergy]
      rw [show p ^ 2 / (4 * m ^ 2) = (p / (2 * m)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
      field_simp [hm.ne', hp.ne']
  have hfree : sInf ((fun p => freeEnergy m p / p) '' Set.Ioi 0) = 0 := by
    have hne : ((fun p => freeEnergy m p / p) '' Set.Ioi 0).Nonempty :=
      ⟨freeEnergy m 1 / 1, 1, zero_lt_one, rfl⟩
    refine csInf_eq_of_forall_ge_of_forall_gt_exists_lt hne ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      have hp' : 0 < p := hp
      unfold freeEnergy
      positivity
    · intro w hw
      refine ⟨freeEnergy m (m * w) / (m * w), ⟨m * w, mul_pos hm hw, rfl⟩, ?_⟩
      unfold freeEnergy
      have hmw : m * w ≠ 0 := (mul_pos hm hw).ne'
      have hsimp : (m * w) ^ 2 / (2 * m) / (m * w) = w / 2 := by
        field_simp [hm.ne', hw.ne']
      rw [hsimp]
      linarith
  exact ⟨hfree, by rw [heq, hfree]⟩

/-- **Bogoliubov's central physical conclusion (1947, §3):**
For a Bose gas of mass `m > 0` and interaction `g ≥ 0`, the Landau critical velocity is strictly
positive if and only if the interaction is strictly repulsive (`g > 0`). -/
theorem superfluidity_requires_repulsion {m g : ℝ} (hm : 0 < m) (hg : 0 ≤ g) :
    0 < sInf ((fun p => bogoliubovSpectrum m g p / p) '' Set.Ioi 0) ↔ 0 < g := by
  rcases eq_or_lt_of_le hg with rfl | hpos
  · rw [(ideal_bose_gas_zero_critical_velocity hm).2]
  · rcases landau_critical_velocity hm hpos with ⟨hcpos, _, hinf⟩
    rw [hinf]
    exact ⟨fun _ => hpos, fun _ => hcpos⟩

end SovietLean.Bogoliubov1947
