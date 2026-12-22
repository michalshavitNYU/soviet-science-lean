module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Sakharov (1967), *Violation of CP invariance, C asymmetry, and baryon asymmetry of the universe*

Entry: `entries/high-energy/1967-sakharov-baryon-asymmetry/`.

This module formalizes the mathematical core of A. D. Sakharov's landmark 1967 paper
(«Нарушение CP-инвариантности, C-асимметрия и барионная асимметрия Вселенной»,
*Письма в ЖЭТФ* **5**, вып. 1, 32–35 (1967); English translation: *JETP Letters* **5** (1),
24–27 (1967)), establishing all three **Sakharov necessary conditions** for dynamical
baryogenesis in both the quantum mechanical (density-matrix) and kinetic (master-equation)
formulations, together with a minimal out-of-equilibrium heavy-boson decay model proving
**sufficiency**:

1. **Quantum Sakharov No-Go Theorems (finite-dimensional Hilbert space `Fin n`)**:
   - **Condition 1 (Baryon number conservation)**: If `U * B = B * U` for unitary evolution `U`
     (`quantum_condition1_unitary`), or `[H, B] = 0` along any solution of the Liouville–von
     Neumann equation `i ρ' = [H, ρ]` (`quantum_ehrenfest_baryon_rate`,
     `quantum_condition1_lvne`), then `⟨B⟩ = Tr(B ρ)` is conserved for all time.
   - **Condition 2 (C or CP invariance)**: If a unitary symmetry `Θ` satisfies `Θ B Θᴴ = -B`
     and commutes with `U` (`quantum_condition2_unitary`) or with a Hermitian Hamiltonian `H`
     (`quantum_condition2_lvne`, proved via exact conservation of the Hilbert–Schmidt norm of
     `Θ ρ(t) Θᴴ - ρ(t)`), then any `Θ`-symmetric initial state has `⟨B(t)⟩ = 0` for all `t`.
   - **Condition 3 (Thermal equilibrium + CPT invariance)**: Under an anti-unitary CPT operator
     `Θ = V K` (`antiConj V A = V * A.map star * Vᴴ`) with `antiConj V B = -B` and
     `antiConj V H = H`, any Hermitian thermal density matrix representable as an entrywise
     limit of real-coefficient polynomials in `H` (such as `Z⁻¹ exp(-β H)`) satisfies
     `⟨B⟩_eq = 0` (`expectation_eq_zero_of_antiunitary_cpt`, `quantum_condition3_thermal_series`),
     and in an energy eigenbasis with CPT involution `σ` (`E (σ i) = E i`, `B (σ i) = -B i`),
     the Gibbs state has `⟨B⟩_eq = 0` (`thermal_gibbs_cpt_baryon_zero`,
     `quantum_condition3_gibbs_matrix`) regardless of whether `B`, `C`, or `CP` are violated.

2. **Kinetic / Master-Equation Formulation (Boltzmann / Pauli master equation)**:
   - Exact conservation of total probability `d/dt (∑ i, p_i(t)) = 0`
     (`masterEq_totalProb_conserved`).
   - **Condition 1**: Exact baryon-number rate `d⟨B⟩/dt = ∑_{i,j} (B_i - B_j) W_{ij} p_j`
     (`masterEq_baryon_rate`); if `W_{ij} = 0` whenever `B_i ≠ B_j`, then `⟨B(t)⟩ = ⟨B(0)⟩`
     (`masterEq_condition1`).
   - **Condition 2**: If `σ` is an involution with `B (σ i) = -B i` and `W (σ i) (σ j) = W i j`,
     then symmetric initial data `p 0 (σ i) = p 0 i` remains symmetric for all `t ∈ ℝ` (proved via
     an elementary Gronwall bound on `∑ i, (p t i - p t (σ i))^2`), giving `⟨B(t)⟩ = 0`
     (`masterEq_sym_preserved`, `masterEq_condition2`).
   - **Condition 3**: Under CPT-unitarity (`∑ j, W i j = ∑ j, W j i`) plus energy conservation
     (`masterEq_condition3_unitarity_equilibrium`) — which holds even when `C`, `CP`, and `T`
     violate detailed balance — as well as under detailed balance
     (`masterEq_condition3_detailed_balance`), the Gibbs distribution `p_eq i = Z⁻¹ exp(-β E i)`
     is stationary with `⟨B⟩_eq = 0`.

3. **Sakharov Sufficiency — Minimal Out-of-Equilibrium Heavy-Boson Decay Model**:
   - Exact solution and uniqueness for a heavy boson `X` and antiparticle `X̄` with CPT-equal
     decay width `Γ` decaying out of equilibrium into channels of baryon numbers `b₁, b₂` with
     branching ratios `r, 1 - r` (for `X`) and `rBar, 1 - rBar` (for `X̄`):
     `B(t) = N₀ (r - rBar) (b₁ - b₂) (1 - exp(-Γ t))`
     (`decayModel_explicit_solves`, `decayModel_unique_solution`).
   - Exact asymptotic limit `B(t) → N₀ (r - rBar) (b₁ - b₂)` as `t → ∞`
     (`decayModel_asymptotic_baryon`).
   - Exact equivalence (`sakharov_sufficiency_iff`): for `N₀ > 0`, `Γ ≥ 0`, `t > 0`,
     `B(t) ≠ 0 ↔ b₁ ≠ b₂ ∧ r ≠ rBar ∧ 0 < Γ`, showing that the three Sakharov conditions are
     jointly both necessary and sufficient.

| Topic | Lean | Status |
|---|---|---|
| Quantum Condition 1 (unitary evolution) | `quantum_condition1_unitary` | proved |
| Quantum Ehrenfest baryon rate | `quantum_ehrenfest_baryon_rate` | proved |
| Quantum Condition 1 (Liouville–von Neumann) | `quantum_condition1_lvne` | proved |
| Quantum Condition 2 (unitary C/CP) | `quantum_condition2_unitary` | proved |
| Quantum Condition 2 (LvNE C/CP) | `quantum_condition2_lvne` | proved |
| Anti-unitary CPT vanishing theorem | `expectation_eq_zero_of_antiunitary_cpt` | proved |
| Quantum Condition 3 (thermal series + CPT) | `quantum_condition3_thermal_series` | proved |
| Eigenbasis Gibbs state CPT vanishing | `thermal_gibbs_cpt_baryon_zero` | proved |
| Quantum Condition 3 (Gibbs density matrix) | `quantum_condition3_gibbs_matrix` | proved |
| Master-equation probability conservation | `masterEq_totalProb_conserved` | proved |
| Master-equation Condition 1 (B conservation) | `masterEq_condition1` | proved |
| Master-equation Condition 2 (C/CP invariance) | `masterEq_condition2` | proved |
| Master-equation Condition 3 (CPT + unitarity) | `masterEq_condition3_unitarity_equilibrium` | proved |
| Master-equation Condition 3 (detailed balance) | `masterEq_condition3_detailed_balance` | proved |
| Heavy-boson decay exact solution & uniqueness | `decayModel_unique_solution` | proved |
| Asymptotic baryon asymmetry limit | `decayModel_asymptotic_baryon` | proved |
| Exact Sakharov sufficiency & necessity iff | `sakharov_sufficiency_iff` | proved |
| Strictly positive baryogenesis | `sakharov_strictly_positive_baryogenesis` | proved |
| Reversible decay zero rate at equilibrium | `reversible_decay_equilibrium_zero_rate` | proved |
-/

@[expose] public section

namespace SovietLean.Sakharov1967

open scoped Matrix ComplexOrder
open Filter Finset Topology

/-!
## 1. Quantum Mechanical (Density-Matrix) Sakharov No-Go Theorems
-/

/-- Quantum expectation value `⟨A⟩_ρ = Tr(A ρ)` of an operator `A` in state `ρ`. -/
def expectation {n : ℕ} (A ρ : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (A * ρ).trace

/-- Operator commutator `[A, B] = A B - B A`. -/
def commutator {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  A * B - B * A

/-- Predicate that a finite-dimensional complex matrix `U` is unitary: `U Uᴴ = 1` and `Uᴴ U = 1`. -/
def IsUnitary {n : ℕ} (U : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  U * Uᴴ = 1 ∧ Uᴴ * U = 1

/-- Unitary time evolution of a density matrix: `ρ ↦ U ρ Uᴴ`. -/
def evolve {n : ℕ} (U ρ : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  U * ρ * Uᴴ

/-- Action of an anti-unitary operator `Θ = V K` (unitary `V` followed by entrywise complex
conjugation `K`) on an operator `A`: `Θ A Θ⁻¹ = V A* Vᴴ`. -/
def antiConj {n : ℕ} (V A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  V * A.map star * Vᴴ

/-- A time-dependent matrix `ρ : ℝ → Matrix (Fin n) (Fin n) ℂ` solves the Liouville–von Neumann
equation `i dρ/dt = [H, ρ]` (equivalently `dρ/dt = -i [H, ρ]`) entrywise on `ℝ`. -/
def SolvesLvNE {n : ℕ} (H : Matrix (Fin n) (Fin n) ℂ)
    (ρ : ℝ → Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ t i j, HasDerivAt (fun s => ρ s i j) ((-(Complex.I) • commutator H (ρ t)) i j) t

/-- **Quantum Sakharov Condition 1 (unitary evolution):**
If baryon number `B` commutes with the unitary time-evolution operator `U`, then the expectation
value `Tr(B ρ)` is conserved. -/
theorem quantum_condition1_unitary {n : ℕ} {U B ρ : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitary U) (hcomm : U * B = B * U) :
    expectation B (evolve U ρ) = expectation B ρ := by
  unfold expectation evolve
  calc
    (B * (U * ρ * Uᴴ)).trace = ((B * U) * ρ * Uᴴ).trace := by
      simp [Matrix.mul_assoc]
    _ = ((U * B) * ρ * Uᴴ).trace := by rw [← hcomm]
    _ = (Uᴴ * (U * B * ρ)).trace := Matrix.trace_mul_comm _ _
    _ = ((Uᴴ * U) * (B * ρ)).trace := by simp [Matrix.mul_assoc]
    _ = (B * ρ).trace := by rw [hU.2, Matrix.one_mul]

/-- Corollary of `quantum_condition1_unitary`: a baryon-symmetric initial state (`⟨B⟩ = 0`)
remains baryon-symmetric under any baryon-conserving unitary evolution. -/
theorem quantum_condition1_unitary_zero {n : ℕ} {U B ρ : Matrix (Fin n) (Fin n) ℂ}
    (hU : IsUnitary U) (hcomm : U * B = B * U) (h0 : expectation B ρ = 0) :
    expectation B (evolve U ρ) = 0 := by
  rw [quantum_condition1_unitary hU hcomm, h0]

/-- **Quantum Ehrenfest theorem for baryon number:**
Along any solution of the Liouville–von Neumann equation `i ρ' = [H, ρ]`,
`d/dt Tr(B ρ(t)) = -i Tr([B, H] ρ(t))`. -/
theorem quantum_ehrenfest_baryon_rate {n : ℕ} {H B : Matrix (Fin n) (Fin n) ℂ}
    {ρ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hρ : SolvesLvNE H ρ) (t : ℝ) :
    HasDerivAt (fun s => expectation B (ρ s))
      (-Complex.I * expectation (commutator B H) (ρ t)) t := by
  have hfun : (fun s => expectation B (ρ s)) =
      fun s => ∑ i : Fin n, ∑ j : Fin n, B i j * ρ s j i := by
    ext s
    simp [expectation, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [hfun]
  have hderiv : HasDerivAt (fun s => ∑ i : Fin n, ∑ j : Fin n, B i j * ρ s j i)
      (∑ i : Fin n, ∑ j : Fin n, B i j * ((-(Complex.I) • commutator H (ρ t)) j i)) t := by
    apply HasDerivAt.fun_sum
    intro i _
    apply HasDerivAt.fun_sum
    intro j _
    exact (hρ t j i).const_mul (B i j)
  convert hderiv using 1
  have htr : ∑ i : Fin n, ∑ j : Fin n, B i j * ((-(Complex.I) • commutator H (ρ t)) j i) =
      (B * (-(Complex.I) • commutator H (ρ t))).trace := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [htr, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  unfold expectation commutator
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub]
  have hcyc : (B * (ρ t * H)).trace = (H * B * ρ t).trace := by
    calc
      (B * (ρ t * H)).trace = (B * ρ t * H).trace := by simp [Matrix.mul_assoc]
      _ = (H * (B * ρ t)).trace := Matrix.trace_mul_comm _ _
      _ = (H * B * ρ t).trace := by simp [Matrix.mul_assoc]
  rw [hcyc, ← Matrix.mul_assoc]

/-- **Quantum Sakharov Condition 1 (continuous-time Liouville–von Neumann evolution):**
If `[H, B] = 0`, then `⟨B(t)⟩ = ⟨B(0)⟩` for all `t ∈ ℝ`. -/
theorem quantum_condition1_lvne {n : ℕ} {H B : Matrix (Fin n) (Fin n) ℂ}
    {ρ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hρ : SolvesLvNE H ρ)
    (hcomm : commutator H B = 0) (t : ℝ) :
    expectation B (ρ t) = expectation B (ρ 0) := by
  have hBH : commutator B H = 0 := by
    have h1 : H * B = B * H := sub_eq_zero.mp hcomm
    simp [commutator, h1]
  have hderiv : ∀ s : ℝ, deriv (fun u => expectation B (ρ u)) s = 0 := by
    intro s
    have hd := quantum_ehrenfest_baryon_rate (B := B) hρ s
    rw [hBH] at hd
    simp only [expectation, Matrix.zero_mul, Matrix.trace_zero, mul_zero] at hd
    exact hd.deriv
  have hdiff : Differentiable ℝ (fun u => expectation B (ρ u)) := by
    intro s
    exact (quantum_ehrenfest_baryon_rate (B := B) hρ s).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff hderiv t 0

/-- **Unitary C/CP symmetry vanishing lemma:**
If a unitary operator `Θ` reverses baryon number (`Θ B Θᴴ = -B`) and leaves a state `ρ`
invariant (`Θ ρ Θᴴ = ρ`), then `⟨B⟩_ρ = 0`. -/
theorem expectation_eq_zero_of_unitary_sym {n : ℕ} {Θ B ρ : Matrix (Fin n) (Fin n) ℂ}
    (hΘ : IsUnitary Θ) (hB : Θ * B * Θᴴ = -B) (hρ : Θ * ρ * Θᴴ = ρ) :
    expectation B ρ = 0 := by
  have hneg : expectation B ρ = -expectation B ρ := by
    unfold expectation
    calc
      (B * ρ).trace = (1 * (B * ρ)).trace := by rw [Matrix.one_mul]
      _ = ((Θᴴ * Θ) * (B * ρ)).trace := by rw [hΘ.2]
      _ = (Θ * (B * ρ) * Θᴴ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = ((Θ * B) * (1 * ρ) * Θᴴ).trace := by rw [Matrix.one_mul]; simp [Matrix.mul_assoc]
      _ = ((Θ * B) * ((Θᴴ * Θ) * ρ) * Θᴴ).trace := by rw [hΘ.2]
      _ = ((Θ * B * Θᴴ) * (Θ * ρ * Θᴴ)).trace := by simp [Matrix.mul_assoc]
      _ = ((-B) * ρ).trace := by rw [hB, hρ]
      _ = -(B * ρ).trace := by simp [Matrix.trace_neg]
  have h2 : (2 : ℂ) * expectation B ρ = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Quantum Sakharov Condition 2 (unitary evolution with C or CP invariance):**
If `Θ` is a unitary symmetry with `Θ B Θᴴ = -B` commuting with the time evolution `U`,
and the initial state `ρ₀` is `Θ`-symmetric (`Θ ρ₀ Θᴴ = ρ₀`), then the evolved state
`U ρ₀ Uᴴ` has zero baryon number `⟨B⟩ = 0`. -/
theorem quantum_condition2_unitary {n : ℕ} {Θ U B ρ₀ : Matrix (Fin n) (Fin n) ℂ}
    (hΘ : IsUnitary Θ) (hB : Θ * B * Θᴴ = -B) (hU : Θ * U = U * Θ)
    (hρ₀ : Θ * ρ₀ * Θᴴ = ρ₀) :
    expectation B (evolve U ρ₀) = 0 := by
  have hUadj : Uᴴ * Θᴴ = Θᴴ * Uᴴ := by
    have h := congrArg Matrix.conjTranspose hU
    simpa [Matrix.conjTranspose_mul] using h
  have hsym : Θ * evolve U ρ₀ * Θᴴ = evolve U ρ₀ := by
    unfold evolve
    calc
      Θ * (U * ρ₀ * Uᴴ) * Θᴴ = (Θ * U) * ρ₀ * (Uᴴ * Θᴴ) := by simp [Matrix.mul_assoc]
      _ = (U * Θ) * ρ₀ * (Θᴴ * Uᴴ) := by rw [hU, hUadj]
      _ = U * (Θ * ρ₀ * Θᴴ) * Uᴴ := by simp [Matrix.mul_assoc]
      _ = U * ρ₀ * Uᴴ := by rw [hρ₀]
  exact expectation_eq_zero_of_unitary_sym hΘ hB hsym

/-- Helper: entrywise complex conjugation preserves `HasDerivAt` for `f : ℝ → ℂ`. -/
private lemma hasDerivAt_star_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) : HasDerivAt (fun s => star (f s)) (star f') t := by
  exact Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf

/-- **Exact Hilbert–Schmidt norm conservation for the Liouville–von Neumann equation:**
For a Hermitian Hamiltonian `Hᴴ = H`, any solution `Δ` of `i Δ' = [H, Δ]` has constant
Hilbert–Schmidt squared norm `Tr(Δ(t)ᴴ Δ(t)) = Tr(Δ(0)ᴴ Δ(0))` for all `t ∈ ℝ`. -/
theorem lvne_hilbertSchmidt_conserved {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {Δ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (hΔ : SolvesLvNE H Δ) (t : ℝ) :
    ((Δ t)ᴴ * Δ t).trace = ((Δ 0)ᴴ * Δ 0).trace := by
  have hderiv_at : ∀ s : ℝ, HasDerivAt (fun u => ((Δ u)ᴴ * Δ u).trace) 0 s := by
    intro s
    have hfun : (fun u => ((Δ u)ᴴ * Δ u).trace) =
        fun u => ∑ i : Fin n, ∑ j : Fin n, star (Δ u j i) * Δ u j i := by
      ext u
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hfun]
    have hd : HasDerivAt (fun u => ∑ i : Fin n, ∑ j : Fin n, star (Δ u j i) * Δ u j i)
        (∑ i : Fin n, ∑ j : Fin n,
          (star ((-(Complex.I) • commutator H (Δ s)) j i) * Δ s j i +
           star (Δ s j i) * (-(Complex.I) • commutator H (Δ s)) j i)) s := by
      apply HasDerivAt.fun_sum
      intro i _
      apply HasDerivAt.fun_sum
      intro j _
      exact (hasDerivAt_star_complex (hΔ s j i)).mul (hΔ s j i)
    convert hd using 1
    symm
    let D : Matrix (Fin n) (Fin n) ℂ := -(Complex.I) • commutator H (Δ s)
    have hsum : ∑ i : Fin n, ∑ j : Fin n, (star (D j i) * Δ s j i + star (Δ s j i) * D j i) =
        (Dᴴ * Δ s + (Δ s)ᴴ * D).trace := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Finset.sum_add_distrib]
    rw [hsum]
    have hDadj : Dᴴ = Complex.I • ((Δ s)ᴴ * H - H * (Δ s)ᴴ) := by
      simp [D, commutator, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_mul, hH]
    rw [hDadj]
    simp only [D, commutator]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      smul_eq_mul, smul_eq_mul]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    have hcyc : ((Δ s)ᴴ * (Δ s * H)).trace = (H * (Δ s)ᴴ * Δ s).trace := by
      calc
        ((Δ s)ᴴ * (Δ s * H)).trace = ((Δ s)ᴴ * Δ s * H).trace := by simp [Matrix.mul_assoc]
        _ = (H * ((Δ s)ᴴ * Δ s)).trace := Matrix.trace_mul_comm _ _
        _ = (H * (Δ s)ᴴ * Δ s).trace := by simp [Matrix.mul_assoc]
    rw [hcyc]
    simp only [Matrix.mul_assoc]
    ring
  have hdiff : Differentiable ℝ (fun u => ((Δ u)ᴴ * Δ u).trace) :=
    fun s => (hderiv_at s).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hderiv_at s).deriv) t 0

/-- **Uniqueness of the Liouville–von Neumann initial value problem:**
If `Hᴴ = H` and `Δ` solves `i Δ' = [H, Δ]` with `Δ 0 = 0`, then `Δ t = 0` for all `t ∈ ℝ`. -/
theorem lvne_unique_zero {n : ℕ} {H : Matrix (Fin n) (Fin n) ℂ}
    {Δ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (hΔ : SolvesLvNE H Δ)
    (h0 : Δ 0 = 0) (t : ℝ) : Δ t = 0 := by
  have htr : ((Δ t)ᴴ * Δ t).trace = 0 := by
    rw [lvne_hilbertSchmidt_conserved hH hΔ t, h0]
    simp
  have hre : (∑ i : Fin n, ∑ j : Fin n, Complex.normSq (Δ t j i) : ℝ) = 0 := by
    have h1 := congrArg Complex.re htr
    simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.mul_re, Complex.normSq_apply, mul_comm, add_comm] using h1
  ext j i
  have hnonneg : ∀ a ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ ∑ b : Fin n, Complex.normSq (Δ t b a) :=
    fun _ _ => Finset.sum_nonneg (fun _ _ => Complex.normSq_nonneg _)
  have hi : ∑ b : Fin n, Complex.normSq (Δ t b i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre i (Finset.mem_univ i)
  have hj : Complex.normSq (Δ t j i) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hi j
      (Finset.mem_univ j)
  exact Complex.normSq_eq_zero.mp hj

/-- **Quantum Sakharov Condition 2 (continuous-time Liouville–von Neumann evolution):**
If `H` is Hermitian, `Θ` is a unitary C/CP symmetry with `Θ B Θᴴ = -B` and `Θ H = H Θ`,
and `ρ` solves `i ρ' = [H, ρ]` from a `Θ`-symmetric initial state `Θ ρ(0) Θᴴ = ρ(0)`, then
`Θ ρ(t) Θᴴ = ρ(t)` and `⟨B(t)⟩ = 0` for all `t ∈ ℝ`. -/
theorem quantum_condition2_lvne {n : ℕ} {H B Θ : Matrix (Fin n) (Fin n) ℂ}
    {ρ : ℝ → Matrix (Fin n) (Fin n) ℂ} (hH : Hᴴ = H) (hρ : SolvesLvNE H ρ)
    (hΘ : IsUnitary Θ) (hB : Θ * B * Θᴴ = -B) (hΘH : Θ * H = H * Θ)
    (hρ0 : Θ * ρ 0 * Θᴴ = ρ 0) (t : ℝ) :
    expectation B (ρ t) = 0 := by
  let Δ : ℝ → Matrix (Fin n) (Fin n) ℂ := fun s => Θ * ρ s * Θᴴ - ρ s
  have hHsym : Θ * H * Θᴴ = H := by
    rw [hΘH, Matrix.mul_assoc, hΘ.1, Matrix.mul_one]
  have hΔ_solves : SolvesLvNE H Δ := by
    intro s i j
    have hfun : (fun u => Δ u i j) =
        fun u => (∑ c : Fin n, ∑ r : Fin n, Θ i r * ρ u r c * Θᴴ c j) - ρ u i j := by
      ext u
      simp [Δ, Matrix.mul_apply, Finset.sum_mul, Matrix.sub_apply]
    rw [hfun]
    have hd1 : HasDerivAt (fun u => ∑ c : Fin n, ∑ r : Fin n, Θ i r * ρ u r c * Θᴴ c j)
        (∑ c : Fin n, ∑ r : Fin n,
          Θ i r * ((-(Complex.I) • commutator H (ρ s)) r c) * Θᴴ c j) s := by
      apply HasDerivAt.fun_sum
      intro c _
      apply HasDerivAt.fun_sum
      intro r _
      exact ((hρ s r c).const_mul (Θ i r)).mul_const (Θᴴ c j)
    have hd := hd1.sub (hρ s i j)
    convert hd using 1
    have hsum : (∑ c : Fin n, ∑ r : Fin n,
        Θ i r * ((-(Complex.I) • commutator H (ρ s)) r c) * Θᴴ c j) -
        (-(Complex.I) • commutator H (ρ s)) i j =
        (Θ * (-(Complex.I) • commutator H (ρ s)) * Θᴴ -
          (-(Complex.I) • commutator H (ρ s))) i j := by
      simp only [Matrix.sub_apply, Matrix.mul_apply, Finset.sum_mul]
    rw [hsum]
    have hconj_comm : Θ * commutator H (ρ s) * Θᴴ = commutator H (Θ * ρ s * Θᴴ) := by
      unfold commutator
      rw [Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · calc
          Θ * (H * ρ s) * Θᴴ = (Θ * H) * (1 * ρ s) * Θᴴ := by
            rw [Matrix.one_mul]; simp [Matrix.mul_assoc]
          _ = (Θ * H) * ((Θᴴ * Θ) * ρ s) * Θᴴ := by rw [hΘ.2]
          _ = (Θ * H * Θᴴ) * (Θ * ρ s * Θᴴ) := by simp [Matrix.mul_assoc]
          _ = H * (Θ * ρ s * Θᴴ) := by rw [hHsym]
      · calc
          Θ * (ρ s * H) * Θᴴ = (Θ * ρ s) * (1 * H) * Θᴴ := by
            rw [Matrix.one_mul]; simp [Matrix.mul_assoc]
          _ = (Θ * ρ s) * ((Θᴴ * Θ) * H) * Θᴴ := by rw [hΘ.2]
          _ = (Θ * ρ s * Θᴴ) * (Θ * H * Θᴴ) := by simp [Matrix.mul_assoc]
          _ = (Θ * ρ s * Θᴴ) * H := by rw [hHsym]
    have hmat : Θ * (-(Complex.I) • commutator H (ρ s)) * Θᴴ -
        (-(Complex.I) • commutator H (ρ s)) = -(Complex.I) • commutator H (Δ s) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, hconj_comm, ← smul_sub]
      congr 1
      simp only [Δ, commutator, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [hmat]
  have hΔ0 : Δ 0 = 0 := by simp [Δ, hρ0]
  have hΔt : Δ t = 0 := lvne_unique_zero hH hΔ_solves hΔ0 t
  have hρt : Θ * ρ t * Θᴴ = ρ t := sub_eq_zero.mp hΔt
  exact expectation_eq_zero_of_unitary_sym hΘ hB hρt

/-- Helper: trace of the entrywise complex conjugate equals the conjugate of the trace. -/
private lemma trace_map_star {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.map star).trace = star A.trace := by
  simp [Matrix.trace, Matrix.diag]

/-- Helper: `antiConj V` is multiplicative when `V` is unitary. -/
private lemma antiConj_mul {n : ℕ} {V A B : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitary V) :
    antiConj V (A * B) = antiConj V A * antiConj V B := by
  unfold antiConj
  have hmap : (A * B).map star = A.map star * B.map star := by
    ext i j
    simp [Matrix.mul_apply, map_sum, map_mul]
  rw [hmap]
  calc
    V * (A.map star * B.map star) * Vᴴ =
        (V * A.map star) * (1 * B.map star) * Vᴴ := by
      rw [Matrix.one_mul]; simp [Matrix.mul_assoc]
    _ = (V * A.map star) * ((Vᴴ * V) * B.map star) * Vᴴ := by rw [hV.2]
    _ = (V * A.map star * Vᴴ) * (V * B.map star * Vᴴ) := by simp [Matrix.mul_assoc]

/-- Helper: `antiConj V 1 = 1` for unitary `V`. -/
private lemma antiConj_one {n : ℕ} {V : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitary V) :
    antiConj V 1 = 1 := by
  unfold antiConj
  have h1 : (1 : Matrix (Fin n) (Fin n) ℂ).map star = 1 := by
    ext i j
    by_cases h : i = j <;> simp [h, Matrix.one_apply]
  rw [h1, Matrix.mul_one, hV.1]

/-- Anti-unitary conjugation commutes with matrix powers: `Θ H^k Θ⁻¹ = (Θ H Θ⁻¹)^k`. -/
theorem antiConj_pow {n : ℕ} {V H : Matrix (Fin n) (Fin n) ℂ} (hV : IsUnitary V) (k : ℕ) :
    antiConj V (H ^ k) = (antiConj V H) ^ k := by
  induction k with
  | zero => simp [antiConj_one hV]
  | succ k ih => rw [pow_succ, pow_succ, antiConj_mul hV, ih]

/-- **Anti-unitary CPT vanishing theorem:**
If `Θ = V K` is an anti-unitary CPT operator (`V` unitary), `B` and `ρ` are Hermitian,
`B` is CPT-odd (`V B* Vᴴ = -B`), and `ρ` is CPT-invariant (`V ρ* Vᴴ = ρ`), then
`⟨B⟩_ρ = Tr(B ρ) = 0`. -/
theorem expectation_eq_zero_of_antiunitary_cpt {n : ℕ} {V B ρ : Matrix (Fin n) (Fin n) ℂ}
    (hV : IsUnitary V) (hBh : Bᴴ = B) (hρh : ρᴴ = ρ)
    (hB : antiConj V B = -B) (hρ : antiConj V ρ = ρ) :
    expectation B ρ = 0 := by
  have hreal : star (expectation B ρ) = expectation B ρ := by
    unfold expectation
    calc
      star (B * ρ).trace = ((B * ρ)ᴴ).trace := by rw [Matrix.trace_conjTranspose]
      _ = (ρᴴ * Bᴴ).trace := by rw [Matrix.conjTranspose_mul]
      _ = (ρ * B).trace := by rw [hρh, hBh]
      _ = (B * ρ).trace := Matrix.trace_mul_comm _ _
  have hneg : expectation B ρ = -expectation B ρ := by
    calc
      expectation B ρ = star (expectation B ρ) := hreal.symm
      _ = ((B * ρ).map star).trace := by rw [expectation, trace_map_star]
      _ = (1 * (B * ρ).map star).trace := by rw [Matrix.one_mul]
      _ = ((Vᴴ * V) * (B * ρ).map star).trace := by rw [hV.2]
      _ = (V * (B * ρ).map star * Vᴴ).trace := by
        rw [Matrix.mul_assoc, Matrix.trace_mul_comm]
      _ = (antiConj V (B * ρ)).trace := by rfl
      _ = (antiConj V B * antiConj V ρ).trace := by rw [antiConj_mul hV]
      _ = ((-B) * ρ).trace := by rw [hB, hρ]
      _ = -(B * ρ).trace := by simp [Matrix.trace_neg]
  have h2 : (2 : ℂ) * expectation B ρ = 0 := by
    linear_combination hneg
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

/-- **Quantum Sakharov Condition 3 (general thermal power-series density matrix + CPT):**
If the Hamiltonian `H` is CPT-invariant (`antiConj V H = H`), `B` is Hermitian and CPT-odd
(`antiConj V B = -B`), and a Hermitian equilibrium state `ρ_eq` is an entrywise limit of
real-coefficient polynomials `∑ k ∈ range N, (a k : ℂ) • H ^ k` (for example, the Gibbs state
`Z⁻¹ exp(-β H)` with `a k = Z⁻¹ (-β)^k / k!`), then `ρ_eq` is CPT-invariant and
`⟨B⟩_eq = 0`, regardless of whether `B`, `C`, or `CP` are violated. -/
theorem quantum_condition3_thermal_series {n : ℕ} {V H B ρ_eq : Matrix (Fin n) (Fin n) ℂ}
    {a : ℕ → ℝ} (hV : IsUnitary V) (hBh : Bᴴ = B) (hρh : ρ_eqᴴ = ρ_eq)
    (hB : antiConj V B = -B) (hH : antiConj V H = H)
    (hlim : ∀ i j, Tendsto
      (fun N => (∑ k ∈ Finset.range N, (a k : ℂ) • H ^ k) i j) atTop (nhds (ρ_eq i j))) :
    antiConj V ρ_eq = ρ_eq ∧ expectation B ρ_eq = 0 := by
  have hinv_partial : ∀ N : ℕ,
      antiConj V (∑ k ∈ Finset.range N, (a k : ℂ) • H ^ k) =
        ∑ k ∈ Finset.range N, (a k : ℂ) • H ^ k := by
    intro N
    unfold antiConj
    have hmap : (∑ k ∈ Finset.range N, (a k : ℂ) • H ^ k).map star =
        ∑ k ∈ Finset.range N, (a k : ℂ) • (H ^ k).map star := by
      ext i j
      simp [Matrix.sum_apply, Complex.conj_ofReal]
    rw [hmap, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul]
    have hk : V * (H ^ k).map star * Vᴴ = H ^ k := by
      change antiConj V (H ^ k) = H ^ k
      rw [antiConj_pow hV, hH]
    rw [hk]
  have hρ_cpt : antiConj V ρ_eq = ρ_eq := by
    ext i j
    have hlim_conj : Tendsto
        (fun N => (antiConj V (∑ k ∈ Finset.range N, (a k : ℂ) • H ^ k)) i j)
        atTop (nhds ((antiConj V ρ_eq) i j)) := by
      have hexp : ∀ M : Matrix (Fin n) (Fin n) ℂ,
          (antiConj V M) i j =
            ∑ c : Fin n, ∑ r : Fin n, V i r * star (M r c) * Vᴴ c j := by
        intro M
        simp [antiConj, Matrix.mul_apply, Finset.sum_mul]
      simp_rw [hexp]
      refine tendsto_finsetSum _ fun c _ => tendsto_finsetSum _ fun r _ => ?_
      have hrc := (Complex.conjCLE.continuous.tendsto _).comp (hlim r c)
      exact ((hrc.const_mul (V i r)).mul_const (Vᴴ c j))
    have hlim_same : Tendsto
        (fun N => (antiConj V (∑ k ∈ Finset.range N, (a k : ℂ) • H ^ k)) i j)
        atTop (nhds (ρ_eq i j)) := by
      simpa only [hinv_partial] using hlim i j
    exact tendsto_nhds_unique hlim_conj hlim_same
  exact ⟨hρ_cpt, expectation_eq_zero_of_antiunitary_cpt hV hBh hρh hB hρ_cpt⟩

/-- Canonical partition function `Z(β) = ∑ i, exp(-β E_i)`. -/
noncomputable def partitionZ {n : ℕ} (E : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin n, Real.exp (-β * E i)

/-- Canonical Gibbs probability distribution `p_eq(i) = exp(-β E_i) / Z(β)`. -/
noncomputable def gibbsProb {n : ℕ} (E : Fin n → ℝ) (β : ℝ) (i : Fin n) : ℝ :=
  Real.exp (-β * E i) / partitionZ E β

/-- Canonical thermal expectation value of baryon number `⟨B⟩_eq = ∑ i, B_i p_eq(i)`. -/
noncomputable def gibbsBaryon {n : ℕ} (E B : Fin n → ℝ) (β : ℝ) : ℝ :=
  ∑ i : Fin n, B i * gibbsProb E β i

/-- Gibbs density matrix in the energy eigenbasis: `ρ_eq = diag(p_eq(i))`. -/
noncomputable def gibbsDensityMatrix {n : ℕ} (E : Fin n → ℝ) (β : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i => (gibbsProb E β i : ℂ))

/-- The partition function is strictly positive whenever the Hilbert space is nonempty (`0 < n`). -/
lemma partitionZ_pos {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (β : ℝ) :
    0 < partitionZ E β := by
  unfold partitionZ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  exact Finset.sum_pos (fun i _ => Real.exp_pos _) hne

/-- The Gibbs probabilities sum to `1` for any nonempty Hilbert space (`0 < n`). -/
lemma sum_gibbsProb_eq_one {n : ℕ} (hn : 0 < n) (E : Fin n → ℝ) (β : ℝ) :
    ∑ i : Fin n, gibbsProb E β i = 1 := by
  unfold gibbsProb
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ (ne_of_gt (partitionZ_pos hn E β))

/-- **Thermal equilibrium + CPT invariance (energy eigenbasis):**
If CPT pairs every energy eigenstate `i` with an antiparticle state `σ i` (`σ` an involution)
having equal energy `E (σ i) = E i` and opposite baryon number `B (σ i) = -B i`, then the
equilibrium baryon number vanishes identically: `⟨B⟩_eq = 0`. -/
theorem thermal_gibbs_cpt_baryon_zero {n : ℕ} {E B : Fin n → ℝ} {σ : Fin n → Fin n}
    (hσ : Function.Involutive σ) (hE : ∀ i, E (σ i) = E i) (hB : ∀ i, B (σ i) = -B i)
    (β : ℝ) :
    gibbsBaryon E B β = 0 := by
  have hp : ∀ i, gibbsProb E β (σ i) = gibbsProb E β i := by
    intro i
    simp [gibbsProb, hE i]
  have hneg : gibbsBaryon E B β = -gibbsBaryon E B β := by
    unfold gibbsBaryon
    have hreidx : ∑ i : Fin n, B (σ i) * gibbsProb E β (σ i) =
        ∑ i : Fin n, B i * gibbsProb E β i :=
      Fintype.sum_equiv hσ.toPerm _ _ (fun _ => rfl)
    calc
      ∑ i : Fin n, B i * gibbsProb E β i =
          ∑ i : Fin n, B (σ i) * gibbsProb E β (σ i) := hreidx.symm
      _ = ∑ i : Fin n, (-B i) * gibbsProb E β i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hB i, hp i]
      _ = -(∑ i : Fin n, B i * gibbsProb E β i) := by
        simp [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- **Quantum Sakharov Condition 3 (Gibbs density matrix in energy eigenbasis):**
In an energy eigenbasis where CPT acts via an involution `σ` with `E (σ i) = E i` and
`B (σ i) = -B i`, the diagonal baryon operator `B_op = diag(B)` has zero expectation value
in the Gibbs density matrix `ρ_eq = diag(exp(-β E_i) / Z)`. -/
theorem quantum_condition3_gibbs_matrix {n : ℕ} {E B : Fin n → ℝ} {σ : Fin n → Fin n}
    (hσ : Function.Involutive σ) (hE : ∀ i, E (σ i) = E i) (hB : ∀ i, B (σ i) = -B i)
    (β : ℝ) :
    expectation (Matrix.diagonal (fun i => (B i : ℂ))) (gibbsDensityMatrix E β) = 0 := by
  unfold expectation gibbsDensityMatrix
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hcast : ∑ i : Fin n, (B i : ℂ) * (gibbsProb E β i : ℂ) =
      ((gibbsBaryon E B β : ℝ) : ℂ) := by
    simp [gibbsBaryon]
  rw [hcast, thermal_gibbs_cpt_baryon_zero hσ hE hB β, Complex.ofReal_zero]

/-!
## 2. Kinetic / Master-Equation Formulation (Boltzmann / Pauli Master Equation)
-/

/-- Right-hand side of the Pauli / Boltzmann master equation:
`(L p)_i = ∑ j, (W_{ij} p_j - W_{ji} p_i)`. -/
def masterRHS {n : ℕ} (W : Fin n → Fin n → ℝ) (p : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, (W i j * p j - W j i * p i)

/-- A time-dependent occupation vector `p : ℝ → Fin n → ℝ` solves the master equation
`dp_i/dt = ∑ j, (W_{ij} p_j - W_{ji} p_i)` on `ℝ`. -/
def SolvesMasterEq {n : ℕ} (W : Fin n → Fin n → ℝ) (p : ℝ → Fin n → ℝ) : Prop :=
  ∀ t i, HasDerivAt (fun s => p s i) (masterRHS W (p t) i) t

/-- Total probability `∑ i, p_i`. -/
def totalProb {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, p i

/-- Mean baryon number `⟨B⟩ = ∑ i, B_i p_i`. -/
def meanBaryon {n : ℕ} (B p : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, B i * p i

/-- Algebraic conservation of probability: `∑ i, (masterRHS W p)_i = 0`. -/
lemma sum_masterRHS_eq_zero {n : ℕ} (W : Fin n → Fin n → ℝ) (p : Fin n → ℝ) :
    ∑ i : Fin n, masterRHS W p i = 0 := by
  unfold masterRHS
  simp_rw [Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun i j => W j i * p i)]
  exact sub_self _

/-- **Master-equation conservation of total probability:**
Along any solution of the master equation, `d/dt (∑ i, p_i(t)) = 0` and
`∑ i, p_i(t) = ∑ i, p_i(0)` for all `t ∈ ℝ`. -/
theorem masterEq_totalProb_conserved {n : ℕ} {W : Fin n → Fin n → ℝ}
    {p : ℝ → Fin n → ℝ} (hp : SolvesMasterEq W p) (t : ℝ) :
    totalProb (p t) = totalProb (p 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u => totalProb (p u)) 0 s := by
    intro s
    have h1 : HasDerivAt (fun u => ∑ i : Fin n, p u i) (∑ i : Fin n, masterRHS W (p s) i) s :=
      HasDerivAt.fun_sum (fun i _ => hp s i)
    simpa [totalProb, sum_masterRHS_eq_zero] using h1
  have hdiff : Differentiable ℝ (fun u => totalProb (p u)) :=
    fun s => (hd s).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0

/-- **Exact kinetic baryon-number production rate:**
Along any solution of the master equation,
`d⟨B(t)⟩/dt = ∑ i, ∑ j, (B_i - B_j) W_{ij} p_j(t)`. -/
theorem masterEq_baryon_rate {n : ℕ} {W : Fin n → Fin n → ℝ} {B : Fin n → ℝ}
    {p : ℝ → Fin n → ℝ} (hp : SolvesMasterEq W p) (t : ℝ) :
    HasDerivAt (fun s => meanBaryon B (p s))
      (∑ i : Fin n, ∑ j : Fin n, (B i - B j) * W i j * p t j) t := by
  unfold meanBaryon
  have hd : HasDerivAt (fun s => ∑ i : Fin n, B i * p s i)
      (∑ i : Fin n, B i * masterRHS W (p t) i) t :=
    HasDerivAt.fun_sum (fun i _ => (hp t i).const_mul (B i))
  convert hd using 1
  unfold masterRHS
  simp_rw [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
  have hswap : ∑ i : Fin n, ∑ j : Fin n, B i * (W j i * p t i) =
      ∑ i : Fin n, ∑ j : Fin n, B j * (W i j * p t j) :=
    Finset.sum_comm
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Master-equation Sakharov Condition 1 (baryon-conserving transitions):**
If `W_{ij} = 0` whenever `B_i ≠ B_j`, then `⟨B(t)⟩ = ⟨B(0)⟩` for all `t ∈ ℝ`. -/
theorem masterEq_condition1 {n : ℕ} {W : Fin n → Fin n → ℝ} {B : Fin n → ℝ}
    {p : ℝ → Fin n → ℝ} (hp : SolvesMasterEq W p)
    (hB : ∀ i j, B i ≠ B j → W i j = 0) (t : ℝ) :
    meanBaryon B (p t) = meanBaryon B (p 0) := by
  have hd : ∀ s : ℝ, HasDerivAt (fun u => meanBaryon B (p u)) 0 s := by
    intro s
    have h1 := masterEq_baryon_rate (B := B) hp s
    have hzero : ∑ i : Fin n, ∑ j : Fin n, (B i - B j) * W i j * p s j = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hij : B i = B j
      · simp [hij]
      · simp [hB i j hij]
    simpa [hzero] using h1
  have hdiff : Differentiable ℝ (fun u => meanBaryon B (p u)) :=
    fun s => (hd s).differentiableAt
  exact is_const_of_deriv_eq_zero hdiff (fun s => (hd s).deriv) t 0

/-- **Uniqueness of the linear master equation (Gronwall energy estimate):**
If `q` solves `dq_i/dt = ∑ j, (W_{ij} q_j - W_{ji} q_i)` with `q 0 = 0`, then
`q t i = 0` for all `t ∈ ℝ` and all `i : Fin n`. -/
theorem masterEq_unique_zero {n : ℕ} {W : Fin n → Fin n → ℝ}
    {q : ℝ → Fin n → ℝ} (hq : SolvesMasterEq W q) (h0 : ∀ i, q 0 i = 0)
    (t : ℝ) (i : Fin n) : q t i = 0 := by
  let E : ℝ → ℝ := fun s => ∑ k : Fin n, (q s k) ^ 2
  let C : ℝ := 4 * ∑ a : Fin n, ∑ b : Fin n, |W a b|
  have hE_nonneg : ∀ s, 0 ≤ E s := fun s =>
    Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hE_deriv : ∀ s, HasDerivAt E (2 * ∑ k : Fin n, q s k * masterRHS W (q s) k) s := by
    intro s
    have h1 : HasDerivAt (fun u => ∑ k : Fin n, (q u k) ^ 2)
        (∑ k : Fin n, 2 * q s k * masterRHS W (q s) k) s := by
      apply HasDerivAt.fun_sum
      intro k _
      have hk := (hq s k).mul (hq s k)
      have hsq : (fun u => q u k ^ 2) = fun u => q u k * q u k := by
        ext u; ring
      rw [hsq]
      convert hk using 1
      ring
    simpa [E, Finset.mul_sum, mul_assoc] using h1
  have hbound : ∀ s, |2 * ∑ k : Fin n, q s k * masterRHS W (q s) k| ≤ C * E s := by
    intro s
    have hq_le : ∀ k : Fin n, (q s k) ^ 2 ≤ E s := fun k =>
      Finset.single_le_sum (fun m _ => sq_nonneg (q s m)) (Finset.mem_univ k)
    calc
      |2 * ∑ k : Fin n, q s k * masterRHS W (q s) k|
          = |∑ k : Fin n, ∑ j : Fin n, (2 * W k j * q s k * q s j - 2 * W j k * (q s k) ^ 2)| := by
            congr 1
            unfold masterRHS
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
      _ ≤ ∑ k : Fin n, |∑ j : Fin n, (2 * W k j * q s k * q s j - 2 * W j k * (q s k) ^ 2)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, ∑ j : Fin n, |2 * W k j * q s k * q s j - 2 * W j k * (q s k) ^ 2| :=
            Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ k : Fin n, ∑ j : Fin n, (2 * |W k j| * E s + 2 * |W j k| * E s) := by
            refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun j _ => ?_
            have htri := abs_sub (2 * W k j * q s k * q s j) (2 * W j k * (q s k) ^ 2)
            have h1 : |2 * W k j * q s k * q s j| ≤ 2 * |W k j| * E s := by
              have hamgm : 2 * |q s k| * |q s j| ≤ (q s k) ^ 2 + (q s j) ^ 2 := by
                have hsq : 0 ≤ (|q s k| - |q s j|) ^ 2 := sq_nonneg _
                nlinarith [sq_abs (q s k), sq_abs (q s j)]
              have hprod : |2 * W k j * q s k * q s j| = |W k j| * (2 * |q s k| * |q s j|) := by
                simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                ring
              rw [hprod]
              have hle : (q s k) ^ 2 + (q s j) ^ 2 ≤ 2 * E s := by linarith [hq_le k, hq_le j]
              nlinarith [abs_nonneg (W k j)]
            have h2 : |2 * W j k * (q s k) ^ 2| ≤ 2 * |W j k| * E s := by
              have hprod : |2 * W j k * (q s k) ^ 2| = 2 * |W j k| * (q s k) ^ 2 := by
                rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
                  abs_of_nonneg (sq_nonneg (q s k))]
              rw [hprod]
              nlinarith [abs_nonneg (W j k), hq_le k]
            linarith
      _ = C * E s := by
            simp_rw [Finset.sum_add_distrib]
            have hswap : ∑ k : Fin n, ∑ j : Fin n, 2 * |W j k| * E s =
                ∑ k : Fin n, ∑ j : Fin n, 2 * |W k j| * E s :=
              Finset.sum_comm
            rw [hswap]
            simp only [C, Finset.mul_sum, Finset.sum_mul]
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            ring
  have hE0 : E 0 = 0 := by simp [E, h0]
  have hEt : E t = 0 := by
    by_cases ht : 0 ≤ t
    · let F : ℝ → ℝ := fun s => Real.exp (-C * s) * E s
      have hF_deriv : ∀ s, HasDerivAt F
          (Real.exp (-C * s) * (2 * ∑ k : Fin n, q s k * masterRHS W (q s) k - C * E s)) s := by
        intro s
        have hexp : HasDerivAt (fun u => Real.exp (-C * u)) (-C * Real.exp (-C * s)) s := by
          have hlin : HasDerivAt (fun u => -C * u) (-C) s := by
            simpa using (hasDerivAt_id s).const_mul (-C)
          simpa [mul_comm] using hlin.exp
        convert hexp.mul (hE_deriv s) using 1
        ring
      have hF_nonpos : ∀ s, deriv F s ≤ 0 := by
        intro s
        rw [(hF_deriv s).deriv]
        have hle := (abs_le.mp (hbound s)).2
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt (Real.exp_pos _)) (sub_nonpos.mpr hle)
      have hF_anti : Antitone F :=
        antitone_of_deriv_nonpos (fun s => (hF_deriv s).differentiableAt) hF_nonpos
      have hle0 : F t ≤ F 0 := hF_anti ht
      have hF0 : F 0 = 0 := by simp [F, hE0]
      have hge0 : 0 ≤ F t := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nonneg t)
      have hFt0 : F t = 0 := le_antisymm (hF0 ▸ hle0) hge0
      exact (mul_eq_zero.mp hFt0).resolve_left (ne_of_gt (Real.exp_pos _))
    · have ht' : t ≤ 0 := le_of_not_ge ht
      let F : ℝ → ℝ := fun s => Real.exp (C * s) * E s
      have hF_deriv : ∀ s, HasDerivAt F
          (Real.exp (C * s) * (2 * ∑ k : Fin n, q s k * masterRHS W (q s) k + C * E s)) s := by
        intro s
        have hexp : HasDerivAt (fun u => Real.exp (C * u)) (C * Real.exp (C * s)) s := by
          have hlin : HasDerivAt (fun u => C * u) C s := by
            simpa using (hasDerivAt_id s).const_mul C
          simpa [mul_comm] using hlin.exp
        convert hexp.mul (hE_deriv s) using 1
        ring
      have hF_nonneg : ∀ s, 0 ≤ deriv F s := by
        intro s
        rw [(hF_deriv s).deriv]
        have hge := (abs_le.mp (hbound s)).1
        exact mul_nonneg (le_of_lt (Real.exp_pos _)) (by linarith)
      have hF_mono : Monotone F :=
        monotone_of_deriv_nonneg (fun s => (hF_deriv s).differentiableAt) hF_nonneg
      have hle0 : F t ≤ F 0 := hF_mono ht'
      have hF0 : F 0 = 0 := by simp [F, hE0]
      have hge0 : 0 ≤ F t := mul_nonneg (le_of_lt (Real.exp_pos _)) (hE_nonneg t)
      have hFt0 : F t = 0 := le_antisymm (hF0 ▸ hle0) hge0
      exact (mul_eq_zero.mp hFt0).resolve_left (ne_of_gt (Real.exp_pos _))
  have hsq : (q t i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (q t k))).mp hEt i (Finset.mem_univ i)
  exact sq_eq_zero_iff.mp hsq

/-- **Symmetry preservation for the master equation:**
If `σ` is an involution preserving transition rates `W (σ i) (σ j) = W i j`, then any
solution `p` starting from symmetric initial data `p 0 (σ i) = p 0 i` remains symmetric
`p t (σ i) = p t i` for all `t ∈ ℝ`. -/
theorem masterEq_sym_preserved {n : ℕ} {W : Fin n → Fin n → ℝ} {σ : Fin n → Fin n}
    {p : ℝ → Fin n → ℝ} (hσ : Function.Involutive σ)
    (hW : ∀ i j, W (σ i) (σ j) = W i j) (hp : SolvesMasterEq W p)
    (h0 : ∀ i, p 0 (σ i) = p 0 i) (t : ℝ) (i : Fin n) :
    p t (σ i) = p t i := by
  let q : ℝ → Fin n → ℝ := fun s k => p s (σ k) - p s k
  have hq_solves : SolvesMasterEq W q := by
    intro s k
    have hd := (hp s (σ k)).sub (hp s k)
    convert hd using 1
    unfold masterRHS
    have hreidx : ∑ j : Fin n, (W (σ k) j * p s j - W j (σ k) * p s (σ k)) =
        ∑ j : Fin n, (W (σ k) (σ j) * p s (σ j) - W (σ j) (σ k) * p s (σ k)) :=
      (Fintype.sum_equiv hσ.toPerm _ _ (fun _ => rfl)).symm
    rw [hreidx, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hW k j, hW j k]
    simp only [q]
    ring
  have hq0 : ∀ k, q 0 k = 0 := fun k => sub_eq_zero.mpr (h0 k)
  exact sub_eq_zero.mp (masterEq_unique_zero hq_solves hq0 t i)

/-- **Master-equation Sakharov Condition 2 (C/CP invariance):**
If `σ` is an involution with `B (σ i) = -B i` and `W (σ i) (σ j) = W i j`, then any
solution of the master equation starting from `σ`-symmetric initial data `p 0 (σ i) = p 0 i`
has zero mean baryon number `⟨B(t)⟩ = 0` for all `t ∈ ℝ`. -/
theorem masterEq_condition2 {n : ℕ} {W : Fin n → Fin n → ℝ} {B : Fin n → ℝ}
    {σ : Fin n → Fin n} {p : ℝ → Fin n → ℝ} (hσ : Function.Involutive σ)
    (hB : ∀ i, B (σ i) = -B i) (hW : ∀ i j, W (σ i) (σ j) = W i j)
    (hp : SolvesMasterEq W p) (h0 : ∀ i, p 0 (σ i) = p 0 i) (t : ℝ) :
    meanBaryon B (p t) = 0 := by
  have hpt : ∀ i, p t (σ i) = p t i := masterEq_sym_preserved hσ hW hp h0 t
  have hneg : meanBaryon B (p t) = -meanBaryon B (p t) := by
    unfold meanBaryon
    have hreidx : ∑ i : Fin n, B (σ i) * p t (σ i) = ∑ i : Fin n, B i * p t i :=
      Fintype.sum_equiv hσ.toPerm _ _ (fun _ => rfl)
    calc
      ∑ i : Fin n, B i * p t i = ∑ i : Fin n, B (σ i) * p t (σ i) := hreidx.symm
      _ = ∑ i : Fin n, (-B i) * p t i := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hB i, hpt i]
      _ = -(∑ i : Fin n, B i * p t i) := by
        simp [neg_mul, Finset.sum_neg_distrib]
  linarith

/-- **Master-equation Sakharov Condition 3 (CPT + S-matrix unitarity + energy conservation):**
Even when `C`, `CP`, and `T` violation break detailed balance (`W_{ij} ≠ W_{ji}`), energy
conservation (`E_i ≠ E_j → W_{ij} = 0`) and the S-matrix unitarity / CPT sum rule
`∑ j, W_{ij} = ∑ j, W_{ji}` imply that the Gibbs distribution `p_eq i = Z⁻¹ exp(-β E_i)`
is a stationary solution of the master equation with zero baryon asymmetry `⟨B⟩_eq = 0`. -/
theorem masterEq_condition3_unitarity_equilibrium {n : ℕ} {W : Fin n → Fin n → ℝ}
    {E B : Fin n → ℝ} {σ : Fin n → Fin n} (hσ : Function.Involutive σ)
    (hE_cpt : ∀ i, E (σ i) = E i) (hB_cpt : ∀ i, B (σ i) = -B i)
    (hE_cons : ∀ i j, E i ≠ E j → W i j = 0)
    (hunit : ∀ i, ∑ j : Fin n, W i j = ∑ j : Fin n, W j i) (β : ℝ) :
    (∀ i, masterRHS W (gibbsProb E β) i = 0) ∧
      SolvesMasterEq W (fun _ => gibbsProb E β) ∧
      meanBaryon B (gibbsProb E β) = 0 := by
  have hstat : ∀ i, masterRHS W (gibbsProb E β) i = 0 := by
    intro i
    unfold masterRHS
    rw [Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin n, W i j * gibbsProb E β j =
        ∑ j : Fin n, W i j * gibbsProb E β i := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : E i = E j
      · simp [gibbsProb, hij]
      · simp [hE_cons i j hij]
    rw [h1, ← Finset.sum_mul, ← Finset.sum_mul, hunit i, sub_self]
  refine ⟨hstat, ?_, ?_⟩
  · intro t i
    rw [hstat i]
    exact hasDerivAt_const t (gibbsProb E β i)
  · exact thermal_gibbs_cpt_baryon_zero hσ hE_cpt hB_cpt β

/-- **Master-equation Sakharov Condition 3 (detailed balance equilibrium):**
If the transition rates satisfy classical detailed balance
`W_{ij} exp(-β E_j) = W_{ji} exp(-β E_i)` with CPT involution `σ` (`E (σ i) = E i`,
`B (σ i) = -B i`), then the Gibbs distribution `gibbsProb E β` is stationary with
`⟨B⟩_eq = 0`. -/
theorem masterEq_condition3_detailed_balance {n : ℕ} {W : Fin n → Fin n → ℝ}
    {E B : Fin n → ℝ} {σ : Fin n → Fin n} (β : ℝ) (hσ : Function.Involutive σ)
    (hE_cpt : ∀ i, E (σ i) = E i) (hB_cpt : ∀ i, B (σ i) = -B i)
    (hdb : ∀ i j, W i j * Real.exp (-β * E j) = W j i * Real.exp (-β * E i)) :
    (∀ i, masterRHS W (gibbsProb E β) i = 0) ∧
      SolvesMasterEq W (fun _ => gibbsProb E β) ∧
      meanBaryon B (gibbsProb E β) = 0 := by
  have hstat : ∀ i, masterRHS W (gibbsProb E β) i = 0 := by
    intro i
    unfold masterRHS gibbsProb
    refine Finset.sum_eq_zero fun j _ => ?_
    have h := congrArg (· / partitionZ E β) (hdb i j)
    simp only [mul_div_assoc] at h
    exact sub_eq_zero.mpr h
  refine ⟨hstat, ?_, ?_⟩
  · intro t i
    rw [hstat i]
    exact hasDerivAt_const t (gibbsProb E β i)
  · exact thermal_gibbs_cpt_baryon_zero hσ hE_cpt hB_cpt β

/-!
## 3. Sakharov Sufficiency — Minimal Out-of-Equilibrium Heavy-Boson Decay Model
-/

/-- Coupled out-of-equilibrium heavy-boson (`X`, `X̄`) decay ODE system with CPT-equal total
decay width `Γ`, two decay channels of baryon numbers `b₁, b₂`, and branching ratios
`(r, 1 - r)` for `X` and `(rBar, 1 - rBar)` for `X̄` (into the antiparticle channels of
baryon numbers `-b₁, -b₂`):
- `dN_X/dt = -Γ N_X`
- `dN_Xbar/dt = -Γ N_Xbar`
- `dB/dt = Γ [ (r b₁ + (1 - r) b₂) N_X - (rBar b₁ + (1 - rBar) b₂) N_Xbar ]`. -/
def SolvesDecayModel (Γ r rBar b₁ b₂ : ℝ) (N_X N_Xbar B : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt N_X (-Γ * N_X t) t) ∧
  (∀ t, HasDerivAt N_Xbar (-Γ * N_Xbar t) t) ∧
  (∀ t, HasDerivAt B
    (Γ * ((r * b₁ + (1 - r) * b₂) * N_X t - (rBar * b₁ + (1 - rBar) * b₂) * N_Xbar t)) t)

/-- Closed-form heavy-boson abundance `N(t) = N₀ exp(-Γ t)`. -/
noncomputable def decayAbundance (N₀ Γ t : ℝ) : ℝ :=
  N₀ * Real.exp (-Γ * t)

/-- Closed-form generated baryon asymmetry
`B(t) = N₀ (r - rBar) (b₁ - b₂) (1 - exp(-Γ t))`. -/
noncomputable def decayBaryon (N₀ Γ r rBar b₁ b₂ t : ℝ) : ℝ :=
  N₀ * (r - rBar) * (b₁ - b₂) * (1 - Real.exp (-Γ * t))

/-- **Existence of exact closed-form baryogenesis trajectory:**
The explicit functions `N_X(t) = N_Xbar(t) = N₀ exp(-Γ t)` and
`B(t) = N₀ (r - rBar) (b₁ - b₂) (1 - exp(-Γ t))` solve the coupled decay ODE system
with symmetric initial conditions `N_X(0) = N_Xbar(0) = N₀`, `B(0) = 0`. -/
theorem decayModel_explicit_solves (N₀ Γ r rBar b₁ b₂ : ℝ) :
    SolvesDecayModel Γ r rBar b₁ b₂
      (decayAbundance N₀ Γ) (decayAbundance N₀ Γ) (decayBaryon N₀ Γ r rBar b₁ b₂) ∧
      decayAbundance N₀ Γ 0 = N₀ ∧ decayBaryon N₀ Γ r rBar b₁ b₂ 0 = 0 := by
  have hN : ∀ t, HasDerivAt (decayAbundance N₀ Γ) (-Γ * decayAbundance N₀ Γ t) t := by
    intro t
    unfold decayAbundance
    have hlin : HasDerivAt (fun s => -Γ * s) (-Γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-Γ)
    convert hlin.exp.const_mul N₀ using 1
    ring
  have hB : ∀ t, HasDerivAt (decayBaryon N₀ Γ r rBar b₁ b₂)
      (Γ * ((r * b₁ + (1 - r) * b₂) * decayAbundance N₀ Γ t -
        (rBar * b₁ + (1 - rBar) * b₂) * decayAbundance N₀ Γ t)) t := by
    intro t
    unfold decayBaryon decayAbundance
    have hlin : HasDerivAt (fun s => -Γ * s) (-Γ) t := by
      simpa using (hasDerivAt_id t).const_mul (-Γ)
    have h1 := ((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul
      (N₀ * (r - rBar) * (b₁ - b₂))
    convert h1 using 1
    ring
  exact ⟨⟨hN, hN, hB⟩, by simp [decayAbundance], by simp [decayBaryon]⟩

/-- Helper: unique solution of the scalar exponential decay ODE `f' = -Γ f`. -/
private lemma exp_decay_unique {Γ N₀ : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t, HasDerivAt f (-Γ * f t) t) (h0 : f 0 = N₀) (t : ℝ) :
    f t = decayAbundance N₀ Γ t := by
  let g : ℝ → ℝ := fun s => f s * Real.exp (Γ * s)
  have hg : ∀ s, HasDerivAt g 0 s := by
    intro s
    have hlin : HasDerivAt (fun u => Γ * u) Γ s := by
      simpa using (hasDerivAt_id s).const_mul Γ
    convert (hf s).mul hlin.exp using 1
    ring
  have hconst : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have hg0 : g 0 = N₀ := by simp [g, h0]
  have hmul : f t * Real.exp (Γ * t) = N₀ := by rwa [hg0] at hconst
  unfold decayAbundance
  calc
    f t = (f t * Real.exp (Γ * t)) * Real.exp (-Γ * t) := by
      rw [mul_assoc, ← Real.exp_add]
      simp
    _ = N₀ * Real.exp (-Γ * t) := by rw [hmul]

/-- **Uniqueness of the heavy-boson decay solution:**
Every solution `(N_X, N_Xbar, B)` of the coupled decay ODEs starting from symmetric initial
abundance `N_X(0) = N_Xbar(0) = N₀` and zero baryon number `B(0) = 0` coincides for all
`t ∈ ℝ` with `N_X(t) = N_Xbar(t) = N₀ exp(-Γ t)` and
`B(t) = N₀ (r - rBar) (b₁ - b₂) (1 - exp(-Γ t))`. -/
theorem decayModel_unique_solution {N₀ Γ r rBar b₁ b₂ : ℝ} {N_X N_Xbar B : ℝ → ℝ}
    (hsol : SolvesDecayModel Γ r rBar b₁ b₂ N_X N_Xbar B)
    (hNX0 : N_X 0 = N₀) (hNXbar0 : N_Xbar 0 = N₀) (hB0 : B 0 = 0) (t : ℝ) :
    N_X t = decayAbundance N₀ Γ t ∧
      N_Xbar t = decayAbundance N₀ Γ t ∧
      B t = decayBaryon N₀ Γ r rBar b₁ b₂ t := by
  have hNX : ∀ s, N_X s = decayAbundance N₀ Γ s :=
    fun s => exp_decay_unique hsol.1 hNX0 s
  have hNXbar : ∀ s, N_Xbar s = decayAbundance N₀ Γ s :=
    fun s => exp_decay_unique hsol.2.1 hNXbar0 s
  have hB : B t = decayBaryon N₀ Γ r rBar b₁ b₂ t := by
    let D : ℝ → ℝ := fun s => B s - decayBaryon N₀ Γ r rBar b₁ b₂ s
    have hBexp := (decayModel_explicit_solves N₀ Γ r rBar b₁ b₂).1.2.2
    have hD : ∀ s, HasDerivAt D 0 s := by
      intro s
      have h1 := (hsol.2.2 s).sub (hBexp s)
      rw [hNX s, hNXbar s, sub_self] at h1
      exact h1
    have hconst : D t = D 0 :=
      is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt) (fun s => (hD s).deriv) t 0
    have hD0 : D 0 = 0 := by simp [D, hB0, decayBaryon]
    exact sub_eq_zero.mp (hD0 ▸ hconst)
  exact ⟨hNX t, hNXbar t, hB⟩

/-- **Asymptotic baryon asymmetry of the heavy-boson decay model:**
For `Γ > 0`, as `t → +∞` all `X` and `X̄` particles decay away and the baryon asymmetry
converges to `N₀ (r - rBar) (b₁ - b₂)`. -/
theorem decayModel_asymptotic_baryon {N₀ Γ r rBar b₁ b₂ : ℝ} (hΓ : 0 < Γ) :
    Tendsto (decayBaryon N₀ Γ r rBar b₁ b₂) atTop (nhds (N₀ * (r - rBar) * (b₁ - b₂))) := by
  have hneg : Tendsto (fun t : ℝ => -Γ * t) atTop atBot :=
    Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hΓ)
  have hexp : Tendsto (fun t : ℝ => Real.exp (-Γ * t)) atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have h1 : Tendsto (fun t : ℝ => 1 - Real.exp (-Γ * t)) atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hexp
  have h2 := h1.const_mul (N₀ * (r - rBar) * (b₁ - b₂))
  show Tendsto (fun t => N₀ * (r - rBar) * (b₁ - b₂) * (1 - Real.exp (-Γ * t)))
    atTop (nhds (N₀ * (r - rBar) * (b₁ - b₂)))
  simpa only [sub_zero, mul_one] using h2

/-- **Sakharov Necessity & Sufficiency Equivalence:**
For `N₀ > 0`, `Γ ≥ 0`, and any `t > 0`, the heavy-boson decay model generates a nonzero
baryon asymmetry `B(t) ≠ 0` **if and only if** all three Sakharov conditions hold simultaneously:
1. `b₁ ≠ b₂` (baryon-number violation between channels),
2. `r ≠ rBar` (C and CP violation between `X` and `X̄` decays), and
3. `0 < Γ` (active out-of-equilibrium decay). -/
theorem sakharov_sufficiency_iff {N₀ Γ r rBar b₁ b₂ t : ℝ}
    (hN₀ : 0 < N₀) (hΓ : 0 ≤ Γ) (ht : 0 < t) :
    decayBaryon N₀ Γ r rBar b₁ b₂ t ≠ 0 ↔ b₁ ≠ b₂ ∧ r ≠ rBar ∧ 0 < Γ := by
  unfold decayBaryon
  have hfactor : 1 - Real.exp (-Γ * t) ≠ 0 ↔ 0 < Γ := by
    constructor
    · intro hne
      rcases lt_or_eq_of_le hΓ with hpos | rfl
      · exact hpos
      · exfalso
        exact hne (by simp)
    · intro hpos
      have hlt : -Γ * t < 0 := by nlinarith
      have hexplt : Real.exp (-Γ * t) < 1 := Real.exp_lt_one_iff.mpr hlt
      linarith
  have hN0_ne : N₀ ≠ 0 := ne_of_gt hN₀
  simp only [mul_ne_zero_iff, sub_ne_zero, hfactor]
  tauto

/-- **Strictly positive monotonic baryogenesis:**
When `N₀ > 0`, `Γ > 0`, and `(r - rBar) (b₁ - b₂) > 0`, the generated baryon asymmetry `B(t)`
is strictly positive for all `t > 0`, strictly increasing on `ℝ`, and approaches the strictly
positive asymptotic value `N₀ (r - rBar) (b₁ - b₂) > 0`. -/
theorem sakharov_strictly_positive_baryogenesis {N₀ Γ r rBar b₁ b₂ : ℝ}
    (hN₀ : 0 < N₀) (hΓ : 0 < Γ) (hcpb : 0 < (r - rBar) * (b₁ - b₂)) :
    (∀ t > 0, 0 < decayBaryon N₀ Γ r rBar b₁ b₂ t) ∧
      StrictMono (decayBaryon N₀ Γ r rBar b₁ b₂) ∧
      0 < N₀ * (r - rBar) * (b₁ - b₂) := by
  have hcoeff : 0 < N₀ * (r - rBar) * (b₁ - b₂) := by
    rw [mul_assoc]
    exact mul_pos hN₀ hcpb
  refine ⟨?_, ?_, hcoeff⟩
  · intro t ht
    unfold decayBaryon
    have hlt : Real.exp (-Γ * t) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    exact mul_pos hcoeff (sub_pos.mpr hlt)
  · intro t₁ t₂ hlt
    unfold decayBaryon
    have hexp : Real.exp (-Γ * t₂) < Real.exp (-Γ * t₁) :=
      Real.exp_lt_exp.mpr (by nlinarith)
    exact mul_lt_mul_of_pos_left (by linarith) hcoeff

/-- **Equilibrium suppression when inverse decays balance forward decays:**
In the reversible decay/inverse-decay rate
`Γ [ (r b₁ + (1 - r) b₂) (N_X - N_eq) - (rBar b₁ + (1 - rBar) b₂) (N_Xbar - N_eq) ]`,
as soon as the bosons remain in thermal equilibrium (`N_X = N_eq` and `N_Xbar = N_eq`),
the instantaneous baryon production rate vanishes identically regardless of `Γ`, `b₁ ≠ b₂`,
and `r ≠ rBar`. -/
theorem reversible_decay_equilibrium_zero_rate (Γ r rBar b₁ b₂ N_eq : ℝ) :
    Γ * ((r * b₁ + (1 - r) * b₂) * (N_eq - N_eq) -
      (rBar * b₁ + (1 - rBar) * b₂) * (N_eq - N_eq)) = 0 := by
  ring

end SovietLean.Sakharov1967
