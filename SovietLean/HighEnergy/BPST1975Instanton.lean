module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Belavin, Polyakov, Schwartz & Tyupkin (1975), *Pseudoparticle solutions of the Yang–Mills equations*

Entry: `entries/high-energy/1975-bpst-yang-mills-instanton/`.

This module formalizes the mathematical core of the landmark 1975 paper by A. A. Belavin,
A. M. Polyakov, A. S. Schwartz, and Yu. S. Tyupkin (*"Pseudoparticle solutions of the
Yang–Mills equations"*, *Physics Letters B* **59** (1975), no. 1, 85–87), which discovered
the **BPST `SU(2)` Yang–Mills instanton** on 4D Euclidean space `ℝ⁴`, proved the **self-dual
Bogomolny action bound** `S_YM ≥ 8 π² |Q|`, showed that self-duality implies the full
second-order nonlinear Yang–Mills field equations via the Bianchi identity, and computed the
exact action `S_YM = 8 π²` and unit topological charge `Q = 1`:

1. **4D Levi-Civita Symbol `ε_{μνρσ}` & 't Hooft Symbols `η^a_{μν}`, `η̄^a_{μν}`:**
   - Exact `𝔰𝔲(2) ≅ ℝ³` inner product `dot3` and cross-product Lie bracket `cross3` (obeying
     `cross3_antisymm` and the Jacobi identity `cross3_jacobi`).
   - Totally antisymmetric 4D Levi-Civita tensor `leviCivita4` with `leviCivita4 0 1 2 3 = 1`
     and exact double contraction `leviCivita4_double_contract`.
   - Self-dual and anti-self-dual 't Hooft symbols `eta` and `etaBar` with exact proofs of
     antisymmetry (`eta_antisymm`, `etaBar_antisymm`), self-duality (`eta_selfDual`),
     anti-self-duality (`etaBar_antiSelfDual`), color contractions (`eta_contract_color`,
     `etaBar_contract_color`), `SU(2)` commutator identities (`eta_cross_identity`,
     `etaBar_cross_identity`, `eta_contracted_cross`, `etaBar_contracted_cross`), and sum of
     squares `∑ a μ ν, (eta a μ ν)² = 12` (`eta_sum_sq`, `etaBar_sum_sq`).

2. **4D Hodge Dual `*F`, Yang–Mills Action, Topological Charge & BPST Bogomolny Bound
   (1975, Eqs. (2)–(5)):**
   - Hodge dual `hodgeDual` on `𝔰𝔲(2)`-valued 2-forms `F : Fin 4 → Fin 4 → (Fin 3 → ℝ)`:
     antisymmetry (`hodgeDual_antisymm`), involution `**F = F` (`hodgeDual_involutive`),
     symmetry (`hodgeDual_symmetric`), and `L²` isometry (`hodgeDual_normSq`).
   - Exact pointwise Bogomolny identities (`bpst_bogomolny_identity`,
     `bpst_bogomolny_identity_anti`):
     `ymDensity F = (1 / 8) ∑_{μ,ν} ‖F_{μν} ∓ (*F)_{μν}‖² ± topDensity F`.
   - Pointwise bound `|topDensity F| ≤ ymDensity F` (`bpst_density_bound`) with exact equality
     characterizations (`bpst_density_eq_topDensity_iff`, `bpst_density_eq_neg_topDensity_iff`).
   - Global integral **BPST Bogomolny Action Bound** (`bpst_action_bound`):
     `8 π² |Q| ≤ S_YM`, saturated if and only if `F` is everywhere self-dual (for `Q ≥ 0`) or
     everywhere anti-self-dual (for `Q ≤ 0`) (`bpst_action_eq_of_selfDual`,
     `bpst_action_eq_of_antiSelfDual`, `bpst_action_eq_iff_selfDual`,
     `bpst_action_eq_iff_antiSelfDual`).

3. **Bianchi Identity & Self-Duality Implies Full Nonlinear Yang–Mills Equations (1975, §1):**
   - Genuine partial derivatives `partialDeriv`, curvature `F_{μν} = ∂_μ A_ν - ∂_ν A_μ + A_μ × A_ν`
     (`fieldStrength`), and gauge covariant derivative `D_μ T = ∂_μ T + A_μ × T` (`covDeriv`).
   - Exact **Differential Bianchi Identity** `D_ρ F_{μν} + D_μ F_{νρ} + D_ν F_{ρμ} = 0`
     (`yangMills_bianchi_identity`) and **Dual Bianchi Identity** `∑_μ D_μ (*F)_{μν} = 0`
     (`yangMills_dual_bianchi`) for any `C²` `SU(2)` connection.
   - Automatic solution of the full second-order nonlinear Yang–Mills field equations
     `∑_μ D_μ F_{μν} = 0` by every self-dual (`selfDual_implies_yangMills`) or anti-self-dual
     (`antiSelfDual_implies_yangMills`) `C²` connection.

4. **Explicit BPST 1-Instanton Solution on `ℝ⁴` (1975, Eq. (12)):**
   - Regular-gauge potential `A_μ^a(x) = 2 (∑_ν η^a_{μν} x_ν) / (‖x‖² + ρ²)` (`bpstPotential`)
     in Lorenz gauge `∑_μ ∂_μ A_μ = 0` (`bpst_instanton_lorenz_gauge`).
   - Exact closed-form curvature `F_{μν}^a(x) = -4 ρ² η^a_{μν} / (‖x‖² + ρ²)²`
     (`bpst_instanton_curvature`), everywhere self-dual (`bpst_instanton_selfDual`), solving the
     full nonlinear Yang–Mills equations `∑_μ D_μ F_{μν} = 0` (`bpst_instanton_solves_yangMills`).
   - Exact action and topological densities `48 ρ⁴ / (‖x‖² + ρ²)⁴` (`bpst_instanton_ymDensity`,
     `bpst_instanton_topDensity`).
   - Exact 4D Lebesgue integration over `ℝ⁴` (`integral_bpst_profile`):
     `S_YM = 8 π²` (`bpst_instanton_action`) and **`Q = 1`** (`bpst_instanton_topologicalCharge`),
     strictly independent of scale `ρ ≠ 0` and center `x₀ ∈ ℝ⁴` (`bpst_instanton_at_action`,
     `bpst_instanton_at_topologicalCharge`).

5. **Companion BPST 1-Anti-Instanton (`η̄`, `*F = -F`, `S_YM = 8 π²`, `Q = -1`):**
   - Exact curvature (`bpst_antiInstanton_curvature`), anti-self-duality
     (`bpst_antiInstanton_antiSelfDual`), nonlinear Yang–Mills equation
     (`bpst_antiInstanton_solves_yangMills`), action `8 π²` (`bpst_antiInstanton_action`), and
     topological charge `-1` (`bpst_antiInstanton_topologicalCharge`).

| Topic | Lean | Status |
|---|---|---|
| 4D Levi-Civita & 't Hooft self-duality / commutator laws | `eta_selfDual`, `eta_contract_color`, `eta_cross_identity` | proved |
| Hodge dual involution `**F = F` & `L²` isometry | `hodgeDual_involutive`, `hodgeDual_normSq` | proved |
| Pointwise BPST Bogomolny identity & bound | `bpst_bogomolny_identity`, `bpst_density_bound` | proved |
| Global Bogomolny action bound `8 π² |Q| ≤ S_YM` | `bpst_action_bound`, `bpst_action_eq_iff_selfDual` | proved |
| Differential & dual Bianchi identities | `yangMills_bianchi_identity`, `yangMills_dual_bianchi` | proved |
| Self-duality / anti-self-duality ⇒ Yang–Mills eqs. | `selfDual_implies_yangMills`, `antiSelfDual_implies_yangMills` | proved |
| BPST 1-instanton exact curvature, self-duality & YM eqs. | `bpst_instanton_curvature`, `bpst_instanton_selfDual`, `bpst_instanton_solves_yangMills` | proved |
| BPST 1-instanton exact action `8 π²` & charge `Q = 1` | `bpst_instanton_action`, `bpst_instanton_topologicalCharge` | proved |
| BPST 5-parameter moduli invariance `(x₀, ρ)` | `bpst_instanton_at_action`, `bpst_instanton_at_topologicalCharge` | proved |
| BPST 1-anti-instanton (`*F = -F`, `S_YM = 8 π²`, `Q = -1`) | `bpst_antiInstanton_action`, `bpst_antiInstanton_topologicalCharge` | proved |
-/

@[expose] public section

namespace SovietLean.BPST1975

open MeasureTheory BigOperators Filter Topology

/-! ### Part 1: `𝔰𝔲(2) ≅ ℝ³`, 4D Levi-Civita Symbol `ε_{μνρσ}`, and 't Hooft Symbols `η`, `η̄` -/

/-- Squared Euclidean norm on `ℝ⁴ = Fin 4 → ℝ`: `‖x‖² = ∑_μ x_μ²`. -/
def normSq4 (x : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, x μ ^ 2

theorem normSq4_nonneg (x : Fin 4 → ℝ) : 0 ≤ normSq4 x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem normSq4_add_sq_pos (x : Fin 4 → ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    0 < normSq4 x + ρ ^ 2 :=
  add_pos_of_nonneg_of_pos (normSq4_nonneg x) (sq_pos_of_ne_zero hρ)

/-- Euclidean inner product on `𝔰𝔲(2) ≅ ℝ³`: `u · v = ∑_a u_a v_a`. -/
def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  ∑ a : Fin 3, u a * v a

theorem dot3_comm (u v : Fin 3 → ℝ) : dot3 u v = dot3 v u := by
  simp only [dot3, mul_comm]

theorem dot3_self_nonneg (u : Fin 3 → ℝ) : 0 ≤ dot3 u u :=
  Finset.sum_nonneg fun a _ => mul_self_nonneg (u a)

theorem dot3_self_eq_zero {u : Fin 3 → ℝ} : dot3 u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext a
    have h0 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), u i * u i = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => mul_self_nonneg (u i)).mp h
    exact mul_self_eq_zero.mp (h0 a (Finset.mem_univ a))
  · rintro rfl
    simp [dot3]

theorem dot3_add_left (u v w : Fin 3 → ℝ) : dot3 (u + v) w = dot3 u w + dot3 v w := by
  simp only [dot3, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot3_add_right (u v w : Fin 3 → ℝ) : dot3 u (v + w) = dot3 u v + dot3 u w := by
  simp only [dot3, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot3_sub_left (u v w : Fin 3 → ℝ) : dot3 (u - v) w = dot3 u w - dot3 v w := by
  simp only [dot3, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem dot3_sub_right (u v w : Fin 3 → ℝ) : dot3 u (v - w) = dot3 u v - dot3 u w := by
  simp only [dot3, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem dot3_neg_left (u v : Fin 3 → ℝ) : dot3 (-u) v = -dot3 u v := by
  simp only [dot3, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

theorem dot3_neg_right (u v : Fin 3 → ℝ) : dot3 u (-v) = -dot3 u v := by
  simp only [dot3, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

/-- Integer-valued 3D Levi-Civita symbol `ε_{abc}` via Vandermonde sign. -/
def eps3Int (a b c : Fin 3) : ℤ :=
  Int.sign (((b : ℤ) - a) * ((c : ℤ) - a) * ((c : ℤ) - b))

/-- Real-valued 3D Levi-Civita symbol `ε_{abc}` (the `𝔰𝔲(2)` structure constants). -/
def leviCivita3 (a b c : Fin 3) : ℝ :=
  (eps3Int a b c : ℝ)

/-- `𝔰𝔲(2)` Lie bracket on `ℝ³` via the 3D cross product `(u × v)_a = ∑_{b,c} ε_{abc} u_b v_c`. -/
def cross3 (u v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun a => ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * u b * v c

theorem cross3_apply (u v : Fin 3 → ℝ) (a : Fin 3) :
    cross3 u v a = ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * u b * v c :=
  rfl

private theorem eps3Int_swap_bc (a b c : Fin 3) : eps3Int a c b = -eps3Int a b c := by
  decide +revert

theorem cross3_antisymm (u v : Fin 3 → ℝ) : cross3 u v = -cross3 v u := by
  funext a
  simp only [cross3, Pi.neg_apply, leviCivita3]
  rw [← Finset.sum_neg_distrib, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h : (eps3Int a c b : ℝ) = -(eps3Int a b c : ℝ) := by exact_mod_cast eps3Int_swap_bc a b c
  rw [h]; ring

theorem cross3_self (u : Fin 3 → ℝ) : cross3 u u = 0 := by
  have h := cross3_antisymm u u
  funext a
  have ha := congrFun h a
  simp only [Pi.neg_apply, Pi.zero_apply] at ha ⊢
  linarith

theorem cross3_add_left (u v w : Fin 3 → ℝ) : cross3 (u + v) w = cross3 u w + cross3 v w := by
  funext a
  simp only [cross3, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem cross3_add_right (u v w : Fin 3 → ℝ) : cross3 u (v + w) = cross3 u v + cross3 u w := by
  funext a
  simp only [cross3, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem cross3_sub_left (u v w : Fin 3 → ℝ) : cross3 (u - v) w = cross3 u w - cross3 v w := by
  funext a
  simp only [cross3, Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib]

theorem cross3_sub_right (u v w : Fin 3 → ℝ) : cross3 u (v - w) = cross3 u v - cross3 u w := by
  funext a
  simp only [cross3, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

theorem cross3_neg_left (u v : Fin 3 → ℝ) : cross3 (-u) v = -cross3 u v := by
  funext a
  simp only [cross3, Pi.neg_apply, mul_neg, neg_mul, Finset.sum_neg_distrib]

theorem cross3_neg_right (u v : Fin 3 → ℝ) : cross3 u (-v) = -cross3 u v := by
  funext a
  simp only [cross3, Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]

theorem cross3_smul_left (c : ℝ) (u v : Fin 3 → ℝ) : cross3 (c • u) v = c • cross3 u v := by
  funext a
  simp only [cross3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

theorem cross3_smul_right (c : ℝ) (u v : Fin 3 → ℝ) : cross3 u (c • v) = c • cross3 u v := by
  funext a
  simp only [cross3, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun d _ => ?_
  ring

/-- Exact **Jacobi identity** for the `𝔰𝔲(2)` cross-product Lie bracket on `ℝ³`. -/
theorem cross3_jacobi (u v w : Fin 3 → ℝ) :
    cross3 u (cross3 v w) + cross3 v (cross3 w u) + cross3 w (cross3 u v) = 0 := by
  funext a
  fin_cases a <;>
    simp only [cross3, leviCivita3, eps3Int, Pi.add_apply, Pi.zero_apply, Fin.sum_univ_three,
      Fin.val_zero, Fin.val_one, Fin.val_two] <;>
    norm_num <;> ring

/-- Integer-valued 4D Levi-Civita symbol `ε_{μνρσ}` via the Vandermonde sign. -/
def eps4Int (μ ν ρ σ : Fin 4) : ℤ :=
  Int.sign (((ν : ℤ) - μ) * ((ρ : ℤ) - μ) * ((σ : ℤ) - μ) *
    ((ρ : ℤ) - ν) * ((σ : ℤ) - ν) * ((σ : ℤ) - ρ))

/-- Real-valued 4D Levi-Civita tensor `ε_{μνρσ}` (`ε_{0123} = +1`, totally antisymmetric). -/
def leviCivita4 (μ ν ρ σ : Fin 4) : ℝ :=
  (eps4Int μ ν ρ σ : ℝ)

/-- Kronecker delta `δ_{μν}` on `Fin 4`. -/
def kronecker4 (μ ν : Fin 4) : ℝ :=
  if μ = ν then 1 else 0

private def kronecker4Int (μ ν : Fin 4) : ℤ :=
  if μ = ν then 1 else 0

theorem leviCivita4_0123 : leviCivita4 0 1 2 3 = 1 := by
  simp [leviCivita4, eps4Int]

private theorem eps4Int_swap_01 (μ ν ρ σ : Fin 4) :
    eps4Int ν μ ρ σ = -eps4Int μ ν ρ σ := by decide +revert

private theorem eps4Int_swap_12 (μ ν ρ σ : Fin 4) :
    eps4Int μ ρ ν σ = -eps4Int μ ν ρ σ := by decide +revert

private theorem eps4Int_swap_23 (μ ν ρ σ : Fin 4) :
    eps4Int μ ν σ ρ = -eps4Int μ ν ρ σ := by decide +revert

private theorem eps4Int_pair_comm (μ ν ρ σ : Fin 4) :
    eps4Int ρ σ μ ν = eps4Int μ ν ρ σ := by decide +revert

private theorem eps4Int_cyclic_023 (μ ν ρ σ : Fin 4) :
    eps4Int ρ ν σ μ = eps4Int μ ν ρ σ := by decide +revert

private theorem eps4Int_cyclic_032 (μ ν ρ σ : Fin 4) :
    eps4Int σ ν μ ρ = eps4Int μ ν ρ σ := by decide +revert

private theorem eps4Int_double_contract (μ ν α β : Fin 4) :
    ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * eps4Int ρ σ α β =
      2 * (kronecker4Int μ α * kronecker4Int ν β - kronecker4Int μ β * kronecker4Int ν α) := by
  decide +revert

theorem leviCivita4_swap_01 (μ ν ρ σ : Fin 4) :
    leviCivita4 ν μ ρ σ = -leviCivita4 μ ν ρ σ := by
  simp only [leviCivita4]; exact_mod_cast eps4Int_swap_01 μ ν ρ σ

theorem leviCivita4_swap_12 (μ ν ρ σ : Fin 4) :
    leviCivita4 μ ρ ν σ = -leviCivita4 μ ν ρ σ := by
  simp only [leviCivita4]; exact_mod_cast eps4Int_swap_12 μ ν ρ σ

theorem leviCivita4_swap_23 (μ ν ρ σ : Fin 4) :
    leviCivita4 μ ν σ ρ = -leviCivita4 μ ν ρ σ := by
  simp only [leviCivita4]; exact_mod_cast eps4Int_swap_23 μ ν ρ σ

theorem leviCivita4_pair_comm (μ ν ρ σ : Fin 4) :
    leviCivita4 ρ σ μ ν = leviCivita4 μ ν ρ σ := by
  simp only [leviCivita4]; exact_mod_cast eps4Int_pair_comm μ ν ρ σ

theorem leviCivita4_cyclic_023 (μ ν ρ σ : Fin 4) :
    leviCivita4 ρ ν σ μ = leviCivita4 μ ν ρ σ := by
  simp only [leviCivita4]; exact_mod_cast eps4Int_cyclic_023 μ ν ρ σ

theorem leviCivita4_cyclic_032 (μ ν ρ σ : Fin 4) :
    leviCivita4 σ ν μ ρ = leviCivita4 μ ν ρ σ := by
  simp only [leviCivita4]; exact_mod_cast eps4Int_cyclic_032 μ ν ρ σ

/-- Double contraction of 4D Levi-Civita tensors:
`∑_{ρ,σ} ε_{μνρσ} ε_{ρσαβ} = 2 (δ_{μα} δ_{νβ} - δ_{μβ} δ_{να})`. -/
theorem leviCivita4_double_contract (μ ν α β : Fin 4) :
    ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * leviCivita4 ρ σ α β =
      2 * (kronecker4 μ α * kronecker4 ν β - kronecker4 μ β * kronecker4 ν α) := by
  have h := eps4Int_double_contract μ ν α β
  have hcast : ((∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * eps4Int ρ σ α β : ℤ) : ℝ) =
      ((2 * (kronecker4Int μ α * kronecker4Int ν β -
        kronecker4Int μ β * kronecker4Int ν α) : ℤ) : ℝ) := by
    exact_mod_cast h
  simpa [leviCivita4, kronecker4, kronecker4Int] using hcast

/-- Integer-valued self-dual 't Hooft symbol `η^a_{μν}`:
`η^a_{ij} = ε_{aij}` for `i, j ∈ {0,1,2}`, `η^a_{i3} = δ_{ai}`, `η^a_{3j} = -δ_{aj}`, `η^a_{33} = 0`. -/
def etaInt (a : Fin 3) (μ ν : Fin 4) : ℤ :=
  if hμ : μ.val < 3 then
    if hν : ν.val < 3 then
      eps3Int a ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩
    else
      if a.val = μ.val then 1 else 0
  else
    if ν.val < 3 then
      if a.val = ν.val then -1 else 0
    else
      0

/-- Integer-valued anti-self-dual 't Hooft symbol `η̄^a_{μν}` (sign flipped on index `3`). -/
def etaBarInt (a : Fin 3) (μ ν : Fin 4) : ℤ :=
  if hμ : μ.val < 3 then
    if hν : ν.val < 3 then
      eps3Int a ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩
    else
      if a.val = μ.val then -1 else 0
  else
    if ν.val < 3 then
      if a.val = ν.val then 1 else 0
    else
      0

/-- Real-valued self-dual 't Hooft symbol `η^a_{μν}`. -/
def eta (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  (etaInt a μ ν : ℝ)

/-- Real-valued anti-self-dual 't Hooft symbol `η̄^a_{μν}`. -/
def etaBar (a : Fin 3) (μ ν : Fin 4) : ℝ :=
  (etaBarInt a μ ν : ℝ)

private theorem etaInt_antisymm (a : Fin 3) (μ ν : Fin 4) :
    etaInt a μ ν = -etaInt a ν μ := by decide +revert

private theorem etaBarInt_antisymm (a : Fin 3) (μ ν : Fin 4) :
    etaBarInt a μ ν = -etaBarInt a ν μ := by decide +revert

private theorem etaInt_selfDual (a : Fin 3) (μ ν : Fin 4) :
    ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * etaInt a ρ σ = 2 * etaInt a μ ν := by
  decide +revert

private theorem etaBarInt_antiSelfDual (a : Fin 3) (μ ν : Fin 4) :
    ∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * etaBarInt a ρ σ = -(2 * etaBarInt a μ ν) := by
  decide +revert

private theorem etaInt_contract_color (μ ν ρ σ : Fin 4) :
    ∑ a : Fin 3, etaInt a μ ν * etaInt a ρ σ =
      kronecker4Int μ ρ * kronecker4Int ν σ - kronecker4Int μ σ * kronecker4Int ν ρ +
        eps4Int μ ν ρ σ := by
  decide +revert

private theorem etaBarInt_contract_color (μ ν ρ σ : Fin 4) :
    ∑ a : Fin 3, etaBarInt a μ ν * etaBarInt a ρ σ =
      kronecker4Int μ ρ * kronecker4Int ν σ - kronecker4Int μ σ * kronecker4Int ν ρ -
        eps4Int μ ν ρ σ := by
  decide +revert

private theorem etaInt_cross_identity (a : Fin 3) (μ κ ν τ : Fin 4) :
    ∑ b : Fin 3, ∑ c : Fin 3, eps3Int a b c * etaInt b μ κ * etaInt c ν τ =
      kronecker4Int μ ν * etaInt a κ τ - kronecker4Int μ τ * etaInt a κ ν -
        kronecker4Int κ ν * etaInt a μ τ + kronecker4Int κ τ * etaInt a μ ν := by
  decide +revert

private theorem etaBarInt_cross_identity (a : Fin 3) (μ κ ν τ : Fin 4) :
    ∑ b : Fin 3, ∑ c : Fin 3, eps3Int a b c * etaBarInt b μ κ * etaBarInt c ν τ =
      kronecker4Int μ ν * etaBarInt a κ τ - kronecker4Int μ τ * etaBarInt a κ ν -
        kronecker4Int κ ν * etaBarInt a μ τ + kronecker4Int κ τ * etaBarInt a μ ν := by
  decide +revert

private theorem etaInt_contracted_cross (a : Fin 3) (κ ν : Fin 4) :
    ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, eps3Int a b c * etaInt b μ κ * etaInt c μ ν =
      2 * etaInt a κ ν := by
  decide +revert

private theorem etaBarInt_contracted_cross (a : Fin 3) (κ ν : Fin 4) :
    ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, eps3Int a b c * etaBarInt b μ κ * etaBarInt c μ ν =
      2 * etaBarInt a κ ν := by
  decide +revert

private theorem etaInt_sum_sq :
    ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, etaInt a μ ν ^ 2 = 12 := by
  decide

private theorem etaBarInt_sum_sq :
    ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, etaBarInt a μ ν ^ 2 = 12 := by
  decide

/-- Antisymmetry of the 't Hooft self-dual symbol: `η^a_{μν} = -η^a_{νμ}`. -/
theorem eta_antisymm (a : Fin 3) (μ ν : Fin 4) : eta a μ ν = -eta a ν μ := by
  simp only [eta]; exact_mod_cast etaInt_antisymm a μ ν

/-- Antisymmetry of the 't Hooft anti-self-dual symbol: `η̄^a_{μν} = -η̄^a_{νμ}`. -/
theorem etaBar_antisymm (a : Fin 3) (μ ν : Fin 4) : etaBar a μ ν = -etaBar a ν μ := by
  simp only [etaBar]; exact_mod_cast etaBarInt_antisymm a μ ν

theorem eta_diag (a : Fin 3) (μ : Fin 4) : eta a μ μ = 0 := by
  have h := eta_antisymm a μ μ; linarith

theorem etaBar_diag (a : Fin 3) (μ : Fin 4) : etaBar a μ μ = 0 := by
  have h := etaBar_antisymm a μ μ; linarith

/-- **Self-duality of the 't Hooft symbol `η`:**
`(1 / 2) ∑_{ρ,σ} ε_{μνρσ} η^a_{ρσ} = η^a_{μν}`. -/
theorem eta_selfDual (a : Fin 3) (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * eta a ρ σ = eta a μ ν := by
  have h : ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * eta a ρ σ = 2 * eta a μ ν := by
    have hcast : ((∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * etaInt a ρ σ : ℤ) : ℝ) =
        ((2 * etaInt a μ ν : ℤ) : ℝ) := by
      exact_mod_cast etaInt_selfDual a μ ν
    simpa [leviCivita4, eta] using hcast
  rw [h]; ring

/-- **Anti-self-duality of the 't Hooft symbol `η̄`:**
`(1 / 2) ∑_{ρ,σ} ε_{μνρσ} η̄^a_{ρσ} = -η̄^a_{μν}`. -/
theorem etaBar_antiSelfDual (a : Fin 3) (μ ν : Fin 4) :
    (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * etaBar a ρ σ =
      -etaBar a μ ν := by
  have h : ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * etaBar a ρ σ = -(2 * etaBar a μ ν) := by
    have hcast : ((∑ ρ : Fin 4, ∑ σ : Fin 4, eps4Int μ ν ρ σ * etaBarInt a ρ σ : ℤ) : ℝ) =
        ((-(2 * etaBarInt a μ ν) : ℤ) : ℝ) := by
      exact_mod_cast etaBarInt_antiSelfDual a μ ν
    simpa [leviCivita4, etaBar] using hcast
  rw [h]; ring

/-- **'t Hooft color contraction identity (`η`):**
`∑_a η^a_{μν} η^a_{ρσ} = δ_{μρ} δ_{νσ} - δ_{μσ} δ_{νρ} + ε_{μνρσ}`. -/
theorem eta_contract_color (μ ν ρ σ : Fin 4) :
    ∑ a : Fin 3, eta a μ ν * eta a ρ σ =
      kronecker4 μ ρ * kronecker4 ν σ - kronecker4 μ σ * kronecker4 ν ρ +
        leviCivita4 μ ν ρ σ := by
  have hcast : ((∑ a : Fin 3, etaInt a μ ν * etaInt a ρ σ : ℤ) : ℝ) =
      ((kronecker4Int μ ρ * kronecker4Int ν σ - kronecker4Int μ σ * kronecker4Int ν ρ +
        eps4Int μ ν ρ σ : ℤ) : ℝ) := by
    exact_mod_cast etaInt_contract_color μ ν ρ σ
  simpa [eta, kronecker4, kronecker4Int, leviCivita4] using hcast

/-- **'t Hooft color contraction identity (`η̄`):**
`∑_a η̄^a_{μν} η̄^a_{ρσ} = δ_{μρ} δ_{νσ} - δ_{μσ} δ_{νρ} - ε_{μνρσ}`. -/
theorem etaBar_contract_color (μ ν ρ σ : Fin 4) :
    ∑ a : Fin 3, etaBar a μ ν * etaBar a ρ σ =
      kronecker4 μ ρ * kronecker4 ν σ - kronecker4 μ σ * kronecker4 ν ρ -
        leviCivita4 μ ν ρ σ := by
  have hcast : ((∑ a : Fin 3, etaBarInt a μ ν * etaBarInt a ρ σ : ℤ) : ℝ) =
      ((kronecker4Int μ ρ * kronecker4Int ν σ - kronecker4Int μ σ * kronecker4Int ν ρ -
        eps4Int μ ν ρ σ : ℤ) : ℝ) := by
    exact_mod_cast etaBarInt_contract_color μ ν ρ σ
  simpa [etaBar, kronecker4, kronecker4Int, leviCivita4] using hcast

/-- **'t Hooft `SU(2)` commutator identity (`η`):**
`∑_{b,c} ε_{abc} η^b_{μκ} η^c_{ντ} = δ_{μν} η^a_{κτ} - δ_{μτ} η^a_{κν} - δ_{κν} η^a_{μτ} + δ_{κτ} η^a_{μν}`. -/
theorem eta_cross_identity (a : Fin 3) (μ κ ν τ : Fin 4) :
    ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * eta b μ κ * eta c ν τ =
      kronecker4 μ ν * eta a κ τ - kronecker4 μ τ * eta a κ ν -
        kronecker4 κ ν * eta a μ τ + kronecker4 κ τ * eta a μ ν := by
  have hcast : ((∑ b : Fin 3, ∑ c : Fin 3, eps3Int a b c * etaInt b μ κ * etaInt c ν τ : ℤ) : ℝ) =
      ((kronecker4Int μ ν * etaInt a κ τ - kronecker4Int μ τ * etaInt a κ ν -
        kronecker4Int κ ν * etaInt a μ τ + kronecker4Int κ τ * etaInt a μ ν : ℤ) : ℝ) := by
    exact_mod_cast etaInt_cross_identity a μ κ ν τ
  simpa [leviCivita3, eta, kronecker4, kronecker4Int] using hcast

/-- **'t Hooft `SU(2)` commutator identity (`η̄`):**
`∑_{b,c} ε_{abc} η̄^b_{μκ} η̄^c_{ντ} = δ_{μν} η̄^a_{κτ} - δ_{μτ} η̄^a_{κν} - δ_{κν} η̄^a_{μτ} + δ_{κτ} η̄^a_{μν}`. -/
theorem etaBar_cross_identity (a : Fin 3) (μ κ ν τ : Fin 4) :
    ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * etaBar b μ κ * etaBar c ν τ =
      kronecker4 μ ν * etaBar a κ τ - kronecker4 μ τ * etaBar a κ ν -
        kronecker4 κ ν * etaBar a μ τ + kronecker4 κ τ * etaBar a μ ν := by
  have hcast : ((∑ b : Fin 3, ∑ c : Fin 3,
      eps3Int a b c * etaBarInt b μ κ * etaBarInt c ν τ : ℤ) : ℝ) =
      ((kronecker4Int μ ν * etaBarInt a κ τ - kronecker4Int μ τ * etaBarInt a κ ν -
        kronecker4Int κ ν * etaBarInt a μ τ + kronecker4Int κ τ * etaBarInt a μ ν : ℤ) : ℝ) := by
    exact_mod_cast etaBarInt_cross_identity a μ κ ν τ
  simpa [leviCivita3, etaBar, kronecker4, kronecker4Int] using hcast

/-- Contracted `SU(2)` commutator identity for `η`:
`∑_{μ,b,c} ε_{abc} η^b_{μκ} η^c_{μν} = 2 η^a_{κν}`. -/
theorem eta_contracted_cross (a : Fin 3) (κ ν : Fin 4) :
    ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * eta b μ κ * eta c μ ν =
      2 * eta a κ ν := by
  have hcast : ((∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
      eps3Int a b c * etaInt b μ κ * etaInt c μ ν : ℤ) : ℝ) = ((2 * etaInt a κ ν : ℤ) : ℝ) := by
    exact_mod_cast etaInt_contracted_cross a κ ν
  simpa [leviCivita3, eta] using hcast

/-- Contracted `SU(2)` commutator identity for `η̄`:
`∑_{μ,b,c} ε_{abc} η̄^b_{μκ} η̄^c_{μν} = 2 η̄^a_{κν}`. -/
theorem etaBar_contracted_cross (a : Fin 3) (κ ν : Fin 4) :
    ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν =
      2 * etaBar a κ ν := by
  have hcast : ((∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
      eps3Int a b c * etaBarInt b μ κ * etaBarInt c μ ν : ℤ) : ℝ) =
      ((2 * etaBarInt a κ ν : ℤ) : ℝ) := by
    exact_mod_cast etaBarInt_contracted_cross a κ ν
  simpa [leviCivita3, etaBar] using hcast

/-- Sum of squares of the 't Hooft self-dual symbol: `∑_{a,μ,ν} (η^a_{μν})² = 12`. -/
theorem eta_sum_sq :
    ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, eta a μ ν ^ 2 = 12 := by
  have hcast : ((∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, etaInt a μ ν ^ 2 : ℤ) : ℝ) =
      ((12 : ℤ) : ℝ) := by
    exact_mod_cast etaInt_sum_sq
  simpa [eta] using hcast

/-- Sum of squares of the 't Hooft anti-self-dual symbol: `∑_{a,μ,ν} (η̄^a_{μν})² = 12`. -/
theorem etaBar_sum_sq :
    ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, etaBar a μ ν ^ 2 = 12 := by
  have hcast : ((∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, etaBarInt a μ ν ^ 2 : ℤ) : ℝ) =
      ((12 : ℤ) : ℝ) := by
    exact_mod_cast etaBarInt_sum_sq
  simpa [etaBar] using hcast

/-! ### Part 2: 4D Hodge Dual, Yang–Mills Action, Topological Charge & BPST Bogomolny Bound -/

/-- Helper lemma swapping two outer pairs of finite sums:
`∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l`. -/
private lemma sum_comm_2_2 {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] (f : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, ∑ l : ι₄, f i j k l) =
      ∑ k : ι₃, ∑ l : ι₄, ∑ i : ι₁, ∑ j : ι₂, f i j k l := by
  have step1 : (∑ i : ι₁, ∑ j : ι₂, ∑ k : ι₃, ∑ l : ι₄, f i j k l) =
      ∑ k : ι₃, ∑ i : ι₁, ∑ j : ι₂, ∑ l : ι₄, f i j k l := by
    trans (∑ i : ι₁, ∑ k : ι₃, ∑ j : ι₂, ∑ l : ι₄, f i j k l)
    · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [step1]
  refine Finset.sum_congr rfl fun k _ => ?_
  trans (∑ i : ι₁, ∑ l : ι₄, ∑ j : ι₂, f i j k l)
  · refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  · exact Finset.sum_comm

/-- An `𝔰𝔲(2)`-valued 2-tensor on `ℝ⁴` (field strength at a point). -/
abbrev FieldStrength := Fin 4 → Fin 4 → (Fin 3 → ℝ)

/-- Antisymmetry condition `F_{μν} = -F_{νμ}` for a 2-form on `ℝ⁴`. -/
def IsAntisymm2Form (F : FieldStrength) : Prop :=
  ∀ μ ν : Fin 4, F μ ν = -F ν μ

/-- 4D Euclidean Hodge dual `(*F)^a_{μν} = (1 / 2) ∑_{ρ,σ} ε_{μνρσ} F^a_{ρσ}`. -/
noncomputable def hodgeDual (F : FieldStrength) : FieldStrength :=
  fun μ ν a => (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * F ρ σ a

/-- Self-duality condition `*F = F` (BPST instanton equation). -/
def IsSelfDual (F : FieldStrength) : Prop :=
  hodgeDual F = F

/-- Anti-self-duality condition `*F = -F` (BPST anti-instanton equation). -/
def IsAntiSelfDual (F : FieldStrength) : Prop :=
  hodgeDual F = -F

/-- Pointwise Yang–Mills Euclidean action density `(1 / 4) ∑_{μ,ν} F_{μν} · F_{μν}`. -/
noncomputable def ymDensity (F : FieldStrength) : ℝ :=
  (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, dot3 (F μ ν) (F μ ν)

/-- Pointwise Pontryagin / topological charge density `(1 / 4) ∑_{μ,ν} F_{μν} · (*F)_{μν}`
(so that `Q = (1 / (8 π²)) ∫ topDensity F = (1 / (32 π²)) ∫ F^a_{μν} (*F)^a_{μν}`). -/
noncomputable def topDensity (F : FieldStrength) : ℝ :=
  (1 / 4 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, dot3 (F μ ν) (hodgeDual F μ ν)

/-- Global Euclidean Yang–Mills action `S_YM[F] = ∫_{ℝ⁴} ymDensity (F x) dx`. -/
noncomputable def ymAction (F : (Fin 4 → ℝ) → FieldStrength) : ℝ :=
  ∫ x : Fin 4 → ℝ, ymDensity (F x)

/-- Global Pontryagin topological charge (instanton number)
`Q[F] = (1 / (8 π²)) ∫_{ℝ⁴} topDensity (F x) dx`. -/
noncomputable def topologicalCharge (F : (Fin 4 → ℝ) → FieldStrength) : ℝ :=
  (1 / (8 * Real.pi ^ 2)) * ∫ x : Fin 4 → ℝ, topDensity (F x)

theorem ymDensity_nonneg (F : FieldStrength) : 0 ≤ ymDensity F := by
  apply mul_nonneg (by norm_num)
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dot3_self_nonneg _

/-- The Hodge dual `*F` of any 2-tensor is automatically antisymmetric. -/
theorem hodgeDual_antisymm (F : FieldStrength) : IsAntisymm2Form (hodgeDual F) := by
  intro μ ν
  funext a
  simp only [hodgeDual, Pi.neg_apply]
  rw [← mul_neg, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [leviCivita4_swap_01 ν μ ρ σ]; ring

/-- **Hodge Dual Involution (`**F = F`):**
In 4D Euclidean signature, the Hodge star on antisymmetric 2-forms satisfies
`hodgeDual (hodgeDual F) = F`. -/
theorem hodgeDual_involutive {F : FieldStrength} (hF : IsAntisymm2Form F) :
    hodgeDual (hodgeDual F) = F := by
  funext μ ν a
  simp only [hodgeDual]
  have h1 :
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν ρ σ *
            ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, leviCivita4 ρ σ α β * F α β a) =
      (1 / 4 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          (∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * leviCivita4 ρ σ α β) * F α β a := by
    have hmul : ∀ ρ σ : Fin 4,
        leviCivita4 μ ν ρ σ *
          ((1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4, leviCivita4 ρ σ α β * F α β a) =
        (1 / 2 : ℝ) * ∑ α : Fin 4, ∑ β : Fin 4,
          (leviCivita4 μ ν ρ σ * leviCivita4 ρ σ α β) * F α β a := by
      intro ρ σ
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun β _ => by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [← mul_assoc]
    have hq : (1 / 2 : ℝ) * (1 / 2 : ℝ) = 1 / 4 := by norm_num
    rw [hq]
    congr 1
    rw [sum_comm_2_2 (fun ρ σ α β => (leviCivita4 μ ν ρ σ * leviCivita4 ρ σ α β) * F α β a)]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun ρ _ => (Finset.sum_mul ..).symm
  rw [h1]
  simp_rw [leviCivita4_double_contract]
  have h2 : ∑ α : Fin 4, ∑ β : Fin 4,
      (2 * (kronecker4 μ α * kronecker4 ν β - kronecker4 μ β * kronecker4 ν α)) * F α β a =
      2 * (F μ ν a - F ν μ a) := by
    have hsplit : ∀ α β : Fin 4,
        (2 * (kronecker4 μ α * kronecker4 ν β - kronecker4 μ β * kronecker4 ν α)) * F α β a =
        2 * ((kronecker4 μ α * kronecker4 ν β) * F α β a -
          (kronecker4 μ β * kronecker4 ν α) * F α β a) := by
      intro α β; ring
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_sub_distrib]
    congr 1
    have hfirst : ∑ α : Fin 4, ∑ β : Fin 4, (kronecker4 μ α * kronecker4 ν β) * F α β a =
        F μ ν a := by
      simp [kronecker4]
    have hsecond : ∑ α : Fin 4, ∑ β : Fin 4, (kronecker4 μ β * kronecker4 ν α) * F α β a =
        F ν μ a := by
      simp [kronecker4]
    rw [hfirst, hsecond]
  rw [h2]
  have hanti : F ν μ a = -F μ ν a := by
    have := congrFun (hF ν μ) a
    simpa [Pi.neg_apply] using this
  rw [hanti]; ring

/-- Symmetry of the Hodge star with respect to the Euclidean inner product on 2-forms:
`⟨F, *G⟩ = ⟨*F, G⟩`. -/
theorem hodgeDual_symmetric (F G : FieldStrength) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, dot3 (F μ ν) (hodgeDual G μ ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, dot3 (hodgeDual F μ ν) (G μ ν) := by
  simp only [dot3, hodgeDual]
  have hL :
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
        F μ ν a * ((1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, leviCivita4 μ ν ρ σ * G ρ σ a) =
      (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ a : Fin 3,
        leviCivita4 μ ν ρ σ * F μ ν a * G ρ σ a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    trans (∑ a : Fin 3, (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν ρ σ * F μ ν a * G ρ σ a)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_left_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ => by ring
    · rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
  have hR :
      ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ a : Fin 3,
        ((1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4, leviCivita4 ρ σ μ ν * F μ ν a) * G ρ σ a =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
        leviCivita4 ρ σ μ ν * F μ ν a * G ρ σ a := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    trans (∑ a : Fin 3, (1 / 2 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
      leviCivita4 ρ σ μ ν * F μ ν a * G ρ σ a)
    · refine Finset.sum_congr rfl fun a _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
    · rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
  rw [hL, hR]
  congr 1
  trans (∑ μ : Fin 4, ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ a : Fin 3,
      leviCivita4 ρ σ μ ν * F μ ν a * G ρ σ a)
  · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
      Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun a _ => by rw [leviCivita4_pair_comm]
  · exact sum_comm_2_2 (fun μ ν ρ σ => ∑ a : Fin 3, leviCivita4 ρ σ μ ν * F μ ν a * G ρ σ a)

/-- **Hodge Dual `L²` Isometry:**
`∑_{μ,ν} (*F)_{μν} · (*F)_{μν} = ∑_{μ,ν} F_{μν} · F_{μν}` for any antisymmetric 2-form `F`. -/
theorem hodgeDual_normSq {F : FieldStrength} (hF : IsAntisymm2Form F) :
    ∑ μ : Fin 4, ∑ ν : Fin 4, dot3 (hodgeDual F μ ν) (hodgeDual F μ ν) =
      ∑ μ : Fin 4, ∑ ν : Fin 4, dot3 (F μ ν) (F μ ν) := by
  rw [← hodgeDual_symmetric F (hodgeDual F), hodgeDual_involutive hF]

/-- **Exact BPST Bogomolny Pointwise Identity (Self-Dual Form, 1975, Eq. (5)):**
`ymDensity F = (1 / 8) ∑_{μ,ν} ‖F_{μν} - (*F)_{μν}‖² + topDensity F`. -/
theorem bpst_bogomolny_identity {F : FieldStrength} (hF : IsAntisymm2Form F) :
    ymDensity F =
      (1 / 8 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        dot3 (F μ ν - hodgeDual F μ ν) (F μ ν - hodgeDual F μ ν) +
      topDensity F := by
  have hexpand : ∀ μ ν : Fin 4,
      dot3 (F μ ν - hodgeDual F μ ν) (F μ ν - hodgeDual F μ ν) =
      dot3 (F μ ν) (F μ ν) - 2 * dot3 (F μ ν) (hodgeDual F μ ν) +
        dot3 (hodgeDual F μ ν) (hodgeDual F μ ν) := by
    intro μ ν
    rw [dot3_sub_left, dot3_sub_right, dot3_sub_right, dot3_comm (hodgeDual F μ ν) (F μ ν)]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hodgeDual_normSq hF]
  simp only [ymDensity, topDensity]
  ring

/-- **Exact BPST Bogomolny Pointwise Identity (Anti-Self-Dual Form):**
`ymDensity F = (1 / 8) ∑_{μ,ν} ‖F_{μν} + (*F)_{μν}‖² - topDensity F`. -/
theorem bpst_bogomolny_identity_anti {F : FieldStrength} (hF : IsAntisymm2Form F) :
    ymDensity F =
      (1 / 8 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        dot3 (F μ ν + hodgeDual F μ ν) (F μ ν + hodgeDual F μ ν) -
      topDensity F := by
  have hexpand : ∀ μ ν : Fin 4,
      dot3 (F μ ν + hodgeDual F μ ν) (F μ ν + hodgeDual F μ ν) =
      dot3 (F μ ν) (F μ ν) + 2 * dot3 (F μ ν) (hodgeDual F μ ν) +
        dot3 (hodgeDual F μ ν) (hodgeDual F μ ν) := by
    intro μ ν
    rw [dot3_add_left, dot3_add_right, dot3_add_right, dot3_comm (hodgeDual F μ ν) (F μ ν)]
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hodgeDual_normSq hF]
  simp only [ymDensity, topDensity]
  ring

/-- **Pointwise BPST Bogomolny Density Bound:**
For every antisymmetric 2-form `F`, `|topDensity F| ≤ ymDensity F`. -/
theorem bpst_density_bound {F : FieldStrength} (hF : IsAntisymm2Form F) :
    |topDensity F| ≤ ymDensity F := by
  rw [abs_le]
  constructor
  · have h := bpst_bogomolny_identity_anti hF
    have hnn : 0 ≤ (1 / 8 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        dot3 (F μ ν + hodgeDual F μ ν) (F μ ν + hodgeDual F μ ν) :=
      mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dot3_self_nonneg _)
    linarith
  · have h := bpst_bogomolny_identity hF
    have hnn : 0 ≤ (1 / 8 : ℝ) * ∑ μ : Fin 4, ∑ ν : Fin 4,
        dot3 (F μ ν - hodgeDual F μ ν) (F μ ν - hodgeDual F μ ν) :=
      mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dot3_self_nonneg _)
    linarith

/-- Pointwise saturation of the Bogomolny bound (`ymDensity F = topDensity F`) holds if and
only if `F` is self-dual (`*F = F`). -/
theorem bpst_density_eq_topDensity_iff {F : FieldStrength} (hF : IsAntisymm2Form F) :
    ymDensity F = topDensity F ↔ IsSelfDual F := by
  rw [bpst_bogomolny_identity hF]
  constructor
  · intro h
    have hsum : ∑ μ : Fin 4, ∑ ν : Fin 4,
        dot3 (F μ ν - hodgeDual F μ ν) (F μ ν - hodgeDual F μ ν) = 0 := by linarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ =>
      Finset.sum_nonneg fun ν _ => dot3_self_nonneg _).mp hsum
    funext μ ν
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => dot3_self_nonneg _).mp
      (h1 μ (Finset.mem_univ μ)) ν (Finset.mem_univ ν)
    exact (sub_eq_zero.mp (dot3_self_eq_zero.mp h2)).symm
  · intro hsd
    rw [hsd]
    simp [dot3]

/-- Pointwise anti-self-dual saturation (`ymDensity F = -topDensity F`) holds if and
only if `F` is anti-self-dual (`*F = -F`). -/
theorem bpst_density_eq_neg_topDensity_iff {F : FieldStrength} (hF : IsAntisymm2Form F) :
    ymDensity F = -topDensity F ↔ IsAntiSelfDual F := by
  rw [bpst_bogomolny_identity_anti hF]
  constructor
  · intro h
    have hsum : ∑ μ : Fin 4, ∑ ν : Fin 4,
        dot3 (F μ ν + hodgeDual F μ ν) (F μ ν + hodgeDual F μ ν) = 0 := by linarith
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun μ _ =>
      Finset.sum_nonneg fun ν _ => dot3_self_nonneg _).mp hsum
    funext μ ν
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun ν _ => dot3_self_nonneg _).mp
      (h1 μ (Finset.mem_univ μ)) ν (Finset.mem_univ ν)
    have hadd : F μ ν + hodgeDual F μ ν = 0 := dot3_self_eq_zero.mp h2
    exact eq_neg_of_add_eq_zero_right hadd
  · intro hasd
    rw [hasd]
    simp [dot3]

/-- **Global BPST Bogomolny Action Bound (1975, Eq. (5)):**
For any finite-action `SU(2)` field strength `F` on `ℝ⁴`,
`8 π² |Q[F]| ≤ S_YM[F]`. -/
theorem bpst_action_bound {F : (Fin 4 → ℝ) → FieldStrength}
    (hF : ∀ x, IsAntisymm2Form (F x))
    (hym : Integrable (fun x => ymDensity (F x)))
    (htop : Integrable (fun x => topDensity (F x))) :
    8 * Real.pi ^ 2 * |topologicalCharge F| ≤ ymAction F := by
  have hpi : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  simp only [topologicalCharge, ymAction, abs_mul, abs_of_pos (one_div_pos.mpr hpi)]
  have hcancel : 8 * Real.pi ^ 2 * ((1 / (8 * Real.pi ^ 2)) * |∫ x, topDensity (F x)|) =
      |∫ x, topDensity (F x)| := by
    field_simp
  rw [hcancel]
  calc
    |∫ x, topDensity (F x)| ≤ ∫ x, |topDensity (F x)| := abs_integral_le_integral_abs
    _ ≤ ∫ x, ymDensity (F x) :=
      integral_mono htop.abs hym fun x => bpst_density_bound (hF x)

/-- Every everywhere self-dual field satisfies `S_YM = 8 π² Q` and `Q ≥ 0`. -/
theorem bpst_action_eq_of_selfDual {F : (Fin 4 → ℝ) → FieldStrength}
    (hF : ∀ x, IsAntisymm2Form (F x)) (hsd : ∀ x, IsSelfDual (F x)) :
    ymAction F = 8 * Real.pi ^ 2 * topologicalCharge F ∧ 0 ≤ topologicalCharge F := by
  have heq : (fun x => ymDensity (F x)) = (fun x => topDensity (F x)) := by
    funext x; exact (bpst_density_eq_topDensity_iff (hF x)).mpr (hsd x)
  constructor
  · simp only [ymAction, topologicalCharge, heq]
    field_simp
  · simp only [topologicalCharge, ← heq]
    exact mul_nonneg (by positivity) (integral_nonneg fun x => ymDensity_nonneg (F x))

/-- Every everywhere anti-self-dual field satisfies `S_YM = -8 π² Q` and `Q ≤ 0`. -/
theorem bpst_action_eq_of_antiSelfDual {F : (Fin 4 → ℝ) → FieldStrength}
    (hF : ∀ x, IsAntisymm2Form (F x)) (hasd : ∀ x, IsAntiSelfDual (F x)) :
    ymAction F = -(8 * Real.pi ^ 2 * topologicalCharge F) ∧ topologicalCharge F ≤ 0 := by
  have heq : (fun x => topDensity (F x)) = (fun x => -ymDensity (F x)) := by
    funext x
    have := (bpst_density_eq_neg_topDensity_iff (hF x)).mpr (hasd x)
    linarith
  have hpi : (0 : ℝ) < 8 * Real.pi ^ 2 := by positivity
  constructor
  · simp only [ymAction, topologicalCharge, heq, integral_neg]
    field_simp
  · simp only [topologicalCharge, heq, integral_neg]
    have hnn : 0 ≤ ∫ x, ymDensity (F x) := integral_nonneg fun x => ymDensity_nonneg (F x)
    nlinarith [one_div_pos.mpr hpi]

/-- **Global Self-Dual Saturation Equivalence:**
For a continuous finite-action field strength `F`, `S_YM[F] = 8 π² Q[F]` holds if and only if
`F` is everywhere self-dual (`*F = F`). -/
theorem bpst_action_eq_iff_selfDual {F : (Fin 4 → ℝ) → FieldStrength}
    (hF : ∀ x, IsAntisymm2Form (F x))
    (hcont : Continuous fun x => ymDensity (F x) - topDensity (F x))
    (hym : Integrable (fun x => ymDensity (F x)))
    (htop : Integrable (fun x => topDensity (F x))) :
    ymAction F = 8 * Real.pi ^ 2 * topologicalCharge F ↔ ∀ x, IsSelfDual (F x) := by
  constructor
  · intro heq
    have hint : ∫ x, (ymDensity (F x) - topDensity (F x)) = 0 := by
      rw [integral_sub hym htop]
      have h1 : ∫ x, ymDensity (F x) = ∫ x, topDensity (F x) := by
        simp only [ymAction, topologicalCharge] at heq
        calc
          ∫ x, ymDensity (F x) = 8 * Real.pi ^ 2 * ((1 / (8 * Real.pi ^ 2)) *
              ∫ x, topDensity (F x)) := heq
          _ = ∫ x, topDensity (F x) := by field_simp
      linarith
    have hnn : ∀ x, 0 ≤ ymDensity (F x) - topDensity (F x) := fun x => by
      have hb := (abs_le.mp (bpst_density_bound (hF x))).2
      linarith
    have hae : (fun x => ymDensity (F x) - topDensity (F x)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn (hym.sub htop)).mp hint
    have hzero : ∀ x, ymDensity (F x) - topDensity (F x) = 0 := fun x =>
      congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) x
    intro x
    exact (bpst_density_eq_topDensity_iff (hF x)).mp (sub_eq_zero.mp (hzero x))
  · intro hsd
    exact (bpst_action_eq_of_selfDual hF hsd).1

/-- **Global Anti-Self-Dual Saturation Equivalence:**
For a continuous finite-action field strength `F`, `S_YM[F] = -8 π² Q[F]` holds if and only if
`F` is everywhere anti-self-dual (`*F = -F`). -/
theorem bpst_action_eq_iff_antiSelfDual {F : (Fin 4 → ℝ) → FieldStrength}
    (hF : ∀ x, IsAntisymm2Form (F x))
    (hcont : Continuous fun x => ymDensity (F x) + topDensity (F x))
    (hym : Integrable (fun x => ymDensity (F x)))
    (htop : Integrable (fun x => topDensity (F x))) :
    ymAction F = -(8 * Real.pi ^ 2 * topologicalCharge F) ↔ ∀ x, IsAntiSelfDual (F x) := by
  constructor
  · intro heq
    have hint : ∫ x, (ymDensity (F x) + topDensity (F x)) = 0 := by
      rw [integral_add hym htop]
      have h1 : ∫ x, ymDensity (F x) = -(∫ x, topDensity (F x)) := by
        simp only [ymAction, topologicalCharge] at heq
        calc
          ∫ x, ymDensity (F x) = -(8 * Real.pi ^ 2 * ((1 / (8 * Real.pi ^ 2)) *
              ∫ x, topDensity (F x))) := heq
          _ = -(∫ x, topDensity (F x)) := by field_simp
      linarith
    have hnn : ∀ x, 0 ≤ ymDensity (F x) + topDensity (F x) := fun x => by
      have hb := (abs_le.mp (bpst_density_bound (hF x))).1
      linarith
    have hae : (fun x => ymDensity (F x) + topDensity (F x)) =ᵐ[volume] 0 :=
      (integral_eq_zero_iff_of_nonneg hnn (hym.add htop)).mp hint
    have hzero : ∀ x, ymDensity (F x) + topDensity (F x) = 0 := fun x =>
      congrFun (Measure.eq_of_ae_eq hae hcont continuous_const) x
    intro x
    exact (bpst_density_eq_neg_topDensity_iff (hF x)).mp (eq_neg_of_add_eq_zero_left (hzero x))
  · intro hasd
    exact (bpst_action_eq_of_antiSelfDual hF hasd).1

/-! ### Part 3: Partial Derivatives, Yang–Mills Curvature, Bianchi Identity & Self-Duality ⇒ YM -/

/-- Genuine coordinate partial derivative `∂_μ f(x)` on `ℝ⁴ = Fin 4 → ℝ`. -/
noncomputable def partialDeriv (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x μ t)) (x μ)

/-- Witness that `f` has `μ`-th partial derivative `d` at `x`. -/
def HasPartialDerivAt (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (d : ℝ) (x : Fin 4 → ℝ) : Prop :=
  HasDerivAt (fun t : ℝ => f (Function.update x μ t)) d (x μ)

theorem HasPartialDerivAt.partialDeriv {μ : Fin 4} {f : (Fin 4 → ℝ) → ℝ} {d : ℝ} {x : Fin 4 → ℝ}
    (h : HasPartialDerivAt μ f d x) : partialDeriv μ f x = d :=
  h.deriv

theorem HasPartialDerivAt.const (μ : Fin 4) (c : ℝ) (x : Fin 4 → ℝ) :
    HasPartialDerivAt μ (fun _ => c) 0 x :=
  hasDerivAt_const (x μ) c

theorem HasPartialDerivAt.add {μ : Fin 4} {f g : (Fin 4 → ℝ) → ℝ} {df dg : ℝ} {x : Fin 4 → ℝ}
    (hf : HasPartialDerivAt μ f df x) (hg : HasPartialDerivAt μ g dg x) :
    HasPartialDerivAt μ (fun y => f y + g y) (df + dg) x :=
  HasDerivAt.fun_add hf hg

theorem HasPartialDerivAt.sub {μ : Fin 4} {f g : (Fin 4 → ℝ) → ℝ} {df dg : ℝ} {x : Fin 4 → ℝ}
    (hf : HasPartialDerivAt μ f df x) (hg : HasPartialDerivAt μ g dg x) :
    HasPartialDerivAt μ (fun y => f y - g y) (df - dg) x :=
  HasDerivAt.fun_sub hf hg

theorem HasPartialDerivAt.mul {μ : Fin 4} {f g : (Fin 4 → ℝ) → ℝ} {df dg : ℝ} {x : Fin 4 → ℝ}
    (hf : HasPartialDerivAt μ f df x) (hg : HasPartialDerivAt μ g dg x) :
    HasPartialDerivAt μ (fun y => f y * g y) (df * g x + f x * dg) x := by
  have h := HasDerivAt.fun_mul hf hg
  simpa [HasPartialDerivAt, Function.update_eq_self] using h

theorem HasPartialDerivAt.div {μ : Fin 4} {f g : (Fin 4 → ℝ) → ℝ} {df dg : ℝ} {x : Fin 4 → ℝ}
    (hf : HasPartialDerivAt μ f df x) (hg : HasPartialDerivAt μ g dg x) (hgx : g x ≠ 0) :
    HasPartialDerivAt μ (fun y => f y / g y) ((df * g x - f x * dg) / g x ^ 2) x := by
  have hgx' : g (Function.update x μ (x μ)) ≠ 0 := by simpa [Function.update_eq_self] using hgx
  have h := HasDerivAt.fun_div hf hg hgx'
  simpa [HasPartialDerivAt, Function.update_eq_self] using h

theorem HasPartialDerivAt.pow {μ : Fin 4} {f : (Fin 4 → ℝ) → ℝ} {df : ℝ} {x : Fin 4 → ℝ}
    (hf : HasPartialDerivAt μ f df x) (n : ℕ) :
    HasPartialDerivAt μ (fun y => f y ^ n) ((n : ℝ) * f x ^ (n - 1) * df) x := by
  have h := HasDerivAt.fun_pow hf n
  simpa [HasPartialDerivAt, Function.update_eq_self] using h

theorem HasPartialDerivAt.const_mul {μ : Fin 4} (c : ℝ) {f : (Fin 4 → ℝ) → ℝ} {df : ℝ}
    {x : Fin 4 → ℝ} (hf : HasPartialDerivAt μ f df x) :
    HasPartialDerivAt μ (fun y => c * f y) (c * df) x :=
  HasDerivAt.const_mul c hf

theorem HasPartialDerivAt.sum {ι : Type*} {s : Finset ι} {μ : Fin 4}
    {f : ι → (Fin 4 → ℝ) → ℝ} {df : ι → ℝ} {x : Fin 4 → ℝ}
    (h : ∀ i ∈ s, HasPartialDerivAt μ (f i) (df i) x) :
    HasPartialDerivAt μ (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, df i) x :=
  HasDerivAt.fun_sum h

/-- Componentwise partial derivative `∂_μ u(x)` for `𝔰𝔲(2)`-valued fields `u : ℝ⁴ → ℝ³`. -/
noncomputable def partialDeriv3 (μ : Fin 4) (u : (Fin 4 → ℝ) → Fin 3 → ℝ) (x : Fin 4 → ℝ) :
    Fin 3 → ℝ :=
  fun a => partialDeriv μ (fun y => u y a) x

/-- An `SU(2)` Yang–Mills gauge potential (connection 1-form) on `ℝ⁴`. -/
abbrev GaugePotential := (Fin 4 → ℝ) → Fin 4 → (Fin 3 → ℝ)

/-- Non-Abelian `SU(2)` Yang–Mills curvature (field strength 2-form):
`F_{μν}(x) = ∂_μ A_ν(x) - ∂_ν A_μ(x) + A_μ(x) × A_ν(x)`. -/
noncomputable def fieldStrength (A : GaugePotential) (x : Fin 4 → ℝ) : FieldStrength :=
  fun μ ν =>
    partialDeriv3 μ (fun y => A y ν) x - partialDeriv3 ν (fun y => A y μ) x +
      cross3 (A x μ) (A x ν)

/-- Antisymmetry of the Yang–Mills curvature `F_{μν} = -F_{νμ}`. -/
theorem fieldStrength_antisymm (A : GaugePotential) (x : Fin 4 → ℝ) :
    IsAntisymm2Form (fieldStrength A x) := by
  intro μ ν
  simp only [fieldStrength, cross3_antisymm (A x ν) (A x μ)]
  funext a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply]
  ring

/-- Adjoint gauge covariant derivative `D_μ T(x) = ∂_μ T(x) + A_μ(x) × T(x)`. -/
noncomputable def covDeriv (A : GaugePotential) (T : (Fin 4 → ℝ) → Fin 3 → ℝ)
    (μ : Fin 4) (x : Fin 4 → ℝ) : Fin 3 → ℝ :=
  partialDeriv3 μ T x + cross3 (A x μ) (T x)

/-- Left-hand side of the second-order nonlinear Yang–Mills field equation:
`(D_μ F_{μν})(x) = ∑_μ (∂_μ F_{μν}(x) + A_μ(x) × F_{μν}(x))`. -/
noncomputable def ymFieldEqLHS (A : GaugePotential) (x : Fin 4 → ℝ) (ν : Fin 4) : Fin 3 → ℝ :=
  ∑ μ : Fin 4, covDeriv A (fun y => fieldStrength A y μ ν) μ x

/-- Regularity (`C²` at `x` with Schwarz symmetry of mixed second partial derivatives)
for an `SU(2)` gauge connection `A`. -/
structure IsC2ConnectionAt (A : GaugePotential) (x : Fin 4 → ℝ) : Prop where
  hasPartialA : ∀ μ ν a, HasPartialDerivAt μ (fun y => A y ν a)
    (partialDeriv μ (fun y => A y ν a) x) x
  hasPartial2A : ∀ ρ μ ν a, HasPartialDerivAt ρ
    (fun y => partialDeriv μ (fun z => A z ν a) y)
    (partialDeriv ρ (fun y => partialDeriv μ (fun z => A z ν a) y) x) x
  schwarz : ∀ ρ μ ν a,
    partialDeriv ρ (fun y => partialDeriv μ (fun z => A z ν a) y) x =
      partialDeriv μ (fun y => partialDeriv ρ (fun z => A z ν a) y) x

private lemma hasPartialDerivAt_cross3 {A : GaugePotential} {x : Fin 4 → ℝ}
    (hC2 : IsC2ConnectionAt A x) (ρ μ ν : Fin 4) (a : Fin 3) :
    HasPartialDerivAt ρ (fun y => cross3 (A y μ) (A y ν) a)
      (cross3 (partialDeriv3 ρ (fun y => A y μ) x) (A x ν) a +
        cross3 (A x μ) (partialDeriv3 ρ (fun y => A y ν) x) a) x := by
  have hterm : ∀ b c : Fin 3,
      HasPartialDerivAt ρ (fun y => leviCivita3 a b c * A y μ b * A y ν c)
        (leviCivita3 a b c * partialDeriv ρ (fun y => A y μ b) x * A x ν c +
          leviCivita3 a b c * A x μ b * partialDeriv ρ (fun y => A y ν c) x) x := by
    intro b c
    have h1 := (hC2.hasPartialA ρ μ b).const_mul (leviCivita3 a b c)
    have h2 := h1.mul (hC2.hasPartialA ρ ν c)
    convert h2 using 1
  have hsum :
      HasPartialDerivAt ρ (fun y => ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita3 a b c * A y μ b * A y ν c)
        (∑ b : Fin 3, ∑ c : Fin 3,
          (leviCivita3 a b c * partialDeriv ρ (fun y => A y μ b) x * A x ν c +
            leviCivita3 a b c * A x μ b * partialDeriv ρ (fun y => A y ν c) x)) x :=
    HasPartialDerivAt.sum fun b _ => HasPartialDerivAt.sum fun c _ => hterm b c
  have hval :
      cross3 (partialDeriv3 ρ (fun y => A y μ) x) (A x ν) a +
        cross3 (A x μ) (partialDeriv3 ρ (fun y => A y ν) x) a =
      ∑ b : Fin 3, ∑ c : Fin 3,
        (leviCivita3 a b c * partialDeriv ρ (fun y => A y μ b) x * A x ν c +
          leviCivita3 a b c * A x μ b * partialDeriv ρ (fun y => A y ν c) x) := by
    simp only [cross3, partialDeriv3]
    simp_rw [Finset.sum_add_distrib]
  rw [hval]
  exact hsum

private lemma hasPartialDerivAt_fieldStrength {A : GaugePotential} {x : Fin 4 → ℝ}
    (hC2 : IsC2ConnectionAt A x) (ρ μ ν : Fin 4) (a : Fin 3) :
    HasPartialDerivAt ρ (fun y => fieldStrength A y μ ν a)
      (partialDeriv ρ (fun y => partialDeriv μ (fun z => A z ν a) y) x -
        partialDeriv ρ (fun y => partialDeriv ν (fun z => A z μ a) y) x +
        (cross3 (partialDeriv3 ρ (fun y => A y μ) x) (A x ν) a +
          cross3 (A x μ) (partialDeriv3 ρ (fun y => A y ν) x) a)) x := by
  have h1 := hC2.hasPartial2A ρ μ ν a
  have h2 := hC2.hasPartial2A ρ ν μ a
  have h3 := hasPartialDerivAt_cross3 hC2 ρ μ ν a
  exact (h1.sub h2).add h3

/-- **Differential Bianchi Identity for Non-Abelian `SU(2)` Yang–Mills Fields:**
For any `C²` connection `A` at `x`,
`D_ρ F_{μν} + D_μ F_{νρ} + D_ν F_{ρμ} = 0`. -/
theorem yangMills_bianchi_identity {A : GaugePotential} {x : Fin 4 → ℝ}
    (hC2 : IsC2ConnectionAt A x) (ρ μ ν : Fin 4) :
    covDeriv A (fun y => fieldStrength A y μ ν) ρ x +
      covDeriv A (fun y => fieldStrength A y ν ρ) μ x +
      covDeriv A (fun y => fieldStrength A y ρ μ) ν x = 0 := by
  have hexpand : ∀ α β γ : Fin 4,
      covDeriv A (fun y => fieldStrength A y β γ) α x =
      (fun a => partialDeriv α (fun y => partialDeriv β (fun z => A z γ a) y) x -
        partialDeriv α (fun y => partialDeriv γ (fun z => A z β a) y) x) +
      cross3 (partialDeriv3 α (fun y => A y β) x) (A x γ) +
      cross3 (A x β) (partialDeriv3 α (fun y => A y γ) x) +
      cross3 (A x α) (partialDeriv3 β (fun y => A y γ) x) -
      cross3 (A x α) (partialDeriv3 γ (fun y => A y β) x) +
      cross3 (A x α) (cross3 (A x β) (A x γ)) := by
    intro α β γ
    funext a
    have hp := (hasPartialDerivAt_fieldStrength hC2 α β γ a).partialDeriv
    have hcr : cross3 (A x α) (fieldStrength A x β γ) a =
        cross3 (A x α) (partialDeriv3 β (fun y => A y γ) x) a -
        cross3 (A x α) (partialDeriv3 γ (fun y => A y β) x) a +
        cross3 (A x α) (cross3 (A x β) (A x γ)) a := by
      simp only [fieldStrength, cross3_add_right, cross3_sub_right, Pi.add_apply, Pi.sub_apply]
    simp only [covDeriv, partialDeriv3, Pi.add_apply, Pi.sub_apply]
    rw [hp, hcr]
    ring
  rw [hexpand ρ μ ν, hexpand μ ν ρ, hexpand ν ρ μ]
  have hjac := cross3_jacobi (A x ρ) (A x μ) (A x ν)
  have hswap1 : cross3 (partialDeriv3 ρ (fun y => A y μ) x) (A x ν) =
      -cross3 (A x ν) (partialDeriv3 ρ (fun y => A y μ) x) :=
    cross3_antisymm _ _
  have hswap2 : cross3 (partialDeriv3 μ (fun y => A y ν) x) (A x ρ) =
      -cross3 (A x ρ) (partialDeriv3 μ (fun y => A y ν) x) :=
    cross3_antisymm _ _
  have hswap3 : cross3 (partialDeriv3 ν (fun y => A y ρ) x) (A x μ) =
      -cross3 (A x μ) (partialDeriv3 ν (fun y => A y ρ) x) :=
    cross3_antisymm _ _
  funext a
  have hj := congrFun hjac a
  have hs1 := congrFun hswap1 a
  have hs2 := congrFun hswap2 a
  have hs3 := congrFun hswap3 a
  have hsch1 := hC2.schwarz ρ μ ν a
  have hsch2 := hC2.schwarz μ ν ρ a
  have hsch3 := hC2.schwarz ν ρ μ a
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hj hs1 hs2 hs3 ⊢
  linarith

/-- **Dual Bianchi Identity (`∑_μ D_μ (*F)_{μν} = 0`):**
For any `C²` `SU(2)` connection `A` at `x`, the covariant divergence of the Hodge dual `*F`
vanishes identically. -/
theorem yangMills_dual_bianchi {A : GaugePotential} {x : Fin 4 → ℝ}
    (hC2 : IsC2ConnectionAt A x) (ν : Fin 4) :
    ∑ μ : Fin 4, covDeriv A (fun y => hodgeDual (fieldStrength A y) μ ν) μ x = 0 := by
  have hcov_dual : ∀ μ : Fin 4, ∀ a : Fin 3,
      covDeriv A (fun y => hodgeDual (fieldStrength A y) μ ν) μ x a =
      (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
        leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y ρ σ) μ x a := by
    intro μ a
    have hp_dual :
        HasPartialDerivAt μ (fun y => hodgeDual (fieldStrength A y) μ ν a)
          ((1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * partialDeriv μ (fun y => fieldStrength A y ρ σ a) x) x := by
      apply HasPartialDerivAt.const_mul
      apply HasPartialDerivAt.sum; intro ρ _
      apply HasPartialDerivAt.sum; intro σ _
      apply HasPartialDerivAt.const_mul
      have hfs := hasPartialDerivAt_fieldStrength hC2 μ ρ σ a
      rwa [hfs.partialDeriv]
    simp only [covDeriv, partialDeriv3, Pi.add_apply]
    rw [hp_dual.partialDeriv]
    have hcross :
        cross3 (A x μ) (hodgeDual (fieldStrength A x) μ ν) a =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν ρ σ * cross3 (A x μ) (fieldStrength A x ρ σ) a := by
      simp only [cross3, hodgeDual]
      calc
        ∑ b : Fin 3, ∑ c : Fin 3,
            leviCivita3 a b c * A x μ b *
              ((1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
                leviCivita4 μ ν ρ σ * fieldStrength A x ρ σ c)
          = (1 / 2 : ℝ) * ∑ b : Fin 3, ∑ c : Fin 3, ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * (leviCivita3 a b c * A x μ b * fieldStrength A x ρ σ c) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => by ring
        _ = (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
              leviCivita4 μ ν ρ σ * (leviCivita3 a b c * A x μ b * fieldStrength A x ρ σ c) := by
            congr 1
            exact sum_comm_2_2 (fun b c ρ σ =>
              leviCivita4 μ ν ρ σ * (leviCivita3 a b c * A x μ b * fieldStrength A x ρ σ c))
        _ = (1 / 2 : ℝ) * ∑ ρ : Fin 4, ∑ σ : Fin 4,
              leviCivita4 μ ν ρ σ * ∑ b : Fin 3, ∑ c : Fin 3,
                leviCivita3 a b c * A x μ b * fieldStrength A x ρ σ c := by
            congr 1
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => (Finset.mul_sum ..).symm
    rw [hcross, ← mul_add, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun σ _ => by ring
  funext a
  simp only [Finset.sum_apply, Pi.zero_apply]
  simp_rw [hcov_dual]
  rw [← Finset.mul_sum]
  set S : ℝ := ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
    leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y ρ σ) μ x a
  have hS1 : S = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y σ μ) ρ x a := by
    calc
      S = ∑ ρ : Fin 4, ∑ σ : Fin 4, ∑ μ : Fin 4,
            leviCivita4 ρ ν σ μ * covDeriv A (fun y => fieldStrength A y σ μ) ρ x a := rfl
      _ = ∑ ρ : Fin 4, ∑ μ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 ρ ν σ μ * covDeriv A (fun y => fieldStrength A y σ μ) ρ x a := by
          refine Finset.sum_congr rfl fun ρ _ => Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 ρ ν σ μ * covDeriv A (fun y => fieldStrength A y σ μ) ρ x a :=
          Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y σ μ) ρ x a := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
            Finset.sum_congr rfl fun σ _ => by rw [leviCivita4_cyclic_023]
  have hS2 : S = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
      leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y μ ρ) σ x a := by
    calc
      S = ∑ σ : Fin 4, ∑ μ : Fin 4, ∑ ρ : Fin 4,
            leviCivita4 σ ν μ ρ * covDeriv A (fun y => fieldStrength A y μ ρ) σ x a := rfl
      _ = ∑ μ : Fin 4, ∑ σ : Fin 4, ∑ ρ : Fin 4,
            leviCivita4 σ ν μ ρ * covDeriv A (fun y => fieldStrength A y μ ρ) σ x a :=
          Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 σ ν μ ρ * covDeriv A (fun y => fieldStrength A y μ ρ) σ x a := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = ∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
            leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y μ ρ) σ x a := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ρ _ =>
            Finset.sum_congr rfl fun σ _ => by rw [leviCivita4_cyclic_032]
  have h3S : 3 * S = 0 := by
    have hsplit : 3 * S =
        (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y ρ σ) μ x a) +
        (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y σ μ) ρ x a) +
        (∑ μ : Fin 4, ∑ ρ : Fin 4, ∑ σ : Fin 4,
          leviCivita4 μ ν ρ σ * covDeriv A (fun y => fieldStrength A y μ ρ) σ x a) := by
      rw [← hS1, ← hS2]; ring
    rw [hsplit]
    simp_rw [← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ρ _ =>
      Finset.sum_eq_zero fun σ _ => ?_
    have hb := congrFun (yangMills_bianchi_identity hC2 μ ρ σ) a
    simp only [Pi.add_apply, Pi.zero_apply] at hb
    rw [hb, mul_zero]
  have hS0 : S = 0 := by linarith
  rw [hS0, mul_zero]

/-- **Self-Duality Implies Full Nonlinear Yang–Mills Equations (BPST 1975, §1):**
Every `C²` self-dual `SU(2)` gauge connection (`*F = F` everywhere) automatically solves the
full second-order nonlinear Yang–Mills field equations `∑_μ D_μ F_{μν} = 0`. -/
theorem selfDual_implies_yangMills {A : GaugePotential} {x : Fin 4 → ℝ}
    (hC2 : IsC2ConnectionAt A x) (hsd : ∀ y, IsSelfDual (fieldStrength A y)) (ν : Fin 4) :
    ymFieldEqLHS A x ν = 0 := by
  simp only [ymFieldEqLHS]
  have hcongr : ∀ μ : Fin 4,
      covDeriv A (fun y => fieldStrength A y μ ν) μ x =
      covDeriv A (fun y => hodgeDual (fieldStrength A y) μ ν) μ x := by
    intro μ
    have hfun : (fun y => fieldStrength A y μ ν) = (fun y => hodgeDual (fieldStrength A y) μ ν) := by
      funext y; exact congrFun (congrFun (hsd y).symm μ) ν
    rw [hfun]
  simp_rw [hcongr]
  exact yangMills_dual_bianchi hC2 ν

/-- **Anti-Self-Duality Implies Full Nonlinear Yang–Mills Equations:**
Every `C²` anti-self-dual `SU(2)` gauge connection (`*F = -F` everywhere) automatically solves
the full second-order nonlinear Yang–Mills field equations `∑_μ D_μ F_{μν} = 0`. -/
theorem antiSelfDual_implies_yangMills {A : GaugePotential} {x : Fin 4 → ℝ}
    (hC2 : IsC2ConnectionAt A x) (hasd : ∀ y, IsAntiSelfDual (fieldStrength A y)) (ν : Fin 4) :
    ymFieldEqLHS A x ν = 0 := by
  have hdual := yangMills_dual_bianchi hC2 ν
  have hcongr : ∀ μ : Fin 4,
      covDeriv A (fun y => hodgeDual (fieldStrength A y) μ ν) μ x =
      -covDeriv A (fun y => fieldStrength A y μ ν) μ x := by
    intro μ
    have hfun : (fun y => hodgeDual (fieldStrength A y) μ ν) =
        (fun y => -fieldStrength A y μ ν) := by
      funext y
      have := congrFun (congrFun (hasd y) μ) ν
      simpa [Pi.neg_apply] using this
    rw [hfun]
    funext a
    simp only [covDeriv, partialDeriv3, partialDeriv, Pi.add_apply, Pi.neg_apply,
      cross3_neg_right, deriv.fun_neg]
    ring
  simp_rw [hcongr, Finset.sum_neg_distrib] at hdual
  exact neg_eq_zero.mp hdual

/-! ### Part 4: The Explicit BPST 1-Instanton Solution on `ℝ⁴` (1975, Eq. (12)) -/

/-- **BPST 1-Instanton Gauge Potential** of scale `ρ` centered at the origin in regular gauge:
`A_μ^a(x) = 2 (∑_ν η^a_{μν} x_ν) / (‖x‖² + ρ²)`. -/
noncomputable def bpstPotential (ρ : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) (a : Fin 3) : ℝ :=
  2 * (∑ ν : Fin 4, eta a μ ν * x ν) / (normSq4 x + ρ ^ 2)

/-- Closed-form **BPST 1-Instanton Field Strength** of scale `ρ`:
`F_{μν}^a(x) = -4 ρ² η^a_{μν} / (‖x‖² + ρ²)²`. -/
noncomputable def bpstCurvature (ρ : ℝ) (x : Fin 4 → ℝ) : FieldStrength :=
  fun μ ν a => -4 * ρ ^ 2 * eta a μ ν / (normSq4 x + ρ ^ 2) ^ 2

private lemma hasPartialDerivAt_coord (μ ν : Fin 4) (x : Fin 4 → ℝ) :
    HasPartialDerivAt μ (fun y => y ν) (kronecker4 ν μ) x := by
  unfold HasPartialDerivAt kronecker4
  by_cases h : ν = μ
  · subst h
    simp only [Function.update_self, ↓reduceIte]
    exact hasDerivAt_id' (x ν)
  · have hfun : (fun t : ℝ => Function.update x μ t ν) = fun _ => x ν := by
      funext t; exact Function.update_of_ne h t x
    rw [hfun, ite_eq_right_iff.mpr fun hc => absurd hc h]
    exact hasDerivAt_const (x μ) (x ν)

private lemma hasPartialDerivAt_normSq4 (μ : Fin 4) (x : Fin 4 → ℝ) :
    HasPartialDerivAt μ normSq4 (2 * x μ) x := by
  have hterm : ∀ ν : Fin 4,
      HasPartialDerivAt μ (fun y => y ν ^ 2) (2 * x ν * kronecker4 ν μ) x := by
    intro ν
    have h1 := (hasPartialDerivAt_coord μ ν x).pow 2
    simpa [mul_assoc] using h1
  have hsum := HasPartialDerivAt.sum (s := Finset.univ) fun ν _ => hterm ν
  have hval : ∑ ν : Fin 4, 2 * x ν * kronecker4 ν μ = 2 * x μ := by
    simp [kronecker4]
  rwa [hval] at hsum

private lemma hasPartialDerivAt_inv_denom_sq {ρ : ℝ} (hρ : ρ ≠ 0) (μ : Fin 4) (x : Fin 4 → ℝ) :
    HasPartialDerivAt μ (fun y => 1 / (normSq4 y + ρ ^ 2) ^ 2)
      (-4 * x μ / (normSq4 x + ρ ^ 2) ^ 3) x := by
  have hD : HasPartialDerivAt μ (fun y => normSq4 y + ρ ^ 2) (2 * x μ) x := by
    simpa using (hasPartialDerivAt_normSq4 μ x).add (HasPartialDerivAt.const μ (ρ ^ 2) x)
  have hD2 : HasPartialDerivAt μ (fun y => (normSq4 y + ρ ^ 2) ^ 2)
      (2 * (normSq4 x + ρ ^ 2) * (2 * x μ)) x := by
    simpa using hD.pow 2
  have hpos : normSq4 x + ρ ^ 2 ≠ 0 := (normSq4_add_sq_pos x hρ).ne'
  have hinv := (HasPartialDerivAt.const μ (1 : ℝ) x).div hD2 (pow_ne_zero 2 hpos)
  have hval :
      (0 * (normSq4 x + ρ ^ 2) ^ 2 - 1 * (2 * (normSq4 x + ρ ^ 2) * (2 * x μ))) /
        ((normSq4 x + ρ ^ 2) ^ 2) ^ 2 =
      -4 * x μ / (normSq4 x + ρ ^ 2) ^ 3 := by
    field_simp [hpos]
    ring
  rwa [hval] at hinv

/-- Exact partial derivative of the BPST 1-instanton potential `∂_μ A_ν^a(x)`. -/
theorem bpstPotential_hasPartialDerivAt {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ)
    (μ ν : Fin 4) (a : Fin 3) :
    HasPartialDerivAt μ (fun y => bpstPotential ρ y ν a)
      ((2 * eta a ν μ * (normSq4 x + ρ ^ 2) -
        4 * x μ * (∑ κ : Fin 4, eta a ν κ * x κ)) / (normSq4 x + ρ ^ 2) ^ 2) x := by
  have hnum : HasPartialDerivAt μ (fun y => 2 * ∑ κ : Fin 4, eta a ν κ * y κ)
      (2 * eta a ν μ) x := by
    have hsum : HasPartialDerivAt μ (fun y => ∑ κ : Fin 4, eta a ν κ * y κ)
        (∑ κ : Fin 4, eta a ν κ * kronecker4 κ μ) x :=
      HasPartialDerivAt.sum fun κ _ => (hasPartialDerivAt_coord μ κ x).const_mul (eta a ν κ)
    have h2 := hsum.const_mul 2
    have hval : 2 * ∑ κ : Fin 4, eta a ν κ * kronecker4 κ μ = 2 * eta a ν μ := by
      simp [kronecker4]
    rwa [hval] at h2
  have hden : HasPartialDerivAt μ (fun y => normSq4 y + ρ ^ 2) (2 * x μ) x := by
    simpa using (hasPartialDerivAt_normSq4 μ x).add (HasPartialDerivAt.const μ (ρ ^ 2) x)
  have hpos : normSq4 x + ρ ^ 2 ≠ 0 := (normSq4_add_sq_pos x hρ).ne'
  have hdiv := hnum.div hden hpos
  have hval :
      (2 * eta a ν μ * (normSq4 x + ρ ^ 2) -
        2 * (∑ κ : Fin 4, eta a ν κ * x κ) * (2 * x μ)) / (normSq4 x + ρ ^ 2) ^ 2 =
      (2 * eta a ν μ * (normSq4 x + ρ ^ 2) -
        4 * x μ * (∑ κ : Fin 4, eta a ν κ * x κ)) / (normSq4 x + ρ ^ 2) ^ 2 := by
    ring
  rwa [hval] at hdiv

private lemma sum_eta_quad_zero (a : Fin 3) (x : Fin 4 → ℝ) :
    ∑ κ : Fin 4, ∑ τ : Fin 4, eta a κ τ * x κ * x τ = 0 := by
  have hneg :
      ∑ κ : Fin 4, ∑ τ : Fin 4, eta a κ τ * x κ * x τ =
      -(∑ κ : Fin 4, ∑ τ : Fin 4, eta a κ τ * x κ * x τ) := by
    calc
      ∑ κ : Fin 4, ∑ τ : Fin 4, eta a κ τ * x κ * x τ
        = ∑ τ : Fin 4, ∑ κ : Fin 4, eta a κ τ * x κ * x τ := Finset.sum_comm
      _ = ∑ τ : Fin 4, ∑ κ : Fin 4, -(eta a τ κ * x τ * x κ) := by
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun κ _ => ?_
          rw [eta_antisymm a κ τ]; ring
      _ = -(∑ τ : Fin 4, ∑ κ : Fin 4, eta a τ κ * x τ * x κ) := by
          simp_rw [Finset.sum_neg_distrib]
  linarith

/-- **Lorenz (Landau) Gauge Condition for the BPST 1-Instanton:**
`∑_μ ∂_μ A_μ(x) = 0` everywhere on `ℝ⁴`. -/
theorem bpst_instanton_lorenz_gauge {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, partialDeriv3 μ (fun y => bpstPotential ρ y μ) x = 0 := by
  funext a
  simp only [Finset.sum_apply, partialDeriv3, Pi.zero_apply]
  have hp : ∀ μ : Fin 4,
      partialDeriv μ (fun y => bpstPotential ρ y μ a) x =
      (-4 * (∑ κ : Fin 4, eta a μ κ * x μ * x κ)) / (normSq4 x + ρ ^ 2) ^ 2 := by
    intro μ
    rw [(bpstPotential_hasPartialDerivAt hρ x μ μ a).partialDeriv, eta_diag a μ]
    have hmul : 4 * x μ * ∑ κ : Fin 4, eta a μ κ * x κ =
        4 * ∑ κ : Fin 4, eta a μ κ * x μ * x κ := by
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun κ _ => by ring
    rw [hmul]; ring
  simp_rw [hp, ← Finset.sum_div, ← Finset.mul_sum]
  rw [sum_eta_quad_zero a x]
  simp

/-- **BPST 1-Instanton Exact Curvature Theorem (1975, Eq. (12)):**
For any instanton scale `ρ ≠ 0` and every `x ∈ ℝ⁴`, the exact non-Abelian Yang–Mills curvature
`F_{μν} = ∂_μ A_ν - ∂_ν A_μ + A_μ × A_ν` of the BPST potential equals
`F_{μν}^a(x) = -4 ρ² η^a_{μν} / (‖x‖² + ρ²)²`. -/
theorem bpst_instanton_curvature {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    fieldStrength (bpstPotential ρ) x = bpstCurvature ρ x := by
  funext μ ν a
  set D : ℝ := normSq4 x + ρ ^ 2
  have h1 := (bpstPotential_hasPartialDerivAt hρ x μ ν a).partialDeriv
  have h2 := (bpstPotential_hasPartialDerivAt hρ x ν μ a).partialDeriv
  have hcross :
      cross3 (bpstPotential ρ x μ) (bpstPotential ρ x ν) a =
      (4 * x μ * (∑ κ : Fin 4, eta a ν κ * x κ) -
        4 * x ν * (∑ κ : Fin 4, eta a μ κ * x κ) +
        4 * normSq4 x * eta a μ ν) / D ^ 2 := by
    simp only [cross3, bpstPotential]
    have hpull :
        ∑ b : Fin 3, ∑ c : Fin 3,
            leviCivita3 a b c *
              (2 * (∑ κ : Fin 4, eta b μ κ * x κ) / D) *
              (2 * (∑ τ : Fin 4, eta c ν τ * x τ) / D) =
        (4 / D ^ 2) * ∑ κ : Fin 4, ∑ τ : Fin 4,
            (∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * eta b μ κ * eta c ν τ) *
              (x κ * x τ) := by
      calc
        ∑ b : Fin 3, ∑ c : Fin 3,
            leviCivita3 a b c *
              (2 * (∑ κ : Fin 4, eta b μ κ * x κ) / D) *
              (2 * (∑ τ : Fin 4, eta c ν τ * x τ) / D)
          = (4 / D ^ 2) * ∑ b : Fin 3, ∑ c : Fin 3, ∑ κ : Fin 4, ∑ τ : Fin 4,
              (leviCivita3 a b c * eta b μ κ * eta c ν τ) * (x κ * x τ) := by
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hexp :
                (∑ κ : Fin 4, eta b μ κ * x κ) * (∑ τ : Fin 4, eta c ν τ * x τ) =
                ∑ κ : Fin 4, ∑ τ : Fin 4, (eta b μ κ * eta c ν τ) * (x κ * x τ) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ _ => by ring
            have hrew :
                leviCivita3 a b c * (2 * (∑ κ : Fin 4, eta b μ κ * x κ) / D) *
                  (2 * (∑ τ : Fin 4, eta c ν τ * x τ) / D) =
                (4 / D ^ 2) * (leviCivita3 a b c *
                  ((∑ κ : Fin 4, eta b μ κ * x κ) * (∑ τ : Fin 4, eta c ν τ * x τ))) := by
              ring
            rw [hrew, hexp]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => by ring
        _ = (4 / D ^ 2) * ∑ κ : Fin 4, ∑ τ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
              (leviCivita3 a b c * eta b μ κ * eta c ν τ) * (x κ * x τ) := by
            congr 1
            exact sum_comm_2_2 (fun b c κ τ =>
              (leviCivita3 a b c * eta b μ κ * eta c ν τ) * (x κ * x τ))
        _ = (4 / D ^ 2) * ∑ κ : Fin 4, ∑ τ : Fin 4,
              (∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * eta b μ κ * eta c ν τ) *
                (x κ * x τ) := by
            congr 1
            refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
    rw [hpull]
    simp_rw [eta_cross_identity]
    have hsplit : ∀ κ τ : Fin 4,
        (kronecker4 μ ν * eta a κ τ - kronecker4 μ τ * eta a κ ν -
          kronecker4 κ ν * eta a μ τ + kronecker4 κ τ * eta a μ ν) * (x κ * x τ) =
        kronecker4 μ ν * (eta a κ τ * x κ * x τ) -
          kronecker4 μ τ * (eta a κ ν * x κ * x τ) -
          kronecker4 κ ν * (eta a μ τ * x κ * x τ) +
          kronecker4 κ τ * (eta a μ ν * x κ * x τ) := by
      intro κ τ; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ht1 : ∑ κ : Fin 4, ∑ τ : Fin 4, eta a κ τ * x κ * x τ = 0 := sum_eta_quad_zero a x
    have ht2 : ∑ κ : Fin 4, ∑ τ : Fin 4, kronecker4 μ τ * (eta a κ ν * x κ * x τ) =
        -(x μ * ∑ κ : Fin 4, eta a ν κ * x κ) := by
      simp only [kronecker4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [eta_antisymm a κ ν]; ring
    have ht3 : ∑ κ : Fin 4, kronecker4 κ ν * (∑ τ : Fin 4, eta a μ τ * x κ * x τ) =
        x ν * ∑ τ : Fin 4, eta a μ τ * x τ := by
      simp only [kronecker4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by ring
    have ht4 : ∑ κ : Fin 4, ∑ τ : Fin 4, kronecker4 κ τ * (eta a μ ν * x κ * x τ) =
        normSq4 x * eta a μ ν := by
      simp only [kronecker4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, normSq4]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun κ _ => by ring
    rw [ht1, mul_zero, ht2, ht3, ht4]
    ring
  simp only [fieldStrength, partialDeriv3, bpstCurvature, Pi.add_apply, Pi.sub_apply]
  rw [h1, h2, hcross, eta_antisymm a ν μ]
  change (2 * -eta a μ ν * D - 4 * x μ * ∑ κ : Fin 4, eta a ν κ * x κ) / D ^ 2 -
      (2 * eta a μ ν * D - 4 * x ν * ∑ κ : Fin 4, eta a μ κ * x κ) / D ^ 2 +
      (4 * x μ * ∑ κ : Fin 4, eta a ν κ * x κ - 4 * x ν * ∑ κ : Fin 4, eta a μ κ * x κ +
        4 * normSq4 x * eta a μ ν) / D ^ 2 =
      -4 * ρ ^ 2 * eta a μ ν / D ^ 2
  have hDdef : D = normSq4 x + ρ ^ 2 := rfl
  rw [hDdef]
  ring

/-- **BPST 1-Instanton Self-Duality:**
The curvature `F` of the BPST instanton satisfies `*F = F` at every point `x ∈ ℝ⁴`. -/
theorem bpst_instanton_selfDual {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    IsSelfDual (fieldStrength (bpstPotential ρ) x) := by
  rw [bpst_instanton_curvature hρ x]
  funext μ ν a
  simp only [hodgeDual, bpstCurvature]
  have hpull :
      (1 / 2 : ℝ) * ∑ ρ' : Fin 4, ∑ σ' : Fin 4,
          leviCivita4 μ ν ρ' σ' * (-4 * ρ ^ 2 * eta a ρ' σ' / (normSq4 x + ρ ^ 2) ^ 2) =
      (-4 * ρ ^ 2 / (normSq4 x + ρ ^ 2) ^ 2) *
        ((1 / 2 : ℝ) * ∑ ρ' : Fin 4, ∑ σ' : Fin 4, leviCivita4 μ ν ρ' σ' * eta a ρ' σ') := by
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ => by ring
  rw [hpull, eta_selfDual a μ ν]
  ring

/-- **BPST 1-Instanton Solves the Full Second-Order Nonlinear Yang–Mills Equations:**
`∑_μ D_μ F_{μν}(x) = 0` at every `x ∈ ℝ⁴` and `ν : Fin 4`. -/
theorem bpst_instanton_solves_yangMills {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) (ν : Fin 4) :
    ymFieldEqLHS (bpstPotential ρ) x ν = 0 := by
  funext a
  simp only [ymFieldEqLHS, covDeriv, partialDeriv3, Finset.sum_apply, Pi.add_apply, Pi.zero_apply]
  have hp : ∀ μ : Fin 4,
      partialDeriv μ (fun y => fieldStrength (bpstPotential ρ) y μ ν a) x =
      16 * ρ ^ 2 * eta a μ ν * x μ / (normSq4 x + ρ ^ 2) ^ 3 := by
    intro μ
    have hfun : (fun y => fieldStrength (bpstPotential ρ) y μ ν a) =
        (fun y => (-4 * ρ ^ 2 * eta a μ ν) * (1 / (normSq4 y + ρ ^ 2) ^ 2)) := by
      funext y
      rw [bpst_instanton_curvature hρ y]
      simp [bpstCurvature]; ring
    rw [hfun]
    have hd := (hasPartialDerivAt_inv_denom_sq hρ μ x).const_mul (-4 * ρ ^ 2 * eta a μ ν)
    rw [hd.partialDeriv]
    ring
  have hcr :
      ∑ μ : Fin 4, cross3 (bpstPotential ρ x μ) (fieldStrength (bpstPotential ρ) x μ ν) a =
      -16 * ρ ^ 2 * (∑ κ : Fin 4, eta a κ ν * x κ) / (normSq4 x + ρ ^ 2) ^ 3 := by
    simp_rw [bpst_instanton_curvature hρ x]
    simp only [cross3, bpstPotential, bpstCurvature]
    set D : ℝ := normSq4 x + ρ ^ 2
    calc
      ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita3 a b c * (2 * (∑ κ : Fin 4, eta b μ κ * x κ) / D) *
            (-4 * ρ ^ 2 * eta c μ ν / D ^ 2)
        = (-8 * ρ ^ 2 / D ^ 3) * ∑ κ : Fin 4,
            (∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
              leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ := by
          trans (∑ μ : Fin 4, (-8 * ρ ^ 2 / D ^ 3) * ∑ b : Fin 3, ∑ c : Fin 3, ∑ κ : Fin 4,
              (leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ)
          · refine Finset.sum_congr rfl fun μ _ => ?_
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hfac :
                leviCivita3 a b c * (2 * (∑ κ : Fin 4, eta b μ κ * x κ) / D) *
                  (-4 * ρ ^ 2 * eta c μ ν / D ^ 2) =
                (-8 * ρ ^ 2 / D ^ 3) * ∑ κ : Fin 4,
                  (leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ := by
              have hpull :
                  ∑ κ : Fin 4, (leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ =
                  (leviCivita3 a b c * eta c μ ν) * ∑ κ : Fin 4, eta b μ κ * x κ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun κ _ => by ring
              rw [hpull]; ring
            exact hfac
          · rw [← Finset.mul_sum]
            congr 1
            have hswap :
                (∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, ∑ κ : Fin 4,
                  (leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ) =
                ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
                  (leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ := by
              trans (∑ μ : Fin 4, ∑ κ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
                  (leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ)
              · refine Finset.sum_congr rfl fun μ _ => ?_
                trans (∑ b : Fin 3, ∑ κ : Fin 4, ∑ c : Fin 3,
                    (leviCivita3 a b c * eta b μ κ * eta c μ ν) * x κ)
                · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
                · exact Finset.sum_comm
              · exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
      _ = (-8 * ρ ^ 2 / D ^ 3) * ∑ κ : Fin 4, (2 * eta a κ ν) * x κ := by
          simp_rw [eta_contracted_cross]
      _ = -16 * ρ ^ 2 * (∑ κ : Fin 4, eta a κ ν * x κ) / D ^ 3 := by
          have h2 : ∑ κ : Fin 4, (2 * eta a κ ν) * x κ = 2 * ∑ κ : Fin 4, eta a κ ν * x κ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun κ _ => by ring
          rw [h2]; ring
  rw [Finset.sum_add_distrib]
  simp_rw [hp]
  rw [hcr]
  have hsum1 :
      ∑ μ : Fin 4, 16 * ρ ^ 2 * eta a μ ν * x μ / (normSq4 x + ρ ^ 2) ^ 3 =
      16 * ρ ^ 2 * (∑ μ : Fin 4, eta a μ ν * x μ) / (normSq4 x + ρ ^ 2) ^ 3 := by
    rw [← Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hsum1]; ring

/-- **Exact Action Density of the BPST 1-Instanton:**
`ymDensity (F(x)) = 48 ρ⁴ / (‖x‖² + ρ²)⁴`. -/
theorem bpst_instanton_ymDensity {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    ymDensity (fieldStrength (bpstPotential ρ) x) =
      48 * ρ ^ 4 / (normSq4 x + ρ ^ 2) ^ 4 := by
  rw [bpst_instanton_curvature hρ x]
  simp only [ymDensity, bpstCurvature, dot3]
  set D : ℝ := normSq4 x + ρ ^ 2
  have h1 :
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
          (-4 * ρ ^ 2 * eta a μ ν / D ^ 2) * (-4 * ρ ^ 2 * eta a μ ν / D ^ 2) =
      (16 * ρ ^ 4 / D ^ 4) * ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, eta a μ ν ^ 2 := by
    calc
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
          (-4 * ρ ^ 2 * eta a μ ν / D ^ 2) * (-4 * ρ ^ 2 * eta a μ ν / D ^ 2)
        = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3, (16 * ρ ^ 4 / D ^ 4) * eta a μ ν ^ 2 := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = (16 * ρ ^ 4 / D ^ 4) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3, eta a μ ν ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ = (16 * ρ ^ 4 / D ^ 4) * ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, eta a μ ν ^ 2 := by
          congr 1
          trans (∑ μ : Fin 4, ∑ a : Fin 3, ∑ ν : Fin 4, eta a μ ν ^ 2)
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          · exact Finset.sum_comm
  rw [h1, eta_sum_sq]
  ring

/-- **Exact Topological Density of the BPST 1-Instanton:**
`topDensity (F(x)) = 48 ρ⁴ / (‖x‖² + ρ²)⁴`. -/
theorem bpst_instanton_topDensity {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    topDensity (fieldStrength (bpstPotential ρ) x) =
      48 * ρ ^ 4 / (normSq4 x + ρ ^ 2) ^ 4 := by
  have h := (bpst_density_eq_topDensity_iff (fieldStrength_antisymm (bpstPotential ρ) x)).mpr
    (bpst_instanton_selfDual hρ x)
  rw [← h, bpst_instanton_ymDensity hρ x]

/-! #### Exact 4D Euclidean Integration of the BPST Instanton Profile -/

private lemma integral_Ioi_r_div_r2_add_pow {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∫ r : ℝ in Set.Ioi (0 : ℝ), r / (r ^ 2 + c) ^ n =
      1 / (2 * ((n : ℝ) - 1) * c ^ (n - 1)) := by
  set m : ℕ := n - 1
  have hm : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn : m + 1 = n := by omega
  have hm_cast : (m : ℝ) = (n : ℝ) - 1 := by
    have : (m : ℝ) + 1 = (n : ℝ) := by exact_mod_cast hmn
    linarith
  let g : ℝ → ℝ := fun r => -(1 / (2 * (m : ℝ) * (r ^ 2 + c) ^ m))
  have hderiv : ∀ r ∈ Set.Ici (0 : ℝ), HasDerivAt g (r / (r ^ 2 + c) ^ n) r := by
    intro r _
    have hbase : 0 < r ^ 2 + c := by positivity
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + c) (2 * r) r := by
      have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
        simpa using hasDerivAt_pow 2 r
      simpa using hsq.fun_add (hasDerivAt_const r c)
    have h2 : HasDerivAt (fun t : ℝ => (t ^ 2 + c) ^ m)
        ((m : ℝ) * (r ^ 2 + c) ^ (m - 1) * (2 * r)) r :=
      h1.fun_pow m
    have h3 : HasDerivAt (fun t : ℝ => 2 * (m : ℝ) * (t ^ 2 + c) ^ m)
        (2 * (m : ℝ) * ((m : ℝ) * (r ^ 2 + c) ^ (m - 1) * (2 * r))) r :=
      h2.const_mul (2 * (m : ℝ))
    have hden_ne : 2 * (m : ℝ) * (r ^ 2 + c) ^ m ≠ 0 := by positivity
    have h4 := ((hasDerivAt_const r (1 : ℝ)).fun_div h3 hden_ne).fun_neg
    have hval :
        -((0 * (2 * (m : ℝ) * (r ^ 2 + c) ^ m) -
            1 * (2 * (m : ℝ) * ((m : ℝ) * (r ^ 2 + c) ^ (m - 1) * (2 * r)))) /
          (2 * (m : ℝ) * (r ^ 2 + c) ^ m) ^ 2) =
        r / (r ^ 2 + c) ^ n := by
      have hpow2 : ((r ^ 2 + c) ^ m) ^ 2 = (r ^ 2 + c) ^ (m - 1) * (r ^ 2 + c) ^ (m + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      have hmne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hne : r ^ 2 + c ≠ 0 := hbase.ne'
      rw [← hmn]
      field_simp [hmne, hne]
      rw [hpow2]
      ring
    rwa [hval] at h4
  have hnonneg : ∀ r ∈ Set.Ioi (0 : ℝ), 0 ≤ r / (r ^ 2 + c) ^ n := fun r hr => by
    have : 0 < r := hr
    positivity
  have htendsto : Tendsto g atTop (𝓝 0) := by
    have hlim_sq : Tendsto (fun r : ℝ => r ^ 2 + c) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).atTop_add tendsto_const_nhds
    have hlim_pow : Tendsto (fun r : ℝ => (r ^ 2 + c) ^ m) atTop atTop :=
      (tendsto_pow_atTop (by omega : m ≠ 0)).comp hlim_sq
    have hlim_den : Tendsto (fun r : ℝ => 2 * (m : ℝ) * (r ^ 2 + c) ^ m) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (by positivity) hlim_pow
    have hlim_inv : Tendsto (fun r : ℝ => (2 * (m : ℝ) * (r ^ 2 + c) ^ m)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hlim_den
    have hlim_div : Tendsto (fun r : ℝ => 1 / (2 * (m : ℝ) * (r ^ 2 + c) ^ m)) atTop (𝓝 0) := by
      simpa [one_div] using hlim_inv
    simpa [g] using hlim_div.neg
  have hint := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg htendsto
  rw [hint]
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_add, sub_neg_eq_add, hm_cast]

private lemma integral_R2_inv_sq_add_pow {n : ℕ} (hn : 2 ≤ n) {c : ℝ} (hc : 0 < c) :
    ∫ p : ℝ × ℝ, 1 / (p.1 ^ 2 + p.2 ^ 2 + c) ^ n =
      Real.pi / (((n : ℝ) - 1) * c ^ (n - 1)) := by
  rw [← integral_comp_polarCoord_symm (fun p : ℝ × ℝ => 1 / (p.1 ^ 2 + p.2 ^ 2 + c) ^ n)]
  rw [polarCoord_target]
  have hrew : ∀ p : ℝ × ℝ,
      p.1 • (1 / ((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 + c) ^ n) =
      (p.1 / (p.1 ^ 2 + c) ^ n) * (1 : ℝ) := by
    intro p
    simp only [polarCoord_symm_apply, smul_eq_mul, mul_one]
    have htrig : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      calc
        (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2
          = p.1 ^ 2 * (Real.cos p.2 ^ 2 + Real.sin p.2 ^ 2) := by ring
        _ = p.1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    rw [htrig]; ring
  simp_rw [hrew]
  have hprod :
      ∫ p : ℝ × ℝ in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi,
          (p.1 / (p.1 ^ 2 + c) ^ n) * (1 : ℝ) =
      (∫ r : ℝ in Set.Ioi (0 : ℝ), r / (r ^ 2 + c) ^ n) *
        (∫ _θ : ℝ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ)) :=
    setIntegral_prod_mul (fun r : ℝ => r / (r ^ 2 + c) ^ n) (fun _ : ℝ => (1 : ℝ))
      (Set.Ioi 0) (Set.Ioo (-Real.pi) Real.pi)
  rw [hprod, integral_Ioi_r_div_r2_add_pow hn hc]
  have hθ : ∫ _θ : ℝ in Set.Ioo (-Real.pi) Real.pi, (1 : ℝ) = 2 * Real.pi := by
    simp only [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Ioo_of_le
      (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    ring
  rw [hθ]
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcne : c ^ (n - 1) ≠ 0 := pow_ne_zero _ hc.ne'
  field_simp [hn1, hcne]

private lemma integrable_inv_sq_add {a : ℝ} (ha : 0 < a) :
    Integrable (fun t : ℝ => 1 / (t ^ 2 + a)) := by
  have hsqrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  let F : ℝ → ℝ := fun t => Real.arctan (t / Real.sqrt a) / Real.sqrt a
  have hderiv : ∀ t : ℝ, HasDerivAt F (1 / (t ^ 2 + a)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s / Real.sqrt a) (1 / Real.sqrt a) t :=
      (hasDerivAt_id' t).div_const (Real.sqrt a)
    have h2 : HasDerivAt (fun s : ℝ => Real.arctan (s / Real.sqrt a))
        ((1 + (t / Real.sqrt a) ^ 2)⁻¹ * (1 / Real.sqrt a)) t := by
      simpa [Function.comp_def] using (Real.hasDerivAt_arctan (t / Real.sqrt a)).comp t h1
    have h3 := h2.div_const (Real.sqrt a)
    have hval : ((1 + (t / Real.sqrt a) ^ 2)⁻¹ * (1 / Real.sqrt a)) / Real.sqrt a =
        1 / (t ^ 2 + a) := by
      have hsq : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      have hne : Real.sqrt a ≠ 0 := hsqrt.ne'
      have hden : t ^ 2 + a ≠ 0 := by positivity
      have hden2 : 1 + (t / Real.sqrt a) ^ 2 ≠ 0 := by positivity
      field_simp [hne, hden, hden2]
      nlinarith [hsq]
    rwa [hval] at h3
  have hpos : ∀ t : ℝ, 0 ≤ 1 / (t ^ 2 + a) := fun t => by positivity
  have htop : Tendsto F atTop (𝓝 ((Real.pi / 2) / Real.sqrt a)) := by
    have h1 : Tendsto (fun t : ℝ => t / Real.sqrt a) atTop atTop :=
      Filter.Tendsto.atTop_div_const hsqrt tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.arctan (t / Real.sqrt a)) atTop (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h1
    exact h2.div_const (Real.sqrt a)
  have hbot : Tendsto F atBot (𝓝 (-(Real.pi / 2) / Real.sqrt a)) := by
    have h1 : Tendsto (fun t : ℝ => t / Real.sqrt a) atBot atBot :=
      Filter.Tendsto.atBot_div_const hsqrt tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.arctan (t / Real.sqrt a)) atBot (𝓝 (-(Real.pi / 2))) :=
      (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h1
    exact h2.div_const (Real.sqrt a)
  have hi1 : IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + a)) (Set.Ioi 0) :=
    integrableOn_Ioi_deriv_of_nonneg (hderiv 0).continuousAt.continuousWithinAt
      (fun t _ => hderiv t) (fun t _ => hpos t) htop
  have hi2 : IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + a)) (Set.Iic 0) := by
    have hderiv_neg : ∀ t : ℝ, HasDerivAt (fun s => -F (-s)) (1 / (t ^ 2 + a)) t := by
      intro t
      have hc : HasDerivAt (fun s => F (-s)) (1 / ((-t) ^ 2 + a) * -1) t := by
        simpa [Function.comp_def] using (hderiv (-t)).comp t (hasDerivAt_neg t)
      have hn : HasDerivAt (fun s => -F (-s)) (-(1 / ((-t) ^ 2 + a) * -1)) t := hc.fun_neg
      have hval : -(1 / ((-t) ^ 2 + a) * -1) = 1 / (t ^ 2 + a) := by ring
      rwa [hval] at hn
    have htop_neg : Tendsto (fun s : ℝ => -F (-s)) atTop (𝓝 (-(-(Real.pi / 2) / Real.sqrt a))) :=
      (hbot.comp tendsto_neg_atTop_atBot).neg
    have hi_pos := integrableOn_Ioi_deriv_of_nonneg (hderiv_neg 0).continuousAt.continuousWithinAt
      (fun t _ => hderiv_neg t) (fun t _ => hpos t) htop_neg
    have hi_ici : IntegrableOn (fun t : ℝ => 1 / (t ^ 2 + a)) (Set.Ici 0) := by
      rwa [integrableOn_Ici_iff_integrableOn_Ioi]
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Set.Ici 0)
      (f := fun t : ℝ => 1 / (t ^ 2 + a))
    have hpre : (fun x : ℝ => -x) ⁻¹' Set.Ici 0 = Set.Iic 0 := by
      ext x; simp
    rw [hpre] at hcomp
    have hfun : (fun t : ℝ => 1 / ((-t) ^ 2 + a)) = (fun t : ℝ => 1 / (t ^ 2 + a)) := by
      funext t; ring_nf
    exact hfun ▸ hcomp.mpr hi_ici
  have hunion := hi2.union hi1
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at hunion

/-- Measure-preserving equivalence `ℝ⁴ = (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ)`. -/
private noncomputable def fin4EquivProd : (Fin 4 → ℝ) ≃ᵐ (ℝ × ℝ) × (ℝ × ℝ) :=
  ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 0).trans
    ((MeasurableEquiv.refl ℝ).prodCongr
      ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 0).trans
        ((MeasurableEquiv.refl ℝ).prodCongr
          ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 2 => ℝ) 0).trans
            ((MeasurableEquiv.refl ℝ).prodCongr
              (MeasurableEquiv.funUnique (Fin 1) ℝ))))))).trans
    (MeasurableEquiv.prodAssoc.symm)

private lemma volume_preserving_prodAssoc_symm :
    MeasurePreserving
      (MeasurableEquiv.prodAssoc (α := ℝ) (β := ℝ) (γ := ℝ × ℝ)).symm volume volume := by
  have h := (MeasureTheory.measurePreserving_prodAssoc
    (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure (ℝ × ℝ))).symm
  simpa [Measure.volume_eq_prod] using h

private lemma volume_preserving_prodCongr {α₁ α₂ β₁ β₂ : Type*}
    [MeasureSpace α₁] [MeasureSpace α₂] [MeasureSpace β₁] [MeasureSpace β₂]
    [SFinite (volume : Measure α₁)] [SFinite (volume : Measure α₂)]
    [SFinite (volume : Measure β₁)] [SFinite (volume : Measure β₂)]
    {e₁ : α₁ ≃ᵐ α₂} {e₂ : β₁ ≃ᵐ β₂}
    (h₁ : MeasurePreserving e₁ volume volume) (h₂ : MeasurePreserving e₂ volume volume) :
    MeasurePreserving (e₁.prodCongr e₂) volume volume := by
  have hp := h₁.prod h₂
  rw [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at hp
  exact hp

private lemma volume_preserving_trans {α β γ : Type*}
    [MeasureSpace α] [MeasureSpace β] [MeasureSpace γ]
    {e₁ : α ≃ᵐ β} {e₂ : β ≃ᵐ γ}
    (h₁ : MeasurePreserving e₁ volume volume) (h₂ : MeasurePreserving e₂ volume volume) :
    MeasurePreserving (e₁.trans e₂) volume volume :=
  h₂.comp h₁

private lemma volume_preserving_fin4EquivProd :
    MeasurePreserving fin4EquivProd volume volume := by
  unfold fin4EquivProd
  have h1 := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have h3 := volume_preserving_piFinSuccAbove (fun _ : Fin 2 => ℝ) 0
  have h4 := volume_preserving_funUnique (Fin 1) ℝ
  have h34 := volume_preserving_prodCongr (e₁ := MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id (volume : Measure ℝ)) h4
  have h234 := volume_preserving_prodCongr (e₁ := MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id (volume : Measure ℝ)) (volume_preserving_trans h3 h34)
  have hmid := volume_preserving_prodCongr (e₁ := MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id (volume : Measure ℝ)) (volume_preserving_trans h2 h234)
  exact volume_preserving_trans (volume_preserving_trans h1 hmid) volume_preserving_prodAssoc_symm

private lemma fin4EquivProd_apply (x : Fin 4 → ℝ) :
    fin4EquivProd x = ((x 0, x 1), (x 2, x 3)) := by
  rfl

private lemma fin4EquivProd_normSq (x : Fin 4 → ℝ) :
    (fin4EquivProd x).1.1 ^ 2 + (fin4EquivProd x).1.2 ^ 2 +
      (fin4EquivProd x).2.1 ^ 2 + (fin4EquivProd x).2.2 ^ 2 = normSq4 x := by
  rw [fin4EquivProd_apply]
  simp [normSq4, Fin.sum_univ_four]

private lemma integrable_R4_prod_profile {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      1 / (z.1.1 ^ 2 + z.1.2 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 + a) ^ 4) := by
  have hg : Integrable (fun t : ℝ => 1 / (t ^ 2 + a / 4)) :=
    integrable_inv_sq_add (by linarith)
  have hg2 : Integrable (fun p : ℝ × ℝ =>
      (1 / (p.1 ^ 2 + a / 4)) * (1 / (p.2 ^ 2 + a / 4))) :=
    hg.mul_prod hg
  have hg4 : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      ((1 / (z.1.1 ^ 2 + a / 4)) * (1 / (z.1.2 ^ 2 + a / 4))) *
        ((1 / (z.2.1 ^ 2 + a / 4)) * (1 / (z.2.2 ^ 2 + a / 4)))) :=
    hg2.mul_prod hg2
  have hdom : Integrable (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      (1 / 256 : ℝ) * (((1 / (z.1.1 ^ 2 + a / 4)) * (1 / (z.1.2 ^ 2 + a / 4))) *
        ((1 / (z.2.1 ^ 2 + a / 4)) * (1 / (z.2.2 ^ 2 + a / 4))))) :=
    hg4.const_mul (1 / 256)
  have hcont : Continuous (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
      1 / (z.1.1 ^ 2 + z.1.2 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 + a) ^ 4) := by
    apply Continuous.div continuous_const
    · fun_prop
    · intro z; positivity
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  set u0 : ℝ := z.1.1 ^ 2 + a / 4
  set u1 : ℝ := z.1.2 ^ 2 + a / 4
  set u2 : ℝ := z.2.1 ^ 2 + a / 4
  set u3 : ℝ := z.2.2 ^ 2 + a / 4
  have hu0 : 0 < u0 := by positivity
  have hu1 : 0 < u1 := by positivity
  have hu2 : 0 < u2 := by positivity
  have hu3 : 0 < u3 := by positivity
  have hsum_eq : z.1.1 ^ 2 + z.1.2 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 + a = u0 + u1 + u2 + u3 := by
    simp only [u0, u1, u2, u3]; ring
  rw [hsum_eq, Real.norm_of_nonneg (by positivity)]
  have hamgm : 256 * (u0 * u1 * u2 * u3) ≤ (u0 + u1 + u2 + u3) ^ 4 := by
    have h01 : 4 * (u0 * u1) ≤ (u0 + u1) ^ 2 := by nlinarith [sq_nonneg (u0 - u1)]
    have h23 : 4 * (u2 * u3) ≤ (u2 + u3) ^ 2 := by nlinarith [sq_nonneg (u2 - u3)]
    have h0123 : 4 * ((u0 + u1) * (u2 + u3)) ≤ ((u0 + u1) + (u2 + u3)) ^ 2 := by
      nlinarith [sq_nonneg ((u0 + u1) - (u2 + u3))]
    have hmul : 16 * (u0 * u1 * u2 * u3) ≤ (u0 + u1) ^ 2 * (u2 + u3) ^ 2 := by
      have := mul_le_mul h01 h23 (by positivity) (by positivity)
      linarith
    have hsq : 16 * ((u0 + u1) * (u2 + u3)) ^ 2 ≤ ((u0 + u1) + (u2 + u3)) ^ 4 := by
      have hpos1 : 0 ≤ 4 * ((u0 + u1) * (u2 + u3)) := by positivity
      have := mul_self_le_mul_self hpos1 h0123
      nlinarith
    nlinarith
  have hprod_pos : 0 < 256 * (u0 * u1 * u2 * u3) := by positivity
  have hdiv := one_div_le_one_div_of_le hprod_pos hamgm
  calc
    1 / (u0 + u1 + u2 + u3) ^ 4 ≤ 1 / (256 * (u0 * u1 * u2 * u3)) := hdiv
    _ = (1 / 256) * (((1 / u0) * (1 / u1)) * ((1 / u2) * (1 / u3))) := by field_simp

/-- **Exact 4D Euclidean Integral of the BPST Profile:**
For any `a > 0`, `∫_{ℝ⁴} 1 / (‖x‖² + a)⁴ dx = π² / (6 a²)`. -/
theorem integral_bpst_profile {a : ℝ} (ha : 0 < a) :
    ∫ x : Fin 4 → ℝ, 1 / (normSq4 x + a) ^ 4 = Real.pi ^ 2 / (6 * a ^ 2) := by
  let F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun z =>
    1 / (z.1.1 ^ 2 + z.1.2 ^ 2 + z.2.1 ^ 2 + z.2.2 ^ 2 + a) ^ 4
  have hcomp : (fun x : Fin 4 → ℝ => 1 / (normSq4 x + a) ^ 4) = fun x => F (fin4EquivProd x) := by
    funext x
    simp only [F, fin4EquivProd_normSq]
  rw [hcomp, volume_preserving_fin4EquivProd.integral_comp' F]
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod F (integrable_R4_prod_profile ha)]
  have hinner : ∀ p : ℝ × ℝ,
      ∫ q : ℝ × ℝ, F (p, q) = (Real.pi / 3) * (1 / (p.1 ^ 2 + p.2 ^ 2 + a) ^ 3) := by
    intro p
    have hc : 0 < p.1 ^ 2 + p.2 ^ 2 + a := by positivity
    have heq : (fun q : ℝ × ℝ => F (p, q)) =
        fun q : ℝ × ℝ => 1 / (q.1 ^ 2 + q.2 ^ 2 + (p.1 ^ 2 + p.2 ^ 2 + a)) ^ 4 := by
      funext q; simp only [F]; ring_nf
    rw [heq, integral_R2_inv_sq_add_pow (n := 4) (by norm_num) hc]
    have h41 : ((4 : ℕ) : ℝ) - 1 = 3 := by norm_num
    rw [h41]
    change Real.pi / (3 * (p.1 ^ 2 + p.2 ^ 2 + a) ^ 3) =
      Real.pi / 3 * (1 / (p.1 ^ 2 + p.2 ^ 2 + a) ^ 3)
    have hne : (p.1 ^ 2 + p.2 ^ 2 + a) ^ 3 ≠ 0 := by positivity
    field_simp [hne]
  simp_rw [hinner, integral_const_mul]
  rw [integral_R2_inv_sq_add_pow (n := 3) (by norm_num) ha]
  have h31 : ((3 : ℕ) : ℝ) - 1 = 2 := by norm_num
  rw [h31]
  change Real.pi / 3 * (Real.pi / (2 * a ^ 2)) = Real.pi ^ 2 / (6 * a ^ 2)
  have hne : a ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

/-- The BPST 1-instanton action density is Lebesgue integrable on `ℝ⁴`. -/
theorem bpst_instanton_integrable {ρ : ℝ} (hρ : ρ ≠ 0) :
    Integrable (fun x : Fin 4 → ℝ => ymDensity (fieldStrength (bpstPotential ρ) x)) := by
  simp_rw [bpst_instanton_ymDensity hρ]
  have hF := integrable_R4_prod_profile (a := ρ ^ 2) (sq_pos_of_ne_zero hρ)
  have h1 : Integrable (fun x : Fin 4 → ℝ => 1 / (normSq4 x + ρ ^ 2) ^ 4) := by
    have hcomp := (volume_preserving_fin4EquivProd.integrable_comp_emb
      fin4EquivProd.measurableEmbedding).mpr hF
    convert hcomp using 1
    funext x
    simp [fin4EquivProd_normSq]
  have h2 := h1.const_mul (48 * ρ ^ 4)
  convert h2 using 1
  funext x
  ring

/-- **Exact Yang–Mills Action of the BPST 1-Instanton (1975, Eq. (14)):**
For every instanton scale `ρ ≠ 0`, `S_YM = 8 π²` (strictly independent of `ρ`). -/
theorem bpst_instanton_action {ρ : ℝ} (hρ : ρ ≠ 0) :
    ymAction (fieldStrength (bpstPotential ρ)) = 8 * Real.pi ^ 2 := by
  simp only [ymAction]
  simp_rw [bpst_instanton_ymDensity hρ]
  have hmul : (fun x : Fin 4 → ℝ => 48 * ρ ^ 4 / (normSq4 x + ρ ^ 2) ^ 4) =
      fun x => (48 * ρ ^ 4) * (1 / (normSq4 x + ρ ^ 2) ^ 4) := by
    funext x; ring
  rw [hmul, integral_const_mul, integral_bpst_profile (sq_pos_of_ne_zero hρ)]
  have hρ4 : ρ ^ 4 ≠ 0 := pow_ne_zero 4 hρ
  field_simp [hρ4]
  ring

/-- **Exact Unit Topological Charge of the BPST 1-Instanton (1975):**
For every instanton scale `ρ ≠ 0`, the Pontryagin number is **literally `Q = 1`**. -/
theorem bpst_instanton_topologicalCharge {ρ : ℝ} (hρ : ρ ≠ 0) :
    topologicalCharge (fieldStrength (bpstPotential ρ)) = 1 := by
  have hsd := bpst_action_eq_of_selfDual
    (fun x => fieldStrength_antisymm (bpstPotential ρ) x)
    (fun x => bpst_instanton_selfDual hρ x)
  have hact := bpst_instanton_action hρ
  have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : 8 * Real.pi ^ 2 * topologicalCharge (fieldStrength (bpstPotential ρ)) =
      8 * Real.pi ^ 2 := by
    linarith [hsd.1, hact]
  exact mul_left_cancel₀ hpi (by simpa using h1)

/-- The BPST 1-instanton exactly saturates the Bogomolny bound `S_YM = 8 π² |Q|`. -/
theorem bpst_instanton_saturates_bogomolny {ρ : ℝ} (hρ : ρ ≠ 0) :
    ymAction (fieldStrength (bpstPotential ρ)) =
      8 * Real.pi ^ 2 * |topologicalCharge (fieldStrength (bpstPotential ρ))| := by
  rw [bpst_instanton_action hρ, bpst_instanton_topologicalCharge hρ]
  norm_num

/-! #### 5-Parameter BPST Moduli Space `(x₀, ρ) ∈ ℝ⁴ × ℝ_{>0}` (Translation & Scale Invariance) -/

/-- BPST 1-instanton potential centered at an arbitrary point `x₀ ∈ ℝ⁴` with scale `ρ`. -/
noncomputable def bpstPotentialAt (ρ : ℝ) (x₀ : Fin 4 → ℝ) (x : Fin 4 → ℝ) :
    Fin 4 → (Fin 3 → ℝ) :=
  bpstPotential ρ (x - x₀)

private lemma partialDeriv_sub_right (μ : Fin 4) (f : (Fin 4 → ℝ) → ℝ) (x₀ x : Fin 4 → ℝ) :
    partialDeriv μ (fun y => f (y - x₀)) x = partialDeriv μ f (x - x₀) := by
  simp only [partialDeriv]
  have hfun : (fun t : ℝ => f (Function.update x μ t - x₀)) =
      fun t : ℝ => f (Function.update (x - x₀) μ (t - x₀ μ)) := by
    funext t
    congr 1
    funext ν
    by_cases h : ν = μ
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [hfun]
  have hcomp := deriv_comp_sub_const (f := fun s : ℝ => f (Function.update (x - x₀) μ s)) (x₀ μ)
  simpa [Pi.sub_apply] using hcomp (x μ)

/-- Curvature of the translated BPST 1-instanton centered at `x₀ ∈ ℝ⁴`. -/
theorem bpst_instanton_at_curvature {ρ : ℝ} (hρ : ρ ≠ 0) (x₀ x : Fin 4 → ℝ) :
    fieldStrength (bpstPotentialAt ρ x₀) x = bpstCurvature ρ (x - x₀) := by
  have hshift : fieldStrength (bpstPotentialAt ρ x₀) x =
      fieldStrength (bpstPotential ρ) (x - x₀) := by
    funext μ ν a
    simp only [fieldStrength, bpstPotentialAt, partialDeriv3, Pi.add_apply, Pi.sub_apply]
    rw [partialDeriv_sub_right μ (fun y => bpstPotential ρ y ν a) x₀ x,
      partialDeriv_sub_right ν (fun y => bpstPotential ρ y μ a) x₀ x]
  rw [hshift, bpst_instanton_curvature hρ (x - x₀)]

/-- **Translation & Scale Invariance of the BPST 1-Instanton Action:**
`S_YM = 8 π²` for every center `x₀ ∈ ℝ⁴` and every scale `ρ ≠ 0`. -/
theorem bpst_instanton_at_action {ρ : ℝ} (hρ : ρ ≠ 0) (x₀ : Fin 4 → ℝ) :
    ymAction (fieldStrength (bpstPotentialAt ρ x₀)) = 8 * Real.pi ^ 2 := by
  simp only [ymAction]
  have hrew : (fun x : Fin 4 → ℝ => ymDensity (fieldStrength (bpstPotentialAt ρ x₀) x)) =
      fun x => ymDensity (fieldStrength (bpstPotential ρ) (x - x₀)) := by
    funext x
    rw [bpst_instanton_at_curvature hρ x₀ x, bpst_instanton_curvature hρ (x - x₀)]
  rw [hrew, integral_sub_right_eq_self (fun x => ymDensity (fieldStrength (bpstPotential ρ) x)) x₀]
  exact bpst_instanton_action hρ

/-- **Translation & Scale Invariance of the BPST 1-Instanton Topological Charge:**
`Q = 1` for every center `x₀ ∈ ℝ⁴` and every scale `ρ ≠ 0`. -/
theorem bpst_instanton_at_topologicalCharge {ρ : ℝ} (hρ : ρ ≠ 0) (x₀ : Fin 4 → ℝ) :
    topologicalCharge (fieldStrength (bpstPotentialAt ρ x₀)) = 1 := by
  simp only [topologicalCharge]
  have hrew : (fun x : Fin 4 → ℝ => topDensity (fieldStrength (bpstPotentialAt ρ x₀) x)) =
      fun x => topDensity (fieldStrength (bpstPotential ρ) (x - x₀)) := by
    funext x
    rw [bpst_instanton_at_curvature hρ x₀ x, bpst_instanton_curvature hρ (x - x₀)]
  rw [hrew, integral_sub_right_eq_self (fun x => topDensity (fieldStrength (bpstPotential ρ) x)) x₀]
  exact bpst_instanton_topologicalCharge hρ

/-! ### Part 5: Companion BPST 1-Anti-Instanton (`η̄`, `*F = -F`, `S_YM = 8 π²`, `Q = -1`) -/

/-- **BPST 1-Anti-Instanton Gauge Potential** of scale `ρ` (using the anti-self-dual 't Hooft
symbol `η̄^a_{μν}`): `Ā_μ^a(x) = 2 (∑_ν η̄^a_{μν} x_ν) / (‖x‖² + ρ²)`. -/
noncomputable def bpstAntiPotential (ρ : ℝ) (x : Fin 4 → ℝ) (μ : Fin 4) (a : Fin 3) : ℝ :=
  2 * (∑ ν : Fin 4, etaBar a μ ν * x ν) / (normSq4 x + ρ ^ 2)

/-- Closed-form **BPST 1-Anti-Instanton Field Strength**:
`F̄_{μν}^a(x) = -4 ρ² η̄^a_{μν} / (‖x‖² + ρ²)²`. -/
noncomputable def bpstAntiCurvature (ρ : ℝ) (x : Fin 4 → ℝ) : FieldStrength :=
  fun μ ν a => -4 * ρ ^ 2 * etaBar a μ ν / (normSq4 x + ρ ^ 2) ^ 2

theorem bpstAntiPotential_hasPartialDerivAt {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ)
    (μ ν : Fin 4) (a : Fin 3) :
    HasPartialDerivAt μ (fun y => bpstAntiPotential ρ y ν a)
      ((2 * etaBar a ν μ * (normSq4 x + ρ ^ 2) -
        4 * x μ * (∑ κ : Fin 4, etaBar a ν κ * x κ)) / (normSq4 x + ρ ^ 2) ^ 2) x := by
  have hnum : HasPartialDerivAt μ (fun y => 2 * ∑ κ : Fin 4, etaBar a ν κ * y κ)
      (2 * etaBar a ν μ) x := by
    have hsum : HasPartialDerivAt μ (fun y => ∑ κ : Fin 4, etaBar a ν κ * y κ)
        (∑ κ : Fin 4, etaBar a ν κ * kronecker4 κ μ) x :=
      HasPartialDerivAt.sum fun κ _ => (hasPartialDerivAt_coord μ κ x).const_mul (etaBar a ν κ)
    have h2 := hsum.const_mul 2
    have hval : 2 * ∑ κ : Fin 4, etaBar a ν κ * kronecker4 κ μ = 2 * etaBar a ν μ := by
      simp [kronecker4]
    rwa [hval] at h2
  have hden : HasPartialDerivAt μ (fun y => normSq4 y + ρ ^ 2) (2 * x μ) x := by
    simpa using (hasPartialDerivAt_normSq4 μ x).add (HasPartialDerivAt.const μ (ρ ^ 2) x)
  have hpos : normSq4 x + ρ ^ 2 ≠ 0 := (normSq4_add_sq_pos x hρ).ne'
  have hdiv := hnum.div hden hpos
  have hval :
      (2 * etaBar a ν μ * (normSq4 x + ρ ^ 2) -
        2 * (∑ κ : Fin 4, etaBar a ν κ * x κ) * (2 * x μ)) / (normSq4 x + ρ ^ 2) ^ 2 =
      (2 * etaBar a ν μ * (normSq4 x + ρ ^ 2) -
        4 * x μ * (∑ κ : Fin 4, etaBar a ν κ * x κ)) / (normSq4 x + ρ ^ 2) ^ 2 := by
    ring
  rwa [hval] at hdiv

private lemma sum_etaBar_quad_zero (a : Fin 3) (x : Fin 4 → ℝ) :
    ∑ κ : Fin 4, ∑ τ : Fin 4, etaBar a κ τ * x κ * x τ = 0 := by
  have hneg :
      ∑ κ : Fin 4, ∑ τ : Fin 4, etaBar a κ τ * x κ * x τ =
      -(∑ κ : Fin 4, ∑ τ : Fin 4, etaBar a κ τ * x κ * x τ) := by
    calc
      ∑ κ : Fin 4, ∑ τ : Fin 4, etaBar a κ τ * x κ * x τ
        = ∑ τ : Fin 4, ∑ κ : Fin 4, etaBar a κ τ * x κ * x τ := Finset.sum_comm
      _ = ∑ τ : Fin 4, ∑ κ : Fin 4, -(etaBar a τ κ * x τ * x κ) := by
          refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun κ _ => ?_
          rw [etaBar_antisymm a κ τ]; ring
      _ = -(∑ τ : Fin 4, ∑ κ : Fin 4, etaBar a τ κ * x τ * x κ) := by
          simp_rw [Finset.sum_neg_distrib]
  linarith

/-- Lorenz gauge condition `∑_μ ∂_μ Ā_μ = 0` for the BPST 1-anti-instanton. -/
theorem bpst_antiInstanton_lorenz_gauge {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    ∑ μ : Fin 4, partialDeriv3 μ (fun y => bpstAntiPotential ρ y μ) x = 0 := by
  funext a
  simp only [Finset.sum_apply, partialDeriv3, Pi.zero_apply]
  have hp : ∀ μ : Fin 4,
      partialDeriv μ (fun y => bpstAntiPotential ρ y μ a) x =
      (-4 * (∑ κ : Fin 4, etaBar a μ κ * x μ * x κ)) / (normSq4 x + ρ ^ 2) ^ 2 := by
    intro μ
    rw [(bpstAntiPotential_hasPartialDerivAt hρ x μ μ a).partialDeriv, etaBar_diag a μ]
    have hmul : 4 * x μ * ∑ κ : Fin 4, etaBar a μ κ * x κ =
        4 * ∑ κ : Fin 4, etaBar a μ κ * x μ * x κ := by
      rw [mul_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun κ _ => by ring
    rw [hmul]; ring
  simp_rw [hp, ← Finset.sum_div, ← Finset.mul_sum]
  rw [sum_etaBar_quad_zero a x]
  simp

/-- **BPST 1-Anti-Instanton Exact Curvature:**
`fieldStrength (bpstAntiPotential ρ) x = -4 ρ² η̄^a_{μν} / (‖x‖² + ρ²)²`. -/
theorem bpst_antiInstanton_curvature {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    fieldStrength (bpstAntiPotential ρ) x = bpstAntiCurvature ρ x := by
  funext μ ν a
  set D : ℝ := normSq4 x + ρ ^ 2
  have h1 := (bpstAntiPotential_hasPartialDerivAt hρ x μ ν a).partialDeriv
  have h2 := (bpstAntiPotential_hasPartialDerivAt hρ x ν μ a).partialDeriv
  have hcross :
      cross3 (bpstAntiPotential ρ x μ) (bpstAntiPotential ρ x ν) a =
      (4 * x μ * (∑ κ : Fin 4, etaBar a ν κ * x κ) -
        4 * x ν * (∑ κ : Fin 4, etaBar a μ κ * x κ) +
        4 * normSq4 x * etaBar a μ ν) / D ^ 2 := by
    simp only [cross3, bpstAntiPotential]
    have hpull :
        ∑ b : Fin 3, ∑ c : Fin 3,
            leviCivita3 a b c *
              (2 * (∑ κ : Fin 4, etaBar b μ κ * x κ) / D) *
              (2 * (∑ τ : Fin 4, etaBar c ν τ * x τ) / D) =
        (4 / D ^ 2) * ∑ κ : Fin 4, ∑ τ : Fin 4,
            (∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * etaBar b μ κ * etaBar c ν τ) *
              (x κ * x τ) := by
      calc
        ∑ b : Fin 3, ∑ c : Fin 3,
            leviCivita3 a b c *
              (2 * (∑ κ : Fin 4, etaBar b μ κ * x κ) / D) *
              (2 * (∑ τ : Fin 4, etaBar c ν τ * x τ) / D)
          = (4 / D ^ 2) * ∑ b : Fin 3, ∑ c : Fin 3, ∑ κ : Fin 4, ∑ τ : Fin 4,
              (leviCivita3 a b c * etaBar b μ κ * etaBar c ν τ) * (x κ * x τ) := by
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hexp :
                (∑ κ : Fin 4, etaBar b μ κ * x κ) * (∑ τ : Fin 4, etaBar c ν τ * x τ) =
                ∑ κ : Fin 4, ∑ τ : Fin 4, (etaBar b μ κ * etaBar c ν τ) * (x κ * x τ) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun κ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun τ _ => by ring
            have hrew :
                leviCivita3 a b c * (2 * (∑ κ : Fin 4, etaBar b μ κ * x κ) / D) *
                  (2 * (∑ τ : Fin 4, etaBar c ν τ * x τ) / D) =
                (4 / D ^ 2) * (leviCivita3 a b c *
                  ((∑ κ : Fin 4, etaBar b μ κ * x κ) * (∑ τ : Fin 4, etaBar c ν τ * x τ))) := by
              ring
            rw [hrew, hexp]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => by ring
        _ = (4 / D ^ 2) * ∑ κ : Fin 4, ∑ τ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
              (leviCivita3 a b c * etaBar b μ κ * etaBar c ν τ) * (x κ * x τ) := by
            congr 1
            exact sum_comm_2_2 (fun b c κ τ =>
              (leviCivita3 a b c * etaBar b μ κ * etaBar c ν τ) * (x κ * x τ))
        _ = (4 / D ^ 2) * ∑ κ : Fin 4, ∑ τ : Fin 4,
              (∑ b : Fin 3, ∑ c : Fin 3, leviCivita3 a b c * etaBar b μ κ * etaBar c ν τ) *
                (x κ * x τ) := by
            congr 1
            refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
    rw [hpull]
    simp_rw [etaBar_cross_identity]
    have hsplit : ∀ κ τ : Fin 4,
        (kronecker4 μ ν * etaBar a κ τ - kronecker4 μ τ * etaBar a κ ν -
          kronecker4 κ ν * etaBar a μ τ + kronecker4 κ τ * etaBar a μ ν) * (x κ * x τ) =
        kronecker4 μ ν * (etaBar a κ τ * x κ * x τ) -
          kronecker4 μ τ * (etaBar a κ ν * x κ * x τ) -
          kronecker4 κ ν * (etaBar a μ τ * x κ * x τ) +
          kronecker4 κ τ * (etaBar a μ ν * x κ * x τ) := by
      intro κ τ; ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have ht1 : ∑ κ : Fin 4, ∑ τ : Fin 4, etaBar a κ τ * x κ * x τ = 0 := sum_etaBar_quad_zero a x
    have ht2 : ∑ κ : Fin 4, ∑ τ : Fin 4, kronecker4 μ τ * (etaBar a κ ν * x κ * x τ) =
        -(x μ * ∑ κ : Fin 4, etaBar a ν κ * x κ) := by
      simp only [kronecker4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [etaBar_antisymm a κ ν]; ring
    have ht3 : ∑ κ : Fin 4, kronecker4 κ ν * (∑ τ : Fin 4, etaBar a μ τ * x κ * x τ) =
        x ν * ∑ τ : Fin 4, etaBar a μ τ * x τ := by
      simp only [kronecker4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun τ _ => by ring
    have ht4 : ∑ κ : Fin 4, ∑ τ : Fin 4, kronecker4 κ τ * (etaBar a μ ν * x κ * x τ) =
        normSq4 x * etaBar a μ ν := by
      simp only [kronecker4, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, normSq4]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun κ _ => by ring
    rw [ht1, mul_zero, ht2, ht3, ht4]
    ring
  simp only [fieldStrength, partialDeriv3, bpstAntiCurvature, Pi.add_apply, Pi.sub_apply]
  rw [h1, h2, hcross, etaBar_antisymm a ν μ]
  change (2 * -etaBar a μ ν * D - 4 * x μ * ∑ κ : Fin 4, etaBar a ν κ * x κ) / D ^ 2 -
      (2 * etaBar a μ ν * D - 4 * x ν * ∑ κ : Fin 4, etaBar a μ κ * x κ) / D ^ 2 +
      (4 * x μ * ∑ κ : Fin 4, etaBar a ν κ * x κ - 4 * x ν * ∑ κ : Fin 4, etaBar a μ κ * x κ +
        4 * normSq4 x * etaBar a μ ν) / D ^ 2 =
      -4 * ρ ^ 2 * etaBar a μ ν / D ^ 2
  have hDdef : D = normSq4 x + ρ ^ 2 := rfl
  rw [hDdef]
  ring

/-- **BPST 1-Anti-Instanton Anti-Self-Duality:** `*F̄ = -F̄` everywhere on `ℝ⁴`. -/
theorem bpst_antiInstanton_antiSelfDual {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    IsAntiSelfDual (fieldStrength (bpstAntiPotential ρ) x) := by
  rw [bpst_antiInstanton_curvature hρ x]
  funext μ ν a
  simp only [hodgeDual, bpstAntiCurvature, Pi.neg_apply]
  have hpull :
      (1 / 2 : ℝ) * ∑ ρ' : Fin 4, ∑ σ' : Fin 4,
          leviCivita4 μ ν ρ' σ' * (-4 * ρ ^ 2 * etaBar a ρ' σ' / (normSq4 x + ρ ^ 2) ^ 2) =
      (-4 * ρ ^ 2 / (normSq4 x + ρ ^ 2) ^ 2) *
        ((1 / 2 : ℝ) * ∑ ρ' : Fin 4, ∑ σ' : Fin 4, leviCivita4 μ ν ρ' σ' * etaBar a ρ' σ') := by
    rw [mul_left_comm]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ρ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ' _ => by ring
  rw [hpull, etaBar_antiSelfDual a μ ν]
  ring

/-- **BPST 1-Anti-Instanton Solves the Full Nonlinear Yang–Mills Equations:**
`∑_μ D_μ F̄_{μν}(x) = 0` at every `x ∈ ℝ⁴`. -/
theorem bpst_antiInstanton_solves_yangMills {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) (ν : Fin 4) :
    ymFieldEqLHS (bpstAntiPotential ρ) x ν = 0 := by
  funext a
  simp only [ymFieldEqLHS, covDeriv, partialDeriv3, Finset.sum_apply, Pi.add_apply, Pi.zero_apply]
  have hp : ∀ μ : Fin 4,
      partialDeriv μ (fun y => fieldStrength (bpstAntiPotential ρ) y μ ν a) x =
      16 * ρ ^ 2 * etaBar a μ ν * x μ / (normSq4 x + ρ ^ 2) ^ 3 := by
    intro μ
    have hfun : (fun y => fieldStrength (bpstAntiPotential ρ) y μ ν a) =
        (fun y => (-4 * ρ ^ 2 * etaBar a μ ν) * (1 / (normSq4 y + ρ ^ 2) ^ 2)) := by
      funext y
      rw [bpst_antiInstanton_curvature hρ y]
      simp [bpstAntiCurvature]; ring
    rw [hfun]
    have hd := (hasPartialDerivAt_inv_denom_sq hρ μ x).const_mul (-4 * ρ ^ 2 * etaBar a μ ν)
    rw [hd.partialDeriv]
    ring
  have hcr :
      ∑ μ : Fin 4, cross3 (bpstAntiPotential ρ x μ) (fieldStrength (bpstAntiPotential ρ) x μ ν) a =
      -16 * ρ ^ 2 * (∑ κ : Fin 4, etaBar a κ ν * x κ) / (normSq4 x + ρ ^ 2) ^ 3 := by
    simp_rw [bpst_antiInstanton_curvature hρ x]
    simp only [cross3, bpstAntiPotential, bpstAntiCurvature]
    set D : ℝ := normSq4 x + ρ ^ 2
    calc
      ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
          leviCivita3 a b c * (2 * (∑ κ : Fin 4, etaBar b μ κ * x κ) / D) *
            (-4 * ρ ^ 2 * etaBar c μ ν / D ^ 2)
        = (-8 * ρ ^ 2 / D ^ 3) * ∑ κ : Fin 4,
            (∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
              leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ := by
          trans (∑ μ : Fin 4, (-8 * ρ ^ 2 / D ^ 3) * ∑ b : Fin 3, ∑ c : Fin 3, ∑ κ : Fin 4,
              (leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ)
          · refine Finset.sum_congr rfl fun μ _ => ?_
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            conv_rhs => rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ => ?_
            have hfac :
                leviCivita3 a b c * (2 * (∑ κ : Fin 4, etaBar b μ κ * x κ) / D) *
                  (-4 * ρ ^ 2 * etaBar c μ ν / D ^ 2) =
                (-8 * ρ ^ 2 / D ^ 3) * ∑ κ : Fin 4,
                  (leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ := by
              have hpull :
                  ∑ κ : Fin 4, (leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ =
                  (leviCivita3 a b c * etaBar c μ ν) * ∑ κ : Fin 4, etaBar b μ κ * x κ := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun κ _ => by ring
              rw [hpull]; ring
            exact hfac
          · rw [← Finset.mul_sum]
            congr 1
            have hswap :
                (∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3, ∑ κ : Fin 4,
                  (leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ) =
                ∑ κ : Fin 4, ∑ μ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
                  (leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ := by
              trans (∑ μ : Fin 4, ∑ κ : Fin 4, ∑ b : Fin 3, ∑ c : Fin 3,
                  (leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ)
              · refine Finset.sum_congr rfl fun μ _ => ?_
                trans (∑ b : Fin 3, ∑ κ : Fin 4, ∑ c : Fin 3,
                    (leviCivita3 a b c * etaBar b μ κ * etaBar c μ ν) * x κ)
                · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
                · exact Finset.sum_comm
              · exact Finset.sum_comm
            rw [hswap]
            refine Finset.sum_congr rfl fun κ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ => (Finset.sum_mul ..).symm
      _ = (-8 * ρ ^ 2 / D ^ 3) * ∑ κ : Fin 4, (2 * etaBar a κ ν) * x κ := by
          simp_rw [etaBar_contracted_cross]
      _ = -16 * ρ ^ 2 * (∑ κ : Fin 4, etaBar a κ ν * x κ) / D ^ 3 := by
          have h2 : ∑ κ : Fin 4, (2 * etaBar a κ ν) * x κ =
              2 * ∑ κ : Fin 4, etaBar a κ ν * x κ := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun κ _ => by ring
          rw [h2]; ring
  rw [Finset.sum_add_distrib]
  simp_rw [hp]
  rw [hcr]
  have hsum1 :
      ∑ μ : Fin 4, 16 * ρ ^ 2 * etaBar a μ ν * x μ / (normSq4 x + ρ ^ 2) ^ 3 =
      16 * ρ ^ 2 * (∑ μ : Fin 4, etaBar a μ ν * x μ) / (normSq4 x + ρ ^ 2) ^ 3 := by
    rw [← Finset.sum_div, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun μ _ => by ring
  rw [hsum1]; ring

/-- Exact action density of the BPST 1-anti-instanton: `48 ρ⁴ / (‖x‖² + ρ²)⁴`. -/
theorem bpst_antiInstanton_ymDensity {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    ymDensity (fieldStrength (bpstAntiPotential ρ) x) =
      48 * ρ ^ 4 / (normSq4 x + ρ ^ 2) ^ 4 := by
  rw [bpst_antiInstanton_curvature hρ x]
  simp only [ymDensity, bpstAntiCurvature, dot3]
  set D : ℝ := normSq4 x + ρ ^ 2
  have h1 :
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
          (-4 * ρ ^ 2 * etaBar a μ ν / D ^ 2) * (-4 * ρ ^ 2 * etaBar a μ ν / D ^ 2) =
      (16 * ρ ^ 4 / D ^ 4) * ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, etaBar a μ ν ^ 2 := by
    calc
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3,
          (-4 * ρ ^ 2 * etaBar a μ ν / D ^ 2) * (-4 * ρ ^ 2 * etaBar a μ ν / D ^ 2)
        = ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3, (16 * ρ ^ 4 / D ^ 4) * etaBar a μ ν ^ 2 := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
            Finset.sum_congr rfl fun a _ => by ring
      _ = (16 * ρ ^ 4 / D ^ 4) * ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ a : Fin 3, etaBar a μ ν ^ 2 := by
          simp_rw [← Finset.mul_sum]
      _ = (16 * ρ ^ 4 / D ^ 4) * ∑ a : Fin 3, ∑ μ : Fin 4, ∑ ν : Fin 4, etaBar a μ ν ^ 2 := by
          congr 1
          trans (∑ μ : Fin 4, ∑ a : Fin 3, ∑ ν : Fin 4, etaBar a μ ν ^ 2)
          · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          · exact Finset.sum_comm
  rw [h1, etaBar_sum_sq]
  ring

/-- Exact topological density of the BPST 1-anti-instanton: `-48 ρ⁴ / (‖x‖² + ρ²)⁴`. -/
theorem bpst_antiInstanton_topDensity {ρ : ℝ} (hρ : ρ ≠ 0) (x : Fin 4 → ℝ) :
    topDensity (fieldStrength (bpstAntiPotential ρ) x) =
      -(48 * ρ ^ 4 / (normSq4 x + ρ ^ 2) ^ 4) := by
  have h := (bpst_density_eq_neg_topDensity_iff
    (fieldStrength_antisymm (bpstAntiPotential ρ) x)).mpr (bpst_antiInstanton_antiSelfDual hρ x)
  rw [bpst_antiInstanton_ymDensity hρ x] at h
  linarith

/-- **Exact Yang–Mills Action of the BPST 1-Anti-Instanton:** `S_YM = 8 π²`. -/
theorem bpst_antiInstanton_action {ρ : ℝ} (hρ : ρ ≠ 0) :
    ymAction (fieldStrength (bpstAntiPotential ρ)) = 8 * Real.pi ^ 2 := by
  simp only [ymAction]
  simp_rw [bpst_antiInstanton_ymDensity hρ]
  have hmul : (fun x : Fin 4 → ℝ => 48 * ρ ^ 4 / (normSq4 x + ρ ^ 2) ^ 4) =
      fun x => (48 * ρ ^ 4) * (1 / (normSq4 x + ρ ^ 2) ^ 4) := by
    funext x; ring
  rw [hmul, integral_const_mul, integral_bpst_profile (sq_pos_of_ne_zero hρ)]
  have hρ4 : ρ ^ 4 ≠ 0 := pow_ne_zero 4 hρ
  field_simp [hρ4]
  ring

/-- **Exact Topological Charge of the BPST 1-Anti-Instanton:** `Q = -1`. -/
theorem bpst_antiInstanton_topologicalCharge {ρ : ℝ} (hρ : ρ ≠ 0) :
    topologicalCharge (fieldStrength (bpstAntiPotential ρ)) = -1 := by
  have hasd := bpst_action_eq_of_antiSelfDual
    (fun x => fieldStrength_antisymm (bpstAntiPotential ρ) x)
    (fun x => bpst_antiInstanton_antiSelfDual hρ x)
  have hact := bpst_antiInstanton_action hρ
  have hpi : (8 * Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
  have h1 : 8 * Real.pi ^ 2 * topologicalCharge (fieldStrength (bpstAntiPotential ρ)) =
      8 * Real.pi ^ 2 * (-1) := by
    linarith [hasd.1, hact]
  exact mul_left_cancel₀ hpi h1

/-- The BPST 1-anti-instanton saturates the Bogomolny bound `S_YM = 8 π² |Q|`. -/
theorem bpst_antiInstanton_saturates_bogomolny {ρ : ℝ} (hρ : ρ ≠ 0) :
    ymAction (fieldStrength (bpstAntiPotential ρ)) =
      8 * Real.pi ^ 2 * |topologicalCharge (fieldStrength (bpstAntiPotential ρ))| := by
  rw [bpst_antiInstanton_action hρ, bpst_antiInstanton_topologicalCharge hρ]
  norm_num

end SovietLean.BPST1975
