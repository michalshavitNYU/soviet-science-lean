module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Sym.Card
public import Mathlib.Data.List.Permutation

/-!
# Obukhov (1969), *On integral invariants in systems of hydrodynamic type*

Entry: `entries/turbulence/1969-obukhov-integral-invariants/`.

Obukhov defines a **system of hydrodynamic type** (S.H.T.): a quadratic ODE
`u̇ⁱ = Γⁱ_{λμ} u^λ u^μ` on `ℝⁿ` such that

1. `Γⁱ_{jk} = Γⁱ_{kj}` (symmetry in the lower indices; no loss of generality);
2. the flow preserves phase volume, which is equivalent to `V_j = Γ^λ_{jλ} = 0`;
3. the energy `2E = g_{μν} u^μ u^ν` is conserved, which holds when
   `Γ_{i,jk} + Γ_{j,ki} + Γ_{k,ij} = 0` (indices lowered with `g`).

## Formal version

We work in Obukhov's "Cartesian" coordinates, `g_{ik} = δ_{ik}`, so upper and lower indices
agree and the tensor is a function `Γ : Fin n → Fin n → Fin n → ℝ` with `Γ i j k = Γ_{i,jk}`.
The vector field is `field Γ u i = ∑ j k, Γ i j k * u j * u k`.

| Paper | Lean | Status |
|---|---|---|
| cyclic condition ⇒ `dE/dt = 0` | `energy_identity`, `energy_conserved` | proved |
| volume preservation ⇔ `V_j = 0` | `divergence_eq`, `divergence_free_iff` | proved |
| Boltzmann distribution is stationary | `boltzmann_stationary` | proved |
| canonical `n = 3` system is an S.H.T. | `canonical_cyclic`, `canonical_trace_free` | proved |
| canonical `n = 3` system has a second integral `I` | `rigid_body_integrals` | proved |
| `N = n(n+2)(n-2)/3` independent components | `finrank_shtSpace` | proved |
| Dikii's matrix `A` is symmetric and traceless | `dikiiMatrix_isHermitian` | proved |
| Dikii's matrix transforms as a pseudotensor | `dikiiMatrix_transformTensor` | proved |
| every `n = 3` S.H.T. rotates to canonical form | `dikii_canonical_form` | proved |
| every `n = 3` S.H.T. has a second integral | `sht3_second_integral` | proved |
| Millionshchikov closure reduces eq. (27) | `fk3_millionshchikov_eq` | proved |
| stationary closure ⇒ `σ = B⁻¹` integral | `millionshchikov_stationary_integral` | proved |
| converse: `σ = B⁻¹` ⇒ (25), (27) | `sht_integral_gives_millionshchikov_stationary` | proved |
| stationary closure ⇒ exact full FK chain | `millionshchikov_exact_gaussian_chain` | proved |
| non-trivial closure ⇒ second integral | `millionshchikov_nontrivial_second_integral` | proved |

Remarks on matching the source:

* With a symmetric tensor, `u̇¹ = 2 Γ_{1,23} u² u³`, so Obukhov's canonical form
  `u̇₁ = p u₂ u₃` corresponds to `Γ_{1,23} = Γ_{1,32} = p/2`. The factor `1/2` is a convention
  and does not affect the condition `p + q + r = 0`.
* The count `N` holds for `n ≥ 2`; for `n = 1` the space is `0`, while the formula gives `-1`.
* For Dikii's theorem (`dikii_canonical_form`), we construct `A_{ik} = Γ_{λ,kμ} ε_{iλμ}`
  (footnote 1), prove it is real symmetric and traceless and transforms as
  `A(Γ̃) = (det Q) Qᵀ A(Γ) Q` under `Q ∈ O(3)`, and apply Mathlib's finite-dimensional spectral
  theorem (`Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`, due to Alexander Bentkamp)
  with a sign adjustment to `Q ∈ SO(3)` to diagonalize `A` and recover `canonical p q r`.
* For the Friedmann–Keller chain (eqs. (25)–(28)), centered Gaussian moments of all orders are
  defined directly by the Wick/Isserlis pairing recurrence (`gaussianMoment B`), which reproduces
  `B` at order 2, `0` at all odd orders, and Millionshchikov's relation (28) at order 4. The
  stationarity of every higher equation of the chain then follows purely algebraically from
  eqs. (25) and (27)–(28).
-/

@[expose] public section

open Finset

namespace SovietLean.Obukhov1969

variable {n : ℕ}

/-- The quadratic vector field `u̇ⁱ = Γⁱ_{λμ} u^λ u^μ`. -/
def field (Γ : Fin n → Fin n → Fin n → ℝ) (u : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j, ∑ k, Γ i j k * u j * u k

/-- Symmetry in the lower indices, condition (5). -/
def IsSymm (Γ : Fin n → Fin n → Fin n → ℝ) : Prop := ∀ i j k, Γ i j k = Γ i k j

/-- The cyclic (energy) condition (11): `Γ_{i,jk} + Γ_{j,ki} + Γ_{k,ij} = 0`. -/
def IsCyclic (Γ : Fin n → Fin n → Fin n → ℝ) : Prop := ∀ i j k, Γ i j k + Γ j k i + Γ k i j = 0

/-- The covector `V_j = Γ^λ_{jλ}` of condition (7). -/
def traceVec (Γ : Fin n → Fin n → Fin n → ℝ) (j : Fin n) : ℝ := ∑ l, Γ l j l

/-- Energy `E = ½ ∑ uᵢ²` (Cartesian coordinates). -/
noncomputable def energy (u : Fin n → ℝ) : ℝ := (∑ i, u i ^ 2) / 2

/-! ### Energy conservation -/

/-- **The cyclic condition kills the energy flux**: `∑ᵢ uᵢ · u̇ⁱ = 0` for every state `u`. -/
theorem energy_identity (Γ : Fin n → Fin n → Fin n → ℝ) (hΓ : IsCyclic Γ) (u : Fin n → ℝ) :
    ∑ i, u i * field Γ u i = 0 := by
  set S := ∑ i, ∑ j, ∑ k, Γ i j k * (u i * u j * u k) with hS
  have hlhs : ∑ i, u i * field Γ u i = S := by
    simp only [field, Finset.mul_sum, hS]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => by ring
  -- relabel the summation indices cyclically
  have h1 : ∑ i, ∑ j, ∑ k, Γ j k i * (u i * u j * u k) = S := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∑ i, ∑ j, ∑ k, Γ k i j * (u i * u j * u k) = S := by
    rw [hS]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  have h3 : S + ∑ i, ∑ j, ∑ k, Γ j k i * (u i * u j * u k)
      + ∑ i, ∑ j, ∑ k, Γ k i j * (u i * u j * u k) = 0 := by
    rw [hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    linear_combination (u i * u j * u k) * hΓ i j k
  rw [hlhs]; linarith [h1, h2, h3]

/-- **Energy conservation** (condition 3): along any solution of `u̇ = field Γ u`, the energy
is constant. -/
theorem energy_conserved (Γ : Fin n → Fin n → Fin n → ℝ) (hΓ : IsCyclic Γ) (u : ℝ → Fin n → ℝ)
    (hu : ∀ t, HasDerivAt u (field Γ (u t)) t) (t : ℝ) :
    energy (u t) = energy (u 0) := by
  have hd : ∀ t, HasDerivAt (fun s ↦ energy (u s)) 0 t := by
    intro t
    have hi : ∀ i, HasDerivAt (fun s ↦ u s i) (field Γ (u t) i) t :=
      fun i ↦ (hasDerivAt_pi.mp (hu t)) i
    have hsum : HasDerivAt (fun s ↦ ∑ i, u s i ^ 2)
        (∑ i, (2 : ℕ) * u t i ^ (2 - 1) * field Γ (u t) i) t := by
      have := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ (hi i).pow 2)
      simpa using this
    have h0 : (∑ i, (2 : ℕ) * u t i ^ (2 - 1) * field Γ (u t) i) = 0 := by
      have := energy_identity Γ hΓ (u t)
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]
      rw [show (∑ i, 2 * u t i * field Γ (u t) i) = 2 * ∑ i, u t i * field Γ (u t) i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, this, mul_zero]
    rw [h0] at hsum
    simpa [energy] using hsum.div_const 2
  exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt)
    (fun t ↦ (hd t).deriv) t 0

/-! ### Volume preservation -/

/-- The partial derivative `∂ u̇ⁱ / ∂ uʲ`, computed along the coordinate line through `u`. -/
theorem hasDerivAt_field_coord (Γ : Fin n → Fin n → Fin n → ℝ) (u : Fin n → ℝ) (i j : Fin n) :
    HasDerivAt (fun s : ℝ ↦ field Γ (u + s • Pi.single j 1) i)
      (∑ k, (Γ i j k + Γ i k j) * u k) 0 := by
  set v : Fin n → ℝ := Pi.single j 1 with hv
  have e1 : ∀ k, ∑ l, Γ i l k * v l = Γ i j k := fun k ↦ by simp [hv, Pi.single_apply]
  have e2 : ∀ l, ∑ k, Γ i l k * v k = Γ i l j := fun l ↦ by simp [hv, Pi.single_apply]
  have hline : ∀ l, HasDerivAt (fun s : ℝ ↦ u l + s * v l) (v l) 0 := fun l ↦ by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v l)).const_add (u l)
  have hfun : (fun s : ℝ ↦ field Γ (u + s • v) i) =
      fun s ↦ ∑ l, ∑ k, Γ i l k * (u l + s * v l) * (u k + s * v k) := by
    funext s; simp [field, smul_eq_mul]
  rw [hfun]
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun l _ ↦ HasDerivAt.fun_sum
    (u := Finset.univ) (fun k _ ↦ ((hline l).const_mul (Γ i l k)).mul (hline k)))
  convert h using 1
  simp only [zero_mul, add_zero, add_mul, Finset.sum_add_distrib]
  have a1 : ∑ l, ∑ k, Γ i l k * v l * u k = ∑ k, Γ i j k * u k := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← e1 k, Finset.sum_mul]
  have a2 : ∑ l, ∑ k, Γ i l k * u l * v k = ∑ l, Γ i l j * u l := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← e2 l, Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [a1, a2]

/-- The divergence `∑ᵢ ∂u̇ⁱ/∂uⁱ` of the field. -/
def divergence (Γ : Fin n → Fin n → Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ k, (Γ i i k + Γ i k i) * u k

/-- For a symmetric tensor the divergence is `2 V_μ u^μ`. -/
theorem divergence_eq (Γ : Fin n → Fin n → Fin n → ℝ) (hs : IsSymm Γ) (u : Fin n → ℝ) :
    divergence Γ u = 2 * ∑ k, traceVec Γ k * u k := by
  simp only [divergence, traceVec, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hs l l k]; ring

/-- **Liouville condition**: the flow is volume preserving (divergence-free at every point)
iff the covector `V_j = Γ^λ_{jλ}` vanishes, condition (6) ⇔ (7). -/
theorem divergence_free_iff (Γ : Fin n → Fin n → Fin n → ℝ) (hs : IsSymm Γ) :
    (∀ u, divergence Γ u = 0) ↔ ∀ j, traceVec Γ j = 0 := by
  constructor
  · intro h j
    have := h (Pi.single j 1)
    rw [divergence_eq Γ hs] at this
    simpa [Pi.single_apply] using this
  · intro h u
    rw [divergence_eq Γ hs]; simp [h]

/-- **The Boltzmann distribution is stationary.** For `σ_Θ(u) = |u|²/Θ`, the Liouville
transport term `u̇ⁱ ∂σ/∂uⁱ = (2/Θ) ∑ uᵢ u̇ⁱ` vanishes identically. -/
theorem boltzmann_stationary (Γ : Fin n → Fin n → Fin n → ℝ) (hΓ : IsCyclic Γ) (Θ : ℝ)
    (u : Fin n → ℝ) : ∑ i, field Γ u i * (2 * u i / Θ) = 0 := by
  have := energy_identity Γ hΓ u
  rw [show ∑ i, field Γ u i * (2 * u i / Θ) = (2 / Θ) * ∑ i, u i * field Γ u i by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring, this, mul_zero]

/-! ### The case `n = 3`: rigid-body dynamics -/

/-- Obukhov's canonical tensor: `Γ_{1,23} = p/2`, `Γ_{2,31} = q/2`, `Γ_{3,12} = r/2`
(symmetrized), all other components zero. Its field is `(p u₂u₃, q u₃u₁, r u₁u₂)`. -/
noncomputable def canonical (p q r : ℝ) : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k ↦
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (0, 2, 1) then p / 2
  else if (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (1, 0, 2) then q / 2
  else if (i, j, k) = (2, 0, 1) ∨ (i, j, k) = (2, 1, 0) then r / 2
  else 0

theorem field_canonical (p q r : ℝ) (u : Fin 3 → ℝ) :
    field (canonical p q r) u = ![p * u 1 * u 2, q * u 2 * u 0, r * u 0 * u 1] := by
  ext i; fin_cases i <;> simp [field, canonical, Fin.sum_univ_three] <;> ring

theorem canonical_symm (p q r : ℝ) : IsSymm (canonical p q r) := by
  intro i j k; fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [canonical]

/-- The canonical system satisfies the energy condition exactly when `p + q + r = 0`. -/
theorem canonical_cyclic (p q r : ℝ) : IsCyclic (canonical p q r) ↔ p + q + r = 0 := by
  constructor
  · intro h; have := h 0 1 2; simp [canonical] at this; linarith
  · intro h i j k
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [canonical] <;> linarith

/-- The canonical system is volume preserving. -/
theorem canonical_trace_free (p q r : ℝ) (j : Fin 3) : traceVec (canonical p q r) j = 0 := by
  fin_cases j <;> simp [traceVec, canonical, Fin.sum_univ_three]

/-- **Euler's rigid body in Obukhov's canonical form.** If `p + q + r = 0`, solutions of
`u̇₁ = p u₂u₃, u̇₂ = q u₃u₁, u̇₃ = r u₁u₂` conserve both the energy `u₁² + u₂² + u₃²` and
`I = (q - r) u₁² + (r - p) u₂² + (p - q) u₃²`. -/
theorem rigid_body_integrals (p q r : ℝ) (hpqr : p + q + r = 0) (u₁ u₂ u₃ : ℝ → ℝ)
    (h₁ : ∀ t, HasDerivAt u₁ (p * u₂ t * u₃ t) t) (h₂ : ∀ t, HasDerivAt u₂ (q * u₃ t * u₁ t) t)
    (h₃ : ∀ t, HasDerivAt u₃ (r * u₁ t * u₂ t) t) (t : ℝ) :
    u₁ t ^ 2 + u₂ t ^ 2 + u₃ t ^ 2 = u₁ 0 ^ 2 + u₂ 0 ^ 2 + u₃ 0 ^ 2 ∧
    (q - r) * u₁ t ^ 2 + (r - p) * u₂ t ^ 2 + (p - q) * u₃ t ^ 2 =
      (q - r) * u₁ 0 ^ 2 + (r - p) * u₂ 0 ^ 2 + (p - q) * u₃ 0 ^ 2 := by
  constructor
  · have hd : ∀ t, HasDerivAt (fun s ↦ u₁ s ^ 2 + u₂ s ^ 2 + u₃ s ^ 2) 0 t := by
      intro t
      convert (((h₁ t).pow 2).add ((h₂ t).pow 2)).add ((h₃ t).pow 2) using 1
      simp; linear_combination (-2 * u₁ t * u₂ t * u₃ t) * hpqr
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t 0
  · have hd : ∀ t, HasDerivAt
        (fun s ↦ (q - r) * u₁ s ^ 2 + (r - p) * u₂ s ^ 2 + (p - q) * u₃ s ^ 2) 0 t := by
      intro t
      convert ((((h₁ t).pow 2).const_mul (q - r)).add (((h₂ t).pow 2).const_mul (r - p))).add
        (((h₃ t).pow 2).const_mul (p - q)) using 1
      simp; ring
    exact is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) t 0

/-! ### Counting independent components -/

/-- The space of dynamical tensors of systems of hydrodynamic type in `n` variables
(for `g = δ`): symmetric, cyclic and trace-free. -/
def shtSpace (n : ℕ) : Submodule ℝ (Fin n → Fin n → Fin n → ℝ) where
  carrier := {Γ | IsSymm Γ ∧ IsCyclic Γ ∧ ∀ j, traceVec Γ j = 0}
  add_mem' := by
    rintro a b ⟨ha₁, ha₂, ha₃⟩ ⟨hb₁, hb₂, hb₃⟩
    refine ⟨fun i j k ↦ ?_, fun i j k ↦ ?_, fun j ↦ ?_⟩
    · simp [ha₁ i j k, hb₁ i j k]
    · simp only [Pi.add_apply]; linarith [ha₂ i j k, hb₂ i j k]
    · simp only [traceVec, Pi.add_apply, Finset.sum_add_distrib]
      rw [show ∑ l, a l j l = 0 from ha₃ j, show ∑ l, b l j l = 0 from hb₃ j, add_zero]
  zero_mem' := ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ by simp, fun _ ↦ by simp [traceVec]⟩
  smul_mem' := by
    rintro c a ⟨ha₁, ha₂, ha₃⟩
    refine ⟨fun i j k ↦ ?_, fun i j k ↦ ?_, fun j ↦ ?_⟩
    · simp [ha₁ i j k]
    · simp only [Pi.smul_apply, smul_eq_mul]; linear_combination c * ha₂ i j k
    · simp only [traceVec, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [show ∑ l, a l j l = 0 from ha₃ j, mul_zero]

/-! ### Proof of the count -/

section Count

open Module

/-- Tensors symmetric in the last two indices. -/
def symSpace (n : ℕ) : Submodule ℝ (Fin n → Fin n → Fin n → ℝ) where
  carrier := {Γ | IsSymm Γ}
  add_mem' {a b} ha hb i j k := by simp [ha i j k, hb i j k]
  zero_mem' _ _ _ := rfl
  smul_mem' c a ha i j k := by simp [ha i j k]

/-- Totally symmetric tensors. -/
def IsTotSymm {n : ℕ} (T : Fin n → Fin n → Fin n → ℝ) : Prop :=
  ∀ i j k, T i j k = T j i k ∧ T i j k = T i k j

def totSymSpace (n : ℕ) : Submodule ℝ (Fin n → Fin n → Fin n → ℝ) where
  carrier := {T | IsTotSymm T}
  add_mem' {a b} ha hb i j k := by
    refine ⟨?_, ?_⟩ <;> simp only [Pi.add_apply]
    · rw [(ha i j k).1, (hb i j k).1]
    · rw [(ha i j k).2, (hb i j k).2]
  zero_mem' _ _ _ := ⟨rfl, rfl⟩
  smul_mem' c a ha i j k := by
    refine ⟨?_, ?_⟩ <;> simp only [Pi.smul_apply, smul_eq_mul]
    · rw [(ha i j k).1]
    · rw [(ha i j k).2]

/-! ### Dimension of `symSpace` -/

/-- `symSpace n ≃ (Fin n × Sym2 (Fin n) → ℝ)`. -/
noncomputable def symEquiv (n : ℕ) : symSpace n ≃ₗ[ℝ] (Fin n × Sym2 (Fin n) → ℝ) where
  toFun Γ p := Sym2.lift ⟨fun j k ↦ Γ.1 p.1 j k, fun j k ↦ Γ.2 p.1 j k⟩ p.2
  invFun f := ⟨fun i j k ↦ f (i, s(j, k)), fun i j k ↦ by simp only [Sym2.eq_swap]⟩
  map_add' Γ Δ := by
    funext ⟨i, s⟩; induction s using Sym2.ind; simp
  map_smul' c Γ := by
    funext ⟨i, s⟩; induction s using Sym2.ind; simp
  left_inv Γ := by ext i j k; simp
  right_inv f := by funext ⟨i, s⟩; induction s using Sym2.ind; simp

theorem finrank_symSpace (n : ℕ) : finrank ℝ (symSpace n) = n * (n + 1).choose 2 := by
  rw [(symEquiv n).finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_prod,
    Fintype.card_fin, Sym2.card, Fintype.card_fin]

/-! ### Dimension of `totSymSpace` -/

theorem tot_symm_all {n : ℕ} {T : Fin n → Fin n → Fin n → ℝ} (hT : IsTotSymm T) (a b c : Fin n) :
    T a b c = T b a c ∧ T a b c = T a c b ∧ T a b c = T b c a ∧ T a b c = T c a b ∧
    T a b c = T c b a := by
  have h1 := hT a b c; have h2 := hT b a c; have h3 := hT a c b; have h4 := hT b c a
  have h5 := hT c a b
  refine ⟨h1.1, h1.2, ?_, ?_, ?_⟩
  · rw [h1.1, h2.2]
  · rw [h1.2, h3.1]
  · rw [h1.1, h2.2, h4.1]

theorem perm3 {n : ℕ} {T : Fin n → Fin n → Fin n → ℝ} (hT : IsTotSymm T) {a b c a' b' c' : Fin n}
    (h : List.Perm [a, b, c] [a', b', c']) : T a b c = T a' b' c' := by
  obtain ⟨s1, s2, s3, s4, s5⟩ := tot_symm_all hT a b c
  have ha' : a' ∈ [a, b, c] := h.symm.subset (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha'
  rcases ha' with rfl | rfl | rfl
  · have h2 : List.Perm [b, c] [b', c'] := (List.perm_cons _).1 h
    rcases List.pair_perm.1 h2 with h3 | h3 <;> simp only [List.cons.injEq, and_true] at h3 <;>
      obtain ⟨rfl, rfl⟩ := h3
    · rfl
    · exact s2
  · have h1 : List.Perm [a', a, c] [a', b', c'] := (List.Perm.swap a a' [c]).trans h
    have h2 : List.Perm [a, c] [b', c'] := (List.perm_cons _).1 h1
    rcases List.pair_perm.1 h2 with h3 | h3 <;> simp only [List.cons.injEq, and_true] at h3 <;>
      obtain ⟨rfl, rfl⟩ := h3
    · exact s1
    · exact s3
  · have h1 : List.Perm [a', a, b] [a', b', c'] :=
      (List.perm_middle (l₁ := [a, b]) (l₂ := []) (a := a')).symm.trans h
    have h2 : List.Perm [a, b] [b', c'] := (List.perm_cons _).1 h1
    rcases List.pair_perm.1 h2 with h3 | h3 <;> simp only [List.cons.injEq, and_true] at h3 <;>
      obtain ⟨rfl, rfl⟩ := h3
    · exact s4
    · exact s5

/-- Evaluate a function on 3-element lists, zero elsewhere. -/
def on3 {α : Type*} (T : α → α → α → ℝ) : List α → ℝ
  | [a, b, c] => T a b c
  | _ => 0

theorem on3_perm {n : ℕ} {T : Fin n → Fin n → Fin n → ℝ} (hT : IsTotSymm T) :
    ∀ l l' : List (Fin n), List.Perm l l' → on3 T l = on3 T l' := by
  intro l l' h
  have hl := h.length_eq
  match l, l', h, hl with
  | [a, b, c], [a', b', c'], h, _ => exact perm3 hT h
  | [], [], _, _ => rfl
  | [_], [_], _, _ => rfl
  | [_, _], [_, _], _, _ => rfl
  | _ :: _ :: _ :: _ :: _, _ :: _ :: _ :: _ :: _, _, _ => rfl

/-- `Sym (Fin n) 3 → ℝ` maps onto totally symmetric tensors. -/
noncomputable def symFunToTot (n : ℕ) : (Sym (Fin n) 3 → ℝ) →ₗ[ℝ] totSymSpace n where
  toFun f := ⟨fun i j k ↦ f (i ::ₛ j ::ₛ k ::ₛ Sym.nil), fun i _ _ ↦
    ⟨congrArg f (Sym.cons_swap _ _ _), congrArg f (congrArg (i ::ₛ ·) (Sym.cons_swap _ _ _))⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem sym3_eq {n : ℕ} (s : Sym (Fin n) 3) : ∃ a b c : Fin n, s = a ::ₛ b ::ₛ c ::ₛ Sym.nil := by
  obtain ⟨m, hm⟩ := s
  induction m using Quot.ind with
  | mk l =>
    match l, hm with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

theorem symFunToTot_bijective (n : ℕ) : Function.Bijective (symFunToTot n) := by
  constructor
  · intro f g hfg
    funext s
    obtain ⟨a, b, c, rfl⟩ := sym3_eq s
    have := congrArg (fun T : totSymSpace n ↦ T.1 a b c) hfg
    exact this
  · intro T
    refine ⟨fun s ↦ Quot.liftOn s.1 (on3 T.1) (on3_perm T.2), ?_⟩
    ext i j k
    rfl

theorem finrank_totSymSpace (n : ℕ) : finrank ℝ (totSymSpace n) = (n + 2).choose 3 := by
  rw [← (LinearEquiv.ofBijective _ (symFunToTot_bijective n)).finrank_eq,
    Module.finrank_fintype_fun_eq_card, Sym.card_sym_eq_choose, Fintype.card_fin]
  rfl

/-! ### The map `Γ ↦ (cyclic sum, trace)` -/

/-- The cyclic sum `Γ_{i,jk} + Γ_{j,ki} + Γ_{k,ij}` of a tensor symmetric in `j, k` is totally
symmetric. -/
noncomputable def cycMap (n : ℕ) : symSpace n →ₗ[ℝ] totSymSpace n where
  toFun Γ := ⟨fun i j k ↦ Γ.1 i j k + Γ.1 j k i + Γ.1 k i j, fun i j k ↦ by
    have h : IsSymm Γ.1 := Γ.2
    refine ⟨?_, ?_⟩
    · beta_reduce; rw [h j i k, h i k j, h k j i]; ring
    · beta_reduce; rw [h i k j, h k j i, h j i k]; ring⟩
  map_add' Γ Δ := by ext i j k; simp; ring
  map_smul' c Γ := by ext i j k; simp; ring

noncomputable def trMap (n : ℕ) : symSpace n →ₗ[ℝ] (Fin n → ℝ) where
  toFun Γ := traceVec Γ.1
  map_add' Γ Δ := by funext j; simp [traceVec, Finset.sum_add_distrib]
  map_smul' c Γ := by funext j; simp [traceVec, Finset.mul_sum]

noncomputable def Φ (n : ℕ) : symSpace n →ₗ[ℝ] totSymSpace n × (Fin n → ℝ) :=
  (cycMap n).prod (trMap n)

/-- A tensor with zero cyclic sum and trace `e_j`: supported on the index pair `{j, l}`. -/
noncomputable def E {n : ℕ} (j l : Fin n) : Fin n → Fin n → Fin n → ℝ := fun i a b ↦
  if i = l ∧ a = j ∧ b = l then 1
  else if i = l ∧ a = l ∧ b = j then 1
  else if i = j ∧ a = l ∧ b = l then -2 else 0

theorem E_symm {n : ℕ} {j l : Fin n} (hl : l ≠ j) : IsSymm (E j l) := by
  intro i a b; simp only [E]; split_ifs <;> simp_all

theorem E_cyc {n : ℕ} {j l : Fin n} (hl : l ≠ j) (i a b : Fin n) :
    E j l i a b + E j l a b i + E j l b i a = 0 := by
  simp only [E]; split_ifs <;> simp_all <;> norm_num

theorem E_trace {n : ℕ} {j l : Fin n} (hl : l ≠ j) : traceVec (E j l) = Pi.single j 1 := by
  funext m
  simp only [traceVec, E, Pi.single_apply]
  rw [Finset.sum_eq_single l]
  · by_cases hm : m = j
    · simp [hm]
    · simp [hm, hl]
  · intro x _ hx; simp [hx]
  · simp

theorem Φ_surjective (n : ℕ) (hn : 2 ≤ n) : Function.Surjective (Φ n) := by
  -- for each `j`, some `l ≠ j`
  have hl : ∀ j : Fin n, ∃ l : Fin n, l ≠ j := by
    intro j
    by_cases hj : j.val = 0
    · exact ⟨⟨1, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
    · exact ⟨⟨0, by omega⟩, fun h ↦ by simp [Fin.ext_iff] at h; omega⟩
  choose l hl using hl
  let Ej : Fin n → symSpace n := fun j ↦ ⟨E j (l j), E_symm (hl j)⟩
  have hEj : ∀ j, Φ n (Ej j) = (0, Pi.single j 1) := by
    intro j
    refine Prod.ext ?_ ?_
    · ext i a b; exact E_cyc (hl j) i a b
    · exact E_trace (hl j)
  -- the section `T ↦ T/3`
  let s3 : totSymSpace n → symSpace n := fun T ↦ ⟨fun i j k ↦ T.1 i j k / 3,
    fun i j k ↦ by beta_reduce; rw [(T.2 i j k).2]⟩
  have hs3 : ∀ T, (Φ n (s3 T)).1 = T := by
    intro T; ext i j k
    change T.1 i j k / 3 + T.1 j k i / 3 + T.1 k i j / 3 = T.1 i j k
    obtain ⟨_, _, h3, h4, _⟩ := tot_symm_all T.2 i j k
    rw [← h3, ← h4]; ring
  rintro ⟨T, v⟩
  let w : Fin n → ℝ := v - (Φ n (s3 T)).2
  refine ⟨s3 T + ∑ j, w j • Ej j, ?_⟩
  rw [map_add, map_sum]
  simp only [map_smul, hEj]
  refine Prod.ext ?_ ?_
  · simp [hs3, Prod.fst_sum]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd]
    have : ∑ j, w j • (Pi.single j (1 : ℝ) : Fin n → ℝ) = w := by
      funext m; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]; simp [w]

/-! ### Putting it together -/

theorem map_ker_Φ (n : ℕ) : (LinearMap.ker (Φ n)).map (symSpace n).subtype = shtSpace n := by
  ext Γ
  simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have h1 := congrArg Prod.fst hx
    have h2 := congrArg Prod.snd hx
    refine ⟨x.2, fun i j k ↦ ?_, fun j ↦ ?_⟩
    · exact congrArg (fun T : totSymSpace n ↦ T.1 i j k) h1
    · exact congrFun h2 j
  · rintro ⟨hs, hc, ht⟩
    refine ⟨⟨Γ, hs⟩, Prod.ext ?_ ?_, rfl⟩
    · ext i j k; exact hc i j k
    · funext j; exact ht j

/-- **Obukhov's count**: for `n ≥ 2` the dynamical tensor has `N = n(n+2)(n-2)/3`
independent components.

Proof: tensors symmetric in `j, k` form a space of dimension `n·C(n+1, 2)`. The map
`Γ ↦ (cyclic sum, trace)` sends it onto (totally symmetric tensors) × `ℝⁿ`, of dimension
`C(n+2, 3) + n` (onto needs `n ≥ 2`), and its kernel is `shtSpace n`. Rank–nullity gives
`N = n·C(n+1,2) - C(n+2,3) - n = n(n+2)(n-2)/3`. -/
theorem finrank_shtSpace (n : ℕ) (hn : 2 ≤ n) :
    3 * (finrank ℝ (shtSpace n) : ℤ) = n * (n + 2) * (n - 2) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (Φ n)
  rw [LinearMap.range_eq_top.2 (Φ_surjective n hn), finrank_top, Module.finrank_prod,
    finrank_totSymSpace, Module.finrank_fin_fun, finrank_symSpace,
    (Submodule.equivMapOfInjective _ (symSpace n).injective_subtype _).finrank_eq,
    map_ker_Φ] at hrn
  have c2 : 2 * (n + 1).choose 2 = (n + 1) * n := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n + 1) 2
    simp [Nat.descFactorial, Nat.factorial] at h
    linarith
  have c3 : 6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
    simp [Nat.descFactorial, Nat.factorial] at h
    linarith
  have hq : (3 * (finrank ℝ (shtSpace n) : ℚ)) = n * (n + 2) * (n - 2) := by
    have e1 : (2 * (n + 1).choose 2 : ℚ) = (n + 1) * n := by exact_mod_cast c2
    have e2 : (6 * (n + 2).choose 3 : ℚ) = (n + 2) * (n + 1) * n := by exact_mod_cast c3
    have e3 : ((n * (n + 1).choose 2 : ℕ) : ℚ) =
        (((n + 2).choose 3 + n + finrank ℝ (shtSpace n) : ℕ) : ℚ) := by rw [hrn]
    push_cast at e3
    linear_combination (3 * (n : ℚ) / 2) * e1 - (1 / 2) * e2 - 3 * e3
  exact_mod_cast hq

end Count

/-! ### Dikii's canonical form theorem for `n = 3` -/

section Dikii

open scoped Matrix

/-- The three-dimensional Levi-Civita symbol `ε_{ijk}`. -/
def leviCivita (i j k : Fin 3) : ℝ :=
  if (i, j, k) = (0, 1, 2) ∨ (i, j, k) = (1, 2, 0) ∨ (i, j, k) = (2, 0, 1) then 1
  else if (i, j, k) = (0, 2, 1) ∨ (i, j, k) = (2, 1, 0) ∨ (i, j, k) = (1, 0, 2) then -1
  else 0

theorem leviCivita_antisymm_13 (i j k : Fin 3) :
    leviCivita k j i = -leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [leviCivita]

/-- Contraction of a `3 × 3` matrix with the Levi-Civita symbol yields the determinant. -/
theorem sum_leviCivita_mul_det (Q : Matrix (Fin 3) (Fin 3) ℝ) (i j k : Fin 3) :
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
      Q a i * Q b j * Q c k * leviCivita a b c = Q.det * leviCivita i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [leviCivita, Fin.sum_univ_three, Matrix.det_fin_three] <;> ring

/-- Pullback of a dynamical tensor `Γ` under an orthogonal coordinate change `u = Q v`
(`v = Qᵀ u`): `Γ̃_{i,jk} = ∑_{a,b,c} Q_{ai} Q_{bj} Q_{ck} Γ_{a,bc}`. -/
def transformTensor {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Fin n → Fin n → Fin n → ℝ) : Fin n → Fin n → Fin n → ℝ :=
  fun i j k ↦ ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q a i * Q b j * Q c k * Γ a b c

/-- Equivariance of the quadratic vector field under `u = Q v`:
`field (transformTensor Q Γ) v = Qᵀ *ᵥ field Γ (Q *ᵥ v)`. -/
theorem field_transformTensor {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (Γ : Fin n → Fin n → Fin n → ℝ) (v : Fin n → ℝ) :
    field (transformTensor Q Γ) v = Qᵀ *ᵥ field Γ (Q *ᵥ v) := by
  ext i
  simp only [field, transformTensor, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  have h1 : ∀ a b c : Fin n,
      ∑ j : Fin n, ∑ k : Fin n, Q a i * Q b j * Q c k * Γ a b c * v j * v k =
        Q a i * (Γ a b c * (∑ j : Fin n, Q b j * v j) * (∑ k : Fin n, Q c k * v k)) := by
    intro a b c
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ j : Fin n, ∑ k : Fin n,
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q a i * Q b j * Q c k * Γ a b c) * v j * v k =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        ∑ j : Fin n, ∑ k : Fin n, Q a i * Q b j * Q c k * Γ a b c * v j * v k := by
    simp only [Finset.sum_mul]
    calc
      ∑ j : Fin n, ∑ k : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          Q a i * Q b j * Q c k * Γ a b c * v j * v k
        = ∑ j : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ k : Fin n,
            Q a i * Q b j * Q c k * Γ a b c * v j * v k := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ j : Fin n, ∑ k : Fin n,
            Q a i * Q b j * Q c k * Γ a b c * v j * v k := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
  rw [h2]
  simp_rw [h1]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Finset.mul_sum]

/-- Orthogonal coordinate changes preserve systems of hydrodynamic type: if `Qᵀ * Q = 1` and
`Γ ∈ shtSpace n`, then `transformTensor Q Γ ∈ shtSpace n`. -/
theorem transformTensor_mem_shtSpace {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (hQ : Qᵀ * Q = 1) (Γ : Fin n → Fin n → Fin n → ℝ) (hΓ : Γ ∈ shtSpace n) :
    transformTensor Q Γ ∈ shtSpace n := by
  obtain ⟨hs, hc, ht⟩ := hΓ
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  refine ⟨?_, ?_, ?_⟩
  · intro i j k
    simp only [transformTensor]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [hs a c b]; ring
  · intro i j k
    simp only [transformTensor]
    have h2 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q a j * Q b k * Q c i * Γ a b c =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q a i * Q b j * Q c k * Γ b c a := by
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
    have h3 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q a k * Q b i * Q c j * Γ a b c =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q a i * Q b j * Q c k * Γ c a b := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
    rw [h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    linear_combination (Q a i * Q b j * Q c k) * hc a b c
  · intro j
    simp only [traceVec, transformTensor]
    calc
      ∑ l : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, Q a l * Q b j * Q c l * Γ a b c
        = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (∑ l : Fin n, Q a l * Q c l) * (Q b j * Γ a b c) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            (if a = c then (1 : ℝ) else 0) * (Q b j * Γ a b c) := by
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
            Finset.sum_congr rfl fun c _ ↦ ?_
          have hEntry : ∑ l : Fin n, Q a l * Q c l = if a = c then (1 : ℝ) else 0 := by
            have := congr_fun (congr_fun hQQ a) c
            simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
          rw [hEntry]
      _ = ∑ b : Fin n, Q b j * traceVec Γ b := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          simp only [traceVec, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_eq_single a]
          · simp
          · intro c _ hca; simp [Ne.symm hca]
          · simp
      _ = 0 := by simp [ht]

/-- L. A. Dikii's matrix `A_{ik} = ∑_{λ,μ} Γ_{λ, kμ} ε_{iλμ}` (footnote 1 of Obukhov 1969). -/
def dikiiMatrix (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ ∑ l : Fin 3, ∑ m : Fin 3, Γ l k m * leviCivita i l m

/-- For any symmetric `Γ`, Dikii's matrix is traceless: `tr(A) = 0`. -/
theorem dikiiMatrix_trace_zero (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hs : IsSymm Γ) :
    (dikiiMatrix Γ).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag, dikiiMatrix, Matrix.of_apply, Fin.sum_univ_three,
    leviCivita]
  norm_num
  linarith [hs 0 1 2, hs 1 0 2, hs 2 0 1]

/-- For any `Γ ∈ shtSpace 3`, Dikii's matrix is symmetric (`IsHermitian` over `ℝ`). -/
theorem dikiiMatrix_isHermitian (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hΓ : Γ ∈ shtSpace 3) :
    (dikiiMatrix Γ).IsHermitian := by
  obtain ⟨hs, hc, ht⟩ := hΓ
  ext i k
  simp only [Matrix.conjTranspose_apply, star_trivial, dikiiMatrix, Matrix.of_apply]
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2
  simp only [traceVec, Fin.sum_univ_three] at ht0 ht1 ht2
  fin_cases i <;> fin_cases k <;>
    simp only [Fin.sum_univ_three, leviCivita] <;> norm_num
  · linarith [hs 1 1 2, hs 0 0 2, hc 2 1 1, hc 2 0 0, hc 2 2 2, ht2]
  · linarith [hs 2 2 1, hs 0 0 1, hc 1 2 2, hc 1 0 0, hc 1 1 1, ht1]
  · linarith [hs 1 1 2, hs 0 0 2, hc 2 1 1, hc 2 0 0, hc 2 2 2, ht2]
  · linarith [hs 2 2 0, hs 1 1 0, hc 0 2 2, hc 0 1 1, hc 0 0 0, ht0]
  · linarith [hs 2 2 1, hs 0 0 1, hc 1 2 2, hc 1 0 0, hc 1 1 1, ht1]
  · linarith [hs 2 2 0, hs 1 1 0, hc 0 2 2, hc 0 1 1, hc 0 0 0, ht0]

/-- Reconstruction of any `n = 3` S.H.T. tensor from Dikii's matrix `A`:
`Γ_{i,jk} = (1/3) ∑_m (ε_{ijm} A_{mk} + ε_{ikm} A_{mj})`. -/
theorem sht3_eq_from_dikiiMatrix (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hΓ : Γ ∈ shtSpace 3)
    (i j k : Fin 3) :
    Γ i j k = (∑ m : Fin 3, (leviCivita i j m * dikiiMatrix Γ m k +
      leviCivita i k m * dikiiMatrix Γ m j)) / 3 := by
  obtain ⟨hs, hc, ht⟩ := hΓ
  have ht0 := ht 0; have ht1 := ht 1; have ht2 := ht 2
  simp only [traceVec, Fin.sum_univ_three] at ht0 ht1 ht2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [dikiiMatrix, Matrix.of_apply, Fin.sum_univ_three, leviCivita] <;> norm_num <;>
    linarith [
      hs 0 0 1, hs 0 0 2, hs 0 1 2,
      hs 1 0 1, hs 1 0 2, hs 1 1 2,
      hs 2 0 1, hs 2 0 2, hs 2 1 2,
      hc 0 0 0, hc 1 1 1, hc 2 2 2,
      hc 0 1 1, hc 0 2 2, hc 1 0 0, hc 1 2 2, hc 2 0 0, hc 2 1 1,
      hc 0 1 2, hc 0 2 1,
      ht0, ht1, ht2]

/-- If Dikii's matrix of `Γ ∈ shtSpace 3` is diagonal `diag(d)`, then `Γ` is already in
Obukhov's canonical form with `p = (2/3)(d₂ - d₁)`, `q = (2/3)(d₀ - d₂)`, `r = (2/3)(d₁ - d₀)`. -/
theorem sht3_eq_canonical_of_dikiiMatrix_diag (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (hΓ : Γ ∈ shtSpace 3) (d : Fin 3 → ℝ) (hdiag : dikiiMatrix Γ = Matrix.diagonal d) :
    Γ = canonical (2 / 3 * (d 2 - d 1)) (2 / 3 * (d 0 - d 2)) (2 / 3 * (d 1 - d 0)) := by
  funext i j k
  rw [sht3_eq_from_dikiiMatrix Γ hΓ i j k, hdiag]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [canonical, leviCivita, Fin.sum_univ_three, Matrix.diagonal] <;> ring

/-- Contraction of two rows of an orthogonal `3 × 3` matrix with the Levi-Civita symbol. -/
theorem sum_leviCivita_orthog (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1)
    (i a c : Fin 3) :
    ∑ l : Fin 3, ∑ m : Fin 3, Q a l * Q c m * leviCivita i l m =
      Q.det * ∑ r : Fin 3, Q r i * leviCivita r a c := by
  have hQQ : Q * Qᵀ = 1 := mul_eq_one_comm.mp hQ
  have hEntry : ∀ x y : Fin 3, ∑ l : Fin 3, Q x l * Q y l = if x = y then (1 : ℝ) else 0 := by
    intro x y
    have := congr_fun (congr_fun hQQ x) y
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using this
  have hdet2 : Q.det * Q.det = 1 := by
    have h1 := congr_arg Matrix.det hQ
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  have hEps : ∀ l m : Fin 3, leviCivita i l m =
      Q.det * ∑ r : Fin 3, ∑ s : Fin 3, ∑ t : Fin 3,
        Q r i * Q s l * Q t m * leviCivita r s t := by
    intro l m
    rw [sum_leviCivita_mul_det Q i l m, ← mul_assoc, hdet2, one_mul]
  calc
    ∑ l : Fin 3, ∑ m : Fin 3, Q a l * Q c m * leviCivita i l m
      = ∑ l : Fin 3, ∑ m : Fin 3, Q a l * Q c m *
          (Q.det * ∑ r : Fin 3, ∑ s : Fin 3, ∑ t : Fin 3,
            Q r i * Q s l * Q t m * leviCivita r s t) := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hEps l m]
    _ = ∑ l : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3, ∑ t : Fin 3,
          (∑ m : Fin 3, Q c m * Q t m) * (Q.det * Q a l * Q r i * Q s l * leviCivita r s t) := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ l : Fin 3, ∑ r : Fin 3, ∑ s : Fin 3,
          Q.det * Q a l * Q r i * Q s l * leviCivita r s c := by
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦
          Finset.sum_congr rfl fun s _ ↦ ?_
        simp_rw [hEntry c]
        rw [Finset.sum_eq_single c]
        · simp
        · intro t _ htc; simp [Ne.symm htc]
        · simp
    _ = ∑ r : Fin 3, ∑ s : Fin 3,
          (∑ l : Fin 3, Q a l * Q s l) * (Q.det * Q r i * leviCivita r s c) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
    _ = Q.det * ∑ r : Fin 3, Q r i * leviCivita r a c := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp_rw [hEntry a]
        rw [Finset.sum_eq_single a]
        · simp; ring
        · intro s _ hsa; simp [Ne.symm hsa]
        · simp

/-- **Pseudotensor transformation law of Dikii's matrix**: under an orthogonal transformation
`Q` (`Qᵀ * Q = 1`), `A(Γ̃) = (det Q) · Qᵀ A(Γ) Q`. -/
theorem dikiiMatrix_transformTensor (Q : Matrix (Fin 3) (Fin 3) ℝ) (hQ : Qᵀ * Q = 1)
    (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) :
    dikiiMatrix (transformTensor Q Γ) = Q.det • (Qᵀ * dikiiMatrix Γ * Q) := by
  ext i k
  simp only [dikiiMatrix, transformTensor, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply]
  have hswap :
      ∑ l : Fin 3, ∑ m : Fin 3,
          (∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, Q a l * Q b k * Q c m * Γ a b c) *
          leviCivita i l m =
      ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          (Q b k * Γ a b c) * (∑ l : Fin 3, ∑ m : Fin 3, Q a l * Q c m * leviCivita i l m) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ l : Fin 3, ∑ m : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3,
          Q a l * Q b k * Q c m * Γ a b c * leviCivita i l m
        = ∑ l : Fin 3, ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ m : Fin 3,
            Q a l * Q b k * Q c m * Γ a b c * leviCivita i l m := by
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
      _ = ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ l : Fin 3, ∑ m : Fin 3,
            Q b k * Γ a b c * (Q a l * Q c m * leviCivita i l m) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun l _ ↦
            Finset.sum_congr rfl fun m _ ↦ by ring
  rw [hswap]
  simp_rw [sum_leviCivita_orthog Q hQ i]
  simp only [Finset.mul_sum, Finset.sum_mul]
  calc
    ∑ a : Fin 3, ∑ b : Fin 3, ∑ c : Fin 3, ∑ r : Fin 3,
        Q b k * Γ a b c * (Q.det * (Q r i * leviCivita r a c))
      = ∑ b : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3, ∑ r : Fin 3,
          Q b k * Γ a b c * (Q.det * (Q r i * leviCivita r a c)) := by
        rw [Finset.sum_comm]
    _ = ∑ b : Fin 3, ∑ r : Fin 3, ∑ a : Fin 3, ∑ c : Fin 3,
          Q.det * (Q r i * (Γ a b c * leviCivita r a c) * Q b k) := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        conv_lhs =>
          arg 2; ext a
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun a _ ↦
          Finset.sum_congr rfl fun c _ ↦ by ring

/-- **Dikii's canonical form theorem for `n = 3`** (Obukhov 1969, eqs. (13)–(14) and footnote 1):
every three-dimensional system of hydrodynamic type can be transformed by a proper orthogonal
rotation `Q ∈ SO(3)` (`Qᵀ * Q = 1` and `det Q = 1`) into Obukhov's canonical (Euler rigid-body)
form `canonical p q r` with `p + q + r = 0`. -/
theorem dikii_canonical_form (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hΓ : Γ ∈ shtSpace 3) :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (p q r : ℝ),
      Qᵀ * Q = 1 ∧ Q.det = 1 ∧ p + q + r = 0 ∧
      transformTensor Q Γ = canonical p q r := by
  have hA : (dikiiMatrix Γ).IsHermitian := dikiiMatrix_isHermitian Γ hΓ
  let U : Matrix (Fin 3) (Fin 3) ℝ := hA.eigenvectorUnitary
  have hU : Uᵀ * U = 1 := by
    have h1 := Unitary.coe_star_mul_self hA.eigenvectorUnitary
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h1
  have hUdiag : Uᵀ * dikiiMatrix Γ * U = Matrix.diagonal hA.eigenvalues := by
    have h1 := hA.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using h1
  have hUdet2 : U.det * U.det = 1 := by
    have h1 := congr_arg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  have hUdet : U.det = 1 ∨ U.det = -1 := by
    have : (U.det - 1) * (U.det + 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · left; linarith
    · right; linarith
  let Q : Matrix (Fin 3) (Fin 3) ℝ := if U.det = 1 then U else -U
  have hQ : Qᵀ * Q = 1 := by
    dsimp only [Q]
    split_ifs
    · exact hU
    · simp [hU]
  have hQdet : Q.det = 1 := by
    dsimp only [Q]
    split_ifs with h
    · exact h
    · rw [Matrix.det_neg, Fintype.card_fin]
      rcases hUdet with h1 | h1
      · exact absurd h1 h
      · rw [h1]; norm_num
  have hQdiag : Qᵀ * dikiiMatrix Γ * Q = Matrix.diagonal hA.eigenvalues := by
    dsimp only [Q]
    split_ifs
    · exact hUdiag
    · simp [hUdiag]
  let d : Fin 3 → ℝ := hA.eigenvalues
  refine ⟨Q, 2 / 3 * (d 2 - d 1), 2 / 3 * (d 0 - d 2), 2 / 3 * (d 1 - d 0),
    hQ, hQdet, by ring, ?_⟩
  have hΓ' : transformTensor Q Γ ∈ shtSpace 3 := transformTensor_mem_shtSpace Q hQ Γ hΓ
  have hAdiag : dikiiMatrix (transformTensor Q Γ) = Matrix.diagonal d := by
    rw [dikiiMatrix_transformTensor Q hQ Γ, hQdet, one_smul, hQdiag]
  exact sht3_eq_canonical_of_dikiiMatrix_diag (transformTensor Q Γ) hΓ' d hAdiag

/-- The quadratic integral `I_A(u) = ∑_{i,k} A_{ik} u_i u_k` formed from Dikii's matrix
`A = dikiiMatrix Γ`. -/
def dikiiIntegral (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (u : Fin 3 → ℝ) : ℝ :=
  ∑ i : Fin 3, ∑ k : Fin 3, dikiiMatrix Γ i k * u i * u k

/-- In canonical form, `2 I_A(u)` reproduces Obukhov's second integral `I` of eq. (15). -/
theorem dikiiIntegral_canonical (p q r : ℝ) (u : Fin 3 → ℝ) :
    2 * dikiiIntegral (canonical p q r) u =
      (q - r) * u 0 ^ 2 + (r - p) * u 1 ^ 2 + (p - q) * u 2 ^ 2 := by
  simp only [dikiiIntegral, dikiiMatrix, Matrix.of_apply, canonical, leviCivita,
    Fin.sum_univ_three]
  norm_num
  ring

/-- The derivative identity for `dikiiIntegral`: `∑_{i,k} A_{ik} (u̇_i u_k + u_i u̇_k) = 0`. -/
theorem dikiiIntegral_identity (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hΓ : Γ ∈ shtSpace 3)
    (u : Fin 3 → ℝ) :
    ∑ i : Fin 3, ∑ k : Fin 3,
      dikiiMatrix Γ i k * (field Γ u i * u k + u i * field Γ u k) = 0 := by
  have hAsymm : ∀ i k, dikiiMatrix Γ i k = dikiiMatrix Γ k i := by
    intro i k
    have := congr_fun (congr_fun (dikiiMatrix_isHermitian Γ hΓ) k) i
    simpa [Matrix.conjTranspose_apply] using this
  let v : Fin 3 → ℝ := fun m ↦ ∑ k : Fin 3, dikiiMatrix Γ m k * u k
  have hfield : ∀ i : Fin 3, field Γ u i =
      (2 / 3) * ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i j m * u j * v m := by
    intro i
    simp only [field]
    have hstep : ∑ j : Fin 3, ∑ k : Fin 3, Γ i j k * u j * u k =
        ∑ j : Fin 3, ∑ k : Fin 3,
          ((∑ m : Fin 3, (leviCivita i j m * dikiiMatrix Γ m k +
            leviCivita i k m * dikiiMatrix Γ m j)) / 3) * u j * u k := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sht3_eq_from_dikiiMatrix Γ hΓ i j k]
    rw [hstep]
    simp only [v, Finset.mul_sum, Finset.sum_mul, add_mul, div_mul_eq_mul_div,
      Finset.sum_add_distrib, ← Finset.sum_div]
    have hpart1 :
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
            leviCivita i j m * dikiiMatrix Γ m k * u j * u k =
        ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
            leviCivita i j m * u j * (dikiiMatrix Γ m k * u k) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    have hpart2 :
        ∑ j : Fin 3, ∑ k : Fin 3, ∑ m : Fin 3,
            leviCivita i k m * dikiiMatrix Γ m j * u j * u k =
        ∑ j : Fin 3, ∑ m : Fin 3, ∑ k : Fin 3,
            leviCivita i j m * u j * (dikiiMatrix Γ m k * u k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hpart1, hpart2, ← two_mul]
    simp only [Finset.mul_sum]
  have hsum_v : ∑ i : Fin 3, field Γ u i * v i = 0 := by
    simp_rw [hfield]
    have h0 : ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i j m * u j * v m * v i = 0 := by
      set S := ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i j m * u j * v m * v i
      have hneg : S = -S := by
        calc
          S = ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3,
                -(leviCivita m j i * u j * v m * v i) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun m _ ↦ ?_
            rw [leviCivita_antisymm_13 i j m]; ring
          _ = -(∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3,
                leviCivita m j i * u j * v m * v i) := by
            simp [Finset.sum_neg_distrib]
          _ = -S := by
            congr 1
            rw [Finset.sum_comm]
            conv_lhs =>
              arg 2; ext j
              rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun i _ ↦ by ring
      linarith
    calc
      ∑ i : Fin 3, (2 / 3 * ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i j m * u j * v m) * v i
        = 2 / 3 * ∑ i : Fin 3, ∑ j : Fin 3, ∑ m : Fin 3, leviCivita i j m * u j * v m * v i := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
            Finset.sum_congr rfl fun m _ ↦ by ring
      _ = 0 := by rw [h0, mul_zero]
  have h1 : ∑ i : Fin 3, ∑ k : Fin 3, dikiiMatrix Γ i k * (field Γ u i * u k) =
      ∑ i : Fin 3, field Γ u i * v i := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have h2 : ∑ i : Fin 3, ∑ k : Fin 3, dikiiMatrix Γ i k * (u i * field Γ u k) =
      ∑ k : Fin 3, field Γ u k * v k := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [v, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hAsymm i k]; ring
  simp only [mul_add, Finset.sum_add_distrib]
  rw [h1, h2, hsum_v, add_zero]

/-- **Every `n = 3` system of hydrodynamic type has a second independent quadratic integral**:
`dikiiIntegral Γ` is conserved along every solution of `u̇ = field Γ u`, and whenever `Γ ≠ 0`
the matrix `dikiiMatrix Γ` is linearly independent of the energy matrix `1`. -/
theorem sht3_second_integral (Γ : Fin 3 → Fin 3 → Fin 3 → ℝ) (hΓ : Γ ∈ shtSpace 3) :
    (∀ u : ℝ → Fin 3 → ℝ, (∀ t, HasDerivAt u (field Γ (u t)) t) →
      ∀ t, dikiiIntegral Γ (u t) = dikiiIntegral Γ (u 0)) ∧
    (Γ ≠ 0 → ∀ c₁ c₂ : ℝ,
      c₁ • (1 : Matrix (Fin 3) (Fin 3) ℝ) + c₂ • dikiiMatrix Γ = 0 →
      c₁ = 0 ∧ c₂ = 0) := by
  constructor
  · intro u hu t
    have hd : ∀ s, HasDerivAt (fun τ ↦ dikiiIntegral Γ (u τ)) 0 s := by
      intro s
      have hi : ∀ i, HasDerivAt (fun τ ↦ u τ i) (field Γ (u s) i) s :=
        fun i ↦ (hasDerivAt_pi.mp (hu s)) i
      have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin 3, ∑ k : Fin 3,
            dikiiMatrix Γ i k * u τ i * u τ k)
          (∑ i : Fin 3, ∑ k : Fin 3,
            dikiiMatrix Γ i k * (field Γ (u s) i * u s k + u s i * field Γ (u s) k)) s := by
        have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦
            ((hi i).const_mul (dikiiMatrix Γ i k)).mul (hi k)
        convert h using 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
      rw [dikiiIntegral_identity Γ hΓ (u s)] at hsum
      exact hsum
    exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
      (fun s ↦ (hd s).deriv) t 0
  · intro hne c₁ c₂ hlin
    have htr := congr_arg Matrix.trace hlin
    simp only [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Matrix.trace_zero, smul_eq_mul, Nat.cast_ofNat, dikiiMatrix_trace_zero Γ hΓ.1] at htr
    have hc1 : c₁ = 0 := by linarith
    subst hc1
    simp only [zero_smul, zero_add] at hlin
    refine ⟨rfl, ?_⟩
    by_contra hc2
    have hA0 : dikiiMatrix Γ = 0 := by
      ext i k
      have h := congr_fun (congr_fun hlin i) k
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hc2
    apply hne
    funext i j k
    rw [sht3_eq_from_dikiiMatrix Γ hΓ i j k, hA0]
    simp

end Dikii

/-! ### Friedmann–Keller moment chain with Millionshchikov's closure -/

section FriedmannKeller

open scoped Matrix

/-- General quadratic form `Q_σ(u) = ∑_{i,j} σ_{ij} u^i u^j` (eqs. (8), (19)). -/
def quadForm {n : ℕ} (σ : Matrix (Fin n) (Fin n) ℝ) (u : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, σ i j * u i * u j

/-- Obukhov's generalized cyclic condition (10) for a quadratic form `σ`:
`∑_λ (σ_{iλ} Γ^λ_{jk} + σ_{jλ} Γ^λ_{ki} + σ_{kλ} Γ^λ_{ij}) = 0`. -/
def IsCyclicFor {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j k : Fin n, ∑ l : Fin n, (σ i l * Γ l j k + σ j l * Γ l k i + σ k l * Γ l i j) = 0

/-- Derivative identity for a general quadratic form `Q_σ`: if `σ` is symmetric and satisfies
condition (10), then `∑_{i,j} σ_{ij} (u̇^i u^j + u^i u̇^j) = 0` identically. -/
theorem quadForm_identity {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (hσ : σᵀ = σ) (hc : IsCyclicFor Γ σ) (u : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, σ i j * (field Γ u i * u j + u i * field Γ u j) = 0 := by
  have hσs : ∀ i j, σ i j = σ j i := fun i j ↦ by
    have := congr_fun (congr_fun hσ j) i
    simpa [Matrix.transpose_apply] using this
  set S := ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
    σ i l * Γ l j k * (u i * u j * u k) with hS
  have hterm1 : ∑ i : Fin n, ∑ j : Fin n, σ i j * (u i * field Γ u j) = S := by
    simp only [field, Finset.mul_sum, hS]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hterm2 : ∑ i : Fin n, ∑ j : Fin n, σ i j * (field Γ u i * u j) = S := by
    rw [Finset.sum_comm, ← hterm1]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσs i j]; ring
  have h1 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      σ j l * Γ l k i * (u i * u j * u k) = S := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  have h2 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
      σ k l * Γ l i j * (u i * u j * u k) = S := by
    rw [hS]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  have h3 : S +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        σ j l * Γ l k i * (u i * u j * u k) +
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n,
        σ k l * Γ l i j * (u i * u j * u k) = 0 := by
    rw [hS, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hfactor :
        ∑ l : Fin n, (σ i l * Γ l j k * (u i * u j * u k) +
          σ j l * Γ l k i * (u i * u j * u k) +
          σ k l * Γ l i j * (u i * u j * u k)) =
        (∑ l : Fin n, (σ i l * Γ l j k + σ j l * Γ l k i + σ k l * Γ l i j)) *
          (u i * u j * u k) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hfactor, hc i j k, zero_mul]
  have hS0 : S = 0 := by linarith [h1, h2, h3]
  simp only [mul_add, Finset.sum_add_distrib, hterm1, hterm2, hS0, add_zero]

/-- Conservation of a general quadratic form `Q_σ` along solutions of `u̇ = field Γ u`
whenever `σ` is symmetric and satisfies Obukhov's condition (10). -/
theorem quadForm_conserved {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (hσ : σᵀ = σ) (hc : IsCyclicFor Γ σ)
    (u : ℝ → Fin n → ℝ) (hu : ∀ t, HasDerivAt u (field Γ (u t)) t) (t : ℝ) :
    quadForm σ (u t) = quadForm σ (u 0) := by
  have hd : ∀ s, HasDerivAt (fun τ ↦ quadForm σ (u τ)) 0 s := by
    intro s
    have hi : ∀ i, HasDerivAt (fun τ ↦ u τ i) (field Γ (u s) i) s :=
      fun i ↦ (hasDerivAt_pi.mp (hu s)) i
    have hsum : HasDerivAt (fun τ ↦ ∑ i : Fin n, ∑ j : Fin n, σ i j * u τ i * u τ j)
        (∑ i : Fin n, ∑ j : Fin n,
          σ i j * (field Γ (u s) i * u s j + u s i * field Γ (u s) j)) s := by
      have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        HasDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
          ((hi i).const_mul (σ i j)).mul (hi j)
      convert h using 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [quadForm_identity Γ σ hσ hc (u s)] at hsum
    exact hsum
  exact is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt) (fun s ↦ (hd s).deriv) t 0

/-- Liouville stationarity (eq. (17)) for the Gaussian log-density `σ(u) = σ_{λμ} u^λ u^μ`
(eq. (19)): `∑_i u̇^i (∂σ / ∂u^i) = 0`. -/
theorem gaussian_liouville_stationary {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (σ : Matrix (Fin n) (Fin n) ℝ) (hσ : σᵀ = σ) (hc : IsCyclicFor Γ σ) (u : Fin n → ℝ) :
    ∑ i : Fin n, field Γ u i * (2 * ∑ j : Fin n, σ i j * u j) = 0 := by
  have hσs : ∀ i j, σ i j = σ j i := fun i j ↦ by
    have := congr_fun (congr_fun hσ j) i
    simpa [Matrix.transpose_apply] using this
  have hid := quadForm_identity Γ σ hσ hc u
  have h1 : ∑ i : Fin n, ∑ j : Fin n, σ i j * (u i * field Γ u j) =
      ∑ i : Fin n, ∑ j : Fin n, σ i j * (field Γ u i * u j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hσs i j]; ring
  have h2 : ∑ i : Fin n, field Γ u i * (2 * ∑ j : Fin n, σ i j * u j) =
      2 * ∑ i : Fin n, ∑ j : Fin n, σ i j * (field Γ u i * u j) := by
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  simp only [mul_add, Finset.sum_add_distrib, h1] at hid
  rw [h2]; linarith

/-- Left-hand side of the first Friedmann–Keller equation (25) (under `⟨uⁱ⟩ = 0`):
`∑_{λ,μ} Γⁱ_{λμ} B^{λμ}`. -/
def fk1 {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ℝ :=
  ∑ l : Fin n, ∑ m : Fin n, Γ i l m * B l m

/-- Right-hand side of the second Friedmann–Keller equation (26):
`∑_{λ,μ} (Γⁱ_{λμ} B^{λμj} + Γʲ_{λμ} B^{λμi})`. -/
def fk2 {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (B3 : Fin n → Fin n → Fin n → ℝ) (i j : Fin n) : ℝ :=
  ∑ l : Fin n, ∑ m : Fin n, (Γ i l m * B3 l m j + Γ j l m * B3 l m i)

/-- Right-hand side of the third Friedmann–Keller equation (27):
`∑_{λ,μ} (Γⁱ_{λμ} B^{λμjk} + Γʲ_{λμ} B^{λμki} + Γᵏ_{λμ} B^{λμij})`. -/
def fk3 {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (B4 : Fin n → Fin n → Fin n → Fin n → ℝ) (i j k : Fin n) : ℝ :=
  ∑ l : Fin n, ∑ m : Fin n,
    (Γ i l m * B4 l m j k + Γ j l m * B4 l m k i + Γ k l m * B4 l m i j)

/-- Millionshchikov's quasi-normal closure hypothesis (28):
`B^{ijkl} = B^{ij} B^{kl} + B^{ik} B^{jl} + B^{il} B^{jk}`. -/
def millionshchikovB4 {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (i j k l : Fin n) : ℝ :=
  B i j * B k l + B i k * B j l + B i l * B j k

/-- Substituting Millionshchikov's closure (28) into the third Friedmann–Keller equation (27),
using symmetry (5) and eq. (25), reduces the right-hand side to twice the cyclic sum of
`Γⁱ_{λμ} B^{λj} B^{μk}`. -/
theorem fk3_millionshchikov_eq {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ) (hΓs : IsSymm Γ)
    (B : Matrix (Fin n) (Fin n) ℝ) (h1 : ∀ i, fk1 Γ B i = 0) (i j k : Fin n) :
    fk3 Γ (millionshchikovB4 B) i j k =
      2 * (∑ l : Fin n, ∑ m : Fin n, Γ i l m * B l j * B m k +
           ∑ l : Fin n, ∑ m : Fin n, Γ j l m * B l k * B m i +
           ∑ l : Fin n, ∑ m : Fin n, Γ k l m * B l i * B m j) := by
  have hsingle : ∀ a b c : Fin n,
      ∑ l : Fin n, ∑ m : Fin n, Γ a l m * millionshchikovB4 B l m b c =
        2 * ∑ l : Fin n, ∑ m : Fin n, Γ a l m * B l b * B m c := by
    intro a b c
    simp only [millionshchikovB4, mul_add, Finset.sum_add_distrib]
    have ht1 : ∑ l : Fin n, ∑ m : Fin n, Γ a l m * (B l m * B b c) = 0 := by
      have : ∑ l : Fin n, ∑ m : Fin n, Γ a l m * (B l m * B b c) = fk1 Γ B a * B b c := by
        simp only [fk1, Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
      rw [this, h1 a, zero_mul]
    have ht2 : ∑ l : Fin n, ∑ m : Fin n, Γ a l m * (B l b * B m c) =
        ∑ l : Fin n, ∑ m : Fin n, Γ a l m * B l b * B m c := by
      refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    have ht3 : ∑ l : Fin n, ∑ m : Fin n, Γ a l m * (B l c * B m b) =
        ∑ l : Fin n, ∑ m : Fin n, Γ a l m * B l b * B m c := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [hΓs a l m]; ring
    rw [ht1, ht2, ht3]; ring
  simp only [fk3, Finset.sum_add_distrib, hsingle]
  ring

/-- Core algebraic implication of Obukhov's closing theorem: if `B` (symmetric, with symmetric
inverse `σ`) is a stationary solution of (25) and (27) under Millionshchikov's closure (28),
then `σ` satisfies Obukhov's generalized cyclic condition (10). -/
theorem isCyclicFor_of_fk3_millionshchikov {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (hΓs : IsSymm Γ) (B σ : Matrix (Fin n) (Fin n) ℝ) (hBs : Bᵀ = B) (hσB : σ * B = 1)
    (h1 : ∀ i, fk1 Γ B i = 0) (h3 : ∀ i j k, fk3 Γ (millionshchikovB4 B) i j k = 0) :
    IsCyclicFor Γ σ := by
  have hBsymm : ∀ x y, B x y = B y x := fun x y ↦ by
    have := congr_fun (congr_fun hBs y) x
    simpa [Matrix.transpose_apply] using this
  have hσB_entry : ∀ a l : Fin n, ∑ j : Fin n, σ a j * B l j = if a = l then (1 : ℝ) else 0 := by
    intro a l
    have h := congr_fun (congr_fun hσB a) l
    simp only [Matrix.mul_apply, Matrix.one_apply] at h
    rw [← h]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [hBsymm l j]
  have hcontract : ∀ a b c : Fin n,
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        σ a i * σ b j * σ c k * (∑ l : Fin n, ∑ m : Fin n, Γ i l m * B l j * B m k) =
      ∑ i : Fin n, σ a i * Γ i b c := by
    intro a b c
    calc
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
          σ a i * σ b j * σ c k * (∑ l : Fin n, ∑ m : Fin n, Γ i l m * B l j * B m k)
        = ∑ i : Fin n, ∑ l : Fin n, ∑ m : Fin n,
            σ a i * Γ i l m * (∑ j : Fin n, σ b j * B l j) * (∑ k : Fin n, σ c k * B m k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner : ∀ l m : Fin n,
              ∑ j : Fin n, ∑ k : Fin n, σ a i * σ b j * σ c k * (Γ i l m * B l j * B m k) =
                σ a i * Γ i l m * (∑ j : Fin n, σ b j * B l j) * (∑ k : Fin n, σ c k * B m k) := by
            intro l m
            simp only [Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
          simp_rw [← hinner]
          simp only [Finset.mul_sum]
          calc
            ∑ j : Fin n, ∑ k : Fin n, ∑ l : Fin n, ∑ m : Fin n,
                σ a i * σ b j * σ c k * (Γ i l m * B l j * B m k)
              = ∑ j : Fin n, ∑ l : Fin n, ∑ m : Fin n, ∑ k : Fin n,
                  σ a i * σ b j * σ c k * (Γ i l m * B l j * B m k) := by
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.sum_comm]
            _ = ∑ l : Fin n, ∑ m : Fin n, ∑ j : Fin n, ∑ k : Fin n,
                  σ a i * σ b j * σ c k * (Γ i l m * B l j * B m k) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun l _ ↦ ?_
                rw [Finset.sum_comm]
      _ = ∑ i : Fin n, σ a i * Γ i b c := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp_rw [hσB_entry]
          rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single c]
            · simp
            · intro m _ hmc; simp [Ne.symm hmc]
            · simp
          · intro l _ hlb
            refine Finset.sum_eq_zero fun m _ ↦ ?_
            simp [Ne.symm hlb]
          · simp
  intro a b c
  have hcyc : ∀ i j k : Fin n,
      ∑ l : Fin n, ∑ m : Fin n, Γ i l m * B l j * B m k +
      ∑ l : Fin n, ∑ m : Fin n, Γ j l m * B l k * B m i +
      ∑ l : Fin n, ∑ m : Fin n, Γ k l m * B l i * B m j = 0 := by
    intro i j k
    have := h3 i j k
    rw [fk3_millionshchikov_eq Γ hΓs B h1 i j k] at this
    linarith
  have hsum0 : ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      σ a i * σ b j * σ c k *
        (∑ l : Fin n, ∑ m : Fin n, Γ i l m * B l j * B m k +
         ∑ l : Fin n, ∑ m : Fin n, Γ j l m * B l k * B m i +
         ∑ l : Fin n, ∑ m : Fin n, Γ k l m * B l i * B m j) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hcyc i j k, mul_zero]
  simp only [mul_add, Finset.sum_add_distrib] at hsum0
  have hp2 :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        σ a i * σ b j * σ c k * (∑ l : Fin n, ∑ m : Fin n, Γ j l m * B l k * B m i) =
      ∑ j : Fin n, σ b j * Γ j c a := by
    rw [← hcontract b c a]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  have hp3 :
      ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
        σ a i * σ b j * σ c k * (∑ l : Fin n, ∑ m : Fin n, Γ k l m * B l i * B m j) =
      ∑ k : Fin n, σ c k * Γ k a b := by
    rw [← hcontract c a b]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hcontract a b c, hp2, hp3] at hsum0
  simpa only [Finset.sum_add_distrib] using hsum0

/-- **Obukhov's closing theorem (part 1: exact quadratic integral and stationary Gaussian)**:
for any stationary solution `B` (symmetric, with symmetric inverse `σ`) of the Friedmann–Keller
equations (25) and (27) closed by Millionshchikov's hypothesis (28), the inverse matrix `σ`
satisfies the cyclic condition (10), the quadratic form `σ(u) = σ_{λμ} u^λ u^μ` is an exact
integral of motion, and the corresponding Gaussian distribution is stationary under the
Liouville equation (17). -/
theorem millionshchikov_stationary_integral {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (hΓs : IsSymm Γ) (B σ : Matrix (Fin n) (Fin n) ℝ) (hBs : Bᵀ = B) (hσs : σᵀ = σ)
    (hσB : σ * B = 1) (h1 : ∀ i, fk1 Γ B i = 0)
    (h3 : ∀ i j k, fk3 Γ (millionshchikovB4 B) i j k = 0) :
    IsCyclicFor Γ σ ∧
    (∀ u : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (field Γ (u t)) t) →
      ∀ t, quadForm σ (u t) = quadForm σ (u 0)) ∧
    (∀ u : Fin n → ℝ, ∑ i : Fin n, field Γ u i * (2 * ∑ j : Fin n, σ i j * u j) = 0) := by
  have hc := isCyclicFor_of_fk3_millionshchikov Γ hΓs B σ hBs hσB h1 h3
  exact ⟨hc, fun u hu t ↦ quadForm_conserved Γ σ hσs hc u hu t,
    fun u ↦ gaussian_liouville_stationary Γ σ hσs hc u⟩

/-- **Converse for systems of hydrodynamic type**: if `Γ ∈ shtSpace n` and `σ = B⁻¹` defines a
symmetric quadratic integral of motion (`IsCyclicFor Γ σ`), then `B` automatically satisfies
the stationary Friedmann–Keller equations (25) and (27) under Millionshchikov's closure (28). -/
theorem sht_integral_gives_millionshchikov_stationary {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (hΓ : Γ ∈ shtSpace n) (B σ : Matrix (Fin n) (Fin n) ℝ) (hBs : Bᵀ = B) (hσs : σᵀ = σ)
    (hσB : σ * B = 1) (hc : IsCyclicFor Γ σ) :
    (∀ i, fk1 Γ B i = 0) ∧ (∀ i j k, fk3 Γ (millionshchikovB4 B) i j k = 0) := by
  obtain ⟨hΓs, _, hΓt⟩ := hΓ
  have hBσ : B * σ = 1 := mul_eq_one_comm.mp hσB
  have hBsymm : ∀ x y, B x y = B y x := fun x y ↦ by
    have := congr_fun (congr_fun hBs y) x
    simpa [Matrix.transpose_apply] using this
  have hσsymm : ∀ x y, σ x y = σ y x := fun x y ↦ by
    have := congr_fun (congr_fun hσs y) x
    simpa [Matrix.transpose_apply] using this
  have hBσ_entry : ∀ i l : Fin n, ∑ a : Fin n, B i a * σ a l = if i = l then (1 : ℝ) else 0 := by
    intro i l
    have h := congr_fun (congr_fun hBσ i) l
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have h1 : ∀ i, fk1 Γ B i = 0 := by
    intro i
    have hsum0 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        B i a * B b c *
          (∑ l : Fin n, (σ a l * Γ l b c + σ b l * Γ l c a + σ c l * Γ l a b)) = 0 := by
      refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
        Finset.sum_eq_zero fun c _ ↦ ?_
      rw [hc a b c, mul_zero]
    simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at hsum0
    have ht1 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
        B i a * B b c * (σ a l * Γ l b c) = fk1 Γ B i := by
      calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n, B i a * B b c * (σ a l * Γ l b c)
          = ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
              (∑ a : Fin n, B i a * σ a l) * (Γ l b c * B b c) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ = ∑ b : Fin n, ∑ c : Fin n, Γ i b c * B b c := by
            refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
            simp_rw [hBσ_entry]
            rw [Finset.sum_eq_single i]
            · simp
            · intro l _ hli; simp [Ne.symm hli]
            · simp
        _ = fk1 Γ B i := rfl
    have ht2 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
        B i a * B b c * (σ b l * Γ l c a) = 0 := by
      calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n, B i a * B b c * (σ b l * Γ l c a)
          = ∑ a : Fin n, B i a * ∑ c : Fin n, ∑ l : Fin n,
              (∑ b : Fin n, B c b * σ b l) * Γ l c a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [hBsymm b c]; ring
        _ = ∑ a : Fin n, B i a * traceVec Γ a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 1
            simp only [traceVec]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp_rw [hBσ_entry]
            rw [Finset.sum_eq_single c]
            · simp [hΓs c c a]
            · intro l _ hlc; simp [Ne.symm hlc]
            · simp
        _ = 0 := by simp [hΓt]
    have ht3 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
        B i a * B b c * (σ c l * Γ l a b) = 0 := by
      calc
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n, B i a * B b c * (σ c l * Γ l a b)
          = ∑ a : Fin n, B i a * ∑ b : Fin n, ∑ l : Fin n,
              (∑ c : Fin n, B b c * σ c l) * Γ l a b := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ ?_
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ ↦ by ring
        _ = ∑ a : Fin n, B i a * traceVec Γ a := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 1
            simp only [traceVec]
            refine Finset.sum_congr rfl fun b _ ↦ ?_
            simp_rw [hBσ_entry]
            rw [Finset.sum_eq_single b]
            · simp
            · intro l _ hlb; simp [Ne.symm hlb]
            · simp
        _ = 0 := by simp [hΓt]
    linarith [hsum0, ht1, ht2, ht3]
  refine ⟨h1, fun i j k ↦ ?_⟩
  rw [fk3_millionshchikov_eq Γ hΓs B h1 i j k]
  have hsum0 : ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
      B i a * B j b * B k c *
        (∑ l : Fin n, (σ a l * Γ l b c + σ b l * Γ l c a + σ c l * Γ l a b)) = 0 := by
    refine Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun b _ ↦
      Finset.sum_eq_zero fun c _ ↦ ?_
    rw [hc a b c, mul_zero]
  simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib] at hsum0
  have hpart : ∀ x y z : Fin n,
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
        B x a * B y b * B z c * (σ a l * Γ l b c) =
      ∑ b : Fin n, ∑ c : Fin n, Γ x b c * B b y * B c z := by
    intro x y z
    calc
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n, B x a * B y b * B z c * (σ a l * Γ l b c)
        = ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
            (∑ a : Fin n, B x a * σ a l) * (Γ l b c * B b y * B c z) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hBsymm y b, hBsymm z c]; ring
      _ = ∑ b : Fin n, ∑ c : Fin n, Γ x b c * B b y * B c z := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
          simp_rw [hBσ_entry]
          rw [Finset.sum_eq_single x]
          · simp
          · intro l _ hlx; simp [Ne.symm hlx]
          · simp
  have hp2 :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
        B i a * B j b * B k c * (σ b l * Γ l c a) =
      ∑ c : Fin n, ∑ a : Fin n, Γ j c a * B c k * B a i := by
    rw [← hpart j k i]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun a _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  have hp3 :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ l : Fin n,
        B i a * B j b * B k c * (σ c l * Γ l a b) =
      ∑ a : Fin n, ∑ b : Fin n, Γ k a b * B a i * B b j := by
    rw [← hpart k i j]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦
      Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hpart i j k, hp2, hp3] at hsum0
  linarith

/-- Centered Gaussian moment tensor `G_B(v₀, …, v_{m-1})` of any order `m`, defined by the
Wick / Isserlis pairing recurrence. -/
def gaussianMoment {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {m : ℕ}, (Fin m → Fin n) → ℝ
  | 0, _ => 1
  | 1, _ => 0
  | _ + 2, v =>
      ∑ s : Fin (_ + 1), B (v 0) (v s.succ) *
        gaussianMoment B (fun t ↦ v (s.succAbove t).succ)

/-- All odd-order centered Gaussian moments vanish (including `B^{ijk} = 0`). -/
theorem gaussianMoment_odd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {m : ℕ}, Odd m → ∀ v : Fin m → Fin n, gaussianMoment B v = 0
  | 0, h, _ => by simp at h
  | 1, _, _ => rfl
  | k + 2, h, v => by
      have hk : Odd k := by
        rcases h with ⟨r, hr⟩
        exact ⟨r - 1, by omega⟩
      simp only [gaussianMoment]
      refine Finset.sum_eq_zero fun s _ ↦ ?_
      rw [gaussianMoment_odd B hk, mul_zero]

/-- The 2nd Gaussian moment equals `B`. -/
theorem gaussianMoment_two {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    gaussianMoment B ![i, j] = B i j := by
  simp [gaussianMoment]

/-- The 3rd Gaussian moment vanishes. -/
theorem gaussianMoment_three {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j k : Fin n) :
    gaussianMoment B ![i, j, k] = 0 :=
  gaussianMoment_odd B ⟨1, rfl⟩ ![i, j, k]

/-- The 4th Gaussian moment satisfies Millionshchikov's relation (28). -/
theorem gaussianMoment_four {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (i j k l : Fin n) :
    gaussianMoment B ![i, j, k, l] = millionshchikovB4 B i j k l := by
  simp [gaussianMoment, millionshchikovB4, Fin.sum_univ_three, Fin.succAbove]

/-- Two injections `Fin k → Fin m` with the same range differ by a permutation of `Fin k`. -/
theorem exists_perm_of_range_eq {k m : ℕ} {f g : Fin k → Fin m}
    (hf : Function.Injective f)
    (hr : Set.range f = Set.range g) :
    ∃ ρ : Equiv.Perm (Fin k), f = g ∘ ρ := by
  have hmem : ∀ i : Fin k, ∃ j : Fin k, g j = f i := fun i ↦ by
    have : f i ∈ Set.range g := hr ▸ ⟨i, rfl⟩
    exact this
  choose r hr_eq using hmem
  have hr_inj : Function.Injective r := by
    intro i₁ i₂ h
    apply hf
    rw [← hr_eq i₁, ← hr_eq i₂, h]
  refine ⟨Equiv.ofBijective r (Finite.injective_iff_bijective.mp hr_inj), ?_⟩
  funext i
  exact (hr_eq i).symm

/-- `Finset.orderEmbOfFin` depends only on the underlying finset. -/
theorem orderEmbOfFin_eq_of_eq {α : Type*} [LinearOrder α] {k : ℕ}
    {s t : Finset α} (h : s = t) (hs : s.card = k) (ht : t.card = k) :
    s.orderEmbOfFin hs = t.orderEmbOfFin ht := by
  subst h; rfl

/-- Every centered Gaussian moment tensor `gaussianMoment B` is totally symmetric under
permutations of its indices whenever `B` is symmetric. -/
theorem gaussianMoment_perm {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hBs : Bᵀ = B) :
    ∀ {m : ℕ} (v : Fin m → Fin n) (π : Equiv.Perm (Fin m)),
      gaussianMoment B (v ∘ π) = gaussianMoment B v := by
  have hBsymm : ∀ x y, B x y = B y x := fun x y ↦ by
    have := congr_fun (congr_fun hBs y) x
    simpa [Matrix.transpose_apply] using this
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => intro v π; rfl
    | 1 => intro v π; rfl
    | k + 2 =>
      -- Step 1: permutations fixing 0
      have hfix0 : ∀ (v : Fin (k + 2) → Fin n) (π : Equiv.Perm (Fin (k + 2))),
          π 0 = 0 → gaussianMoment B (v ∘ π) = gaussianMoment B v := by
        intro v π hπ0
        have hne0 : ∀ s : Fin (k + 1), π s.succ ≠ 0 := by
          intro s h
          have := π.injective (h.trans hπ0.symm)
          exact Fin.succ_ne_zero s this
        let τFun : Fin (k + 1) → Fin (k + 1) := fun s ↦ (π s.succ).pred (hne0 s)
        have hτ_succ : ∀ s : Fin (k + 1), (τFun s).succ = π s.succ :=
          fun s ↦ Fin.succ_pred (π s.succ) (hne0 s)
        have hτ_inj : Function.Injective τFun := by
          intro s₁ s₂ h
          have : π s₁.succ = π s₂.succ := by rw [← hτ_succ s₁, ← hτ_succ s₂, h]
          exact Fin.succ_injective _ (π.injective this)
        let τ : Equiv.Perm (Fin (k + 1)) :=
          Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
        simp only [gaussianMoment, Function.comp_apply, hπ0]
        conv_rhs => rw [← Equiv.sum_comp τ]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hsucc : (τ s).succ = π s.succ := hτ_succ s
        rw [hsucc]
        congr 1
        let f : Fin k → Fin (k + 2) := fun t ↦ π (s.succAbove t).succ
        let g : Fin k → Fin (k + 2) := fun t ↦ ((τ s).succAbove t).succ
        have hf : Function.Injective f :=
          π.injective.comp ((Fin.succ_injective _).comp s.succAbove_right_injective)
        have hrange : Set.range f = Set.range g := by
          ext x
          simp only [Set.mem_range, f, g]
          constructor
          · rintro ⟨t, rfl⟩
            have hx0 : π (s.succAbove t).succ ≠ 0 := hne0 (s.succAbove t)
            have hxs : (π (s.succAbove t).succ).pred hx0 ≠ τ s := by
              intro heq
              have : π (s.succAbove t).succ = π s.succ := by
                rw [← hsucc, ← heq, Fin.succ_pred]
              exact s.succAbove_ne t (Fin.succ_injective _ (π.injective this))
            obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hxs
            exact ⟨u, by rw [hu, Fin.succ_pred]⟩
          · rintro ⟨u, rfl⟩
            have hy0 : π.symm ((τ s).succAbove u).succ ≠ 0 := by
              intro h
              have := congr_arg π h
              rw [π.apply_symm_apply, hπ0] at this
              exact Fin.succ_ne_zero _ this
            have hys : (π.symm ((τ s).succAbove u).succ).pred hy0 ≠ s := by
              intro heq
              have h1 : π.symm ((τ s).succAbove u).succ = s.succ := by
                have := congr_arg Fin.succ heq
                rwa [Fin.succ_pred] at this
              have h2 := congr_arg π h1
              rw [π.apply_symm_apply, ← hsucc] at h2
              exact (τ s).succAbove_ne u (Fin.succ_injective _ h2)
            obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hys
            refine ⟨t, ?_⟩
            rw [ht, Fin.succ_pred, π.apply_symm_apply]
        obtain ⟨ρ, hρ⟩ := exists_perm_of_range_eq hf hrange
        have hcomp : (fun t ↦ v (f t)) = (fun t ↦ v (g t)) ∘ ρ := by
          funext t; simp [hρ]
        exact hcomp ▸ ih k (by omega) (fun t ↦ v (g t)) ρ
      -- Step 2: swapping 0 and 1
      have hswap01 : ∀ v : Fin (k + 2) → Fin n,
          gaussianMoment B (v ∘ Equiv.swap (0 : Fin (k + 2)) 1) = gaussianMoment B v := by
        intro v
        match k with
        | 0 =>
          change ∑ s : Fin 1, B (v (Equiv.swap (0 : Fin 2) 1 0))
              (v (Equiv.swap (0 : Fin 2) 1 s.succ)) * 1 =
            ∑ s : Fin 1, B (v 0) (v s.succ) * 1
          rw [Fin.sum_univ_one, Fin.sum_univ_one]
          have h01 : (0 : Fin 1).succ = (1 : Fin 2) := rfl
          simp only [h01, Equiv.swap_apply_left, Equiv.swap_apply_right, mul_one]
          exact hBsymm (v 1) (v 0)
        | 1 =>
          rw [gaussianMoment_odd B ⟨1, rfl⟩, gaussianMoment_odd B ⟨1, rfl⟩]
        | k' + 2 =>
          have hsz : ∀ (m : ℕ) (p : Fin (m + 1)), p.succ.succAbove 0 = 0 := by
            intro m p; simp [Fin.succAbove]
          have hss : ∀ (m : ℕ) (p : Fin (m + 1)) (q : Fin m),
              p.succ.succAbove q.succ = (p.succAbove q).succ := by
            intro m p q
            simp only [Fin.succAbove, Fin.castSucc_succ, Fin.succ_lt_succ_iff]
            split_ifs <;> rfl
          -- Expand both sides by splitting s = 0 vs s = s'.succ
          have hexpand : ∀ w : Fin (k' + 4) → Fin n,
              gaussianMoment B w =
                B (w 0) (w 1) * gaussianMoment B (fun t : Fin (k' + 2) ↦ w t.succ.succ) +
                ∑ p : Fin (k' + 2), ∑ q : Fin (k' + 1),
                  B (w 0) (w p.succ.succ) * B (w 1) (w (p.succAbove q).succ.succ) *
                    gaussianMoment B
                      (fun u : Fin k' ↦ w (p.succAbove (q.succAbove u)).succ.succ) := by
            intro w
            rw [gaussianMoment, Fin.sum_univ_succ]
            refine congrArg₂ (· + ·) ?_ ?_
            · simp [Fin.succAbove]
            · refine Finset.sum_congr rfl fun p _ ↦ ?_
              have hinner :
                  gaussianMoment B (fun t : Fin (k' + 2) ↦ w (p.succ.succAbove t).succ) =
                  ∑ q : Fin (k' + 1),
                    B (w 1) (w (p.succAbove q).succ.succ) *
                      gaussianMoment B (fun u : Fin k' ↦
                        w (p.succAbove (q.succAbove u)).succ.succ) := by
                rw [gaussianMoment]
                refine Finset.sum_congr rfl fun q _ ↦ ?_
                have h0 : p.succ.succAbove 0 = 0 := hsz (k' + 1) p
                have hq : p.succ.succAbove q.succ = (p.succAbove q).succ := hss (k' + 1) p q
                rw [h0, hq]
                congr 1
                congr 1
                funext u
                rw [hss (k' + 1) p (q.succAbove u)]
              rw [hinner, Finset.mul_sum]
              refine Finset.sum_congr rfl fun q _ ↦ by ring
          rw [hexpand (v ∘ Equiv.swap 0 1), hexpand v]
          refine congrArg₂ (· + ·) ?_ ?_
          · simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
            have htail : (fun t : Fin (k' + 2) ↦ v (Equiv.swap (0 : Fin (k' + 4)) 1 t.succ.succ)) =
                (fun t : Fin (k' + 2) ↦ v t.succ.succ) := by
              funext t
              rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
                intro h; exact Fin.succ_ne_zero t (Fin.succ_injective _ h))]
            rw [htail, hBsymm (v 1) (v 0)]
          · have hne01 : ∀ x : Fin (k' + 2),
                Equiv.swap (0 : Fin (k' + 4)) 1 x.succ.succ = x.succ.succ := fun x ↦
              Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
                intro h; exact Fin.succ_ne_zero x (Fin.succ_injective _ h))
            let P : Finset (Fin (k' + 2) × Fin (k' + 2)) :=
              Finset.univ.filter fun x ↦ x.1 ≠ x.2
            let S2 (a b : Fin (k' + 2)) : Finset (Fin (k' + 2)) :=
              (Finset.univ.erase a).erase b
            have hcard : ∀ x ∈ P, (S2 x.1 x.2).card = k' := by
              intro x hx
              simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hx
              simp only [S2]
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hx.symm, Finset.mem_univ _⟩),
                Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
              omega
            have hmemP : ∀ pq : Fin (k' + 2) × Fin (k' + 1),
                (pq.1, pq.1.succAbove pq.2) ∈ P := fun pq ↦ by
              simp [P, Ne.symm (pq.1.succAbove_ne pq.2)]
            have htoP : ∀ f : Fin (k' + 2) → Fin (k' + 2) → ℝ,
                ∑ p : Fin (k' + 2), ∑ q : Fin (k' + 1),
                    f p (p.succAbove q) *
                      gaussianMoment B
                        (fun u : Fin k' ↦ v (p.succAbove (q.succAbove u)).succ.succ) =
                ∑ x ∈ P.attach,
                    f x.1.1 x.1.2 *
                      gaussianMoment B (fun u : Fin k' ↦
                        v (((S2 x.1.1 x.1.2).orderEmbOfFin (hcard x.1 x.2) u).succ.succ)) := by
              intro f
              rw [← Finset.sum_product']
              refine Finset.sum_nbij'
                (fun pq : Fin (k' + 2) × Fin (k' + 1) ↦
                  ⟨(pq.1, pq.1.succAbove pq.2), hmemP pq⟩)
                (fun x ↦ (x.1.1, Classical.choose (Fin.exists_succAbove_eq
                  (show x.1.2 ≠ x.1.1 from (Finset.mem_filter.mp x.2).2.symm))))
                (fun _ _ ↦ Finset.mem_univ _)
                (fun _ _ ↦ Finset.mem_univ _)
                (fun pq _ ↦ Prod.ext rfl (pq.1.succAbove_right_injective
                  (Classical.choose_spec (Fin.exists_succAbove_eq
                    (show pq.1.succAbove pq.2 ≠ pq.1 from pq.1.succAbove_ne pq.2)))))
                (fun x _ ↦ Subtype.ext (Prod.ext rfl
                  (Classical.choose_spec (Fin.exists_succAbove_eq
                    (show x.1.2 ≠ x.1.1 from (Finset.mem_filter.mp x.2).2.symm)))))
                (fun pq _ ↦ by
                  congr 1
                  let g1 : Fin k' → Fin (k' + 2) := fun u ↦ pq.1.succAbove (pq.2.succAbove u)
                  let g2 : Fin k' → Fin (k' + 2) :=
                    fun u ↦ (S2 pq.1 (pq.1.succAbove pq.2)).orderEmbOfFin
                      (hcard (pq.1, pq.1.succAbove pq.2) (hmemP pq)) u
                  have hg1 : Function.Injective g1 :=
                    pq.1.succAbove_right_injective.comp pq.2.succAbove_right_injective
                  have hr : Set.range g1 = Set.range g2 := by
                    ext y
                    rw [show Set.range g2 = (S2 pq.1 (pq.1.succAbove pq.2) : Set (Fin (k' + 2))) by
                      exact Finset.range_orderEmbOfFin _ _]
                    simp only [Set.mem_range, Finset.mem_coe, S2, Finset.mem_erase,
                      Finset.mem_univ, and_true, g1]
                    constructor
                    · rintro ⟨u, rfl⟩
                      exact ⟨fun h ↦ pq.2.succAbove_ne u (pq.1.succAbove_right_injective h),
                        pq.1.succAbove_ne _⟩
                    · rintro ⟨hy2, hy1⟩
                      obtain ⟨w, rfl⟩ := Fin.exists_succAbove_eq hy1
                      have hw : w ≠ pq.2 := fun h ↦ hy2 (congr_arg _ h)
                      obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hw
                      exact ⟨u, rfl⟩
                  obtain ⟨ρ, hρ⟩ := exists_perm_of_range_eq hg1 hr
                  have hcomp : (fun u ↦ v (g1 u).succ.succ) = (fun u ↦ v (g2 u).succ.succ) ∘ ρ := by
                    funext u; simp [hρ]
                  exact hcomp ▸ ih k' (by omega) (fun u ↦ v (g2 u).succ.succ) ρ)
            simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
              hne01]
            rw [htoP (fun a b ↦ B (v 1) (v a.succ.succ) * B (v 0) (v b.succ.succ)),
              htoP (fun a b ↦ B (v 0) (v a.succ.succ) * B (v 1) (v b.succ.succ))]
            refine Finset.sum_nbij'
              (fun x ↦ ⟨(x.1.2, x.1.1), by
                have hx := (Finset.mem_filter.mp x.2).2
                simp [P, hx.symm]⟩)
              (fun x ↦ ⟨(x.1.2, x.1.1), by
                have hx := (Finset.mem_filter.mp x.2).2
                simp [P, hx.symm]⟩)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ ↦ Finset.mem_univ _)
              (fun x _ ↦ by ext <;> rfl)
              (fun x _ ↦ by ext <;> rfl)
              (fun x _ ↦ by
                have hS2 : S2 x.1.1 x.1.2 = S2 x.1.2 x.1.1 := by
                  ext y; simp only [S2, Finset.mem_erase]; tauto
                have hmul : B (v 1) (v x.1.1.succ.succ) * B (v 0) (v x.1.2.succ.succ) =
                    B (v 0) (v x.1.2.succ.succ) * B (v 1) (v x.1.1.succ.succ) := mul_comm _ _
                rw [hmul]
                congr 1
                congr 1
                funext u
                congr 3
                exact congr_fun (congr_arg DFunLike.coe (orderEmbOfFin_eq_of_eq hS2 _ _)) u)
      -- Step 3: arbitrary permutation π
      intro v π
      by_cases h0 : π 0 = 0
      · exact hfix0 v π h0
      · let τ₁ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 1 (π 0)
        have hτ₁0 : τ₁ 0 = 0 :=
          Equiv.swap_apply_of_ne_of_ne Fin.zero_ne_one (Ne.symm h0)
        let τ₂ : Equiv.Perm (Fin (k + 2)) := Equiv.swap 0 1 * τ₁.symm * π
        have hτ₂0 : τ₂ 0 = 0 := by
          simp [τ₂, τ₁]
        have hfac : v ∘ π = ((v ∘ τ₁) ∘ Equiv.swap 0 1) ∘ τ₂ := by
          funext i
          simp [τ₂]
        rw [hfac, hfix0 _ τ₂ hτ₂0, hswap01 (v ∘ τ₁), hfix0 v τ₁ hτ₁0]

/-- Right-hand side of the general `(m + 1)`-th order Friedmann–Keller moment equation:
`∑_{r=0}^m ∑_{a,b} Γ^{v_r}_{ab} M(a, b, v₀, …, v̂_r, …, v_m)`. -/
def fkChainRHS {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (M : ∀ {k : ℕ}, (Fin k → Fin n) → ℝ) {m : ℕ} (v : Fin (m + 1) → Fin n) : ℝ :=
  ∑ r : Fin (m + 1), ∑ a : Fin n, ∑ b : Fin n,
    Γ (v r) a b * M (Fin.cons a (Fin.cons b (v ∘ r.succAbove)))

/-- **Obukhov's closing theorem (part 2: exact stationary solution of the entire Friedmann–Keller
chain)**: any symmetric stationary solution `B` of (25) and (27) under Millionshchikov's closure
(28) generates an exact stationary solution of the entire infinite Friedmann–Keller chain via
the centered Gaussian moment tensors `gaussianMoment B`. All odd moments vanish (including
`B^{ijk} = 0`), the 2nd moments equal `B`, the 4th moments satisfy (28), every moment tensor is
totally symmetric, and `fkChainRHS Γ (gaussianMoment B) v = 0` at every order `m + 1`. -/
theorem millionshchikov_exact_gaussian_chain {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (hΓs : IsSymm Γ) (B : Matrix (Fin n) (Fin n) ℝ) (hBs : Bᵀ = B)
    (h1 : ∀ i, fk1 Γ B i = 0) (h3 : ∀ i j k, fk3 Γ (millionshchikovB4 B) i j k = 0) :
    (∀ {m : ℕ}, Odd m → ∀ v : Fin m → Fin n, gaussianMoment B v = 0) ∧
    (∀ i j, gaussianMoment B ![i, j] = B i j) ∧
    (∀ i j k l, gaussianMoment B ![i, j, k, l] = millionshchikovB4 B i j k l) ∧
    (∀ {m : ℕ} (v : Fin m → Fin n) (π : Equiv.Perm (Fin m)),
      gaussianMoment B (v ∘ π) = gaussianMoment B v) ∧
    (∀ {m : ℕ} (v : Fin (m + 1) → Fin n), fkChainRHS Γ (gaussianMoment B) v = 0) := by
  refine ⟨fun h v ↦ gaussianMoment_odd B h v,
    gaussianMoment_two B,
    gaussianMoment_four B,
    fun v π ↦ gaussianMoment_perm B hBs v π,
    ?_⟩
  intro m v
  match m with
  | 0 =>
    simp only [fkChainRHS]
    rw [Fin.sum_univ_one]
    have hcons : ∀ a b : Fin n,
        Fin.cons a (Fin.cons b (v ∘ (0 : Fin 1).succAbove)) = ![a, b] := by
      intro a b; ext x; fin_cases x <;> rfl
    simp_rw [hcons, gaussianMoment_two]
    exact h1 (v 0)
  | 1 =>
    simp only [fkChainRHS]
    refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun a _ ↦
      Finset.sum_eq_zero fun b _ ↦ ?_
    rw [gaussianMoment_odd B ⟨1, rfl⟩, mul_zero]
  | k + 2 =>
    -- Expand the Gaussian moment of order k + 4 along its first two arguments a, b
    have hsz : ∀ (m : ℕ) (p : Fin (m + 1)), p.succ.succAbove 0 = 0 := by
      intro m p; simp [Fin.succAbove]
    have hss : ∀ (m : ℕ) (p : Fin (m + 1)) (q : Fin m),
        p.succ.succAbove q.succ = (p.succAbove q).succ := by
      intro m p q
      simp only [Fin.succAbove, Fin.castSucc_succ, Fin.succ_lt_succ_iff]
      split_ifs <;> rfl
    have hexp : ∀ (r : Fin (k + 3)) (a b : Fin n),
        gaussianMoment B (Fin.cons a (Fin.cons b (v ∘ r.succAbove))) =
          B a b * gaussianMoment B (v ∘ r.succAbove) +
          ∑ s : Fin (k + 2), ∑ t : Fin (k + 1),
            B a (v (r.succAbove s)) * B b (v (r.succAbove (s.succAbove t))) *
              gaussianMoment B (fun u : Fin k ↦ v (r.succAbove (s.succAbove (t.succAbove u)))) := by
      intro r a b
      let w : Fin (k + 4) → Fin n := Fin.cons a (Fin.cons b (v ∘ r.succAbove))
      change gaussianMoment B w = _
      rw [gaussianMoment, Fin.sum_univ_succ]
      refine congrArg₂ (· + ·) ?_ ?_
      · simp only [w, Fin.cons_zero, Fin.cons_succ, Fin.succAbove_zero]
      · refine Finset.sum_congr rfl fun s _ ↦ ?_
        have hinner :
            gaussianMoment B (fun t : Fin (k + 2) ↦ w (s.succ.succAbove t).succ) =
            ∑ t : Fin (k + 1),
              B b (v (r.succAbove (s.succAbove t))) *
                gaussianMoment B (fun u : Fin k ↦
                  v (r.succAbove (s.succAbove (t.succAbove u)))) := by
          rw [gaussianMoment]
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          have h0 : s.succ.succAbove 0 = 0 := hsz (k + 1) s
          have ht : s.succ.succAbove t.succ = (s.succAbove t).succ := hss (k + 1) s t
          simp only [w, Fin.cons_succ, h0, ht, Fin.cons_zero, Function.comp_apply]
          congr 1
          congr 1
          funext u
          simp only [hss (k + 1) s (t.succAbove u), Fin.cons_succ, Function.comp_apply]
        rw [hinner]
        simp only [w, Fin.cons_zero, Fin.cons_succ, Function.comp_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ ↦ by ring
    -- Substitute expansion; the B a b term vanishes by h1
    let C : Fin n → Fin n → Fin n → ℝ :=
      fun x y z ↦ ∑ a : Fin n, ∑ b : Fin n, Γ x a b * B a y * B b z
    have hfk_eq : fkChainRHS Γ (gaussianMoment B) v =
        ∑ r : Fin (k + 3), ∑ s : Fin (k + 2), ∑ t : Fin (k + 1),
          C (v r) (v (r.succAbove s)) (v (r.succAbove (s.succAbove t))) *
            gaussianMoment B (fun u : Fin k ↦ v (r.succAbove (s.succAbove (t.succAbove u)))) := by
      simp only [fkChainRHS]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [hexp r, mul_add, Finset.sum_add_distrib]
      have hzero : ∑ a : Fin n, ∑ b : Fin n,
          Γ (v r) a b * (B a b * gaussianMoment B (v ∘ r.succAbove)) = 0 := by
        have : ∑ a : Fin n, ∑ b : Fin n,
            Γ (v r) a b * (B a b * gaussianMoment B (v ∘ r.succAbove)) =
            fk1 Γ B (v r) * gaussianMoment B (v ∘ r.succAbove) := by
          simp only [fk1, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        rw [this, h1 (v r), zero_mul]
      rw [hzero, zero_add]
      simp only [C, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun a _ ↦
        Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hfk_eq]
    -- Reindex the triple sum over pairwise-distinct triples T
    let T : Finset (Fin (k + 3) × Fin (k + 3) × Fin (k + 3)) :=
      Finset.univ.filter fun x ↦ x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2
    let S3 (p q w : Fin (k + 3)) : Finset (Fin (k + 3)) :=
      ((Finset.univ.erase p).erase q).erase w
    have hcard3 : ∀ x ∈ T, (S3 x.1 x.2.1 x.2.2).card = k := by
      intro x hx
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      obtain ⟨h12, h13, h23⟩ := hx
      simp only [S3]
      rw [Finset.card_erase_of_mem
          (Finset.mem_erase.mpr ⟨h23.symm, Finset.mem_erase.mpr ⟨h13.symm, Finset.mem_univ _⟩⟩),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨h12.symm, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      omega
    have hsumT :
        ∑ r : Fin (k + 3), ∑ s : Fin (k + 2), ∑ t : Fin (k + 1),
            C (v r) (v (r.succAbove s)) (v (r.succAbove (s.succAbove t))) *
              gaussianMoment B (fun u : Fin k ↦ v (r.succAbove (s.succAbove (t.succAbove u)))) =
        ∑ x ∈ T.attach,
            C (v x.1.1) (v x.1.2.1) (v x.1.2.2) *
              gaussianMoment B (fun u : Fin k ↦
                v ((S3 x.1.1 x.1.2.1 x.1.2.2).orderEmbOfFin (hcard3 x.1 x.2) u)) := by
      rw [← Finset.sum_product', ← Finset.sum_product']
      have hmem_map : ∀ rst : (Fin (k + 3) × Fin (k + 2)) × Fin (k + 1),
          (rst.1.1, rst.1.1.succAbove rst.1.2,
            rst.1.1.succAbove (rst.1.2.succAbove rst.2)) ∈ T := by
        intro ⟨⟨r, s⟩, t⟩
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨(r.succAbove_ne s).symm, (r.succAbove_ne _).symm,
          fun h ↦ (s.succAbove_ne t) (r.succAbove_right_injective h.symm)⟩
      have hex_inv : ∀ x ∈ T, ∃ rst : (Fin (k + 3) × Fin (k + 2)) × Fin (k + 1),
          (rst.1.1, rst.1.1.succAbove rst.1.2,
            rst.1.1.succAbove (rst.1.2.succAbove rst.2)) = x := by
        intro ⟨p, q, w⟩ hx
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        obtain ⟨h12, h13, h23⟩ := hx
        obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq h12.symm
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq h13.symm
        have hys : y ≠ s := fun h ↦ h23 (hs ▸ hy ▸ congr_arg _ h.symm)
        obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hys
        exact ⟨((p, s), t), by simp [hs, ht, hy]⟩
      refine Finset.sum_nbij'
        (fun rst ↦ ⟨(rst.1.1, rst.1.1.succAbove rst.1.2,
          rst.1.1.succAbove (rst.1.2.succAbove rst.2)), hmem_map rst⟩)
        (fun x ↦ Classical.choose (hex_inv x.1 x.2))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun rst _ ↦ by
          have hspec := Classical.choose_spec (hex_inv _ (hmem_map rst))
          rcases rst with ⟨⟨r, s⟩, t⟩
          set rst' := Classical.choose (hex_inv _ (hmem_map ((r, s), t)))
          rcases rst' with ⟨⟨r', s'⟩, t'⟩
          simp only [Prod.mk.injEq] at hspec
          obtain ⟨rfl, hs', ht'⟩ := hspec
          have hs'' := r'.succAbove_right_injective hs'
          subst hs''
          have ht'' := s'.succAbove_right_injective (r'.succAbove_right_injective ht')
          subst ht''
          rfl)
        (fun x _ ↦ by
          ext : 1
          exact Classical.choose_spec (hex_inv x.1 x.2))
        (fun rst _ ↦ by
          rcases rst with ⟨⟨r, s⟩, t⟩
          congr 1
          let g1 : Fin k → Fin (k + 3) := fun u ↦ r.succAbove (s.succAbove (t.succAbove u))
          let g2 : Fin k → Fin (k + 3) :=
            fun u ↦ (S3 r (r.succAbove s) (r.succAbove (s.succAbove t))).orderEmbOfFin
              (hcard3 _ (hmem_map ((r, s), t))) u
          have hg1 : Function.Injective g1 :=
            r.succAbove_right_injective.comp
              (s.succAbove_right_injective.comp t.succAbove_right_injective)
          have hr : Set.range g1 = Set.range g2 := by
            ext y
            rw [show Set.range g2 =
                (S3 r (r.succAbove s) (r.succAbove (s.succAbove t)) : Set (Fin (k + 3))) by
              exact Finset.range_orderEmbOfFin _ _]
            simp only [Set.mem_range, Finset.mem_coe, S3, Finset.mem_erase,
              Finset.mem_univ, and_true, g1]
            constructor
            · rintro ⟨u, rfl⟩
              exact ⟨fun h ↦ t.succAbove_ne u
                  (s.succAbove_right_injective (r.succAbove_right_injective h)),
                fun h ↦ s.succAbove_ne _ (r.succAbove_right_injective h),
                r.succAbove_ne _⟩
            · rintro ⟨hy3, hy2, hy1⟩
              obtain ⟨y1, rfl⟩ := Fin.exists_succAbove_eq hy1
              have hy1' : y1 ≠ s := fun h ↦ hy2 (congr_arg _ h)
              obtain ⟨y2, rfl⟩ := Fin.exists_succAbove_eq hy1'
              have hy2' : y2 ≠ t := fun h ↦ hy3 (congr_arg _ (congr_arg _ h))
              obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hy2'
              exact ⟨u, rfl⟩
          obtain ⟨ρ, hρ⟩ := exists_perm_of_range_eq hg1 hr
          have hcomp : (fun u ↦ v (g1 u)) = (fun u ↦ v (g2 u)) ∘ ρ := by
            funext u; simp [hρ]
          exact hcomp ▸ gaussianMoment_perm B hBs (fun u ↦ v (g2 u)) ρ)
    rw [hsumT]
    -- Average over the 3 cyclic shifts of T.attach
    let shift1 : {x // x ∈ T} → {x // x ∈ T} := fun x ↦
      ⟨(x.1.2.1, x.1.2.2, x.1.1), by
        have hx := (Finset.mem_filter.mp x.2).2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx.2.2, hx.1.symm, hx.2.1.symm⟩⟩
    let shift2 : {x // x ∈ T} → {x // x ∈ T} := fun x ↦
      ⟨(x.1.2.2, x.1.1, x.1.2.1), by
        have hx := (Finset.mem_filter.mp x.2).2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hx.2.1.symm, hx.2.2.symm, hx.1⟩⟩
    let G (x : {x // x ∈ T}) : ℝ :=
      gaussianMoment B (fun u : Fin k ↦
        v ((S3 x.1.1 x.1.2.1 x.1.2.2).orderEmbOfFin (hcard3 x.1 x.2) u))
    have hG1 : ∀ x : {x // x ∈ T}, G (shift1 x) = G x := by
      intro x
      have hS : S3 x.1.2.1 x.1.2.2 x.1.1 = S3 x.1.1 x.1.2.1 x.1.2.2 := by
        ext y; simp only [S3, Finset.mem_erase]; tauto
      simp only [G, shift1]
      congr 1
      funext u
      congr 1
      exact congr_fun (congr_arg DFunLike.coe (orderEmbOfFin_eq_of_eq hS _ _)) u
    have hG2 : ∀ x : {x // x ∈ T}, G (shift2 x) = G x := by
      intro x
      have hS : S3 x.1.2.2 x.1.1 x.1.2.1 = S3 x.1.1 x.1.2.1 x.1.2.2 := by
        ext y; simp only [S3, Finset.mem_erase]; tauto
      simp only [G, shift2]
      congr 1
      funext u
      congr 1
      exact congr_fun (congr_arg DFunLike.coe (orderEmbOfFin_eq_of_eq hS _ _)) u
    set Ssum := ∑ x ∈ T.attach, C (v x.1.1) (v x.1.2.1) (v x.1.2.2) * G x
    have hs1 : Ssum = ∑ x ∈ T.attach, C (v x.1.2.1) (v x.1.2.2) (v x.1.1) * G x := by
      refine Finset.sum_nbij' shift2 shift1 (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x _ ↦ by ext <;> rfl) (fun x _ ↦ by ext <;> rfl) ?_
      intro x _
      simp only [shift2, hG2]
    have hs2 : Ssum = ∑ x ∈ T.attach, C (v x.1.2.2) (v x.1.1) (v x.1.2.1) * G x := by
      refine Finset.sum_nbij' shift1 shift2 (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun x _ ↦ by ext <;> rfl) (fun x _ ↦ by ext <;> rfl) ?_
      intro x _
      simp only [shift1, hG1]
    have h3sum : Ssum + Ssum + Ssum = 0 := by
      conv_lhs =>
        arg 1; arg 2; rw [hs1]
      conv_lhs =>
        arg 2; rw [hs2]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      have hcyc : C (v x.1.1) (v x.1.2.1) (v x.1.2.2) +
          C (v x.1.2.1) (v x.1.2.2) (v x.1.1) +
          C (v x.1.2.2) (v x.1.1) (v x.1.2.1) = 0 := by
        have := h3 (v x.1.1) (v x.1.2.1) (v x.1.2.2)
        rw [fk3_millionshchikov_eq Γ hΓs B h1] at this
        linarith
      linear_combination G x * hcyc
    linarith

/-- **Obukhov's final corollary**: a non-trivial stationary solution of the Millionshchikov-closed
Friedmann–Keller chain (one whose covariance `B` is not a scalar multiple of the identity, i.e.
distinct from the Boltzmann white-noise covariance) yields a conserved quadratic integral of motion
`Q_σ` linearly independent of the energy `2E = ∑ uᵢ²`. -/
theorem millionshchikov_nontrivial_second_integral {n : ℕ} (Γ : Fin n → Fin n → Fin n → ℝ)
    (hΓs : IsSymm Γ) (B σ : Matrix (Fin n) (Fin n) ℝ) (hBs : Bᵀ = B) (hσs : σᵀ = σ)
    (hσB : σ * B = 1) (h1 : ∀ i, fk1 Γ B i = 0)
    (h3 : ∀ i j k, fk3 Γ (millionshchikovB4 B) i j k = 0)
    (hnontriv : ∀ c : ℝ, B ≠ c • (1 : Matrix (Fin n) (Fin n) ℝ)) :
    (∀ u : ℝ → Fin n → ℝ, (∀ t, HasDerivAt u (field Γ (u t)) t) →
      ∀ t, quadForm σ (u t) = quadForm σ (u 0)) ∧
    (∀ c₁ c₂ : ℝ, c₁ • (1 : Matrix (Fin n) (Fin n) ℝ) + c₂ • σ = 0 →
      c₁ = 0 ∧ c₂ = 0) := by
  have hc := isCyclicFor_of_fk3_millionshchikov Γ hΓs B σ hBs hσB h1 h3
  refine ⟨fun u hu t ↦ quadForm_conserved Γ σ hσs hc u hu t, ?_⟩
  intro c₁ c₂ hlin
  have hmul : c₁ • B + c₂ • (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    have := congr_arg (· * B) hlin
    simp only [add_mul, smul_mul_assoc, one_mul, hσB, zero_mul] at this
    exact this
  by_cases hc₁ : c₁ = 0
  · subst hc₁
    simp only [zero_smul, zero_add] at hlin
    refine ⟨rfl, ?_⟩
    by_contra hc₂
    have hσ0 : σ = 0 := by
      ext i j
      have h := congr_fun (congr_fun hlin i) j
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
      exact (mul_eq_zero.mp h).resolve_left hc₂
    have h10 : (1 : Matrix (Fin n) (Fin n) ℝ) = 0 := by rw [← hσB, hσ0, zero_mul]
    exact hnontriv 0 (by
      rw [← one_mul B, h10, zero_mul, zero_smul])
  · exfalso
    apply hnontriv (-(c₂ / c₁))
    ext i j
    have h := congr_fun (congr_fun hmul i) j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply] at h
    have : c₁ * (B i j - (-(c₂ / c₁)) * (1 : Matrix (Fin n) (Fin n) ℝ) i j) = 0 := by
      have : c₁ * (-(c₂ / c₁)) = -c₂ := by field_simp
      linear_combination h - (1 : Matrix (Fin n) (Fin n) ℝ) i j * this
    have hsub := (mul_eq_zero.mp this).resolve_left hc₁
    simp only [Matrix.smul_apply, smul_eq_mul]
    linarith

end FriedmannKeller

end SovietLean.Obukhov1969
