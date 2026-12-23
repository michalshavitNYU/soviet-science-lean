module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.PontryaginDual
public import Mathlib.Topology.CompactOpen

/-!
# Pontryagin (1934), *The theory of topological commutative groups*

Entry: `entries/geometry/1934-pontryagin-topological-commutative-groups/`.

Lev Semyonovich Pontryagin's landmark 1934 paper in *Annals of Mathematics* (2) **35** (1934),
no. 2, 361–388 founded the modern **Pontryagin duality theory** for topological commutative groups
(originally motivated by the Alexander–Pontryagin duality theorem in algebraic topology, where a
compact topological group of homology chains pairs with a discrete group of cohomology classes via
characters into the circle group `S¹`).

Pontryagin's paper establishes the duality between discrete abelian groups and compact abelian
groups (soon generalized to all locally compact abelian groups by van Kampen (1935) and Pontryagin
himself in *Topological Groups* (1938)):

1. **Character (dual) group and canonical bidual evaluation:** For a topological commutative group
   `G`, its **Pontryagin dual** `Dual G` is the group `G →ₜ* Circle` of continuous homomorphisms
   (characters) from `G` into the compact circle group `Circle` (`S¹ ⊂ ℂ`), endowed with
   pointwise multiplication and the compact-open topology. Every `g : G` defines a continuous
   `χ ↦ χ g` on `Dual G`, yielding the canonical bidual homomorphism
   `pontryaginEvalDual G : G →* Dual (Dual G)` (and continuous homomorphism
   `pontryaginEvalContinuous G : G →ₜ* Dual (Dual G)` when `G` is locally compact).
2. **Finite abelian Pontryagin duality & harmonic analysis:** For every finite commutative group
   `G` (discrete topology, so `Dual G ≃* (G →* Circle)`):
   - Divisibility of `Circle` implies that every character on a subgroup `H ≤ G` extends to `G`
     (`exists_char_extend`, `char_restrict_surjective`), with exact fiber cardinality `[G : H]`.
   - The dual group has the same cardinality as `G` (`card_dual_eq_card`), and characters separate
     points (`exists_char_ne_one`).
   - The canonical bidual evaluation map `g ↦ (χ ↦ χ g)` is a group isomorphism
     `G ≃* ((G →* Circle) →* Circle)` (`finite_pontryagin_duality`) and `G ≃* Dual (Dual G)`
     (`finite_pontryagin_duality_dual`).
   - **Row and column character orthogonality** (`char_orthogonality`, `char_column_orthogonality`).
   - **Annihilator duality:** For `H ≤ G`, `H^⊥ ≃* ((G ⧸ H) →* Circle)`,
     `((G →* Circle) ⧸ H^⊥) ≃* (H →* Circle)`, `|H| · |H^⊥| = |G|`, and Pontryagin's
     **double annihilator theorem** `(H^⊥)^⊥ = H` (`double_annihilator_eq`).
   - **Discrete Fourier inversion and Plancherel–Parseval theorems** (`finite_fourier_inversion`,
     `finite_parseval`, `finite_plancherel`).
3. **Compact–discrete duality for `ℤ` and `S¹` (§§1–2):**
   - For the discrete group `Multiplicative ℤ`, evaluation at `1` gives a topological group
     isomorphism `Dual (Multiplicative ℤ) ≃* Circle` (`dual_int_equiv_circle`) and homeomorphism
     (`dual_int_homeomorph_circle`).
   - **Classification of continuous characters of the circle:** Every continuous character
     `χ : Circle →ₜ* Circle` is uniquely of the form `z ↦ z ^ n` for an integer `n : ℤ`
     (`dual_circle_classification`, `dual_circle_equiv_int`), and `Dual Circle` is discrete in the
     compact-open topology (`dual_circle_discreteTopology`, `dual_circle_homeomorph_int`).
   - Consequently, the canonical bidual map `pontryaginEvalDual` is an explicit group isomorphism
     for both `Multiplicative ℤ` (`pontryagin_bidual_int`) and `Circle`
     (`pontryagin_bidual_circle`).
   - Moreover, for any discrete commutative group `G`, `Dual G` is compact
     (`dual_compact_of_discrete`).

## Formal version

| Paper | Lean | Status |
|---|---|---|
| §1 — Pontryagin dual group `G^` | `Dual` | def |
| §1 — canonical bidual evaluation map (algebraic) | `pontryaginEval` | def |
| §1 — canonical bidual evaluation into `Dual (Dual G)` | `pontryaginEvalDual` | def |
| §1 — continuous bidual map for locally compact `G` | `pontryaginEvalContinuous` | def |
| §1 — discrete group dual equals algebraic characters | `dualDiscreteEquiv` | def |
| §1 — dual of any discrete abelian group is compact | `dual_compact_of_discrete` | proved |
| Finite case — character extension from subgroups | `exists_char_extend` | proved |
| Finite case — restriction of characters is surjective | `char_restrict_surjective` | proved |
| Finite case — `|G^| = |G|` | `card_dual_eq_card` | proved |
| Finite case — sum of nontrivial character vanishes | `char_sum_eq_zero_of_ne_one` | proved |
| Finite case — first (row) character orthogonality | `char_orthogonality` | proved |
| Finite case — characters separate points | `exists_char_ne_one` | proved |
| Finite case — Pontryagin bidual isomorphism | `finite_pontryagin_duality` | proved |
| Finite case — topological bidual isomorphism | `finite_pontryagin_duality_dual` | proved |
| Finite case — second (column) character orthogonality | `char_column_orthogonality` | proved |
| Finite case — annihilator subgroup `H^⊥` | `annihilator` | def |
| Finite case — `H^⊥ ≃* (G / H)^` | `annihilator_equiv_quotient_dual` | proved |
| Finite case — `G^ / H^⊥ ≃* H^` | `dual_quotient_annihilator_equiv` | proved |
| Finite case — `|H| · |H^⊥| = |G|` | `annihilator_card_mul` | proved |
| Finite case — double annihilator theorem `(H^⊥)^⊥ = H` | `double_annihilator_eq` | proved |
| Finite case — Fourier inversion formula | `finite_fourier_inversion` | proved |
| Finite case — Parseval inner product identity | `finite_parseval` | proved |
| Finite case — Plancherel theorem | `finite_plancherel` | proved |
| §§1–2 — `Dual ℤ ≃* S¹` | `dual_int_equiv_circle` | proved |
| §§1–2 — `Dual ℤ ≃ₜ S¹` (homeomorphism) | `dual_int_homeomorph_circle` | proved |
| §§1–2 — every continuous character of `S¹` is `z ↦ z ^ n` | `dual_circle_classification` | proved |
| §§1–2 — `Dual S¹ ≃* ℤ` | `dual_circle_equiv_int` | proved |
| §§1–2 — `Dual S¹` carries the discrete topology | `dual_circle_discreteTopology` | proved |
| §§1–2 — `Dual S¹ ≃ₜ ℤ` (homeomorphism) | `dual_circle_homeomorph_int` | proved |
| §§1–2 — compact–discrete biduality for `ℤ` | `pontryagin_bidual_int` | proved |
| §§1–2 — compact–discrete biduality for `S¹` | `pontryagin_bidual_circle` | proved |

How the formal statements match the paper:

* **Circle group `K` vs `Circle`.** Pontryagin denotes the 1-dimensional torus `ℝ / ℤ`
  additively as `K`. We work with Mathlib's multiplicative unit circle `Circle`
  (`{ z : ℂ // ‖z‖ = 1 }`), canonically isomorphic to `ℝ / ℤ` via
  `t ↦ Circle.exp (2 * Real.pi * t)`, which directly yields the complex-valued Fourier transform
  and orthogonality relations.
* **Discrete `ℤ` written multiplicatively.** Since `ContinuousMonoidHom` and `Dual` are formulated
  for multiplicative `CommGroup`s, the infinite cyclic group `ℤ` is represented as
  `Multiplicative ℤ` (which carries Mathlib's `DiscreteTopology` instance).
* **Mathlib credits.** We build on Mathlib's `Circle`
  (`Mathlib.Analysis.SpecialFunctions.Complex.Circle`), `ContinuousMonoidHom` and its
  compact-open topology (`Mathlib.Topology.Algebra.ContinuousMonoidHom`,
  `Mathlib.Topology.CompactOpen`), and `PontryaginDual`
  (`Mathlib.Topology.Algebra.PontryaginDual`). All finite abelian duality, character extension, orthogonality, annihilator duality, Fourier
  inversion, Plancherel–Parseval, compactness of the dual of a discrete group, classification of
  continuous characters of `Circle`, discreteness of `Dual Circle`, and compact–discrete biduality
  for `ℤ` and `Circle` are proved directly in this file.
-/

@[expose] public section

open scoped BigOperators
open Filter Topology

namespace SovietLean.Pontryagin1934

noncomputable section

/-! ### Part 1: Pontryagin Dual Group & Canonical Bidual Evaluation -/

/-- The **Pontryagin dual** of a topological commutative group `G` is the group of continuous
homomorphisms `G →ₜ* Circle`, equipped with pointwise multiplication and the compact-open
topology. -/
abbrev Dual (G : Type*) [CommGroup G] [TopologicalSpace G] : Type _ :=
  ContinuousMonoidHom G Circle

/-- The algebraic canonical evaluation homomorphism `G →* (Dual G →* Circle)`, sending `g` to
evaluation `χ ↦ χ g`. -/
def pontryaginEval (G : Type*) [CommGroup G] [TopologicalSpace G] :
    G →* (Dual G →* Circle) where
  toFun g :=
    { toFun := fun χ => χ g
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  map_one' := MonoidHom.ext fun χ => map_one χ
  map_mul' g₁ g₂ := MonoidHom.ext fun χ => map_mul χ g₁ g₂

/-- Evaluation at a fixed `g : G` is a continuous character on `Dual G` (in the compact-open
topology), defining an element of the topological bidual `Dual (Dual G)`. -/
def pontryaginEvalAt (G : Type*) [CommGroup G] [TopologicalSpace G] (g : G) :
    Dual (Dual G) where
  toFun χ := χ g
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_eval_const g

/-- The canonical bidual group homomorphism `G →* Dual (Dual G)` into the topological bidual. -/
def pontryaginEvalDual (G : Type*) [CommGroup G] [TopologicalSpace G] :
    G →* Dual (Dual G) where
  toFun := pontryaginEvalAt G
  map_one' := ContinuousMonoidHom.ext fun χ => map_one χ
  map_mul' g₁ g₂ := ContinuousMonoidHom.ext fun χ => map_mul χ g₁ g₂

@[simp]
lemma pontryaginEval_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    (g : G) (χ : Dual G) :
    pontryaginEval G g χ = χ g := rfl

@[simp]
lemma pontryaginEvalDual_apply {G : Type*} [CommGroup G] [TopologicalSpace G]
    (g : G) (χ : Dual G) :
    pontryaginEvalDual G g χ = χ g := rfl

/-- When `G` is locally compact, the canonical bidual map `G →ₜ* Dual (Dual G)` is continuous
for the compact-open topology on `Dual (Dual G)`. -/
def pontryaginEvalContinuous (G : Type*) [CommGroup G] [TopologicalSpace G]
    [LocallyCompactSpace G] : G →ₜ* Dual (Dual G) where
  toMonoidHom := pontryaginEvalDual G
  continuous_toFun := by
    rw [(ContinuousMonoidHom.isInducing_toContinuousMap (Dual G) Circle).continuous_iff]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have heval : Continuous (fun p : C(G, Circle) × G => p.1 p.2) := continuous_eval
    have hcomp : Continuous (fun p : G × Dual G => (p.2.toContinuousMap, p.1)) :=
      ((ContinuousMonoidHom.isInducing_toContinuousMap G Circle).continuous.comp
        continuous_snd).prodMk continuous_fst
    exact heval.comp hcomp

/-- For a discrete commutative group `G`, every algebraic homomorphism `G →* Circle` is
continuous, giving a canonical isomorphism `Dual G ≃* (G →* Circle)`. -/
def dualDiscreteEquiv (G : Type*) [CommGroup G] [TopologicalSpace G] [DiscreteTopology G] :
    Dual G ≃* (G →* Circle) where
  toFun χ := χ.toMonoidHom
  invFun φ := ⟨φ, continuous_of_discreteTopology⟩
  left_inv _ := ContinuousMonoidHom.ext fun _ => rfl
  right_inv _ := MonoidHom.ext fun _ => rfl
  map_mul' _ _ := rfl

/-- Pontryagin's compactness theorem for discrete groups (§1): the Pontryagin dual `Dual G` of any
discrete commutative group `G` is compact in the compact-open topology. -/
theorem dual_compact_of_discrete (G : Type*) [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : CompactSpace (Dual G) := by
  let ι : Dual G → (G → Circle) := fun χ g => χ g
  have hι_ind : Topology.IsInducing ι := by
    have h1 : Topology.IsInducing (ContinuousMonoidHom.toContinuousMap : Dual G → C(G, Circle)) :=
      ContinuousMonoidHom.isInducing_toContinuousMap G Circle
    have h2 : Topology.IsInducing (fun f : C(G, Circle) => (f : G → Circle)) := by
      let e : C(G, Circle) ≃ₜ (G → Circle) :=
        { toFun := fun f g => f g
          invFun := fun f => ⟨f, continuous_of_discreteTopology⟩
          left_inv := fun f => by ext g; rfl
          right_inv := fun _ => rfl
          continuous_toFun := continuous_pi fun g => continuous_eval_const g
          continuous_invFun := by
            refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
            rw [continuous_iff_continuousAt]
            rintro ⟨f, g⟩
            have hnhds : {p : (G → Circle) × G | p.2 = g} ∈ 𝓝 (f, g) :=
              ((isOpen_discrete ({g} : Set G)).preimage continuous_snd).mem_nhds rfl
            refine ContinuousAt.congr (f := fun p : (G → Circle) × G => p.1 g) ?_ ?_
            · exact ((continuous_apply g).comp continuous_fst).continuousAt
            · filter_upwards [hnhds] with p hp
              change p.1 g = p.1 p.2
              rw [hp] }
      exact e.isInducing
    exact h2.comp h1
  have hι_inj : Function.Injective ι := fun χ₁ χ₂ h =>
    ContinuousMonoidHom.ext fun g => congrFun h g
  have hι_emb : Topology.IsEmbedding ι := ⟨hι_ind, hι_inj⟩
  have hrange : Set.range ι =
      {f : G → Circle | f 1 = 1 ∧ ∀ a b : G, f (a * b) = f a * f b} := by
    ext f
    constructor
    · rintro ⟨χ, rfl⟩
      exact ⟨map_one χ, fun a b => map_mul χ a b⟩
    · rintro ⟨h1, hmul⟩
      refine ⟨⟨⟨⟨f, h1⟩, hmul⟩, continuous_of_discreteTopology⟩, rfl⟩
  have hclosed : IsClosed (Set.range ι) := by
    rw [hrange]
    have h1 : IsClosed {f : G → Circle | f 1 = 1} :=
      isClosed_eq (continuous_apply 1) continuous_const
    have h2 : IsClosed {f : G → Circle | ∀ a b : G, f (a * b) = f a * f b} := by
      have : {f : G → Circle | ∀ a b : G, f (a * b) = f a * f b} =
          ⋂ (a : G) (b : G), {f : G → Circle | f (a * b) = f a * f b} := by
        ext f
        simp
      rw [this]
      refine isClosed_iInter fun a => isClosed_iInter fun b => ?_
      exact isClosed_eq (continuous_apply (a * b))
        ((continuous_apply a).mul (continuous_apply b))
    exact h1.inter h2
  have hce : Topology.IsClosedEmbedding ι := ⟨hι_emb, hclosed⟩
  exact hce.compactSpace

/-! ### Part 2: Finite Abelian Pontryagin Duality & Harmonic Analysis -/

section CircleDivisibility

/-- The circle group `Circle` is divisible: every `z : Circle` has an `n`-th root for `n > 0`. -/
lemma circle_exists_pow_eq (z : Circle) {n : ℕ} (hn : 0 < n) :
    ∃ w : Circle, w ^ n = z := by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  refine ⟨Circle.exp (t / n), ?_⟩
  rw [← Circle.exp_nsmul, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  simp [mul_div_cancel₀ _ hn']

/-- A primitive `n`-th root of unity `Circle.exp (2π / n)` has exact order `n`. -/
lemma circle_exp_two_pi_div_zpow_eq_one_iff {n : ℕ} (hn : 0 < n) (k : ℤ) :
    (Circle.exp (2 * Real.pi / n)) ^ k = 1 ↔ (n : ℤ) ∣ k := by
  rw [← Circle.exp_zsmul, zsmul_eq_mul, Circle.exp_eq_one]
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hmul : (k : ℝ) * (2 * Real.pi) = (m : ℝ) * (n : ℝ) * (2 * Real.pi) := by
      calc (k : ℝ) * (2 * Real.pi)
          = (k : ℝ) * (2 * Real.pi / n) * n := by field_simp [hn']
        _ = (m : ℝ) * (2 * Real.pi) * n := by rw [hm]
        _ = (m : ℝ) * (n : ℝ) * (2 * Real.pi) := by ring
    have hreal : (k : ℝ) = ((n : ℤ) * m : ℤ) := by
      have := mul_right_cancel₀ h2pi hmul
      push_cast
      linarith
    exact Int.cast_injective (α := ℝ) hreal
  · rintro ⟨m, rfl⟩
    refine ⟨m, ?_⟩
    push_cast
    field_simp [hn']

/-- Explicit bijection between `Fin n` and the `n`-th roots of unity in `Circle`. -/
def circleRootsEquivFin {n : ℕ} (hn : 0 < n) :
    Fin n ≃ { z : Circle // z ^ n = 1 } :=
  Equiv.ofBijective
    (fun k : Fin n =>
      ⟨Circle.exp ((k : ℕ) * (2 * Real.pi / n)), by
        rw [← Circle.exp_nsmul, nsmul_eq_mul]
        have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
        rw [Circle.exp_eq_one]
        refine ⟨(k : ℕ), ?_⟩
        push_cast
        field_simp [hn']⟩)
    ⟨by
      intro k₁ k₂ h
      have hval : Circle.exp ((k₁ : ℕ) * (2 * Real.pi / n)) =
          Circle.exp ((k₂ : ℕ) * (2 * Real.pi / n)) := congrArg Subtype.val h
      have hdiv : (Circle.exp (2 * Real.pi / n)) ^ ((k₁ : ℤ) - (k₂ : ℤ)) = 1 := by
        rw [← Circle.exp_zsmul, zsmul_eq_mul]
        have harg : (((k₁ : ℤ) - (k₂ : ℤ) : ℤ) : ℝ) * (2 * Real.pi / n) =
            (k₁ : ℕ) * (2 * Real.pi / n) + -((k₂ : ℕ) * (2 * Real.pi / n)) := by
          push_cast; ring
        rw [harg, Circle.exp_add, Circle.exp_neg, hval, mul_inv_cancel]
      rw [circle_exp_two_pi_div_zpow_eq_one_iff hn] at hdiv
      obtain ⟨q, hq⟩ := hdiv
      have hlt : |(k₁ : ℤ) - (k₂ : ℤ)| < n := by
        rw [abs_lt]
        constructor <;> omega
      have hq0 : q = 0 := by
        by_contra hqne
        have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
        have : (n : ℤ) ≤ |(k₁ : ℤ) - (k₂ : ℤ)| := by
          rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg n)]
          nlinarith
        omega
      rw [hq0, mul_zero] at hq
      ext
      omega,
    by
      rintro ⟨z, hz⟩
      obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [← Circle.exp_nsmul, nsmul_eq_mul, Circle.exp_eq_one] at hz
      obtain ⟨m, hm⟩ := hz
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have ht : t = (m : ℝ) * (2 * Real.pi / n) := by
        have := congrArg (· / (n : ℝ)) hm
        simpa [mul_div_assoc, mul_div_cancel_left₀ _ hn'] using this
      let r : ℤ := m % (n : ℤ)
      have hr0 : 0 ≤ r := Int.emod_nonneg m (by omega)
      have hrlt : r < n := Int.emod_lt_of_pos m (by omega)
      refine ⟨⟨r.toNat, by omega⟩, Subtype.ext ?_⟩
      change Circle.exp ((r.toNat : ℕ) * (2 * Real.pi / n)) = Circle.exp t
      rw [ht]
      have hmod : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
      have hdiv : (m : ℤ) = (n : ℤ) * (m / (n : ℤ)) + (r.toNat : ℕ) := by
        rw [hmod]
        exact (Int.mul_ediv_add_emod m (n : ℤ)).symm
      have heq : (m : ℝ) * (2 * Real.pi / n) =
          (r.toNat : ℕ) * (2 * Real.pi / n) + ((m / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
        have hmr : (m : ℝ) = (n : ℝ) * ((m / (n : ℤ) : ℤ) : ℝ) + (r.toNat : ℕ) := by
          exact_mod_cast hdiv
        rw [hmr]
        field_simp [hn']
        ring
      rw [heq, Circle.exp_add]
      have hper : Circle.exp (((m / (n : ℤ) : ℤ) : ℝ) * (2 * Real.pi)) = 1 :=
        Circle.exp_eq_one.2 ⟨m / (n : ℤ), rfl⟩
      rw [hper, mul_one]⟩

/-- For any `z : Circle` and `n > 0`, the fiber `{ w : Circle // w ^ n = z }` is in bijection with
`Fin n`. -/
def circlePowFiberEquivFin (z : Circle) {n : ℕ} (hn : 0 < n) :
    Fin n ≃ { w : Circle // w ^ n = z } := by
  let w₀ := Classical.choose (circle_exists_pow_eq z hn)
  have hw₀ : w₀ ^ n = z := Classical.choose_spec (circle_exists_pow_eq z hn)
  refine (circleRootsEquivFin hn).trans
    { toFun := fun u => ⟨u.1 * w₀, by rw [mul_pow, u.2, hw₀, one_mul]⟩
      invFun := fun w => ⟨w.1 * w₀⁻¹, by rw [mul_pow, inv_pow, w.2, hw₀, mul_inv_cancel]⟩
      left_inv := fun u => by ext; simp
      right_inv := fun w => by ext; simp }

end CircleDivisibility

section FiniteAbelianDuality

/-- Every character `χ : G →* Circle` on a finite group `G` takes values in the `|G|`-th roots of
unity, hence `G →* Circle` is finite. -/
theorem finite_charGroup (G : Type*) [CommGroup G] [Finite G] : Finite (G →* Circle) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.2 ⟨1⟩
  let e := circleRootsEquivFin hpos
  refine Finite.of_injective
    (fun (χ : G →* Circle) (g : G) =>
      e.symm ⟨χ g, by rw [← map_pow, pow_card_eq_one, map_one]⟩) ?_
  intro χ₁ χ₂ h
  refine MonoidHom.ext fun g => ?_
  have hg := congrArg (fun k => (e k).1) (congrFun h g)
  simpa using hg

/-- Construct a character on `H ⊔ ⟨x⟩` extending `χ : H →* Circle` and sending `x` to an `m`-th
root `w` of `χ (x ^ m)`. -/
private def charExtendStepHom {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (x : G) (χ : H →* Circle) (w : Circle)
    (hw : w ^ orderOf (QuotientGroup.mk x : G ⧸ H) =
      χ ⟨x ^ orderOf (QuotientGroup.mk x : G ⧸ H), by
        have h := pow_orderOf_eq_one (QuotientGroup.mk x : G ⧸ H)
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
        exact h⟩) :
    (H ⊔ Subgroup.zpowers x : Subgroup G) →* Circle := by
  classical
  set m := orderOf (QuotientGroup.mk x : G ⧸ H)
  have hxm : x ^ m ∈ H := by
    have h := pow_orderOf_eq_one (QuotientGroup.mk x : G ⧸ H)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    exact h
  have hpow_mem : ∀ k : ℤ, x ^ k ∈ H ↔ (m : ℤ) ∣ k := fun k => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← orderOf_dvd_iff_zpow_eq_one]
  have hmem_sup : ∀ y ∈ (H ⊔ Subgroup.zpowers x : Subgroup G),
      ∃ h : H, ∃ k : ℤ, (h : G) * x ^ k = y := by
    intro y hy
    rw [Subgroup.mem_sup] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
    exact ⟨⟨a, ha⟩, k, rfl⟩
  let f : (H ⊔ Subgroup.zpowers x : Subgroup G) → Circle := fun y =>
    let h := Classical.choose (hmem_sup y.1 y.2)
    let k := Classical.choose (Classical.choose_spec (hmem_sup y.1 y.2))
    χ h * w ^ k
  have hf_eq : ∀ (y : (H ⊔ Subgroup.zpowers x : Subgroup G)) (h : H) (k : ℤ),
      (h : G) * x ^ k = y.1 → f y = χ h * w ^ k := by
    intro y h k hhk
    set h' := Classical.choose (hmem_sup y.1 y.2)
    set k' := Classical.choose (Classical.choose_spec (hmem_sup y.1 y.2))
    have hhk' : (h' : G) * x ^ k' = y.1 :=
      Classical.choose_spec (Classical.choose_spec (hmem_sup y.1 y.2))
    have hxdiff : x ^ (k' - k) ∈ H := by
      have : x ^ (k' - k) = (h' : G)⁻¹ * (h : G) := by
        rw [zpow_sub]
        have heq : (h' : G) * x ^ k' = (h : G) * x ^ k := hhk'.trans hhk.symm
        calc x ^ k' * (x ^ k)⁻¹
            = (h' : G)⁻¹ * ((h' : G) * x ^ k') * (x ^ k)⁻¹ := by group
          _ = (h' : G)⁻¹ * ((h : G) * x ^ k) * (x ^ k)⁻¹ := by rw [heq]
          _ = (h' : G)⁻¹ * (h : G) := by group
      rw [this]
      exact H.mul_mem (H.inv_mem h'.2) h.2
    obtain ⟨q, hq⟩ := (hpow_mem (k' - k)).1 hxdiff
    have hrel : (h' : G)⁻¹ * (h : G) = (x ^ m) ^ q := by
      rw [← zpow_natCast, ← zpow_mul, ← hq, zpow_sub]
      have heq : (h' : G) * x ^ k' = (h : G) * x ^ k := hhk'.trans hhk.symm
      calc (h' : G)⁻¹ * (h : G)
          = (h' : G)⁻¹ * ((h : G) * x ^ k) * (x ^ k)⁻¹ := by group
        _ = (h' : G)⁻¹ * ((h' : G) * x ^ k') * (x ^ k)⁻¹ := by rw [heq]
        _ = x ^ k' * (x ^ k)⁻¹ := by group
    have hrelH : h'⁻¹ * h = ⟨x ^ m, hxm⟩ ^ q := by
      ext
      simpa using hrel
    have hχrel : (χ h')⁻¹ * χ h = w ^ (k' - k) := by
      calc (χ h')⁻¹ * χ h
          = χ (h'⁻¹ * h) := by rw [map_mul, map_inv]
        _ = χ (⟨x ^ m, hxm⟩ ^ q) := by rw [hrelH]
        _ = (χ ⟨x ^ m, hxm⟩) ^ q := map_zpow χ _ q
        _ = (w ^ m) ^ q := by rw [hw]
        _ = w ^ ((m : ℤ) * q) := by rw [← zpow_natCast, ← zpow_mul]
        _ = w ^ (k' - k) := by rw [hq]
    change χ h' * w ^ k' = χ h * w ^ k
    have : χ h = χ h' * w ^ (k' - k) := by
      calc χ h = χ h' * ((χ h')⁻¹ * χ h) := by group
        _ = χ h' * w ^ (k' - k) := by rw [hχrel]
    rw [this, zpow_sub]
    group
  exact
    { toFun := f
      map_one' := by
        rw [hf_eq 1 1 0 (by simp)]
        simp
      map_mul' := fun y₁ y₂ => by
        obtain ⟨h₁, k₁, hh₁⟩ := hmem_sup y₁.1 y₁.2
        obtain ⟨h₂, k₂, hh₂⟩ := hmem_sup y₂.1 y₂.2
        rw [hf_eq y₁ h₁ k₁ hh₁, hf_eq y₂ h₂ k₂ hh₂]
        have hmul : ((h₁ * h₂ : H) : G) * x ^ (k₁ + k₂) = (y₁ * y₂).1 := by
          simp only [Subgroup.coe_mul, zpow_add, ← hh₁, ← hh₂]
          ac_rfl
        rw [hf_eq (y₁ * y₂) (h₁ * h₂) (k₁ + k₂) hmul, map_mul, zpow_add]
        ac_rfl }

/-- Evaluation formula for `charExtendStepHom`. -/
private lemma charExtendStepHom_apply {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (x : G) (χ : H →* Circle) (w : Circle) (hw)
    (y : (H ⊔ Subgroup.zpowers x : Subgroup G)) (h : H) (k : ℤ) (hhk : (h : G) * x ^ k = y.1) :
    charExtendStepHom H x χ w hw y = χ h * w ^ k := by
  classical
  dsimp only [charExtendStepHom]
  set m := orderOf (QuotientGroup.mk x : G ⧸ H)
  have hxm : x ^ m ∈ H := by
    have h := pow_orderOf_eq_one (QuotientGroup.mk x : G ⧸ H)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    exact h
  have hpow_mem : ∀ k : ℤ, x ^ k ∈ H ↔ (m : ℤ) ∣ k := fun k => by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow, ← orderOf_dvd_iff_zpow_eq_one]
  -- Extract the chosen witnesses h', k' from the definition
  have hmem_sup : ∀ y ∈ (H ⊔ Subgroup.zpowers x : Subgroup G),
      ∃ h : H, ∃ k : ℤ, (h : G) * x ^ k = y := by
    intro y hy
    rw [Subgroup.mem_sup] at hy
    obtain ⟨a, ha, b, hb, rfl⟩ := hy
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
    exact ⟨⟨a, ha⟩, k, rfl⟩
  set h' := Classical.choose (hmem_sup y.1 y.2)
  set k' := Classical.choose (Classical.choose_spec (hmem_sup y.1 y.2))
  have hhk' : (h' : G) * x ^ k' = y.1 :=
    Classical.choose_spec (Classical.choose_spec (hmem_sup y.1 y.2))
  have hxdiff : x ^ (k' - k) ∈ H := by
    have : x ^ (k' - k) = (h' : G)⁻¹ * (h : G) := by
      rw [zpow_sub]
      have heq : (h' : G) * x ^ k' = (h : G) * x ^ k := hhk'.trans hhk.symm
      calc x ^ k' * (x ^ k)⁻¹
          = (h' : G)⁻¹ * ((h' : G) * x ^ k') * (x ^ k)⁻¹ := by group
        _ = (h' : G)⁻¹ * ((h : G) * x ^ k) * (x ^ k)⁻¹ := by rw [heq]
        _ = (h' : G)⁻¹ * (h : G) := by group
    rw [this]
    exact H.mul_mem (H.inv_mem h'.2) h.2
  obtain ⟨q, hq⟩ := (hpow_mem (k' - k)).1 hxdiff
  have hrelH : h'⁻¹ * h = ⟨x ^ m, hxm⟩ ^ q := by
    ext
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_zpow]
    rw [← zpow_natCast, ← zpow_mul, ← hq, zpow_sub]
    have heq : (h' : G) * x ^ k' = (h : G) * x ^ k := hhk'.trans hhk.symm
    calc (h' : G)⁻¹ * (h : G)
        = (h' : G)⁻¹ * ((h : G) * x ^ k) * (x ^ k)⁻¹ := by group
      _ = (h' : G)⁻¹ * ((h' : G) * x ^ k') * (x ^ k)⁻¹ := by rw [heq]
      _ = x ^ k' * (x ^ k)⁻¹ := by group
  have hχrel : (χ h')⁻¹ * χ h = w ^ (k' - k) := by
    calc (χ h')⁻¹ * χ h
        = χ (h'⁻¹ * h) := by rw [map_mul, map_inv]
      _ = χ (⟨x ^ m, hxm⟩ ^ q) := by rw [hrelH]
      _ = (χ ⟨x ^ m, hxm⟩) ^ q := map_zpow χ _ q
      _ = (w ^ m) ^ q := by rw [hw]
      _ = w ^ ((m : ℤ) * q) := by rw [← zpow_natCast, ← zpow_mul]
      _ = w ^ (k' - k) := by rw [hq]
  change χ h' * w ^ k' = χ h * w ^ k
  have : χ h = χ h' * w ^ (k' - k) := by
    calc χ h = χ h' * ((χ h')⁻¹ * χ h) := by group
      _ = χ h' * w ^ (k' - k) := by rw [hχrel]
  rw [this, zpow_sub]
  group

/-- Single-step character extension: extending a character `χ : H →* Circle` to `H ⊔ ⟨x⟩`
corresponds bijectively to choosing an `m`-th root of `χ (x ^ m)` in `Circle`, where
`m = orderOf (QuotientGroup.mk x : G ⧸ H)`. -/
private def charExtendStepEquiv {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) (x : G) (χ : H →* Circle) :
    let m := orderOf (QuotientGroup.mk x : G ⧸ H)
    { ψ : (H ⊔ Subgroup.zpowers x : Subgroup G) →* Circle //
        ψ.comp (Subgroup.inclusion le_sup_left) = χ } ≃
      { w : Circle //
        w ^ m = χ ⟨x ^ m, by
          have h := pow_orderOf_eq_one (QuotientGroup.mk x : G ⧸ H)
          rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
          exact h⟩ } := by
  intro m
  have hxm : x ^ m ∈ H := by
    have h := pow_orderOf_eq_one (QuotientGroup.mk x : G ⧸ H)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
    exact h
  refine
    { toFun := fun ⟨ψ, hψ⟩ =>
        ⟨ψ ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩, by
          have h1 : ψ ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩ ^ m =
              ψ ⟨x ^ m, Subgroup.mem_sup_left hxm⟩ := by
            rw [← map_pow]; congr 1
          rw [h1]
          exact DFunLike.congr_fun hψ ⟨x ^ m, hxm⟩⟩
      invFun := fun ⟨w, hw⟩ =>
        ⟨charExtendStepHom H x χ w hw, MonoidHom.ext fun h => by
          have := charExtendStepHom_apply H x χ w hw
            ⟨h.1, Subgroup.mem_sup_left h.2⟩ h 0 (by simp)
          simpa [Subgroup.inclusion] using this⟩
      left_inv := fun ⟨ψ, hψ⟩ => by
        apply Subtype.ext
        refine MonoidHom.ext fun y => ?_
        have hy := y.2
        rw [Subgroup.mem_sup] at hy
        obtain ⟨a, ha, b, hb, hab⟩ := hy
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
        rw [charExtendStepHom_apply H x χ _ _ y ⟨a, ha⟩ k hab]
        have hy_eq : y = ⟨a, Subgroup.mem_sup_left ha⟩ *
            ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩ ^ k := by
          ext; simpa using hab.symm
        have hψa : χ ⟨a, ha⟩ = ψ ⟨a, Subgroup.mem_sup_left ha⟩ :=
          (DFunLike.congr_fun hψ ⟨a, ha⟩).symm
        rw [hψa, ← map_zpow, ← map_mul, ← hy_eq]
      right_inv := fun ⟨w, hw⟩ => by
        apply Subtype.ext
        have := charExtendStepHom_apply H x χ w hw
          ⟨x, Subgroup.mem_sup_right (Subgroup.mem_zpowers x)⟩ 1 1 (by simp)
        simpa using this }

/-- For any subgroup `H` of a finite commutative group `G` and any character `χ : H →* Circle`,
the number of characters `ψ : G →* Circle` extending `χ` equals the index `H.index`. -/
lemma natCard_char_extensions {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G)
    (χ : H →* Circle) :
    Nat.card { ψ : G →* Circle // ψ.comp H.subtype = χ } = H.index := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Finite (G →* Circle) := finite_charGroup G
  suffices ∀ n : ℕ, ∀ (H : Subgroup G), H.index = n → ∀ (χ : H →* Circle),
      Nat.card { ψ : G →* Circle // ψ.comp H.subtype = χ } = n from
    this H.index H rfl χ
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro H hidx χ
    by_cases htop : H = ⊤
    · subst htop
      have h1 : n = 1 := by simpa using hidx.symm
      rw [h1]
      have huniq : Unique { ψ : G →* Circle // ψ.comp (⊤ : Subgroup G).subtype = χ } :=
        { default := ⟨χ.comp Subgroup.topEquiv.symm.toMonoidHom,
            MonoidHom.ext fun ⟨_, _⟩ => rfl⟩
          uniq := fun ⟨ψ, hψ⟩ => Subtype.ext <| MonoidHom.ext fun g => by
            exact DFunLike.congr_fun hψ ⟨g, Subgroup.mem_top g⟩ }
      exact Nat.card_unique
    · have hne : ∃ x : G, x ∉ H := by
        by_contra hall
        push Not at hall
        exact htop (eq_top_iff.2 fun x _ => hall x)
      obtain ⟨x, hx⟩ := hne
      let K : Subgroup G := H ⊔ Subgroup.zpowers x
      let m : ℕ := orderOf (QuotientGroup.mk x : G ⧸ H)
      have hm_gt : 1 < m := by
        have hpos : 0 < m := orderOf_pos (QuotientGroup.mk x : G ⧸ H)
        have hne1 : m ≠ 1 := by
          intro h1
          have := orderOf_eq_one_iff.1 h1
          exact hx ((QuotientGroup.eq_one_iff x).1 this)
        omega
      -- Compute [K : H] = m
      have hrelidx : H.relIndex K = m := by
        have hcardK : Nat.card K = Nat.card H * m := by
          let e : H × Fin m ≃ K :=
            Equiv.ofBijective
              (fun p : H × Fin m =>
                ⟨(p.1 : G) * x ^ (p.2 : ℕ),
                  K.mul_mem (Subgroup.mem_sup_left p.1.2)
                    (Subgroup.mem_sup_right
                      (Subgroup.pow_mem (Subgroup.zpowers x) (Subgroup.mem_zpowers x) _))⟩)
              ⟨by
                rintro ⟨h₁, k₁⟩ ⟨h₂, k₂⟩ heq
                have hval : (h₁ : G) * x ^ (k₁ : ℕ) = (h₂ : G) * x ^ (k₂ : ℕ) :=
                  congrArg Subtype.val heq
                have hdiff : x ^ ((k₁ : ℤ) - (k₂ : ℤ)) ∈ H := by
                  have : x ^ ((k₁ : ℤ) - (k₂ : ℤ)) = (h₁ : G)⁻¹ * (h₂ : G) := by
                    rw [zpow_sub, zpow_natCast, zpow_natCast]
                    calc x ^ (k₁ : ℕ) * (x ^ (k₂ : ℕ))⁻¹
                        = (h₁ : G)⁻¹ * ((h₁ : G) * x ^ (k₁ : ℕ)) * (x ^ (k₂ : ℕ))⁻¹ := by
                          group
                      _ = (h₁ : G)⁻¹ * ((h₂ : G) * x ^ (k₂ : ℕ)) * (x ^ (k₂ : ℕ))⁻¹ := by
                          rw [hval]
                      _ = (h₁ : G)⁻¹ * (h₂ : G) := by group
                  rw [this]
                  exact H.mul_mem (H.inv_mem h₁.2) h₂.2
                rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_zpow,
                  ← orderOf_dvd_iff_zpow_eq_one] at hdiff
                obtain ⟨q, hq⟩ := hdiff
                have hq0 : q = 0 := by
                  by_contra hqne
                  have h1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hqne
                  have hlt : |(k₁ : ℤ) - (k₂ : ℤ)| < m := by
                    rw [abs_lt]; constructor <;> omega
                  have hge : (m : ℤ) ≤ |(k₁ : ℤ) - (k₂ : ℤ)| := by
                    rw [hq, abs_mul, abs_of_nonneg (Int.natCast_nonneg m)]
                    nlinarith
                  omega
                rw [hq0, mul_zero] at hq
                have hk : k₁ = k₂ := Fin.ext (by omega)
                subst hk
                have hh : h₁ = h₂ := Subtype.ext (mul_right_cancel hval)
                exact Prod.ext hh rfl,
              by
                rintro ⟨y, hy⟩
                rw [Subgroup.mem_sup] at hy
                obtain ⟨a, ha, b, hb, rfl⟩ := hy
                obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hb
                let r : ℤ := k % (m : ℤ)
                have hr0 : 0 ≤ r := Int.emod_nonneg k (by omega)
                have hrlt : r < m := Int.emod_lt_of_pos k (by omega)
                let q : ℤ := k / (m : ℤ)
                have hdiv : k = (m : ℤ) * q + r := (Int.mul_ediv_add_emod k (m : ℤ)).symm
                have hxm : x ^ m ∈ H := by
                  have h := pow_orderOf_eq_one (QuotientGroup.mk x : G ⧸ H)
                  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at h
                  exact h
                have hmem : a * (x ^ m) ^ q ∈ H :=
                  H.mul_mem ha (H.zpow_mem hxm q)
                refine ⟨(⟨a * (x ^ m) ^ q, hmem⟩, ⟨r.toNat, by omega⟩), Subtype.ext ?_⟩
                change a * (x ^ m) ^ q * x ^ r.toNat = a * x ^ k
                have hr_eq : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
                rw [mul_assoc, ← zpow_natCast, ← zpow_mul, ← zpow_natCast, hr_eq,
                  ← zpow_add, ← hdiv]⟩
          rw [← Nat.card_congr e, Nat.card_prod, Nat.card_fin]
        have hmul : H.relIndex K * Nat.card H = Nat.card K := by
          have h1 := Subgroup.index_mul_card (H.subgroupOf K)
          have h2 : Nat.card (H.subgroupOf K) = Nat.card H :=
            Nat.card_congr (Subgroup.subgroupOfEquivOfLe (show H ≤ K from le_sup_left)).toEquiv
          rw [Subgroup.relIndex, ← h2]
          exact h1
        have hHpos : 0 < Nat.card H := Nat.card_pos_iff.2 ⟨⟨1⟩, inferInstance⟩
        have : H.relIndex K * Nat.card H = m * Nat.card H := by
          rw [hmul, hcardK, mul_comm]
        exact Nat.eq_of_mul_eq_mul_right hHpos this
      have hidx_mul : m * K.index = n := by
        rw [← hrelidx, ← hidx]
        exact Subgroup.relIndex_mul_index (show H ≤ K from le_sup_left)
      have hK_lt : K.index < n := by
        have hKpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
        nlinarith
      -- Decompose extensions G -> H via intermediate extensions G -> K -> H
      let F : { ψ : G →* Circle // ψ.comp H.subtype = χ } ≃
          Σ η : { η : K →* Circle // η.comp (Subgroup.inclusion le_sup_left) = χ },
            { ψ : G →* Circle // ψ.comp K.subtype = η.1 } :=
        { toFun := fun ⟨ψ, hψ⟩ =>
            ⟨⟨ψ.comp K.subtype,
              MonoidHom.ext fun ⟨h, hh⟩ => DFunLike.congr_fun hψ ⟨h, hh⟩⟩,
             ⟨ψ, rfl⟩⟩
          invFun := fun ⟨⟨η, hη⟩, ⟨ψ, hψ⟩⟩ =>
            ⟨ψ, MonoidHom.ext fun ⟨h, hh⟩ =>
              (DFunLike.congr_fun hψ ⟨h, Subgroup.mem_sup_left hh⟩).trans
                (DFunLike.congr_fun hη ⟨h, hh⟩)⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨⟨η, hη⟩, ⟨ψ, hψ⟩⟩ => by
            cases hψ
            rfl }
      have : Finite (K →* Circle) := finite_charGroup K
      have hstep_card :
          Nat.card { η : K →* Circle // η.comp (Subgroup.inclusion le_sup_left) = χ } = m := by
        have hpos : 0 < m := by omega
        let e1 := charExtendStepEquiv H x χ
        rw [Nat.card_congr (e1.trans (circlePowFiberEquivFin _ hpos).symm), Nat.card_fin]
      have hfib_card :
          ∀ η : { η : K →* Circle // η.comp (Subgroup.inclusion le_sup_left) = χ },
            Nat.card { ψ : G →* Circle // ψ.comp K.subtype = η.1 } = K.index := fun η =>
        ih K.index hK_lt K rfl η.1
      rw [Nat.card_congr F]
      have : Fintype { η : K →* Circle // η.comp (Subgroup.inclusion le_sup_left) = χ } :=
        Fintype.ofFinite _
      have : ∀ η : { η : K →* Circle // η.comp (Subgroup.inclusion le_sup_left) = χ },
          Fintype { ψ : G →* Circle // ψ.comp K.subtype = η.1 } := fun _ => Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
      simp_rw [← Nat.card_eq_fintype_card, hfib_card]
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
        hstep_card, hidx_mul]

/-- **Character Extension Theorem:** Every character on a subgroup `H` of a finite commutative group
`G` extends to a character of `G`. -/
theorem exists_char_extend {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G)
    (χ : H →* Circle) : ∃ ψ : G →* Circle, ψ.comp H.subtype = χ := by
  have hcard := natCard_char_extensions H χ
  have hpos : 0 < Nat.card { ψ : G →* Circle // ψ.comp H.subtype = χ } := by
    rw [hcard]
    exact Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  obtain ⟨⟨ψ, hψ⟩⟩ := (Nat.card_pos_iff.1 hpos).1
  exact ⟨ψ, hψ⟩

/-- Restriction of characters `(G →* Circle) → (H →* Circle)` is surjective for every subgroup
`H` of a finite commutative group `G`. -/
theorem char_restrict_surjective {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) :
    Function.Surjective (fun ψ : G →* Circle => ψ.comp H.subtype) :=
  fun χ => exists_char_extend H χ

/-- **Cardinality Equality (`|G^| = |G|`):** The character group of a finite commutative group `G`
has the same cardinality as `G`. -/
theorem card_dual_eq_card (G : Type*) [CommGroup G] [Fintype G] [Fintype (G →* Circle)] :
    Fintype.card (G →* Circle) = Fintype.card G := by
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  have hbot : Nat.card { ψ : G →* Circle // ψ.comp (⊥ : Subgroup G).subtype = 1 } =
      (⊥ : Subgroup G).index :=
    natCard_char_extensions ⊥ 1
  have heq : { ψ : G →* Circle // ψ.comp (⊥ : Subgroup G).subtype = 1 } ≃ (G →* Circle) :=
    { toFun := Subtype.val
      invFun := fun ψ => ⟨ψ, MonoidHom.ext fun ⟨g, hg⟩ => by
        simp [Subgroup.mem_bot.1 hg]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_congr heq, hbot, Subgroup.index_bot]

/-- **First Character Orthogonality (single character):** The sum of a nontrivial character over a
finite commutative group vanishes. -/
theorem char_sum_eq_zero_of_ne_one {G : Type*} [CommGroup G] [Fintype G]
    {χ : G →* Circle} (hχ : χ ≠ 1) :
    ∑ g : G, (χ g : ℂ) = 0 := by
  have hex : ∃ g₀ : G, χ g₀ ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext hall)
  obtain ⟨g₀, hg₀⟩ := hex
  have hshift : (χ g₀ : ℂ) * ∑ g : G, (χ g : ℂ) = ∑ g : G, (χ g : ℂ) := by
    rw [Finset.mul_sum]
    have hmul : ∀ g : G, (χ g₀ : ℂ) * (χ g : ℂ) = (χ (g₀ * g) : ℂ) := fun g => by
      rw [map_mul, Circle.coe_mul]
    simp_rw [hmul]
    exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ (fun _ => rfl)
  have hsub : ((χ g₀ : ℂ) - 1) * ∑ g : G, (χ g : ℂ) = 0 := by
    rw [sub_mul, one_mul, hshift, sub_self]
  have hne : (χ g₀ : ℂ) - 1 ≠ 0 := by
    intro h
    apply hg₀
    exact Subtype.ext (sub_eq_zero.1 h)
  exact (mul_eq_zero.1 hsub).resolve_left hne

/-- **First (Row) Character Orthogonality:** For any two characters `χ, ψ : G →* Circle` on a
finite commutative group `G`,
`∑ g : G, (χ g : ℂ) * star (ψ g : ℂ) = if χ = ψ then Fintype.card G else 0`. -/
theorem char_orthogonality {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq (G →* Circle)] (χ ψ : G →* Circle) :
    ∑ g : G, (χ g : ℂ) * star (ψ g : ℂ) =
      if χ = ψ then (Fintype.card G : ℂ) else 0 := by
  have hterm : ∀ g : G, (χ g : ℂ) * star (ψ g : ℂ) = ((χ * ψ⁻¹) g : ℂ) := fun g => by
    change (χ g : ℂ) * star (ψ g : ℂ) = (χ g * (ψ g)⁻¹ : Circle)
    rw [Circle.coe_mul, Circle.coe_inv_eq_conj, Complex.star_def]
  simp_rw [hterm]
  by_cases h : χ = ψ
  · subst h
    simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    apply char_sum_eq_zero_of_ne_one
    intro h1
    apply h
    exact mul_inv_eq_one.1 h1

/-- **Non-Degeneracy / Point Separation:** For every nontrivial element `g ≠ 1` of a finite
commutative group `G`, there exists a character `χ : G →* Circle` with `χ g ≠ 1`. -/
theorem exists_char_ne_one {G : Type*} [CommGroup G] [Finite G] {g : G} (hg : g ≠ 1) :
    ∃ χ : G →* Circle, χ g ≠ 1 := by
  classical
  let H : Subgroup G := Subgroup.zpowers g
  let n : ℕ := orderOf g
  have hn_pos : 0 < n := orderOf_pos g
  have hn_gt : 1 < n := by
    have hne1 : n ≠ 1 := by
      intro h1
      exact hg (orderOf_eq_one_iff.1 h1)
    omega
  let ζ : Circle := Circle.exp (2 * Real.pi / n)
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have h := (circle_exp_two_pi_div_zpow_eq_one_iff hn_pos 1).1 (by simpa using h1)
    have : (n : ℤ) ≤ 1 := Int.le_of_dvd (by omega) h
    omega
  have hmem : ∀ y : H, ∃ k : ℤ, g ^ k = y.1 := fun y => Subgroup.mem_zpowers_iff.1 y.2
  let f : H → Circle := fun y => ζ ^ (Classical.choose (hmem y))
  have hf_eq : ∀ (y : H) (k : ℤ), g ^ k = y.1 → f y = ζ ^ k := by
    intro y k hk
    set k' := Classical.choose (hmem y)
    have hk' : g ^ k' = y.1 := Classical.choose_spec (hmem y)
    have hdiff : g ^ (k' - k) = 1 := by
      rw [zpow_sub, hk', hk, mul_inv_cancel]
    have hdvd : (n : ℤ) ∣ (k' - k) := orderOf_dvd_iff_zpow_eq_one.2 hdiff
    have hζdiff : ζ ^ (k' - k) = 1 :=
      (circle_exp_two_pi_div_zpow_eq_one_iff hn_pos (k' - k)).2 hdvd
    change ζ ^ k' = ζ ^ k
    rw [zpow_sub] at hζdiff
    exact eq_of_mul_inv_eq_one hζdiff
  let χ₀ : H →* Circle :=
    { toFun := f
      map_one' := by rw [hf_eq 1 0 (by simp), zpow_zero]
      map_mul' := fun y₁ y₂ => by
        obtain ⟨k₁, hk₁⟩ := hmem y₁
        obtain ⟨k₂, hk₂⟩ := hmem y₂
        rw [hf_eq y₁ k₁ hk₁, hf_eq y₂ k₂ hk₂]
        rw [hf_eq (y₁ * y₂) (k₁ + k₂) (by rw [zpow_add, hk₁, hk₂]; rfl), zpow_add] }
  obtain ⟨χ, hχ⟩ := exists_char_extend H χ₀
  refine ⟨χ, ?_⟩
  have hval : χ g = χ₀ ⟨g, Subgroup.mem_zpowers g⟩ :=
    DFunLike.congr_fun hχ ⟨g, Subgroup.mem_zpowers g⟩
  rw [hval]
  change f ⟨g, Subgroup.mem_zpowers g⟩ ≠ 1
  rw [hf_eq ⟨g, Subgroup.mem_zpowers g⟩ 1 (zpow_one g), zpow_one]
  exact hζ_ne

/-- The canonical evaluation homomorphism `G →* ((G →* Circle) →* Circle)` for a commutative
group `G`. -/
def finiteEval (G : Type*) [CommGroup G] : G →* ((G →* Circle) →* Circle) where
  toFun g :=
    { toFun := fun χ => χ g
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  map_one' := MonoidHom.ext fun χ => map_one χ
  map_mul' g₁ g₂ := MonoidHom.ext fun χ => map_mul χ g₁ g₂

@[simp]
lemma finiteEval_apply {G : Type*} [CommGroup G] (g : G) (χ : G →* Circle) :
    finiteEval G g χ = χ g := rfl

/-- The canonical bidual evaluation map `finiteEval G` is bijective for every finite commutative
group `G`. -/
theorem finiteEval_bijective (G : Type*) [CommGroup G] [Finite G] :
    Function.Bijective (finiteEval G) := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Finite (G →* Circle) := finite_charGroup G
  have : Fintype (G →* Circle) := Fintype.ofFinite (G →* Circle)
  have : Finite ((G →* Circle) →* Circle) := finite_charGroup (G →* Circle)
  have : Fintype ((G →* Circle) →* Circle) := Fintype.ofFinite _
  have hinj : Function.Injective (finiteEval G) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hne
    obtain ⟨χ, hχ⟩ := exists_char_ne_one hne
    exact hχ (DFunLike.congr_fun hg χ)
  have hcard : Fintype.card G = Fintype.card ((G →* Circle) →* Circle) := by
    rw [card_dual_eq_card (G →* Circle), card_dual_eq_card G]
  exact (Fintype.bijective_iff_injective_and_card (finiteEval G)).2 ⟨hinj, hcard⟩

/-- **Finite Abelian Pontryagin Duality:** For every finite commutative group `G`, the canonical
evaluation map `g ↦ (χ ↦ χ g)` is an isomorphism `G ≃* ((G →* Circle) →* Circle)`. -/
def finite_pontryagin_duality (G : Type*) [CommGroup G] [Finite G] :
    G ≃* ((G →* Circle) →* Circle) :=
  MulEquiv.ofBijective (finiteEval G) (finiteEval_bijective G)

/-- **Topological Bidual Isomorphism for Finite Discrete Abelian Groups:** When `G` is finite and
discrete, the canonical map `pontryaginEvalDual G` is an isomorphism `G ≃* Dual (Dual G)`. -/
def finite_pontryagin_duality_dual (G : Type*) [CommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Finite G] : G ≃* Dual (Dual G) := by
  haveI : Finite (G →* Circle) := finite_charGroup G
  haveI : Finite (Dual G) := Finite.of_equiv (G →* Circle) (dualDiscreteEquiv G).symm.toEquiv
  haveI : T2Space (Dual G) := by
    refine ⟨fun χ₁ χ₂ hne => ?_⟩
    have hex : ∃ g : G, χ₁ g ≠ χ₂ g := by
      by_contra hall
      push Not at hall
      exact hne (ContinuousMonoidHom.ext hall)
    obtain ⟨g, hg⟩ := hex
    obtain ⟨U, V, hU, hV, h1, h2, hdisj⟩ := t2_separation hg
    have hcont : Continuous (fun χ : Dual G => χ g) := continuous_eval_const g
    exact ⟨_, _, hU.preimage hcont, hV.preimage hcont, h1, h2, hdisj.preimage _⟩
  haveI : DiscreteTopology (Dual G) := Finite.instDiscreteTopology
  let e1 : Dual G ≃* (G →* Circle) := dualDiscreteEquiv G
  let e2 : Dual (Dual G) ≃* ((G →* Circle) →* Circle) :=
    (dualDiscreteEquiv (Dual G)).trans
      { toFun := fun Φ => Φ.comp e1.symm.toMonoidHom
        invFun := fun Ψ => Ψ.comp e1.toMonoidHom
        left_inv := fun Φ => MonoidHom.ext fun χ => by simp [e1]
        right_inv := fun Ψ => MonoidHom.ext fun φ => by simp [e1]
        map_mul' := fun _ _ => MonoidHom.ext fun _ => rfl }
  have hbij : Function.Bijective (pontryaginEvalDual G) := by
    have hcomp : e2 ∘ pontryaginEvalDual G = finiteEval G := by
      funext g
      exact MonoidHom.ext fun _ => rfl
    exact (e2.bijective.of_comp_iff' _).1 (by rw [hcomp]; exact finiteEval_bijective G)
  exact MulEquiv.ofBijective (pontryaginEvalDual G) hbij

/-- **Second (Column) Character Orthogonality:** For any `g, h : G` in a finite commutative group,
`∑ χ : G →* Circle, (χ g : ℂ) * star (χ h : ℂ) = if g = h then Fintype.card G else 0`. -/
theorem char_column_orthogonality {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    [Fintype (G →* Circle)] (g h : G) :
    ∑ χ : G →* Circle, (χ g : ℂ) * star (χ h : ℂ) =
      if g = h then (Fintype.card G : ℂ) else 0 := by
  classical
  have horth := char_orthogonality (finiteEval G g) (finiteEval G h)
  have hiff : finiteEval G g = finiteEval G h ↔ g = h :=
    (finiteEval_bijective G).1.eq_iff
  simp only [finiteEval_apply, hiff, card_dual_eq_card G] at horth
  exact horth

/-! #### Annihilator Duality -/

/-- The **annihilator** `H^⊥` of a subgroup `H ≤ G` inside the character group `G →* Circle`:
all characters `χ : G →* Circle` that are identically `1` on `H`. -/
def annihilator {G : Type*} [CommGroup G] (H : Subgroup G) : Subgroup (G →* Circle) where
  carrier := { χ : G →* Circle | ∀ h ∈ H, χ h = 1 }
  one_mem' _ _ := rfl
  mul_mem' h₁ h₂ h hh := by simp [h₁ h hh, h₂ h hh]
  inv_mem' h₁ h hh := by simp [h₁ h hh]

@[simp]
lemma mem_annihilator {G : Type*} [CommGroup G] {H : Subgroup G} {χ : G →* Circle} :
    χ ∈ annihilator H ↔ ∀ h ∈ H, χ h = 1 := Iff.rfl

/-- **Annihilator–Quotient Isomorphism (`H^⊥ ≃* (G / H)^`):** Characters of `G` vanishing on
`H` correspond canonically to characters of the quotient group `G ⧸ H`. -/
def annihilator_equiv_quotient_dual {G : Type*} [CommGroup G] (H : Subgroup G) :
    annihilator H ≃* ((G ⧸ H) →* Circle) where
  toFun χ := QuotientGroup.lift H χ.1 χ.2
  invFun ψ :=
    ⟨ψ.comp (QuotientGroup.mk' H), fun h hh => by
      change ψ (QuotientGroup.mk h) = 1
      rw [(QuotientGroup.eq_one_iff h).2 hh, map_one]⟩
  left_inv χ := Subtype.ext <| MonoidHom.ext fun _ => rfl
  right_inv ψ := MonoidHom.ext fun q => QuotientGroup.induction_on q fun _ => rfl
  map_mul' _ _ := MonoidHom.ext fun q => QuotientGroup.induction_on q fun _ => rfl

/-- **Dual Quotient–Subgroup Isomorphism (`G^ / H^⊥ ≃* H^`):** Restricting characters from `G`
to `H` has kernel `H^⊥` and is surjective, yielding `(G^ ⧸ H^⊥) ≃* H^`. -/
def dual_quotient_annihilator_equiv {G : Type*} [CommGroup G] [Finite G]
    (H : Subgroup G) : ((G →* Circle) ⧸ annihilator H) ≃* (H →* Circle) := by
  let res : (G →* Circle) →* (H →* Circle) :=
    { toFun := fun χ => χ.comp H.subtype
      map_one' := MonoidHom.ext fun _ => rfl
      map_mul' := fun _ _ => MonoidHom.ext fun _ => rfl }
  have hker : res.ker = annihilator H := by
    ext χ
    simp [res, MonoidHom.mem_ker, DFunLike.ext_iff]
  exact (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective res (char_restrict_surjective H))

/-- **Annihilator Cardinality Identity (`|H| · |H^⊥| = |G|`).** -/
theorem annihilator_card_mul {G : Type*} [CommGroup G] [Fintype G] (H : Subgroup G)
    [Fintype H] [Fintype (annihilator H)] :
    Fintype.card H * Fintype.card (annihilator H) = Fintype.card G := by
  classical
  have : Fintype (G ⧸ H) := Fintype.ofFinite (G ⧸ H)
  have : Finite ((G ⧸ H) →* Circle) := finite_charGroup (G ⧸ H)
  have : Fintype ((G ⧸ H) →* Circle) := Fintype.ofFinite _
  have h1 : Fintype.card (annihilator H) = Fintype.card (G ⧸ H) := by
    rw [Fintype.card_congr (annihilator_equiv_quotient_dual H).toEquiv,
      card_dual_eq_card (G ⧸ H)]
  rw [h1, mul_comm]
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup H
  rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
  exact hlag.symm

/-- **Pontryagin's Double Annihilator Theorem (`(H^⊥)^⊥ = H`):** For any subgroup `H` of a
finite commutative group `G`, an element `g : G` is annihilated by all characters in `H^⊥` if and
only if `g ∈ H`. -/
theorem double_annihilator_eq {G : Type*} [CommGroup G] [Finite G] (H : Subgroup G) :
    { g : G | ∀ χ ∈ annihilator H, χ g = 1 } = (H : Set G) := by
  ext g
  constructor
  · intro hg
    by_contra hnot
    have hq_ne : (QuotientGroup.mk g : G ⧸ H) ≠ 1 := fun h1 =>
      hnot ((QuotientGroup.eq_one_iff g).1 h1)
    obtain ⟨ψ, hψ⟩ := exists_char_ne_one hq_ne
    let χ : G →* Circle := ψ.comp (QuotientGroup.mk' H)
    have hχ_mem : χ ∈ annihilator H := fun h hh => by
      change ψ (QuotientGroup.mk h) = 1
      rw [(QuotientGroup.eq_one_iff h).2 hh, map_one]
    exact hψ (hg χ hχ_mem)
  · intro hg χ hχ
    exact hχ g hg

/-! #### Finite Fourier Inversion & Plancherel–Parseval Theorem -/

/-- The **discrete Fourier transform** on a finite commutative group `G`:
`f̂(χ) = ∑ g : G, f(g) * conj(χ(g))`. -/
def fourierTransform {G : Type*} [CommGroup G] [Fintype G]
    (f : G → ℂ) (χ : G →* Circle) : ℂ :=
  ∑ g : G, f g * star (χ g : ℂ)

/-- **Finite Fourier Inversion Theorem:** Every function `f : G → ℂ` on a finite commutative
group is recovered from its Fourier transform by
`f(g) = |G|⁻¹ * ∑ χ : G^, f̂(χ) * χ(g)`. -/
theorem finite_fourier_inversion {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* Circle)] (f : G → ℂ) (g : G) :
    f g = (Fintype.card G : ℂ)⁻¹ *
      ∑ χ : G →* Circle, fourierTransform f χ * (χ g : ℂ) := by
  classical
  have hsum : ∑ χ : G →* Circle, fourierTransform f χ * (χ g : ℂ) =
      (Fintype.card G : ℂ) * f g := by
    calc ∑ χ : G →* Circle, fourierTransform f χ * (χ g : ℂ)
        = ∑ χ : G →* Circle, ∑ h : G, f h * ((χ g : ℂ) * star (χ h : ℂ)) := by
          refine Finset.sum_congr rfl fun χ _ => ?_
          rw [fourierTransform, Finset.sum_mul]
          refine Finset.sum_congr rfl fun h _ => by ring
      _ = ∑ h : G, ∑ χ : G →* Circle, f h * ((χ g : ℂ) * star (χ h : ℂ)) :=
          Finset.sum_comm
      _ = ∑ h : G, f h * ∑ χ : G →* Circle, (χ g : ℂ) * star (χ h : ℂ) := by
          refine Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ h : G, f h * (if g = h then (Fintype.card G : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun h _ => by rw [char_column_orthogonality g h]
      _ = (Fintype.card G : ℂ) * f g := by
          simp [mul_comm]
  rw [hsum]
  have hne : (Fintype.card G : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos_iff.2 ⟨1⟩).ne'
  rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- **Parseval Inner Product Identity:** For `f₁, f₂ : G → ℂ`,
`∑ χ, f̂₁(χ) * conj(f̂₂(χ)) = |G| * ∑ g, f₁(g) * conj(f₂(g))`. -/
theorem finite_parseval {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* Circle)] (f₁ f₂ : G → ℂ) :
    ∑ χ : G →* Circle, fourierTransform f₁ χ * star (fourierTransform f₂ χ) =
      (Fintype.card G : ℂ) * ∑ g : G, f₁ g * star (f₂ g) := by
  classical
  calc ∑ χ : G →* Circle, fourierTransform f₁ χ * star (fourierTransform f₂ χ)
      = ∑ χ : G →* Circle,
          (∑ g : G, f₁ g * star (χ g : ℂ)) * (∑ h : G, star (f₂ h) * (χ h : ℂ)) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        simp only [fourierTransform, star_sum, star_mul', star_star]
    _ = ∑ χ : G →* Circle, ∑ g : G, ∑ h : G,
          (f₁ g * star (f₂ h)) * ((χ h : ℂ) * star (χ g : ℂ)) := by
        refine Finset.sum_congr rfl fun χ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun h _ => by ring
    _ = ∑ g : G, ∑ χ : G →* Circle, ∑ h : G,
          (f₁ g * star (f₂ h)) * ((χ h : ℂ) * star (χ g : ℂ)) := Finset.sum_comm
    _ = ∑ g : G, ∑ h : G, ∑ χ : G →* Circle,
          (f₁ g * star (f₂ h)) * ((χ h : ℂ) * star (χ g : ℂ)) := by
        refine Finset.sum_congr rfl fun g _ => Finset.sum_comm
    _ = ∑ g : G, ∑ h : G,
          (f₁ g * star (f₂ h)) * ∑ χ : G →* Circle, (χ h : ℂ) * star (χ g : ℂ) := by
        refine Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun h _ => (Finset.mul_sum _ _ _).symm
    _ = ∑ g : G, ∑ h : G,
          (f₁ g * star (f₂ h)) * (if h = g then (Fintype.card G : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun g _ =>
          Finset.sum_congr rfl fun h _ => by rw [char_column_orthogonality h g]
    _ = ∑ g : G, (f₁ g * star (f₂ g)) * (Fintype.card G : ℂ) := by
        refine Finset.sum_congr rfl fun g _ => by simp
    _ = (Fintype.card G : ℂ) * ∑ g : G, f₁ g * star (f₂ g) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun g _ => by ring

/-- **Plancherel Theorem:** For any `f : G → ℂ` on a finite commutative group `G`,
`∑ χ : G^, ‖f̂(χ)‖ ^ 2 = |G| * ∑ g : G, ‖f(g)‖ ^ 2`. -/
theorem finite_plancherel {G : Type*} [CommGroup G] [Fintype G]
    [Fintype (G →* Circle)] (f : G → ℂ) :
    ∑ χ : G →* Circle, ‖fourierTransform f χ‖ ^ 2 =
      (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 := by
  have hp := finite_parseval f f
  have hre := congrArg Complex.re hp
  have hnorm : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, ← Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp only [Complex.re_sum, hnorm] at hre
  have hrhs : ((Fintype.card G : ℂ) * ∑ g : G, f g * star (f g)).re =
      (Fintype.card G : ℝ) * ∑ g : G, ‖f g‖ ^ 2 := by
    have hnat : ((Fintype.card G : ℂ)) = ((Fintype.card G : ℝ) : ℂ) := by norm_cast
    rw [hnat, Complex.re_ofReal_mul, Complex.re_sum]
    simp_rw [hnorm]
  rw [hrhs] at hre
  exact hre

end FiniteAbelianDuality

/-! ### Part 3: Compact–Discrete Pontryagin Duality for `ℤ` and `S¹` -/

section CompactDiscreteDuality

/-- **Dual of `ℤ` is `S¹` (`Dual ℤ ≃* Circle`):** Evaluation at the generator `1 : ℤ` gives
an explicit group isomorphism from `Dual (Multiplicative ℤ)` onto `Circle`. -/
def dual_int_equiv_circle : Dual (Multiplicative ℤ) ≃* Circle where
  toFun χ := χ (Multiplicative.ofAdd 1)
  invFun z :=
    { toFun := fun n => z ^ (Multiplicative.toAdd n)
      map_one' := by simp
      map_mul' := fun a b => by
        change z ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) =
          z ^ Multiplicative.toAdd a * z ^ Multiplicative.toAdd b
        exact zpow_add z _ _
      continuous_toFun := continuous_of_discreteTopology }
  left_inv χ := ContinuousMonoidHom.ext fun n => by
    change χ (Multiplicative.ofAdd 1) ^ (Multiplicative.toAdd n) = χ n
    rw [← map_zpow]
    congr 1
    change Multiplicative.ofAdd (Multiplicative.toAdd n • (1 : ℤ)) = n
    simp
  right_inv z := by
    change z ^ (1 : ℤ) = z
    exact zpow_one z
  map_mul' _ _ := rfl

@[simp]
lemma dual_int_equiv_circle_apply (χ : Dual (Multiplicative ℤ)) :
    dual_int_equiv_circle χ = χ (Multiplicative.ofAdd 1) := rfl

@[simp]
lemma dual_int_equiv_circle_symm_apply (z : Circle) (n : Multiplicative ℤ) :
    dual_int_equiv_circle.symm z n = z ^ (Multiplicative.toAdd n) := rfl

/-- **Topological Dual of `ℤ` is `S¹` (`Dual ℤ ≃ₜ Circle`):** The isomorphism
`dual_int_equiv_circle` is a homeomorphism for the compact-open topology on
`Dual (Multiplicative ℤ)`. -/
def dual_int_homeomorph_circle : Dual (Multiplicative ℤ) ≃ₜ Circle where
  toEquiv := dual_int_equiv_circle.toEquiv
  continuous_toFun := continuous_eval_const (Multiplicative.ofAdd (1 : ℤ))
  continuous_invFun := by
    rw [(ContinuousMonoidHom.isInducing_toContinuousMap (Multiplicative ℤ) Circle).continuous_iff]
    refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    rw [continuous_iff_continuousAt]
    rintro ⟨z, n⟩
    have hcont_z : Continuous (fun w : Circle => w ^ (Multiplicative.toAdd n)) :=
      continuous_zpow (Multiplicative.toAdd n)
    have hnhds : {p : Circle × Multiplicative ℤ | p.2 = n} ∈ 𝓝 (z, n) := by
      have hopen : IsOpen ({n} : Set (Multiplicative ℤ)) := isOpen_discrete _
      exact (hopen.preimage continuous_snd).mem_nhds rfl
    refine ContinuousAt.congr (f := fun p : Circle × Multiplicative ℤ =>
        p.1 ^ (Multiplicative.toAdd n)) ?_ ?_
    · exact (hcont_z.comp continuous_fst).continuousAt
    · filter_upwards [hnhds] with p hp
      change p.1 ^ Multiplicative.toAdd n = p.1 ^ Multiplicative.toAdd p.2
      rw [hp]

/-- For each integer `n : ℤ`, the `n`-th power map `z ↦ z ^ n` is a continuous character of
`Circle`. -/
def circleZPowHom (n : ℤ) : Dual Circle where
  toFun z := z ^ n
  map_one' := one_zpow n
  map_mul' z₁ z₂ := mul_zpow z₁ z₂ n
  continuous_toFun := continuous_zpow n

@[simp]
lemma circleZPowHom_apply (n : ℤ) (z : Circle) : circleZPowHom n z = z ^ n := rfl

/-- Auxiliary lemma: if `z : Circle` lies in the open right half-plane `Re(z) > 0`, then
`Circle.exp (Real.arcsin (z : ℂ).im) = z`. -/
private lemma circle_exp_arcsin_im {z : Circle} (hre : 0 < (z : ℂ).re) :
    Circle.exp (Real.arcsin (z : ℂ).im) = z := by
  apply Subtype.ext
  rw [Circle.coe_exp, Complex.exp_mul_I]
  have hnorm : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at h
    nlinarith
  have him_le : |(z : ℂ).im| ≤ 1 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg (z : ℂ).re]
  have hsin : Real.sin (Real.arcsin (z : ℂ).im) = (z : ℂ).im :=
    Real.sin_arcsin (abs_le.1 him_le).1 (abs_le.1 him_le).2
  have hcos : Real.cos (Real.arcsin (z : ℂ).im) = (z : ℂ).re := by
    rw [Real.cos_arcsin]
    have hsq : 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 := by linarith
    rw [hsq, Real.sqrt_sq hre.le]
  apply Complex.ext
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos]
  · simp [← Complex.ofReal_cos, ← Complex.ofReal_sin, hsin]

/-- Auxiliary lemma: if `z : Circle` satisfies `|(z : ℂ).im| < 1 / 2`, then
`|Real.arcsin (z : ℂ).im| < Real.pi / 6`. -/
private lemma abs_arcsin_im_lt_pi_div_six {z : Circle} (him : |(z : ℂ).im| < 1 / 2) :
    |Real.arcsin (z : ℂ).im| < Real.pi / 6 := by
  have hpi6 : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [abs_lt] at him ⊢
  constructor
  · have hneg : Real.arcsin (-(1 / 2)) = -(Real.pi / 6) := by
      rw [Real.arcsin_neg, hpi6]
    rw [← hneg]
    exact Real.arcsin_lt_arcsin (by norm_num) him.1 (by linarith)
  · rw [← hpi6]
    exact Real.arcsin_lt_arcsin (by linarith) him.2 (by norm_num)

/-- **Pontryagin's Classification of Continuous Characters of `S¹` (1934, §§1–2):**
Every continuous character `χ : Circle →ₜ* Circle` is of the form `z ↦ z ^ n` for a unique
integer `n : ℤ`. -/
theorem dual_circle_classification (χ : Dual Circle) :
    ∃! n : ℤ, ∀ z : Circle, χ z = z ^ n := by
  -- Step 1: Uniqueness helper
  have huniq : ∀ n m : ℤ, (∀ z : Circle, z ^ n = z ^ m) → n = m := by
    intro n m hnm
    by_contra hne
    set k : ℤ := n - m
    have hk : k ≠ 0 := sub_ne_zero.2 hne
    have hkR : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    let z : Circle := Circle.exp (Real.pi / k)
    have hzk : z ^ k = 1 := by
      rw [zpow_sub, hnm z, mul_inv_cancel]
    have hzk' : z ^ k = Circle.exp Real.pi := by
      change Circle.exp (Real.pi / k) ^ k = Circle.exp Real.pi
      rw [← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hkR]
    rw [hzk'] at hzk
    have hpi : (Circle.exp Real.pi : ℂ) = -1 := by
      rw [Circle.coe_exp, Complex.exp_pi_mul_I]
    have h1 : (Circle.exp Real.pi : ℂ) = 1 := congrArg Subtype.val hzk
    rw [hpi] at h1
    norm_num at h1
  -- Step 2: Existence via local arcsin lift on a neighborhood of 0
  suffices hex : ∃ n : ℤ, ∀ z : Circle, χ z = z ^ n by
    obtain ⟨n, hn⟩ := hex
    exact ⟨n, hn, fun m hm => huniq m n fun z => (hm z).symm.trans (hn z)⟩
  let f : ℝ → Circle := fun t => χ (Circle.exp (2 * Real.pi * t))
  have hf_cont : Continuous f :=
    χ.continuous.comp (Circle.exp.continuous.comp (continuous_const.mul continuous_id))
  have hf_add : ∀ x y : ℝ, f (x + y) = f x * f y := fun x y => by
    simp only [f, mul_add, Circle.exp_add, map_mul]
  have hf_zero : f 0 = 1 := by simp [f]
  have hf_one : f 1 = 1 := by
    simp [f]
  have hf_nsmul : ∀ (n : ℕ) (t : ℝ), f (n * t) = (f t) ^ n := by
    intro n t
    induction n with
    | zero => simp [hf_zero]
    | succ k ih =>
      push_cast
      rw [add_mul, one_mul, hf_add, ih, pow_succ]
  have hf_neg : ∀ t : ℝ, f (-t) = (f t)⁻¹ := fun t => by
    apply eq_inv_of_mul_eq_one_left
    rw [← hf_add, neg_add_cancel, hf_zero]
  -- Open neighborhood V = {z : Circle | 0 < Re z ∧ |Im z| < 1/2} of 1
  let V : Set Circle := { z : Circle | 0 < (z : ℂ).re ∧ |(z : ℂ).im| < 1 / 2 }
  have hV_open : IsOpen V := by
    have hre : Continuous (fun z : Circle => (z : ℂ).re) :=
      Complex.continuous_re.comp continuous_subtype_val
    have him : Continuous (fun z : Circle => |(z : ℂ).im|) :=
      continuous_abs.comp (Complex.continuous_im.comp continuous_subtype_val)
    exact (isOpen_lt continuous_const hre).inter (isOpen_lt him continuous_const)
  have h1V : (1 : Circle) ∈ V := by
    simp [V]
  have h0V : (0 : ℝ) ∈ f ⁻¹' V := by
    simpa [hf_zero] using h1V
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.isOpen_iff.1 (hV_open.preimage hf_cont) 0 h0V
  have hf_in_V : ∀ t : ℝ, |t| < δ → f t ∈ V := fun t ht => by
    apply hδ
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  -- Local logarithm θ(t) := arcsin((f t : ℂ).im)
  let θ : ℝ → ℝ := fun t => Real.arcsin ((f t : ℂ).im)
  have hθ_cont : Continuous θ :=
    Real.continuous_arcsin.comp (Complex.continuous_im.comp (continuous_subtype_val.comp hf_cont))
  have hθ_exp : ∀ t : ℝ, |t| < δ → Circle.exp (θ t) = f t := fun t ht =>
    circle_exp_arcsin_im (hf_in_V t ht).1
  have hθ_bound : ∀ t : ℝ, |t| < δ → |θ t| < Real.pi / 6 := fun t ht =>
    abs_arcsin_im_lt_pi_div_six (hf_in_V t ht).2
  -- Local additivity of θ on (-δ, δ)
  have hθ_add : ∀ u v : ℝ,
      |u| < δ → |v| < δ → |u + v| < δ → θ (u + v) = θ u + θ v := by
    intro u v hu hv huv
    have hexp : Circle.exp (θ u + θ v - θ (u + v)) = 1 := by
      rw [sub_eq_add_neg, Circle.exp_add, Circle.exp_add, Circle.exp_neg,
        hθ_exp u hu, hθ_exp v hv, hθ_exp (u + v) huv, ← hf_add, mul_inv_cancel]
    obtain ⟨k, hk⟩ := Circle.exp_eq_one.1 hexp
    have hlt : |θ u + θ v - θ (u + v)| < 2 * Real.pi := by
      have h1 := hθ_bound u hu
      have h2 := hθ_bound v hv
      have h3 := hθ_bound (u + v) huv
      have hpi := Real.pi_pos
      rw [abs_lt] at h1 h2 h3 ⊢
      constructor <;> linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        exact_mod_cast Int.one_le_abs hkne
      have hge : 2 * Real.pi ≤ |θ u + θ v - θ (u + v)| := by
        rw [hk, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        nlinarith [Real.pi_pos]
      linarith
    rw [hk0, Int.cast_zero, zero_mul] at hk
    linarith
  -- Local ℕ-homogeneity on [0, δ/2]
  set δ₀ : ℝ := δ / 2
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_lt : δ₀ < δ := by dsimp only [δ₀]; linarith
  have hθ_nat : ∀ (m : ℕ) (hm : 0 < m) (k : ℕ), k ≤ m →
      θ ((k : ℝ) * (δ₀ / m)) = (k : ℝ) * θ (δ₀ / m) := by
    intro m hm k hk
    induction k with
    | zero =>
      simp only [Nat.cast_zero, zero_mul]
      simp [θ, hf_zero]
    | succ j ih =>
      have hj : j ≤ m := by omega
      have hjm : (j : ℝ) ≤ m := Nat.cast_le.2 hj
      have hjm1 : ((j + 1 : ℕ) : ℝ) ≤ m := Nat.cast_le.2 hk
      have hmR : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have hu : |(j : ℝ) * (δ₀ / m)| < δ := by
        rw [abs_of_nonneg (by positivity)]
        have : (j : ℝ) * (δ₀ / m) ≤ δ₀ := by
          rw [mul_div_assoc', div_le_iff₀ hmR]
          nlinarith
        linarith
      have hv : |δ₀ / m| < δ := by
        rw [abs_of_nonneg (by positivity)]
        have : δ₀ / m ≤ δ₀ := div_le_self hδ₀_pos.le (by exact_mod_cast hm)
        linarith
      have huv : |(j : ℝ) * (δ₀ / m) + δ₀ / m| < δ := by
        have heq : (j : ℝ) * (δ₀ / m) + δ₀ / m = ((j + 1 : ℕ) : ℝ) * (δ₀ / m) := by
          push_cast; ring
        rw [heq, abs_of_nonneg (by positivity)]
        have : ((j + 1 : ℕ) : ℝ) * (δ₀ / m) ≤ δ₀ := by
          rw [mul_div_assoc', div_le_iff₀ hmR]
          nlinarith
        linarith
      have hstep := hθ_add ((j : ℝ) * (δ₀ / m)) (δ₀ / m) hu hv huv
      have heq : ((j + 1 : ℕ) : ℝ) * (δ₀ / m) = (j : ℝ) * (δ₀ / m) + δ₀ / m := by
        push_cast; ring
      rw [heq, hstep, ih hj]
      push_cast; ring
  -- Rational linearity on [0, δ₀], extended to all of [0, δ₀] by continuity
  set α : ℝ := θ δ₀ / δ₀
  have hθ_rat : ∀ (m : ℕ) (hm : 0 < m) (k : ℕ), k ≤ m →
      θ ((k : ℝ) * (δ₀ / m)) = α * ((k : ℝ) * (δ₀ / m)) := by
    intro m hm k hk
    have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
    have hfull := hθ_nat m hm m le_rfl
    rw [mul_div_cancel₀ _ hmR] at hfull
    have hunit : θ (δ₀ / m) = θ δ₀ / m := by
      rw [hfull, mul_div_cancel_left₀ _ hmR]
    rw [hθ_nat m hm k hk, hunit]
    dsimp only [α]
    field_simp [hδ₀_pos.ne', hmR]
  have hθ_Icc : ∀ t ∈ Set.Icc (0 : ℝ) δ₀, θ t = α * t := by
    intro t ⟨ht0, htδ⟩
    let seq : ℕ → ℝ := fun m =>
      (Nat.floor ((m + 1 : ℕ) * (t / δ₀)) : ℝ) * (δ₀ / (m + 1 : ℕ))
    have hseq_eq : ∀ m : ℕ, θ (seq m) = α * seq m := fun m => by
      have hm : 0 < m + 1 := Nat.succ_pos m
      have hle : Nat.floor ((m + 1 : ℕ) * (t / δ₀)) ≤ m + 1 := by
        refine Nat.floor_le_of_le ?_
        have : t / δ₀ ≤ 1 := (div_le_one hδ₀_pos).2 htδ
        have hm0 : (0 : ℝ) ≤ (m + 1 : ℕ) := Nat.cast_nonneg _
        nlinarith
      exact hθ_rat (m + 1) hm _ hle
    have hseq_tendsto : Tendsto seq atTop (𝓝 t) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (δ₀ / ε)
      refine ⟨N, fun m hm => ?_⟩
      rw [Real.dist_eq]
      have hm1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      set u : ℝ := (m + 1 : ℕ) * (t / δ₀)
      have hu0 : 0 ≤ u := by positivity
      have hfl_le : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu0
      have hfl_gt : u - 1 < (Nat.floor u : ℝ) := by linarith [Nat.lt_floor_add_one u]
      have hseq_le : seq m ≤ t := by
        dsimp only [seq]
        have : u * (δ₀ / (m + 1 : ℕ)) = t := by
          dsimp only [u]; field_simp [hδ₀_pos.ne', hm1.ne']
        nlinarith [div_pos hδ₀_pos hm1]
      have hseq_gt : t - δ₀ / (m + 1 : ℕ) < seq m := by
        dsimp only [seq]
        have : (u - 1) * (δ₀ / (m + 1 : ℕ)) = t - δ₀ / (m + 1 : ℕ) := by
          dsimp only [u]; field_simp [hδ₀_pos.ne', hm1.ne']
        nlinarith [div_pos hδ₀_pos hm1]
      have hbd : δ₀ / (m + 1 : ℕ) < ε := by
        rw [div_lt_iff₀ hm1]
        have hN' : δ₀ < (N : ℝ) * ε := (div_lt_iff₀ hε).1 hN
        have hmN : (N : ℝ) < (m + 1 : ℕ) := by
          exact_mod_cast (Nat.lt_succ_of_le hm)
        nlinarith
      rw [abs_lt]
      constructor <;> linarith
    have h1 : Tendsto (fun m => θ (seq m)) atTop (𝓝 (θ t)) :=
      (hθ_cont.tendsto t).comp hseq_tendsto
    have h2 : Tendsto (fun m => α * seq m) atTop (𝓝 (α * t)) :=
      ((continuous_const.mul continuous_id).tendsto t).comp hseq_tendsto
    have h1' : Tendsto (fun m => α * seq m) atTop (𝓝 (θ t)) := by
      simpa [hseq_eq] using h1
    exact tendsto_nhds_unique h1' h2
  -- Step 3: Extend f t = Circle.exp (α * t) from [0, δ₀] to all t : ℝ
  have hf_nonneg : ∀ t : ℝ, 0 ≤ t → f t = Circle.exp (α * t) := by
    intro t ht
    obtain ⟨m, hm⟩ := exists_nat_gt (t / δ₀)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
    have ht_div : t / (m + 1 : ℕ) ∈ Set.Icc (0 : ℝ) δ₀ := by
      refine ⟨by positivity, ?_⟩
      rw [div_le_iff₀ hm1_pos]
      have : t < (m : ℝ) * δ₀ := (div_lt_iff₀ hδ₀_pos).1 hm
      have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
      nlinarith
    have habs : |t / (m + 1 : ℕ)| < δ := by
      rw [abs_of_nonneg ht_div.1]
      linarith [ht_div.2]
    have hsmall : f (t / (m + 1 : ℕ)) = Circle.exp (α * (t / (m + 1 : ℕ))) := by
      rw [← hθ_Icc _ ht_div, hθ_exp _ habs]
    calc f t = f ((m + 1 : ℕ) * (t / (m + 1 : ℕ))) := by
            rw [mul_div_cancel₀ _ hm1_pos.ne']
      _ = (f (t / (m + 1 : ℕ))) ^ (m + 1) := hf_nsmul (m + 1) _
      _ = (Circle.exp (α * (t / (m + 1 : ℕ)))) ^ (m + 1) := by rw [hsmall]
      _ = Circle.exp ((m + 1 : ℕ) * (α * (t / (m + 1 : ℕ)))) := by
            rw [← Circle.exp_nsmul, nsmul_eq_mul]
      _ = Circle.exp (α * t) := by
            congr 1; field_simp [hm1_pos.ne']
  have hf_all : ∀ t : ℝ, f t = Circle.exp (α * t) := by
    intro t
    by_cases ht : 0 ≤ t
    · exact hf_nonneg t ht
    · push Not at ht
      rw [show t = -(-t) by ring, hf_neg, hf_nonneg (-t) (by linarith), ← Circle.exp_neg]
      congr 1; ring
  -- Step 4: Periodicity f 1 = 1 forces α = n * (2 * π) for an integer n
  have hα_exp : Circle.exp α = 1 := by
    have := hf_all 1
    rw [hf_one, mul_one] at this
    exact this.symm
  obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 hα_exp
  refine ⟨n, fun z => ?_⟩
  obtain ⟨s, rfl⟩ := Circle.exp_surjective z
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  calc χ (Circle.exp s)
      = χ (Circle.exp (2 * Real.pi * (s / (2 * Real.pi)))) := by
          rw [mul_div_cancel₀ _ h2pi]
    _ = f (s / (2 * Real.pi)) := rfl
    _ = Circle.exp (α * (s / (2 * Real.pi))) := hf_all _
    _ = Circle.exp ((n : ℝ) * s) := by
          rw [hn]; congr 1; field_simp [h2pi]
    _ = (Circle.exp s) ^ n := by
          rw [← Circle.exp_zsmul, zsmul_eq_mul]

/-- **Dual of `S¹` is `ℤ` (`Dual Circle ≃* Multiplicative ℤ`):** The map `n ↦ (z ↦ z ^ n)` is
a group isomorphism `Multiplicative ℤ ≃* Dual Circle`, inverted here as
`Dual Circle ≃* Multiplicative ℤ`. -/
def dual_circle_equiv_int : Dual Circle ≃* Multiplicative ℤ :=
  (MulEquiv.ofBijective
    ({ toFun := fun n : Multiplicative ℤ => circleZPowHom (Multiplicative.toAdd n)
       map_one' := ContinuousMonoidHom.ext fun z => by
         change z ^ (0 : ℤ) = 1
         exact zpow_zero z
       map_mul' := fun a b => ContinuousMonoidHom.ext fun z => by
         change z ^ (Multiplicative.toAdd a + Multiplicative.toAdd b) =
           z ^ Multiplicative.toAdd a * z ^ Multiplicative.toAdd b
         exact zpow_add z _ _ } : Multiplicative ℤ →* Dual Circle)
    ⟨by
      intro a b hab
      have hcl := dual_circle_classification (circleZPowHom (Multiplicative.toAdd a))
      have ha : ∀ z : Circle, circleZPowHom (Multiplicative.toAdd a) z =
          z ^ (Multiplicative.toAdd a) := fun _ => rfl
      have hb : ∀ z : Circle, circleZPowHom (Multiplicative.toAdd a) z =
          z ^ (Multiplicative.toAdd b) := fun z => DFunLike.congr_fun hab z
      exact Multiplicative.toAdd.injective (hcl.unique ha hb),
     by
      intro χ
      obtain ⟨n, hn, _⟩ := dual_circle_classification χ
      refine ⟨Multiplicative.ofAdd n, ContinuousMonoidHom.ext fun z => (hn z).symm⟩⟩).symm

@[simp]
lemma dual_circle_equiv_int_symm_apply (n : Multiplicative ℤ) (z : Circle) :
    dual_circle_equiv_int.symm n z = z ^ (Multiplicative.toAdd n) := rfl

/-- **Discreteness of `Dual S¹`:** In the compact-open topology, `Dual Circle` is a discrete
topological group. -/
theorem dual_circle_discreteTopology : DiscreteTopology (Dual Circle) := by
  let U : Set Circle := { z : Circle | 0 < (z : ℂ).re }
  have hU_open : IsOpen U :=
    isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
  have hS_open : IsOpen { f : C(Circle, Circle) | Set.MapsTo (⇑f) Set.univ U } :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ hU_open
  have hpre_open : IsOpen { χ : Dual Circle | ∀ z : Circle, 0 < (χ z : ℂ).re } := by
    have hcont := (ContinuousMonoidHom.isInducing_toContinuousMap Circle Circle).continuous
    simpa [Set.MapsTo, U] using hS_open.preimage hcont
  have hsing :
      { χ : Dual Circle | ∀ z : Circle, 0 < (χ z : ℂ).re } = {(1 : Dual Circle)} := by
    ext χ
    constructor
    · intro hχ
      obtain ⟨n, hn, _⟩ := dual_circle_classification χ
      have hn0 : n = 0 := by
        by_contra hne
        have hnR : (n : ℝ) ≠ 0 := Int.cast_ne_zero.2 hne
        have hpos := hχ (Circle.exp (Real.pi / n))
        rw [hn, ← Circle.exp_zsmul, zsmul_eq_mul, mul_div_cancel₀ _ hnR,
          Circle.coe_exp, Complex.exp_pi_mul_I] at hpos
        norm_num at hpos
      subst hn0
      exact ContinuousMonoidHom.ext fun z => by simpa using hn z
    · intro hχ
      rw [Set.mem_singleton_iff.1 hχ]
      intro z
      simp
  rw [hsing] at hpre_open
  rw [discreteTopology_iff_isOpen_singleton]
  intro χ
  have htr : IsOpen ((fun ψ : Dual Circle => ψ * χ⁻¹) ⁻¹' {(1 : Dual Circle)}) :=
    hpre_open.preimage (continuous_id.mul continuous_const)
  have heq : (fun ψ : Dual Circle => ψ * χ⁻¹) ⁻¹' {(1 : Dual Circle)} = {χ} := by
    ext ψ
    simp
  rwa [heq] at htr

/-- **Topological Dual of `S¹` is `ℤ` (`Dual Circle ≃ₜ Multiplicative ℤ`):**
The isomorphism `dual_circle_equiv_int` is a homeomorphism. -/
def dual_circle_homeomorph_int : Dual Circle ≃ₜ Multiplicative ℤ :=
  haveI : DiscreteTopology (Dual Circle) := dual_circle_discreteTopology
  { toEquiv := dual_circle_equiv_int.toEquiv
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }

/-- The canonical bidual evaluation map `pontryaginEvalDual (Multiplicative ℤ)` is bijective. -/
theorem pontryaginEvalDual_int_bijective :
    Function.Bijective (pontryaginEvalDual (Multiplicative ℤ)) := by
  let e : Dual (Multiplicative ℤ) ≃ₜ Circle := dual_int_homeomorph_circle
  constructor
  · intro n₁ n₂ h
    have heq :
        ∀ z : Circle, z ^ (Multiplicative.toAdd n₁) = z ^ (Multiplicative.toAdd n₂) := by
      intro z
      have h1 := DFunLike.congr_fun h (dual_int_equiv_circle.symm z)
      simpa using h1
    have hcl := dual_circle_classification (circleZPowHom (Multiplicative.toAdd n₁))
    have h1 : ∀ z : Circle, circleZPowHom (Multiplicative.toAdd n₁) z =
        z ^ (Multiplicative.toAdd n₁) := fun _ => rfl
    have h2 : ∀ z : Circle, circleZPowHom (Multiplicative.toAdd n₁) z =
        z ^ (Multiplicative.toAdd n₂) := heq
    exact Multiplicative.toAdd.injective (hcl.unique h1 h2)
  · intro Φ
    let ψ : Dual Circle :=
      { toFun := fun z => Φ (dual_int_equiv_circle.symm z)
        map_one' := by simp [map_one]
        map_mul' := fun z₁ z₂ => by simp [map_mul]
        continuous_toFun := Φ.continuous.comp e.symm.continuous }
    obtain ⟨n, hn, _⟩ := dual_circle_classification ψ
    refine ⟨Multiplicative.ofAdd n, ContinuousMonoidHom.ext fun χ => ?_⟩
    have hχ : dual_int_equiv_circle.symm (dual_int_equiv_circle χ) = χ :=
      dual_int_equiv_circle.symm_apply_apply χ
    calc pontryaginEvalDual (Multiplicative ℤ) (Multiplicative.ofAdd n) χ
        = χ (Multiplicative.ofAdd n) := rfl
      _ = (dual_int_equiv_circle χ) ^ n := by
          have := DFunLike.congr_fun hχ (Multiplicative.ofAdd n)
          simpa using this.symm
      _ = ψ (dual_int_equiv_circle χ) := (hn (dual_int_equiv_circle χ)).symm
      _ = Φ (dual_int_equiv_circle.symm (dual_int_equiv_circle χ)) := rfl
      _ = Φ χ := by rw [hχ]

/-- **Compact–Discrete Pontryagin Biduality for `ℤ`:** The canonical evaluation homomorphism
`pontryaginEvalDual (Multiplicative ℤ)` is a group isomorphism
`Multiplicative ℤ ≃* Dual (Dual (Multiplicative ℤ))`. -/
def pontryagin_bidual_int :
    Multiplicative ℤ ≃* Dual (Dual (Multiplicative ℤ)) :=
  MulEquiv.ofBijective (pontryaginEvalDual (Multiplicative ℤ)) pontryaginEvalDual_int_bijective

/-- The canonical bidual evaluation map `pontryaginEvalDual Circle` is bijective. -/
theorem pontryaginEvalDual_circle_bijective :
    Function.Bijective (pontryaginEvalDual Circle) := by
  constructor
  · intro z₁ z₂ h
    have h1 := DFunLike.congr_fun h (circleZPowHom 1)
    simpa using h1
  · intro Φ
    let w : Circle := Φ (circleZPowHom 1)
    refine ⟨w, ContinuousMonoidHom.ext fun χ => ?_⟩
    obtain ⟨n, hn, _⟩ := dual_circle_classification χ
    have hχ : χ = (circleZPowHom 1) ^ n := ContinuousMonoidHom.ext fun z => by
      rw [hn z]
      have hz := map_zpow (pontryaginEvalDual Circle z) (circleZPowHom 1) n
      simp only [pontryaginEvalDual_apply, circleZPowHom_apply, zpow_one] at hz
      exact hz.symm
    calc pontryaginEvalDual Circle w χ
        = χ w := rfl
      _ = w ^ n := hn w
      _ = (Φ (circleZPowHom 1)) ^ n := rfl
      _ = Φ ((circleZPowHom 1) ^ n) := (map_zpow Φ _ n).symm
      _ = Φ χ := by rw [← hχ]

/-- **Compact–Discrete Pontryagin Biduality for `S¹`:** The canonical evaluation homomorphism
`pontryaginEvalDual Circle` is a group isomorphism `Circle ≃* Dual (Dual Circle)`. -/
def pontryagin_bidual_circle :
    Circle ≃* Dual (Dual Circle) :=
  MulEquiv.ofBijective (pontryaginEvalDual Circle) pontryaginEvalDual_circle_bijective

end CompactDiscreteDuality

end

end SovietLean.Pontryagin1934
