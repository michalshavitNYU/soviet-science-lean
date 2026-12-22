module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Order.IntermediateValue

/-!
# V. I. Arnold (1966), *Sur la géométrie différentielle des groupes de Lie de dimension infinie et ses applications à l'hydrodynamique des fluides parfaits*

Entry: `entries/mechanics/1966-arnold-geometrie-groupes-lie/`.

This module formalizes the geometric mechanics core of V. I. Arnold's landmark 1966 paper
(*Annales de l'Institut Fourier* **16** (1966), no. 1, 319–361):

1. **Abstract Euler–Arnold Equations on a Metric Lie Algebra (§§2–3):**
   - On a real inner product space `𝔤` equipped with a Lie bracket `⁅·, ·⁆`, Arnold's bilinear
     coadjoint operator `B : 𝔤 → 𝔤 → 𝔤` is defined by `⟪B u v, w⟫ = ⟪u, ⁅v, w⁆⟫` (§2).
     We prove uniqueness and bilinearity of `B` from this defining identity, and construct `B`
     on any finite-dimensional metric Lie algebra via `LinearMap.adjoint`.
   - For a symmetric inertia operator `I : 𝔤 →L[ℝ] 𝔤`, the **Euler–Arnold equation**
     `d/dt (I ω) = B (I ω) ω` (equivalently `⟪I ω', w⟫ = ⟪I ω, ⁅ω, w⁆⟫` for all `w`) unifies
     Euler's rigid-body equations on `𝔰𝔬(3)` and the incompressible Euler equations of an ideal
     fluid on `sdiff(D)`.
   - **Conservation of kinetic energy** (`eulerArnold_energy_conserved`):
     `E(t) = ½ ⟪I (ω t), ω t⟫` satisfies `dE/dt = 0` using only symmetry of `I` and
     skew-symmetry `⁅ω, ω⁆ = 0`.
   - **Conservation of quadratic Casimirs** (`eulerArnold_casimir_conserved`,
     `eulerArnold_normSq_casimir_conserved`): any symmetric `Q` satisfying `⟪Q u, B u v⟫ = 0`
     yields a conserved invariant `½ ⟪Q (I ω), I ω⟫`; in particular, for an `ad`-invariant inner
     product (`B u v = ⁅u, v⁆`), `½ ‖I ω‖²` is conserved.

2. **Levi-Civita Connection, Geodesic Equivalence & Arnold's Curvature Formula (§§3–5):**
   - For a left-invariant metric on a Lie group, the Levi-Civita covariant derivative is
     `∇_u v = ½ (⁅u, v⁆ - B u v - B v u)`. We prove metric compatibility
     `⟪∇_u v, w⟫ + ⟪v, ∇_u w⟫ = 0`, torsion-freeness `∇_u v - ∇_v u = ⁅u, v⁆`, uniqueness of the
     Levi-Civita connection, and equivalence of the geodesic equation `ω' + ∇_ω ω = 0` with the
     Euler–Arnold equation.
   - **Arnold's Curvature Formula (§5, Theorem 5, `arnold_curvature_formula`):**
     For `R(u, v) w = ∇_u (∇_v w) - ∇_v (∇_u w) - ∇_{⁅u, v⁆} w`, we prove
     `⟪R(u, v) v, u⟫ = ⟪δ, δ⟫ + 2 ⟪α, β⟫ - 3 ⟪α, α⟫ - 4 ⟪B_u, B_v⟫`,
     where `2δ = B u v + B v u`, `2α = ⁅u, v⁆`, `2β = B u v - B v u`, `2 B_u = B u u`,
     `2 B_v = B v v`. As a corollary (`arnold_curvature_biinvariant`), a bi-invariant metric has
     nonnegative sectional curvature `⟪R(u, v) v, u⟫ = ¼ ‖⁅u, v⁆‖² ≥ 0`.

3. **Specialization to `SO(3)`: Rigid Body, Curvature & Energy–Casimir Stability (§§6–7):**
   - On `So3 := EuclideanSpace ℝ (Fin 3)` with the cross-product Lie bracket `⁅u, v⁆ = u × v`
     and diagonal inertia `I₁, I₂, I₃`, the abstract Euler–Arnold equation is literally
     equivalent (`rigidBody_iff_eulerArnold_so3`) to Euler's rigid-body equations
     `I₁ ω₁' = (I₂ - I₃) ω₂ ω₃`, `I₂ ω₂' = (I₃ - I₁) ω₃ ω₁`, `I₃ ω₃' = (I₁ - I₂) ω₁ ω₂`,
     immediately yielding conservation of kinetic energy and total angular momentum squared.
   - We compute the exact sectional curvature of `SO(3)` in the `(e₁, e₂)` principal plane
     (`so3_sectional_curvature_principal_plane`):
     `K = ((I₁ - I₂)² + 2 I₃ (I₁ + I₂) - 3 I₃²) / (4 I₁ I₂ I₃)`,
     which can be strictly negative even for physical rigid bodies satisfying `I₁ + I₂ > I₃`.
   - **Arnold's Energy–Casimir Nonlinear Stability Theorems (§7):**
     For `0 < I₁ < I₂ < I₃` and `Ω ≠ 0`, steady rotation about the shortest axis `(Ω, 0, 0)`
     (`arnold_stability_shortest_axis`) and about the longest axis `(0, 0, Ω)`
     (`arnold_stability_longest_axis`) are nonlinearly Lyapunov stable, proved via Arnold's
     conserved quadratic Energy–Casimir combinations `2 C - 2 I₁ E` and `2 I₃ E - 2 C`.
   - **Instability of the Intermediate Axis (`arnold_instability_intermediate_axis`):**
     Steady rotation `(0, Ω, 0)` about the intermediate axis has positive real linearized
     eigenvalue `μ = |Ω| √((I₃ - I₂)(I₂ - I₁) / (I₁ I₃))`
     (`intermediate_axis_linearized_eigenvalue`) and admits explicit `sech`/`tanh` heteroclinic
     flip trajectories on the separatrix `I₁ (I₂ - I₁) ω₁² = I₃ (I₃ - I₂) ω₃²`
     (`intermediate_axis_heteroclinic_solution`), yielding an exact constructive proof of
     nonlinear Lyapunov instability.

| Paper | Lean | Status |
|---|---|---|
| §2 — Arnold's coadjoint operator `B(u, v)` | `IsArnoldB`, `isArnoldB_arnoldBFinDim` | proved |
| §2 — Abstract Euler–Arnold equation | `EulerArnoldAt`, `eulerArnoldAt_iff_weak` | proved |
| §2 — Conservation of kinetic energy | `eulerArnold_energy_conserved` | proved |
| §2 — Conservation of quadratic Casimirs | `eulerArnold_casimir_conserved`, `eulerArnold_normSq_casimir_conserved` | proved |
| §3–§4 — Levi-Civita connection & uniqueness | `arnoldLeviCivita_metric_compat`, `arnoldLeviCivita_torsion_free`, `arnoldLeviCivita_unique` | proved |
| §4 — Geodesic / Euler–Arnold equivalence | `geodesic_iff_eulerArnold_id`, `geodesic_iff_eulerArnold_inertia` | proved |
| §5, Thm. 5 — Arnold's curvature formula | `arnold_curvature_formula`, `arnold_curvature_biinvariant` | proved |
| §6 — `SO(3)` rigid body as Euler–Arnold | `rigidBody_iff_eulerArnold_so3`, `rigidBody_energy_conserved`, `rigidBody_casimir_conserved` | proved |
| §6 — `SO(3)` principal-plane curvature | `so3_sectional_curvature_principal_plane`, `so3_curvature_can_be_negative` | proved |
| §7 — Shortest-axis nonlinear stability | `arnold_stability_shortest_axis` | proved |
| §7 — Longest-axis nonlinear stability | `arnold_stability_longest_axis` | proved |
| §7 — Intermediate-axis instability & flip | `intermediate_axis_linearized_eigenvalue`, `intermediate_axis_heteroclinic_solution`, `arnold_instability_intermediate_axis` | proved |
-/

@[expose] public section

open Real
open scoped RealInnerProductSpace

namespace SovietLean.Arnold1966

/-! ## Section 1: Real Metric Lie Algebras & Arnold's Bilinear Operator `B` (§2) -/

/-- A real Lie algebra bracket on a real inner product space `𝔤`.
Formulated as a standalone extension of `Bracket 𝔤 𝔤` over an existing
`NormedAddCommGroup` / `InnerProductSpace ℝ` to avoid `AddCommGroup` and `Module`
typeclass diamonds with Mathlib's `LieRing` / `LieAlgebra`. -/
class RealLieBracket (𝔤 : Type*) [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤]
    extends Bracket 𝔤 𝔤 where
  add_lie (x y z : 𝔤) : ⁅x + y, z⁆ = ⁅x, z⁆ + ⁅y, z⁆
  lie_add (x y z : 𝔤) : ⁅x, y + z⁆ = ⁅x, y⁆ + ⁅x, z⁆
  smul_lie (c : ℝ) (x y : 𝔤) : ⁅c • x, y⁆ = c • ⁅x, y⁆
  lie_smul (c : ℝ) (x y : 𝔤) : ⁅x, c • y⁆ = c • ⁅x, y⁆
  lie_self (x : 𝔤) : ⁅x, x⁆ = 0
  leibniz_lie (x y z : 𝔤) : ⁅x, ⁅y, z⁆⁆ = ⁅⁅x, y⁆, z⁆ + ⁅y, ⁅x, z⁆⁆

section AbstractLie

variable {𝔤 : Type*} [NormedAddCommGroup 𝔤] [InnerProductSpace ℝ 𝔤] [RealLieBracket 𝔤]

lemma lie_skew (x y : 𝔤) : ⁅x, y⁆ = -⁅y, x⁆ := by
  have h : ⁅x + y, x + y⁆ = 0 := RealLieBracket.lie_self (x + y)
  rw [RealLieBracket.add_lie, RealLieBracket.lie_add, RealLieBracket.lie_add,
      RealLieBracket.lie_self, RealLieBracket.lie_self, zero_add, add_zero] at h
  exact eq_neg_of_add_eq_zero_left h

lemma zero_lie (x : 𝔤) : ⁅(0 : 𝔤), x⁆ = 0 := by
  have h := RealLieBracket.smul_lie (0 : ℝ) (0 : 𝔤) x
  simpa using h

lemma lie_zero (x : 𝔤) : ⁅x, (0 : 𝔤)⁆ = 0 := by
  rw [lie_skew, zero_lie, neg_zero]

lemma neg_lie (x y : 𝔤) : ⁅-x, y⁆ = -⁅x, y⁆ := by
  have h := RealLieBracket.smul_lie (-1 : ℝ) x y
  simpa using h

lemma lie_neg (x y : 𝔤) : ⁅x, -y⁆ = -⁅x, y⁆ := by
  have h := RealLieBracket.lie_smul (-1 : ℝ) x y
  simpa using h

lemma sub_lie (x y z : 𝔤) : ⁅x - y, z⁆ = ⁅x, z⁆ - ⁅y, z⁆ := by
  rw [sub_eq_add_neg, RealLieBracket.add_lie, neg_lie, sub_eq_add_neg]

lemma lie_sub (x y z : 𝔤) : ⁅x, y - z⁆ = ⁅x, y⁆ - ⁅x, z⁆ := by
  rw [sub_eq_add_neg, RealLieBracket.lie_add, lie_neg, sub_eq_add_neg]

lemma jacobi (x y z : 𝔤) : ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆ + ⁅z, ⁅x, y⁆⁆ = 0 := by
  have h := RealLieBracket.leibniz_lie x y z
  have h1 : ⁅⁅x, y⁆, z⁆ = -⁅z, ⁅x, y⁆⁆ := lie_skew ⁅x, y⁆ z
  have h2 : ⁅y, ⁅x, z⁆⁆ = -⁅y, ⁅z, x⁆⁆ := by rw [lie_skew x z, lie_neg]
  rw [h, h1, h2]
  abel

/-- The adjoint linear operator `ad_v : w ↦ ⁅v, w⁆` on `𝔤`. -/
def adLinearMap (v : 𝔤) : 𝔤 →ₗ[ℝ] 𝔤 where
  toFun w := ⁅v, w⁆
  map_add' := RealLieBracket.lie_add v
  map_smul' c w := by simp [RealLieBracket.lie_smul]

/-- Arnold's bilinear operator `B : 𝔤 → 𝔤 → 𝔤` (Arnold 1966, §2), defined as the metric
transpose of the adjoint action: `⟪B u v, w⟫ = ⟪u, ⁅v, w⁆⟫` for all `u, v, w ∈ 𝔤`. -/
def IsArnoldB (B : 𝔤 → 𝔤 → 𝔤) : Prop :=
  ∀ u v w : 𝔤, ⟪B u v, w⟫ = ⟪u, ⁅v, w⁆⟫

/-- Uniqueness of Arnold's bilinear operator `B`. -/
theorem IsArnoldB.unique {B₁ B₂ : 𝔤 → 𝔤 → 𝔤} (h₁ : IsArnoldB B₁) (h₂ : IsArnoldB B₂)
    (u v : 𝔤) : B₁ u v = B₂ u v := by
  apply ext_inner_right ℝ
  intro w
  rw [h₁ u v w, h₂ u v w]

lemma IsArnoldB.add_left {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u₁ u₂ v : 𝔤) :
    B (u₁ + u₂) v = B u₁ v + B u₂ v := by
  apply ext_inner_right ℝ
  intro w
  rw [hB, inner_add_left, inner_add_left, ← hB, ← hB]

lemma IsArnoldB.add_right {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u v₁ v₂ : 𝔤) :
    B u (v₁ + v₂) = B u v₁ + B u v₂ := by
  apply ext_inner_right ℝ
  intro w
  rw [hB, RealLieBracket.add_lie, inner_add_right, inner_add_left, ← hB, ← hB]

lemma IsArnoldB.smul_left {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (c : ℝ) (u v : 𝔤) :
    B (c • u) v = c • B u v := by
  apply ext_inner_right ℝ
  intro w
  rw [hB, inner_smul_left, inner_smul_left, ← hB]

lemma IsArnoldB.smul_right {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (c : ℝ) (u v : 𝔤) :
    B u (c • v) = c • B u v := by
  apply ext_inner_right ℝ
  intro w
  rw [hB, RealLieBracket.smul_lie, inner_smul_right, inner_smul_left, ← hB]
  simp

lemma IsArnoldB.neg_left {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u v : 𝔤) :
    B (-u) v = -B u v := by
  have h := hB.smul_left (-1) u v
  simpa using h

lemma IsArnoldB.neg_right {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u v : 𝔤) :
    B u (-v) = -B u v := by
  have h := hB.smul_right (-1) u v
  simpa using h

lemma IsArnoldB.sub_left {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u₁ u₂ v : 𝔤) :
    B (u₁ - u₂) v = B u₁ v - B u₂ v := by
  rw [sub_eq_add_neg, hB.add_left, hB.neg_left, sub_eq_add_neg]

lemma IsArnoldB.sub_right {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u v₁ v₂ : 𝔤) :
    B u (v₁ - v₂) = B u v₁ - B u v₂ := by
  rw [sub_eq_add_neg, hB.add_right, hB.neg_right, sub_eq_add_neg]

lemma IsArnoldB.zero_left {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (v : 𝔤) :
    B 0 v = 0 := by
  have h := hB.smul_left 0 0 v
  simpa using h

lemma IsArnoldB.zero_right {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u : 𝔤) :
    B u 0 = 0 := by
  have h := hB.smul_right 0 u 0
  simpa using h

/-- Explicit construction of Arnold's operator `B` on any finite-dimensional metric Lie algebra
via `LinearMap.adjoint`. -/
noncomputable def arnoldBFinDim [FiniteDimensional ℝ 𝔤] (u v : 𝔤) : 𝔤 :=
  LinearMap.adjoint (adLinearMap v) u

/-- On every finite-dimensional metric Lie algebra, `arnoldBFinDim` satisfies Arnold's
defining identity `⟪B u v, w⟫ = ⟪u, ⁅v, w⁆⟫`. -/
theorem isArnoldB_arnoldBFinDim [FiniteDimensional ℝ 𝔤] :
    IsArnoldB (arnoldBFinDim (𝔤 := 𝔤)) := by
  intro u v w
  exact LinearMap.adjoint_inner_left (adLinearMap v) w u

/-- For an `ad`-invariant (bi-invariant) inner product `⟪u, ⁅v, w⁆⟫ = ⟪⁅u, v⁆, w⟫`,
Arnold's operator coincides with the Lie bracket: `B u v = ⁅u, v⁆`. -/
theorem IsArnoldB.eq_bracket_of_adInvariant {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B)
    (had : ∀ u v w : 𝔤, ⟪u, ⁅v, w⁆⟫ = ⟪⁅u, v⁆, w⟫) (u v : 𝔤) :
    B u v = ⁅u, v⁆ := by
  apply ext_inner_right ℝ
  intro w
  rw [hB u v w, had u v w]

/-! ## Section 2: Abstract Euler–Arnold Equation & Conservation Laws (§2) -/

/-- Symmetry of a continuous linear inertia operator `I : 𝔤 →L[ℝ] 𝔤`. -/
def IsSymmetricOp (I : 𝔤 →L[ℝ] 𝔤) : Prop :=
  ∀ u v : 𝔤, ⟪I u, v⟫ = ⟪u, I v⟫

/-- The **Euler–Arnold equation** (Arnold 1966, §2) satisfied at time `t` for angular
velocity `ω : ℝ → 𝔤`, inertia operator `I`, and coadjoint operator `B`:
`d/dt (I (ω t)) = B (I (ω t)) (ω t)`. -/
structure EulerArnoldAt (I : 𝔤 →L[ℝ] 𝔤) (B : 𝔤 → 𝔤 → 𝔤) (ω : ℝ → 𝔤) (t : ℝ) : Prop where
  differentiableAt_ω : DifferentiableAt ℝ ω t
  hasDerivAt_momentum : HasDerivAt (fun s => I (ω s)) (B (I (ω t)) (ω t)) t

/-- Equivalence between the strong Euler–Arnold equation `d/dt (I ω) = B (I ω) ω` and
Arnold's weak coadjoint formulation `∀ w, ⟪I ω', w⟫ = ⟪I ω, ⁅ω, w⁆⟫`. -/
theorem eulerArnoldAt_iff_weak {I : 𝔤 →L[ℝ] 𝔤} {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B)
    {ω : ℝ → 𝔤} {t : ℝ} :
    EulerArnoldAt I B ω t ↔
      ∃ ω' : 𝔤, HasDerivAt ω ω' t ∧ ∀ w : 𝔤, ⟪I ω', w⟫ = ⟪I (ω t), ⁅ω t, w⁆⟫ := by
  constructor
  · rintro ⟨hdiff, hM⟩
    have hω : HasDerivAt ω (deriv ω t) t := hdiff.hasDerivAt
    have hM' : HasDerivAt (fun s => I (ω s)) (I (deriv ω t)) t :=
      I.hasFDerivAt.comp_hasDerivAt t hω
    have heq : I (deriv ω t) = B (I (ω t)) (ω t) := hM'.unique hM
    refine ⟨deriv ω t, hω, fun w => ?_⟩
    rw [heq, hB]
  · rintro ⟨ω', hω, hweak⟩
    have hM' : HasDerivAt (fun s => I (ω s)) (I ω') t := I.hasFDerivAt.comp_hasDerivAt t hω
    have heq : I ω' = B (I (ω t)) (ω t) := by
      apply ext_inner_right ℝ
      intro w
      rw [hweak w, hB]
    exact ⟨hω.differentiableAt, heq ▸ hM'⟩

/-- Kinetic energy `E(ω) = ½ ⟪I ω, ω⟫` associated with inertia operator `I`. -/
noncomputable def kineticEnergy (I : 𝔤 →L[ℝ] 𝔤) (ω : 𝔤) : ℝ :=
  (1 / 2 : ℝ) * ⟪I ω, ω⟫

/-- Pointwise conservation of kinetic energy along any Euler–Arnold solution: `dE/dt = 0`,
using only symmetry of `I` and skew-symmetry `⁅ω, ω⁆ = 0`. -/
theorem eulerArnold_energy_hasDerivAt {I : 𝔤 →L[ℝ] 𝔤} {B : 𝔤 → 𝔤 → 𝔤}
    (hI : IsSymmetricOp I) (hB : IsArnoldB B) {ω : ℝ → 𝔤} {t : ℝ}
    (h : EulerArnoldAt I B ω t) :
    HasDerivAt (fun s => kineticEnergy I (ω s)) 0 t := by
  have hω : HasDerivAt ω (deriv ω t) t := h.differentiableAt_ω.hasDerivAt
  have hM' : HasDerivAt (fun s => I (ω s)) (I (deriv ω t)) t :=
    I.hasFDerivAt.comp_hasDerivAt t hω
  have hInner : HasDerivAt (fun s => ⟪I (ω s), ω s⟫)
      (⟪I (ω t), deriv ω t⟫ + ⟪I (deriv ω t), ω t⟫) t :=
    hM'.inner ℝ hω
  have hE : HasDerivAt (fun s => kineticEnergy I (ω s))
      ((1 / 2 : ℝ) * (⟪I (ω t), deriv ω t⟫ + ⟪I (deriv ω t), ω t⟫)) t :=
    hInner.const_mul (1 / 2 : ℝ)
  have heq : I (deriv ω t) = B (I (ω t)) (ω t) := hM'.unique h.hasDerivAt_momentum
  have hsym : ⟪I (ω t), deriv ω t⟫ = ⟪I (deriv ω t), ω t⟫ := by
    rw [hI (ω t) (deriv ω t), real_inner_comm]
  have hzero : ⟪I (deriv ω t), ω t⟫ = 0 := by
    rw [heq, hB, RealLieBracket.lie_self, inner_zero_right]
  have hval : (1 / 2 : ℝ) * (⟪I (ω t), deriv ω t⟫ + ⟪I (deriv ω t), ω t⟫) = 0 := by
    rw [hsym, hzero]
    ring
  rwa [hval] at hE

/-- Global conservation of kinetic energy along any Euler–Arnold solution on `ℝ`
(Arnold 1966, §2): `E(ω(t)) = E(ω(0))` for all `t ∈ ℝ`. -/
theorem eulerArnold_energy_conserved {I : 𝔤 →L[ℝ] 𝔤} {B : 𝔤 → 𝔤 → 𝔤}
    (hI : IsSymmetricOp I) (hB : IsArnoldB B) {ω : ℝ → 𝔤}
    (h : ∀ t, EulerArnoldAt I B ω t) (t : ℝ) :
    kineticEnergy I (ω t) = kineticEnergy I (ω 0) :=
  is_const_of_deriv_eq_zero
    (fun s => (eulerArnold_energy_hasDerivAt hI hB (h s)).differentiableAt)
    (fun s => (eulerArnold_energy_hasDerivAt hI hB (h s)).deriv) t 0

/-- A quadratic Casimir functional `C_Q(M) = ½ ⟪Q M, M⟫` on momentum `M = I ω`. -/
noncomputable def quadraticCasimir (Q : 𝔤 →L[ℝ] 𝔤) (M : 𝔤) : ℝ :=
  (1 / 2 : ℝ) * ⟪Q M, M⟫

omit [RealLieBracket 𝔤] in
/-- Pointwise conservation of a quadratic Casimir `C_Q(I ω) = ½ ⟪Q (I ω), I ω⟫`
whenever `Q` is symmetric and coadjoint-invariant (`∀ u v, ⟪Q u, B u v⟫ = 0`). -/
theorem eulerArnold_casimir_hasDerivAt {I Q : 𝔤 →L[ℝ] 𝔤} {B : 𝔤 → 𝔤 → 𝔤}
    (hQ : IsSymmetricOp Q) (hInv : ∀ u v : 𝔤, ⟪Q u, B u v⟫ = 0)
    {ω : ℝ → 𝔤} {t : ℝ} (h : EulerArnoldAt I B ω t) :
    HasDerivAt (fun s => quadraticCasimir Q (I (ω s))) 0 t := by
  have hQM : HasDerivAt (fun s => Q (I (ω s))) (Q (B (I (ω t)) (ω t))) t :=
    Q.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt_momentum
  have hInner : HasDerivAt (fun s => ⟪Q (I (ω s)), I (ω s)⟫)
      (⟪Q (I (ω t)), B (I (ω t)) (ω t)⟫ + ⟪Q (B (I (ω t)) (ω t)), I (ω t)⟫) t :=
    hQM.inner ℝ h.hasDerivAt_momentum
  have hC : HasDerivAt (fun s => quadraticCasimir Q (I (ω s)))
      ((1 / 2 : ℝ) * (⟪Q (I (ω t)), B (I (ω t)) (ω t)⟫ + ⟪Q (B (I (ω t)) (ω t)), I (ω t)⟫)) t :=
    hInner.const_mul (1 / 2 : ℝ)
  have hsym : ⟪Q (B (I (ω t)) (ω t)), I (ω t)⟫ = ⟪Q (I (ω t)), B (I (ω t)) (ω t)⟫ := by
    rw [hQ, real_inner_comm]
  have hval : (1 / 2 : ℝ) *
      (⟪Q (I (ω t)), B (I (ω t)) (ω t)⟫ + ⟪Q (B (I (ω t)) (ω t)), I (ω t)⟫) = 0 := by
    rw [hsym, hInv (I (ω t)) (ω t)]
    ring
  rwa [hval] at hC

omit [RealLieBracket 𝔤] in
/-- Global conservation of any coadjoint-invariant quadratic Casimir along an Euler–Arnold
solution on `ℝ`. -/
theorem eulerArnold_casimir_conserved {I Q : 𝔤 →L[ℝ] 𝔤} {B : 𝔤 → 𝔤 → 𝔤}
    (hQ : IsSymmetricOp Q) (hInv : ∀ u v : 𝔤, ⟪Q u, B u v⟫ = 0)
    {ω : ℝ → 𝔤} (h : ∀ t, EulerArnoldAt I B ω t) (t : ℝ) :
    quadraticCasimir Q (I (ω t)) = quadraticCasimir Q (I (ω 0)) :=
  is_const_of_deriv_eq_zero
    (fun s => (eulerArnold_casimir_hasDerivAt hQ hInv (h s)).differentiableAt)
    (fun s => (eulerArnold_casimir_hasDerivAt hQ hInv (h s)).deriv) t 0

/-- For an `ad`-invariant inner product (`⟪u, ⁅v, w⁆⟫ = ⟪⁅u, v⁆, w⟫`), the squared momentum
Casimir `C(t) = ½ ⟪I (ω t), I (ω t)⟫` is conserved along every Euler–Arnold solution. -/
theorem eulerArnold_normSq_casimir_conserved {I : 𝔤 →L[ℝ] 𝔤} {B : 𝔤 → 𝔤 → 𝔤}
    (hB : IsArnoldB B) (had : ∀ u v w : 𝔤, ⟪u, ⁅v, w⁆⟫ = ⟪⁅u, v⁆, w⟫)
    {ω : ℝ → 𝔤} (h : ∀ t, EulerArnoldAt I B ω t) (t : ℝ) :
    (1 / 2 : ℝ) * ⟪I (ω t), I (ω t)⟫ = (1 / 2 : ℝ) * ⟪I (ω 0), I (ω 0)⟫ := by
  have hQ : IsSymmetricOp (ContinuousLinearMap.id ℝ 𝔤) := fun u v => rfl
  have hInv : ∀ u v : 𝔤, ⟪(ContinuousLinearMap.id ℝ 𝔤) u, B u v⟫ = 0 := by
    intro u v
    simp only [ContinuousLinearMap.id_apply]
    rw [hB.eq_bracket_of_adInvariant had u v, real_inner_comm,
        ← had u v u, lie_skew v u, inner_neg_right, had u u v,
        RealLieBracket.lie_self, inner_zero_left, neg_zero]
  simpa [quadraticCasimir] using eulerArnold_casimir_conserved hQ hInv h t

/-! ## Section 3: Levi-Civita Connection, Geodesics & Arnold's Curvature Formula (§§3–5) -/

/-- Arnold's Levi-Civita covariant derivative on a Lie group with left-invariant metric
(Arnold 1966, §§3–4): `∇_u v = ½ (⁅u, v⁆ - B u v - B v u)`. -/
noncomputable def arnoldLeviCivita (B : 𝔤 → 𝔤 → 𝔤) (u v : 𝔤) : 𝔤 :=
  (1 / 2 : ℝ) • (⁅u, v⁆ - B u v - B v u)

/-- Koszul inner-product identity for `arnoldLeviCivita`. -/
lemma arnoldLeviCivita_inner {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u v w : 𝔤) :
    ⟪arnoldLeviCivita B u v, w⟫ =
      (1 / 2 : ℝ) * (⟪⁅u, v⁆, w⟫ - ⟪u, ⁅v, w⁆⟫ - ⟪v, ⁅u, w⁆⟫) := by
  simp only [arnoldLeviCivita, inner_smul_left, inner_sub_left, RCLike.conj_to_real]
  rw [hB u v w, hB v u w]

/-- **Metric compatibility** of Arnold's Levi-Civita connection:
`⟪∇_u v, w⟫ + ⟪v, ∇_u w⟫ = 0`. -/
theorem arnoldLeviCivita_metric_compat {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u v w : 𝔤) :
    ⟪arnoldLeviCivita B u v, w⟫ + ⟪v, arnoldLeviCivita B u w⟫ = 0 := by
  rw [arnoldLeviCivita_inner hB u v w, real_inner_comm (arnoldLeviCivita B u w) v,
      arnoldLeviCivita_inner hB u w v]
  have h1 : ⟪⁅u, v⁆, w⟫ = ⟪w, ⁅u, v⁆⟫ := real_inner_comm _ _
  have h2 : ⟪v, ⁅u, w⁆⟫ = ⟪⁅u, w⁆, v⟫ := real_inner_comm _ _
  have h3 : ⟪u, ⁅w, v⁆⟫ = -⟪u, ⁅v, w⁆⟫ := by rw [lie_skew w v, inner_neg_right]
  linarith

/-- **Torsion-freeness** of Arnold's Levi-Civita connection:
`∇_u v - ∇_v u = ⁅u, v⁆`. -/
theorem arnoldLeviCivita_torsion_free (B : 𝔤 → 𝔤 → 𝔤) (u v : 𝔤) :
    arnoldLeviCivita B u v - arnoldLeviCivita B v u = ⁅u, v⁆ := by
  unfold arnoldLeviCivita
  rw [lie_skew v u]
  rw [← smul_sub]
  have h : ⁅u, v⁆ - B u v - B v u - (-⁅u, v⁆ - B v u - B u v) = (2 : ℝ) • ⁅u, v⁆ := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- **Uniqueness of the Levi-Civita connection**: any map `D : 𝔤 → 𝔤 → 𝔤` that is
metric-compatible and torsion-free on left-invariant vector fields equals `arnoldLeviCivita B`. -/
theorem arnoldLeviCivita_unique {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (D : 𝔤 → 𝔤 → 𝔤)
    (hMetric : ∀ u v w, ⟪D u v, w⟫ + ⟪v, D u w⟫ = 0)
    (hTorsion : ∀ u v, D u v - D v u = ⁅u, v⁆) (u v : 𝔤) :
    D u v = arnoldLeviCivita B u v := by
  apply ext_inner_right ℝ
  intro w
  rw [arnoldLeviCivita_inner hB u v w]
  have m1 := hMetric u v w
  have m2 := hMetric v w u
  have m3 := hMetric w u v
  have t1 : ⟪D u v, w⟫ - ⟪D v u, w⟫ = ⟪⁅u, v⁆, w⟫ := by
    rw [← inner_sub_left, hTorsion u v]
  have t2 : ⟪D v w, u⟫ - ⟪D w v, u⟫ = ⟪⁅v, w⁆, u⟫ := by
    rw [← inner_sub_left, hTorsion v w]
  have t3 : ⟪D w u, v⟫ - ⟪D u w, v⟫ = ⟪⁅w, u⁆, v⟫ := by
    rw [← inner_sub_left, hTorsion w u]
  have c1 : ⟪v, D u w⟫ = ⟪D u w, v⟫ := real_inner_comm _ _
  have c2 : ⟪w, D v u⟫ = ⟪D v u, w⟫ := real_inner_comm _ _
  have c3 : ⟪u, D w v⟫ = ⟪D w v, u⟫ := real_inner_comm _ _
  have c4 : ⟪⁅v, w⁆, u⟫ = ⟪u, ⁅v, w⁆⟫ := real_inner_comm _ _
  have c5 : ⟪⁅w, u⁆, v⟫ = -⟪v, ⁅u, w⁆⟫ := by
    rw [lie_skew w u, inner_neg_left, real_inner_comm]
  linarith

/-- Self-covariant derivative along a velocity vector: `∇_ω ω = -B ω ω`. -/
theorem arnoldLeviCivita_self (B : 𝔤 → 𝔤 → 𝔤) (ω : 𝔤) :
    arnoldLeviCivita B ω ω = -B ω ω := by
  unfold arnoldLeviCivita
  rw [RealLieBracket.lie_self, zero_sub]
  have h : -B ω ω - B ω ω = (2 : ℝ) • (-B ω ω) := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  norm_num

/-- **Geodesic equivalence (`I = id`, Arnold 1966, §4):** the geodesic equation
`ω' + ∇_ω ω = 0` is equivalent to the Euler–Arnold equation `ω' = B ω ω`. -/
theorem geodesic_iff_eulerArnold_id (B : 𝔤 → 𝔤 → 𝔤) (ω ω' : 𝔤) :
    ω' + arnoldLeviCivita B ω ω = 0 ↔ ω' = B ω ω := by
  rw [arnoldLeviCivita_self, ← sub_eq_add_neg, sub_eq_zero]

/-- **Geodesic equivalence for a general symmetric inertia operator `I` (Arnold 1966, §4):**
if `B_I` is the coadjoint operator for the kinetic-energy inner product `⟪u, v⟫_I = ⟪I u, v⟫`,
i.e., `⟪I (B_I u v), w⟫ = ⟪I u, ⁅v, w⁆⟫`, then `I (B_I u v) = B (I u) v`, and for any
injective symmetric `I`, the geodesic equation `ω' + ∇^{B_I}_ω ω = 0` is equivalent to the
Euler–Arnold equation `I ω' = B (I ω) ω`. -/
theorem geodesic_iff_eulerArnold_inertia {I : 𝔤 →L[ℝ] 𝔤} {B B_I : 𝔤 → 𝔤 → 𝔤}
    (hB : IsArnoldB B) (hBI : ∀ u v w : 𝔤, ⟪I (B_I u v), w⟫ = ⟪I u, ⁅v, w⁆⟫)
    (hInj : Function.Injective I) (ω ω' : 𝔤) :
    ω' + arnoldLeviCivita B_I ω ω = 0 ↔ I ω' = B (I ω) ω := by
  have hIB : I (B_I ω ω) = B (I ω) ω := by
    apply ext_inner_right ℝ
    intro w
    rw [hBI ω ω w, hB]
  rw [geodesic_iff_eulerArnold_id]
  constructor
  · intro h
    rw [h, hIB]
  · intro h
    exact hInj (h.trans hIB.symm)

/-- The Riemann curvature tensor of Arnold's left-invariant Levi-Civita connection:
`R(u, v) w = ∇_u (∇_v w) - ∇_v (∇_u w) - ∇_{⁅u, v⁆} w`. -/
noncomputable def arnoldRiemann (B : 𝔤 → 𝔤 → 𝔤) (u v w : 𝔤) : 𝔤 :=
  arnoldLeviCivita B u (arnoldLeviCivita B v w) -
    arnoldLeviCivita B v (arnoldLeviCivita B u w) -
    arnoldLeviCivita B ⁅u, v⁆ w

/-- Arnold's sectional curvature numerator (Arnold 1966, §5, Theorem 5):
`κ(u, v) = ⟪δ, δ⟫ + 2 ⟪α, β⟫ - 3 ⟪α, α⟫ - 4 ⟪B_u, B_v⟫` where
`δ = ½ (B u v + B v u)`, `α = ½ ⁅u, v⁆`, `β = ½ (B u v - B v u)`,
`B_u = ½ B u u`, `B_v = ½ B v v`. -/
noncomputable def arnoldCurvNum (B : 𝔤 → 𝔤 → 𝔤) (u v : 𝔤) : ℝ :=
  let δ := (1 / 2 : ℝ) • (B u v + B v u)
  let α := (1 / 2 : ℝ) • ⁅u, v⁆
  let β := (1 / 2 : ℝ) • (B u v - B v u)
  let Bu := (1 / 2 : ℝ) • B u u
  let Bv := (1 / 2 : ℝ) • B v v
  ⟪δ, δ⟫ + 2 * ⟪α, β⟫ - 3 * ⟪α, α⟫ - 4 * ⟪Bu, Bv⟫

/-- **Arnold's Curvature Formula (1966, §5, Theorem 5):**
For any `u, v ∈ 𝔤` on a metric Lie algebra with Arnold operator `B`,
`⟪R(u, v) v, u⟫ = ⟪δ, δ⟫ + 2 ⟪α, β⟫ - 3 ⟪α, α⟫ - 4 ⟪B_u, B_v⟫`.
For an orthonormal pair `(u, v)`, this quantity is the sectional curvature `K(u, v)`. -/
theorem arnold_curvature_formula {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B) (u v : 𝔤) :
    ⟪arnoldRiemann B u v v, u⟫ = arnoldCurvNum B u v := by
  -- Expand ⟪R(u, v) v, u⟫ into three inner-product terms.
  unfold arnoldRiemann
  rw [inner_sub_left, inner_sub_left]
  -- Term 1: ⟪∇_u (∇_v v), u⟫ = -⟪∇_v v, ∇_u u⟫ = -⟪B u u, B v v⟫.
  have h1 : ⟪arnoldLeviCivita B u (arnoldLeviCivita B v v), u⟫ = -⟪B u u, B v v⟫ := by
    have hm := arnoldLeviCivita_metric_compat hB u (arnoldLeviCivita B v v) u
    have h1a : ⟪arnoldLeviCivita B u (arnoldLeviCivita B v v), u⟫ =
        -⟪arnoldLeviCivita B v v, arnoldLeviCivita B u u⟫ := eq_neg_of_add_eq_zero_left hm
    rw [h1a, arnoldLeviCivita_self, arnoldLeviCivita_self, inner_neg_left, inner_neg_right,
        neg_neg, real_inner_comm]
  -- Term 2: -⟪∇_v (∇_u v), u⟫ = ⟪∇_u v, ∇_v u⟫ = ⟪δ, δ⟫ - ⟪α, α⟫.
  set δ := (1 / 2 : ℝ) • (B u v + B v u)
  set α := (1 / 2 : ℝ) • ⁅u, v⁆
  set β := (1 / 2 : ℝ) • (B u v - B v u)
  set Bu := (1 / 2 : ℝ) • B u u
  set Bv := (1 / 2 : ℝ) • B v v
  have h2a : arnoldLeviCivita B u v = α - δ := by
    simp only [arnoldLeviCivita, α, δ, ← smul_sub]
    congr 1
    abel
  have h2b : arnoldLeviCivita B v u = -α - δ := by
    simp only [arnoldLeviCivita, α, δ, lie_skew v u]
    rw [← smul_neg, ← smul_sub]
    congr 1
    abel
  have h2 : -⟪arnoldLeviCivita B v (arnoldLeviCivita B u v), u⟫ = ⟪δ, δ⟫ - ⟪α, α⟫ := by
    have hm := arnoldLeviCivita_metric_compat hB v (arnoldLeviCivita B u v) u
    have heq : -⟪arnoldLeviCivita B v (arnoldLeviCivita B u v), u⟫ =
        ⟪arnoldLeviCivita B u v, arnoldLeviCivita B v u⟫ := by linarith
    rw [heq, h2a, h2b]
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_neg_right, inner_neg_right]
    have hcomm : ⟪α, δ⟫ = ⟪δ, α⟫ := real_inner_comm _ _
    linarith
  -- Term 3: -⟪∇_{⁅u, v⁆} v, u⟫ = 2 ⟪α, β⟫ - 2 ⟪α, α⟫.
  have h3 : -⟪arnoldLeviCivita B ⁅u, v⁆ v, u⟫ = 2 * ⟪α, β⟫ - 2 * ⟪α, α⟫ := by
    rw [arnoldLeviCivita_inner hB ⁅u, v⁆ v u]
    -- Piece 3a: -½ ⟪⁅⁅u, v⁆, v⁆, u⟫ = ½ ⟪B u v, ⁅u, v⁆⟫
    have p1 : ⟪⁅⁅u, v⁆, v⁆, u⟫ = -⟪B u v, ⁅u, v⁆⟫ := by
      rw [lie_skew ⁅u, v⁆ v, inner_neg_left, real_inner_comm, ← hB u v ⁅u, v⁆]
    -- Piece 3b: ½ ⟪⁅u, v⁆, ⁅v, u⁆⟫ = -½ ⟪⁅u, v⁆, ⁅u, v⁆⟫
    have p2 : ⟪⁅u, v⁆, ⁅v, u⁆⟫ = -⟪⁅u, v⁆, ⁅u, v⁆⟫ := by
      rw [lie_skew v u, inner_neg_right]
    -- Piece 3c: ½ ⟪v, ⁅⁅u, v⁆, u⁆⟫ = -½ ⟪B v u, ⁅u, v⁆⟫
    have p3 : ⟪v, ⁅⁅u, v⁆, u⁆⟫ = -⟪B v u, ⁅u, v⁆⟫ := by
      rw [lie_skew ⁅u, v⁆ u, inner_neg_right, ← hB v u ⁅u, v⁆]
    have hαβ : ⟪α, β⟫ = (1 / 4 : ℝ) * (⟪B u v, ⁅u, v⁆⟫ - ⟪B v u, ⁅u, v⁆⟫) := by
      simp only [α, β, inner_smul_left, inner_smul_right, inner_sub_right, RCLike.conj_to_real]
      rw [real_inner_comm ⁅u, v⁆ (B u v), real_inner_comm ⁅u, v⁆ (B v u)]
      ring
    have hαα : ⟪α, α⟫ = (1 / 4 : ℝ) * ⟪⁅u, v⁆, ⁅u, v⁆⟫ := by
      simp only [α, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
      ring
    rw [p1, p2, p3, hαβ, hαα]
    ring
  -- Combine all three terms and match `arnoldCurvNum`.
  have h4 : 4 * ⟪Bu, Bv⟫ = ⟪B u u, B v v⟫ := by
    simp only [Bu, Bv, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    ring
  unfold arnoldCurvNum
  dsimp only
  linarith

/-- **Corollary (Bi-invariant curvature, Arnold 1966, §5):**
If the inner product is `ad`-invariant (`⟪u, ⁅v, w⁆⟫ = ⟪⁅u, v⁆, w⟫`), then
`⟪R(u, v) v, u⟫ = ¼ ‖⁅u, v⁆‖² ≥ 0`. -/
theorem arnold_curvature_biinvariant {B : 𝔤 → 𝔤 → 𝔤} (hB : IsArnoldB B)
    (had : ∀ u v w : 𝔤, ⟪u, ⁅v, w⁆⟫ = ⟪⁅u, v⁆, w⟫) (u v : 𝔤) :
    ⟪arnoldRiemann B u v v, u⟫ = (1 / 4 : ℝ) * ‖⁅u, v⁆‖ ^ 2 ∧
      0 ≤ ⟪arnoldRiemann B u v v, u⟫ := by
  have hBeq : ∀ x y, B x y = ⁅x, y⁆ := hB.eq_bracket_of_adInvariant had
  have hcurv : ⟪arnoldRiemann B u v v, u⟫ = (1 / 4 : ℝ) * ‖⁅u, v⁆‖ ^ 2 := by
    rw [arnold_curvature_formula hB u v]
    unfold arnoldCurvNum
    dsimp only
    rw [hBeq u v, hBeq v u, hBeq u u, hBeq v v,
        RealLieBracket.lie_self, RealLieBracket.lie_self,
        lie_skew v u]
    have hδ : (1 / 2 : ℝ) • (⁅u, v⁆ + -⁅u, v⁆) = 0 := by simp
    have hβ : (1 / 2 : ℝ) • (⁅u, v⁆ - -⁅u, v⁆) = ⁅u, v⁆ := by
      rw [sub_neg_eq_add, ← two_smul ℝ, smul_smul]
      norm_num
    rw [hδ, hβ, smul_zero, inner_zero_left]
    simp only [inner_smul_left, inner_smul_right, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    ring
  exact ⟨hcurv, by rw [hcurv]; positivity⟩

end AbstractLie

/-! ## Section 4: Specialization to `SO(3)` — Euler's Rigid Body & Curvature (§6) -/

/-- The Lie algebra `𝔰𝔬(3) ≅ ℝ³`, equipped with the Euclidean inner product and the
cross-product Lie bracket. -/
def So3 := EuclideanSpace ℝ (Fin 3)

noncomputable instance : NormedAddCommGroup So3 :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)))
noncomputable instance : InnerProductSpace ℝ So3 :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 3)))
instance : FiniteDimensional ℝ So3 :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))

/-- Construct an element of `So3` from its three principal-axis components. -/
def toSo3 (x y z : ℝ) : So3 :=
  WithLp.toLp 2 ![x, y, z]

/-- Coordinate accessor on `So3`. -/
def so3Coord (u : So3) (i : Fin 3) : ℝ :=
  (WithLp.ofLp u) i

@[simp] lemma so3Coord_toSo3_0 (x y z : ℝ) : so3Coord (toSo3 x y z) 0 = x := rfl
@[simp] lemma so3Coord_toSo3_1 (x y z : ℝ) : so3Coord (toSo3 x y z) 1 = y := rfl
@[simp] lemma so3Coord_toSo3_2 (x y z : ℝ) : so3Coord (toSo3 x y z) 2 = z := rfl

lemma so3_ext {u v : So3} (h0 : so3Coord u 0 = so3Coord v 0)
    (h1 : so3Coord u 1 = so3Coord v 1) (h2 : so3Coord u 2 = so3Coord v 2) : u = v := by
  apply PiLp.ext
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[simp] lemma so3Coord_add (u v : So3) (i : Fin 3) :
    so3Coord (u + v) i = so3Coord u i + so3Coord v i := rfl

@[simp] lemma so3Coord_sub (u v : So3) (i : Fin 3) :
    so3Coord (u - v) i = so3Coord u i - so3Coord v i := rfl

@[simp] lemma so3Coord_neg (u : So3) (i : Fin 3) :
    so3Coord (-u) i = -so3Coord u i := rfl

@[simp] lemma so3Coord_smul (c : ℝ) (u : So3) (i : Fin 3) :
    so3Coord (c • u) i = c * so3Coord u i := rfl

@[simp] lemma so3Coord_zero (i : Fin 3) :
    so3Coord (0 : So3) i = 0 := rfl

lemma so3_inner_eq (u v : So3) :
    ⟪u, v⟫ = so3Coord u 0 * so3Coord v 0 + so3Coord u 1 * so3Coord v 1 +
      so3Coord u 2 * so3Coord v 2 := by
  change ∑ i : Fin 3, (WithLp.ofLp v i) * (WithLp.ofLp u i) = _
  rw [Fin.sum_univ_three]
  simp only [so3Coord]
  ring

/-- Cross product on `So3 = ℝ³`. -/
def so3Cross (u v : So3) : So3 :=
  toSo3
    (so3Coord u 1 * so3Coord v 2 - so3Coord u 2 * so3Coord v 1)
    (so3Coord u 2 * so3Coord v 0 - so3Coord u 0 * so3Coord v 2)
    (so3Coord u 0 * so3Coord v 1 - so3Coord u 1 * so3Coord v 0)

instance : RealLieBracket So3 where
  bracket := so3Cross
  add_lie x y z := by
    apply so3_ext <;> simp [so3Cross] <;> ring
  lie_add x y z := by
    apply so3_ext <;> simp [so3Cross] <;> ring
  smul_lie c x y := by
    apply so3_ext <;> simp [so3Cross] <;> ring
  lie_smul c x y := by
    apply so3_ext <;> simp [so3Cross] <;> ring
  lie_self x := by
    apply so3_ext <;> simp [so3Cross] <;> ring
  leibniz_lie x y z := by
    apply so3_ext <;> simp [so3Cross] <;> ring

lemma so3_bracket_eq (u v : So3) : ⁅u, v⁆ = so3Cross u v := rfl

/-- The Euclidean inner product on `𝔰𝔬(3)` is `ad`-invariant: `u · (v × w) = (u × v) · w`. -/
theorem so3_adInvariant (u v w : So3) : ⟪u, ⁅v, w⁆⟫ = ⟪⁅u, v⁆, w⟫ := by
  rw [so3_inner_eq, so3_inner_eq]
  simp only [so3_bracket_eq, so3Cross, so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2]
  ring

/-- Arnold's bilinear operator on `𝔰𝔬(3)` with the standard inner product is the cross product. -/
def so3B (u v : So3) : So3 := ⁅u, v⁆

theorem isArnoldB_so3B : IsArnoldB so3B := by
  intro u v w
  exact (so3_adInvariant u v w).symm

/-- Principal-axis diagonal inertia operator `I(ω₁, ω₂, ω₃) = (I₁ ω₁, I₂ ω₂, I₃ ω₃)` on `So3`. -/
def inertiaLinearMap (I₁ I₂ I₃ : ℝ) : So3 →ₗ[ℝ] So3 where
  toFun u := toSo3 (I₁ * so3Coord u 0) (I₂ * so3Coord u 1) (I₃ * so3Coord u 2)
  map_add' u v := by apply so3_ext <;> simp <;> ring
  map_smul' c u := by apply so3_ext <;> simp <;> ring

noncomputable def inertiaOp (I₁ I₂ I₃ : ℝ) : So3 →L[ℝ] So3 :=
  (inertiaLinearMap I₁ I₂ I₃).toContinuousLinearMap

lemma inertiaOp_apply (I₁ I₂ I₃ : ℝ) (u : So3) :
    inertiaOp I₁ I₂ I₃ u =
      toSo3 (I₁ * so3Coord u 0) (I₂ * so3Coord u 1) (I₃ * so3Coord u 2) := rfl

theorem isSymmetricOp_inertiaOp (I₁ I₂ I₃ : ℝ) :
    IsSymmetricOp (inertiaOp I₁ I₂ I₃) := by
  intro u v
  rw [so3_inner_eq, so3_inner_eq]
  simp only [inertiaOp_apply, so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2]
  ring

/-- Euler's rigid-body equations in principal-axis coordinates at time `t` (Arnold 1966, §6):
`I₁ ω₁' = (I₂ - I₃) ω₂ ω₃`, `I₂ ω₂' = (I₃ - I₁) ω₃ ω₁`, `I₃ ω₃' = (I₁ - I₂) ω₁ ω₂`. -/
structure RigidBodyAt (I₁ I₂ I₃ : ℝ) (ω₁ ω₂ ω₃ : ℝ → ℝ) (t : ℝ) : Prop where
  differentiableAt_ω₁ : DifferentiableAt ℝ ω₁ t
  differentiableAt_ω₂ : DifferentiableAt ℝ ω₂ t
  differentiableAt_ω₃ : DifferentiableAt ℝ ω₃ t
  eq₁ : I₁ * deriv ω₁ t = (I₂ - I₃) * ω₂ t * ω₃ t
  eq₂ : I₂ * deriv ω₂ t = (I₃ - I₁) * ω₃ t * ω₁ t
  eq₃ : I₃ * deriv ω₃ t = (I₁ - I₂) * ω₁ t * ω₂ t

private lemma hasDerivAt_toSo3 {ω₁ ω₂ ω₃ : ℝ → ℝ} {ω₁' ω₂' ω₃' t : ℝ}
    (h₁ : HasDerivAt ω₁ ω₁' t) (h₂ : HasDerivAt ω₂ ω₂' t) (h₃ : HasDerivAt ω₃ ω₃' t) :
    HasDerivAt (fun s => toSo3 (ω₁ s) (ω₂ s) (ω₃ s)) (toSo3 ω₁' ω₂' ω₃') t := by
  have hpi : HasDerivAt (fun s => (fun i : Fin 3 => ![ω₁ s, ω₂ s, ω₃ s] i))
      (fun i : Fin 3 => ![ω₁', ω₂', ω₃'] i) t := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa using h₁
    · simpa using h₂
    · simpa using h₃
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.hasFDerivAt.comp_hasDerivAt t hpi

private lemma hasDerivAt_so3Coord {ω : ℝ → So3} {ω' : So3} {t : ℝ}
    (h : HasDerivAt ω ω' t) (i : Fin 3) :
    HasDerivAt (fun s => so3Coord (ω s) i) (so3Coord ω' i) t := by
  have hpi : HasDerivAt (fun s => WithLp.ofLp (ω s)) (WithLp.ofLp ω') t :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).hasFDerivAt.comp_hasDerivAt t h
  exact (hasDerivAt_pi.mp hpi) i

/-- **Euler's rigid-body equations as an instance of the Euler–Arnold equation on `𝔰𝔬(3)`
(Arnold 1966, §6):** `RigidBodyAt I₁ I₂ I₃ ω₁ ω₂ ω₃ t` is literally equivalent to
`EulerArnoldAt (inertiaOp I₁ I₂ I₃) so3B (fun s => toSo3 (ω₁ s) (ω₂ s) (ω₃ s)) t`. -/
theorem rigidBody_iff_eulerArnold_so3 (I₁ I₂ I₃ : ℝ) (ω₁ ω₂ ω₃ : ℝ → ℝ) (t : ℝ) :
    RigidBodyAt I₁ I₂ I₃ ω₁ ω₂ ω₃ t ↔
      EulerArnoldAt (inertiaOp I₁ I₂ I₃) so3B (fun s => toSo3 (ω₁ s) (ω₂ s) (ω₃ s)) t := by
  constructor
  · rintro ⟨hd₁, hd₂, hd₃, e₁, e₂, e₃⟩
    have hω := hasDerivAt_toSo3 hd₁.hasDerivAt hd₂.hasDerivAt hd₃.hasDerivAt
    have hM' : HasDerivAt (fun s => inertiaOp I₁ I₂ I₃ (toSo3 (ω₁ s) (ω₂ s) (ω₃ s)))
        (inertiaOp I₁ I₂ I₃ (toSo3 (deriv ω₁ t) (deriv ω₂ t) (deriv ω₃ t))) t :=
      (inertiaOp I₁ I₂ I₃).hasFDerivAt.comp_hasDerivAt t hω
    have heq : inertiaOp I₁ I₂ I₃ (toSo3 (deriv ω₁ t) (deriv ω₂ t) (deriv ω₃ t)) =
        so3B (inertiaOp I₁ I₂ I₃ (toSo3 (ω₁ t) (ω₂ t) (ω₃ t))) (toSo3 (ω₁ t) (ω₂ t) (ω₃ t)) := by
      apply so3_ext
      · simp only [inertiaOp_apply, so3B, so3_bracket_eq, so3Cross,
            so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2]
        linarith
      · simp only [inertiaOp_apply, so3B, so3_bracket_eq, so3Cross,
            so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2]
        linarith
      · simp only [inertiaOp_apply, so3B, so3_bracket_eq, so3Cross,
            so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2]
        linarith
    exact ⟨hω.differentiableAt, heq ▸ hM'⟩
  · rintro ⟨hdiff, hM⟩
    have hω := hdiff.hasDerivAt
    set ω' := deriv (fun s => toSo3 (ω₁ s) (ω₂ s) (ω₃ s)) t
    have hM' := (inertiaOp I₁ I₂ I₃).hasFDerivAt.comp_hasDerivAt t hω
    have heq : inertiaOp I₁ I₂ I₃ ω' =
        so3B (inertiaOp I₁ I₂ I₃ (toSo3 (ω₁ t) (ω₂ t) (ω₃ t))) (toSo3 (ω₁ t) (ω₂ t) (ω₃ t)) :=
      hM'.unique hM
    have hd₁ : HasDerivAt ω₁ (so3Coord ω' 0) t := by simpa using hasDerivAt_so3Coord hω 0
    have hd₂ : HasDerivAt ω₂ (so3Coord ω' 1) t := by simpa using hasDerivAt_so3Coord hω 1
    have hd₃ : HasDerivAt ω₃ (so3Coord ω' 2) t := by simpa using hasDerivAt_so3Coord hω 2
    refine ⟨hd₁.differentiableAt, hd₂.differentiableAt, hd₃.differentiableAt, ?_, ?_, ?_⟩
    · rw [hd₁.deriv]
      have h0 := congrArg (fun u => so3Coord u 0) heq
      simp only [inertiaOp_apply, so3B, so3_bracket_eq, so3Cross,
          so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2] at h0
      linarith
    · rw [hd₂.deriv]
      have h1 := congrArg (fun u => so3Coord u 1) heq
      simp only [inertiaOp_apply, so3B, so3_bracket_eq, so3Cross,
          so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2] at h1
      linarith
    · rw [hd₃.deriv]
      have h2 := congrArg (fun u => so3Coord u 2) heq
      simp only [inertiaOp_apply, so3B, so3_bracket_eq, so3Cross,
          so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2] at h2
      linarith

/-- Rigid-body kinetic energy `E = ½ (I₁ ω₁² + I₂ ω₂² + I₃ ω₃²)`. -/
noncomputable def rigidBodyEnergy (I₁ I₂ I₃ ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (I₁ * ω₁ ^ 2 + I₂ * ω₂ ^ 2 + I₃ * ω₃ ^ 2)

/-- Rigid-body total angular momentum squared Casimir `C = ½ (I₁² ω₁² + I₂² ω₂² + I₃² ω₃²)`. -/
noncomputable def rigidBodyCasimir (I₁ I₂ I₃ ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (I₁ ^ 2 * ω₁ ^ 2 + I₂ ^ 2 * ω₂ ^ 2 + I₃ ^ 2 * ω₃ ^ 2)

lemma rigidBodyEnergy_eq_kineticEnergy (I₁ I₂ I₃ ω₁ ω₂ ω₃ : ℝ) :
    rigidBodyEnergy I₁ I₂ I₃ ω₁ ω₂ ω₃ =
      kineticEnergy (inertiaOp I₁ I₂ I₃) (toSo3 ω₁ ω₂ ω₃) := by
  simp only [rigidBodyEnergy, kineticEnergy, so3_inner_eq, inertiaOp_apply,
    so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2]
  ring

lemma rigidBodyCasimir_eq_normSq (I₁ I₂ I₃ ω₁ ω₂ ω₃ : ℝ) :
    rigidBodyCasimir I₁ I₂ I₃ ω₁ ω₂ ω₃ =
      (1 / 2 : ℝ) * ⟪inertiaOp I₁ I₂ I₃ (toSo3 ω₁ ω₂ ω₃),
        inertiaOp I₁ I₂ I₃ (toSo3 ω₁ ω₂ ω₃)⟫ := by
  simp only [rigidBodyCasimir, so3_inner_eq, inertiaOp_apply,
    so3Coord_toSo3_0, so3Coord_toSo3_1, so3Coord_toSo3_2]
  ring

/-- Conservation of rigid-body kinetic energy, deduced directly from the abstract
Euler–Arnold energy conservation theorem. -/
theorem rigidBody_energy_conserved {I₁ I₂ I₃ : ℝ} {ω₁ ω₂ ω₃ : ℝ → ℝ}
    (h : ∀ t, RigidBodyAt I₁ I₂ I₃ ω₁ ω₂ ω₃ t) (t : ℝ) :
    rigidBodyEnergy I₁ I₂ I₃ (ω₁ t) (ω₂ t) (ω₃ t) =
      rigidBodyEnergy I₁ I₂ I₃ (ω₁ 0) (ω₂ 0) (ω₃ 0) := by
  rw [rigidBodyEnergy_eq_kineticEnergy, rigidBodyEnergy_eq_kineticEnergy]
  exact eulerArnold_energy_conserved (isSymmetricOp_inertiaOp I₁ I₂ I₃) isArnoldB_so3B
    (fun s => (rigidBody_iff_eulerArnold_so3 I₁ I₂ I₃ ω₁ ω₂ ω₃ s).mp (h s)) t

/-- Conservation of total angular momentum squared `C = ½ ‖M‖²`, deduced directly from the
abstract Euler–Arnold Casimir conservation theorem. -/
theorem rigidBody_casimir_conserved {I₁ I₂ I₃ : ℝ} {ω₁ ω₂ ω₃ : ℝ → ℝ}
    (h : ∀ t, RigidBodyAt I₁ I₂ I₃ ω₁ ω₂ ω₃ t) (t : ℝ) :
    rigidBodyCasimir I₁ I₂ I₃ (ω₁ t) (ω₂ t) (ω₃ t) =
      rigidBodyCasimir I₁ I₂ I₃ (ω₁ 0) (ω₂ 0) (ω₃ 0) := by
  rw [rigidBodyCasimir_eq_normSq, rigidBodyCasimir_eq_normSq]
  exact eulerArnold_normSq_casimir_conserved isArnoldB_so3B so3_adInvariant
    (fun s => (rigidBody_iff_eulerArnold_so3 I₁ I₂ I₃ ω₁ ω₂ ω₃ s).mp (h s)) t

/-! ### Sectional Curvature of `SO(3)` in a Principal Plane (Arnold 1966, §6) -/

/-- The `SO(3)` principal-plane sectional curvature formula for a left-invariant rigid-body
metric with positive moments of inertia `I₁, I₂, I₃ > 0`.
Rescaling `(x₁, x₂, x₃) ↦ (x₁/√I₁, x₂/√I₂, x₃/√I₃)` identifies `(𝔰𝔬(3), ⟪·, ·⟫_I)` isometrically
with `So3` carrying the rescaled Lie bracket `⁅e₁, e₂⁆_I = √(I₃/(I₁ I₂)) e₃`, etc., and
Arnold's curvature formula yields `K(e₁, e₂) = ((I₁ - I₂)² + 2 I₃ (I₁ + I₂) - 3 I₃²) / (4 I₁ I₂ I₃)`. -/
noncomputable def so3PrincipalCurvature (I₁ I₂ I₃ : ℝ) : ℝ :=
  ((I₁ - I₂) ^ 2 + 2 * I₃ * (I₁ + I₂) - 3 * I₃ ^ 2) / (4 * I₁ * I₂ * I₃)

/-- **Arnold's `SO(3)` Principal-Plane Sectional Curvature Formula (1966, §6):**
Evaluating Arnold's general curvature numerator `⟪δ, δ⟫ + 2 ⟪α, β⟫ - 3 ⟪α, α⟫ - 4 ⟪B_u, B_v⟫`
on the orthonormal principal vectors `e₁, e₂` of `SO(3)` with inertia `(I₁, I₂, I₃)` gives
`((I₁ - I₂)² + 2 I₃ (I₁ + I₂) - 3 I₃²) / (4 I₁ I₂ I₃)`. -/
theorem so3_sectional_curvature_principal_plane {I₁ I₂ I₃ : ℝ}
    (h₁ : 0 < I₁) (h₂ : 0 < I₂) (h₃ : 0 < I₃) :
    let a₁ := Real.sqrt (I₁ / (I₂ * I₃))
    let a₂ := Real.sqrt (I₂ / (I₁ * I₃))
    let a₃ := Real.sqrt (I₃ / (I₁ * I₂))
    let e₃ := toSo3 0 0 1
    let δ := (1 / 2 : ℝ) • ((a₁ - a₂) • e₃)
    let α := (1 / 2 : ℝ) • (a₃ • e₃)
    let β := (1 / 2 : ℝ) • ((a₁ + a₂) • e₃)
    ⟪δ, δ⟫ + 2 * ⟪α, β⟫ - 3 * ⟪α, α⟫ - 4 * ⟪(0 : So3), (0 : So3)⟫ =
      so3PrincipalCurvature I₁ I₂ I₃ := by
  intro a₁ a₂ a₃ e₃ δ α β
  have he₃ : ⟪e₃, e₃⟫ = 1 := by
    rw [so3_inner_eq]
    simp [e₃]
  have ha₁ : a₁ ^ 2 = I₁ / (I₂ * I₃) := Real.sq_sqrt (by positivity)
  have ha₂ : a₂ ^ 2 = I₂ / (I₁ * I₃) := Real.sq_sqrt (by positivity)
  have ha₃ : a₃ ^ 2 = I₃ / (I₁ * I₂) := Real.sq_sqrt (by positivity)
  have ha₁a₂ : a₁ * a₂ = 1 / I₃ := by
    have hprod : a₁ * a₂ = Real.sqrt ((I₁ / (I₂ * I₃)) * (I₂ / (I₁ * I₃))) :=
      (Real.sqrt_mul (by positivity) _).symm
    have hsimp : (I₁ / (I₂ * I₃)) * (I₂ / (I₁ * I₃)) = (1 / I₃) ^ 2 := by
      field_simp
    rw [hprod, hsimp, Real.sqrt_sq (by positivity)]
  have ha₃a₁ : a₃ * a₁ = 1 / I₂ := by
    have hprod : a₃ * a₁ = Real.sqrt ((I₃ / (I₁ * I₂)) * (I₁ / (I₂ * I₃))) :=
      (Real.sqrt_mul (by positivity) _).symm
    have hsimp : (I₃ / (I₁ * I₂)) * (I₁ / (I₂ * I₃)) = (1 / I₂) ^ 2 := by
      field_simp
    rw [hprod, hsimp, Real.sqrt_sq (by positivity)]
  have ha₃a₂ : a₃ * a₂ = 1 / I₁ := by
    have hprod : a₃ * a₂ = Real.sqrt ((I₃ / (I₁ * I₂)) * (I₂ / (I₁ * I₃))) :=
      (Real.sqrt_mul (by positivity) _).symm
    have hsimp : (I₃ / (I₁ * I₂)) * (I₂ / (I₁ * I₃)) = (1 / I₁) ^ 2 := by
      field_simp
    rw [hprod, hsimp, Real.sqrt_sq (by positivity)]
  have hLHS : ⟪δ, δ⟫ + 2 * ⟪α, β⟫ - 3 * ⟪α, α⟫ - 4 * ⟪(0 : So3), (0 : So3)⟫ =
      (1 / 4 : ℝ) * (a₁ ^ 2 - 2 * (a₁ * a₂) + a₂ ^ 2) +
        (1 / 2 : ℝ) * (a₃ * a₁ + a₃ * a₂) - (3 / 4 : ℝ) * a₃ ^ 2 := by
    simp only [δ, α, β, inner_smul_left, inner_smul_right, inner_zero_left,
      RCLike.conj_to_real, he₃]
    ring
  rw [hLHS, ha₁, ha₂, ha₃, ha₁a₂, ha₃a₁, ha₃a₂]
  unfold so3PrincipalCurvature
  field_simp
  ring

/-- Even for a physically realizable rigid body satisfying the triangle inequality
`I₁ + I₂ > I₃` (e.g. a symmetric oblate body with `I₁ = I₂ = 1` and `I₃ = 3/2`),
the sectional curvature of `SO(3)` in the `(e₁, e₂)` plane is strictly negative
(Arnold 1966, §6). -/
theorem so3_curvature_can_be_negative :
    let I₁ : ℝ := 1
    let I₂ : ℝ := 1
    let I₃ : ℝ := 3 / 2
    0 < I₁ ∧ 0 < I₂ ∧ 0 < I₃ ∧ I₁ + I₂ > I₃ ∧ so3PrincipalCurvature I₁ I₂ I₃ < 0 := by
  unfold so3PrincipalCurvature
  norm_num

/-! ## Section 5: Arnold's Energy–Casimir Nonlinear Stability Theorem (§7) -/

/-- Arnold's quadratic Energy–Casimir combination `H_λ(ω) = 2 E(ω) - λ (2 C(ω))`
(Arnold 1966, §7). -/
noncomputable def energyCasimir (I₁ I₂ I₃ lam ω₁ ω₂ ω₃ : ℝ) : ℝ :=
  2 * rigidBodyEnergy I₁ I₂ I₃ ω₁ ω₂ ω₃ - lam * (2 * rigidBodyCasimir I₁ I₂ I₃ ω₁ ω₂ ω₃)

/-- Shortest-axis (`I₁`) Energy–Casimir identity:
`2 C - 2 I₁ E = I₂ (I₂ - I₁) ω₂² + I₃ (I₃ - I₁) ω₃²` (positive definite for `I₁ < I₂ < I₃`). -/
theorem energyCasimir_axis1 (I₁ I₂ I₃ ω₁ ω₂ ω₃ : ℝ) :
    2 * rigidBodyCasimir I₁ I₂ I₃ ω₁ ω₂ ω₃ - 2 * I₁ * rigidBodyEnergy I₁ I₂ I₃ ω₁ ω₂ ω₃ =
      I₂ * (I₂ - I₁) * ω₂ ^ 2 + I₃ * (I₃ - I₁) * ω₃ ^ 2 := by
  unfold rigidBodyEnergy rigidBodyCasimir
  ring

/-- Longest-axis (`I₃`) Energy–Casimir identity:
`2 I₃ E - 2 C = I₁ (I₃ - I₁) ω₁² + I₂ (I₃ - I₂) ω₂²` (positive definite for `I₁ < I₂ < I₃`). -/
theorem energyCasimir_axis3 (I₁ I₂ I₃ ω₁ ω₂ ω₃ : ℝ) :
    2 * I₃ * rigidBodyEnergy I₁ I₂ I₃ ω₁ ω₂ ω₃ - 2 * rigidBodyCasimir I₁ I₂ I₃ ω₁ ω₂ ω₃ =
      I₁ * (I₃ - I₁) * ω₁ ^ 2 + I₂ * (I₃ - I₂) * ω₂ ^ 2 := by
  unfold rigidBodyEnergy rigidBodyCasimir
  ring

/-- Intermediate-axis (`I₂`) Energy–Casimir identity:
`2 I₂ E - 2 C = I₁ (I₂ - I₁) ω₁² - I₃ (I₃ - I₂) ω₃²` (indefinite saddle for `I₁ < I₂ < I₃`). -/
theorem energyCasimir_axis2 (I₁ I₂ I₃ ω₁ ω₂ ω₃ : ℝ) :
    2 * I₂ * rigidBodyEnergy I₁ I₂ I₃ ω₁ ω₂ ω₃ - 2 * rigidBodyCasimir I₁ I₂ I₃ ω₁ ω₂ ω₃ =
      I₁ * (I₂ - I₁) * ω₁ ^ 2 - I₃ * (I₃ - I₂) * ω₃ ^ 2 := by
  unfold rigidBodyEnergy rigidBodyCasimir
  ring

/-- Helper: if a continuous function `f : ℝ → ℝ` never vanishes and `f 0 * Ω > 0`, then
`f t * Ω > 0` for all `t ∈ ℝ` (by the Intermediate Value Theorem). -/
private lemma continuous_preserves_sign {f : ℝ → ℝ} {Ω : ℝ}
    (hf : Continuous f) (h0 : 0 < f 0 * Ω) (hne : ∀ t, f t ≠ 0) (t : ℝ) :
    0 < f t * Ω := by
  by_contra hle
  push Not at hle
  have hne0 : f t * Ω ≠ 0 := mul_ne_zero (hne t) (by intro hΩ; rw [hΩ, mul_zero] at h0; exact lt_irrefl 0 h0)
  have hlt : f t * Ω < 0 := lt_of_le_of_ne hle hne0
  have hcont : Continuous (fun s => f s * Ω) := hf.mul continuous_const
  by_cases ht : 0 ≤ t
  · have h0in : (0 : ℝ) ∈ Set.Icc (f t * Ω) (f 0 * Ω) := ⟨le_of_lt hlt, le_of_lt h0⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc' ht hcont.continuousOn h0in
    exact mul_ne_zero (hne c) (by intro hΩ; rw [hΩ, mul_zero] at h0; exact lt_irrefl 0 h0) hc
  · have ht' : t ≤ 0 := le_of_not_ge ht
    have h0in : (0 : ℝ) ∈ Set.Icc (f t * Ω) (f 0 * Ω) := ⟨le_of_lt hlt, le_of_lt h0⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc ht' hcont.continuousOn h0in
    exact mul_ne_zero (hne c) (by intro hΩ; rw [hΩ, mul_zero] at h0; exact lt_irrefl 0 h0) hc

/-- Helper: if `x` and `Ω` have the same strict sign (`0 < x * Ω`), then
`|x - Ω| ≤ |x² - Ω²| / |Ω|`. -/
private lemma abs_sub_le_of_same_sign {x Ω : ℝ} (hsign : 0 < x * Ω) :
    |x - Ω| ≤ |x ^ 2 - Ω ^ 2| / |Ω| := by
  have hΩne : Ω ≠ 0 := by intro h; rw [h, mul_zero] at hsign; exact lt_irrefl 0 hsign
  have hΩpos : 0 < |Ω| := abs_pos.mpr hΩne
  have hsum : |Ω| ≤ |x + Ω| := by
    rcases lt_or_gt_of_ne hΩne with hΩneg | hΩp
    · have hxneg : x < 0 := by nlinarith
      rw [abs_of_neg hΩneg, abs_of_neg (by linarith)]
      linarith
    · have hxp : 0 < x := by nlinarith
      rw [abs_of_pos hΩp, abs_of_pos (by linarith)]
      linarith
  have hfac : |x ^ 2 - Ω ^ 2| = |x - Ω| * |x + Ω| := by
    rw [← abs_mul]
    congr 1
    ring
  rw [le_div_iff₀ hΩpos, hfac]
  exact mul_le_mul_of_nonneg_left hsum (abs_nonneg _)

/-- **Arnold's Nonlinear Stability Theorem for the Shortest Principal Axis (1966, §7):**
Assume `0 < I₁ < I₂ < I₃` and `Ω ≠ 0`. Then steady rotation `(Ω, 0, 0)` about the shortest
principal axis (`I₁`) is **nonlinearly Lyapunov stable**: for every `ε > 0`, there exists
`δ > 0` such that any solution of Euler's rigid-body equations starting within `δ` of
`(Ω, 0, 0)` remains within `ε` of `(Ω, 0, 0)` for all `t ∈ ℝ`. -/
theorem arnold_stability_shortest_axis {I₁ I₂ I₃ Ω : ℝ}
    (hI₁ : 0 < I₁) (h₁₂ : I₁ < I₂) (h₂₃ : I₂ < I₃) (hΩ : Ω ≠ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ ω₁ ω₂ ω₃ : ℝ → ℝ,
      (∀ t, RigidBodyAt I₁ I₂ I₃ ω₁ ω₂ ω₃ t) →
      |ω₁ 0 - Ω| < δ → |ω₂ 0| < δ → |ω₃ 0| < δ →
      ∀ t, |ω₁ t - Ω| < ε ∧ |ω₂ t| < ε ∧ |ω₃ t| < ε := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h₁₂
  have hI₃ : 0 < I₃ := lt_trans hI₂ h₂₃
  have hI₂₁ : 0 < I₂ - I₁ := sub_pos.mpr h₁₂
  have hI₃₁ : 0 < I₃ - I₁ := sub_pos.mpr (lt_trans h₁₂ h₂₃)
  have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
  intro ε hε
  -- Choose `η > 0` small enough to ensure both `|ω₁ t - Ω| < ε` and no sign flip of `ω₁`.
  set η : ℝ := min ε (|Ω| / 2)
  have hη : 0 < η := lt_min hε (by positivity)
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have hη_le_Ω : η ≤ |Ω| / 2 := min_le_right _ _
  -- Positive constants governing the Energy–Casimir quadratic form `2 C - 2 I₁ E`.
  set c_min : ℝ := I₂ * (I₂ - I₁)
  set c_max : ℝ := I₂ * (I₂ - I₁) + I₃ * (I₃ - I₁)
  have hc_min : 0 < c_min := mul_pos hI₂ hI₂₁
  have hc_max : 0 < c_max := by positivity
  -- Threshold on `δ` controlling `ω₂`, `ω₃`, and `|ω₁² - Ω²|`.
  set δ₁ : ℝ := |Ω| / 2
  set δ₂ : ℝ := Real.sqrt (c_min / c_max) * η
  set M_E : ℝ := 3 * I₁ * |Ω| + (I₂ + I₃) * |Ω| + (c_max / (I₂ - I₁)) * |Ω|
  have hM_E : 0 < M_E := by positivity
  set δ₃ : ℝ := (I₁ * |Ω| * η) / (2 * M_E)
  set δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro ω₁ ω₂ ω₃ hsol h0₁ h0₂ h0₃ t
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le₃ : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Step 1: Conserved Energy–Casimir invariant `V₁(t) = 2 C - 2 I₁ E = I₂(I₂-I₁)ω₂² + I₃(I₃-I₁)ω₃²`.
  have hV_eq : ∀ s, I₂ * (I₂ - I₁) * ω₂ s ^ 2 + I₃ * (I₃ - I₁) * ω₃ s ^ 2 =
      I₂ * (I₂ - I₁) * ω₂ 0 ^ 2 + I₃ * (I₃ - I₁) * ω₃ 0 ^ 2 := by
    intro s
    rw [← energyCasimir_axis1 I₁ I₂ I₃ (ω₁ s) (ω₂ s) (ω₃ s),
        ← energyCasimir_axis1 I₁ I₂ I₃ (ω₁ 0) (ω₂ 0) (ω₃ 0),
        rigidBody_casimir_conserved hsol s, rigidBody_energy_conserved hsol s]
  have hV0_bound : I₂ * (I₂ - I₁) * ω₂ 0 ^ 2 + I₃ * (I₃ - I₁) * ω₃ 0 ^ 2 < c_max * δ ^ 2 := by
    have h2sq : ω₂ 0 ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₂)
    have h3sq : ω₃ 0 ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₃)
    have hm1 : I₂ * (I₂ - I₁) * ω₂ 0 ^ 2 < I₂ * (I₂ - I₁) * δ ^ 2 :=
      mul_lt_mul_of_pos_left h2sq (mul_pos hI₂ hI₂₁)
    have hm2 : I₃ * (I₃ - I₁) * ω₃ 0 ^ 2 < I₃ * (I₃ - I₁) * δ ^ 2 :=
      mul_lt_mul_of_pos_left h3sq (mul_pos hI₃ hI₃₁)
    change _ < (I₂ * (I₂ - I₁) + I₃ * (I₃ - I₁)) * δ ^ 2
    linarith
  have hδ₂_sq : c_max * δ ^ 2 ≤ c_min * η ^ 2 := by
    have h1 : δ ^ 2 ≤ δ₂ ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hδ, abs_of_pos (by positivity : 0 < δ₂)]
      exact hδ_le₂)
    have h2 : δ₂ ^ 2 = (c_min / c_max) * η ^ 2 := by
      simp only [δ₂, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_min / c_max)]
    calc c_max * δ ^ 2 ≤ c_max * δ₂ ^ 2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_max)
      _ = c_min * η ^ 2 := by rw [h2]; field_simp
  -- Step 2: Bounds on `|ω₂ s|` and `|ω₃ s|` for ALL `s ∈ ℝ`.
  have h23_bound : ∀ s, |ω₂ s| < η ∧ |ω₃ s| < η := by
    intro s
    have hVs : I₂ * (I₂ - I₁) * ω₂ s ^ 2 + I₃ * (I₃ - I₁) * ω₃ s ^ 2 < c_min * η ^ 2 :=
      lt_of_lt_of_le (by rw [hV_eq s]; exact hV0_bound) hδ₂_sq
    have h3_nonneg : 0 ≤ I₃ * (I₃ - I₁) * ω₃ s ^ 2 := by positivity
    have h2_nonneg : 0 ≤ I₂ * (I₂ - I₁) * ω₂ s ^ 2 := by positivity
    have h2sq : ω₂ s ^ 2 < η ^ 2 := by
      have : c_min * ω₂ s ^ 2 < c_min * η ^ 2 := by change I₂ * (I₂ - I₁) * _ < _; linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hc_min)
    have h3sq : ω₃ s ^ 2 < η ^ 2 := by
      have hc3 : c_min ≤ I₃ * (I₃ - I₁) := by
        change I₂ * (I₂ - I₁) ≤ I₃ * (I₃ - I₁)
        nlinarith
      have : c_min * ω₃ s ^ 2 ≤ I₃ * (I₃ - I₁) * ω₃ s ^ 2 :=
        mul_le_mul_of_nonneg_right hc3 (sq_nonneg _)
      have : c_min * ω₃ s ^ 2 < c_min * η ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hc_min)
    constructor
    · exact (sq_lt_sq.mp h2sq).trans_eq (abs_of_pos hη)
    · exact (sq_lt_sq.mp h3sq).trans_eq (abs_of_pos hη)
  -- Step 3: Bound on `|ω₁ s ^ 2 - Ω ^ 2|` for ALL `s ∈ ℝ` from conservation of energy `2 E`.
  have h1sq_bound : ∀ s, |ω₁ s ^ 2 - Ω ^ 2| < |Ω| * η := by
    intro s
    have hE := rigidBody_energy_conserved hsol s
    unfold rigidBodyEnergy at hE
    have hId : I₁ * (ω₁ s ^ 2 - Ω ^ 2) =
        I₁ * (ω₁ 0 ^ 2 - Ω ^ 2) + (I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2) -
          (I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2) := by linarith
    -- Bound `I₁ |ω₁ 0 ^ 2 - Ω ^ 2|`.
    have hω1_0_sum : |ω₁ 0 + Ω| ≤ 3 * |Ω| := by
      have : |ω₁ 0 - Ω| < |Ω| / 2 := lt_of_lt_of_le h0₁ hδ_le₁
      have htri : |ω₁ 0 + Ω| = |(ω₁ 0 - Ω) + 2 * Ω| := by congr 1; ring
      rw [htri]
      calc |(ω₁ 0 - Ω) + 2 * Ω| ≤ |ω₁ 0 - Ω| + |2 * Ω| := abs_add_le _ _
        _ = |ω₁ 0 - Ω| + 2 * |Ω| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 * |Ω| := by linarith
    have hterm1 : I₁ * |ω₁ 0 ^ 2 - Ω ^ 2| ≤ 3 * I₁ * |Ω| * δ := by
      have hfac : |ω₁ 0 ^ 2 - Ω ^ 2| = |ω₁ 0 - Ω| * |ω₁ 0 + Ω| := by
        rw [← abs_mul]; congr 1; ring
      rw [hfac]
      have hprod : |ω₁ 0 - Ω| * |ω₁ 0 + Ω| ≤ δ * (3 * |Ω|) :=
        mul_le_mul (le_of_lt h0₁) hω1_0_sum (abs_nonneg _) (le_of_lt hδ)
      nlinarith
    -- Bound `I₂ ω₂ 0 ^ 2 + I₃ ω₃ 0 ^ 2`.
    have hδ_le_Ω : δ ≤ |Ω| := le_trans hδ_le₁ (by dsimp only [δ₁]; linarith)
    have hδ_sq_le : δ ^ 2 ≤ |Ω| * δ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hδ_le_Ω (le_of_lt hδ)
    have hterm2 : I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2 ≤ (I₂ + I₃) * |Ω| * δ := by
      have h2sq : ω₂ 0 ^ 2 ≤ δ ^ 2 := le_of_lt (sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₂))
      have h3sq : ω₃ 0 ^ 2 ≤ δ ^ 2 := le_of_lt (sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₃))
      have hm2 : I₂ * ω₂ 0 ^ 2 ≤ I₂ * (|Ω| * δ) :=
        mul_le_mul_of_nonneg_left (le_trans h2sq hδ_sq_le) (le_of_lt hI₂)
      have hm3 : I₃ * ω₃ 0 ^ 2 ≤ I₃ * (|Ω| * δ) :=
        mul_le_mul_of_nonneg_left (le_trans h3sq hδ_sq_le) (le_of_lt hI₃)
      linarith
    -- Bound `I₂ ω₂ s ^ 2 + I₃ ω₃ s ^ 2` via `V₁(s) = V₁(0) < c_max δ²`.
    have hterm3 : I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2 ≤ (c_max / (I₂ - I₁)) * |Ω| * δ := by
      have hlow : (I₂ - I₁) * (I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2) ≤
          I₂ * (I₂ - I₁) * ω₂ s ^ 2 + I₃ * (I₃ - I₁) * ω₃ s ^ 2 := by
        have hstep : (I₂ - I₁) * (I₃ * ω₃ s ^ 2) ≤ (I₃ - I₁) * (I₃ * ω₃ s ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hup : I₂ * (I₂ - I₁) * ω₂ s ^ 2 + I₃ * (I₃ - I₁) * ω₃ s ^ 2 ≤ c_max * δ ^ 2 := by
        rw [hV_eq s]; exact le_of_lt hV0_bound
      have hdiv : I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2 ≤ (c_max / (I₂ - I₁)) * δ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hI₂₁]
        linarith
      calc I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2
          ≤ (c_max / (I₂ - I₁)) * δ ^ 2 := hdiv
        _ ≤ (c_max / (I₂ - I₁)) * (|Ω| * δ) :=
            mul_le_mul_of_nonneg_left hδ_sq_le (by positivity)
        _ = (c_max / (I₂ - I₁)) * |Ω| * δ := by ring
    have hI1_abs : I₁ * |ω₁ s ^ 2 - Ω ^ 2| ≤ M_E * δ := by
      have h1 : I₁ * |ω₁ s ^ 2 - Ω ^ 2| = |I₁ * (ω₁ s ^ 2 - Ω ^ 2)| := by
        rw [abs_mul, abs_of_pos hI₁]
      rw [h1, hId]
      have htri : |I₁ * (ω₁ 0 ^ 2 - Ω ^ 2) + (I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2) -
          (I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2)| ≤
          |I₁ * (ω₁ 0 ^ 2 - Ω ^ 2)| + |I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2| +
            |I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2| := by
        calc _ ≤ |I₁ * (ω₁ 0 ^ 2 - Ω ^ 2) + (I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2)| +
              |I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2| := abs_sub _ _
          _ ≤ |I₁ * (ω₁ 0 ^ 2 - Ω ^ 2)| + |I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2| +
              |I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2| := by gcongr; exact abs_add_le _ _
      rw [abs_mul, abs_of_pos hI₁,
          abs_of_nonneg (by positivity : 0 ≤ I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2)] at htri
      calc |I₁ * (ω₁ 0 ^ 2 - Ω ^ 2) + (I₂ * ω₂ 0 ^ 2 + I₃ * ω₃ 0 ^ 2) -
              (I₂ * ω₂ s ^ 2 + I₃ * ω₃ s ^ 2)|
          ≤ 3 * I₁ * |Ω| * δ + (I₂ + I₃) * |Ω| * δ + (c_max / (I₂ - I₁)) * |Ω| * δ := by linarith
        _ = M_E * δ := by simp only [M_E]; ring
    have hMEδ : M_E * δ < I₁ * (|Ω| * η) := by
      have hle : M_E * δ ≤ M_E * δ₃ := mul_le_mul_of_nonneg_left hδ_le₃ (le_of_lt hM_E)
      have heq : M_E * δ₃ = (1 / 2 : ℝ) * (I₁ * (|Ω| * η)) := by
        simp only [δ₃]
        field_simp
      have hpos : 0 < I₁ * (|Ω| * η) := by positivity
      linarith
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hI1_abs hMEδ) (le_of_lt hI₁)
  -- Step 4: Since `|ω₁ s ^ 2 - Ω ^ 2| < |Ω|² / 2`, `ω₁` never vanishes and keeps sign `Ω`.
  have hω₁_cont : Continuous ω₁ :=
    continuous_iff_continuousAt.mpr fun s => (hsol s).differentiableAt_ω₁.continuousAt
  have hω₁_ne : ∀ s, ω₁ s ≠ 0 := by
    intro s hs
    have hlt := h1sq_bound s
    rw [hs, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg Ω)] at hlt
    have hΩsq : |Ω| ^ 2 = Ω ^ 2 := sq_abs Ω
    have hhalf : |Ω| * η ≤ |Ω| ^ 2 / 2 := by
      calc |Ω| * η ≤ |Ω| * (|Ω| / 2) := mul_le_mul_of_nonneg_left hη_le_Ω (le_of_lt hΩpos)
        _ = |Ω| ^ 2 / 2 := by ring
    linarith [sq_pos_of_pos hΩpos]
  have hω₁_0_sign : 0 < ω₁ 0 * Ω := by
    have h0' : |ω₁ 0 - Ω| < |Ω| / 2 := lt_of_lt_of_le h0₁ hδ_le₁
    rcases lt_or_gt_of_ne hΩ with hΩneg | hΩp
    · rw [abs_of_neg hΩneg] at h0'
      have h1 : ω₁ 0 - Ω < -Ω / 2 := (abs_lt.mp h0').2
      nlinarith
    · rw [abs_of_pos hΩp] at h0'
      have h1 : -(Ω / 2) < ω₁ 0 - Ω := (abs_lt.mp h0').1
      nlinarith
  have hsign_t : 0 < ω₁ t * Ω := continuous_preserves_sign hω₁_cont hω₁_0_sign hω₁_ne t
  have h1_lt : |ω₁ t - Ω| < η := by
    have hle := abs_sub_le_of_same_sign hsign_t
    have hlt : |ω₁ t ^ 2 - Ω ^ 2| / |Ω| < η := by
      rw [div_lt_iff₀ hΩpos]
      simpa [mul_comm] using h1sq_bound t
    exact lt_of_le_of_lt hle hlt
  exact ⟨lt_of_lt_of_le h1_lt hη_le_ε,
    lt_of_lt_of_le (h23_bound t).1 hη_le_ε,
    lt_of_lt_of_le (h23_bound t).2 hη_le_ε⟩

/-- **Arnold's Nonlinear Stability Theorem for the Longest Principal Axis (1966, §7):**
Assume `0 < I₁ < I₂ < I₃` and `Ω ≠ 0`. Then steady rotation `(0, 0, Ω)` about the longest
principal axis (`I₃`) is **nonlinearly Lyapunov stable**: for every `ε > 0`, there exists
`δ > 0` such that any solution of Euler's rigid-body equations starting within `δ` of
`(0, 0, Ω)` remains within `ε` of `(0, 0, Ω)` for all `t ∈ ℝ`. -/
theorem arnold_stability_longest_axis {I₁ I₂ I₃ Ω : ℝ}
    (hI₁ : 0 < I₁) (h₁₂ : I₁ < I₂) (h₂₃ : I₂ < I₃) (hΩ : Ω ≠ 0) :
    ∀ ε > 0, ∃ δ > 0, ∀ ω₁ ω₂ ω₃ : ℝ → ℝ,
      (∀ t, RigidBodyAt I₁ I₂ I₃ ω₁ ω₂ ω₃ t) →
      |ω₁ 0| < δ → |ω₂ 0| < δ → |ω₃ 0 - Ω| < δ →
      ∀ t, |ω₁ t| < ε ∧ |ω₂ t| < ε ∧ |ω₃ t - Ω| < ε := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h₁₂
  have hI₃ : 0 < I₃ := lt_trans hI₂ h₂₃
  have hI₃₁ : 0 < I₃ - I₁ := sub_pos.mpr (lt_trans h₁₂ h₂₃)
  have hI₃₂ : 0 < I₃ - I₂ := sub_pos.mpr h₂₃
  have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
  intro ε hε
  set η : ℝ := min ε (|Ω| / 2)
  have hη : 0 < η := lt_min hε (by positivity)
  have hη_le_ε : η ≤ ε := min_le_left _ _
  have hη_le_Ω : η ≤ |Ω| / 2 := min_le_right _ _
  -- Positive constants governing the Energy–Casimir quadratic form `2 I₃ E - 2 C`.
  set c_min : ℝ := min (I₁ * (I₃ - I₁)) (I₂ * (I₃ - I₂))
  set c_max : ℝ := I₁ * (I₃ - I₁) + I₂ * (I₃ - I₂)
  have hc_min : 0 < c_min := lt_min (mul_pos hI₁ hI₃₁) (mul_pos hI₂ hI₃₂)
  have hc_max : 0 < c_max := by positivity
  set δ₁ : ℝ := |Ω| / 2
  set δ₂ : ℝ := Real.sqrt (c_min / c_max) * η
  set M_E : ℝ := 3 * I₃ * |Ω| + (I₁ + I₂) * |Ω| + (c_max / (I₃ - I₂)) * |Ω|
  have hM_E : 0 < M_E := by positivity
  set δ₃ : ℝ := (I₃ * |Ω| * η) / (2 * M_E)
  set δ : ℝ := min δ₁ (min δ₂ δ₃)
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ, ?_⟩
  intro ω₁ ω₂ ω₃ hsol h0₁ h0₂ h0₃ t
  have hδ_le₁ : δ ≤ δ₁ := min_le_left _ _
  have hδ_le₂ : δ ≤ δ₂ := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_le₃ : δ ≤ δ₃ := le_trans (min_le_right _ _) (min_le_right _ _)
  -- Step 1: Conserved Energy–Casimir invariant `V₃(t) = 2 I₃ E - 2 C = I₁(I₃-I₁)ω₁² + I₂(I₃-I₂)ω₂²`.
  have hV_eq : ∀ s, I₁ * (I₃ - I₁) * ω₁ s ^ 2 + I₂ * (I₃ - I₂) * ω₂ s ^ 2 =
      I₁ * (I₃ - I₁) * ω₁ 0 ^ 2 + I₂ * (I₃ - I₂) * ω₂ 0 ^ 2 := by
    intro s
    rw [← energyCasimir_axis3 I₁ I₂ I₃ (ω₁ s) (ω₂ s) (ω₃ s),
        ← energyCasimir_axis3 I₁ I₂ I₃ (ω₁ 0) (ω₂ 0) (ω₃ 0),
        rigidBody_casimir_conserved hsol s, rigidBody_energy_conserved hsol s]
  have hV0_bound : I₁ * (I₃ - I₁) * ω₁ 0 ^ 2 + I₂ * (I₃ - I₂) * ω₂ 0 ^ 2 < c_max * δ ^ 2 := by
    have h1sq : ω₁ 0 ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₁)
    have h2sq : ω₂ 0 ^ 2 < δ ^ 2 := sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₂)
    have hm1 : I₁ * (I₃ - I₁) * ω₁ 0 ^ 2 < I₁ * (I₃ - I₁) * δ ^ 2 :=
      mul_lt_mul_of_pos_left h1sq (mul_pos hI₁ hI₃₁)
    have hm2 : I₂ * (I₃ - I₂) * ω₂ 0 ^ 2 < I₂ * (I₃ - I₂) * δ ^ 2 :=
      mul_lt_mul_of_pos_left h2sq (mul_pos hI₂ hI₃₂)
    change _ < (I₁ * (I₃ - I₁) + I₂ * (I₃ - I₂)) * δ ^ 2
    linarith
  have hδ₂_sq : c_max * δ ^ 2 ≤ c_min * η ^ 2 := by
    have h1 : δ ^ 2 ≤ δ₂ ^ 2 := sq_le_sq.mpr (by
      rw [abs_of_pos hδ, abs_of_pos (by positivity : 0 < δ₂)]
      exact hδ_le₂)
    have h2 : δ₂ ^ 2 = (c_min / c_max) * η ^ 2 := by
      simp only [δ₂, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ c_min / c_max)]
    calc c_max * δ ^ 2 ≤ c_max * δ₂ ^ 2 := mul_le_mul_of_nonneg_left h1 (le_of_lt hc_max)
      _ = c_min * η ^ 2 := by rw [h2]; field_simp
  -- Step 2: Bounds on `|ω₁ s|` and `|ω₂ s|` for ALL `s ∈ ℝ`.
  have h12_bound : ∀ s, |ω₁ s| < η ∧ |ω₂ s| < η := by
    intro s
    have hVs : I₁ * (I₃ - I₁) * ω₁ s ^ 2 + I₂ * (I₃ - I₂) * ω₂ s ^ 2 < c_min * η ^ 2 :=
      lt_of_lt_of_le (by rw [hV_eq s]; exact hV0_bound) hδ₂_sq
    have h1_nonneg : 0 ≤ I₁ * (I₃ - I₁) * ω₁ s ^ 2 := by positivity
    have h2_nonneg : 0 ≤ I₂ * (I₃ - I₂) * ω₂ s ^ 2 := by positivity
    have h1sq : ω₁ s ^ 2 < η ^ 2 := by
      have hc1 : c_min ≤ I₁ * (I₃ - I₁) := min_le_left _ _
      have : c_min * ω₁ s ^ 2 ≤ I₁ * (I₃ - I₁) * ω₁ s ^ 2 :=
        mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
      have : c_min * ω₁ s ^ 2 < c_min * η ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hc_min)
    have h2sq : ω₂ s ^ 2 < η ^ 2 := by
      have hc2 : c_min ≤ I₂ * (I₃ - I₂) := min_le_right _ _
      have : c_min * ω₂ s ^ 2 ≤ I₂ * (I₃ - I₂) * ω₂ s ^ 2 :=
        mul_le_mul_of_nonneg_right hc2 (sq_nonneg _)
      have : c_min * ω₂ s ^ 2 < c_min * η ^ 2 := by linarith
      exact lt_of_mul_lt_mul_left this (le_of_lt hc_min)
    constructor
    · exact (sq_lt_sq.mp h1sq).trans_eq (abs_of_pos hη)
    · exact (sq_lt_sq.mp h2sq).trans_eq (abs_of_pos hη)
  -- Step 3: Bound on `|ω₃ s ^ 2 - Ω ^ 2|` for ALL `s ∈ ℝ` from conservation of energy `2 E`.
  have h3sq_bound : ∀ s, |ω₃ s ^ 2 - Ω ^ 2| < |Ω| * η := by
    intro s
    have hE := rigidBody_energy_conserved hsol s
    unfold rigidBodyEnergy at hE
    have hId : I₃ * (ω₃ s ^ 2 - Ω ^ 2) =
        I₃ * (ω₃ 0 ^ 2 - Ω ^ 2) + (I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2) -
          (I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2) := by linarith
    have hω3_0_sum : |ω₃ 0 + Ω| ≤ 3 * |Ω| := by
      have : |ω₃ 0 - Ω| < |Ω| / 2 := lt_of_lt_of_le h0₃ hδ_le₁
      have htri : |ω₃ 0 + Ω| = |(ω₃ 0 - Ω) + 2 * Ω| := by congr 1; ring
      rw [htri]
      calc |(ω₃ 0 - Ω) + 2 * Ω| ≤ |ω₃ 0 - Ω| + |2 * Ω| := abs_add_le _ _
        _ = |ω₃ 0 - Ω| + 2 * |Ω| := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        _ ≤ 3 * |Ω| := by linarith
    have hterm1 : I₃ * |ω₃ 0 ^ 2 - Ω ^ 2| ≤ 3 * I₃ * |Ω| * δ := by
      have hfac : |ω₃ 0 ^ 2 - Ω ^ 2| = |ω₃ 0 - Ω| * |ω₃ 0 + Ω| := by
        rw [← abs_mul]; congr 1; ring
      rw [hfac]
      have hprod : |ω₃ 0 - Ω| * |ω₃ 0 + Ω| ≤ δ * (3 * |Ω|) :=
        mul_le_mul (le_of_lt h0₃) hω3_0_sum (abs_nonneg _) (le_of_lt hδ)
      nlinarith
    have hδ_le_Ω : δ ≤ |Ω| := le_trans hδ_le₁ (by dsimp only [δ₁]; linarith)
    have hδ_sq_le : δ ^ 2 ≤ |Ω| * δ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hδ_le_Ω (le_of_lt hδ)
    have hterm2 : I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2 ≤ (I₁ + I₂) * |Ω| * δ := by
      have h1sq : ω₁ 0 ^ 2 ≤ δ ^ 2 := le_of_lt (sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₁))
      have h2sq : ω₂ 0 ^ 2 ≤ δ ^ 2 := le_of_lt (sq_lt_sq.mpr (by rw [abs_of_pos hδ]; exact h0₂))
      have hm1 : I₁ * ω₁ 0 ^ 2 ≤ I₁ * (|Ω| * δ) :=
        mul_le_mul_of_nonneg_left (le_trans h1sq hδ_sq_le) (le_of_lt hI₁)
      have hm2 : I₂ * ω₂ 0 ^ 2 ≤ I₂ * (|Ω| * δ) :=
        mul_le_mul_of_nonneg_left (le_trans h2sq hδ_sq_le) (le_of_lt hI₂)
      linarith
    have hterm3 : I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2 ≤ (c_max / (I₃ - I₂)) * |Ω| * δ := by
      have hlow : (I₃ - I₂) * (I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2) ≤
          I₁ * (I₃ - I₁) * ω₁ s ^ 2 + I₂ * (I₃ - I₂) * ω₂ s ^ 2 := by
        have hstep : (I₃ - I₂) * (I₁ * ω₁ s ^ 2) ≤ (I₃ - I₁) * (I₁ * ω₁ s ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        linarith
      have hup : I₁ * (I₃ - I₁) * ω₁ s ^ 2 + I₂ * (I₃ - I₂) * ω₂ s ^ 2 ≤ c_max * δ ^ 2 := by
        rw [hV_eq s]; exact le_of_lt hV0_bound
      have hdiv : I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2 ≤ (c_max / (I₃ - I₂)) * δ ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hI₃₂]
        linarith
      calc I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2
          ≤ (c_max / (I₃ - I₂)) * δ ^ 2 := hdiv
        _ ≤ (c_max / (I₃ - I₂)) * (|Ω| * δ) :=
            mul_le_mul_of_nonneg_left hδ_sq_le (by positivity)
        _ = (c_max / (I₃ - I₂)) * |Ω| * δ := by ring
    have hI3_abs : I₃ * |ω₃ s ^ 2 - Ω ^ 2| ≤ M_E * δ := by
      have h1 : I₃ * |ω₃ s ^ 2 - Ω ^ 2| = |I₃ * (ω₃ s ^ 2 - Ω ^ 2)| := by
        rw [abs_mul, abs_of_pos hI₃]
      rw [h1, hId]
      have htri : |I₃ * (ω₃ 0 ^ 2 - Ω ^ 2) + (I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2) -
          (I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2)| ≤
          |I₃ * (ω₃ 0 ^ 2 - Ω ^ 2)| + |I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2| +
            |I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2| := by
        calc _ ≤ |I₃ * (ω₃ 0 ^ 2 - Ω ^ 2) + (I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2)| +
              |I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2| := abs_sub _ _
          _ ≤ |I₃ * (ω₃ 0 ^ 2 - Ω ^ 2)| + |I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2| +
              |I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2| := by gcongr; exact abs_add_le _ _
      rw [abs_mul, abs_of_pos hI₃,
          abs_of_nonneg (by positivity : 0 ≤ I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2),
          abs_of_nonneg (by positivity : 0 ≤ I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2)] at htri
      calc |I₃ * (ω₃ 0 ^ 2 - Ω ^ 2) + (I₁ * ω₁ 0 ^ 2 + I₂ * ω₂ 0 ^ 2) -
              (I₁ * ω₁ s ^ 2 + I₂ * ω₂ s ^ 2)|
          ≤ 3 * I₃ * |Ω| * δ + (I₁ + I₂) * |Ω| * δ + (c_max / (I₃ - I₂)) * |Ω| * δ := by linarith
        _ = M_E * δ := by simp only [M_E]; ring
    have hMEδ : M_E * δ < I₃ * (|Ω| * η) := by
      have hle : M_E * δ ≤ M_E * δ₃ := mul_le_mul_of_nonneg_left hδ_le₃ (le_of_lt hM_E)
      have heq : M_E * δ₃ = (1 / 2 : ℝ) * (I₃ * (|Ω| * η)) := by
        simp only [δ₃]
        field_simp
      have hpos : 0 < I₃ * (|Ω| * η) := by positivity
      linarith
    exact lt_of_mul_lt_mul_left (lt_of_le_of_lt hI3_abs hMEδ) (le_of_lt hI₃)
  -- Step 4: `ω₃` never vanishes and keeps the same sign as `Ω`.
  have hω₃_cont : Continuous ω₃ :=
    continuous_iff_continuousAt.mpr fun s => (hsol s).differentiableAt_ω₃.continuousAt
  have hω₃_ne : ∀ s, ω₃ s ≠ 0 := by
    intro s hs
    have hlt := h3sq_bound s
    rw [hs, zero_pow two_ne_zero, zero_sub, abs_neg, abs_of_nonneg (sq_nonneg Ω)] at hlt
    have hΩsq : |Ω| ^ 2 = Ω ^ 2 := sq_abs Ω
    have hhalf : |Ω| * η ≤ |Ω| ^ 2 / 2 := by
      calc |Ω| * η ≤ |Ω| * (|Ω| / 2) := mul_le_mul_of_nonneg_left hη_le_Ω (le_of_lt hΩpos)
        _ = |Ω| ^ 2 / 2 := by ring
    linarith [sq_pos_of_pos hΩpos]
  have hω₃_0_sign : 0 < ω₃ 0 * Ω := by
    have h0' : |ω₃ 0 - Ω| < |Ω| / 2 := lt_of_lt_of_le h0₃ hδ_le₁
    rcases lt_or_gt_of_ne hΩ with hΩneg | hΩp
    · rw [abs_of_neg hΩneg] at h0'
      have h1 : ω₃ 0 - Ω < -Ω / 2 := (abs_lt.mp h0').2
      nlinarith
    · rw [abs_of_pos hΩp] at h0'
      have h1 : -(Ω / 2) < ω₃ 0 - Ω := (abs_lt.mp h0').1
      nlinarith
  have hsign_t : 0 < ω₃ t * Ω := continuous_preserves_sign hω₃_cont hω₃_0_sign hω₃_ne t
  have h3_lt : |ω₃ t - Ω| < η := by
    have hle := abs_sub_le_of_same_sign hsign_t
    have hlt : |ω₃ t ^ 2 - Ω ^ 2| / |Ω| < η := by
      rw [div_lt_iff₀ hΩpos]
      simpa [mul_comm] using h3sq_bound t
    exact lt_of_le_of_lt hle hlt
  exact ⟨lt_of_lt_of_le (h12_bound t).1 hη_le_ε,
    lt_of_lt_of_le (h12_bound t).2 hη_le_ε,
    lt_of_lt_of_le h3_lt hη_le_ε⟩

/-! ## Section 6: Instability of the Intermediate Axis — Spectrum, Heteroclinic Flip & Nonlinear Instability (§7) -/

/-- Unstable exponential growth rate `μ = |Ω| √((I₃ - I₂)(I₂ - I₁) / (I₁ I₃))` for
perturbations around steady rotation `(0, Ω, 0)` about the intermediate principal axis. -/
noncomputable def intermediateAxisRate (I₁ I₂ I₃ Ω : ℝ) : ℝ :=
  |Ω| * Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃))

/-- **Linearized instability of the intermediate axis:**
For `0 < I₁ < I₂ < I₃` and `Ω ≠ 0`, `μ = |Ω| √((I₃ - I₂)(I₂ - I₁) / (I₁ I₃)) > 0` is a
strictly positive real eigenvalue of the Euler equations linearized around `(0, Ω, 0)`,
with explicit nonzero eigenvector `(v₁, v₃)`. -/
theorem intermediate_axis_linearized_eigenvalue {I₁ I₂ I₃ Ω : ℝ}
    (hI₁ : 0 < I₁) (h₁₂ : I₁ < I₂) (h₂₃ : I₂ < I₃) (hΩ : Ω ≠ 0) :
    let μ := intermediateAxisRate I₁ I₂ I₃ Ω
    0 < μ ∧
      ∃ v₁ v₃ : ℝ, (v₁ ≠ 0 ∧ v₃ ≠ 0) ∧
        I₁ * (μ * v₁) = (I₂ - I₃) * Ω * v₃ ∧
        I₃ * (μ * v₃) = (I₁ - I₂) * Ω * v₁ := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h₁₂
  have hI₃ : 0 < I₃ := lt_trans hI₂ h₂₃
  have hI₂₁ : 0 < I₂ - I₁ := sub_pos.mpr h₁₂
  have hI₃₂ : 0 < I₃ - I₂ := sub_pos.mpr h₂₃
  have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
  have hμ_pos : 0 < intermediateAxisRate I₁ I₂ I₃ Ω := by
    unfold intermediateAxisRate
    exact mul_pos hΩpos (Real.sqrt_pos.mpr (by positivity))
  refine ⟨hμ_pos, ?_⟩
  set v₁ : ℝ := |Ω| * Real.sqrt ((I₃ - I₂) / I₁)
  set v₃ : ℝ := -Ω * Real.sqrt ((I₂ - I₁) / I₃)
  refine ⟨v₁, v₃, ⟨by positivity, mul_ne_zero (neg_ne_zero.mpr hΩ) (ne_of_gt (Real.sqrt_pos.mpr (by positivity)))⟩, ?_, ?_⟩
  · -- `I₁ * (μ * v₁) = (I₂ - I₃) * Ω * v₃`
    simp only [intermediateAxisRate, v₁, v₃]
    have hsq : Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * Real.sqrt ((I₃ - I₂) / I₁) =
        ((I₃ - I₂) / I₁) * Real.sqrt ((I₂ - I₁) / I₃) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * ((I₃ - I₂) / I₁) =
          ((I₃ - I₂) / I₁) ^ 2 * ((I₂ - I₁) / I₃) := by field_simp
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    have hΩsq : |Ω| * |Ω| = Ω * Ω := by rw [← sq, sq_abs, sq]
    calc I₁ * (|Ω| * Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * (|Ω| * Real.sqrt ((I₃ - I₂) / I₁)))
        = I₁ * (|Ω| * |Ω|) * (Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * Real.sqrt ((I₃ - I₂) / I₁)) := by ring
      _ = I₁ * (Ω * Ω) * (((I₃ - I₂) / I₁) * Real.sqrt ((I₂ - I₁) / I₃)) := by rw [hΩsq, hsq]
      _ = (I₂ - I₃) * Ω * (-Ω * Real.sqrt ((I₂ - I₁) / I₃)) := by field_simp; ring
  · -- `I₃ * (μ * v₃) = (I₁ - I₂) * Ω * v₁`
    simp only [intermediateAxisRate, v₁, v₃]
    have hsq : Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * Real.sqrt ((I₂ - I₁) / I₃) =
        ((I₂ - I₁) / I₃) * Real.sqrt ((I₃ - I₂) / I₁) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * ((I₂ - I₁) / I₃) =
          ((I₂ - I₁) / I₃) ^ 2 * ((I₃ - I₂) / I₁) := by field_simp
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc I₃ * (|Ω| * Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * (-Ω * Real.sqrt ((I₂ - I₁) / I₃)))
        = -(I₃ * |Ω| * Ω) * (Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * Real.sqrt ((I₂ - I₁) / I₃)) := by ring
      _ = -(I₃ * |Ω| * Ω) * (((I₂ - I₁) / I₃) * Real.sqrt ((I₃ - I₂) / I₁)) := by rw [hsq]
      _ = (I₁ - I₂) * Ω * (|Ω| * Real.sqrt ((I₃ - I₂) / I₁)) := by field_simp; ring

/-- Explicit heteroclinic (Dzhanibekov / tennis-racket flip) trajectory on the intermediate-axis
separatrix, centered at flip time `t₀`. As `t` runs from `-∞` to `+∞`, the angular velocity
flips from `(0, +Ω, 0)` through `(A₁, 0, A₃)` at `t = t₀` to `(0, -Ω, 0)`. -/
noncomputable def sepOmega1 (I₁ I₂ I₃ Ω t₀ t : ℝ) : ℝ :=
  |Ω| * Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) *
    (Real.cosh (intermediateAxisRate I₁ I₂ I₃ Ω * (t - t₀)))⁻¹

noncomputable def sepOmega2 (I₁ I₂ I₃ Ω t₀ t : ℝ) : ℝ :=
  -Ω * Real.tanh (intermediateAxisRate I₁ I₂ I₃ Ω * (t - t₀))

noncomputable def sepOmega3 (I₁ I₂ I₃ Ω t₀ t : ℝ) : ℝ :=
  -Ω * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) *
    (Real.cosh (intermediateAxisRate I₁ I₂ I₃ Ω * (t - t₀)))⁻¹

private lemma hasDerivAt_inv_cosh (μ t₀ t : ℝ) :
    HasDerivAt (fun s => (Real.cosh (μ * (s - t₀)))⁻¹)
      (-μ * Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹) t := by
  have hlin : HasDerivAt (fun s => μ * (s - t₀)) μ t := by
    have h1 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa using h1.const_mul μ
  have hcosh : HasDerivAt (fun s => Real.cosh (μ * (s - t₀)))
      (Real.sinh (μ * (t - t₀)) * μ) t :=
    (Real.hasDerivAt_cosh _).comp t hlin
  have hne : Real.cosh (μ * (t - t₀)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hinv := hcosh.inv hne
  convert hinv using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp

private lemma hasDerivAt_tanh_aff (μ t₀ t : ℝ) :
    HasDerivAt (fun s => Real.tanh (μ * (s - t₀)))
      (μ * ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2) t := by
  have hlin : HasDerivAt (fun s => μ * (s - t₀)) μ t := by
    have h1 : HasDerivAt (fun s => s - t₀) 1 t := (hasDerivAt_id t).sub_const t₀
    simpa using h1.const_mul μ
  have hsinh : HasDerivAt (fun s => Real.sinh (μ * (s - t₀)))
      (Real.cosh (μ * (t - t₀)) * μ) t :=
    (Real.hasDerivAt_sinh _).comp t hlin
  have hcosh : HasDerivAt (fun s => Real.cosh (μ * (s - t₀)))
      (Real.sinh (μ * (t - t₀)) * μ) t :=
    (Real.hasDerivAt_cosh _).comp t hlin
  have hne : Real.cosh (μ * (t - t₀)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
  have hdiv := hsinh.div hcosh hne
  have hfun : (fun s => Real.tanh (μ * (s - t₀))) =
      (fun s => Real.sinh (μ * (s - t₀)) / Real.cosh (μ * (s - t₀))) := by
    ext s; exact Real.tanh_eq_sinh_div_cosh _
  rw [hfun]
  convert hdiv using 1
  have hpyth := Real.cosh_sq_sub_sinh_sq (μ * (t - t₀))
  have hnum : Real.cosh (μ * (t - t₀)) * μ * Real.cosh (μ * (t - t₀)) -
      Real.sinh (μ * (t - t₀)) * (Real.sinh (μ * (t - t₀)) * μ) = μ := by
    calc _ = μ * (Real.cosh (μ * (t - t₀)) ^ 2 - Real.sinh (μ * (t - t₀)) ^ 2) := by ring
      _ = μ := by rw [hpyth, mul_one]
  rw [hnum]
  field_simp

/-- **Exact Heteroclinic Separatrix Solution (Dzhanibekov / Tennis-Racket Flip):**
For `0 < I₁ < I₂ < I₃`, `Ω ≠ 0`, and any flip time `t₀ ∈ ℝ`, `(sepOmega1, sepOmega2, sepOmega3)`
is an exact global solution of Euler's rigid-body equations lying on the separatrix
`I₁ (I₂ - I₁) ω₁² = I₃ (I₃ - I₂) ω₃²`, with `2 E = I₂ Ω²`, `2 C = I₂² Ω²`, and `ω₂(t₀) = 0`. -/
theorem intermediate_axis_heteroclinic_solution {I₁ I₂ I₃ Ω : ℝ}
    (hI₁ : 0 < I₁) (h₁₂ : I₁ < I₂) (h₂₃ : I₂ < I₃) (t₀ : ℝ) :
    (∀ t, RigidBodyAt I₁ I₂ I₃
      (sepOmega1 I₁ I₂ I₃ Ω t₀) (sepOmega2 I₁ I₂ I₃ Ω t₀) (sepOmega3 I₁ I₂ I₃ Ω t₀) t) ∧
    (∀ t, I₁ * (I₂ - I₁) * sepOmega1 I₁ I₂ I₃ Ω t₀ t ^ 2 =
      I₃ * (I₃ - I₂) * sepOmega3 I₁ I₂ I₃ Ω t₀ t ^ 2) ∧
    (∀ t, 2 * rigidBodyEnergy I₁ I₂ I₃
      (sepOmega1 I₁ I₂ I₃ Ω t₀ t) (sepOmega2 I₁ I₂ I₃ Ω t₀ t) (sepOmega3 I₁ I₂ I₃ Ω t₀ t) =
      I₂ * Ω ^ 2) ∧
    sepOmega2 I₁ I₂ I₃ Ω t₀ t₀ = 0 := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h₁₂
  have hI₃ : 0 < I₃ := lt_trans hI₂ h₂₃
  have hI₂₁ : 0 < I₂ - I₁ := sub_pos.mpr h₁₂
  have hI₃₂ : 0 < I₃ - I₂ := sub_pos.mpr h₂₃
  have hI₃₁ : 0 < I₃ - I₁ := sub_pos.mpr (lt_trans h₁₂ h₂₃)
  set μ := intermediateAxisRate I₁ I₂ I₃ Ω
  set A₁ := |Ω| * Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))
  set A₃ := -Ω * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))
  have hΩsq : |Ω| * |Ω| = Ω * Ω := by rw [← sq, sq_abs, sq]
  -- Algebraic identities connecting `μ`, `A₁`, `A₃`:
  have hRel1 : I₁ * μ * A₁ = -(I₃ - I₂) * Ω * A₃ := by
    simp only [μ, intermediateAxisRate, A₁, A₃]
    have hsq : Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) *
        Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) =
        ((I₃ - I₂) / I₁) * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) =
          ((I₃ - I₂) / I₁) ^ 2 * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) := by field_simp
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc I₁ * (|Ω| * Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃))) *
            (|Ω| * Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))))
        = I₁ * (|Ω| * |Ω|) * (Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) *
            Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))) := by ring
      _ = I₁ * (Ω * Ω) * (((I₃ - I₂) / I₁) *
            Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) := by rw [hΩsq, hsq]
      _ = -(I₃ - I₂) * Ω * (-Ω * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) := by
            field_simp
  have hRel3 : I₃ * μ * A₃ = -(I₂ - I₁) * Ω * A₁ := by
    simp only [μ, intermediateAxisRate, A₁, A₃]
    have hsq : Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) *
        Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) =
        ((I₂ - I₁) / I₃) * Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) =
          ((I₂ - I₁) / I₃) ^ 2 * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) := by field_simp
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc I₃ * (|Ω| * Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃))) *
            (-Ω * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))))
        = -(I₃ * |Ω| * Ω) * (Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) *
            Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) := by ring
      _ = -(I₃ * |Ω| * Ω) * (((I₂ - I₁) / I₃) *
            Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))) := by rw [hsq]
      _ = -(I₂ - I₁) * Ω * (|Ω| * Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))) := by
            field_simp
  have hRel2 : (I₃ - I₁) * A₃ * A₁ = -I₂ * Ω * μ := by
    simp only [μ, intermediateAxisRate, A₁, A₃]
    have hsq : Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) *
        Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) =
        (I₂ / (I₃ - I₁)) * Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) := by
      rw [← Real.sqrt_mul (by positivity)]
      have hrew : (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) =
          (I₂ / (I₃ - I₁)) ^ 2 * ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃)) := by field_simp
      rw [hrew, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
    calc (I₃ - I₁) * (-Ω * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) *
            (|Ω| * Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))))
        = -((I₃ - I₁) * Ω * |Ω|) * (Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) *
            Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))) := by ring
      _ = -((I₃ - I₁) * Ω * |Ω|) * ((I₂ / (I₃ - I₁)) *
            Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃))) := by rw [hsq]
      _ = -I₂ * Ω * (|Ω| * Real.sqrt ((I₃ - I₂) * (I₂ - I₁) / (I₁ * I₃))) := by
            field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro t
    have h₁ : HasDerivAt (sepOmega1 I₁ I₂ I₃ Ω t₀)
        (A₁ * (-μ * Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹)) t := by
      change HasDerivAt (fun s => A₁ * (Real.cosh (μ * (s - t₀)))⁻¹) _ t
      exact (hasDerivAt_inv_cosh μ t₀ t).const_mul A₁
    have h₂ : HasDerivAt (sepOmega2 I₁ I₂ I₃ Ω t₀)
        (-Ω * (μ * ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2)) t := by
      change HasDerivAt (fun s => (-Ω) * Real.tanh (μ * (s - t₀))) _ t
      exact (hasDerivAt_tanh_aff μ t₀ t).const_mul (-Ω)
    have h₃ : HasDerivAt (sepOmega3 I₁ I₂ I₃ Ω t₀)
        (A₃ * (-μ * Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹)) t := by
      change HasDerivAt (fun s => A₃ * (Real.cosh (μ * (s - t₀)))⁻¹) _ t
      exact (hasDerivAt_inv_cosh μ t₀ t).const_mul A₃
    refine ⟨h₁.differentiableAt, h₂.differentiableAt, h₃.differentiableAt, ?_, ?_, ?_⟩
    · rw [h₁.deriv]
      simp only [sepOmega2, sepOmega3]
      change I₁ * (A₁ * (-μ * Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹)) =
        (I₂ - I₃) * (-Ω * Real.tanh (μ * (t - t₀))) *
          (A₃ * (Real.cosh (μ * (t - t₀)))⁻¹)
      have htmp : I₁ * (A₁ * (-μ * Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹)) =
          -(I₁ * μ * A₁) * (Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹) := by ring
      rw [htmp, hRel1]
      ring
    · rw [h₂.deriv]
      simp only [sepOmega1, sepOmega3]
      change I₂ * (-Ω * (μ * ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2)) =
        (I₃ - I₁) * (A₃ * (Real.cosh (μ * (t - t₀)))⁻¹) *
          (A₁ * (Real.cosh (μ * (t - t₀)))⁻¹)
      have htmp : (I₃ - I₁) * (A₃ * (Real.cosh (μ * (t - t₀)))⁻¹) *
            (A₁ * (Real.cosh (μ * (t - t₀)))⁻¹) =
          ((I₃ - I₁) * A₃ * A₁) * ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2 := by ring
      rw [htmp, hRel2]
      ring
    · rw [h₃.deriv]
      simp only [sepOmega1, sepOmega2]
      change I₃ * (A₃ * (-μ * Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹)) =
        (I₁ - I₂) * (A₁ * (Real.cosh (μ * (t - t₀)))⁻¹) *
          (-Ω * Real.tanh (μ * (t - t₀)))
      have htmp : I₃ * (A₃ * (-μ * Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹)) =
          -(I₃ * μ * A₃) * (Real.tanh (μ * (t - t₀)) * (Real.cosh (μ * (t - t₀)))⁻¹) := by ring
      rw [htmp, hRel3]
      ring
  · intro t
    simp only [sepOmega1, sepOmega3, mul_pow, sq_abs, neg_sq,
      Real.sq_sqrt (by positivity : 0 ≤ I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))),
      Real.sq_sqrt (by positivity : 0 ≤ I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))]
    field_simp
  · intro t
    unfold rigidBodyEnergy
    simp only [sepOmega1, sepOmega2, sepOmega3, mul_pow, sq_abs, neg_sq,
      Real.sq_sqrt (by positivity : 0 ≤ I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))),
      Real.sq_sqrt (by positivity : 0 ≤ I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))]
    have hsech : ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2 + Real.tanh (μ * (t - t₀)) ^ 2 = 1 := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hne : Real.cosh (μ * (t - t₀)) ≠ 0 := ne_of_gt (Real.cosh_pos _)
      have hpyth := Real.cosh_sq_sub_sinh_sq (μ * (t - t₀))
      field_simp
      linarith
    have hcoeff : I₁ * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) +
        I₃ * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) = I₂ := by
      field_simp
      ring
    have hsum : I₁ * (Ω ^ 2 * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) *
          ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2) +
        I₂ * (Ω ^ 2 * Real.tanh (μ * (t - t₀)) ^ 2) +
        I₃ * (Ω ^ 2 * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) *
          ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2) =
        Ω ^ 2 * ((I₁ * (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁))) +
          I₃ * (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))) * ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2 +
          I₂ * Real.tanh (μ * (t - t₀)) ^ 2) := by ring
    change 2 * ((1 / 2 : ℝ) * _) = I₂ * Ω ^ 2
    rw [hsum, hcoeff]
    calc 2 * ((1 / 2 : ℝ) * (Ω ^ 2 * (I₂ * ((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2 +
            I₂ * Real.tanh (μ * (t - t₀)) ^ 2)))
        = I₂ * Ω ^ 2 * (((Real.cosh (μ * (t - t₀)))⁻¹) ^ 2 + Real.tanh (μ * (t - t₀)) ^ 2) := by ring
      _ = I₂ * Ω ^ 2 := by rw [hsech, mul_one]
  · simp [sepOmega2]

/-- **Nonlinear Lyapunov Instability of the Intermediate Principal Axis (Arnold 1966, §7):**
Assume `0 < I₁ < I₂ < I₃` and `Ω ≠ 0`. Steady rotation `(0, Ω, 0)` about the intermediate
principal axis (`I₂`) is **nonlinearly Lyapunov unstable**: for `ε = |Ω| > 0` and every
`δ > 0`, there is a global solution `(ω₁, ω₂, ω₃)` of Euler's rigid-body equations starting
within `δ` of `(0, Ω, 0)` at `t = 0` that reaches `ω₂(t) = 0` (hence `|ω₂(t) - Ω| = |Ω| ≥ ε`)
at an explicit positive time `t > 0`. -/
theorem arnold_instability_intermediate_axis {I₁ I₂ I₃ Ω : ℝ}
    (hI₁ : 0 < I₁) (h₁₂ : I₁ < I₂) (h₂₃ : I₂ < I₃) (hΩ : Ω ≠ 0) :
    ∃ ε > 0, ∀ δ > 0, ∃ ω₁ ω₂ ω₃ : ℝ → ℝ,
      (∀ t, RigidBodyAt I₁ I₂ I₃ ω₁ ω₂ ω₃ t) ∧
      |ω₁ 0| < δ ∧ |ω₂ 0 - Ω| < δ ∧ |ω₃ 0| < δ ∧
      ∃ t > 0, |ω₂ t - Ω| ≥ ε := by
  have hI₂ : 0 < I₂ := lt_trans hI₁ h₁₂
  have hI₃ : 0 < I₃ := lt_trans hI₂ h₂₃
  have hI₂₁ : 0 < I₂ - I₁ := sub_pos.mpr h₁₂
  have hI₃₂ : 0 < I₃ - I₂ := sub_pos.mpr h₂₃
  have hI₃₁ : 0 < I₃ - I₁ := sub_pos.mpr (lt_trans h₁₂ h₂₃)
  have hΩpos : 0 < |Ω| := abs_pos.mpr hΩ
  set μ := intermediateAxisRate I₁ I₂ I₃ Ω
  have hμ : 0 < μ := mul_pos hΩpos (Real.sqrt_pos.mpr (by positivity))
  refine ⟨|Ω|, hΩpos, ?_⟩
  intro δ hδ
  set A₁ := |Ω| * Real.sqrt (I₂ * (I₃ - I₂) / (I₁ * (I₃ - I₁)))
  set A₃ := |Ω| * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁)))
  set M : ℝ := max (2 * A₁) (max (2 * A₃) (2 * |Ω|))
  have hM : 0 < M := lt_of_lt_of_le (by positivity : 0 < 2 * |Ω|)
    (le_trans (le_max_right _ _) (le_max_right _ _))
  -- Choose `X > 0` large enough that `e^X > M / δ`, and set flip time `t₀ = X / μ > 0`.
  set X : ℝ := max 1 (Real.log (M / δ) + 1)
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hExp : M / δ < Real.exp X := by
    have hlt : Real.log (M / δ) < X :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    calc M / δ = Real.exp (Real.log (M / δ)) := (Real.exp_log (by positivity)).symm
      _ < Real.exp X := Real.exp_lt_exp.mpr hlt
  set t₀ : ℝ := X / μ
  have ht₀ : 0 < t₀ := div_pos hX hμ
  have hμt₀ : μ * t₀ = X := mul_div_cancel₀ X (ne_of_gt hμ)
  -- Elementary hyperbolic bounds: `(cosh X)⁻¹ ≤ 2 e^{-X}` and `1 - tanh X ≤ 2 e^{-X}`.
  have hcosh_lb : Real.exp X / 2 < Real.cosh X := by
    rw [Real.cosh_eq]
    have hexp_neg : 0 < Real.exp (-X) := Real.exp_pos (-X)
    linarith
  have hsech_ub : (Real.cosh X)⁻¹ < 2 / Real.exp X := by
    have h1 : (Real.cosh X)⁻¹ < (Real.exp X / 2)⁻¹ :=
      inv_strictAnti₀ (by positivity) hcosh_lb
    simpa [inv_div] using h1
  have htanh_ub : 1 - Real.tanh X < 2 / Real.exp X := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcosh_pos : 0 < Real.cosh X := Real.cosh_pos X
    have hnum : Real.cosh X - Real.sinh X = Real.exp (-X) := by
      rw [Real.cosh_eq, Real.sinh_eq]
      ring
    have hrew : 1 - Real.sinh X / Real.cosh X = Real.exp (-X) / Real.cosh X := by
      rw [one_sub_div (ne_of_gt hcosh_pos), hnum]
    rw [hrew]
    have hexp_le : Real.exp (-X) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc Real.exp (-X) / Real.cosh X ≤ 1 / Real.cosh X :=
          div_le_div_of_nonneg_right hexp_le (le_of_lt hcosh_pos)
      _ = (Real.cosh X)⁻¹ := one_div _
      _ < 2 / Real.exp X := hsech_ub
  obtain ⟨hsol, _, _, hzero⟩ :=
    intermediate_axis_heteroclinic_solution (Ω := Ω) hI₁ h₁₂ h₂₃ t₀
  refine ⟨sepOmega1 I₁ I₂ I₃ Ω t₀, sepOmega2 I₁ I₂ I₃ Ω t₀, sepOmega3 I₁ I₂ I₃ Ω t₀,
    hsol, ?_, ?_, ?_, t₀, ht₀, ?_⟩
  · -- `|ω₁ 0| < δ`
    have harg : μ * (0 - t₀) = -X := by rw [zero_sub, mul_neg, hμt₀]
    change |A₁ * (Real.cosh (μ * (0 - t₀)))⁻¹| < δ
    rw [harg, Real.cosh_neg, abs_mul, abs_of_pos (by positivity : 0 < A₁),
        abs_of_pos (inv_pos.mpr (Real.cosh_pos X))]
    have hA1 : 2 * A₁ ≤ M := le_max_left _ _
    calc A₁ * (Real.cosh X)⁻¹ < A₁ * (2 / Real.exp X) :=
          mul_lt_mul_of_pos_left hsech_ub (by positivity)
      _ = (2 * A₁) / Real.exp X := by ring
      _ ≤ M / Real.exp X := div_le_div_of_nonneg_right hA1 (le_of_lt (Real.exp_pos X))
      _ < δ := by
          rw [div_lt_iff₀ (Real.exp_pos X)]
          have := (div_lt_iff₀ hδ).mp hExp
          linarith
  · -- `|ω₂ 0 - Ω| < δ`
    have harg : μ * (0 - t₀) = -X := by rw [zero_sub, mul_neg, hμt₀]
    change |-Ω * Real.tanh (μ * (0 - t₀)) - Ω| < δ
    rw [harg, Real.tanh_neg]
    have hfac : -Ω * -Real.tanh X - Ω = -Ω * (1 - Real.tanh X) := by ring
    rw [hfac, abs_mul, abs_neg]
    have h1sub_pos : 0 < 1 - Real.tanh X := by
      rw [Real.tanh_eq_sinh_div_cosh]
      have hcosh_pos : 0 < Real.cosh X := Real.cosh_pos X
      rw [one_sub_div (ne_of_gt hcosh_pos)]
      have hnum : Real.cosh X - Real.sinh X = Real.exp (-X) := by
        rw [Real.cosh_eq, Real.sinh_eq]; ring
      rw [hnum]
      exact div_pos (Real.exp_pos _) hcosh_pos
    rw [abs_of_pos h1sub_pos]
    have hΩM : 2 * |Ω| ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
    calc |Ω| * (1 - Real.tanh X) < |Ω| * (2 / Real.exp X) :=
          mul_lt_mul_of_pos_left htanh_ub hΩpos
      _ = (2 * |Ω|) / Real.exp X := by ring
      _ ≤ M / Real.exp X := div_le_div_of_nonneg_right hΩM (le_of_lt (Real.exp_pos X))
      _ < δ := by
          rw [div_lt_iff₀ (Real.exp_pos X)]
          have := (div_lt_iff₀ hδ).mp hExp
          linarith
  · -- `|ω₃ 0| < δ`
    have harg : μ * (0 - t₀) = -X := by rw [zero_sub, mul_neg, hμt₀]
    change |-Ω * Real.sqrt (I₂ * (I₂ - I₁) / (I₃ * (I₃ - I₁))) *
      (Real.cosh (μ * (0 - t₀)))⁻¹| < δ
    rw [harg, Real.cosh_neg, abs_mul, abs_mul, abs_neg,
        abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
        abs_of_pos (inv_pos.mpr (Real.cosh_pos X))]
    have hA3 : 2 * A₃ ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
    change A₃ * (Real.cosh X)⁻¹ < δ
    calc A₃ * (Real.cosh X)⁻¹ < A₃ * (2 / Real.exp X) :=
          mul_lt_mul_of_pos_left hsech_ub (by positivity)
      _ = (2 * A₃) / Real.exp X := by ring
      _ ≤ M / Real.exp X := div_le_div_of_nonneg_right hA3 (le_of_lt (Real.exp_pos X))
      _ < δ := by
          rw [div_lt_iff₀ (Real.exp_pos X)]
          have := (div_lt_iff₀ hδ).mp hExp
          linarith
  · -- `|ω₂ t₀ - Ω| = |Ω| ≥ |Ω|`
    rw [hzero, zero_sub, abs_neg]

end SovietLean.Arnold1966
