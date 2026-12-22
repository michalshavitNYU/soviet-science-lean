module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# A. D. Alexandrov (1951), *A Theorem on Triangles in a Metric Space and Some of Its Applications*

Entry: `entries/geometry/1951-alexandrov-theorem-triangles/`.

Original Russian paper: A. D. Alexandrov,
*"Теорема о треугольниках в метрическом пространстве и некоторые ее приложения"*
("A theorem on triangles in a metric space and some of its applications"),
*Trudy Matematicheskogo Instituta imeni V. A. Steklova* (Trudy MIAN) **38** (1951), 5–23.

This landmark 1951 paper founded modern **metric comparison geometry** (Alexandrov spaces of
curvature bounded above, later termed $\mathrm{CAT}(\kappa)$ spaces by Gromov). Alexandrov
showed how curvature bounds on a general metric space—requiring no smooth manifold structure or
Riemannian metric—can be characterized purely through distance and angle comparisons between
geodesic triangles and model triangles in constant-curvature surfaces (here the Euclidean plane
$\mathbb{R}^2$ for curvature $\le 0$, i.e., $\mathrm{CAT}(0)$ spaces).

## Main results formalized

1. **Euclidean comparison triangles and comparison angles (§§1–2):**
   * `compCos`, `compAngle`: Euclidean comparison cosine and comparison angle via the Law of Cosines.
   * `compCos_mem_Icc`, `cos_compAngle`, `compAngle_mem_Icc`: well-posedness on metric triples.
   * `exists_euclidean_comparison_triangle`: every metric triple `(x, y, z)` in any metric space
     admits an isometric comparison triangle `(x', y', z')` in `ℝ²` (`EuclideanSpace ℝ (Fin 2)`).
   * `compAngle_le_iff_opp_le`: monotonicity of the Euclidean comparison angle in the opposite side.
   * `euclidean_triangle_angle_sum`: the three comparison angles of any positive-sided triangle
     sum to `π`.
2. **Geodesic segments and Alexandrov's CAT(0) comparison condition (§§2–4):**
   * `IsGeodesicSeg`, `IsGeodesicSpace`, `SatisfiesCAT0Ineq`, `IsCAT0Space`.
   * `innerProductSpace_stewart_eq`: exact Euclidean Stewart / comparison identity in any real
     inner product space.
   * `cat0_ineq_iff_comparison_dist`: exact equivalence between Alexandrov's geometric triangle
     comparison `dist x p ≤ dist x' p'` in `ℝ²` and the algebraic CN inequality
     `dist x p ^ 2 ≤ (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2`.
   * `innerProductSpace_isCAT0`: every real inner product space (including Euclidean and Hilbert
     spaces) is a `CAT(0)` space.
3. **Core theorems of Alexandrov's comparison geometry (§§3–5):**
   * `cat0_unique_geodesic`, `cat0_unique_midpoint`: uniqueness of geodesic segments and metric
     midpoints.
   * `cat0_angle_monotone_iff_ineq`: equivalence between comparison-angle monotonicity and the
     CAT(0) distance inequality along a geodesic segment.
   * `cat0_angle_monotone`: Alexandrov's two-variable angle monotonicity theorem along geodesic rays
     from a common vertex.
   * `alexandrovAngle`, `alexandrovAngle_tendsto`, `alexandrovAngle_le_compAngle`,
     `cat0_triangle_angle_sum_le_pi`: existence of the Alexandrov angle as a true two-variable
     limit as `(s, t) → (0⁺, 0⁺)`, upper bound by the comparison angle, and the geodesic triangle
     angle-sum defect `≤ π`.
   * `cat0_radial_contraction`, `cat0_dist_convex_point`, `cat0_dist_convex`,
     `cat0_dist_convexOn`: Alexandrov's convexity theorem for the distance function along one or
     two geodesics.
   * `cat0_quadruple_ineq`, `cat0_quadrilateral_diagonals_le_sides`: Reshetnyak's four-point
     quadruple inequality and diagonal-sum bound for quadrilaterals.
   * `cat0_closedBall_geodesicallyConvex`: closed metric balls are geodesically convex.
   * `cat0_exists_unique_projection`, `cat0_projection_obtuse_angle`,
     `cat0_projection_compAngle_ge_pi_div_two`, `cat0_projection_nonexpansive`: existence and
     uniqueness of metric projection onto closed nonempty geodesically convex sets in complete
     `CAT(0)` spaces, Alexandrov's obtuse angle criterion (`≥ π/2`), and 1-Lipschitzness
     (non-expansiveness) of the projection.
   * `cat0_exists_unique_circumcenter`, `cat0_isometry_fixed_point_of_bounded_orbit`: unique
     circumcenter of bounded nonempty sets and the Bruhat–Tits fixed point theorem for isometries
     with a bounded orbit.
-/

@[expose] public section

namespace SovietLean.Alexandrov1951

noncomputable section

open Set Filter Topology

/-! ### Section 1: Euclidean Comparison Triangles and Comparison Angles -/

/-- The cosine of the Euclidean comparison angle opposite side `a` in a triangle with side lengths
`a, b, c`, given by the Law of Cosines `(b² + c² - a²) / (2 b c)`. -/
def compCos (a b c : ℝ) : ℝ :=
  (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c)

/-- The Euclidean comparison angle `γ̄(a; b, c) ∈ [0, π]` at the vertex between sides `b` and `c`,
opposite side `a`. -/
def compAngle (a b c : ℝ) : ℝ :=
  Real.arccos (compCos a b c)

theorem compCos_comm_sides (a b c : ℝ) : compCos a b c = compCos a c b := by
  unfold compCos
  ring

theorem compAngle_comm_sides (a b c : ℝ) : compAngle a b c = compAngle a c b := by
  unfold compAngle
  rw [compCos_comm_sides]

/-- Whenever `a, b, c` satisfy the triangle inequalities with `a ≥ 0` and `b, c > 0`, the comparison
cosine lies in `[-1, 1]`. -/
theorem compCos_mem_Icc {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbac : b ≤ a + c) (hcab : c ≤ a + b) :
    -1 ≤ compCos a b c ∧ compCos a b c ≤ 1 := by
  unfold compCos
  have hden : 0 < 2 * b * c := by positivity
  constructor
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith

/-- For valid metric triangle side lengths with `b, c > 0`, `cos (compAngle a b c) = compCos a b c`
(the Euclidean Law of Cosines). -/
theorem cos_compAngle {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbac : b ≤ a + c) (hcab : c ≤ a + b) :
    Real.cos (compAngle a b c) = compCos a b c := by
  have h := compCos_mem_Icc ha hb hc habc hbac hcab
  exact Real.cos_arccos h.1 h.2

/-- Every comparison angle lies in `[0, π]`. -/
theorem compAngle_mem_Icc (a b c : ℝ) :
    0 ≤ compAngle a b c ∧ compAngle a b c ≤ Real.pi :=
  ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩

/-- Monotonicity of the Euclidean comparison angle in the opposite side: for fixed adjacent sides
`b, c > 0`, `compAngle a₁ b c ≤ compAngle a₂ b c ↔ a₁ ≤ a₂`. -/
theorem compAngle_le_iff_opp_le {a₁ a₂ b c : ℝ}
    (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb : 0 < b) (hc : 0 < c)
    (h1abc : a₁ ≤ b + c) (h1bac : b ≤ a₁ + c) (h1cab : c ≤ a₁ + b)
    (h2abc : a₂ ≤ b + c) (h2bac : b ≤ a₂ + c) (h2cab : c ≤ a₂ + b) :
    compAngle a₁ b c ≤ compAngle a₂ b c ↔ a₁ ≤ a₂ := by
  have hden : 0 < 2 * b * c := by positivity
  constructor
  · intro hle
    have hcos : Real.cos (compAngle a₂ b c) ≤ Real.cos (compAngle a₁ b c) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _) hle
    rw [cos_compAngle ha₁ hb hc h1abc h1bac h1cab,
      cos_compAngle ha₂ hb hc h2abc h2bac h2cab] at hcos
    unfold compCos at hcos
    rw [div_le_div_iff_of_pos_right hden] at hcos
    nlinarith
  · intro hle
    unfold compAngle
    apply Real.arccos_le_arccos
    unfold compCos
    rw [div_le_div_iff_of_pos_right hden]
    nlinarith

private def pt2 (u v : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![u, v]

private lemma pt2_apply_zero (u v : ℝ) : pt2 u v 0 = u := rfl
private lemma pt2_apply_one (u v : ℝ) : pt2 u v 1 = v := rfl

private lemma dist_pt2 (u₁ v₁ u₂ v₂ : ℝ) :
    dist (pt2 u₁ v₁) (pt2 u₂ v₂) = Real.sqrt ((u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [pt2_apply_zero, pt2_apply_one, Real.dist_eq]

/-- **Existence of Euclidean comparison triangles (Alexandrov 1951, §1):**
For any three points `x, y, z` in an arbitrary metric space `(X, d)`, there exist points
`x', y', z'` in the Euclidean plane `ℝ²` (`EuclideanSpace ℝ (Fin 2)`) having the exact same
pairwise distances. -/
theorem exists_euclidean_comparison_triangle {X : Type*} [MetricSpace X] (x y z : X) :
    ∃ x' y' z' : EuclideanSpace ℝ (Fin 2),
      dist x' y' = dist x y ∧ dist y' z' = dist y z ∧ dist z' x' = dist z x := by
  set c := dist x y
  set a := dist y z
  set b := dist z x
  have hc0 : 0 ≤ c := dist_nonneg
  have ha0 : 0 ≤ a := dist_nonneg
  have hb0 : 0 ≤ b := dist_nonneg
  by_cases hc : c = 0
  · have hxy : x = y := dist_eq_zero.mp hc
    have hab : a = b := by simp [a, b, hxy, dist_comm]
    refine ⟨pt2 0 0, pt2 0 0, pt2 b 0, ?_, ?_, ?_⟩
    · simp [hc]
    · rw [dist_pt2]
      simp [hab, Real.sqrt_sq hb0]
    · rw [dist_pt2]
      simp [Real.sqrt_sq hb0]
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    have habc : a ≤ b + c := by
      linarith [dist_triangle y x z, dist_comm y x, dist_comm x z]
    have hbac : b ≤ a + c := by
      linarith [dist_triangle z y x, dist_comm z y, dist_comm y x]
    have hcab : c ≤ a + b := by
      linarith [dist_triangle x z y, dist_comm x z, dist_comm z y]
    set u := (b ^ 2 + c ^ 2 - a ^ 2) / (2 * c)
    have hrad : 0 ≤ b ^ 2 - u ^ 2 := by
      have hden : 0 < 4 * c ^ 2 := by positivity
      have hnum : 0 ≤ 4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 := by
        have hfact :
            4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2 =
              (b + c + a) * (b + c - a) * (a + c - b) * (a + b - c) := by ring
        rw [hfact]
        have h1 : 0 ≤ b + c + a := by linarith
        have h2 : 0 ≤ b + c - a := by linarith
        have h3 : 0 ≤ a + c - b := by linarith
        have h4 : 0 ≤ a + b - c := by linarith
        positivity
      have heq : b ^ 2 - u ^ 2 = (4 * b ^ 2 * c ^ 2 - (b ^ 2 + c ^ 2 - a ^ 2) ^ 2) / (4 * c ^ 2) := by
        dsimp only [u]
        field_simp
        ring
      rw [heq]
      exact div_nonneg hnum hden.le
    set v := Real.sqrt (b ^ 2 - u ^ 2)
    have hv2 : v ^ 2 = b ^ 2 - u ^ 2 := Real.sq_sqrt hrad
    refine ⟨pt2 0 0, pt2 c 0, pt2 u v, ?_, ?_, ?_⟩
    · rw [dist_pt2]
      have h1 : (0 - c) ^ 2 + (0 - 0) ^ 2 = c ^ 2 := by ring
      rw [h1, Real.sqrt_sq hc0]
    · rw [dist_pt2]
      have h2 : (c - u) ^ 2 + (0 - v) ^ 2 = a ^ 2 := by
        have hcu : 2 * c * u = b ^ 2 + c ^ 2 - a ^ 2 := by
          dsimp only [u]
          field_simp
        nlinarith [hv2, hcu]
      rw [h2, Real.sqrt_sq ha0]
    · rw [dist_pt2]
      have h3 : (u - 0) ^ 2 + (v - 0) ^ 2 = b ^ 2 := by nlinarith [hv2]
      rw [h3, Real.sqrt_sq hb0]

/-- **Angle sum of a Euclidean comparison triangle:**
For any positive side lengths `a, b, c > 0` satisfying the triangle inequalities, the three
Euclidean comparison angles sum to `π`. -/
theorem euclidean_triangle_angle_sum {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (habc : a ≤ b + c) (hbac : b ≤ a + c) (hcab : c ≤ a + b) :
    compAngle a b c + compAngle b c a + compAngle c a b = Real.pi := by
  set α := compAngle a b c
  set β := compAngle b c a
  set γ := compAngle c a b
  have hα_mem : α ∈ Icc 0 Real.pi := compAngle_mem_Icc a b c
  have hβ_mem : β ∈ Icc 0 Real.pi := compAngle_mem_Icc b c a
  have hγ_mem : γ ∈ Icc 0 Real.pi := compAngle_mem_Icc c a b
  have hcosα : Real.cos α = compCos a b c :=
    cos_compAngle ha.le hb hc habc hbac hcab
  have hcosβ : Real.cos β = compCos b c a :=
    cos_compAngle hb.le hc ha (by linarith) (by linarith) (by linarith)
  have hcosγ : Real.cos γ = compCos c a b :=
    cos_compAngle hc.le ha hb (by linarith) (by linarith) (by linarith)
  -- First show `α + β ≤ π` via `cos α + cos β ≥ 0`
  have hcos_sum_nonneg : 0 ≤ Real.cos α + Real.cos β := by
    rw [hcosα, hcosβ]
    unfold compCos
    have hden : 0 < 2 * a * b * c := by positivity
    have hEq :
        (b ^ 2 + c ^ 2 - a ^ 2) / (2 * b * c) + (c ^ 2 + a ^ 2 - b ^ 2) / (2 * c * a) =
          (a + b) * (c + b - a) * (c + a - b) / (2 * a * b * c) := by
      field_simp
      ring
    rw [hEq]
    have h1 : 0 ≤ a + b := by linarith
    have h2 : 0 ≤ c + b - a := by linarith
    have h3 : 0 ≤ c + a - b := by linarith
    exact div_nonneg (by positivity) hden.le
  have hαβ_le : α + β ≤ Real.pi := by
    have hcos_le : Real.cos (Real.pi - β) ≤ Real.cos α := by
      rw [Real.cos_pi_sub]
      linarith
    have hsub_mem : Real.pi - β ∈ Icc 0 Real.pi := ⟨by linarith [hβ_mem.2], by linarith [hβ_mem.1]⟩
    by_contra hgt
    push Not at hgt
    have hlt : Real.pi - β < α := by linarith
    have hstrict := Real.strictAntiOn_cos hsub_mem hα_mem hlt
    linarith
  -- Compute `sin α * sin β` using Heron's factor `H = (a+b+c)(b+c-a)(c+a-b)(a+b-c) ≥ 0`
  set H := (a + b + c) * (b + c - a) * (c + a - b) * (a + b - c)
  have hH_nonneg : 0 ≤ H := by
    have h1 : 0 ≤ a + b + c := by linarith
    have h2 : 0 ≤ b + c - a := by linarith
    have h3 : 0 ≤ c + a - b := by linarith
    have h4 : 0 ≤ a + b - c := by linarith
    dsimp only [H]
    positivity
  have hsinα : Real.sin α = Real.sqrt H / (2 * b * c) := by
    change Real.sin (Real.arccos (compCos a b c)) = _
    rw [Real.sin_arccos]
    have hrad : 1 - compCos a b c ^ 2 = H / (2 * b * c) ^ 2 := by
      unfold compCos
      dsimp only [H]
      field_simp
      ring
    rw [hrad, Real.sqrt_div hH_nonneg, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * b * c)]
  have hsinβ : Real.sin β = Real.sqrt H / (2 * c * a) := by
    change Real.sin (Real.arccos (compCos b c a)) = _
    rw [Real.sin_arccos]
    have hrad : 1 - compCos b c a ^ 2 = H / (2 * c * a) ^ 2 := by
      unfold compCos
      dsimp only [H]
      field_simp
      ring
    rw [hrad, Real.sqrt_div hH_nonneg, Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * c * a)]
  -- Show `cos (α + β) = cos (π - γ)`
  have hcos_eq : Real.cos (α + β) = Real.cos (Real.pi - γ) := by
    rw [Real.cos_add, Real.cos_pi_sub, hcosα, hcosβ, hcosγ, hsinα, hsinβ]
    have hsqH : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH_nonneg
    have hsin_prod :
        Real.sqrt H / (2 * b * c) * (Real.sqrt H / (2 * c * a)) =
          H / (4 * a * b * c ^ 2) := by
      calc
        Real.sqrt H / (2 * b * c) * (Real.sqrt H / (2 * c * a))
            = (Real.sqrt H * Real.sqrt H) / ((2 * b * c) * (2 * c * a)) := by ring
        _ = H / (4 * a * b * c ^ 2) := by rw [hsqH]; ring
    rw [hsin_prod]
    unfold compCos
    dsimp only [H]
    field_simp
    ring
  have hαβ_mem : α + β ∈ Icc 0 Real.pi := ⟨by linarith [hα_mem.1, hβ_mem.1], hαβ_le⟩
  have hπγ_mem : Real.pi - γ ∈ Icc 0 Real.pi := ⟨by linarith [hγ_mem.2], by linarith [hγ_mem.1]⟩
  have hsum : α + β = Real.pi - γ := Real.injOn_cos hαβ_mem hπγ_mem hcos_eq
  linarith

/-! ### Section 2: Geodesics, Midpoints, and Alexandrov's CAT(0) Condition -/

/-- A constant-speed geodesic segment from `x` to `y` parameterized on `[0, 1]`. -/
def IsGeodesicSeg {X : Type*} [MetricSpace X] (x y : X) (γ : ℝ → X) : Prop :=
  γ 0 = x ∧ γ 1 = y ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) = |s - t| * dist x y

lemma IsGeodesicSeg.dist_left {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSeg x y γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) = t * dist x y := by
  have h := hγ.2.2 0 ⟨le_rfl, zero_le_one⟩ t ht
  rw [hγ.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
  exact h

lemma IsGeodesicSeg.dist_right {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSeg x y γ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ t) y = (1 - t) * dist x y := by
  have h := hγ.2.2 t ht 1 ⟨zero_le_one, le_rfl⟩
  rw [hγ.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  exact h

lemma IsGeodesicSeg.symm {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSeg x y γ) :
    IsGeodesicSeg y x (fun t => γ (1 - t)) := by
  refine ⟨by simp [hγ.2.1], by simp [hγ.1], fun s hs t ht => ?_⟩
  have hs' : 1 - s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  rw [hγ.2.2 (1 - s) hs' (1 - t) ht', dist_comm]
  have habs : |(1 - s) - (1 - t)| = |s - t| := by
    rw [show (1 - s) - (1 - t) = -(s - t) by ring, abs_neg]
  rw [habs]

lemma IsGeodesicSeg.subsegment {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSeg x y γ) {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hab : a ≤ b) :
    IsGeodesicSeg (γ a) (γ b) (fun u => γ (a + u * (b - a))) := by
  refine ⟨by simp, by simp, fun s hs t ht => ?_⟩
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hs' : a + s * (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ha.1, hs.1], by nlinarith [hb.2, hs.2]⟩
  have ht' : a + t * (b - a) ∈ Icc (0 : ℝ) 1 :=
    ⟨by nlinarith [ha.1, ht.1], by nlinarith [hb.2, ht.2]⟩
  rw [hγ.2.2 _ hs' _ ht', hγ.2.2 a ha b hb]
  have h1 : |(a + s * (b - a)) - (a + t * (b - a))| = |s - t| * (b - a) := by
    rw [show (a + s * (b - a)) - (a + t * (b - a)) = (s - t) * (b - a) by ring,
      abs_mul, abs_of_nonneg hba]
  have h2 : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg hba]
  rw [h1, h2]
  ring

lemma IsGeodesicSeg.restrict_zero {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSeg x y γ) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    IsGeodesicSeg x (γ b) (fun u => γ (u * b)) := by
  have h := hγ.subsegment ⟨le_rfl, zero_le_one⟩ hb hb.1
  simpa [hγ.1] using h

/-- A metric midpoint `m` of `x` and `y`. -/
def IsMidpoint {X : Type*} [MetricSpace X] (x y m : X) : Prop :=
  dist x m = dist x y / 2 ∧ dist m y = dist x y / 2

lemma IsGeodesicSeg.midpoint {X : Type*} [MetricSpace X] {x y : X} {γ : ℝ → X}
    (hγ : IsGeodesicSeg x y γ) :
    IsMidpoint x y (γ (1 / 2)) := by
  have hhalf : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  constructor
  · rw [hγ.dist_left hhalf]; ring
  · rw [hγ.dist_right hhalf]; ring

/-- A metric space is a **geodesic space** if every pair of points is joined by a constant-speed
geodesic segment. -/
def IsGeodesicSpace (X : Type*) [MetricSpace X] : Prop :=
  ∀ x y : X, ∃ γ : ℝ → X, IsGeodesicSeg x y γ

/-- **Alexandrov's CAT(0) / CN comparison inequality:**
Along every geodesic segment `γ` from `y` to `z`, for every point `x` and parameter `t ∈ [0, 1]`,
`d(x, γ(t))² ≤ (1 - t) d(x, y)² + t d(x, z)² - t (1 - t) d(y, z)²`. -/
def SatisfiesCAT0Ineq (X : Type*) [MetricSpace X] : Prop :=
  ∀ (x y z : X) (γ : ℝ → X), IsGeodesicSeg y z γ → ∀ t ∈ Icc (0 : ℝ) 1,
    dist x (γ t) ^ 2 ≤
      (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2

/-- A **CAT(0) space** (Alexandrov space of non-positive curvature) is a geodesic metric space
satisfying Alexandrov's Euclidean triangle comparison inequality. -/
def IsCAT0Space (X : Type*) [MetricSpace X] : Prop :=
  IsGeodesicSpace X ∧ SatisfiesCAT0Ineq X

/-- **Exact Euclidean Stewart / Comparison Identity:**
In any real inner product space, the squared distance from `x` to the affine interpolation point
`p = (1 - t) • y + t • z` satisfies Alexandrov's comparison formula with exact equality. -/
theorem innerProductSpace_stewart_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y z : E) (t : ℝ) :
    dist x ((1 - t) • y + t • z) ^ 2 =
      (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2 := by
  simp only [dist_eq_norm]
  set u := x - y
  set v := x - z
  have hcomb : x - ((1 - t) • y + t • z) = (1 - t) • u + t • v := by
    dsimp only [u, v]
    module
  have hdiff : y - z = v - u := by
    dsimp only [u, v]
    abel
  rw [hcomb, hdiff, norm_add_sq_real ((1 - t) • u) (t • v), norm_sub_sq_real v u]
  have hnu : ‖(1 - t) • u‖ ^ 2 = (1 - t) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnv : ‖t • v‖ ^ 2 = t ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hinn : inner ℝ ((1 - t) • u) (t • v) = (1 - t) * t * inner ℝ u v := by
    rw [inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hcomm : inner ℝ v u = inner ℝ u v := real_inner_comm u v
  rw [hnu, hnv, hinn, hcomm]
  change (1 - t) ^ 2 * ‖u‖ ^ 2 + 2 * ((1 - t) * t * inner ℝ u v) + t ^ 2 * ‖v‖ ^ 2 =
    (1 - t) * ‖u‖ ^ 2 + t * ‖v‖ ^ 2 - t * (1 - t) * (‖v‖ ^ 2 - 2 * inner ℝ u v + ‖u‖ ^ 2)
  ring

/-- **Equivalence of Alexandrov's geometric triangle comparison and the algebraic CN inequality:**
If `(x', y', z')` is a Euclidean comparison triangle in `ℝ²` for `(x, y, z)` and
`p' = (1 - t) • y' + t • z'` is the corresponding comparison point on `[y', z']`, then
`dist x p ≤ dist x' p'` is algebraically equivalent to
`dist x p ^ 2 ≤ (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2`. -/
theorem cat0_ineq_iff_comparison_dist {X : Type*} [MetricSpace X]
    {x y z p : X} {x' y' z' : EuclideanSpace ℝ (Fin 2)}
    (hxy : dist x' y' = dist x y) (hyz : dist y' z' = dist y z) (hzx : dist z' x' = dist z x)
    (t : ℝ) :
    dist x p ≤ dist x' ((1 - t) • y' + t • z') ↔
      dist x p ^ 2 ≤
        (1 - t) * dist x y ^ 2 + t * dist x z ^ 2 - t * (1 - t) * dist y z ^ 2 := by
  have hstew := innerProductSpace_stewart_eq x' y' z' t
  rw [hxy, hyz, dist_comm x' z', hzx, dist_comm z x] at hstew
  rw [← hstew]
  constructor
  · intro h
    exact pow_le_pow_left₀ dist_nonneg h 2
  · intro h
    nlinarith [dist_nonneg (x := x) (y := p),
      dist_nonneg (x := x') (y := (1 - t) • y' + t • z')]

/-- In any real inner product space, the affine segment `t ↦ (1 - t) • x + t • y` is a
constant-speed geodesic segment. -/
theorem innerProductSpace_affine_isGeodesicSeg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x y : E) :
    IsGeodesicSeg x y (fun t => (1 - t) • x + t • y) := by
  refine ⟨by simp, by simp, fun s _ t _ => ?_⟩
  simp only [dist_eq_norm]
  have hsub : ((1 - s) • x + s • y) - ((1 - t) • x + t • y) = (t - s) • (x - y) := by module
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_sub_comm]

/-- **Every real inner product space (Euclidean or Hilbert space) is a CAT(0) space.** -/
theorem innerProductSpace_isCAT0 (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsCAT0Space E := by
  constructor
  · intro x y
    exact ⟨fun t => (1 - t) • x + t • y, innerProductSpace_affine_isGeodesicSeg x y⟩
  · intro x y z γ hγ t ht
    -- Every geodesic segment in a real inner product space equals the affine segment
    set p₀ := (1 - t) • y + t • z
    have hstew_p := innerProductSpace_stewart_eq (γ t) y z t
    rw [dist_comm (γ t) y, hγ.dist_left ht, hγ.dist_right ht] at hstew_p
    have hzero : dist (γ t) p₀ ^ 2 = 0 := by
      dsimp only [p₀]
      linarith [hstew_p]
    have hdist0 : dist (γ t) p₀ = 0 := by nlinarith [dist_nonneg (x := γ t) (y := p₀)]
    have heq : γ t = p₀ := dist_eq_zero.mp hdist0
    rw [heq]
    exact (innerProductSpace_stewart_eq x y z t).le

/-! ### Section 3: Core Theorems of Alexandrov's Comparison Geometry -/

/-- The midpoint Bruhat–Tits / CN inequality in a CAT(0) space. -/
theorem cat0_midpoint_ineq {X : Type*} [MetricSpace X] (hCAT : SatisfiesCAT0Ineq X)
    {x y z : X} {γ : ℝ → X} (hγ : IsGeodesicSeg y z γ) :
    dist x (γ (1 / 2)) ^ 2 ≤
      (1 / 2) * dist x y ^ 2 + (1 / 2) * dist x z ^ 2 - (1 / 4) * dist y z ^ 2 := by
  have h := hCAT x y z γ hγ (1 / 2) ⟨by norm_num, by norm_num⟩
  linarith

/-- **Uniqueness of geodesic segments in a CAT(0) space:**
Any two constant-speed geodesic segments joining `x` and `y` coincide identically on `[0, 1]`. -/
theorem cat0_unique_geodesic {X : Type*} [MetricSpace X] (hCAT : SatisfiesCAT0Ineq X)
    {x y : X} {γ₁ γ₂ : ℝ → X} (hγ₁ : IsGeodesicSeg x y γ₁) (hγ₂ : IsGeodesicSeg x y γ₂) :
    ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = γ₂ t := by
  intro t ht
  have h := hCAT (γ₁ t) x y γ₂ hγ₂ t ht
  rw [dist_comm (γ₁ t) x, hγ₁.dist_left ht, hγ₁.dist_right ht] at h
  have h0 : dist (γ₁ t) (γ₂ t) ^ 2 ≤ 0 := by nlinarith
  have hdist0 : dist (γ₁ t) (γ₂ t) = 0 := by nlinarith [dist_nonneg (x := γ₁ t) (y := γ₂ t)]
  exact dist_eq_zero.mp hdist0

/-- **Existence and uniqueness of metric midpoints in a CAT(0) space:**
Every pair of points `x, y` in a CAT(0) space has a unique metric midpoint `m`. -/
theorem cat0_unique_midpoint {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X) (x y : X) :
    ∃! m : X, IsMidpoint x y m := by
  obtain ⟨γ, hγ⟩ := hCAT.1 x y
  refine ⟨γ (1 / 2), hγ.midpoint, fun m hm => ?_⟩
  have h := cat0_midpoint_ineq hCAT.2 (x := m) hγ
  rw [dist_comm m x, hm.1, hm.2] at h
  have h0 : dist m (γ (1 / 2)) ^ 2 ≤ 0 := by nlinarith
  have hdist0 : dist m (γ (1 / 2)) = 0 := by nlinarith [dist_nonneg (x := m) (y := γ (1 / 2))]
  exact dist_eq_zero.mp hdist0

/-- **Algebraic equivalence of comparison-angle monotonicity and the CAT(0) distance inequality:**
Given a point `x ≠ p` and a geodesic segment `γ` from `p` to `y ≠ p`, for `t ∈ (0, 1]` the
comparison angle at `p` for `(p, x, γ t)` is at most the comparison angle for `(p, x, y)` if and
only if the CAT(0) comparison inequality holds at `γ t`. -/
theorem cat0_angle_monotone_iff_ineq {X : Type*} [MetricSpace X]
    {p x y : X} {γ : ℝ → X} (hγ : IsGeodesicSeg p y γ)
    (hpx : p ≠ x) (hpy : p ≠ y) {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    compAngle (dist x (γ t)) (dist p x) (dist p (γ t)) ≤
      compAngle (dist x y) (dist p x) (dist p y) ↔
      dist x (γ t) ^ 2 ≤
        (1 - t) * dist x p ^ 2 + t * dist x y ^ 2 - t * (1 - t) * dist p y ^ 2 := by
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
  have hpx_pos : 0 < dist p x := dist_pos.mpr hpx
  have hpy_pos : 0 < dist p y := dist_pos.mpr hpy
  have ht_pos : 0 < t := ht.1
  have hpt : dist p (γ t) = t * dist p y := hγ.dist_left ht_mem
  have hpt_pos : 0 < dist p (γ t) := by rw [hpt]; positivity
  have hcos₁ : Real.cos (compAngle (dist x (γ t)) (dist p x) (dist p (γ t))) =
      compCos (dist x (γ t)) (dist p x) (dist p (γ t)) :=
    cos_compAngle dist_nonneg hpx_pos hpt_pos
      (by linarith [dist_triangle x p (γ t), dist_comm x p])
      (by linarith [dist_triangle p (γ t) x, dist_comm (γ t) x])
      (by linarith [dist_triangle p x (γ t)])
  have hcos₂ : Real.cos (compAngle (dist x y) (dist p x) (dist p y)) =
      compCos (dist x y) (dist p x) (dist p y) :=
    cos_compAngle dist_nonneg hpx_pos hpy_pos
      (by linarith [dist_triangle x p y, dist_comm x p])
      (by linarith [dist_triangle p y x, dist_comm y x])
      (by linarith [dist_triangle p x y])
  have hden : 0 < 2 * dist p x * (t * dist p y) := by positivity
  have hiff_cos :
      compCos (dist x y) (dist p x) (dist p y) ≤
        compCos (dist x (γ t)) (dist p x) (dist p (γ t)) ↔
      dist x (γ t) ^ 2 ≤
        (1 - t) * dist x p ^ 2 + t * dist x y ^ 2 - t * (1 - t) * dist p y ^ 2 := by
    unfold compCos
    rw [hpt, dist_comm x p]
    have hmul :
        (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2) / (2 * dist p x * dist p y) =
          (t * (dist p x ^ 2 + dist p y ^ 2 - dist x y ^ 2)) /
            (2 * dist p x * (t * dist p y)) := by
      have htne : t ≠ 0 := ht.1.ne'
      field_simp
    rw [hmul, div_le_div_iff_of_pos_right hden]
    constructor <;> intro h <;> nlinarith
  rw [← hiff_cos]
  constructor
  · intro hle
    have h : Real.cos (compAngle (dist x y) (dist p x) (dist p y)) ≤
        Real.cos (compAngle (dist x (γ t)) (dist p x) (dist p (γ t))) :=
      Real.cos_le_cos_of_nonneg_of_le_pi (Real.arccos_nonneg _) (Real.arccos_le_pi _) hle
    rwa [hcos₁, hcos₂] at h
  · intro hcos
    exact Real.arccos_le_arccos hcos

/-- **Alexandrov's Angle Monotonicity Theorem (1951, §§2–3):**
In a CAT(0) space, along two geodesic segments `γ₁` (from `p` to `x`) and `γ₂` (from `p` to `y`),
the Euclidean comparison angle `γ̄(d(γ₁(s), γ₂(t)); d(p, γ₁(s)), d(p, γ₂(t)))` is nondecreasing
in both `s` and `t`. -/
theorem cat0_angle_monotone {X : Type*} [MetricSpace X] (hCAT : SatisfiesCAT0Ineq X)
    {p x y : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesicSeg p x γ₁) (hγ₂ : IsGeodesicSeg p y γ₂)
    (hpx : p ≠ x) (hpy : p ≠ y)
    {s₁ s₂ t₁ t₂ : ℝ} (hs₁ : 0 < s₁) (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ 1)
    (ht₁ : 0 < t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : t₂ ≤ 1) :
    compAngle (dist (γ₁ s₁) (γ₂ t₁)) (dist p (γ₁ s₁)) (dist p (γ₂ t₁)) ≤
      compAngle (dist (γ₁ s₂) (γ₂ t₂)) (dist p (γ₁ s₂)) (dist p (γ₂ t₂)) := by
  have hs₁_mem : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁.le, hs₁₂.trans hs₂⟩
  have hs₂_mem : s₂ ∈ Icc (0 : ℝ) 1 := ⟨(hs₁.trans_le hs₁₂).le, hs₂⟩
  have ht₁_mem : t₁ ∈ Icc (0 : ℝ) 1 := ⟨ht₁.le, ht₁₂.trans ht₂⟩
  have ht₂_mem : t₂ ∈ Icc (0 : ℝ) 1 := ⟨(ht₁.trans_le ht₁₂).le, ht₂⟩
  have hs₂_pos : 0 < s₂ := hs₁.trans_le hs₁₂
  have ht₂_pos : 0 < t₂ := ht₁.trans_le ht₁₂
  have hp_s₁ : p ≠ γ₁ s₁ := by
    intro heq
    have h := hγ₁.dist_left hs₁_mem
    rw [← heq, dist_self] at h
    have : 0 < s₁ * dist p x := mul_pos hs₁ (dist_pos.mpr hpx)
    linarith
  have hp_s₂ : p ≠ γ₁ s₂ := by
    intro heq
    have h := hγ₁.dist_left hs₂_mem
    rw [← heq, dist_self] at h
    have : 0 < s₂ * dist p x := mul_pos hs₂_pos (dist_pos.mpr hpx)
    linarith
  have hp_t₂ : p ≠ γ₂ t₂ := by
    intro heq
    have h := hγ₂.dist_left ht₂_mem
    rw [← heq, dist_self] at h
    have : 0 < t₂ * dist p y := mul_pos ht₂_pos (dist_pos.mpr hpy)
    linarith
  -- Step 1: increase `t₁` to `t₂` with `γ₁ s₁` fixed
  have hstep1 :
      compAngle (dist (γ₁ s₁) (γ₂ t₁)) (dist p (γ₁ s₁)) (dist p (γ₂ t₁)) ≤
        compAngle (dist (γ₁ s₁) (γ₂ t₂)) (dist p (γ₁ s₁)) (dist p (γ₂ t₂)) := by
    have hsub := hγ₂.restrict_zero ht₂_mem
    have hlam : t₁ / t₂ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos ht₁ ht₂_pos, (div_le_one ht₂_pos).mpr ht₁₂⟩
    have hpt : (t₁ / t₂) * t₂ = t₁ := div_mul_cancel₀ t₁ ht₂_pos.ne'
    have h := (cat0_angle_monotone_iff_ineq hsub hp_s₁ hp_t₂ hlam).mpr
      (hCAT (γ₁ s₁) p (γ₂ t₂) _ hsub (t₁ / t₂) ⟨hlam.1.le, hlam.2⟩)
    simpa [hpt] using h
  -- Step 2: increase `s₁` to `s₂` with `γ₂ t₂` fixed
  have hstep2 :
      compAngle (dist (γ₁ s₁) (γ₂ t₂)) (dist p (γ₁ s₁)) (dist p (γ₂ t₂)) ≤
        compAngle (dist (γ₁ s₂) (γ₂ t₂)) (dist p (γ₁ s₂)) (dist p (γ₂ t₂)) := by
    have hsub := hγ₁.restrict_zero hs₂_mem
    have hlam : s₁ / s₂ ∈ Ioc (0 : ℝ) 1 := ⟨div_pos hs₁ hs₂_pos, (div_le_one hs₂_pos).mpr hs₁₂⟩
    have hpt : (s₁ / s₂) * s₂ = s₁ := div_mul_cancel₀ s₁ hs₂_pos.ne'
    have h := (cat0_angle_monotone_iff_ineq hsub hp_t₂ hp_s₂ hlam).mpr
      (hCAT (γ₂ t₂) p (γ₁ s₂) _ hsub (s₁ / s₂) ⟨hlam.1.le, hlam.2⟩)
    rw [hpt] at h
    rw [compAngle_comm_sides (dist (γ₁ s₁) (γ₂ t₂)),
      compAngle_comm_sides (dist (γ₁ s₂) (γ₂ t₂)),
      dist_comm (γ₁ s₁) (γ₂ t₂), dist_comm (γ₁ s₂) (γ₂ t₂)]
    exact h
  exact hstep1.trans hstep2

/-- **The Alexandrov angle** between two geodesic segments `γ₁, γ₂` issuing from `p`, defined as
the infimum of the Euclidean comparison angles over `(s, t) ∈ (0, 1] × (0, 1]`. -/
def alexandrovAngle {X : Type*} [MetricSpace X] (p : X) (γ₁ γ₂ : ℝ → X) : ℝ :=
  sInf { θ : ℝ | ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1,
    θ = compAngle (dist (γ₁ s) (γ₂ t)) (dist p (γ₁ s)) (dist p (γ₂ t)) }

theorem alexandrovAngle_nonneg {X : Type*} [MetricSpace X] (p : X) (γ₁ γ₂ : ℝ → X) :
    0 ≤ alexandrovAngle p γ₁ γ₂ := by
  unfold alexandrovAngle
  apply Real.sInf_nonneg
  rintro θ ⟨s, _, t, _, rfl⟩
  exact Real.arccos_nonneg _

/-- The Alexandrov angle between two geodesic segments from `p` to `x` and `y` is bounded above by
the Euclidean comparison angle at `p` of the triangle `(p, x, y)`. -/
theorem alexandrovAngle_le_compAngle {X : Type*} [MetricSpace X]
    {p x y : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesicSeg p x γ₁) (hγ₂ : IsGeodesicSeg p y γ₂) :
    alexandrovAngle p γ₁ γ₂ ≤ compAngle (dist x y) (dist p x) (dist p y) := by
  unfold alexandrovAngle
  apply csInf_le
  · refine ⟨0, ?_⟩
    rintro θ ⟨s, _, t, _, rfl⟩
    exact Real.arccos_nonneg _
  · refine ⟨1, ⟨zero_lt_one, le_rfl⟩, 1, ⟨zero_lt_one, le_rfl⟩, ?_⟩
    rw [hγ₁.2.1, hγ₂.2.1]

/-- **Existence of the Alexandrov angle as a true two-variable limit (Alexandrov 1951, §3):**
In a CAT(0) space, as `s → 0⁺` and `t → 0⁺` independently, the Euclidean comparison angle
`compAngle (dist (γ₁ s) (γ₂ t)) (dist p (γ₁ s)) (dist p (γ₂ t))` converges to
`alexandrovAngle p γ₁ γ₂`. -/
theorem alexandrovAngle_tendsto {X : Type*} [MetricSpace X] (hCAT : SatisfiesCAT0Ineq X)
    {p x y : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesicSeg p x γ₁) (hγ₂ : IsGeodesicSeg p y γ₂)
    (hpx : p ≠ x) (hpy : p ≠ y) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ioc (0 : ℝ) δ, ∀ t ∈ Ioc (0 : ℝ) δ,
      |compAngle (dist (γ₁ s) (γ₂ t)) (dist p (γ₁ s)) (dist p (γ₂ t)) -
        alexandrovAngle p γ₁ γ₂| < ε := by
  intro ε hε
  set S := { θ : ℝ | ∃ s ∈ Ioc (0 : ℝ) 1, ∃ t ∈ Ioc (0 : ℝ) 1,
    θ = compAngle (dist (γ₁ s) (γ₂ t)) (dist p (γ₁ s)) (dist p (γ₂ t)) }
  have hSne : S.Nonempty := ⟨_, 1, ⟨zero_lt_one, le_rfl⟩, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
  have hSbdd : BddBelow S := ⟨0, by rintro θ ⟨_, _, _, _, rfl⟩; exact Real.arccos_nonneg _⟩
  obtain ⟨θ₀, ⟨s₀, hs₀, t₀, ht₀, rfl⟩, hθ₀_lt⟩ := exists_lt_of_csInf_lt hSne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨min s₀ t₀, lt_min hs₀.1 ht₀.1, fun s hs t ht => ?_⟩
  have hs_le : s ≤ s₀ := hs.2.trans (min_le_left s₀ t₀)
  have ht_le : t ≤ t₀ := ht.2.trans (min_le_right s₀ t₀)
  have hmono := cat0_angle_monotone hCAT hγ₁ hγ₂ hpx hpy hs.1 hs_le hs₀.2 ht.1 ht_le ht₀.2
  have hmem : compAngle (dist (γ₁ s) (γ₂ t)) (dist p (γ₁ s)) (dist p (γ₂ t)) ∈ S :=
    ⟨s, ⟨hs.1, hs_le.trans hs₀.2⟩, t, ⟨ht.1, ht_le.trans ht₀.2⟩, rfl⟩
  have hge : alexandrovAngle p γ₁ γ₂ ≤
      compAngle (dist (γ₁ s) (γ₂ t)) (dist p (γ₁ s)) (dist p (γ₂ t)) :=
    csInf_le hSbdd hmem
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  change compAngle (dist (γ₁ s) (γ₂ t)) (dist p (γ₁ s)) (dist p (γ₂ t)) - sInf S < ε
  linarith

/-- **Geodesic triangle angle-sum defect in a CAT(0) space (Alexandrov 1951, §3):**
For any geodesic triangle with distinct vertices `x, y, z` and sides `γ_xy, γ_yz, γ_zx`, the sum
of its three interior Alexandrov angles is at most `π`. -/
theorem cat0_triangle_angle_sum_le_pi {X : Type*} [MetricSpace X]
    {x y z : X} {γ_xy γ_yz γ_zx : ℝ → X}
    (hxy : IsGeodesicSeg x y γ_xy) (hyz : IsGeodesicSeg y z γ_yz) (hzx : IsGeodesicSeg z x γ_zx)
    (hne_xy : x ≠ y) (hne_yz : y ≠ z) (hne_zx : z ≠ x) :
    alexandrovAngle x γ_xy (fun t => γ_zx (1 - t)) +
      alexandrovAngle y γ_yz (fun t => γ_xy (1 - t)) +
      alexandrovAngle z γ_zx (fun t => γ_yz (1 - t)) ≤ Real.pi := by
  have hx := alexandrovAngle_le_compAngle hxy hzx.symm
  have hy := alexandrovAngle_le_compAngle hyz hxy.symm
  have hz := alexandrovAngle_le_compAngle hzx hyz.symm
  have hsum := euclidean_triangle_angle_sum
    (dist_pos.mpr hne_yz) (dist_pos.mpr hne_zx) (dist_pos.mpr hne_xy)
    (by linarith [dist_triangle y x z, dist_comm y x, dist_comm x z])
    (by linarith [dist_triangle z y x, dist_comm z y, dist_comm y x])
    (by linarith [dist_triangle x z y, dist_comm x z, dist_comm z y])
  rw [dist_comm x z] at hx
  rw [dist_comm y x, dist_comm z x] at hy
  rw [dist_comm z y] at hz
  rw [compAngle_comm_sides (dist y z) (dist x y) (dist z x)] at hx
  rw [compAngle_comm_sides (dist x z) (dist y z) (dist x y), dist_comm x z] at hy
  rw [compAngle_comm_sides (dist x y) (dist z x) (dist y z)] at hz
  linarith

/-- **Alexandrov radial contraction lemma:**
For two geodesics `γ₁` (from `p` to `x`) and `γ₂` (from `p` to `y`) in a CAT(0) space,
`dist (γ₁ t) (γ₂ t) ≤ t * dist x y` for all `t ∈ [0, 1]`. -/
theorem cat0_radial_contraction {X : Type*} [MetricSpace X] (hCAT : SatisfiesCAT0Ineq X)
    {p x y : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesicSeg p x γ₁) (hγ₂ : IsGeodesicSeg p y γ₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ₁ t) (γ₂ t) ≤ t * dist x y := by
  have h1 := hCAT x p y γ₂ hγ₂ t ht
  have h2 := hCAT (γ₂ t) p x γ₁ hγ₁ t ht
  rw [dist_comm (γ₂ t) p, hγ₂.dist_left ht] at h2
  rw [dist_comm (γ₂ t) x] at h2
  rw [dist_comm x p] at h1
  have hsq : dist (γ₂ t) (γ₁ t) ^ 2 ≤ (t * dist x y) ^ 2 := by
    have hmul : t * dist x (γ₂ t) ^ 2 ≤
        t * ((1 - t) * dist p x ^ 2 + t * dist x y ^ 2 - t * (1 - t) * dist p y ^ 2) :=
      mul_le_mul_of_nonneg_left h1 ht.1
    nlinarith
  rw [dist_comm] at hsq
  have hnonneg : 0 ≤ t * dist x y := mul_nonneg ht.1 dist_nonneg
  nlinarith [dist_nonneg (x := γ₁ t) (y := γ₂ t)]

/-- **Convexity of the distance from a fixed point (Alexandrov 1951, §4):**
In a CAT(0) space, along any geodesic `γ` from `y` to `z`,
`dist x (γ t) ≤ (1 - t) * dist x y + t * dist x z` for all `t ∈ [0, 1]`. -/
theorem cat0_dist_convex_point {X : Type*} [MetricSpace X] (hCAT : SatisfiesCAT0Ineq X)
    (x : X) {y z : X} {γ : ℝ → X} (hγ : IsGeodesicSeg y z γ)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist x (γ t) ≤ (1 - t) * dist x y + t * dist x z := by
  have hcat := hCAT x y z γ hγ t ht
  have htri1 : dist x y - dist x z ≤ dist y z := by
    linarith [dist_triangle x z y, dist_comm y z]
  have htri2 : dist x z - dist x y ≤ dist y z := by
    linarith [dist_triangle x y z]
  have hdiff_sq : (dist x y - dist x z) ^ 2 ≤ dist y z ^ 2 := by nlinarith
  have ht1t : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hsq : dist x (γ t) ^ 2 ≤ ((1 - t) * dist x y + t * dist x z) ^ 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hdiff_sq ht1t]
  have hrhs : 0 ≤ (1 - t) * dist x y + t * dist x z := by
    nlinarith [ht.1, ht.2, dist_nonneg (x := x) (y := y), dist_nonneg (x := x) (y := z)]
  nlinarith [dist_nonneg (x := x) (y := γ t)]

/-- **Alexandrov's Convexity Theorem for the Distance Between Two Geodesics (1951, §4):**
In a CAT(0) space, for any two geodesic segments `γ₁` (from `x₁` to `y₁`) and `γ₂` (from `x₂` to
`y₂`), `dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist x₁ x₂ + t * dist y₁ y₂` for all `t ∈ [0, 1]`. -/
theorem cat0_dist_convex {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X)
    {x₁ y₁ x₂ y₂ : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesicSeg x₁ y₁ γ₁) (hγ₂ : IsGeodesicSeg x₂ y₂ γ₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    dist (γ₁ t) (γ₂ t) ≤ (1 - t) * dist x₁ x₂ + t * dist y₁ y₂ := by
  obtain ⟨σ, hσ⟩ := hCAT.1 x₁ y₂
  have h1 := cat0_radial_contraction hCAT.2 hγ₁ hσ ht
  have h1t : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  have h2 := cat0_radial_contraction hCAT.2 hσ.symm hγ₂.symm h1t
  simp only [sub_sub_cancel] at h2
  linarith [dist_triangle (γ₁ t) (σ t) (γ₂ t)]

/-- **Convexity of `t ↦ dist (γ₁ t) (γ₂ t)` on `[0, 1]`** (in Mathlib's `ConvexOn` form). -/
theorem cat0_dist_convexOn {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X)
    {x₁ y₁ x₂ y₂ : X} {γ₁ γ₂ : ℝ → X}
    (hγ₁ : IsGeodesicSeg x₁ y₁ γ₁) (hγ₂ : IsGeodesicSeg x₂ y₂ γ₂) :
    ConvexOn ℝ (Icc (0 : ℝ) 1) (fun t => dist (γ₁ t) (γ₂ t)) := by
  refine ⟨convex_Icc 0 1, fun s₁ hs₁ s₂ hs₂ a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  rcases le_total s₁ s₂ with hle | hle
  · have hsub₁ := hγ₁.subsegment hs₁ hs₂ hle
    have hsub₂ := hγ₂.subsegment hs₁ hs₂ hle
    have hb_mem : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
    have h := cat0_dist_convex hCAT hsub₁ hsub₂ hb_mem
    have h1b : 1 - b = a := by linarith
    have hpt : s₁ + b * (s₂ - s₁) = a * s₁ + b * s₂ := by rw [← h1b]; ring
    simpa [hpt, h1b] using h
  · have hsub₁ := hγ₁.subsegment hs₂ hs₁ hle
    have hsub₂ := hγ₂.subsegment hs₂ hs₁ hle
    have ha_mem : a ∈ Icc (0 : ℝ) 1 := ⟨ha, by linarith⟩
    have h := cat0_dist_convex hCAT hsub₁ hsub₂ ha_mem
    have h1a : 1 - a = b := by linarith
    have hpt : s₂ + a * (s₁ - s₂) = a * s₁ + b * s₂ := by rw [← h1a]; ring
    rw [hpt, h1a] at h
    linarith

/-- **Reshetnyak's Quadruple Inequality (Four-Point CAT(0) Inequality):**
For any four points `p, q, r, s` in a CAT(0) space,
`dist p r ^ 2 + dist q s ^ 2 ≤ dist p q ^ 2 + dist r s ^ 2 + 2 * dist p s * dist q r`. -/
theorem cat0_quadruple_ineq {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X) (p q r s : X) :
    dist p r ^ 2 + dist q s ^ 2 ≤
      dist p q ^ 2 + dist r s ^ 2 + 2 * dist p s * dist q r := by
  by_cases hps : dist p s = 0
  · have heq : p = s := dist_eq_zero.mp hps
    subst heq
    rw [dist_self, dist_comm r p, dist_comm q p]
    linarith
  by_cases hqr : dist q r = 0
  · have heq : q = r := dist_eq_zero.mp hqr
    subst heq
    rw [dist_self]
    linarith
  have hps_pos : 0 < dist p s := lt_of_le_of_ne dist_nonneg (Ne.symm hps)
  have hqr_pos : 0 < dist q r := lt_of_le_of_ne dist_nonneg (Ne.symm hqr)
  set D := dist p s + dist q r
  have hD_pos : 0 < D := by positivity
  set t := dist p s / D
  have ht_pos : 0 < t := div_pos hps_pos hD_pos
  have h1t_eq : 1 - t = dist q r / D := by
    dsimp only [t, D]
    field_simp
    ring
  have h1t_pos : 0 < 1 - t := by rw [h1t_eq]; exact div_pos hqr_pos hD_pos
  have ht_mem : t ∈ Icc (0 : ℝ) 1 := ⟨ht_pos.le, by linarith⟩
  obtain ⟨γ, hγ⟩ := hCAT.1 p r
  have hq := hCAT.2 q p r γ hγ t ht_mem
  have hs := hCAT.2 s p r γ hγ t ht_mem
  have htri : dist q s ≤ dist q (γ t) + dist s (γ t) := by
    rw [dist_comm s (γ t)]
    exact dist_triangle q (γ t) s
  -- Weighted Cauchy–Schwarz: `t(1-t)(A + B)² ≤ t A² + (1-t) B²`
  have hcs :
      t * (1 - t) * dist q s ^ 2 ≤ t * dist q (γ t) ^ 2 + (1 - t) * dist s (γ t) ^ 2 := by
    have hsq_tri : dist q s ^ 2 ≤ (dist q (γ t) + dist s (γ t)) ^ 2 :=
      pow_le_pow_left₀ dist_nonneg htri 2
    have hmul : t * (1 - t) * dist q s ^ 2 ≤
        t * (1 - t) * (dist q (γ t) + dist s (γ t)) ^ 2 :=
      mul_le_mul_of_nonneg_left hsq_tri (mul_nonneg ht_pos.le h1t_pos.le)
    nlinarith [sq_nonneg (t * dist q (γ t) - (1 - t) * dist s (γ t))]
  have hcomb :
      t * (1 - t) * (dist p r ^ 2 + dist q s ^ 2 - dist p q ^ 2 - dist r s ^ 2) ≤
        t ^ 2 * dist q r ^ 2 + (1 - t) ^ 2 * dist p s ^ 2 := by
    rw [dist_comm q p] at hq
    rw [dist_comm s p, dist_comm s r] at hs
    have hq' := mul_le_mul_of_nonneg_left hq ht_pos.le
    have hs' := mul_le_mul_of_nonneg_left hs h1t_pos.le
    nlinarith
  have hrhs :
      t ^ 2 * dist q r ^ 2 + (1 - t) ^ 2 * dist p s ^ 2 =
        t * (1 - t) * (2 * dist p s * dist q r) := by
    rw [h1t_eq]
    dsimp only [t]
    field_simp
    ring
  rw [hrhs] at hcomb
  have ht1t_pos : 0 < t * (1 - t) := mul_pos ht_pos h1t_pos
  have hfinal := le_of_mul_le_mul_left hcomb ht1t_pos
  linarith

/-- **Quadrilateral diagonal-sum inequality in a CAT(0) space:**
The sum of the squares of the two diagonals of any quadrilateral is at most the sum of the
squares of its four sides. -/
theorem cat0_quadrilateral_diagonals_le_sides {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X)
    (p q r s : X) :
    dist p r ^ 2 + dist q s ^ 2 ≤
      dist p q ^ 2 + dist q r ^ 2 + dist r s ^ 2 + dist s p ^ 2 := by
  have h := cat0_quadruple_ineq hCAT p q r s
  rw [dist_comm s p]
  nlinarith [sq_nonneg (dist p s - dist q r)]

/-! ### Section 4: Geodesic Convexity, Metric Projection, and Circumcenters -/

/-- A subset `C` of a metric space is **geodesically convex** if every geodesic segment with
endpoints in `C` lies entirely in `C`. -/
def IsGeodesicallyConvex {X : Type*} [MetricSpace X] (C : Set X) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ γ : ℝ → X, IsGeodesicSeg x y γ → ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ C

/-- Every closed metric ball in a CAT(0) space is geodesically convex. -/
theorem cat0_closedBall_geodesicallyConvex {X : Type*} [MetricSpace X] (hCAT : SatisfiesCAT0Ineq X)
    (x : X) (r : ℝ) :
    IsGeodesicallyConvex (Metric.closedBall x r) := by
  intro y hy z hz γ hγ t ht
  rw [Metric.mem_closedBall, dist_comm] at hy hz ⊢
  have h := cat0_dist_convex_point hCAT x hγ ht
  nlinarith [ht.1, ht.2]

/-- **Existence and uniqueness of metric projection onto closed geodesically convex sets:**
In a complete CAT(0) space, for every nonempty closed geodesically convex set `C` and every point
`x`, there exists a unique nearest point `p ∈ C` minimizing `dist x p`. -/
theorem cat0_exists_unique_projection {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hCAT : IsCAT0Space X) {C : Set X}
    (hC_closed : IsClosed C) (hC_ne : C.Nonempty) (hC_conv : IsGeodesicallyConvex C)
    (x : X) :
    ∃! p, p ∈ C ∧ ∀ y ∈ C, dist x p ≤ dist x y := by
  set D := { r : ℝ | ∃ y ∈ C, r = dist x y }
  have hD_ne : D.Nonempty := by
    obtain ⟨y₀, hy₀⟩ := hC_ne
    exact ⟨dist x y₀, y₀, hy₀, rfl⟩
  have hD_bdd : BddBelow D := ⟨0, by rintro r ⟨y, _, rfl⟩; exact dist_nonneg⟩
  set d := sInf D
  have hd_nonneg : 0 ≤ d := Real.sInf_nonneg (by rintro r ⟨y, _, rfl⟩; exact dist_nonneg)
  have hd_le : ∀ y ∈ C, d ≤ dist x y := fun y hy => csInf_le hD_bdd ⟨y, hy, rfl⟩
  -- Choose a minimizing sequence `u n ∈ C` with `dist x (u n) < d + 1 / (n + 1)`
  have hseq : ∀ n : ℕ, ∃ y ∈ C, dist x y < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨y, hy, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hD_ne (lt_add_of_pos_right d hpos)
    exact ⟨y, hy, hr⟩
  choose u hu_mem hu_lt using hseq
  -- Show `u` is Cauchy using the midpoint CN inequality
  have hCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    -- Choose `N` so that `(2 d + 1) / (N + 1) < ε² / 4`
    have hpos_rhs : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * d + 1) / (ε ^ 2 / 4))
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨γ, hγ⟩ := hCAT.1 (u m) (u n)
    have hmid_mem : γ (1 / 2) ∈ C :=
      hC_conv (u m) (hu_mem m) (u n) (hu_mem n) γ hγ (1 / 2) ⟨by norm_num, by norm_num⟩
    have hd_mid : d ≤ dist x (γ (1 / 2)) := hd_le _ hmid_mem
    have hcn := cat0_midpoint_ineq hCAT.2 (x := x) hγ
    have hbound : ∀ k : ℕ, N ≤ k → dist x (u k) ^ 2 - d ^ 2 < ε ^ 2 / 4 := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hN_le_k : (N : ℝ) < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h1k : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hk_pos]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul_lt : (2 * d + 1) * (1 / ((k : ℝ) + 1)) < ε ^ 2 / 4 := by
        have hstep : (2 * d + 1) / (ε ^ 2 / 4) < (k : ℝ) + 1 := hN.trans hN_le_k
        rw [div_lt_iff₀ hpos_rhs] at hstep
        rw [mul_one_div, div_lt_iff₀ hk_pos]
        linarith
      have huk := hu_lt k
      have hd_le_uk : d ≤ dist x (u k) := hd_le _ (hu_mem k)
      have hsq_diff : dist x (u k) ^ 2 - d ^ 2 <
          (2 * d + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) := by
        have h1 : dist x (u k) ^ 2 < (d + 1 / ((k : ℝ) + 1)) ^ 2 := by
          nlinarith [dist_nonneg (x := x) (y := u k)]
        nlinarith
      have hle_diff : (2 * d + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) ≤
          (2 * d + 1) * (1 / ((k : ℝ) + 1)) := by
        nlinarith [div_pos zero_lt_one hk_pos]
      linarith
    have hm_b := hbound m hm
    have hn_b := hbound n hn
    have hdist_sq : dist (u m) (u n) ^ 2 < ε ^ 2 := by
      have hd_sq : d ^ 2 ≤ dist x (γ (1 / 2)) ^ 2 := pow_le_pow_left₀ hd_nonneg hd_mid 2
      nlinarith
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  -- Obtain limit `p ∈ C`
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hp_mem : p ∈ C := hC_closed.mem_of_tendsto hp_lim (Eventually.of_forall hu_mem)
  have hp_dist : dist x p = d := by
    have hcont : Tendsto (fun n => dist x (u n)) atTop (nhds (dist x p)) :=
      (continuous_const.dist continuous_id).continuousAt.tendsto.comp hp_lim
    have hle_d : dist x p ≤ d := by
      have hlim_rhs : Tendsto (fun n : ℕ => d + 1 / ((n : ℝ) + 1)) atTop (nhds d) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      exact le_of_tendsto_of_tendsto' hcont hlim_rhs (fun n => (hu_lt n).le)
    exact le_antisymm hle_d (hd_le p hp_mem)
  refine ⟨p, ⟨hp_mem, fun y hy => hp_dist.symm ▸ hd_le y hy⟩, ?_⟩
  -- Uniqueness via the midpoint CN inequality
  rintro q ⟨hq_mem, hq_min⟩
  have hdist_eq : dist x q = dist x p := le_antisymm (hq_min p hp_mem) (hp_dist.symm ▸ hd_le q hq_mem)
  obtain ⟨γ, hγ⟩ := hCAT.1 p q
  have hmid_mem : γ (1 / 2) ∈ C :=
    hC_conv p hp_mem q hq_mem γ hγ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hmin_mid : dist x p ≤ dist x (γ (1 / 2)) := hp_dist.symm ▸ hd_le _ hmid_mem
  have hcn := cat0_midpoint_ineq hCAT.2 (x := x) hγ
  have h0 : dist p q ^ 2 ≤ 0 := by
    have hsq : dist x p ^ 2 ≤ dist x (γ (1 / 2)) ^ 2 := pow_le_pow_left₀ dist_nonneg hmin_mid 2
    nlinarith [hdist_eq]
  have hdist0 : dist p q = 0 := by nlinarith [dist_nonneg (x := p) (y := q)]
  exact (dist_eq_zero.mp hdist0).symm

/-- **Alexandrov's Obtuse Angle Criterion (Pythagorean inequality for metric projection):**
If `p ∈ C` minimizes `dist x ·` on a geodesically convex set `C` in a CAT(0) space, then
`dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2` for every `y ∈ C`. -/
theorem cat0_projection_obtuse_angle {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X)
    {C : Set X} (hC_conv : IsGeodesicallyConvex C) {x p : X}
    (hp_mem : p ∈ C) (hp_min : ∀ y ∈ C, dist x p ≤ dist x y)
    {y : X} (hy : y ∈ C) :
    dist x p ^ 2 + dist p y ^ 2 ≤ dist x y ^ 2 := by
  obtain ⟨γ, hγ⟩ := hCAT.1 p y
  have hstep : ∀ t ∈ Ioc (0 : ℝ) 1,
      dist x p ^ 2 + (1 - t) * dist p y ^ 2 ≤ dist x y ^ 2 := by
    intro t ht
    have hmem : γ t ∈ C := hC_conv p hp_mem y hy γ hγ t ⟨ht.1.le, ht.2⟩
    have hle : dist x p ≤ dist x (γ t) := hp_min (γ t) hmem
    have hsq : dist x p ^ 2 ≤ dist x (γ t) ^ 2 := pow_le_pow_left₀ dist_nonneg hle 2
    have hcn := hCAT.2 x p y γ hγ t ⟨ht.1.le, ht.2⟩
    have hmul : t * (dist x p ^ 2 + (1 - t) * dist p y ^ 2) ≤ t * dist x y ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  by_contra hlt
  push Not at hlt
  set δ := dist x p ^ 2 + dist p y ^ 2 - dist x y ^ 2
  have hδ_pos : 0 < δ := sub_pos.mpr hlt
  have hpy_pos : 0 < dist p y ^ 2 := by
    have : dist x p ^ 2 ≤ dist x y ^ 2 := pow_le_pow_left₀ dist_nonneg (hp_min y hy) 2
    linarith
  have hpy_ne : dist p y ≠ 0 := by
    intro h0
    rw [h0] at hpy_pos
    norm_num at hpy_pos
  set t := min (1 : ℝ) (δ / (2 * dist p y ^ 2))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  have ht_bound : t * dist p y ^ 2 ≤ δ / 2 := by
    have hle : t ≤ δ / (2 * dist p y ^ 2) := min_le_right _ _
    calc
      t * dist p y ^ 2 ≤ (δ / (2 * dist p y ^ 2)) * dist p y ^ 2 :=
        mul_le_mul_of_nonneg_right hle hpy_pos.le
      _ = δ / 2 := by field_simp
  have h := hstep t ⟨ht_pos, ht_le1⟩
  linarith

/-- **Angle form of Alexandrov's Obtuse Angle Criterion:**
Under the hypotheses of `cat0_projection_obtuse_angle`, if `x ≠ p` and `y ≠ p`, then the
comparison angle at `p` between `x` and `y` is at least `π / 2`. -/
theorem cat0_projection_compAngle_ge_pi_div_two {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X)
    {C : Set X} (hC_conv : IsGeodesicallyConvex C) {x p : X}
    (hp_mem : p ∈ C) (hp_min : ∀ y ∈ C, dist x p ≤ dist x y)
    {y : X} (hy : y ∈ C) (hxp : x ≠ p) (hpy : p ≠ y) :
    Real.pi / 2 ≤ compAngle (dist x y) (dist x p) (dist p y) := by
  have hobt := cat0_projection_obtuse_angle hCAT hC_conv hp_mem hp_min hy
  have hden : 0 < 2 * dist x p * dist p y := by
    have h1 : 0 < dist x p := dist_pos.mpr hxp
    have h2 : 0 < dist p y := dist_pos.mpr hpy
    positivity
  have hcos_nonpos : compCos (dist x y) (dist x p) (dist p y) ≤ 0 := by
    unfold compCos
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  rw [← Real.arccos_zero]
  exact Real.arccos_le_arccos hcos_nonpos

/-- **Non-expansiveness (1-Lipschitzness) of metric projection in a CAT(0) space:**
If `p₁` and `p₂` are the nearest points in a geodesically convex set `C` to `x₁` and `x₂`
respectively, then `dist p₁ p₂ ≤ dist x₁ x₂`. -/
theorem cat0_projection_nonexpansive {X : Type*} [MetricSpace X] (hCAT : IsCAT0Space X)
    {C : Set X} (hC_conv : IsGeodesicallyConvex C)
    {x₁ x₂ p₁ p₂ : X}
    (hp₁_mem : p₁ ∈ C) (hp₁_min : ∀ y ∈ C, dist x₁ p₁ ≤ dist x₁ y)
    (hp₂_mem : p₂ ∈ C) (hp₂_min : ∀ y ∈ C, dist x₂ p₂ ≤ dist x₂ y) :
    dist p₁ p₂ ≤ dist x₁ x₂ := by
  have h1 := cat0_projection_obtuse_angle hCAT hC_conv hp₁_mem hp₁_min hp₂_mem
  have h2 := cat0_projection_obtuse_angle hCAT hC_conv hp₂_mem hp₂_min hp₁_mem
  have hquad := cat0_quadruple_ineq hCAT x₁ p₁ p₂ x₂
  rw [dist_comm p₂ p₁] at h2
  rw [dist_comm x₂ p₁, dist_comm x₂ p₂] at h2
  have hle : 2 * dist p₁ p₂ ^ 2 ≤ 2 * dist x₁ x₂ * dist p₁ p₂ := by
    rw [dist_comm p₂ x₂] at h2
    rw [dist_comm p₂ x₂] at hquad
    linarith
  by_cases hp : dist p₁ p₂ = 0
  · rw [hp]; exact dist_nonneg
  · have hp_pos : 0 < dist p₁ p₂ := lt_of_le_of_ne dist_nonneg (Ne.symm hp)
    nlinarith

/-- The circumradius of a set `S` centered at `x`, defined as `sSup (dist x '' S)`. -/
def circumradius {X : Type*} [MetricSpace X] (S : Set X) (x : X) : ℝ :=
  sSup (dist x '' S)

private lemma circumradius_bddAbove {X : Type*} [MetricSpace X] {S : Set X}
    (hS_bdd : Bornology.IsBounded S) (x : X) :
    BddAbove (dist x '' S) := by
  obtain ⟨C, hC⟩ := hS_bdd.subset_closedBall x
  refine ⟨C, ?_⟩
  rintro r ⟨y, hy, rfl⟩
  have h := hC hy
  rw [Metric.mem_closedBall, dist_comm] at h
  exact h

private lemma circumradius_nonneg {X : Type*} [MetricSpace X] {S : Set X}
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) (x : X) :
    0 ≤ circumradius S x := by
  obtain ⟨y, hy⟩ := hS_ne
  exact dist_nonneg.trans (le_csSup (circumradius_bddAbove hS_bdd x) ⟨y, hy, rfl⟩)

private lemma dist_le_circumradius {X : Type*} [MetricSpace X] {S : Set X}
    (hS_bdd : Bornology.IsBounded S) (x : X) {y : X} (hy : y ∈ S) :
    dist x y ≤ circumradius S x :=
  le_csSup (circumradius_bddAbove hS_bdd x) ⟨y, hy, rfl⟩

private lemma circumradius_lipschitz {X : Type*} [MetricSpace X] {S : Set X}
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) (x₁ x₂ : X) :
    |circumradius S x₁ - circumradius S x₂| ≤ dist x₁ x₂ := by
  have hle : ∀ a b : X, circumradius S a ≤ circumradius S b + dist a b := by
    intro a b
    unfold circumradius
    apply csSup_le (hS_ne.image _)
    rintro r ⟨y, hy, rfl⟩
    have hby := dist_le_circumradius hS_bdd b hy
    unfold circumradius at hby
    linarith [dist_triangle a b y]
  rw [abs_sub_le_iff]
  exact ⟨by linarith [hle x₁ x₂], by linarith [hle x₂ x₁, dist_comm x₁ x₂]⟩

/-- **Existence and uniqueness of the circumcenter (Bruhat–Tits Center Lemma):**
Every nonempty bounded subset `S` of a complete CAT(0) space admits a unique circumcenter `c`
minimizing `circumradius S c = sup_{y ∈ S} dist c y`. -/
theorem cat0_exists_unique_circumcenter {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hCAT : IsCAT0Space X) {S : Set X} (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) :
    ∃! c : X, ∀ x : X, circumradius S c ≤ circumradius S x := by
  -- Midpoint strict convexity of `circumradius S`
  have hmid_ineq : ∀ (x₁ x₂ : X) (γ : ℝ → X), IsGeodesicSeg x₁ x₂ γ →
      circumradius S (γ (1 / 2)) ^ 2 ≤
        (1 / 2) * circumradius S x₁ ^ 2 + (1 / 2) * circumradius S x₂ ^ 2 -
          (1 / 4) * dist x₁ x₂ ^ 2 := by
    intro x₁ x₂ γ hγ
    set R := (1 / 2) * circumradius S x₁ ^ 2 + (1 / 2) * circumradius S x₂ ^ 2 -
        (1 / 4) * dist x₁ x₂ ^ 2
    have hR_nonneg : 0 ≤ R := by
      obtain ⟨y₀, hy₀⟩ := hS_ne
      have h1 := dist_le_circumradius hS_bdd x₁ hy₀
      have h2 := dist_le_circumradius hS_bdd x₂ hy₀
      have hcn := cat0_midpoint_ineq hCAT.2 (x := y₀) hγ
      rw [dist_comm y₀ x₁, dist_comm y₀ x₂] at hcn
      have h1sq : dist x₁ y₀ ^ 2 ≤ circumradius S x₁ ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      have h2sq : dist x₂ y₀ ^ 2 ≤ circumradius S x₂ ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      dsimp only [R]
      nlinarith [sq_nonneg (dist y₀ (γ (1 / 2)))]
    have hle_sqrt : circumradius S (γ (1 / 2)) ≤ Real.sqrt R := by
      unfold circumradius
      apply csSup_le (hS_ne.image _)
      rintro r ⟨y, hy, rfl⟩
      have h1 := dist_le_circumradius hS_bdd x₁ hy
      have h2 := dist_le_circumradius hS_bdd x₂ hy
      have hcn := cat0_midpoint_ineq hCAT.2 (x := y) hγ
      rw [dist_comm y (γ (1 / 2)), dist_comm y x₁, dist_comm y x₂] at hcn
      have h1sq : dist x₁ y ^ 2 ≤ circumradius S x₁ ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
      have h2sq : dist x₂ y ^ 2 ≤ circumradius S x₂ ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
      have hsq : dist (γ (1 / 2)) y ^ 2 ≤ R := by dsimp only [R]; linarith
      rw [← Real.sqrt_sq dist_nonneg]
      exact Real.sqrt_le_sqrt hsq
    calc
      circumradius S (γ (1 / 2)) ^ 2 ≤ Real.sqrt R ^ 2 :=
        pow_le_pow_left₀ (circumradius_nonneg hS_ne hS_bdd _) hle_sqrt 2
      _ = R := Real.sq_sqrt hR_nonneg
  set Rset := range (circumradius S)
  have hR_ne : Rset.Nonempty := ⟨circumradius S hS_ne.some, hS_ne.some, rfl⟩
  have hR_bdd : BddBelow Rset := ⟨0, by rintro r ⟨x, rfl⟩; exact circumradius_nonneg hS_ne hS_bdd x⟩
  set r₀ := sInf Rset
  have hr₀_nonneg : 0 ≤ r₀ :=
    Real.sInf_nonneg (by rintro r ⟨x, rfl⟩; exact circumradius_nonneg hS_ne hS_bdd x)
  have hr₀_le : ∀ x : X, r₀ ≤ circumradius S x := fun x => csInf_le hR_bdd ⟨x, rfl⟩
  have hseq : ∀ n : ℕ, ∃ x : X, circumradius S x < r₀ + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨r, ⟨x, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hR_ne (lt_add_of_pos_right r₀ hpos)
    exact ⟨x, hr⟩
  choose u hu_lt using hseq
  have hCauchy : CauchySeq u := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hpos_rhs : 0 < ε ^ 2 / 4 := by positivity
    obtain ⟨N, hN⟩ := exists_nat_gt ((2 * r₀ + 1) / (ε ^ 2 / 4))
    refine ⟨N, fun m hm n hn => ?_⟩
    obtain ⟨γ, hγ⟩ := hCAT.1 (u m) (u n)
    have hmid := hmid_ineq (u m) (u n) γ hγ
    have hr₀_mid : r₀ ≤ circumradius S (γ (1 / 2)) := hr₀_le _
    have hbound : ∀ k : ℕ, N ≤ k → circumradius S (u k) ^ 2 - r₀ ^ 2 < ε ^ 2 / 4 := by
      intro k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hN_le_k : (N : ℝ) < (k : ℝ) + 1 := by
        have : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
        linarith
      have h1k : 1 / ((k : ℝ) + 1) ≤ 1 := by
        rw [div_le_one hk_pos]
        linarith [Nat.cast_nonneg (α := ℝ) k]
      have hmul_lt : (2 * r₀ + 1) * (1 / ((k : ℝ) + 1)) < ε ^ 2 / 4 := by
        have hstep : (2 * r₀ + 1) / (ε ^ 2 / 4) < (k : ℝ) + 1 := hN.trans hN_le_k
        rw [div_lt_iff₀ hpos_rhs] at hstep
        rw [mul_one_div, div_lt_iff₀ hk_pos]
        linarith
      have huk := hu_lt k
      have hr₀_le_uk : r₀ ≤ circumradius S (u k) := hr₀_le (u k)
      have hsq_diff : circumradius S (u k) ^ 2 - r₀ ^ 2 <
          (2 * r₀ + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) := by
        have h1 : circumradius S (u k) ^ 2 < (r₀ + 1 / ((k : ℝ) + 1)) ^ 2 := by
          nlinarith [circumradius_nonneg hS_ne hS_bdd (u k)]
        nlinarith
      have hle_diff : (2 * r₀ + 1 / ((k : ℝ) + 1)) * (1 / ((k : ℝ) + 1)) ≤
          (2 * r₀ + 1) * (1 / ((k : ℝ) + 1)) := by
        nlinarith [div_pos zero_lt_one hk_pos]
      linarith
    have hm_b := hbound m hm
    have hn_b := hbound n hn
    have hdist_sq : dist (u m) (u n) ^ 2 < ε ^ 2 := by
      have hr₀_sq : r₀ ^ 2 ≤ circumradius S (γ (1 / 2)) ^ 2 := pow_le_pow_left₀ hr₀_nonneg hr₀_mid 2
      nlinarith
    nlinarith [dist_nonneg (x := u m) (y := u n)]
  obtain ⟨c, hc_lim⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hc_cont : Continuous (circumradius S) := by
    rw [Metric.continuous_iff]
    intro x ε hε
    refine ⟨ε, hε, fun y hy => ?_⟩
    rw [Real.dist_eq]
    exact (circumradius_lipschitz hS_ne hS_bdd y x).trans_lt hy
  have hc_rad : circumradius S c = r₀ := by
    have hlim : Tendsto (fun n => circumradius S (u n)) atTop (nhds (circumradius S c)) :=
      hc_cont.continuousAt.tendsto.comp hc_lim
    have hle : circumradius S c ≤ r₀ := by
      have hlim_rhs : Tendsto (fun n : ℕ => r₀ + 1 / ((n : ℝ) + 1)) atTop (nhds r₀) := by
        have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa using tendsto_const_nhds.add h0
      exact le_of_tendsto_of_tendsto' hlim hlim_rhs (fun n => (hu_lt n).le)
    exact le_antisymm hle (hr₀_le c)
  refine ⟨c, fun x => hc_rad.symm ▸ hr₀_le x, fun c' hc' => ?_⟩
  have heq_rad : circumradius S c' = circumradius S c :=
    le_antisymm (hc' c) (hc_rad.symm ▸ hr₀_le c')
  obtain ⟨γ, hγ⟩ := hCAT.1 c c'
  have hmid := hmid_ineq c c' γ hγ
  have hmin_mid : circumradius S c ≤ circumradius S (γ (1 / 2)) := hc_rad.symm ▸ hr₀_le _
  have hsq : circumradius S c ^ 2 ≤ circumradius S (γ (1 / 2)) ^ 2 :=
    pow_le_pow_left₀ (circumradius_nonneg hS_ne hS_bdd c) hmin_mid 2
  have h0 : dist c c' ^ 2 ≤ 0 := by nlinarith [heq_rad]
  have hdist0 : dist c c' = 0 := by nlinarith [dist_nonneg (x := c) (y := c')]
  exact (dist_eq_zero.mp hdist0).symm

/-- **Bruhat–Tits Fixed Point Theorem for Surjective Isometries with a Bounded Invariant Set:**
Every surjective isometry `f` of a complete CAT(0) space leaving a nonempty bounded set `S`
invariant (`f '' S = S`) fixes its unique circumcenter. -/
theorem cat0_isometry_fixed_point_of_bounded_invariant {X : Type*} [MetricSpace X] [CompleteSpace X]
    (hCAT : IsCAT0Space X) {f : X ≃ᵢ X} {S : Set X}
    (hS_ne : S.Nonempty) (hS_bdd : Bornology.IsBounded S) (hinv : f '' S = S) :
    ∃ c : X, f c = c := by
  obtain ⟨c, hc_min, hc_uniq⟩ := cat0_exists_unique_circumcenter hCAT hS_ne hS_bdd
  refine ⟨c, hc_uniq (f c) (fun x => ?_)⟩
  have hrad_fc : circumradius S (f c) = circumradius S c := by
    unfold circumradius
    congr 1
    ext r
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [← hinv] at hy
      obtain ⟨z, hz, rfl⟩ := hy
      exact ⟨z, hz, (f.dist_eq c z).symm⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨f z, ?_, f.dist_eq c z⟩
      rw [← hinv]
      exact ⟨z, hz, rfl⟩
  rw [hrad_fc]
  exact hc_min x

end

end SovietLean.Alexandrov1951
