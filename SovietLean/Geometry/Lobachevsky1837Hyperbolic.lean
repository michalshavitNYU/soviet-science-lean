module

public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lobachevsky (1837), *Géométrie imaginaire*

Entry: `entries/geometry/1837-lobachevsky-geometrie-imaginaire/`.

Published in *Journal für die reine und angewandte Mathematik* (Crelle's Journal),
vol. 17 (1837), pp. 295–320, as article 18 (*Par Mr. N. Lobatschewsky, recteur de
l'université de Cazan*).

This is Lobachevsky's first publication in French and his first presentation of
non-Euclidean ("imaginary") geometry in an international Western European journal.
Reversing the synthetic route of his 1829–1830 Kazan memoirs, Lobachevsky starts
from the fundamental trigonometric equations of hyperbolic geometry, proves their
algebraic self-consistency and their reduction to Euclidean geometry in the
infinitesimal limit, derives the exact angle-sum formula showing `A + B + C < π`,
and applies imaginary geometry to compute areas, volumes (Lambert quadrilaterals,
circles, spheres, balls, cones, pyramids), and new families of definite integrals.

## Notation and correspondence with the paper

* **Angle of parallelism (p. 296).** For a positive distance `a`, Lobachevsky writes
  `a'` (in his later 1840 work denoted `Π(a)`) for the angle in `(0, π/2]` defined by
  any of the three equivalent equations
  `sin a' = 2e^a / (e^(2a) + 1)`, `cos a' = (e^(2a) - 1) / (e^(2a) + 1)`,
  `cot (a'/2) = e^a`.
  We define `angleOfParallelism x = 2 * Real.arctan (Real.exp (-x))` for all `x : ℝ`,
  which satisfies all three identities and Lobachevsky's reflection identity
  `Π(-x) + Π(x) = π`.
* **Hyperboloid model of the hyperbolic plane.** To ground Lobachevsky's trigonometric
  equations in an explicit, consistent geometric model rather than assuming them as
  axioms, we formalize the upper sheet of the two-sheeted hyperboloid
  `H2Point = { (x, y, t) ∈ ℝ³ | t² - x² - y² = 1, t > 0 }` equipped with the Minkowski
  bilinear form `minkowskiInner u v = u.x * v.x + u.y * v.y - u.t * v.t` and hyperbolic
  distance `hypDist u v = Real.arcosh (-minkowskiInner u.pt v.pt)`. We prove all metric
  axioms (including the triangle inequality) and define non-degenerate hyperbolic
  triangles `HypTriangle` by `minkowskiDet A B C ≠ 0`, with interior angles defined via
  unit tangent vectors in the positive-definite tangent plane `T_P ℍ² = P^⊥`.
* **Fundamental equations (1.)–(13.) (pp. 296–299).** Every right-triangle equation
  (1.)–(6.) and oblique-triangle equation (7.)–(13.) is proved directly from the
  hyperboloid model, both in modern hyperbolic-function form and in Lobachevsky's
  `a' = Π(a)` notation.
* **Existence, angle sum, and AAA congruence (pp. 300–302).** We prove existence of
  triangles with arbitrary `(a, b, γ)` (condition 2°, p. 300) and arbitrary `(a, b, c)`
  satisfying the strict triangle inequalities (condition 1°, p. 300), Lobachevsky's
  exact formula for `cos ((A + B + C)/2)` (p. 301), the strict angle-sum defect
  `A + B + C < π` (pp. 301–302), hyperbolic AAA congruence, and the Euclidean
  infinitesimal limit (Eq. (15.), p. 302).
* **Differential geometry, areas, and volumes (pp. 303–311).** We formalize the Lambert
  quadrilateral relations (Eqs. (24.)–(28.)) and Gauss–Bonnet area defect (pp. 304–305),
  the Fermi area element (Eq. (29.)), the area and circumference of a hyperbolic circle
  (Eq. (33.), p. 307), the volume of a hyperbolic ball and surface area of a sphere
  (Eq. (35.), p. 309), and the volume of a hyperbolic right circular cone together with
  its Euclidean cubic limit (Eqs. (40.)–(41.), p. 311).
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.Lobachevsky1837

/-! ### Auxiliary hyperbolic identities -/

lemma cosh_sub_one_eq (x : ℝ) : Real.cosh x - 1 = 2 * Real.sinh (x / 2) ^ 2 := by
  rw [Real.cosh_eq, Real.sinh_eq]
  have h1 : Real.exp (x / 2) ^ 2 = Real.exp x := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination -(1 / 2 : ℝ) * h1 - (1 / 2 : ℝ) * h2 + h3

lemma tanh_pos_of_pos {x : ℝ} (hx : 0 < x) : 0 < Real.tanh x := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact div_pos (Real.sinh_pos_iff.mpr hx) (Real.cosh_pos x)

/-! ### Part 1: Lobachevsky's angle of parallelism `Π(x)` (p. 296) -/

/-- Lobachevsky's angle of parallelism `Π(x)` (written `x'` in the 1837 paper, p. 296),
defined for all `x : ℝ` by `Π(x) = 2 arctan(e^(-x))`, equivalently `cot(Π(x)/2) = e^x`. -/
noncomputable def angleOfParallelism (x : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (-x))

/-- `Π(0) = π / 2`. -/
theorem angleOfParallelism_zero : angleOfParallelism 0 = π / 2 := by
  unfold angleOfParallelism
  simp [Real.arctan_one]
  ring

/-- `0 < Π(x)` for all `x : ℝ`. -/
theorem angleOfParallelism_pos (x : ℝ) : 0 < angleOfParallelism x := by
  unfold angleOfParallelism
  have h : 0 < Real.arctan (Real.exp (-x)) := by
    rw [← Real.arctan_zero]
    exact Real.arctan_strictMono (Real.exp_pos (-x))
  linarith

/-- `Π(x) < π` for all `x : ℝ`. -/
theorem angleOfParallelism_lt_pi (x : ℝ) : angleOfParallelism x < π := by
  unfold angleOfParallelism
  have h : Real.arctan (Real.exp (-x)) < π / 2 := Real.arctan_lt_pi_div_two _
  linarith

/-- For every positive length `x > 0`, `0 < Π(x) < π / 2` (p. 296). -/
theorem angleOfParallelism_pos_lt {x : ℝ} (hx : 0 < x) :
    0 < angleOfParallelism x ∧ angleOfParallelism x < π / 2 := by
  refine ⟨angleOfParallelism_pos x, ?_⟩
  unfold angleOfParallelism
  have h1 : Real.exp (-x) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h2 : Real.arctan (Real.exp (-x)) < Real.arctan 1 := Real.arctan_strictMono h1
  rw [Real.arctan_one] at h2
  linarith

/-- `Π(x)` is strictly decreasing on `ℝ`. -/
theorem angleOfParallelism_strictAnti : StrictAnti angleOfParallelism := by
  intro x y hxy
  unfold angleOfParallelism
  have h1 : Real.exp (-y) < Real.exp (-x) := Real.exp_strictMono (by linarith)
  have h2 : Real.arctan (Real.exp (-y)) < Real.arctan (Real.exp (-x)) := Real.arctan_strictMono h1
  linarith

/-- Reflection identity for negative distances: `Π(-x) + Π(x) = π`. -/
theorem angleOfParallelism_neg (x : ℝ) :
    angleOfParallelism (-x) + angleOfParallelism x = π := by
  unfold angleOfParallelism
  have h : Real.exp (- -x) = (Real.exp (-x))⁻¹ := by
    rw [neg_neg, Real.exp_neg, inv_inv]
  rw [h, Real.arctan_inv_of_pos (Real.exp_pos (-x))]
  ring

/-- As `x → +∞`, the angle of parallelism tends to `0`. -/
theorem angleOfParallelism_tendsto_zero :
    Tendsto angleOfParallelism atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have h2 : Tendsto (fun x : ℝ ↦ Real.arctan (Real.exp (-x))) atTop (𝓝 (Real.arctan 0)) :=
    (Real.continuous_arctan.tendsto 0).comp h1
  rw [Real.arctan_zero] at h2
  have h3 : Tendsto (fun x : ℝ ↦ 2 * Real.arctan (Real.exp (-x))) atTop (𝓝 0) := by
    simpa using h2.const_mul (2 : ℝ)
  exact h3

/-- Fundamental half-angle tangent formula: `tan (Π(x) / 2) = e^(-x)`. -/
theorem tan_half_angleOfParallelism (x : ℝ) :
    Real.tan (angleOfParallelism x / 2) = Real.exp (-x) := by
  unfold angleOfParallelism
  have h : 2 * Real.arctan (Real.exp (-x)) / 2 = Real.arctan (Real.exp (-x)) := by ring
  rw [h, Real.tan_arctan]

/-- Lobachevsky's third defining identity (p. 296): `cot (Π(x) / 2) = e^x`. -/
theorem cot_half_angleOfParallelism (x : ℝ) :
    (Real.tan (angleOfParallelism x / 2))⁻¹ = Real.exp x := by
  rw [tan_half_angleOfParallelism, Real.exp_neg, inv_inv]

/-- Lobachevsky's first defining identity (p. 296): `sin Π(x) = 2 e^x / (e^(2x) + 1)`. -/
theorem sin_angleOfParallelism_exp (x : ℝ) :
    Real.sin (angleOfParallelism x) = 2 * Real.exp x / (Real.exp (2 * x) + 1) := by
  unfold angleOfParallelism
  rw [Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan]
  have hpos : 0 < 1 + Real.exp (-x) ^ 2 := by positivity
  have hsq : √(1 + Real.exp (-x) ^ 2) * √(1 + Real.exp (-x) ^ 2) = 1 + Real.exp (-x) ^ 2 :=
    Real.mul_self_sqrt hpos.le
  have hcalc :
      2 * (Real.exp (-x) / √(1 + Real.exp (-x) ^ 2)) * (1 / √(1 + Real.exp (-x) ^ 2)) =
        2 * Real.exp (-x) / (1 + Real.exp (-x) ^ 2) := by
    rw [mul_assoc, div_mul_div_comm, hsq]
    ring
  rw [hcalc]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [h2x, hneg]
  have hd1 : 1 + (Real.exp x)⁻¹ ^ 2 ≠ 0 := by positivity
  have hd2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  field_simp

/-- Hyperbolic-trigonometric dictionary: `sin Π(x) = 1 / cosh x`. -/
theorem sin_angleOfParallelism (x : ℝ) :
    Real.sin (angleOfParallelism x) = 1 / Real.cosh x := by
  rw [sin_angleOfParallelism_exp, Real.cosh_eq]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [h2x, hneg]
  have hd1 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  have hd2 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp

/-- Lobachevsky's second defining identity (p. 296):
`cos Π(x) = (e^(2x) - 1) / (e^(2x) + 1)`. -/
theorem cos_angleOfParallelism_exp (x : ℝ) :
    Real.cos (angleOfParallelism x) = (Real.exp (2 * x) - 1) / (Real.exp (2 * x) + 1) := by
  unfold angleOfParallelism
  rw [Real.cos_two_mul', Real.cos_arctan, Real.sin_arctan]
  have hpos : 0 < 1 + Real.exp (-x) ^ 2 := by positivity
  have hsq : √(1 + Real.exp (-x) ^ 2) ^ 2 = 1 + Real.exp (-x) ^ 2 := Real.sq_sqrt hpos.le
  rw [div_pow, div_pow, hsq, one_pow, ← sub_div]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [h2x, hneg]
  have hd1 : 1 + (Real.exp x)⁻¹ ^ 2 ≠ 0 := by positivity
  have hd2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  field_simp

/-- Hyperbolic-trigonometric dictionary: `cos Π(x) = tanh x`. -/
theorem cos_angleOfParallelism (x : ℝ) :
    Real.cos (angleOfParallelism x) = Real.tanh x := by
  rw [cos_angleOfParallelism_exp, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [h2x, hneg]
  have hd1 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  have hd2 : Real.exp x + (Real.exp x)⁻¹ ≠ 0 := by positivity
  field_simp

/-- Hyperbolic-trigonometric dictionary: `tan Π(x) = 1 / sinh x`. -/
theorem tan_angleOfParallelism (x : ℝ) :
    Real.tan (angleOfParallelism x) = 1 / Real.sinh x := by
  rw [Real.tan_eq_sin_div_cos, sin_angleOfParallelism, cos_angleOfParallelism,
    Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  by_cases hs : Real.sinh x = 0
  · simp [hs]
  · field_simp

/-- Hyperbolic-trigonometric dictionary: `cot Π(x) = sinh x`. -/
theorem cot_angleOfParallelism (x : ℝ) :
    (Real.tan (angleOfParallelism x))⁻¹ = Real.sinh x := by
  rw [tan_angleOfParallelism, one_div, inv_inv]

/-- Differential relation used throughout pp. 304–318: `d/dx Π(x) = -sin Π(x)`,
equivalently `dx = -dx' / sin x'`. -/
theorem deriv_angleOfParallelism (x : ℝ) :
    HasDerivAt angleOfParallelism (-Real.sin (angleOfParallelism x)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-x)) x := by
    have hcomp := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    convert hcomp using 1
    · ext t; rfl
    · ring
  have h2 : HasDerivAt angleOfParallelism
      (2 * ((1 + Real.exp (-x) ^ 2)⁻¹ * (-Real.exp (-x)))) x := by
    have hat := (Real.hasDerivAt_arctan (Real.exp (-x))).comp x h1
    have hmul := hat.const_mul (2 : ℝ)
    convert hmul using 1
    · ext t; rfl
    · simp
  convert h2 using 1
  rw [sin_angleOfParallelism_exp]
  have h2x : Real.exp (2 * x) = Real.exp x * Real.exp x := by rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
  have hexp_ne : Real.exp x ≠ 0 := (Real.exp_pos x).ne'
  rw [h2x, hneg]
  have hd1 : 1 + (Real.exp x)⁻¹ ^ 2 ≠ 0 := by positivity
  have hd2 : Real.exp x * Real.exp x + 1 ≠ 0 := by positivity
  field_simp

/-- Multiplicative functional equation for the angle of parallelism:
`tan(Π(x + y) / 2) = tan(Π(x) / 2) * tan(Π(y) / 2)`. -/
theorem tan_half_angleOfParallelism_add (x y : ℝ) :
    Real.tan (angleOfParallelism (x + y) / 2) =
      Real.tan (angleOfParallelism x / 2) * Real.tan (angleOfParallelism y / 2) := by
  rw [tan_half_angleOfParallelism, tan_half_angleOfParallelism, tan_half_angleOfParallelism,
    neg_add, Real.exp_add]

/-- Lobachevsky's addition formula for `cos Π`:
`cos Π(x + y) = (cos Π(x) + cos Π(y)) / (1 + cos Π(x) * cos Π(y))`. -/
theorem cos_angleOfParallelism_add (x y : ℝ) :
    Real.cos (angleOfParallelism (x + y)) =
      (Real.cos (angleOfParallelism x) + Real.cos (angleOfParallelism y)) /
        (1 + Real.cos (angleOfParallelism x) * Real.cos (angleOfParallelism y)) := by
  rw [cos_angleOfParallelism, cos_angleOfParallelism, cos_angleOfParallelism,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh,
    Real.sinh_add, Real.cosh_add]
  have hcx : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcy : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hcxy : Real.cosh x * Real.cosh y + Real.sinh x * Real.sinh y ≠ 0 := by
    rw [← Real.cosh_add]; exact (Real.cosh_pos (x + y)).ne'
  field_simp

/-! ### Part 2: Hyperboloid model `ℍ²` and the hyperbolic metric -/

/-- Points of Minkowski 3-space `ℝ^(2,1)` with coordinates `(x, y, t)`. -/
@[ext]
structure Minkowski3 where
  x : ℝ
  y : ℝ
  t : ℝ

/-- The Minkowski bilinear form `⟨u, v⟩_M = u_x v_x + u_y v_y - u_t v_t`. -/
def minkowskiInner (u v : Minkowski3) : ℝ :=
  u.x * v.x + u.y * v.y - u.t * v.t

/-- The `3 × 3` determinant of three vectors in `ℝ^(2,1)`. -/
def minkowskiDet (u v w : Minkowski3) : ℝ :=
  u.x * (v.y * w.t - v.t * w.y) - u.y * (v.x * w.t - v.t * w.x) + u.t * (v.x * w.y - v.y * w.x)

lemma minkowskiInner_comm (u v : Minkowski3) : minkowskiInner u v = minkowskiInner v u := by
  unfold minkowskiInner; ring

/-- Upper sheet of the two-sheeted hyperboloid `ℍ² = {(x, y, t) | t² - x² - y² = 1, t > 0}`. -/
@[ext]
structure H2Point where
  pt : Minkowski3
  on_sheet : pt.t ^ 2 - pt.x ^ 2 - pt.y ^ 2 = 1
  t_pos : 0 < pt.t

lemma H2Point.minkowskiInner_self (u : H2Point) : minkowskiInner u.pt u.pt = -1 := by
  unfold minkowskiInner
  linarith [u.on_sheet]

lemma H2Point.one_le_t (u : H2Point) : 1 ≤ u.pt.t := by
  have h1 : 1 ≤ u.pt.t ^ 2 := by nlinarith [u.on_sheet, sq_nonneg u.pt.x, sq_nonneg u.pt.y]
  nlinarith [u.t_pos]

/-- Reverse Cauchy–Schwarz inequality on the upper hyperboloid sheet:
`1 ≤ -⟨u, v⟩_M` for all `u, v ∈ ℍ²`. -/
theorem one_le_neg_minkowskiInner (u v : H2Point) :
    1 ≤ -minkowskiInner u.pt v.pt := by
  unfold minkowskiInner
  have hut : 1 ≤ u.pt.t := u.one_le_t
  have hvt : 1 ≤ v.pt.t := v.one_le_t
  have hprod : 0 ≤ u.pt.t * v.pt.t - 1 := by nlinarith
  have hcs : (u.pt.x * v.pt.x + u.pt.y * v.pt.y) ^ 2 ≤
      (u.pt.x ^ 2 + u.pt.y ^ 2) * (v.pt.x ^ 2 + v.pt.y ^ 2) := by
    nlinarith [sq_nonneg (u.pt.x * v.pt.y - u.pt.y * v.pt.x)]
  have hu2 : u.pt.x ^ 2 + u.pt.y ^ 2 = u.pt.t ^ 2 - 1 := by linarith [u.on_sheet]
  have hv2 : v.pt.x ^ 2 + v.pt.y ^ 2 = v.pt.t ^ 2 - 1 := by linarith [v.on_sheet]
  rw [hu2, hv2] at hcs
  have hid : (u.pt.t ^ 2 - 1) * (v.pt.t ^ 2 - 1) ≤ (u.pt.t * v.pt.t - 1) ^ 2 := by
    nlinarith [sq_nonneg (u.pt.t - v.pt.t)]
  have hsq : (u.pt.x * v.pt.x + u.pt.y * v.pt.y) ^ 2 ≤ (u.pt.t * v.pt.t - 1) ^ 2 :=
    hcs.trans hid
  nlinarith

/-- Equality in the reverse Cauchy–Schwarz inequality holds iff `u = v`. -/
theorem neg_minkowskiInner_eq_one_iff (u v : H2Point) :
    -minkowskiInner u.pt v.pt = 1 ↔ u = v := by
  constructor
  · intro h
    unfold minkowskiInner at h
    have hu2 : u.pt.x ^ 2 + u.pt.y ^ 2 = u.pt.t ^ 2 - 1 := by linarith [u.on_sheet]
    have hv2 : v.pt.x ^ 2 + v.pt.y ^ 2 = v.pt.t ^ 2 - 1 := by linarith [v.on_sheet]
    have hdot : u.pt.x * v.pt.x + u.pt.y * v.pt.y = u.pt.t * v.pt.t - 1 := by linarith
    have hid : (u.pt.t - v.pt.t) ^ 2 + (u.pt.x * v.pt.y - u.pt.y * v.pt.x) ^ 2 = 0 := by
      have h1 : (u.pt.t * v.pt.t - 1) ^ 2 - (u.pt.t ^ 2 - 1) * (v.pt.t ^ 2 - 1) =
          (u.pt.t - v.pt.t) ^ 2 := by ring
      have h2 : (u.pt.x ^ 2 + u.pt.y ^ 2) * (v.pt.x ^ 2 + v.pt.y ^ 2) -
          (u.pt.x * v.pt.x + u.pt.y * v.pt.y) ^ 2 =
          (u.pt.x * v.pt.y - u.pt.y * v.pt.x) ^ 2 := by ring
      rw [hu2, hv2, hdot] at h2
      linarith
    have ht : u.pt.t = v.pt.t := by
      have : (u.pt.t - v.pt.t) ^ 2 = 0 := by
        nlinarith [sq_nonneg (u.pt.x * v.pt.y - u.pt.y * v.pt.x)]
      nlinarith
    have hxy : (u.pt.x - v.pt.x) ^ 2 + (u.pt.y - v.pt.y) ^ 2 = 0 := by
      have : (u.pt.x - v.pt.x) ^ 2 + (u.pt.y - v.pt.y) ^ 2 =
          (u.pt.x ^ 2 + u.pt.y ^ 2) + (v.pt.x ^ 2 + v.pt.y ^ 2) -
          2 * (u.pt.x * v.pt.x + u.pt.y * v.pt.y) := by ring
      rw [hu2, hv2, hdot, ht] at this
      linarith
    have hx : u.pt.x = v.pt.x := by nlinarith [sq_nonneg (u.pt.y - v.pt.y)]
    have hy : u.pt.y = v.pt.y := by nlinarith [sq_nonneg (u.pt.x - v.pt.x)]
    ext <;> assumption
  · rintro rfl
    rw [u.minkowskiInner_self]
    ring

/-- The hyperbolic distance `d(u, v) = arcosh(-⟨u, v⟩_M)` on the hyperboloid `ℍ²`. -/
noncomputable def hypDist (u v : H2Point) : ℝ :=
  Real.arcosh (-minkowskiInner u.pt v.pt)

theorem cosh_hypDist (u v : H2Point) :
    Real.cosh (hypDist u v) = -minkowskiInner u.pt v.pt :=
  Real.cosh_arcosh (one_le_neg_minkowskiInner u v)

theorem hypDist_nonneg (u v : H2Point) : 0 ≤ hypDist u v :=
  Real.arcosh_nonneg (one_le_neg_minkowskiInner u v)

theorem hypDist_self (u : H2Point) : hypDist u u = 0 := by
  unfold hypDist
  rw [u.minkowskiInner_self, neg_neg, Real.arcosh_zero]

theorem hypDist_comm (u v : H2Point) : hypDist u v = hypDist v u := by
  unfold hypDist
  rw [minkowskiInner_comm]

theorem hypDist_eq_zero_iff (u v : H2Point) : hypDist u v = 0 ↔ u = v := by
  unfold hypDist
  rw [Real.arcosh_eq_zero_iff (one_le_neg_minkowskiInner u v), neg_minkowskiInner_eq_one_iff]

theorem hypDist_pos_of_ne {u v : H2Point} (h : u ≠ v) : 0 < hypDist u v := by
  have hge := hypDist_nonneg u v
  have hne : hypDist u v ≠ 0 := fun h0 ↦ h ((hypDist_eq_zero_iff u v).mp h0)
  exact lt_of_le_of_ne hge hne.symm

/-- Positive-definiteness of `minkowskiInner` on the tangent plane `T_P ℍ² = P^⊥`. -/
theorem minkowskiInner_tangent_nonneg (P : H2Point) (v : Minkowski3)
    (hperp : minkowskiInner P.pt v = 0) : 0 ≤ minkowskiInner v v := by
  unfold minkowskiInner at hperp ⊢
  have hid : P.pt.t ^ 2 * (v.x ^ 2 + v.y ^ 2 - v.t ^ 2) =
      v.x ^ 2 + v.y ^ 2 + (P.pt.x * v.y - P.pt.y * v.x) ^ 2 := by
    have h1 : P.pt.t * v.t = P.pt.x * v.x + P.pt.y * v.y := by linarith
    have h2 : P.pt.t ^ 2 = 1 + P.pt.x ^ 2 + P.pt.y ^ 2 := by linarith [P.on_sheet]
    calc
      P.pt.t ^ 2 * (v.x ^ 2 + v.y ^ 2 - v.t ^ 2)
          = P.pt.t ^ 2 * (v.x ^ 2 + v.y ^ 2) - (P.pt.t * v.t) ^ 2 := by ring
      _ = (1 + P.pt.x ^ 2 + P.pt.y ^ 2) * (v.x ^ 2 + v.y ^ 2) -
            (P.pt.x * v.x + P.pt.y * v.y) ^ 2 := by rw [h1, h2]
      _ = v.x ^ 2 + v.y ^ 2 + (P.pt.x * v.y - P.pt.y * v.x) ^ 2 := by ring
  have ht2 : 0 < P.pt.t ^ 2 := sq_pos_of_pos P.t_pos
  have hrhs : 0 ≤ v.x ^ 2 + v.y ^ 2 + (P.pt.x * v.y - P.pt.y * v.x) ^ 2 := by positivity
  have hmul : 0 ≤ P.pt.t ^ 2 * (v.x ^ 2 + v.y ^ 2 - v.t ^ 2) := by linarith
  have hmul' : 0 ≤ P.pt.t ^ 2 * (v.x * v.x + v.y * v.y - v.t * v.t) := by
    convert hmul using 2; ring
  exact nonneg_of_mul_nonneg_right hmul' ht2

/-- Cauchy–Schwarz on the tangent plane `T_P ℍ²`: for unit tangent vectors `u, w ∈ P^⊥`,
`|⟨u, w⟩_M| ≤ 1`. -/
theorem minkowskiInner_unit_tangent_abs_le_one (P : H2Point) (u w : Minkowski3)
    (hu : minkowskiInner P.pt u = 0) (hw : minkowskiInner P.pt w = 0)
    (hu1 : minkowskiInner u u = 1) (hw1 : minkowskiInner w w = 1) :
    -1 ≤ minkowskiInner u w ∧ minkowskiInner u w ≤ 1 := by
  have hplus : 0 ≤ minkowskiInner ⟨u.x + w.x, u.y + w.y, u.t + w.t⟩
      ⟨u.x + w.x, u.y + w.y, u.t + w.t⟩ := by
    apply minkowskiInner_tangent_nonneg P
    unfold minkowskiInner at hu hw ⊢; linarith
  have hminus : 0 ≤ minkowskiInner ⟨u.x - w.x, u.y - w.y, u.t - w.t⟩
      ⟨u.x - w.x, u.y - w.y, u.t - w.t⟩ := by
    apply minkowskiInner_tangent_nonneg P
    unfold minkowskiInner at hu hw ⊢; linarith
  unfold minkowskiInner at hu1 hw1 hplus hminus ⊢
  constructor <;> linarith

/-- The unit tangent vector at `P ∈ ℍ²` pointing along the geodesic from `P` to `Q`
(for `P ≠ Q`): `T(P, Q) = (Q - cosh(d(P,Q)) · P) / sinh(d(P,Q))`. -/
noncomputable def unitTangent (P Q : H2Point) : Minkowski3 :=
  let c := Real.cosh (hypDist P Q)
  let s := Real.sinh (hypDist P Q)
  ⟨(Q.pt.x - c * P.pt.x) / s, (Q.pt.y - c * P.pt.y) / s, (Q.pt.t - c * P.pt.t) / s⟩

lemma unitTangent_perp {P Q : H2Point} (h : P ≠ Q) :
    minkowskiInner P.pt (unitTangent P Q) = 0 := by
  have hs : Real.sinh (hypDist P Q) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (hypDist_pos_of_ne h)).ne'
  unfold unitTangent minkowskiInner
  simp only
  have hP := P.minkowskiInner_self
  have hPQ := cosh_hypDist P Q
  unfold minkowskiInner at hP hPQ
  field_simp
  linear_combination -hPQ - Real.cosh (hypDist P Q) * hP + 2 * hPQ

lemma unitTangent_unit {P Q : H2Point} (h : P ≠ Q) :
    minkowskiInner (unitTangent P Q) (unitTangent P Q) = 1 := by
  have hs : Real.sinh (hypDist P Q) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (hypDist_pos_of_ne h)).ne'
  unfold unitTangent minkowskiInner
  simp only
  have hP := P.minkowskiInner_self
  have hQ := Q.minkowskiInner_self
  have hPQ := cosh_hypDist P Q
  have hch : Real.cosh (hypDist P Q) ^ 2 - Real.sinh (hypDist P Q) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  unfold minkowskiInner at hP hQ hPQ
  field_simp
  linear_combination hQ - 2 * Real.cosh (hypDist P Q) * hPQ +
    Real.cosh (hypDist P Q) ^ 2 * hP + hch

/-- Inner product of two unit tangent vectors at `C` pointing to `A` and `B`:
`⟨T(C, A), T(C, B)⟩_M = (cosh a cosh b - cosh c) / (sinh a sinh b)`. -/
theorem minkowskiInner_unitTangent {A B C : H2Point} (hAC : A ≠ C) (hBC : B ≠ C) :
    minkowskiInner (unitTangent C A) (unitTangent C B) =
      (Real.cosh (hypDist B C) * Real.cosh (hypDist C A) - Real.cosh (hypDist A B)) /
        (Real.sinh (hypDist B C) * Real.sinh (hypDist C A)) := by
  have hsa : Real.sinh (hypDist B C) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (hypDist_pos_of_ne hBC)).ne'
  have hsb : Real.sinh (hypDist C A) ≠ 0 :=
    (Real.sinh_pos_iff.mpr (hypDist_pos_of_ne hAC.symm)).ne'
  unfold unitTangent minkowskiInner
  simp only
  have hC := C.minkowskiInner_self
  have hAB := cosh_hypDist A B
  have hCA := cosh_hypDist C A
  have hCB := cosh_hypDist C B
  have hBC_comm : hypDist B C = hypDist C B := hypDist_comm B C
  unfold minkowskiInner at hC hAB hCA hCB
  rw [hBC_comm] at hsa ⊢
  field_simp
  linear_combination hAB - Real.cosh (hypDist C A) * hCB -
    Real.cosh (hypDist C B) * hCA + Real.cosh (hypDist C A) * Real.cosh (hypDist C B) * hC

/-- The hyperbolic triangle inequality on `ℍ²`: `d(u, w) ≤ d(u, v) + d(v, w)`. -/
theorem hypDist_triangle (u v w : H2Point) :
    hypDist u w ≤ hypDist u v + hypDist v w := by
  by_cases huv : u = v
  · subst huv; rw [hypDist_self, zero_add]
  by_cases hvw : v = w
  · subst hvw; rw [hypDist_self, add_zero]
  have huv' : u ≠ v := huv
  have hvw' : v ≠ w := hvw
  have hcs := minkowskiInner_unit_tangent_abs_le_one v (unitTangent v u) (unitTangent v w)
    (unitTangent_perp huv'.symm) (unitTangent_perp hvw')
    (unitTangent_unit huv'.symm) (unitTangent_unit hvw')
  have hinner := minkowskiInner_unitTangent huv' hvw'.symm
  have hge : -1 ≤ (Real.cosh (hypDist w v) * Real.cosh (hypDist v u) - Real.cosh (hypDist u w)) /
      (Real.sinh (hypDist w v) * Real.sinh (hypDist v u)) := by
    rw [← hinner]; exact hcs.1
  have hsa : 0 < Real.sinh (hypDist w v) :=
    Real.sinh_pos_iff.mpr (hypDist_pos_of_ne hvw'.symm)
  have hsb : 0 < Real.sinh (hypDist v u) :=
    Real.sinh_pos_iff.mpr (hypDist_pos_of_ne huv'.symm)
  have hprod : 0 < Real.sinh (hypDist w v) * Real.sinh (hypDist v u) := mul_pos hsa hsb
  rw [le_div_iff₀ hprod] at hge
  have hcosh : Real.cosh (hypDist u w) ≤ Real.cosh (hypDist u v + hypDist v w) := by
    rw [Real.cosh_add, hypDist_comm u v, hypDist_comm v w]
    linarith
  have hpos1 : 0 < Real.cosh (hypDist u w) := Real.cosh_pos _
  have hpos2 : 0 < Real.cosh (hypDist u v + hypDist v w) := Real.cosh_pos _
  have hnn1 : 0 ≤ hypDist u w := hypDist_nonneg u w
  have hnn2 : 0 ≤ hypDist u v + hypDist v w := add_nonneg (hypDist_nonneg u v) (hypDist_nonneg v w)
  rw [← Real.arcosh_cosh hnn1, ← Real.arcosh_cosh hnn2]
  exact (Real.arcosh_le_arcosh hpos1 hpos2).mpr hcosh

/-- The Gram determinant identity in `ℝ^(2,1)`:
`(det(A, B, C))² = 1 + 2 cosh a cosh b cosh c - cosh² a - cosh² b - cosh² c`. -/
theorem minkowskiDet_sq (A B C : H2Point) :
    minkowskiDet A.pt B.pt C.pt ^ 2 =
      1 + 2 * Real.cosh (hypDist B C) * Real.cosh (hypDist C A) * Real.cosh (hypDist A B) -
        Real.cosh (hypDist B C) ^ 2 - Real.cosh (hypDist C A) ^ 2 -
        Real.cosh (hypDist A B) ^ 2 := by
  rw [cosh_hypDist B C, cosh_hypDist C A, cosh_hypDist A B]
  have hA := A.on_sheet
  have hB := B.on_sheet
  have hC := C.on_sheet
  unfold minkowskiDet minkowskiInner
  set ax := A.pt.x; set ay := A.pt.y; set at_ := A.pt.t
  set bx := B.pt.x; set by_ := B.pt.y; set bt := B.pt.t
  set cx := C.pt.x; set cy := C.pt.y; set ct := C.pt.t
  have hpoly :
      (ax * (by_ * ct - bt * cy) - ay * (bx * ct - bt * cx) + at_ * (bx * cy - by_ * cx)) ^ 2 =
      (at_ ^ 2 - ax ^ 2 - ay ^ 2) * (bt ^ 2 - bx ^ 2 - by_ ^ 2) * (ct ^ 2 - cx ^ 2 - cy ^ 2) +
      2 * (-(bx * cx + by_ * cy - bt * ct)) * (-(cx * ax + cy * ay - ct * at_)) *
          (-(ax * bx + ay * by_ - at_ * bt)) -
      (at_ ^ 2 - ax ^ 2 - ay ^ 2) * (-(bx * cx + by_ * cy - bt * ct)) ^ 2 -
      (bt ^ 2 - bx ^ 2 - by_ ^ 2) * (-(cx * ax + cy * ay - ct * at_)) ^ 2 -
      (ct ^ 2 - cx ^ 2 - cy ^ 2) * (-(ax * bx + ay * by_ - at_ * bt)) ^ 2 := by
    ring
  rw [hpoly, hA, hB, hC]
  ring

/-! ### Part 3: Hyperbolic triangles and Lobachevsky's fundamental equations (1.)–(13.) -/

/-- A non-degenerate hyperbolic triangle in `ℍ²` with vertices `A, B, C`
(non-collinearity is `minkowskiDet A B C ≠ 0`). -/
structure HypTriangle where
  A : H2Point
  B : H2Point
  C : H2Point
  nondeg : minkowskiDet A.pt B.pt C.pt ≠ 0

namespace HypTriangle

/-- Side length `a = d(B, C)` opposite vertex `A`. -/
noncomputable def sideA (T : HypTriangle) : ℝ := hypDist T.B T.C
/-- Side length `b = d(C, A)` opposite vertex `B`. -/
noncomputable def sideB (T : HypTriangle) : ℝ := hypDist T.C T.A
/-- Side length `c = d(A, B)` opposite vertex `C`. -/
noncomputable def sideC (T : HypTriangle) : ℝ := hypDist T.A T.B

/-- Interior angle `α` at vertex `A`, defined via the Minkowski inner product of
unit tangent vectors `T(A, B)` and `T(A, C)` in `T_A ℍ²`. -/
noncomputable def angleA (T : HypTriangle) : ℝ :=
  Real.arccos (minkowskiInner (unitTangent T.A T.B) (unitTangent T.A T.C))

/-- Interior angle `β` at vertex `B`. -/
noncomputable def angleB (T : HypTriangle) : ℝ :=
  Real.arccos (minkowskiInner (unitTangent T.B T.C) (unitTangent T.B T.A))

/-- Interior angle `γ` at vertex `C`. -/
noncomputable def angleC (T : HypTriangle) : ℝ :=
  Real.arccos (minkowskiInner (unitTangent T.C T.A) (unitTangent T.C T.B))

lemma B_ne_C (T : HypTriangle) : T.B ≠ T.C := by
  intro h; apply T.nondeg; rw [h]; unfold minkowskiDet; ring

lemma C_ne_A (T : HypTriangle) : T.C ≠ T.A := by
  intro h; apply T.nondeg; rw [h]; unfold minkowskiDet; ring

lemma A_ne_B (T : HypTriangle) : T.A ≠ T.B := by
  intro h; apply T.nondeg; rw [h]; unfold minkowskiDet; ring

theorem sideA_pos (T : HypTriangle) : 0 < T.sideA := hypDist_pos_of_ne T.B_ne_C
theorem sideB_pos (T : HypTriangle) : 0 < T.sideB := hypDist_pos_of_ne T.C_ne_A
theorem sideC_pos (T : HypTriangle) : 0 < T.sideC := hypDist_pos_of_ne T.A_ne_B

theorem cos_angleC (T : HypTriangle) :
    Real.cos T.angleC =
      (Real.cosh T.sideA * Real.cosh T.sideB - Real.cosh T.sideC) /
        (Real.sinh T.sideA * Real.sinh T.sideB) := by
  unfold angleC sideA sideB sideC
  have hcs := minkowskiInner_unit_tangent_abs_le_one T.C
    (unitTangent T.C T.A) (unitTangent T.C T.B)
    (unitTangent_perp T.C_ne_A) (unitTangent_perp T.B_ne_C.symm)
    (unitTangent_unit T.C_ne_A) (unitTangent_unit T.B_ne_C.symm)
  rw [Real.cos_arccos hcs.1 hcs.2, minkowskiInner_unitTangent T.C_ne_A.symm T.B_ne_C]

theorem cos_angleA (T : HypTriangle) :
    Real.cos T.angleA =
      (Real.cosh T.sideB * Real.cosh T.sideC - Real.cosh T.sideA) /
        (Real.sinh T.sideB * Real.sinh T.sideC) := by
  unfold angleA sideA sideB sideC
  have hcs := minkowskiInner_unit_tangent_abs_le_one T.A
    (unitTangent T.A T.B) (unitTangent T.A T.C)
    (unitTangent_perp T.A_ne_B) (unitTangent_perp T.C_ne_A.symm)
    (unitTangent_unit T.A_ne_B) (unitTangent_unit T.C_ne_A.symm)
  rw [Real.cos_arccos hcs.1 hcs.2, minkowskiInner_unitTangent T.A_ne_B.symm T.C_ne_A,
    hypDist_comm T.A T.B, hypDist_comm T.B T.C]

theorem cos_angleB (T : HypTriangle) :
    Real.cos T.angleB =
      (Real.cosh T.sideC * Real.cosh T.sideA - Real.cosh T.sideB) /
        (Real.sinh T.sideC * Real.sinh T.sideA) := by
  unfold angleB sideA sideB sideC
  have hcs := minkowskiInner_unit_tangent_abs_le_one T.B
    (unitTangent T.B T.C) (unitTangent T.B T.A)
    (unitTangent_perp T.B_ne_C) (unitTangent_perp T.A_ne_B.symm)
    (unitTangent_unit T.B_ne_C) (unitTangent_unit T.A_ne_B.symm)
  rw [Real.cos_arccos hcs.1 hcs.2, minkowskiInner_unitTangent T.B_ne_C.symm T.A_ne_B,
    hypDist_comm T.B T.C, hypDist_comm T.C T.A]

/-- First Hyperbolic Law of Cosines for angle `γ`:
`cosh c = cosh a cosh b - sinh a sinh b cos γ`. -/
theorem law_of_cosines (T : HypTriangle) :
    Real.cosh T.sideC =
      Real.cosh T.sideA * Real.cosh T.sideB -
        Real.sinh T.sideA * Real.sinh T.sideB * Real.cos T.angleC := by
  rw [cos_angleC]
  have hsa : Real.sinh T.sideA ≠ 0 := (Real.sinh_pos_iff.mpr T.sideA_pos).ne'
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  field_simp
  ring

/-- First Hyperbolic Law of Cosines for angle `α`:
`cosh a = cosh b cosh c - sinh b sinh c cos α`. -/
theorem law_of_cosines_A (T : HypTriangle) :
    Real.cosh T.sideA =
      Real.cosh T.sideB * Real.cosh T.sideC -
        Real.sinh T.sideB * Real.sinh T.sideC * Real.cos T.angleA := by
  rw [cos_angleA]
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  field_simp
  ring

/-- First Hyperbolic Law of Cosines for angle `β`:
`cosh b = cosh c cosh a - sinh c sinh a cos β`. -/
theorem law_of_cosines_B (T : HypTriangle) :
    Real.cosh T.sideB =
      Real.cosh T.sideC * Real.cosh T.sideA -
        Real.sinh T.sideC * Real.sinh T.sideA * Real.cos T.angleB := by
  rw [cos_angleB]
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  have hsa : Real.sinh T.sideA ≠ 0 := (Real.sinh_pos_iff.mpr T.sideA_pos).ne'
  field_simp
  ring

/-- Determinant–sine identity: `sinh a * sinh b * sin γ = |det(A, B, C)|`. -/
theorem sinh_mul_sinh_mul_sin_angleC (T : HypTriangle) :
    Real.sinh T.sideA * Real.sinh T.sideB * Real.sin T.angleC =
      |minkowskiDet T.A.pt T.B.pt T.C.pt| := by
  have hsin_nn : 0 ≤ Real.sin T.angleC := Real.sin_nonneg_of_mem_Icc
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsa : 0 < Real.sinh T.sideA := Real.sinh_pos_iff.mpr T.sideA_pos
  have hsb : 0 < Real.sinh T.sideB := Real.sinh_pos_iff.mpr T.sideB_pos
  have hlhs_nn : 0 ≤ Real.sinh T.sideA * Real.sinh T.sideB * Real.sin T.angleC := by positivity
  rw [← sq_eq_sq₀ hlhs_nn (abs_nonneg _), sq_abs]
  have hdet := minkowskiDet_sq T.A T.B T.C
  have hlaw := T.law_of_cosines
  have hsc2 : Real.sin T.angleC ^ 2 = 1 - Real.cos T.angleC ^ 2 := Real.sin_sq _
  have hca : Real.sinh T.sideA ^ 2 = Real.cosh T.sideA ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq T.sideA]
  have hcb : Real.sinh T.sideB ^ 2 = Real.cosh T.sideB ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq T.sideB]
  have hmul_cos : Real.sinh T.sideA * Real.sinh T.sideB * Real.cos T.angleC =
      Real.cosh T.sideA * Real.cosh T.sideB - Real.cosh T.sideC := by linarith
  calc
    (Real.sinh T.sideA * Real.sinh T.sideB * Real.sin T.angleC) ^ 2
        = Real.sinh T.sideA ^ 2 * Real.sinh T.sideB ^ 2 -
            (Real.sinh T.sideA * Real.sinh T.sideB * Real.cos T.angleC) ^ 2 := by
          rw [mul_pow, mul_pow, hsc2]; ring
    _ = (Real.cosh T.sideA ^ 2 - 1) * (Real.cosh T.sideB ^ 2 - 1) -
          (Real.cosh T.sideA * Real.cosh T.sideB - Real.cosh T.sideC) ^ 2 := by
          rw [hca, hcb, hmul_cos]
    _ = minkowskiDet T.A.pt T.B.pt T.C.pt ^ 2 := by
          rw [hdet]; unfold sideA sideB sideC; ring

/-- Determinant–sine identity for angle `α`: `sinh b * sinh c * sin α = |det(A, B, C)|`. -/
theorem sinh_mul_sinh_mul_sin_angleA (T : HypTriangle) :
    Real.sinh T.sideB * Real.sinh T.sideC * Real.sin T.angleA =
      |minkowskiDet T.A.pt T.B.pt T.C.pt| := by
  have hsin_nn : 0 ≤ Real.sin T.angleA := Real.sin_nonneg_of_mem_Icc
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsb : 0 < Real.sinh T.sideB := Real.sinh_pos_iff.mpr T.sideB_pos
  have hsc : 0 < Real.sinh T.sideC := Real.sinh_pos_iff.mpr T.sideC_pos
  have hlhs_nn : 0 ≤ Real.sinh T.sideB * Real.sinh T.sideC * Real.sin T.angleA := by positivity
  rw [← sq_eq_sq₀ hlhs_nn (abs_nonneg _), sq_abs]
  have hdet := minkowskiDet_sq T.A T.B T.C
  have hlaw := T.law_of_cosines_A
  have hsc2 : Real.sin T.angleA ^ 2 = 1 - Real.cos T.angleA ^ 2 := Real.sin_sq _
  have hcb : Real.sinh T.sideB ^ 2 = Real.cosh T.sideB ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq T.sideB]
  have hcc : Real.sinh T.sideC ^ 2 = Real.cosh T.sideC ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq T.sideC]
  have hmul_cos : Real.sinh T.sideB * Real.sinh T.sideC * Real.cos T.angleA =
      Real.cosh T.sideB * Real.cosh T.sideC - Real.cosh T.sideA := by linarith
  calc
    (Real.sinh T.sideB * Real.sinh T.sideC * Real.sin T.angleA) ^ 2
        = Real.sinh T.sideB ^ 2 * Real.sinh T.sideC ^ 2 -
            (Real.sinh T.sideB * Real.sinh T.sideC * Real.cos T.angleA) ^ 2 := by
          rw [mul_pow, mul_pow, hsc2]; ring
    _ = (Real.cosh T.sideB ^ 2 - 1) * (Real.cosh T.sideC ^ 2 - 1) -
          (Real.cosh T.sideB * Real.cosh T.sideC - Real.cosh T.sideA) ^ 2 := by
          rw [hcb, hcc, hmul_cos]
    _ = minkowskiDet T.A.pt T.B.pt T.C.pt ^ 2 := by
          rw [hdet]; unfold sideA sideB sideC; ring

/-- Determinant–sine identity for angle `β`: `sinh c * sinh a * sin β = |det(A, B, C)|`. -/
theorem sinh_mul_sinh_mul_sin_angleB (T : HypTriangle) :
    Real.sinh T.sideC * Real.sinh T.sideA * Real.sin T.angleB =
      |minkowskiDet T.A.pt T.B.pt T.C.pt| := by
  have hsin_nn : 0 ≤ Real.sin T.angleB := Real.sin_nonneg_of_mem_Icc
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
  have hsc : 0 < Real.sinh T.sideC := Real.sinh_pos_iff.mpr T.sideC_pos
  have hsa : 0 < Real.sinh T.sideA := Real.sinh_pos_iff.mpr T.sideA_pos
  have hlhs_nn : 0 ≤ Real.sinh T.sideC * Real.sinh T.sideA * Real.sin T.angleB := by positivity
  rw [← sq_eq_sq₀ hlhs_nn (abs_nonneg _), sq_abs]
  have hdet := minkowskiDet_sq T.A T.B T.C
  have hlaw := T.law_of_cosines_B
  have hsc2 : Real.sin T.angleB ^ 2 = 1 - Real.cos T.angleB ^ 2 := Real.sin_sq _
  have hcc : Real.sinh T.sideC ^ 2 = Real.cosh T.sideC ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq T.sideC]
  have hca : Real.sinh T.sideA ^ 2 = Real.cosh T.sideA ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq T.sideA]
  have hmul_cos : Real.sinh T.sideC * Real.sinh T.sideA * Real.cos T.angleB =
      Real.cosh T.sideC * Real.cosh T.sideA - Real.cosh T.sideB := by linarith
  calc
    (Real.sinh T.sideC * Real.sinh T.sideA * Real.sin T.angleB) ^ 2
        = Real.sinh T.sideC ^ 2 * Real.sinh T.sideA ^ 2 -
            (Real.sinh T.sideC * Real.sinh T.sideA * Real.cos T.angleB) ^ 2 := by
          rw [mul_pow, mul_pow, hsc2]; ring
    _ = (Real.cosh T.sideC ^ 2 - 1) * (Real.cosh T.sideA ^ 2 - 1) -
          (Real.cosh T.sideC * Real.cosh T.sideA - Real.cosh T.sideB) ^ 2 := by
          rw [hcc, hca, hmul_cos]
    _ = minkowskiDet T.A.pt T.B.pt T.C.pt ^ 2 := by
          rw [hdet]; unfold sideA sideB sideC; ring

theorem sin_angleA_pos (T : HypTriangle) : 0 < Real.sin T.angleA := by
  have h := T.sinh_mul_sinh_mul_sin_angleA
  have hdet : 0 < |minkowskiDet T.A.pt T.B.pt T.C.pt| := abs_pos.mpr T.nondeg
  have hprod : 0 < Real.sinh T.sideB * Real.sinh T.sideC :=
    mul_pos (Real.sinh_pos_iff.mpr T.sideB_pos) (Real.sinh_pos_iff.mpr T.sideC_pos)
  nlinarith

theorem sin_angleB_pos (T : HypTriangle) : 0 < Real.sin T.angleB := by
  have h := T.sinh_mul_sinh_mul_sin_angleB
  have hdet : 0 < |minkowskiDet T.A.pt T.B.pt T.C.pt| := abs_pos.mpr T.nondeg
  have hprod : 0 < Real.sinh T.sideC * Real.sinh T.sideA :=
    mul_pos (Real.sinh_pos_iff.mpr T.sideC_pos) (Real.sinh_pos_iff.mpr T.sideA_pos)
  nlinarith

theorem sin_angleC_pos (T : HypTriangle) : 0 < Real.sin T.angleC := by
  have h := T.sinh_mul_sinh_mul_sin_angleC
  have hdet : 0 < |minkowskiDet T.A.pt T.B.pt T.C.pt| := abs_pos.mpr T.nondeg
  have hprod : 0 < Real.sinh T.sideA * Real.sinh T.sideB :=
    mul_pos (Real.sinh_pos_iff.mpr T.sideA_pos) (Real.sinh_pos_iff.mpr T.sideB_pos)
  nlinarith

theorem angleA_mem_Ioo (T : HypTriangle) : 0 < T.angleA ∧ T.angleA < π := by
  have h0 : 0 ≤ T.angleA := Real.arccos_nonneg _
  have hpi : T.angleA ≤ π := Real.arccos_le_pi _
  have hs := T.sin_angleA_pos
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne hpi ?_⟩
  · intro heq; rw [← heq, Real.sin_zero] at hs; linarith
  · intro heq; rw [heq, Real.sin_pi] at hs; linarith

theorem angleB_mem_Ioo (T : HypTriangle) : 0 < T.angleB ∧ T.angleB < π := by
  have h0 : 0 ≤ T.angleB := Real.arccos_nonneg _
  have hpi : T.angleB ≤ π := Real.arccos_le_pi _
  have hs := T.sin_angleB_pos
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne hpi ?_⟩
  · intro heq; rw [← heq, Real.sin_zero] at hs; linarith
  · intro heq; rw [heq, Real.sin_pi] at hs; linarith

theorem angleC_mem_Ioo (T : HypTriangle) : 0 < T.angleC ∧ T.angleC < π := by
  have h0 : 0 ≤ T.angleC := Real.arccos_nonneg _
  have hpi : T.angleC ≤ π := Real.arccos_le_pi _
  have hs := T.sin_angleC_pos
  refine ⟨lt_of_le_of_ne h0 ?_, lt_of_le_of_ne hpi ?_⟩
  · intro heq; rw [← heq, Real.sin_zero] at hs; linarith
  · intro heq; rw [heq, Real.sin_pi] at hs; linarith

/-- Strict triangle inequalities for every non-degenerate hyperbolic triangle. -/
theorem side_strict_triangle (T : HypTriangle) :
    T.sideA < T.sideB + T.sideC ∧ T.sideB < T.sideC + T.sideA ∧ T.sideC < T.sideA + T.sideB := by
  have hlt : ∀ {x y z θ : ℝ}, 0 < x → 0 < y → 0 ≤ z → 0 < Real.sin θ →
      Real.cosh z = Real.cosh x * Real.cosh y - Real.sinh x * Real.sinh y * Real.cos θ →
      z < x + y := by
    intro x y z θ hx hy hz hsin hlaw
    have hcos : -1 < Real.cos θ := by
      have hsq := Real.sin_sq_add_cos_sq θ
      nlinarith
    have hprod : 0 < Real.sinh x * Real.sinh y :=
      mul_pos (Real.sinh_pos_iff.mpr hx) (Real.sinh_pos_iff.mpr hy)
    have hcosh : Real.cosh z < Real.cosh (x + y) := by
      rw [Real.cosh_add, hlaw]; nlinarith
    rw [← Real.arcosh_cosh hz, ← Real.arcosh_cosh (by linarith : 0 ≤ x + y)]
    exact (Real.arcosh_lt_arcosh (Real.cosh_pos z) (Real.cosh_pos (x + y))).mpr hcosh
  exact ⟨hlt T.sideB_pos T.sideC_pos T.sideA_pos.le T.sin_angleA_pos T.law_of_cosines_A,
    hlt T.sideC_pos T.sideA_pos T.sideB_pos.le T.sin_angleB_pos T.law_of_cosines_B,
    hlt T.sideA_pos T.sideB_pos T.sideC_pos.le T.sin_angleC_pos T.law_of_cosines⟩

/-- Hyperbolic Law of Sines:
`sinh a / sin α = sinh b / sin β = sinh c / sin γ`. -/
theorem law_of_sines (T : HypTriangle) :
    Real.sinh T.sideA / Real.sin T.angleA = Real.sinh T.sideB / Real.sin T.angleB ∧
      Real.sinh T.sideB / Real.sin T.angleB = Real.sinh T.sideC / Real.sin T.angleC := by
  have hA := T.sinh_mul_sinh_mul_sin_angleA
  have hB := T.sinh_mul_sinh_mul_sin_angleB
  have hC := T.sinh_mul_sinh_mul_sin_angleC
  have hsa : Real.sinh T.sideA ≠ 0 := (Real.sinh_pos_iff.mpr T.sideA_pos).ne'
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  have hα : Real.sin T.angleA ≠ 0 := T.sin_angleA_pos.ne'
  have hβ : Real.sin T.angleB ≠ 0 := T.sin_angleB_pos.ne'
  have hγ : Real.sin T.angleC ≠ 0 := T.sin_angleC_pos.ne'
  constructor
  · field_simp
    have hAB : Real.sinh T.sideB * Real.sinh T.sideC * Real.sin T.angleA =
        Real.sinh T.sideC * Real.sinh T.sideA * Real.sin T.angleB := hA.trans hB.symm
    have hmul : Real.sinh T.sideC *
        (Real.sinh T.sideA * Real.sin T.angleB - Real.sinh T.sideB * Real.sin T.angleA) = 0 := by
      linarith
    have := (mul_eq_zero.mp hmul).resolve_left hsc
    linarith
  · field_simp
    have hBC : Real.sinh T.sideC * Real.sinh T.sideA * Real.sin T.angleB =
        Real.sinh T.sideA * Real.sinh T.sideB * Real.sin T.angleC := hB.trans hC.symm
    have hmul : Real.sinh T.sideA *
        (Real.sinh T.sideB * Real.sin T.angleC - Real.sinh T.sideC * Real.sin T.angleB) = 0 := by
      linarith
    have := (mul_eq_zero.mp hmul).resolve_left hsa
    linarith

/-- Lobachevsky's Eq. (7.) and Eq. (13.1) (pp. 297, 299):
`tan Π(a) * sin α = tan Π(b) * sin β`. -/
theorem lobachevsky_eq7 (T : HypTriangle) :
    Real.tan (angleOfParallelism T.sideA) * Real.sin T.angleA =
      Real.tan (angleOfParallelism T.sideB) * Real.sin T.angleB := by
  rw [tan_angleOfParallelism, tan_angleOfParallelism]
  have h := T.law_of_sines.1
  have hsa : Real.sinh T.sideA ≠ 0 := (Real.sinh_pos_iff.mpr T.sideA_pos).ne'
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  have hα : Real.sin T.angleA ≠ 0 := T.sin_angleA_pos.ne'
  have hβ : Real.sin T.angleB ≠ 0 := T.sin_angleB_pos.ne'
  field_simp at h ⊢
  linarith

/-- Lobachevsky's Eq. (10.) and Eq. (13.2) (pp. 298, 299):
`sin Π(b) * sin Π(c) / sin Π(a) = 1 - cos Π(b) * cos Π(c) * cos α`. -/
theorem lobachevsky_eq10 (T : HypTriangle) :
    Real.sin (angleOfParallelism T.sideB) * Real.sin (angleOfParallelism T.sideC) /
        Real.sin (angleOfParallelism T.sideA) =
      1 - Real.cos (angleOfParallelism T.sideB) * Real.cos (angleOfParallelism T.sideC) *
        Real.cos T.angleA := by
  rw [sin_angleOfParallelism, sin_angleOfParallelism, sin_angleOfParallelism,
    cos_angleOfParallelism, cos_angleOfParallelism,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hca : Real.cosh T.sideA ≠ 0 := (Real.cosh_pos _).ne'
  have hcb : Real.cosh T.sideB ≠ 0 := (Real.cosh_pos _).ne'
  have hcc : Real.cosh T.sideC ≠ 0 := (Real.cosh_pos _).ne'
  have hlaw := T.law_of_cosines_A
  field_simp
  linarith

/-- Lobachevsky's Eq. (11.) and Eq. (13.3) (pp. 298, 299):
`cot β * sin α * sin Π(c) + cos α - cos Π(c) / cos Π(b) = 0`. -/
theorem lobachevsky_eq11 (T : HypTriangle) :
    (Real.cos T.angleB / Real.sin T.angleB) * Real.sin T.angleA *
        Real.sin (angleOfParallelism T.sideC) + Real.cos T.angleA -
      Real.cos (angleOfParallelism T.sideC) / Real.cos (angleOfParallelism T.sideB) = 0 := by
  rw [sin_angleOfParallelism, cos_angleOfParallelism, cos_angleOfParallelism,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hcb : Real.cosh T.sideB ≠ 0 := (Real.cosh_pos _).ne'
  have hcc : Real.cosh T.sideC ≠ 0 := (Real.cosh_pos _).ne'
  have hsa : Real.sinh T.sideA ≠ 0 := (Real.sinh_pos_iff.mpr T.sideA_pos).ne'
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  have hβ : Real.sin T.angleB ≠ 0 := T.sin_angleB_pos.ne'
  have hsin_ratio :
      Real.sin T.angleA / Real.sin T.angleB = Real.sinh T.sideA / Real.sinh T.sideB := by
    have hs := T.law_of_sines.1
    have hα : Real.sin T.angleA ≠ 0 := T.sin_angleA_pos.ne'
    field_simp at hs ⊢
    linarith
  have hrew : (Real.cos T.angleB / Real.sin T.angleB) * Real.sin T.angleA =
      Real.cos T.angleB * (Real.sin T.angleA / Real.sin T.angleB) := by ring
  rw [hrew, hsin_ratio, T.cos_angleB, T.cos_angleA]
  have hch_c : Real.cosh T.sideC ^ 2 - Real.sinh T.sideC ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq T.sideC
  field_simp
  linear_combination Real.cosh T.sideB * hch_c

/-- Second (Dual) Hyperbolic Law of Cosines:
`cos γ = -cos α * cos β + sin α * sin β * cosh c`. -/
theorem dual_law_of_cosines (T : HypTriangle) :
    Real.cos T.angleC =
      -Real.cos T.angleA * Real.cos T.angleB +
        Real.sin T.angleA * Real.sin T.angleB * Real.cosh T.sideC := by
  have hsa : Real.sinh T.sideA ≠ 0 := (Real.sinh_pos_iff.mpr T.sideA_pos).ne'
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  have hA := T.sinh_mul_sinh_mul_sin_angleA
  have hB := T.sinh_mul_sinh_mul_sin_angleB
  have hdet := minkowskiDet_sq T.A T.B T.C
  have hch_c : Real.sinh T.sideC ^ 2 = Real.cosh T.sideC ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq T.sideC]
  have hprod_sin : (Real.sinh T.sideB * Real.sinh T.sideC * Real.sin T.angleA) *
      (Real.sinh T.sideC * Real.sinh T.sideA * Real.sin T.angleB) =
      1 + 2 * Real.cosh T.sideA * Real.cosh T.sideB * Real.cosh T.sideC -
        Real.cosh T.sideA ^ 2 - Real.cosh T.sideB ^ 2 - Real.cosh T.sideC ^ 2 := by
    rw [hA, hB, ← sq, sq_abs, hdet]; unfold sideA sideB sideC; ring
  have hca := T.law_of_cosines_A
  have hcb := T.law_of_cosines_B
  have hcc := T.law_of_cosines
  have hgoal : Real.sinh T.sideA * Real.sinh T.sideB * Real.sinh T.sideC ^ 2 *
      (Real.cos T.angleC -
        (-Real.cos T.angleA * Real.cos T.angleB +
          Real.sin T.angleA * Real.sin T.angleB * Real.cosh T.sideC)) = 0 := by
    calc
      Real.sinh T.sideA * Real.sinh T.sideB * Real.sinh T.sideC ^ 2 *
          (Real.cos T.angleC -
            (-Real.cos T.angleA * Real.cos T.angleB +
              Real.sin T.angleA * Real.sin T.angleB * Real.cosh T.sideC))
          = (Real.sinh T.sideA * Real.sinh T.sideB * Real.cos T.angleC) * Real.sinh T.sideC ^ 2 +
            (Real.sinh T.sideB * Real.sinh T.sideC * Real.cos T.angleA) *
              (Real.sinh T.sideC * Real.sinh T.sideA * Real.cos T.angleB) -
            ((Real.sinh T.sideB * Real.sinh T.sideC * Real.sin T.angleA) *
              (Real.sinh T.sideC * Real.sinh T.sideA * Real.sin T.angleB)) * Real.cosh T.sideC := by
            ring
      _ = (Real.cosh T.sideA * Real.cosh T.sideB - Real.cosh T.sideC) *
            (Real.cosh T.sideC ^ 2 - 1) +
          (Real.cosh T.sideB * Real.cosh T.sideC - Real.cosh T.sideA) *
            (Real.cosh T.sideC * Real.cosh T.sideA - Real.cosh T.sideB) -
          (1 + 2 * Real.cosh T.sideA * Real.cosh T.sideB * Real.cosh T.sideC -
            Real.cosh T.sideA ^ 2 - Real.cosh T.sideB ^ 2 - Real.cosh T.sideC ^ 2) *
            Real.cosh T.sideC := by
            rw [hch_c, hprod_sin]
            have e1 : Real.sinh T.sideA * Real.sinh T.sideB * Real.cos T.angleC =
                Real.cosh T.sideA * Real.cosh T.sideB - Real.cosh T.sideC := by linarith
            have e2 : Real.sinh T.sideB * Real.sinh T.sideC * Real.cos T.angleA =
                Real.cosh T.sideB * Real.cosh T.sideC - Real.cosh T.sideA := by linarith
            have e3 : Real.sinh T.sideC * Real.sinh T.sideA * Real.cos T.angleB =
                Real.cosh T.sideC * Real.cosh T.sideA - Real.cosh T.sideB := by linarith
            rw [e1, e2, e3]
      _ = 0 := by ring
  have hne : Real.sinh T.sideA * Real.sinh T.sideB * Real.sinh T.sideC ^ 2 ≠ 0 := by
    positivity
  have hzero := (mul_eq_zero.mp hgoal).resolve_left hne
  linarith

/-- Cyclic permutation of a hyperbolic triangle `(A, B, C) ↦ (B, C, A)`. -/
def cycle (T : HypTriangle) : HypTriangle where
  A := T.B
  B := T.C
  C := T.A
  nondeg := by
    intro h
    apply T.nondeg
    have : minkowskiDet T.A.pt T.B.pt T.C.pt = minkowskiDet T.B.pt T.C.pt T.A.pt := by
      unfold minkowskiDet; ring
    linarith

lemma cycle_sides (T : HypTriangle) :
    T.cycle.sideA = T.sideB ∧ T.cycle.sideB = T.sideC ∧ T.cycle.sideC = T.sideA :=
  ⟨rfl, rfl, rfl⟩

lemma cycle_angles (T : HypTriangle) :
    T.cycle.angleA = T.angleB ∧ T.cycle.angleB = T.angleC ∧ T.cycle.angleC = T.angleA :=
  ⟨rfl, rfl, rfl⟩

/-- Dual Law of Cosines for angle `α`:
`cos α = -cos β * cos γ + sin β * sin γ * cosh a`. -/
theorem dual_law_of_cosines_A (T : HypTriangle) :
    Real.cos T.angleA =
      -Real.cos T.angleB * Real.cos T.angleC +
        Real.sin T.angleB * Real.sin T.angleC * Real.cosh T.sideA := by
  simpa [cycle_sides, cycle_angles] using T.cycle.dual_law_of_cosines

/-- Dual Law of Cosines for angle `β`:
`cos β = -cos γ * cos α + sin γ * sin α * cosh b`. -/
theorem dual_law_of_cosines_B (T : HypTriangle) :
    Real.cos T.angleB =
      -Real.cos T.angleC * Real.cos T.angleA +
        Real.sin T.angleC * Real.sin T.angleA * Real.cosh T.sideB := by
  simpa [cycle_sides, cycle_angles] using T.cycle.cycle.dual_law_of_cosines

/-- Lobachevsky's Eq. (12.) and Eq. (13.4) (p. 299):
`cos α + cos β * cos γ = sin β * sin γ / sin Π(a)`. -/
theorem lobachevsky_eq12 (T : HypTriangle) :
    Real.cos T.angleA + Real.cos T.angleB * Real.cos T.angleC =
      Real.sin T.angleB * Real.sin T.angleC / Real.sin (angleOfParallelism T.sideA) := by
  rw [sin_angleOfParallelism]
  have hca : Real.cosh T.sideA ≠ 0 := (Real.cosh_pos _).ne'
  field_simp
  linarith [T.dual_law_of_cosines_A]

/-! ### Part 4: Hyperbolic right-triangle laws (Eqs. (1.)–(6.), p. 296) -/

/-- Hyperbolic Pythagorean theorem: for a right triangle (`γ = π/2`),
`cosh c = cosh a * cosh b`. -/
theorem right_pythagorean (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.cosh T.sideC = Real.cosh T.sideA * Real.cosh T.sideB := by
  have h := T.law_of_cosines
  rw [hright, Real.cos_pi_div_two] at h
  linarith

/-- Lobachevsky's Eq. (1.) (p. 296): for a right triangle (`γ = π/2`),
`sin Π(c) = sin Π(a) * sin Π(b)`. -/
theorem lobachevsky_eq1 (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.sin (angleOfParallelism T.sideC) =
      Real.sin (angleOfParallelism T.sideA) * Real.sin (angleOfParallelism T.sideB) := by
  rw [sin_angleOfParallelism, sin_angleOfParallelism, sin_angleOfParallelism,
    T.right_pythagorean hright]
  ring

/-- Right-triangle sine formula: `sin α = sinh a / sinh c`. -/
theorem right_sin_angleA (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.sin T.angleA = Real.sinh T.sideA / Real.sinh T.sideC := by
  have h1 := T.law_of_sines.1
  have h2 := T.law_of_sines.2
  have hAC : Real.sinh T.sideA / Real.sin T.angleA = Real.sinh T.sideC / Real.sin T.angleC :=
    h1.trans h2
  rw [hright, Real.sin_pi_div_two, div_one] at hAC
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  have hα : Real.sin T.angleA ≠ 0 := T.sin_angleA_pos.ne'
  field_simp at hAC ⊢
  linarith

/-- Right-triangle cosine formula: `cos α = tanh b / tanh c`. -/
theorem right_cos_angleA (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.cos T.angleA = Real.tanh T.sideB / Real.tanh T.sideC := by
  rw [T.cos_angleA, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hpyth := T.right_pythagorean hright
  have hca : Real.cosh T.sideA ≠ 0 := (Real.cosh_pos _).ne'
  have hcb : Real.cosh T.sideB ≠ 0 := (Real.cosh_pos _).ne'
  have hcc : Real.cosh T.sideC ≠ 0 := (Real.cosh_pos _).ne'
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  have hch_b : Real.cosh T.sideB ^ 2 - Real.sinh T.sideB ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq T.sideB
  field_simp
  rw [hpyth]
  linear_combination Real.cosh T.sideA * Real.cosh T.sideB * hch_b

/-- Right-triangle tangent formula: `tan α = tanh a / sinh b`. -/
theorem right_tan_angleA (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.tan T.angleA = Real.tanh T.sideA / Real.sinh T.sideB := by
  rw [Real.tan_eq_sin_div_cos, T.right_sin_angleA hright, T.right_cos_angleA hright,
    Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
  have hpyth := T.right_pythagorean hright
  have hca : Real.cosh T.sideA ≠ 0 := (Real.cosh_pos _).ne'
  have hcb : Real.cosh T.sideB ≠ 0 := (Real.cosh_pos _).ne'
  have hcc : Real.cosh T.sideC ≠ 0 := (Real.cosh_pos _).ne'
  have hsb : Real.sinh T.sideB ≠ 0 := (Real.sinh_pos_iff.mpr T.sideB_pos).ne'
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  field_simp
  rw [hpyth]
  ring

/-- Lobachevsky's Eq. (2.) (p. 296): for a right triangle (`γ = π/2`),
`sin Π(c) = tan α * tan β`. -/
theorem lobachevsky_eq2 (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.sin (angleOfParallelism T.sideC) = Real.tan T.angleA * Real.tan T.angleB := by
  have hd := T.dual_law_of_cosines
  rw [hright, Real.cos_pi_div_two] at hd
  rw [sin_angleOfParallelism, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
  have hcosA : 0 < Real.cos T.angleA := by
    rw [T.right_cos_angleA hright]
    exact div_pos (tanh_pos_of_pos T.sideB_pos) (tanh_pos_of_pos T.sideC_pos)
  have hcosB_ne : Real.cos T.angleB ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_add] at hd
    have hpos : 0 < Real.sin T.angleA * Real.sin T.angleB * Real.cosh T.sideC :=
      mul_pos (mul_pos T.sin_angleA_pos T.sin_angleB_pos) (Real.cosh_pos _)
    linarith
  have hcc : Real.cosh T.sideC ≠ 0 := (Real.cosh_pos _).ne'
  have hcosA_ne : Real.cos T.angleA ≠ 0 := hcosA.ne'
  field_simp
  linarith

/-- Lobachevsky's Eq. (3.) (p. 296): `tan Π(c) = tan Π(a) * sin α`. -/
theorem lobachevsky_eq3 (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.tan (angleOfParallelism T.sideC) =
      Real.tan (angleOfParallelism T.sideA) * Real.sin T.angleA := by
  rw [tan_angleOfParallelism, tan_angleOfParallelism, T.right_sin_angleA hright]
  have hsa : Real.sinh T.sideA ≠ 0 := (Real.sinh_pos_iff.mpr T.sideA_pos).ne'
  have hsc : Real.sinh T.sideC ≠ 0 := (Real.sinh_pos_iff.mpr T.sideC_pos).ne'
  field_simp

/-- Lobachevsky's Eq. (4.) (p. 296): `cos Π(b) = cos Π(c) * cos α`. -/
theorem lobachevsky_eq4 (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.cos (angleOfParallelism T.sideB) =
      Real.cos (angleOfParallelism T.sideC) * Real.cos T.angleA := by
  rw [cos_angleOfParallelism, cos_angleOfParallelism, T.right_cos_angleA hright]
  have htc : Real.tanh T.sideC ≠ 0 := (tanh_pos_of_pos T.sideC_pos).ne'
  field_simp

/-- Lobachevsky's Eq. (5.) (p. 296): `tan α = cos Π(a) * tan Π(b)`. -/
theorem lobachevsky_eq5 (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.tan T.angleA =
      Real.cos (angleOfParallelism T.sideA) * Real.tan (angleOfParallelism T.sideB) := by
  rw [cos_angleOfParallelism, tan_angleOfParallelism, T.right_tan_angleA hright]
  ring

/-- Lobachevsky's Eq. (6.) (p. 296): `sin β = sin Π(a) * cos α`. -/
theorem lobachevsky_eq6 (T : HypTriangle) (hright : T.angleC = π / 2) :
    Real.sin T.angleB = Real.sin (angleOfParallelism T.sideA) * Real.cos T.angleA := by
  have hd := T.dual_law_of_cosines_A
  rw [hright, Real.cos_pi_div_two, Real.sin_pi_div_two] at hd
  simp only [mul_zero, zero_add, mul_one] at hd
  rw [sin_angleOfParallelism, hd]
  have hca : Real.cosh T.sideA ≠ 0 := (Real.cosh_pos _).ne'
  field_simp

/-! ### Part 5: Angle sum defect `α + β + γ < π`, half-angle formula, and AAA congruence -/

/-- Every non-degenerate hyperbolic triangle has angle sum strictly less than `π`
(Lobachevsky, pp. 301–302). -/
theorem angle_sum_lt_pi (T : HypTriangle) :
    T.angleA + T.angleB + T.angleC < π := by
  have hα := T.angleA_mem_Ioo
  have hβ := T.angleB_mem_Ioo
  have hγ := T.angleC_mem_Ioo
  have hsα := T.sin_angleA_pos
  have hsβ := T.sin_angleB_pos
  have hsγ := T.sin_angleC_pos
  -- Step 1: prove `α + β < π` via `cos α + cos β > 0`.
  have hsum_cos : (Real.cos T.angleA + Real.cos T.angleB) * (1 + Real.cos T.angleC) =
      Real.sin T.angleC * (Real.sin T.angleB * Real.cosh T.sideA +
        Real.sin T.angleA * Real.cosh T.sideB) := by
    linarith [T.dual_law_of_cosines_A, T.dual_law_of_cosines_B]
  have h1c : 0 < 1 + Real.cos T.angleC := by
    have : -1 < Real.cos T.angleC := by
      have := Real.sin_sq_add_cos_sq T.angleC; nlinarith
    linarith
  have hrhs_pos : 0 < Real.sin T.angleC * (Real.sin T.angleB * Real.cosh T.sideA +
      Real.sin T.angleA * Real.cosh T.sideB) :=
    mul_pos hsγ (add_pos (mul_pos hsβ (Real.cosh_pos _)) (mul_pos hsα (Real.cosh_pos _)))
  have hcos_add_pos : 0 < Real.cos T.angleA + Real.cos T.angleB := by nlinarith
  have hαβ_lt : T.angleA + T.angleB < π := by
    by_contra hge
    push Not at hge
    have hmem1 : π - T.angleB ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    have hmem2 : T.angleA ∈ Icc 0 π := ⟨hα.1.le, hα.2.le⟩
    have hcos_le : Real.cos T.angleA ≤ Real.cos (π - T.angleB) :=
      Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 (by linarith)
    rw [Real.cos_pi_sub] at hcos_le
    linarith
  -- Step 2: `cos γ > -cos(α + β) = cos(π - (α + β))` gives `γ < π - (α + β)`.
  have hcosh_gt : 1 < Real.cosh T.sideC := Real.one_lt_cosh.mpr T.sideC_pos.ne'
  have hcos_gt : Real.cos (π - (T.angleA + T.angleB)) < Real.cos T.angleC := by
    rw [Real.cos_pi_sub, Real.cos_add, T.dual_law_of_cosines]
    have hpos : 0 < Real.sin T.angleA * Real.sin T.angleB := mul_pos hsα hsβ
    nlinarith
  have hγ_lt : T.angleC < π - (T.angleA + T.angleB) := by
    by_contra hge
    push Not at hge
    have hmem1 : π - (T.angleA + T.angleB) ∈ Icc 0 π := ⟨by linarith, by linarith⟩
    have hmem2 : T.angleC ∈ Icc 0 π := ⟨hγ.1.le, hγ.2.le⟩
    have := Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hge
    linarith
  linarith

/-- Half-angle cosine-squared identity (Lobachevsky, p. 301): with `s = a + b + c`,
`cos²(α/2) = (e^(s - 2a) - 1)(e^s - 1) / ((e^(2b) - 1)(e^(2c) - 1))`. -/
theorem cos_sq_half_angleA (T : HypTriangle) :
    Real.cos (T.angleA / 2) ^ 2 =
      (Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideA) - 1) *
        (Real.exp (T.sideA + T.sideB + T.sideC) - 1) /
        ((Real.exp (2 * T.sideB) - 1) * (Real.exp (2 * T.sideC) - 1)) := by
  have hhalf : Real.cos (T.angleA / 2) ^ 2 = (1 + Real.cos T.angleA) / 2 := by
    have := Real.cos_two_mul (T.angleA / 2)
    have h2 : 2 * (T.angleA / 2) = T.angleA := by ring
    rw [h2] at this
    linarith
  rw [hhalf, T.cos_angleA, Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq, Real.cosh_eq]
  have ha : Real.exp T.sideA ≠ 0 := (Real.exp_pos _).ne'
  have hb : Real.exp T.sideB ≠ 0 := (Real.exp_pos _).ne'
  have hc : Real.exp T.sideC ≠ 0 := (Real.exp_pos _).ne'
  have hb1 : 1 < Real.exp T.sideB := Real.one_lt_exp_iff.mpr T.sideB_pos
  have hc1 : 1 < Real.exp T.sideC := Real.one_lt_exp_iff.mpr T.sideC_pos
  have h2b : Real.exp (2 * T.sideB) = Real.exp T.sideB ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have h2c : Real.exp (2 * T.sideC) = Real.exp T.sideC ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hs : Real.exp (T.sideA + T.sideB + T.sideC) =
      Real.exp T.sideA * Real.exp T.sideB * Real.exp T.sideC := by
    rw [Real.exp_add, Real.exp_add]
  have hs2a : Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideA) =
      Real.exp T.sideB * Real.exp T.sideC * (Real.exp T.sideA)⁻¹ := by
    have : T.sideA + T.sideB + T.sideC - 2 * T.sideA = T.sideB + T.sideC + (-T.sideA) := by ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_neg]
  rw [h2b, h2c, hs, hs2a, Real.exp_neg, Real.exp_neg, Real.exp_neg]
  have hdb : Real.exp T.sideB ^ 2 - 1 ≠ 0 := by nlinarith
  have hdc : Real.exp T.sideC ^ 2 - 1 ≠ 0 := by nlinarith
  have hdb' : Real.exp T.sideB - (Real.exp T.sideB)⁻¹ ≠ 0 := by
    intro h; have : Real.exp T.sideB ^ 2 = 1 := by field_simp at h; linarith
    nlinarith
  have hdc' : Real.exp T.sideC - (Real.exp T.sideC)⁻¹ ≠ 0 := by
    intro h; have : Real.exp T.sideC ^ 2 = 1 := by field_simp at h; linarith
    nlinarith
  field_simp
  ring

/-- Half-angle sine-squared identity (Lobachevsky, p. 301): with `s = a + b + c`,
`sin²(α/2) = e^(s - 2a) (e^(s - 2b) - 1)(e^(s - 2c) - 1) / ((e^(2b) - 1)(e^(2c) - 1))`. -/
theorem sin_sq_half_angleA (T : HypTriangle) :
    Real.sin (T.angleA / 2) ^ 2 =
      Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideA) *
        (Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideB) - 1) *
        (Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideC) - 1) /
        ((Real.exp (2 * T.sideB) - 1) * (Real.exp (2 * T.sideC) - 1)) := by
  have h1 : Real.sin (T.angleA / 2) ^ 2 = 1 - Real.cos (T.angleA / 2) ^ 2 := Real.sin_sq _
  rw [h1, T.cos_sq_half_angleA]
  have ha : Real.exp T.sideA ≠ 0 := (Real.exp_pos _).ne'
  have hb : Real.exp T.sideB ≠ 0 := (Real.exp_pos _).ne'
  have hc : Real.exp T.sideC ≠ 0 := (Real.exp_pos _).ne'
  have hb1 : 1 < Real.exp T.sideB := Real.one_lt_exp_iff.mpr T.sideB_pos
  have hc1 : 1 < Real.exp T.sideC := Real.one_lt_exp_iff.mpr T.sideC_pos
  have h2b : Real.exp (2 * T.sideB) = Real.exp T.sideB ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2c : Real.exp (2 * T.sideC) = Real.exp T.sideC ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hs : Real.exp (T.sideA + T.sideB + T.sideC) =
      Real.exp T.sideA * Real.exp T.sideB * Real.exp T.sideC := by
    rw [Real.exp_add, Real.exp_add]
  have hs2a : Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideA) =
      Real.exp T.sideB * Real.exp T.sideC * (Real.exp T.sideA)⁻¹ := by
    have : T.sideA + T.sideB + T.sideC - 2 * T.sideA = T.sideB + T.sideC + (-T.sideA) := by ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_neg]
  have hs2b : Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideB) =
      Real.exp T.sideA * Real.exp T.sideC * (Real.exp T.sideB)⁻¹ := by
    have : T.sideA + T.sideB + T.sideC - 2 * T.sideB = T.sideA + T.sideC + (-T.sideB) := by ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_neg]
  have hs2c : Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideC) =
      Real.exp T.sideA * Real.exp T.sideB * (Real.exp T.sideC)⁻¹ := by
    have : T.sideA + T.sideB + T.sideC - 2 * T.sideC = T.sideA + T.sideB + (-T.sideC) := by ring
    rw [this, Real.exp_add, Real.exp_add, Real.exp_neg]
  rw [h2b, h2c, hs, hs2a, hs2b, hs2c]
  have hdb : Real.exp T.sideB ^ 2 - 1 ≠ 0 := by nlinarith
  have hdc : Real.exp T.sideC ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- Lobachevsky's exact half-angle-sum formula (p. 301): with `s = a + b + c`,
`cos ((α + β + γ) / 2) = √((e^s - 1)(e^(s - 2a) - 1)(e^(s - 2b) - 1)(e^(s - 2c) - 1)) /
  ((e^a + 1)(e^b + 1)(e^c + 1))`. -/
theorem cos_half_angle_sum (T : HypTriangle) :
    Real.cos ((T.angleA + T.angleB + T.angleC) / 2) =
      √((Real.exp (T.sideA + T.sideB + T.sideC) - 1) *
        (Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideA) - 1) *
        (Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideB) - 1) *
        (Real.exp (T.sideA + T.sideB + T.sideC - 2 * T.sideC) - 1)) /
        ((Real.exp T.sideA + 1) * (Real.exp T.sideB + 1) * (Real.exp T.sideC + 1)) := by
  have hα := T.angleA_mem_Ioo
  have hβ := T.angleB_mem_Ioo
  have hγ := T.angleC_mem_Ioo
  have hcα_pos : 0 < Real.cos (T.angleA / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcβ_pos : 0 < Real.cos (T.angleB / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcγ_pos : 0 < Real.cos (T.angleC / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsα_pos : 0 < Real.sin (T.angleA / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsβ_pos : 0 < Real.sin (T.angleB / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hsγ_pos : 0 < Real.sin (T.angleC / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  set a := T.sideA
  set b := T.sideB
  set c := T.sideC
  set s := a + b + c
  have htri := T.side_strict_triangle
  have ha0 : 0 < a := T.sideA_pos
  have hb0 : 0 < b := T.sideB_pos
  have hc0 : 0 < c := T.sideC_pos
  have hEs : 0 < Real.exp s - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < s by linarith)]
  have hEa : 0 < Real.exp (s - 2 * a) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < s - 2 * a by linarith [htri.1])]
  have hEb : 0 < Real.exp (s - 2 * b) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < s - 2 * b by linarith [htri.2.1])]
  have hEc : 0 < Real.exp (s - 2 * c) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < s - 2 * c by linarith [htri.2.2])]
  have h2a_pos : 0 < Real.exp (2 * a) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < 2 * a by linarith)]
  have h2b_pos : 0 < Real.exp (2 * b) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < 2 * b by linarith)]
  have h2c_pos : 0 < Real.exp (2 * c) - 1 := by
    linarith [Real.one_lt_exp_iff.mpr (show 0 < 2 * c by linarith)]
  set D := (Real.exp (2 * a) - 1) * (Real.exp (2 * b) - 1) * (Real.exp (2 * c) - 1)
  have hD_pos : 0 < D := by positivity
  set R := √((Real.exp s - 1) * (Real.exp (s - 2 * a) - 1) *
    (Real.exp (s - 2 * b) - 1) * (Real.exp (s - 2 * c) - 1))
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hcA2 : Real.cos (T.angleA / 2) ^ 2 =
      (Real.exp (s - 2 * a) - 1) * (Real.exp s - 1) /
        ((Real.exp (2 * b) - 1) * (Real.exp (2 * c) - 1)) := T.cos_sq_half_angleA
  have hcB2 : Real.cos (T.angleB / 2) ^ 2 =
      (Real.exp (s - 2 * b) - 1) * (Real.exp s - 1) /
        ((Real.exp (2 * c) - 1) * (Real.exp (2 * a) - 1)) := by
    simpa [cycle_sides, cycle_angles, a, b, c, s, add_comm, add_left_comm, add_assoc] using
      T.cycle.cos_sq_half_angleA
  have hcC2 : Real.cos (T.angleC / 2) ^ 2 =
      (Real.exp (s - 2 * c) - 1) * (Real.exp s - 1) /
        ((Real.exp (2 * a) - 1) * (Real.exp (2 * b) - 1)) := by
    simpa [cycle_sides, cycle_angles, a, b, c, s, add_comm, add_left_comm, add_assoc] using
      T.cycle.cycle.cos_sq_half_angleA
  have hsA2 : Real.sin (T.angleA / 2) ^ 2 =
      Real.exp (s - 2 * a) * (Real.exp (s - 2 * b) - 1) * (Real.exp (s - 2 * c) - 1) /
        ((Real.exp (2 * b) - 1) * (Real.exp (2 * c) - 1)) := T.sin_sq_half_angleA
  have hsB2 : Real.sin (T.angleB / 2) ^ 2 =
      Real.exp (s - 2 * b) * (Real.exp (s - 2 * c) - 1) * (Real.exp (s - 2 * a) - 1) /
        ((Real.exp (2 * c) - 1) * (Real.exp (2 * a) - 1)) := by
    simpa [cycle_sides, cycle_angles, a, b, c, s, add_comm, add_left_comm, add_assoc] using
      T.cycle.sin_sq_half_angleA
  have hsC2 : Real.sin (T.angleC / 2) ^ 2 =
      Real.exp (s - 2 * c) * (Real.exp (s - 2 * a) - 1) * (Real.exp (s - 2 * b) - 1) /
        ((Real.exp (2 * a) - 1) * (Real.exp (2 * b) - 1)) := by
    simpa [cycle_sides, cycle_angles, a, b, c, s, add_comm, add_left_comm, add_assoc] using
      T.cycle.cycle.sin_sq_half_angleA
  have hR2 : R ^ 2 = (Real.exp s - 1) * (Real.exp (s - 2 * a) - 1) *
      (Real.exp (s - 2 * b) - 1) * (Real.exp (s - 2 * c) - 1) :=
    Real.sq_sqrt (by positivity)
  have hp1 : Real.cos (T.angleA / 2) * Real.cos (T.angleB / 2) * Real.cos (T.angleC / 2) =
      (Real.exp s - 1) * R / D := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    rw [mul_pow, mul_pow, hcA2, hcB2, hcC2, div_pow, mul_pow, hR2]
    dsimp only [D]; field_simp
  have hp2 : Real.sin (T.angleA / 2) * Real.sin (T.angleB / 2) * Real.cos (T.angleC / 2) =
      Real.exp c * (Real.exp (s - 2 * c) - 1) * R / D := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    rw [mul_pow, mul_pow, hsA2, hsB2, hcC2, div_pow, mul_pow, mul_pow, hR2]
    have hexp : Real.exp (s - 2 * a) * Real.exp (s - 2 * b) = Real.exp c ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
    dsimp only [D]; field_simp; exact hexp
  have hp3 : Real.sin (T.angleA / 2) * Real.cos (T.angleB / 2) * Real.sin (T.angleC / 2) =
      Real.exp b * (Real.exp (s - 2 * b) - 1) * R / D := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    rw [mul_pow, mul_pow, hsA2, hcB2, hsC2, div_pow, mul_pow, mul_pow, hR2]
    have hexp : Real.exp (s - 2 * a) * Real.exp (s - 2 * c) = Real.exp b ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
    dsimp only [D]; field_simp; exact hexp
  have hp4 : Real.cos (T.angleA / 2) * Real.sin (T.angleB / 2) * Real.sin (T.angleC / 2) =
      Real.exp a * (Real.exp (s - 2 * a) - 1) * R / D := by
    rw [← sq_eq_sq₀ (by positivity) (by positivity)]
    rw [mul_pow, mul_pow, hcA2, hsB2, hsC2, div_pow, mul_pow, mul_pow, hR2]
    have hexp : Real.exp (s - 2 * b) * Real.exp (s - 2 * c) = Real.exp a ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
    dsimp only [D]; field_simp; exact hexp
  have hexpand : Real.cos ((T.angleA + T.angleB + T.angleC) / 2) =
      Real.cos (T.angleA / 2) * Real.cos (T.angleB / 2) * Real.cos (T.angleC / 2) -
      Real.sin (T.angleA / 2) * Real.sin (T.angleB / 2) * Real.cos (T.angleC / 2) -
      Real.sin (T.angleA / 2) * Real.cos (T.angleB / 2) * Real.sin (T.angleC / 2) -
      Real.cos (T.angleA / 2) * Real.sin (T.angleB / 2) * Real.sin (T.angleC / 2) := by
    have hsplit : (T.angleA + T.angleB + T.angleC) / 2 =
        (T.angleA / 2 + T.angleB / 2) + T.angleC / 2 := by ring
    rw [hsplit, Real.cos_add, Real.cos_add, Real.sin_add]
    ring
  rw [hexpand, hp1, hp2, hp3, hp4]
  have h2a : Real.exp (2 * a) = Real.exp a ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2b : Real.exp (2 * b) = Real.exp b ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2c : Real.exp (2 * c) = Real.exp c ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hEs_eq : Real.exp s = Real.exp a * Real.exp b * Real.exp c := by
    dsimp only [s]; rw [Real.exp_add, Real.exp_add]
  have hEa_eq : Real.exp a * Real.exp (s - 2 * a) = Real.exp b * Real.exp c := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
  have hEb_eq : Real.exp b * Real.exp (s - 2 * b) = Real.exp a * Real.exp c := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
  have hEc_eq : Real.exp c * Real.exp (s - 2 * c) = Real.exp a * Real.exp b := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; dsimp only [s]; ring
  have hnum : (Real.exp s - 1) - Real.exp c * (Real.exp (s - 2 * c) - 1) -
      Real.exp b * (Real.exp (s - 2 * b) - 1) - Real.exp a * (Real.exp (s - 2 * a) - 1) =
      (Real.exp a - 1) * (Real.exp b - 1) * (Real.exp c - 1) := by
    linear_combination hEs_eq - hEc_eq - hEb_eq - hEa_eq
  have hD_fact : D = (Real.exp a - 1) * (Real.exp b - 1) * (Real.exp c - 1) *
      ((Real.exp a + 1) * (Real.exp b + 1) * (Real.exp c + 1)) := by
    dsimp only [D]; rw [h2a, h2b, h2c]; ring
  have hD_ne : D ≠ 0 := hD_pos.ne'
  have hden_ne : (Real.exp a + 1) * (Real.exp b + 1) * (Real.exp c + 1) ≠ 0 := by positivity
  calc
    (Real.exp s - 1) * R / D - Real.exp c * (Real.exp (s - 2 * c) - 1) * R / D -
        Real.exp b * (Real.exp (s - 2 * b) - 1) * R / D -
        Real.exp a * (Real.exp (s - 2 * a) - 1) * R / D
        = ((Real.exp s - 1) - Real.exp c * (Real.exp (s - 2 * c) - 1) -
            Real.exp b * (Real.exp (s - 2 * b) - 1) -
            Real.exp a * (Real.exp (s - 2 * a) - 1)) * R / D := by ring
    _ = ((Real.exp a - 1) * (Real.exp b - 1) * (Real.exp c - 1)) * R / D := by rw [hnum]
    _ = R / ((Real.exp a + 1) * (Real.exp b + 1) * (Real.exp c + 1)) := by
          rw [eq_div_iff hden_ne, div_mul_eq_mul_div, div_eq_iff hD_ne, hD_fact]; ring

/-- Hyperbolic AAA congruence: in Lobachevsky's geometry, the three interior angles
uniquely determine all three side lengths (no non-congruent similar triangles exist). -/
theorem aaa_congruence (T₁ T₂ : HypTriangle)
    (hα : T₁.angleA = T₂.angleA) (hβ : T₁.angleB = T₂.angleB) (hγ : T₁.angleC = T₂.angleC) :
    T₁.sideA = T₂.sideA ∧ T₁.sideB = T₂.sideB ∧ T₁.sideC = T₂.sideC := by
  have hcosh_eq : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → Real.cosh x = Real.cosh y → x = y := by
    intro x y hx hy h
    rw [← Real.arcosh_cosh hx, ← Real.arcosh_cosh hy, h]
  have hc : T₁.sideC = T₂.sideC := by
    apply hcosh_eq T₁.sideC_pos.le T₂.sideC_pos.le
    have h1 := T₁.dual_law_of_cosines
    have h2 := T₂.dual_law_of_cosines
    rw [hα, hβ, hγ] at h1
    have hsin : Real.sin T₂.angleA * Real.sin T₂.angleB ≠ 0 :=
      mul_ne_zero T₂.sin_angleA_pos.ne' T₂.sin_angleB_pos.ne'
    have hmul :
        Real.sin T₂.angleA * Real.sin T₂.angleB *
          (Real.cosh T₁.sideC - Real.cosh T₂.sideC) = 0 := by
      linarith
    have := (mul_eq_zero.mp hmul).resolve_left hsin
    linarith
  have ha : T₁.sideA = T₂.sideA := by
    apply hcosh_eq T₁.sideA_pos.le T₂.sideA_pos.le
    have h1 := T₁.dual_law_of_cosines_A
    have h2 := T₂.dual_law_of_cosines_A
    rw [hα, hβ, hγ] at h1
    have hsin : Real.sin T₂.angleB * Real.sin T₂.angleC ≠ 0 :=
      mul_ne_zero T₂.sin_angleB_pos.ne' T₂.sin_angleC_pos.ne'
    have hmul :
        Real.sin T₂.angleB * Real.sin T₂.angleC *
          (Real.cosh T₁.sideA - Real.cosh T₂.sideA) = 0 := by
      linarith
    have := (mul_eq_zero.mp hmul).resolve_left hsin
    linarith
  have hb : T₁.sideB = T₂.sideB := by
    apply hcosh_eq T₁.sideB_pos.le T₂.sideB_pos.le
    have h1 := T₁.dual_law_of_cosines_B
    have h2 := T₂.dual_law_of_cosines_B
    rw [hα, hβ, hγ] at h1
    have hsin : Real.sin T₂.angleC * Real.sin T₂.angleA ≠ 0 :=
      mul_ne_zero T₂.sin_angleC_pos.ne' T₂.sin_angleA_pos.ne'
    have hmul :
        Real.sin T₂.angleC * Real.sin T₂.angleA *
          (Real.cosh T₁.sideB - Real.cosh T₂.sideB) = 0 := by
      linarith
    have := (mul_eq_zero.mp hmul).resolve_left hsin
    linarith
  exact ⟨ha, hb, hc⟩

end HypTriangle

/-! ### Part 6: Constructive existence of hyperbolic triangles (p. 300, conditions 1° and 2°) -/

/-- Existence of a hyperbolic triangle with prescribed two sides `a, b > 0` and included
angle `γ ∈ (0, π)` (Lobachevsky, p. 300, condition 2°). -/
theorem hypTriangle_exists_sas {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ0 : 0 < γ) (hγpi : γ < π) :
    ∃ T : HypTriangle, T.sideA = a ∧ T.sideB = b ∧ T.angleC = γ := by
  let C : H2Point := ⟨⟨0, 0, 1⟩, by norm_num, by norm_num⟩
  let B : H2Point := ⟨⟨Real.sinh a, 0, Real.cosh a⟩, by
    have := Real.cosh_sq_sub_sinh_sq a; linarith, Real.cosh_pos a⟩
  let A : H2Point := ⟨⟨Real.sinh b * Real.cos γ, Real.sinh b * Real.sin γ, Real.cosh b⟩, by
    have h1 := Real.sin_sq_add_cos_sq γ
    have h2 := Real.cosh_sq_sub_sinh_sq b
    have h3 : (Real.sinh b * Real.cos γ) ^ 2 + (Real.sinh b * Real.sin γ) ^ 2 =
        Real.sinh b ^ 2 := by
      calc (Real.sinh b * Real.cos γ) ^ 2 + (Real.sinh b * Real.sin γ) ^ 2
          = Real.sinh b ^ 2 * (Real.sin γ ^ 2 + Real.cos γ ^ 2) := by ring
        _ = Real.sinh b ^ 2 := by rw [h1, mul_one]
    linarith, Real.cosh_pos b⟩
  have hsinγ : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hdet : minkowskiDet A.pt B.pt C.pt = -Real.sinh a * Real.sinh b * Real.sin γ := by
    unfold minkowskiDet; dsimp only [A, B, C]; ring
  have hnondeg : minkowskiDet A.pt B.pt C.pt ≠ 0 := by rw [hdet]; nlinarith [mul_pos hsa hsb]
  refine ⟨⟨A, B, C, hnondeg⟩, ?_, ?_, ?_⟩
  · unfold HypTriangle.sideA hypDist minkowskiInner
    dsimp only [B, C]
    simpa using Real.arcosh_cosh ha.le
  · unfold HypTriangle.sideB hypDist minkowskiInner
    dsimp only [C, A]
    simpa using Real.arcosh_cosh hb.le
  · have hcos := (HypTriangle.mk A B C hnondeg).cos_angleC
    have hsA : (HypTriangle.mk A B C hnondeg).sideA = a := by
      unfold HypTriangle.sideA hypDist minkowskiInner; dsimp only [B, C]
      simpa using Real.arcosh_cosh ha.le
    have hsB : (HypTriangle.mk A B C hnondeg).sideB = b := by
      unfold HypTriangle.sideB hypDist minkowskiInner; dsimp only [C, A]
      simpa using Real.arcosh_cosh hb.le
    have hcoshC : Real.cosh (HypTriangle.mk A B C hnondeg).sideC =
        Real.cosh a * Real.cosh b - Real.sinh a * Real.sinh b * Real.cos γ := by
      unfold HypTriangle.sideC
      rw [cosh_hypDist]
      unfold minkowskiInner; dsimp only [A, B]; ring
    rw [hsA, hsB, hcoshC] at hcos
    have hcos_eq : Real.cos (HypTriangle.mk A B C hnondeg).angleC = Real.cos γ := by
      rw [hcos]
      have hne : Real.sinh a * Real.sinh b ≠ 0 := (mul_pos hsa hsb).ne'
      field_simp; ring
    exact Real.injOn_cos
      ⟨(HypTriangle.mk A B C hnondeg).angleC_mem_Ioo.1.le,
        (HypTriangle.mk A B C hnondeg).angleC_mem_Ioo.2.le⟩
      ⟨hγ0.le, hγpi.le⟩ hcos_eq

/-- Existence of a hyperbolic triangle with prescribed three sides `a, b, c > 0`
satisfying the strict triangle inequalities (Lobachevsky, p. 300, condition 1°). -/
theorem hypTriangle_exists_sss {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h1 : a < b + c) (h2 : b < c + a) (h3 : c < a + b) :
    ∃ T : HypTriangle, T.sideA = a ∧ T.sideB = b ∧ T.sideC = c := by
  have hsa : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha
  have hsb : 0 < Real.sinh b := Real.sinh_pos_iff.mpr hb
  have hprod : 0 < Real.sinh a * Real.sinh b := mul_pos hsa hsb
  set q := (Real.cosh a * Real.cosh b - Real.cosh c) / (Real.sinh a * Real.sinh b)
  have hlt1 : q < 1 := by
    dsimp only [q]
    rw [div_lt_one hprod]
    have hab : |a - b| < c := by
      rw [abs_lt]; constructor <;> linarith
    have hcosh_lt : Real.cosh (a - b) < Real.cosh c := by
      rw [← Real.cosh_abs (a - b)]
      exact Real.cosh_strictMonoOn (abs_nonneg _) hc.le hab
    rw [Real.cosh_sub] at hcosh_lt
    linarith
  have hgt_neg1 : -1 < q := by
    dsimp only [q]
    rw [lt_div_iff₀ hprod]
    have hcosh_lt : Real.cosh c < Real.cosh (a + b) :=
      Real.cosh_strictMonoOn hc.le (by linarith : 0 ≤ a + b) h3
    rw [Real.cosh_add] at hcosh_lt
    linarith
  set γ := Real.arccos q
  have hγ0 : 0 < γ := by
    dsimp only [γ]
    rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos hgt_neg1.le hlt1 le_rfl
  have hγpi : γ < π := by
    dsimp only [γ]
    rw [← Real.arccos_neg_one]
    exact Real.arccos_lt_arccos le_rfl hgt_neg1 hlt1.le
  obtain ⟨T, hTa, hTb, hTγ⟩ := hypTriangle_exists_sas ha hb hγ0 hγpi
  refine ⟨T, hTa, hTb, ?_⟩
  have hlaw := T.law_of_cosines
  rw [hTa, hTb, hTγ] at hlaw
  have hcosγ : Real.cos γ = q := Real.cos_arccos hgt_neg1.le hlt1.le
  rw [hcosγ] at hlaw
  have hcoshC : Real.cosh T.sideC = Real.cosh c := by
    rw [hlaw]; dsimp only [q]; field_simp; ring
  rw [← Real.arcosh_cosh T.sideC_pos.le, ← Real.arcosh_cosh hc.le, hcoshC]

/-! ### Part 7: The Euclidean infinitesimal limit (Eq. (15.), p. 302) -/

/-- Auxiliary limit: `sinh (m * u) / u → m` as `u → 0`. -/
lemma tendsto_sinh_mul_div (m : ℝ) :
    Tendsto (fun u : ℝ ↦ Real.sinh (m * u) / u) (𝓝[≠] 0) (𝓝 m) := by
  have hd : HasDerivAt (fun u : ℝ ↦ Real.sinh (m * u)) m 0 := by
    have h1 := (Real.hasDerivAt_sinh (m * 0)).comp 0 ((hasDerivAt_id 0).const_mul m)
    convert h1 using 1
    · ext u; rfl
    · simp
  have hslope := hd.tendsto_slope_zero
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with u _
  simp [div_eq_inv_mul]

/-- Lobachevsky's Euclidean infinitesimal limit (Eq. (15.), p. 302):
for sides `a/k, b/k` and included angle `γ`, the rescaled hyperbolic third side
`c(k) = k · arcosh(cosh(a/k) cosh(b/k) - sinh(a/k) sinh(b/k) cos γ)` converges as
`k → +∞` to the Euclidean Law-of-Cosines length `√(a² + b² - 2ab cos γ)`. -/
theorem euclidean_limit_law_of_cosines {a b γ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hγ0 : 0 < γ) (hγpi : γ < π) :
    Tendsto (fun k : ℝ ↦ k * Real.arcosh
      (Real.cosh (a / k) * Real.cosh (b / k) -
        Real.sinh (a / k) * Real.sinh (b / k) * Real.cos γ))
      atTop (𝓝 √(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ)) := by
  set cE := √(a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ)
  have hcos_lt : Real.cos γ < 1 := by
    have hsin : 0 < Real.sin γ := Real.sin_pos_of_pos_of_lt_pi hγ0 hγpi
    have := Real.sin_sq_add_cos_sq γ; nlinarith
  have hrad_pos : 0 < a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ := by
    nlinarith [sq_nonneg (a - b), mul_pos ha hb]
  have hcE_pos : 0 < cE := Real.sqrt_pos.mpr hrad_pos
  have hcE_sq : cE ^ 2 = a ^ 2 + b ^ 2 - 2 * a * b * Real.cos γ := Real.sq_sqrt hrad_pos.le
  let h : ℝ → ℝ := fun u ↦
    Real.cosh (a * u) * Real.cosh (b * u) - Real.sinh (a * u) * Real.sinh (b * u) * Real.cos γ
  have hh_gt : ∀ u : ℝ, 0 < u → 1 < h u := by
    intro u hu
    dsimp only [h]
    have h1 : 1 ≤ Real.cosh ((a - b) * u) := Real.one_le_cosh _
    have hsub : Real.cosh ((a - b) * u) =
        Real.cosh (a * u) * Real.cosh (b * u) - Real.sinh (a * u) * Real.sinh (b * u) := by
      have : (a - b) * u = a * u - b * u := by ring
      rw [this, Real.cosh_sub]
    have hsp : 0 < Real.sinh (a * u) * Real.sinh (b * u) :=
      mul_pos (Real.sinh_pos_iff.mpr (mul_pos ha hu)) (Real.sinh_pos_iff.mpr (mul_pos hb hu))
    nlinarith
  have hlim_num : Tendsto (fun u : ℝ ↦ (h u - 1) / u ^ 2) (𝓝[>] 0) (𝓝 (cE ^ 2 / 2)) := by
    have h_eq : ∀ u : ℝ, u ≠ 0 →
        (h u - 1) / u ^ 2 =
          (Real.sinh ((a + b) / 2 * u) / u) ^ 2 + (Real.sinh ((a - b) / 2 * u) / u) ^ 2 -
            (Real.sinh (a * u) / u) * (Real.sinh (b * u) / u) * Real.cos γ := by
      intro u hu
      dsimp only [h]
      have hid1 : Real.cosh (a * u) * Real.cosh (b * u) - 1 =
          Real.sinh ((a + b) / 2 * u) ^ 2 + Real.sinh ((a - b) / 2 * u) ^ 2 := by
        have hch1 := Real.cosh_add (a * u) (b * u)
        have hch2 := Real.cosh_sub (a * u) (b * u)
        have hd1 : Real.cosh (a * u + b * u) - 1 = 2 * Real.sinh ((a + b) / 2 * u) ^ 2 := by
          rw [cosh_sub_one_eq]; congr 3; ring
        have hd2 : Real.cosh (a * u - b * u) - 1 = 2 * Real.sinh ((a - b) / 2 * u) ^ 2 := by
          rw [cosh_sub_one_eq]; congr 3; ring
        linarith
      rw [sub_right_comm, hid1]
      field_simp
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
    have h1 := ((tendsto_sinh_mul_div ((a + b) / 2)).mono_left hnhds).pow 2
    have h2 := ((tendsto_sinh_mul_div ((a - b) / 2)).mono_left hnhds).pow 2
    have h3 := (((tendsto_sinh_mul_div a).mono_left hnhds).mul
      ((tendsto_sinh_mul_div b).mono_left hnhds)).mul_const (Real.cos γ)
    have hcomb := (h1.add h2).sub h3
    have hval : ((a + b) / 2) ^ 2 + ((a - b) / 2) ^ 2 - a * b * Real.cos γ = cE ^ 2 / 2 := by
      rw [hcE_sq]; ring
    rw [hval] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact (h_eq u (ne_of_gt hu)).symm
  have hlim_h : Tendsto h (𝓝[>] 0) (𝓝[>] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous h := by dsimp only [h]; fun_prop
      have h0 : h 0 = 1 := by simp [h]
      simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact hh_gt u hu
  have hlim_y : Tendsto (fun u : ℝ ↦ Real.arcosh (h u)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc_arc : ContinuousWithinAt Real.arcosh (Ici 1) 1 :=
        Real.continuousOn_arcosh 1 (mem_Ici.mpr le_rfl)
      have h1 : Tendsto Real.arcosh (𝓝[>] 1) (𝓝 (Real.arcosh 1)) :=
        hc_arc.tendsto.mono_left (nhdsWithin_mono 1 Ioi_subset_Ici_self)
      rw [Real.arcosh_zero] at h1
      exact h1.comp hlim_h
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact Real.arcosh_pos (hh_gt u hu)
  have hlim_cosh : Tendsto (fun y : ℝ ↦ (Real.cosh y - 1) / y ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
    have h1 := (((tendsto_sinh_mul_div (1 / 2)).mono_left hnhds).pow 2).const_mul (2 : ℝ)
    have hval : (2 : ℝ) * (1 / 2) ^ 2 = 1 / 2 := by norm_num
    rw [hval] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy0 : y ≠ 0 := ne_of_gt hy
    have hd : Real.cosh y - 1 = 2 * Real.sinh (1 / 2 * y) ^ 2 := by
      rw [cosh_sub_one_eq]; congr 3; ring
    rw [hd]; field_simp
  have hlim_sq : Tendsto (fun u : ℝ ↦ (Real.arcosh (h u) / u) ^ 2) (𝓝[>] 0) (𝓝 (cE ^ 2)) := by
    have hdiv := hlim_num.div (hlim_cosh.comp hlim_y) (by norm_num : (1 / 2 : ℝ) ≠ 0)
    have hval : cE ^ 2 / 2 / (1 / 2) = cE ^ 2 := by ring
    rw [hval] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hgt := hh_gt u hu
    have hypos : 0 < Real.arcosh (h u) := Real.arcosh_pos hgt
    have hcy : Real.cosh (Real.arcosh (h u)) = h u := Real.cosh_arcosh hgt.le
    simp only [Pi.div_apply, Function.comp_apply, hcy]
    have hne1 : h u - 1 ≠ 0 := by linarith
    have hu0 : u ≠ 0 := ne_of_gt hu
    have hy0 : Real.arcosh (h u) ≠ 0 := ne_of_gt hypos
    field_simp
  have hlim_u : Tendsto (fun u : ℝ ↦ Real.arcosh (h u) / u) (𝓝[>] 0) (𝓝 cE) := by
    have hsqrt := (Real.continuous_sqrt.tendsto (cE ^ 2)).comp hlim_sq
    rw [Real.sqrt_sq hcE_pos.le] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hypos : 0 ≤ Real.arcosh (h u) := (Real.arcosh_pos (hh_gt u hu)).le
    exact Real.sqrt_sq (div_nonneg hypos (le_of_lt hu))
  have hinv : Tendsto (fun k : ℝ ↦ k⁻¹) atTop (𝓝[>] 0) := tendsto_inv_atTop_nhdsGT_zero
  refine (hlim_u.comp hinv).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with k _
  simp only [Function.comp_apply, h, div_eq_mul_inv, inv_inv]
  rw [mul_comm (Real.arcosh _)]

/-! ### Part 8: Lambert quadrilateral, circles, spheres, balls, and cones (pp. 303–311) -/

/-- Lobachevsky's Lambert quadrilateral angle formula (Eq. (28.), p. 304):
from Eqs. (19.), (23.), (25.), (27.), `tan (α + γ) = tan Π(y) / cos Π(x)`. -/
theorem lambert_quadrilateral_angle {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {ξ η α γ : ℝ}
    (h25 : Real.cos (angleOfParallelism ξ) =
      Real.cos (angleOfParallelism y) * Real.sin (angleOfParallelism x))
    (h27 : Real.tan (angleOfParallelism η) =
      Real.sin (angleOfParallelism y) * Real.tan (angleOfParallelism x))
    (h19 : Real.tan α = Real.cos (angleOfParallelism x) * Real.tan (angleOfParallelism y))
    (h23 : Real.tan γ = Real.cos (angleOfParallelism ξ) * Real.tan (angleOfParallelism η))
    (hcosα : Real.cos α ≠ 0) (hcosγ : Real.cos γ ≠ 0) :
    Real.tan (α + γ) = Real.tan (angleOfParallelism y) / Real.cos (angleOfParallelism x) := by
  have htan_add : Real.tan (α + γ) = (Real.tan α + Real.tan γ) / (1 - Real.tan α * Real.tan γ) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add, Real.cos_add,
      Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos]
    field_simp
  have hcx : Real.cosh x ≠ 0 := (Real.cosh_pos x).ne'
  have hcy : Real.cosh y ≠ 0 := (Real.cosh_pos y).ne'
  have hsx : Real.sinh x ≠ 0 := (Real.sinh_pos_iff.mpr hx).ne'
  have hsy : Real.sinh y ≠ 0 := (Real.sinh_pos_iff.mpr hy).ne'
  have hα_val : Real.tan α = Real.sinh x / (Real.cosh x * Real.sinh y) := by
    rw [h19, cos_angleOfParallelism, tan_angleOfParallelism, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hγ_val : Real.tan γ = Real.sinh y / (Real.cosh y ^ 2 * Real.cosh x * Real.sinh x) := by
    rw [h23, h25, h27, sin_angleOfParallelism, sin_angleOfParallelism, cos_angleOfParallelism,
      tan_angleOfParallelism, Real.tanh_eq_sinh_div_cosh]
    field_simp
  have hch_x : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
  have hch_y : Real.cosh y ^ 2 - Real.sinh y ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq y
  have hprod_val : Real.tan α * Real.tan γ = 1 / (Real.cosh x ^ 2 * Real.cosh y ^ 2) := by
    rw [hα_val, hγ_val]
    field_simp
  have hden_ne : Real.cosh x ^ 2 * Real.cosh y ^ 2 - 1 ≠ 0 := by
    have h1 : 1 < Real.cosh x ^ 2 := by have := Real.one_lt_cosh.mpr hx.ne'; nlinarith
    have h2 : 1 < Real.cosh y ^ 2 := by have := Real.one_lt_cosh.mpr hy.ne'; nlinarith
    nlinarith
  have hsum_val : Real.tan α + Real.tan γ =
      (Real.cosh x ^ 2 * Real.cosh y ^ 2 - 1) /
        (Real.cosh x * Real.cosh y ^ 2 * Real.sinh x * Real.sinh y) := by
    rw [hα_val, hγ_val]
    field_simp
    linear_combination -Real.cosh y ^ 2 * hch_x - hch_y
  have h1m_val : 1 - Real.tan α * Real.tan γ =
      (Real.cosh x ^ 2 * Real.cosh y ^ 2 - 1) / (Real.cosh x ^ 2 * Real.cosh y ^ 2) := by
    rw [hprod_val]
    field_simp
  rw [htan_add, hsum_val, h1m_val, tan_angleOfParallelism, cos_angleOfParallelism,
    Real.tanh_eq_sinh_div_cosh]
  field_simp

/-- Lobachevsky's Gauss–Bonnet area defect for the Lambert quadrilateral (p. 305):
if `S ∈ (0, π/2)` satisfies `tan S = cos x' * cot y'` and `θ ∈ (0, π/2)` satisfies
`tan θ = tan y' / cos x'` (Eq. (28.)), then `S = π/2 - θ = 2π - (3π/2 + θ)`. -/
theorem lambert_quadrilateral_area_defect {x y S θ : ℝ} (_hx : 0 < x) (_hy : 0 < y)
    (hS : S ∈ Ioo 0 (π / 2)) (hθ : θ ∈ Ioo 0 (π / 2))
    (harea : Real.tan S = Real.cos (angleOfParallelism x) * (Real.tan (angleOfParallelism y))⁻¹)
    (h28 : Real.tan θ = Real.tan (angleOfParallelism y) / Real.cos (angleOfParallelism x)) :
    S = π / 2 - θ := by
  have htan_eq : Real.tan S = Real.tan (π / 2 - θ) := by
    rw [Real.tan_pi_div_two_sub, h28, harea, inv_div]
    ring
  have hpi : 0 < π := Real.pi_pos
  have hmemS : S ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hS.1], hS.2⟩
  have hmemθ : π / 2 - θ ∈ Ioo (-(π / 2)) (π / 2) := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  exact Real.strictMonoOn_tan.injOn hmemS hmemθ htan_eq

/-- Lobachevsky's Eq. (29.) (p. 304): the Fermi area element `d²S = dx dy / sin y'`
integrates with respect to `y` from `0` to `y` to give `dS = dx cot y' = dx sinh y`. -/
theorem lobachevsky_eq29 (y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (Real.tan (angleOfParallelism t))⁻¹)
      (1 / Real.sin (angleOfParallelism y)) y := by
  have h1 : (fun t : ℝ ↦ (Real.tan (angleOfParallelism t))⁻¹) = Real.sinh := by
    ext t; exact cot_angleOfParallelism t
  rw [h1, sin_angleOfParallelism, one_div_one_div]
  exact Real.hasDerivAt_sinh y

/-- Area of a hyperbolic circle of radius `r` (Lobachevsky, p. 307):
`4S = π (e^(r/2) - e^(-r/2))² = 2π (cosh r - 1)`. -/
noncomputable def hypCircleArea (r : ℝ) : ℝ :=
  π * (Real.exp (r / 2) - Real.exp (-(r / 2))) ^ 2

/-- Circumference of a hyperbolic circle of radius `r` (Lobachevsky, Eq. (33.), p. 307):
`C(r) = 2π cot Π(r) = 2π sinh r`. -/
noncomputable def hypCircleCircumference (r : ℝ) : ℝ :=
  2 * π * (Real.tan (angleOfParallelism r))⁻¹

theorem hypCircleArea_eq_cosh (r : ℝ) :
    hypCircleArea r = 2 * π * (Real.cosh r - 1) := by
  unfold hypCircleArea
  rw [Real.cosh_eq]
  have h1 : Real.exp (r / 2) ^ 2 = Real.exp r := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-(r / 2)) ^ 2 = Real.exp (-r) := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have h3 : Real.exp (r / 2) * Real.exp (-(r / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linear_combination π * h1 + π * h2 - 2 * π * h3

theorem hypCircleCircumference_eq_sinh (r : ℝ) :
    hypCircleCircumference r = 2 * π * Real.sinh r := by
  unfold hypCircleCircumference
  rw [cot_angleOfParallelism]

/-- Lobachevsky's Eq. (33.) (p. 307): differentiating the hyperbolic circle area with
respect to radius `r` gives the circumference `2π cot Π(r) = 2π sinh r`. -/
theorem deriv_hypCircleArea (r : ℝ) :
    HasDerivAt hypCircleArea (hypCircleCircumference r) r := by
  have heq : hypCircleArea = fun t ↦ 2 * π * (Real.cosh t - 1) := by
    ext t; exact hypCircleArea_eq_cosh t
  rw [heq, hypCircleCircumference_eq_sinh]
  have h := ((Real.hasDerivAt_cosh r).sub_const 1).const_mul (2 * π)
  simpa using h

/-- Integral form of Eq. (33.): `∫₀ʳ 2π sinh t dt = 2π (cosh r - 1)`. -/
theorem integral_hypCircleCircumference (r : ℝ) :
    ∫ t in (0 : ℝ)..r, hypCircleCircumference t = hypCircleArea r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ deriv_hypCircleArea t)
    (by
      have hc : Continuous hypCircleCircumference := by
        have : hypCircleCircumference = fun t ↦ 2 * π * Real.sinh t := by
          ext t; exact hypCircleCircumference_eq_sinh t
        rw [this]; fun_prop
      exact hc.intervalIntegrable 0 r)
  have h0 : hypCircleArea 0 = 0 := by simp [hypCircleArea_eq_cosh]
  linarith

/-- Euclidean small-radius limit of hyperbolic circle area: `hypCircleArea r / (π r²) → 1`. -/
theorem hypCircleArea_euclidean_limit :
    Tendsto (fun r : ℝ ↦ hypCircleArea r / (π * r ^ 2)) (𝓝[>] 0) (𝓝 1) := by
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
  have h1 := (((tendsto_sinh_mul_div (1 / 2)).mono_left hnhds).pow 2).const_mul (4 : ℝ)
  have hval : (4 : ℝ) * (1 / 2) ^ 2 = 1 := by norm_num
  rw [hval] at h1
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [hypCircleArea_eq_cosh]
  have hd : Real.cosh r - 1 = 2 * Real.sinh (1 / 2 * r) ^ 2 := by
    rw [cosh_sub_one_eq]; congr 3; ring
  rw [hd]
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hr0 : r ≠ 0 := ne_of_gt hr
  field_simp
  ring

/-- Volume of a hyperbolic ball of radius `r` (Lobachevsky, Eq. (35.), p. 309):
`P = (π / 2) (e^(2r) - e^(-2r) - 4r) = π (sinh(2r) - 2r)`. -/
noncomputable def hypBallVolume (r : ℝ) : ℝ :=
  (π / 2) * (Real.exp (2 * r) - Real.exp (-2 * r) - 4 * r)

/-- Surface area of a hyperbolic sphere of radius `r` (Lobachevsky, p. 309):
`dP/dr = π (e^r - e^(-r))² = 4π sinh² r`. -/
noncomputable def hypSphereArea (r : ℝ) : ℝ :=
  π * (Real.exp r - Real.exp (-r)) ^ 2

theorem hypBallVolume_eq_sinh (r : ℝ) :
    hypBallVolume r = π * (Real.sinh (2 * r) - 2 * r) := by
  unfold hypBallVolume
  rw [Real.sinh_eq]
  have : -2 * r = -(2 * r) := by ring
  rw [this]
  ring

theorem hypSphereArea_eq_sinh (r : ℝ) :
    hypSphereArea r = 4 * π * Real.sinh r ^ 2 := by
  unfold hypSphereArea
  rw [Real.sinh_eq]
  ring

/-- Lobachevsky (p. 309): differentiating the ball volume (35.) with respect to `r`
yields the hyperbolic sphere surface area `π (e^r - e^(-r))² = 4π sinh² r`. -/
theorem deriv_hypBallVolume (r : ℝ) :
    HasDerivAt hypBallVolume (hypSphereArea r) r := by
  have heq : hypBallVolume = fun t ↦ π * (Real.sinh (2 * t) - 2 * t) := by
    ext t; exact hypBallVolume_eq_sinh t
  rw [heq, hypSphereArea_eq_sinh]
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.sinh (2 * t)) (Real.cosh (2 * r) * 2) r := by
    have hcomp := (Real.hasDerivAt_sinh (2 * r)).comp r ((hasDerivAt_id r).const_mul 2)
    convert hcomp using 1
    · ext t; rfl
    · ring
  have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
    simpa using (hasDerivAt_id r).const_mul (2 : ℝ)
  have h3 := (h1.sub h2).const_mul π
  convert h3 using 1
  have hch : Real.cosh (2 * r) - 1 = 2 * Real.sinh r ^ 2 := by
    rw [cosh_sub_one_eq]; congr 3; ring
  linear_combination -2 * π * hch

/-- Integral form of Eq. (35.): `∫₀ʳ 4π sinh² t dt = π (sinh(2r) - 2r)`. -/
theorem integral_hypSphereArea (r : ℝ) :
    ∫ t in (0 : ℝ)..r, hypSphereArea t = hypBallVolume r := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ deriv_hypBallVolume t)
    (by
      have hc : Continuous hypSphereArea := by
        have : hypSphereArea = fun t ↦ 4 * π * Real.sinh t ^ 2 := by
          ext t; exact hypSphereArea_eq_sinh t
        rw [this]; fun_prop
      exact hc.intervalIntegrable 0 r)
  have h0 : hypBallVolume 0 = 0 := by simp [hypBallVolume_eq_sinh]
  linarith

/-- Lobachevsky's Euclidean small-radius limit for the hyperbolic ball volume (p. 309):
`hypBallVolume r / ((4 / 3) * π * r³) → 1` as `r → 0⁺`. -/
theorem hypBallVolume_euclidean_limit :
    Tendsto (fun r : ℝ ↦ hypBallVolume r / ((4 / 3) * π * r ^ 3)) (𝓝[>] 0) (𝓝 1) := by
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
  have hlim_ratio : Tendsto (fun t : ℝ ↦ (Real.sinh t / t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have h1 := ((tendsto_sinh_mul_div 1).mono_left hnhds).pow 2
    simpa using h1
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_ratio ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with r ⟨hr0, hrδ⟩
  have hcmvt := exists_ratio_hasDerivAt_eq_ratio_slope
    hypBallVolume hypSphereArea hr0
    (fun t _ ↦ (deriv_hypBallVolume t).continuousAt.continuousWithinAt)
    (fun t _ ↦ deriv_hypBallVolume t)
    (g := fun t : ℝ ↦ (4 / 3) * π * t ^ 3)
    (g' := fun t : ℝ ↦ 4 * π * t ^ 2)
    (by fun_prop)
    (fun t _ ↦ by
      have h := ((hasDerivAt_id t).pow 3).const_mul ((4 / 3) * π)
      convert h using 1
      · ext y; rfl
      · simp only [id_eq, Nat.cast_ofNat, mul_one, Nat.reduceSub]; ring)
  obtain ⟨ξ, ⟨hξ0, hξr⟩, hratio⟩ := hcmvt
  have h0 : hypBallVolume 0 = 0 := by simp [hypBallVolume_eq_sinh]
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hr_ne : r ≠ 0 := hr0.ne'
  have hξ_ne : ξ ≠ 0 := hξ0.ne'
  have heq : hypBallVolume r / ((4 / 3) * π * r ^ 3) = (Real.sinh ξ / ξ) ^ 2 := by
    rw [h0, sub_zero, hypSphereArea_eq_sinh] at hratio
    simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, sub_zero] at hratio
    have hden1 : (4 / 3) * π * r ^ 3 ≠ 0 := by positivity
    have hden2 : 4 * π * ξ ^ 2 ≠ 0 := by positivity
    field_simp at hratio ⊢
    linarith
  rw [heq]
  exact hδ_ball hξ0 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ0]
    exact lt_trans hξr hrδ)

/-- Height `h` of a hyperbolic right circular cone with slant edge `c` and half-apex angle `φ`
(Lobachevsky, Eq. (40.), p. 311): `cos Π(h) = cos Π(c) cos φ`. -/
noncomputable def hypConeHeight (c φ : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + Real.tanh c * Real.cos φ) / (1 - Real.tanh c * Real.cos φ))

/-- Volume of a hyperbolic right circular cone with slant edge `c` and half-apex angle `φ`
(Lobachevsky, Eq. (41.), p. 311): `P = π (c cos φ - h)`. -/
noncomputable def hypConeVolume (c φ : ℝ) : ℝ :=
  π * (c * Real.cos φ - hypConeHeight c φ)

/-- The cone height satisfies Lobachevsky's Eq. (40.) (p. 311):
`cos Π(h) = cos Π(c) * cos φ`. -/
theorem hypConeHeight_eq40 (c φ : ℝ) :
    Real.cos (angleOfParallelism (hypConeHeight c φ)) =
      Real.cos (angleOfParallelism c) * Real.cos φ := by
  rw [cos_angleOfParallelism_exp, cos_angleOfParallelism]
  have hth_lt : |Real.tanh c| < 1 := by
    rw [abs_lt, Real.tanh_eq_sinh_div_cosh]
    have hc : 0 < Real.cosh c := Real.cosh_pos c
    have hsq : Real.sinh c ^ 2 < Real.cosh c ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq c]
    constructor
    · rw [lt_div_iff₀ hc]; nlinarith
    · rw [div_lt_one hc]; nlinarith
  have hprod_lt : |Real.tanh c * Real.cos φ| < 1 := by
    rw [abs_mul]
    calc |Real.tanh c| * |Real.cos φ| ≤ |Real.tanh c| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg _)
      _ = |Real.tanh c| := mul_one _
      _ < 1 := hth_lt
  have h1 : 0 < 1 + Real.tanh c * Real.cos φ := by linarith [(abs_lt.mp hprod_lt).1]
  have h2 : 0 < 1 - Real.tanh c * Real.cos φ := by linarith [(abs_lt.mp hprod_lt).2]
  have h2h : 2 * hypConeHeight c φ =
      Real.log ((1 + Real.tanh c * Real.cos φ) / (1 - Real.tanh c * Real.cos φ)) := by
    unfold hypConeHeight; ring
  rw [h2h, Real.exp_log (div_pos h1 h2)]
  have h2_ne : 1 - Real.tanh c * Real.cos φ ≠ 0 := h2.ne'
  field_simp
  ring

/-- Derivative of the hyperbolic right circular cone volume with respect to slant edge `c`:
`dP/dc = π cos φ sin² φ sinh² c / (1 + sinh² c sin² φ)`. -/
theorem deriv_hypConeVolume (c φ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ hypConeVolume t φ)
      (π * Real.cos φ * Real.sin φ ^ 2 * Real.sinh c ^ 2 /
        (1 + Real.sinh c ^ 2 * Real.sin φ ^ 2)) c := by
  have hth_lt : |Real.tanh c| < 1 := by
    rw [abs_lt, Real.tanh_eq_sinh_div_cosh]
    have hc : 0 < Real.cosh c := Real.cosh_pos c
    have hsq : Real.sinh c ^ 2 < Real.cosh c ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq c]
    exact ⟨by rw [lt_div_iff₀ hc]; nlinarith, by rw [div_lt_one hc]; nlinarith⟩
  have hprod_lt : |Real.tanh c * Real.cos φ| < 1 := by
    rw [abs_mul]
    calc |Real.tanh c| * |Real.cos φ| ≤ |Real.tanh c| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (abs_nonneg _)
      _ < 1 := by simpa using hth_lt
  have h1 : 0 < 1 + Real.tanh c * Real.cos φ := by linarith [(abs_lt.mp hprod_lt).1]
  have h2 : 0 < 1 - Real.tanh c * Real.cos φ := by linarith [(abs_lt.mp hprod_lt).2]
  have hd_tanh : HasDerivAt Real.tanh (1 / Real.cosh c ^ 2) c := by
    have heq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t := by
      ext t; exact Real.tanh_eq_sinh_div_cosh t
    rw [heq]
    have h := (Real.hasDerivAt_sinh c).div (Real.hasDerivAt_cosh c) (Real.cosh_pos c).ne'
    convert h using 1
    have hch := Real.cosh_sq_sub_sinh_sq c
    field_simp
    linarith
  have hd_u : HasDerivAt (fun t ↦ Real.tanh t * Real.cos φ)
      (1 / Real.cosh c ^ 2 * Real.cos φ) c := hd_tanh.mul_const (Real.cos φ)
  have hd_num : HasDerivAt (fun t ↦ 1 + Real.tanh t * Real.cos φ)
      (1 / Real.cosh c ^ 2 * Real.cos φ) c := by simpa using hd_u.const_add 1
  have hd_den : HasDerivAt (fun t ↦ 1 - Real.tanh t * Real.cos φ)
      (-(1 / Real.cosh c ^ 2 * Real.cos φ)) c := by
    have hsub := (hasDerivAt_const c (1 : ℝ)).sub hd_u
    convert hsub using 1
    ring
  have hd_quot := hd_num.div hd_den h2.ne'
  have hd_log := hd_quot.log (div_pos h1 h2).ne'
  have hd_h : HasDerivAt (fun t ↦ hypConeHeight t φ)
      ((1 / 2) * (((1 / Real.cosh c ^ 2 * Real.cos φ * (1 - Real.tanh c * Real.cos φ) -
        (1 + Real.tanh c * Real.cos φ) * -(1 / Real.cosh c ^ 2 * Real.cos φ)) /
        (1 - Real.tanh c * Real.cos φ) ^ 2) /
        ((1 + Real.tanh c * Real.cos φ) / (1 - Real.tanh c * Real.cos φ)))) c :=
    hd_log.const_mul (1 / 2)
  have hd_vol := (((hasDerivAt_id c).mul_const (Real.cos φ)).sub hd_h).const_mul π
  convert hd_vol using 1
  · ext t; rfl
  · rw [Real.tanh_eq_sinh_div_cosh] at h1 h2 ⊢
    have hc : Real.cosh c ≠ 0 := (Real.cosh_pos c).ne'
    have h1' : 1 + Real.sinh c / Real.cosh c * Real.cos φ ≠ 0 := h1.ne'
    have h2' : 1 - Real.sinh c / Real.cosh c * Real.cos φ ≠ 0 := h2.ne'
    have hden_pos : 0 < 1 + Real.sinh c ^ 2 * Real.sin φ ^ 2 := by positivity
    have hden_ne : 1 + Real.sinh c ^ 2 * Real.sin φ ^ 2 ≠ 0 := hden_pos.ne'
    have hch := Real.cosh_sq_sub_sinh_sq c
    have htrig := Real.sin_sq_add_cos_sq φ
    have hfac : Real.cosh c ^ 2 - Real.sinh c ^ 2 * Real.cos φ ^ 2 =
        1 + Real.sinh c ^ 2 * Real.sin φ ^ 2 := by
      linear_combination hch - Real.sinh c ^ 2 * htrig
    have hfac_ne : Real.cosh c ^ 2 - Real.sinh c ^ 2 * Real.cos φ ^ 2 ≠ 0 := by
      rw [hfac]; exact hden_ne
    have hinner :
        (1 / 2) * (((1 / Real.cosh c ^ 2 * Real.cos φ *
            (1 - Real.sinh c / Real.cosh c * Real.cos φ) -
          (1 + Real.sinh c / Real.cosh c * Real.cos φ) *
            -(1 / Real.cosh c ^ 2 * Real.cos φ)) /
          (1 - Real.sinh c / Real.cosh c * Real.cos φ) ^ 2) /
          ((1 + Real.sinh c / Real.cosh c * Real.cos φ) /
            (1 - Real.sinh c / Real.cosh c * Real.cos φ))) =
        Real.cos φ / (Real.cosh c ^ 2 - Real.sinh c ^ 2 * Real.cos φ ^ 2) := by
      field_simp
      ring
    rw [hinner, hfac]
    field_simp
    ring

/-- Lobachevsky's Euclidean small-edge limit for the hyperbolic right circular cone (p. 311):
`hypConeVolume c φ / ((1 / 3) π c³ sin² φ cos φ) → 1` as `c → 0⁺`. -/
theorem hypConeVolume_euclidean_limit {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < π / 2) :
    Tendsto (fun c : ℝ ↦ hypConeVolume c φ / ((1 / 3) * π * c ^ 3 * Real.sin φ ^ 2 * Real.cos φ))
      (𝓝[>] 0) (𝓝 1) := by
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hcos_pos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ2⟩
  have hnhds : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 (fun _ hx ↦ ne_of_gt hx)
  have hlim_num : Tendsto (fun t : ℝ ↦ (Real.sinh t / t) ^ 2) (𝓝[>] 0) (𝓝 1) := by
    simpa using ((tendsto_sinh_mul_div 1).mono_left hnhds).pow 2
  have hlim_den : Tendsto (fun t : ℝ ↦ 1 + Real.sinh t ^ 2 * Real.sin φ ^ 2) (𝓝[>] 0) (𝓝 1) := by
    have hc : Continuous (fun t : ℝ ↦ 1 + Real.sinh t ^ 2 * Real.sin φ ^ 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hlim_ratio :
      Tendsto (fun t : ℝ ↦ (Real.sinh t / t) ^ 2 / (1 + Real.sinh t ^ 2 * Real.sin φ ^ 2))
        (𝓝[>] 0) (𝓝 1) := by
    have hdiv := hlim_num.div hlim_den one_ne_zero
    rw [div_one] at hdiv
    exact hdiv.congr (fun _ ↦ rfl)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim_ratio ε hε
  filter_upwards [Ioo_mem_nhdsGT hδ] with c ⟨hc0, hcδ⟩
  have hcmvt := exists_ratio_hasDerivAt_eq_ratio_slope
    (fun t ↦ hypConeVolume t φ)
    (fun t ↦ π * Real.cos φ * Real.sin φ ^ 2 * Real.sinh t ^ 2 /
      (1 + Real.sinh t ^ 2 * Real.sin φ ^ 2))
    hc0
    (fun t _ ↦ (deriv_hypConeVolume t φ).continuousAt.continuousWithinAt)
    (fun t _ ↦ deriv_hypConeVolume t φ)
    (g := fun t : ℝ ↦ (1 / 3) * π * t ^ 3 * Real.sin φ ^ 2 * Real.cos φ)
    (g' := fun t : ℝ ↦ π * t ^ 2 * Real.sin φ ^ 2 * Real.cos φ)
    (by fun_prop)
    (fun t _ ↦ by
      have h := ((((hasDerivAt_id t).pow 3).const_mul ((1 / 3) * π)).mul_const
        (Real.sin φ ^ 2)).mul_const (Real.cos φ)
      convert h using 1
      · ext y; rfl
      · simp only [id_eq, Nat.cast_ofNat, mul_one, Nat.reduceSub]; ring)
  obtain ⟨ξ, ⟨hξ0, hξc⟩, hratio⟩ := hcmvt
  have h0 : hypConeVolume 0 φ = 0 := by simp [hypConeVolume, hypConeHeight]
  have hpi : π ≠ 0 := Real.pi_pos.ne'
  have hc_ne : c ≠ 0 := hc0.ne'
  have hξ_ne : ξ ≠ 0 := hξ0.ne'
  have heq : hypConeVolume c φ / ((1 / 3) * π * c ^ 3 * Real.sin φ ^ 2 * Real.cos φ) =
      (Real.sinh ξ / ξ) ^ 2 / (1 + Real.sinh ξ ^ 2 * Real.sin φ ^ 2) := by
    rw [h0, sub_zero] at hratio
    simp only [zero_pow (by norm_num : 3 ≠ 0), mul_zero, zero_mul, sub_zero] at hratio
    have hden1 : (1 / 3) * π * c ^ 3 * Real.sin φ ^ 2 * Real.cos φ ≠ 0 := by positivity
    have hden2 : π * ξ ^ 2 * Real.sin φ ^ 2 * Real.cos φ ≠ 0 := by positivity
    have hden3 : 1 + Real.sinh ξ ^ 2 * Real.sin φ ^ 2 ≠ 0 := by positivity
    field_simp at hratio ⊢
    linarith
  rw [heq]
  exact hδ_ball hξ0 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hξ0]
    exact lt_trans hξc hcδ)

end SovietLean.Lobachevsky1837
