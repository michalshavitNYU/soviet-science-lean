module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# S. A. Chaplygin (1903), *О катании шара по горизонтальной плоскости*

Original title: *О катании шара по горизонтальной плоскости* ("On a ball's rolling on a
horizontal plane"), *Matematicheskii Sbornik* **24** (1903), no. 1, 139–168.

Entry: `entries/mechanics/1903-chaplygin-rolling-ball/`.

## Overview

Sergei Alekseevich Chaplygin (1869–1942) introduced the **Chaplygin sphere**: a dynamically
asymmetric rigid sphere of mass $m$, radius $a$, and principal moments of inertia
$I_1, I_2, I_3 > 0$, whose geometric center coincides with its center of mass, rolling without
slipping on a horizontal plane. Because the rolling-without-slipping constraint
$v_G + \omega \times (-a\gamma) = 0$ is non-integrable (nonholonomic), the reduced system on
$\mathbb{R}^3 \times S^2$ is **not** canonical Hamiltonian and does **not** preserve standard
Lebesgue phase-space volume in $(K, \gamma)$ coordinates. Nevertheless, Chaplygin proved that
the system possesses four independent algebraic first integrals (§1) and an explicit smooth
invariant measure $\mu(\gamma)\, dK\, d\gamma = \Delta(\gamma)^{-1/2}\, dK\, d\gamma$ (§2),
making it integrable by Jacobi's theorem of the last multiplier and explicitly solvable in
hyperelliptic quadratures (§3).

## Main results formalized

1. **Rolling-without-slipping contact operator, determinant, and Sherman–Morrison inverse:**
   - Setting $D = m a^2$, the body-frame angular momentum about the contact point is
     $K = A_\gamma \omega = I\omega + D\bigl(\omega - (\omega \cdot \gamma)\gamma\bigr)
     = I\omega + D\,\gamma \times (\omega \times \gamma)$ (`contactMomentum_eq_cross`).
   - $A_\gamma$ is symmetric (`contactOperator_symmetric`) and strictly positive definite on the
     unit sphere $\|\gamma\|^2 = 1$ (`contactOperator_posDef`).
   - **Chaplygin's scalar function** $\Delta(\gamma) = 1 - D\sum_{i=1}^3 \gamma_i^2/(I_i + D)$
     satisfies $\Delta(\gamma) = \sum_{i=1}^3 \frac{I_i}{I_i + D}\gamma_i^2 \ge
     \min_i \frac{I_i}{I_i + D} > 0$ on $\|\gamma\|^2 = 1$ (`chaplyginDelta_pos`), the exact
     determinant identity $\det(A_\gamma) = (I_1+D)(I_2+D)(I_3+D)\Delta(\gamma)$
     (`chaplygin_det_formula`), and the exact Sherman–Morrison inverse
     $\omega = A_\gamma^{-1} K = J^{-1} K + \frac{D}{\Delta(\gamma)}(J^{-1} K \cdot \gamma)
     J^{-1}\gamma$ (`chaplygin_inverse_formula`).
2. **Chaplygin's equations of motion & all four first integrals (§1):**
   - For solutions of $\dot{K} = K \times \omega$, $\dot{\gamma} = \gamma \times \omega$
     (`ChaplyginSphereAt`), we prove both instantaneous vanishing of derivatives and global
     conservation of all four integrals:
     1. Geometric integral $\|\gamma(t)\|^2 = \|\gamma(0)\|^2$ (`geometric_integral_conserved`),
     2. Total angular momentum squared $\|K(t)\|^2 = \|K(0)\|^2$ (`momentum_sq_conserved`),
     3. Area integral $K(t) \cdot \gamma(t) = K(0) \cdot \gamma(0)$ (`area_integral_conserved`),
     4. Kinetic energy $E(t) = \frac{1}{2} K(t) \cdot \omega(t) = E(0)$ (`energy_conserved`),
        proved via the exact identity $\frac{d}{dt}(K \cdot \omega) = K \cdot \dot{\omega} =
        2 K \cdot \dot{\omega} \implies \dot{E} = 0$.
3. **Chaplygin's invariant measure & Liouville divergence theorem (§2):**
   - Computing the genuine 6D calculus divergence $\operatorname{div}_{(K, \gamma)} X$ of
     $X(K, \gamma) = (K \times \omega(K, \gamma),\, \gamma \times \omega(K, \gamma))$ via
     Mathlib's `deriv`:
     - $\operatorname{div}_K (K \times \omega) = 0$ identically (`chaplygin_divK_eq_zero`),
     - $\operatorname{div}_\gamma (\gamma \times \omega) = \frac{1}{2\Delta}
       \nabla_\gamma \Delta \cdot (\gamma \times \omega)$ (`chaplygin_phaseDiv_eq_half_grad_delta`),
     - **Chaplygin's invariant measure identity (`chaplygin_invariant_measure_div_zero`):**
       for $\mu(\gamma) = \Delta(\gamma)^{-1/2}$, $\operatorname{div}_{(K, \gamma)}(\mu X) = 0$,
     - **Orbital Liouville identity (`chaplygin_orbital_liouville`):**
       $\frac{d}{dt}\log \mu(\gamma(t)) + \operatorname{div} X(K(t), \gamma(t)) = 0$,
     - **Non-Hamiltonianity (`chaplygin_non_hamiltonian_div_ne_zero`):** whenever $D > 0$ and
       the principal moments $I_1, I_2, I_3$ are not all equal, $\operatorname{div} X \neq 0$
       at points on $\|\gamma\|^2 = 1$.
4. **Special cases & steady rotations:**
   - **Euler rigid-body limit ($D = 0$):** recovers Euler's equations with $\Delta = 1$,
     $\mu = 1$, and $\operatorname{div} X = 0$.
   - **Steady vertical rotations** about any principal axis $e_k$ (`steady_rotation_e₁`,
     `steady_rotation_e₂`, `steady_rotation_e₃`).
   - **Dynamically symmetric ball ($I_1 = I_2 = I_3 = I_0$):** $\Delta = I_0 / (I_0 + D)$ is
     constant on $S^2$, $\operatorname{div} X = 0$, and the body-frame angular velocity
     $\omega(t) = \omega(0)$ is strictly constant (`symmetric_ball_omega_const`).
-/

@[expose] public section

namespace SovietLean.Chaplygin1903

open Real

/-! ### 1. Three-dimensional vector algebra -/

/-- A vector in `ℝ³` represented by its three Cartesian coordinates in the body principal frame. -/
@[ext]
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

namespace Vec3

instance : Zero Vec3 := ⟨⟨0, 0, 0⟩⟩
instance : Add Vec3 := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z⟩⟩
instance : Sub Vec3 := ⟨fun u v => ⟨u.x - v.x, u.y - v.y, u.z - v.z⟩⟩
instance : Neg Vec3 := ⟨fun u => ⟨-u.x, -u.y, -u.z⟩⟩
instance : SMul ℝ Vec3 := ⟨fun c u => ⟨c * u.x, c * u.y, c * u.z⟩⟩

@[simp] lemma zero_x : (0 : Vec3).x = 0 := rfl
@[simp] lemma zero_y : (0 : Vec3).y = 0 := rfl
@[simp] lemma zero_z : (0 : Vec3).z = 0 := rfl
@[simp] lemma add_x (u v : Vec3) : (u + v).x = u.x + v.x := rfl
@[simp] lemma add_y (u v : Vec3) : (u + v).y = u.y + v.y := rfl
@[simp] lemma add_z (u v : Vec3) : (u + v).z = u.z + v.z := rfl
@[simp] lemma sub_x (u v : Vec3) : (u - v).x = u.x - v.x := rfl
@[simp] lemma sub_y (u v : Vec3) : (u - v).y = u.y - v.y := rfl
@[simp] lemma sub_z (u v : Vec3) : (u - v).z = u.z - v.z := rfl
@[simp] lemma neg_x (u : Vec3) : (-u).x = -u.x := rfl
@[simp] lemma neg_y (u : Vec3) : (-u).y = -u.y := rfl
@[simp] lemma neg_z (u : Vec3) : (-u).z = -u.z := rfl
@[simp] lemma smul_x (c : ℝ) (u : Vec3) : (c • u).x = c * u.x := rfl
@[simp] lemma smul_y (c : ℝ) (u : Vec3) : (c • u).y = c * u.y := rfl
@[simp] lemma smul_z (c : ℝ) (u : Vec3) : (c • u).z = c * u.z := rfl

end Vec3

/-- Standard Euclidean dot product on `Vec3`. -/
def dot (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

/-- Squared Euclidean norm `‖u‖² = u · u`. -/
def normSq (u : Vec3) : ℝ := dot u u

/-- Standard right-handed cross product on `Vec3`. -/
def cross (u v : Vec3) : Vec3 :=
  ⟨u.y * v.z - u.z * v.y, u.z * v.x - u.x * v.z, u.x * v.y - u.y * v.x⟩

/-- Principal-axis standard basis vectors in the body frame. -/
def e₁ : Vec3 := ⟨1, 0, 0⟩
def e₂ : Vec3 := ⟨0, 1, 0⟩
def e₃ : Vec3 := ⟨0, 0, 1⟩

lemma dot_comm (u v : Vec3) : dot u v = dot v u := by
  unfold dot; ring

lemma normSq_eq (u : Vec3) : normSq u = u.x ^ 2 + u.y ^ 2 + u.z ^ 2 := by
  unfold normSq dot; ring

lemma normSq_nonneg (u : Vec3) : 0 ≤ normSq u := by
  rw [normSq_eq]; positivity

lemma normSq_pos_of_ne_zero {u : Vec3} (hu : u ≠ 0) : 0 < normSq u := by
  rw [normSq_eq]
  by_contra h
  push Not at h
  have hx : u.x = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
  have hy : u.y = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
  have hz : u.z = 0 := by nlinarith [sq_nonneg u.x, sq_nonneg u.y, sq_nonneg u.z]
  exact hu (by ext <;> assumption)

lemma cross_self (u : Vec3) : cross u u = 0 := by
  ext <;> (simp [cross]; ring)

lemma dot_cross_self_left (u v : Vec3) : dot u (cross u v) = 0 := by
  unfold dot cross; ring

lemma dot_cross_self_right (u v : Vec3) : dot v (cross u v) = 0 := by
  unfold dot cross; ring

/-- The vector triple product (BAC–CAB) identity `a × (b × c) = (a · c) b - (a · b) c`. -/
lemma bac_cab (a b c : Vec3) :
    cross a (cross b c) = dot a c • b - dot a b • c := by
  ext <;> simp [cross, dot] <;> ring

/-- Lagrange's identity `‖u × v‖² = ‖u‖² ‖v‖² - (u · v)²`. -/
lemma lagrange_identity (u v : Vec3) :
    normSq (cross u v) = normSq u * normSq v - (dot u v) ^ 2 := by
  unfold normSq dot cross; ring

/-! ### 2. Physical parameters, contact operator, determinant, and Sherman–Morrison inverse -/

/-- Physical parameters of a Chaplygin sphere: principal moments of inertia `I₁, I₂, I₃ > 0`,
mass `m > 0`, and radius `a > 0`. -/
structure ChaplyginParams where
  I₁ : ℝ
  I₂ : ℝ
  I₃ : ℝ
  m : ℝ
  a : ℝ
  hI₁ : 0 < I₁
  hI₂ : 0 < I₂
  hI₃ : 0 < I₃
  hm : 0 < m
  ha : 0 < a

/-- Combined rolling inertia parameter `D = m a²`. -/
def ChaplyginParams.D (p : ChaplyginParams) : ℝ := p.m * p.a ^ 2

lemma ChaplyginParams.D_pos (p : ChaplyginParams) : 0 < p.D :=
  mul_pos p.hm (sq_pos_of_pos p.ha)

/-- Principal-axis inertia tensor applied to angular velocity: `I ω = (I₁ ω₁, I₂ ω₂, I₃ ω₃)`. -/
def inertiaDiag (I₁ I₂ I₃ : ℝ) (ω : Vec3) : Vec3 :=
  ⟨I₁ * ω.x, I₂ * ω.y, I₃ * ω.z⟩

/-- Body-frame angular momentum about the point of contact with the horizontal plane:
`K = A_γ(ω) = I ω + D (ω - (ω · γ) γ)`. -/
def contactMomentum (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3) : Vec3 :=
  inertiaDiag I₁ I₂ I₃ ω + D • (ω - dot ω γ • γ)

/-- On the unit sphere `‖γ‖² = 1`, the nonholonomic rolling-without-slipping momentum
`I ω + D (γ × (ω × γ))` coincides with `contactMomentum I₁ I₂ I₃ D γ ω`. -/
theorem contactMomentum_eq_cross (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3) (hγ : normSq γ = 1) :
    contactMomentum I₁ I₂ I₃ D γ ω =
      inertiaDiag I₁ I₂ I₃ ω + D • cross γ (cross ω γ) := by
  rw [bac_cab, dot_comm γ ω]
  have hgg : dot γ γ = 1 := hγ
  rw [hgg]
  ext <;> simp [contactMomentum, inertiaDiag]

/-- Symmetry of the contact inertia operator: `u · A_γ(v) = A_γ(u) · v`. -/
theorem contactOperator_symmetric (I₁ I₂ I₃ D : ℝ) (γ u v : Vec3) :
    dot u (contactMomentum I₁ I₂ I₃ D γ v) =
      dot (contactMomentum I₁ I₂ I₃ D γ u) v := by
  simp only [contactMomentum, inertiaDiag, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
    Vec3.smul_x, Vec3.smul_y, Vec3.smul_z, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z]
  ring

/-- Quadratic form of the contact operator on the unit sphere `‖γ‖² = 1`:
`ω · A_γ(ω) = I₁ ω₁² + I₂ ω₂² + I₃ ω₃² + D ‖ω × γ‖²`. -/
theorem contactOperator_quadratic_eq (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3) (hγ : normSq γ = 1) :
    dot ω (contactMomentum I₁ I₂ I₃ D γ ω) =
      I₁ * ω.x ^ 2 + I₂ * ω.y ^ 2 + I₃ * ω.z ^ 2 + D * normSq (cross ω γ) := by
  rw [lagrange_identity, hγ, mul_one]
  simp only [contactMomentum, inertiaDiag, normSq, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
    Vec3.smul_x, Vec3.smul_y, Vec3.smul_z, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z]
  ring

/-- Strict positive definiteness of the contact operator `A_γ` on the unit sphere `‖γ‖² = 1`
for `I₁, I₂, I₃ > 0` and `D ≥ 0`. -/
theorem contactOperator_posDef (I₁ I₂ I₃ D : ℝ)
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hD : 0 ≤ D)
    (γ ω : Vec3) (hγ : normSq γ = 1) (hω : ω ≠ 0) :
    0 < dot ω (contactMomentum I₁ I₂ I₃ D γ ω) := by
  rw [contactOperator_quadratic_eq I₁ I₂ I₃ D γ ω hγ]
  have hcross : 0 ≤ D * normSq (cross ω γ) := mul_nonneg hD (normSq_nonneg _)
  have hrot : 0 < I₁ * ω.x ^ 2 + I₂ * ω.y ^ 2 + I₃ * ω.z ^ 2 := by
    by_cases hx : ω.x = 0
    · by_cases hy : ω.y = 0
      · have hz : ω.z ≠ 0 := by
          intro hz
          exact hω (by ext <;> assumption)
        have : 0 < I₃ * ω.z ^ 2 := mul_pos hI₃ (sq_pos_of_ne_zero hz)
        nlinarith [sq_nonneg ω.x, sq_nonneg ω.y]
      · have : 0 < I₂ * ω.y ^ 2 := mul_pos hI₂ (sq_pos_of_ne_zero hy)
        nlinarith [sq_nonneg ω.x, sq_nonneg ω.z]
    · have : 0 < I₁ * ω.x ^ 2 := mul_pos hI₁ (sq_pos_of_ne_zero hx)
      nlinarith [sq_nonneg ω.y, sq_nonneg ω.z]
  linarith

/-- Explicit `3 × 3` matrix representation of `A_γ = diag(I₁ + D, I₂ + D, I₃ + D) - D γ γᵀ`. -/
def contactMatrix (I₁ I₂ I₃ D : ℝ) (γ : Vec3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![I₁ + D - D * γ.x * γ.x, -D * γ.x * γ.y, -D * γ.x * γ.z;
     -D * γ.y * γ.x, I₂ + D - D * γ.y * γ.y, -D * γ.y * γ.z;
     -D * γ.z * γ.x, -D * γ.z * γ.y, I₃ + D - D * γ.z * γ.z]

/-- `contactMatrix` represents the linear operator `contactMomentum` on `ℝ³`. -/
theorem contactMatrix_mulVec (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3) :
    (contactMatrix I₁ I₂ I₃ D γ).mulVec ![ω.x, ω.y, ω.z] =
      ![(contactMomentum I₁ I₂ I₃ D γ ω).x,
        (contactMomentum I₁ I₂ I₃ D γ ω).y,
        (contactMomentum I₁ I₂ I₃ D γ ω).z] := by
  ext i
  fin_cases i <;>
    simp [contactMatrix, contactMomentum, inertiaDiag, dot, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- Chaplygin's scalar function `Δ(γ) = 1 - D (γ₁² / (I₁ + D) + γ₂² / (I₂ + D) + γ₃² / (I₃ + D))`
governing both the determinant of `A_γ` and the invariant measure density `Δ(γ)^(-1/2)`. -/
noncomputable def chaplyginDelta (I₁ I₂ I₃ D : ℝ) (γ : Vec3) : ℝ :=
  1 - D * (γ.x ^ 2 / (I₁ + D) + γ.y ^ 2 / (I₂ + D) + γ.z ^ 2 / (I₃ + D))

/-- On the unit sphere `‖γ‖² = 1`, Chaplygin's function is a convex combination of `I_i / (I_i + D)`:
`Δ(γ) = (I₁/(I₁+D)) γ₁² + (I₂/(I₂+D)) γ₂² + (I₃/(I₃+D)) γ₃²`. -/
theorem chaplyginDelta_eq_weighted_sum (I₁ I₂ I₃ D : ℝ) (γ : Vec3)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hγ : normSq γ = 1) :
    chaplyginDelta I₁ I₂ I₃ D γ =
      I₁ / (I₁ + D) * γ.x ^ 2 + I₂ / (I₂ + D) * γ.y ^ 2 + I₃ / (I₃ + D) * γ.z ^ 2 := by
  have h1 : γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2 = 1 := by simpa [normSq_eq] using hγ
  unfold chaplyginDelta
  have hterm : ∀ (I x : ℝ), I + D ≠ 0 → x ^ 2 - D * (x ^ 2 / (I + D)) = I / (I + D) * x ^ 2 := by
    intro I x hJ
    field_simp [hJ]
    ring
  calc
    1 - D * (γ.x ^ 2 / (I₁ + D) + γ.y ^ 2 / (I₂ + D) + γ.z ^ 2 / (I₃ + D))
        = (γ.x ^ 2 - D * (γ.x ^ 2 / (I₁ + D))) +
          (γ.y ^ 2 - D * (γ.y ^ 2 / (I₂ + D))) +
          (γ.z ^ 2 - D * (γ.z ^ 2 / (I₃ + D))) := by linarith
    _ = I₁ / (I₁ + D) * γ.x ^ 2 + I₂ / (I₂ + D) * γ.y ^ 2 + I₃ / (I₃ + D) * γ.z ^ 2 := by
        rw [hterm I₁ γ.x hJ₁, hterm I₂ γ.y hJ₂, hterm I₃ γ.z hJ₃]

/-- Uniform positive lower bound on the unit sphere:
`Δ(γ) ≥ min(I₁/(I₁+D), I₂/(I₂+D), I₃/(I₃+D))`. -/
theorem chaplyginDelta_ge_min (I₁ I₂ I₃ D : ℝ)
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hD : 0 ≤ D)
    (γ : Vec3) (hγ : normSq γ = 1) :
    min (I₁ / (I₁ + D)) (min (I₂ / (I₂ + D)) (I₃ / (I₃ + D))) ≤
      chaplyginDelta I₁ I₂ I₃ D γ := by
  have hJ₁ : I₁ + D ≠ 0 := by linarith
  have hJ₂ : I₂ + D ≠ 0 := by linarith
  have hJ₃ : I₃ + D ≠ 0 := by linarith
  rw [chaplyginDelta_eq_weighted_sum I₁ I₂ I₃ D γ hJ₁ hJ₂ hJ₃ hγ]
  set c := min (I₁ / (I₁ + D)) (min (I₂ / (I₂ + D)) (I₃ / (I₃ + D)))
  have hc₁ : c ≤ I₁ / (I₁ + D) := min_le_left _ _
  have hc₂ : c ≤ I₂ / (I₂ + D) := le_trans (min_le_right _ _) (min_le_left _ _)
  have hc₃ : c ≤ I₃ / (I₃ + D) := le_trans (min_le_right _ _) (min_le_right _ _)
  have h1 : γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2 = 1 := by simpa [normSq_eq] using hγ
  have hcx : c * γ.x ^ 2 ≤ I₁ / (I₁ + D) * γ.x ^ 2 := mul_le_mul_of_nonneg_right hc₁ (sq_nonneg _)
  have hcy : c * γ.y ^ 2 ≤ I₂ / (I₂ + D) * γ.y ^ 2 := mul_le_mul_of_nonneg_right hc₂ (sq_nonneg _)
  have hcz : c * γ.z ^ 2 ≤ I₃ / (I₃ + D) * γ.z ^ 2 := mul_le_mul_of_nonneg_right hc₃ (sq_nonneg _)
  calc
    c = c * (γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2) := by rw [h1, mul_one]
    _ = c * γ.x ^ 2 + c * γ.y ^ 2 + c * γ.z ^ 2 := by ring
    _ ≤ I₁ / (I₁ + D) * γ.x ^ 2 + I₂ / (I₂ + D) * γ.y ^ 2 + I₃ / (I₃ + D) * γ.z ^ 2 := by
        linarith

/-- Strict positivity of Chaplygin's function `Δ(γ) > 0` on the unit sphere `‖γ‖² = 1`. -/
theorem chaplyginDelta_pos (I₁ I₂ I₃ D : ℝ)
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hD : 0 ≤ D)
    (γ : Vec3) (hγ : normSq γ = 1) :
    0 < chaplyginDelta I₁ I₂ I₃ D γ := by
  have hmin : 0 < min (I₁ / (I₁ + D)) (min (I₂ / (I₂ + D)) (I₃ / (I₃ + D))) :=
    lt_min (div_pos hI₁ (by linarith))
      (lt_min (div_pos hI₂ (by linarith)) (div_pos hI₃ (by linarith)))
  exact lt_of_lt_of_le hmin (chaplyginDelta_ge_min I₁ I₂ I₃ D hI₁ hI₂ hI₃ hD γ hγ)

/-- Upper bound `Δ(γ) ≤ 1` for `I₁, I₂, I₃ > 0` and `D ≥ 0`. -/
theorem chaplyginDelta_le_one (I₁ I₂ I₃ D : ℝ)
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hD : 0 ≤ D) (γ : Vec3) :
    chaplyginDelta I₁ I₂ I₃ D γ ≤ 1 := by
  unfold chaplyginDelta
  have hsum : 0 ≤ γ.x ^ 2 / (I₁ + D) + γ.y ^ 2 / (I₂ + D) + γ.z ^ 2 / (I₃ + D) := by
    have h1 : 0 ≤ γ.x ^ 2 / (I₁ + D) := div_nonneg (sq_nonneg _) (by linarith)
    have h2 : 0 ≤ γ.y ^ 2 / (I₂ + D) := div_nonneg (sq_nonneg _) (by linarith)
    have h3 : 0 ≤ γ.z ^ 2 / (I₃ + D) := div_nonneg (sq_nonneg _) (by linarith)
    linarith
  nlinarith

/-- Exact determinant formula (matrix determinant lemma for `A_γ = J - D γ γᵀ`):
`det(A_γ) = (I₁ + D)(I₂ + D)(I₃ + D) Δ(γ)`. -/
theorem chaplygin_det_formula (I₁ I₂ I₃ D : ℝ) (γ : Vec3)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0) :
    (contactMatrix I₁ I₂ I₃ D γ).det =
      (I₁ + D) * (I₂ + D) * (I₃ + D) * chaplyginDelta I₁ I₂ I₃ D γ := by
  rw [Matrix.det_fin_three]
  simp [contactMatrix, chaplyginDelta]
  field_simp [hJ₁, hJ₂, hJ₃]
  ring

/-- Inverse diagonal operator `J⁻¹ v = (v₁/(I₁+D), v₂/(I₂+D), v₃/(I₃+D))`. -/
noncomputable def diagInv (I₁ I₂ I₃ D : ℝ) (v : Vec3) : Vec3 :=
  ⟨v.x / (I₁ + D), v.y / (I₂ + D), v.z / (I₃ + D)⟩

/-- Explicit Sherman–Morrison inverse of the contact inertia operator `A_γ`:
`ω = A_γ⁻¹ K = J⁻¹ K + (D / Δ(γ)) (J⁻¹ K · γ) J⁻¹ γ`. -/
noncomputable def contactInv (I₁ I₂ I₃ D : ℝ) (γ K : Vec3) : Vec3 :=
  diagInv I₁ I₂ I₃ D K +
    (D / chaplyginDelta I₁ I₂ I₃ D γ * dot (diagInv I₁ I₂ I₃ D K) γ) •
      diagInv I₁ I₂ I₃ D γ

private lemma D_mul_dot_diagInv_self (I₁ I₂ I₃ D : ℝ) (γ : Vec3) :
    D * dot (diagInv I₁ I₂ I₃ D γ) γ = 1 - chaplyginDelta I₁ I₂ I₃ D γ := by
  unfold dot diagInv chaplyginDelta
  ring

/-- Right inverse identity: `A_γ(A_γ⁻¹ K) = K` whenever `I_i + D ≠ 0` and `Δ(γ) ≠ 0`. -/
theorem chaplygin_inverse_right (I₁ I₂ I₃ D : ℝ) (γ K : Vec3)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    contactMomentum I₁ I₂ I₃ D γ (contactInv I₁ I₂ I₃ D γ K) = K := by
  set Δ := chaplyginDelta I₁ I₂ I₃ D γ
  set s := dot (diagInv I₁ I₂ I₃ D K) γ
  set c := D / Δ * s
  have hDγ : D * dot (diagInv I₁ I₂ I₃ D γ) γ = 1 - Δ := D_mul_dot_diagInv_self I₁ I₂ I₃ D γ
  have hdot : D * dot (contactInv I₁ I₂ I₃ D γ K) γ = c := by
    have hlin : dot (contactInv I₁ I₂ I₃ D γ K) γ = s + c * dot (diagInv I₁ I₂ I₃ D γ) γ := by
      simp only [contactInv, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
        Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
      dsimp only [c, s, Δ]
      simp only [dot]
      ring
    calc
      D * dot (contactInv I₁ I₂ I₃ D γ K) γ
          = D * s + (D / Δ * s) * (D * dot (diagInv I₁ I₂ I₃ D γ) γ) := by rw [hlin]; ring
      _ = D * s + (D / Δ * s) * (1 - Δ) := by rw [hDγ]
      _ = c := by dsimp [c]; field_simp [hΔ]; ring
  ext
  · simp only [contactMomentum, inertiaDiag, Vec3.add_x, Vec3.sub_x, Vec3.smul_x]
    have hx : (contactInv I₁ I₂ I₃ D γ K).x = K.x / (I₁ + D) + c * (γ.x / (I₁ + D)) := rfl
    calc
      I₁ * (contactInv I₁ I₂ I₃ D γ K).x +
          D * ((contactInv I₁ I₂ I₃ D γ K).x - dot (contactInv I₁ I₂ I₃ D γ K) γ * γ.x)
          = (I₁ + D) * (contactInv I₁ I₂ I₃ D γ K).x -
              (D * dot (contactInv I₁ I₂ I₃ D γ K) γ) * γ.x := by ring
      _ = (I₁ + D) * (K.x / (I₁ + D) + c * (γ.x / (I₁ + D))) - c * γ.x := by rw [hx, hdot]
      _ = K.x := by field_simp [hJ₁]; ring
  · simp only [contactMomentum, inertiaDiag, Vec3.add_y, Vec3.sub_y, Vec3.smul_y]
    have hy : (contactInv I₁ I₂ I₃ D γ K).y = K.y / (I₂ + D) + c * (γ.y / (I₂ + D)) := rfl
    calc
      I₂ * (contactInv I₁ I₂ I₃ D γ K).y +
          D * ((contactInv I₁ I₂ I₃ D γ K).y - dot (contactInv I₁ I₂ I₃ D γ K) γ * γ.y)
          = (I₂ + D) * (contactInv I₁ I₂ I₃ D γ K).y -
              (D * dot (contactInv I₁ I₂ I₃ D γ K) γ) * γ.y := by ring
      _ = (I₂ + D) * (K.y / (I₂ + D) + c * (γ.y / (I₂ + D))) - c * γ.y := by rw [hy, hdot]
      _ = K.y := by field_simp [hJ₂]; ring
  · simp only [contactMomentum, inertiaDiag, Vec3.add_z, Vec3.sub_z, Vec3.smul_z]
    have hz : (contactInv I₁ I₂ I₃ D γ K).z = K.z / (I₃ + D) + c * (γ.z / (I₃ + D)) := rfl
    calc
      I₃ * (contactInv I₁ I₂ I₃ D γ K).z +
          D * ((contactInv I₁ I₂ I₃ D γ K).z - dot (contactInv I₁ I₂ I₃ D γ K) γ * γ.z)
          = (I₃ + D) * (contactInv I₁ I₂ I₃ D γ K).z -
              (D * dot (contactInv I₁ I₂ I₃ D γ K) γ) * γ.z := by ring
      _ = (I₃ + D) * (K.z / (I₃ + D) + c * (γ.z / (I₃ + D))) - c * γ.z := by rw [hz, hdot]
      _ = K.z := by field_simp [hJ₃]; ring

/-- Left inverse identity: `A_γ⁻¹(A_γ ω) = ω` whenever `I_i + D ≠ 0` and `Δ(γ) ≠ 0`. -/
theorem chaplygin_inverse_left (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    contactInv I₁ I₂ I₃ D γ (contactMomentum I₁ I₂ I₃ D γ ω) = ω := by
  set Δ := chaplyginDelta I₁ I₂ I₃ D γ
  set K := contactMomentum I₁ I₂ I₃ D γ ω
  have hDγ : D * dot (diagInv I₁ I₂ I₃ D γ) γ = 1 - Δ := D_mul_dot_diagInv_self I₁ I₂ I₃ D γ
  have hJK : diagInv I₁ I₂ I₃ D K = ω - (D * dot ω γ) • diagInv I₁ I₂ I₃ D γ := by
    ext
    · simp only [K, contactMomentum, inertiaDiag, diagInv, Vec3.add_x, Vec3.sub_x, Vec3.smul_x]
      field_simp [hJ₁]; ring
    · simp only [K, contactMomentum, inertiaDiag, diagInv, Vec3.add_y, Vec3.sub_y, Vec3.smul_y]
      field_simp [hJ₂]; ring
    · simp only [K, contactMomentum, inertiaDiag, diagInv, Vec3.add_z, Vec3.sub_z, Vec3.smul_z]
      field_simp [hJ₃]; ring
  have hdot : dot (diagInv I₁ I₂ I₃ D K) γ = Δ * dot ω γ := by
    rw [hJK]
    have hlin : dot (ω - (D * dot ω γ) • diagInv I₁ I₂ I₃ D γ) γ =
        dot ω γ - (dot ω γ) * (D * dot (diagInv I₁ I₂ I₃ D γ) γ) := by
      simp only [dot, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
      ring
    rw [hlin, hDγ]
    ring
  have hcoeff : D / Δ * dot (diagInv I₁ I₂ I₃ D K) γ = D * dot ω γ := by
    rw [hdot]; field_simp [hΔ]
  unfold contactInv
  change diagInv I₁ I₂ I₃ D K + (D / Δ * dot (diagInv I₁ I₂ I₃ D K) γ) • diagInv I₁ I₂ I₃ D γ = ω
  rw [hcoeff, hJK]
  ext <;> simp

/-- Combined Sherman–Morrison inverse formula: `A_γ` and `contactInv` are two-sided inverses. -/
theorem chaplygin_inverse_formula (I₁ I₂ I₃ D : ℝ) (γ : Vec3)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    (∀ K, contactMomentum I₁ I₂ I₃ D γ (contactInv I₁ I₂ I₃ D γ K) = K) ∧
    (∀ ω, contactInv I₁ I₂ I₃ D γ (contactMomentum I₁ I₂ I₃ D γ ω) = ω) :=
  ⟨fun K => chaplygin_inverse_right I₁ I₂ I₃ D γ K hJ₁ hJ₂ hJ₃ hΔ,
   fun ω => chaplygin_inverse_left I₁ I₂ I₃ D γ ω hJ₁ hJ₂ hJ₃ hΔ⟩

/-- Symmetry of the inverse contact operator: `u · A_γ⁻¹(v) = A_γ⁻¹(u) · v`. -/
theorem contactInv_symmetric (I₁ I₂ I₃ D : ℝ) (γ u v : Vec3) :
    dot u (contactInv I₁ I₂ I₃ D γ v) = dot (contactInv I₁ I₂ I₃ D γ u) v := by
  simp only [contactInv, diagInv, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
    Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
  ring

/-! ### 3. Chaplygin's equations of motion & all four first integrals (1903, §1) -/

/-- Chaplygin's nonholonomic equations of motion for a rolling sphere at time `t` (§1):
`dK/dt = K × ω`, `dγ/dt = γ × ω`, where `K(s) = A_{γ(s)}(ω(s))`. -/
structure ChaplyginSphereAt (I₁ I₂ I₃ D : ℝ) (ω γ : ℝ → Vec3) (t : ℝ) : Prop where
  dKx : HasDerivAt (fun s => (contactMomentum I₁ I₂ I₃ D (γ s) (ω s)).x)
    (cross (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (ω t)).x t
  dKy : HasDerivAt (fun s => (contactMomentum I₁ I₂ I₃ D (γ s) (ω s)).y)
    (cross (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (ω t)).y t
  dKz : HasDerivAt (fun s => (contactMomentum I₁ I₂ I₃ D (γ s) (ω s)).z)
    (cross (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (ω t)).z t
  dgx : HasDerivAt (fun s => (γ s).x) (cross (γ t) (ω t)).x t
  dgy : HasDerivAt (fun s => (γ s).y) (cross (γ t) (ω t)).y t
  dgz : HasDerivAt (fun s => (γ s).z) (cross (γ t) (ω t)).z t

private lemma const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) :
    ∀ t, f t = f 0 :=
  fun t => is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (hf s).deriv) t 0

private lemma hasDerivAt_of_eq {f : ℝ → ℝ} {a b x : ℝ}
    (h : HasDerivAt f a x) (hab : a = b) : HasDerivAt f b x := hab ▸ h

private lemma hasDerivAt_dot_vec {u v : ℝ → Vec3} {u' v' : Vec3} {t : ℝ}
    (hux : HasDerivAt (fun s => (u s).x) u'.x t)
    (huy : HasDerivAt (fun s => (u s).y) u'.y t)
    (huz : HasDerivAt (fun s => (u s).z) u'.z t)
    (hvx : HasDerivAt (fun s => (v s).x) v'.x t)
    (hvy : HasDerivAt (fun s => (v s).y) v'.y t)
    (hvz : HasDerivAt (fun s => (v s).z) v'.z t) :
    HasDerivAt (fun s => dot (u s) (v s)) (dot u' (v t) + dot (u t) v') t :=
  hasDerivAt_of_eq (((hux.fun_mul hvx).fun_add (huy.fun_mul hvy)).fun_add (huz.fun_mul hvz))
    (by unfold dot; ring)

private lemma hasDerivAt_normSq_vec {u : ℝ → Vec3} {u' : Vec3} {t : ℝ}
    (hux : HasDerivAt (fun s => (u s).x) u'.x t)
    (huy : HasDerivAt (fun s => (u s).y) u'.y t)
    (huz : HasDerivAt (fun s => (u s).z) u'.z t) :
    HasDerivAt (fun s => normSq (u s)) (2 * dot (u t) u') t :=
  hasDerivAt_of_eq (hasDerivAt_dot_vec hux huy huz hux huy huz) (by unfold dot; ring)

/-- **First integral 1 (pointwise):** the geometric integral `‖γ(t)‖²` has zero time derivative. -/
theorem geometric_integral_hasDerivAt {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3} {t : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    HasDerivAt (fun s => normSq (γ s)) 0 t := by
  have hd := hasDerivAt_normSq_vec h.dgx h.dgy h.dgz
  convert hd using 1
  rw [dot_cross_self_left, mul_zero]

/-- **First integral 1 (global):** `‖γ(t)‖² = ‖γ(0)‖²` for all `t ∈ ℝ`. -/
theorem geometric_integral_conserved {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3}
    (h : ∀ t, ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    ∀ t, normSq (γ t) = normSq (γ 0) :=
  const_of_hasDerivAt_zero (fun t => geometric_integral_hasDerivAt (h t))

/-- **First integral 2 (pointwise):** total squared angular momentum `‖K(t)‖²` has zero time
derivative. -/
theorem momentum_sq_hasDerivAt {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3} {t : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    HasDerivAt (fun s => normSq (contactMomentum I₁ I₂ I₃ D (γ s) (ω s))) 0 t := by
  have hd := hasDerivAt_normSq_vec h.dKx h.dKy h.dKz
  convert hd using 1
  rw [dot_cross_self_left, mul_zero]

/-- **First integral 2 (global):** `‖K(t)‖² = ‖K(0)‖²` for all `t ∈ ℝ`. -/
theorem momentum_sq_conserved {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3}
    (h : ∀ t, ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    ∀ t, normSq (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) =
      normSq (contactMomentum I₁ I₂ I₃ D (γ 0) (ω 0)) :=
  const_of_hasDerivAt_zero (fun t => momentum_sq_hasDerivAt (h t))

/-- **First integral 3 (pointwise):** the area (vertical angular momentum) integral `K(t) · γ(t)`
has zero time derivative. -/
theorem area_integral_hasDerivAt {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3} {t : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    HasDerivAt (fun s => dot (contactMomentum I₁ I₂ I₃ D (γ s) (ω s)) (γ s)) 0 t := by
  have hd := hasDerivAt_dot_vec h.dKx h.dKy h.dKz h.dgx h.dgy h.dgz
  convert hd using 1
  unfold dot cross; ring

/-- **First integral 3 (global):** `K(t) · γ(t) = K(0) · γ(0)` for all `t ∈ ℝ`. -/
theorem area_integral_conserved {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3}
    (h : ∀ t, ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    ∀ t, dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (γ t) =
      dot (contactMomentum I₁ I₂ I₃ D (γ 0) (ω 0)) (γ 0) :=
  const_of_hasDerivAt_zero (fun t => area_integral_hasDerivAt (h t))

/-- Kinetic energy of the Chaplygin sphere: `E = ½ K · ω`. -/
noncomputable def kineticEnergy (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3) : ℝ :=
  (1 / 2) * dot (contactMomentum I₁ I₂ I₃ D γ ω) ω

/-- On `‖γ‖² = 1`, kinetic energy splits into rotational plus translational rolling energy:
`E = ½ (I₁ ω₁² + I₂ ω₂² + I₃ ω₃² + D ‖ω × γ‖²)`. -/
theorem kineticEnergy_eq_rotational_plus_rolling (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3)
    (hγ : normSq γ = 1) :
    kineticEnergy I₁ I₂ I₃ D γ ω =
      (1 / 2) * (I₁ * ω.x ^ 2 + I₂ * ω.y ^ 2 + I₃ * ω.z ^ 2 + D * normSq (cross ω γ)) := by
  unfold kineticEnergy
  rw [dot_comm, contactOperator_quadratic_eq I₁ I₂ I₃ D γ ω hγ]

private lemma chaplyginDelta_differentiableAt {I₁ I₂ I₃ D : ℝ} {γ : ℝ → Vec3} {t : ℝ}
    (hgx : DifferentiableAt ℝ (fun s => (γ s).x) t)
    (hgy : DifferentiableAt ℝ (fun s => (γ s).y) t)
    (hgz : DifferentiableAt ℝ (fun s => (γ s).z) t) :
    DifferentiableAt ℝ (fun s => chaplyginDelta I₁ I₂ I₃ D (γ s)) t := by
  unfold chaplyginDelta
  fun_prop

private lemma contactInv_components_differentiableAt {I₁ I₂ I₃ D : ℝ} {K γ : ℝ → Vec3} {t : ℝ}
    (hKx : DifferentiableAt ℝ (fun s => (K s).x) t)
    (hKy : DifferentiableAt ℝ (fun s => (K s).y) t)
    (hKz : DifferentiableAt ℝ (fun s => (K s).z) t)
    (hgx : DifferentiableAt ℝ (fun s => (γ s).x) t)
    (hgy : DifferentiableAt ℝ (fun s => (γ s).y) t)
    (hgz : DifferentiableAt ℝ (fun s => (γ s).z) t)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D (γ t) ≠ 0) :
    DifferentiableAt ℝ (fun s => (contactInv I₁ I₂ I₃ D (γ s) (K s)).x) t ∧
    DifferentiableAt ℝ (fun s => (contactInv I₁ I₂ I₃ D (γ s) (K s)).y) t ∧
    DifferentiableAt ℝ (fun s => (contactInv I₁ I₂ I₃ D (γ s) (K s)).z) t := by
  have hΔd := chaplyginDelta_differentiableAt (I₁ := I₁) (I₂ := I₂) (I₃ := I₃) (D := D) hgx hgy hgz
  have hdot : DifferentiableAt ℝ (fun s => dot (diagInv I₁ I₂ I₃ D (K s)) (γ s)) t := by
    unfold dot diagInv
    fun_prop
  have hcoeff : DifferentiableAt ℝ
      (fun s => D / chaplyginDelta I₁ I₂ I₃ D (γ s) * dot (diagInv I₁ I₂ I₃ D (K s)) (γ s)) t :=
    ((differentiableAt_const D).div hΔd hΔ).mul hdot
  refine ⟨?_, ?_, ?_⟩
  · show DifferentiableAt ℝ (fun s => (K s).x / (I₁ + D) +
      (D / chaplyginDelta I₁ I₂ I₃ D (γ s) * dot (diagInv I₁ I₂ I₃ D (K s)) (γ s)) *
        ((γ s).x / (I₁ + D))) t
    exact (hKx.div_const _).add (hcoeff.mul (hgx.div_const _))
  · show DifferentiableAt ℝ (fun s => (K s).y / (I₂ + D) +
      (D / chaplyginDelta I₁ I₂ I₃ D (γ s) * dot (diagInv I₁ I₂ I₃ D (K s)) (γ s)) *
        ((γ s).y / (I₂ + D))) t
    exact (hKy.div_const _).add (hcoeff.mul (hgy.div_const _))
  · show DifferentiableAt ℝ (fun s => (K s).z / (I₃ + D) +
      (D / chaplyginDelta I₁ I₂ I₃ D (γ s) * dot (diagInv I₁ I₂ I₃ D (K s)) (γ s)) *
        ((γ s).z / (I₃ + D))) t
    exact (hKz.div_const _).add (hcoeff.mul (hgz.div_const _))

/-- Differentiability of `ω` follows automatically from `ChaplyginSphereAt` whenever `Δ(γ(t)) ≠ 0`,
via the Sherman–Morrison inverse `ω = A_γ⁻¹ K`. -/
lemma omega_differentiableAt_of_chaplyginSphereAt {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3} {t : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D (γ t) ≠ 0) :
    DifferentiableAt ℝ (fun s => (ω s).x) t ∧
    DifferentiableAt ℝ (fun s => (ω s).y) t ∧
    DifferentiableAt ℝ (fun s => (ω s).z) t := by
  let K := fun s => contactMomentum I₁ I₂ I₃ D (γ s) (ω s)
  have hinv := contactInv_components_differentiableAt (I₁ := I₁) (I₂ := I₂) (I₃ := I₃) (D := D)
    h.dKx.differentiableAt h.dKy.differentiableAt h.dKz.differentiableAt
    h.dgx.differentiableAt h.dgy.differentiableAt h.dgz.differentiableAt hΔ
  have hΔc : ContinuousAt (fun s => chaplyginDelta I₁ I₂ I₃ D (γ s)) t :=
    (chaplyginDelta_differentiableAt h.dgx.differentiableAt h.dgy.differentiableAt
      h.dgz.differentiableAt).continuousAt
  have hev : ∀ᶠ s in nhds t, chaplyginDelta I₁ I₂ I₃ D (γ s) ≠ 0 :=
    hΔc.eventually_ne hΔ
  have heq : ∀ᶠ s in nhds t, ω s = contactInv I₁ I₂ I₃ D (γ s) (K s) :=
    hev.mono fun s hs => (chaplygin_inverse_left I₁ I₂ I₃ D (γ s) (ω s) hJ₁ hJ₂ hJ₃ hs).symm
  refine ⟨?_, ?_, ?_⟩
  · exact hinv.1.congr_of_eventuallyEq (heq.mono fun s hs => congrArg Vec3.x hs)
  · exact hinv.2.1.congr_of_eventuallyEq (heq.mono fun s hs => congrArg Vec3.y hs)
  · exact hinv.2.2.congr_of_eventuallyEq (heq.mono fun s hs => congrArg Vec3.z hs)

/-- **First integral 4 (pointwise):** the kinetic energy `E(t) = ½ K(t) · ω(t)` has zero time
derivative along any solution of Chaplygin's equations with `Δ(γ(t)) ≠ 0`.

Proof idea: differentiating `K · ω` via `K' = K × ω ⊥ ω` gives `(K · ω)' = K · ω'`, while
differentiating `I ω · ω + D (‖ω‖² - (ω · γ)²)` via `γ' = γ × ω ⊥ ω` gives `2 K · ω'`;
equating the two derivatives yields `K · ω' = 0` and hence `E' = 0`. -/
theorem energy_hasDerivAt {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3} {t : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D (γ t) ≠ 0) :
    HasDerivAt (fun s => kineticEnergy I₁ I₂ I₃ D (γ s) (ω s)) 0 t := by
  obtain ⟨hωx, hωy, hωz⟩ := omega_differentiableAt_of_chaplyginSphereAt h hJ₁ hJ₂ hJ₃ hΔ
  set ω' : Vec3 := ⟨deriv (fun s => (ω s).x) t,
                     deriv (fun s => (ω s).y) t,
                     deriv (fun s => (ω s).z) t⟩
  have hdx : HasDerivAt (fun s => (ω s).x) ω'.x t := hωx.hasDerivAt
  have hdy : HasDerivAt (fun s => (ω s).y) ω'.y t := hωy.hasDerivAt
  have hdz : HasDerivAt (fun s => (ω s).z) ω'.z t := hωz.hasDerivAt
  -- Way 1: differentiate `K · ω` directly using `K' = K × ω ⊥ ω`.
  have hd1 : HasDerivAt (fun s => dot (contactMomentum I₁ I₂ I₃ D (γ s) (ω s)) (ω s))
      (dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) ω') t := by
    have hd := hasDerivAt_dot_vec h.dKx h.dKy h.dKz hdx hdy hdz
    convert hd using 1
    have hperp : dot (cross (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (ω t)) (ω t) = 0 := by
      rw [dot_comm]; exact dot_cross_self_right _ _
    linarith
  -- Way 2: differentiate `I ω · ω + D (‖ω‖² - (ω · γ)²)` using `γ' = γ × ω ⊥ ω`.
  have hdotωγ : HasDerivAt (fun s => dot (ω s) (γ s)) (dot ω' (γ t)) t := by
    have hd := hasDerivAt_dot_vec hdx hdy hdz h.dgx h.dgy h.dgz
    convert hd using 1
    have hperp : dot (ω t) (cross (γ t) (ω t)) = 0 := dot_cross_self_right _ _
    linarith
  have hd2 : HasDerivAt (fun s => dot (contactMomentum I₁ I₂ I₃ D (γ s) (ω s)) (ω s))
      (2 * dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) ω') t := by
    have heq : (fun s => dot (contactMomentum I₁ I₂ I₃ D (γ s) (ω s)) (ω s)) =
        fun s => I₁ * ((ω s).x ^ 2) + I₂ * ((ω s).y ^ 2) + I₃ * ((ω s).z ^ 2) +
          D * (normSq (ω s) - (dot (ω s) (γ s)) ^ 2) := by
      funext s
      simp only [contactMomentum, inertiaDiag, normSq, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
        Vec3.sub_x, Vec3.sub_y, Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
      ring
    rw [heq]
    have h1 := ((hdx.pow 2).const_mul I₁).add ((hdy.pow 2).const_mul I₂)
    have h2 := h1.add ((hdz.pow 2).const_mul I₃)
    have h3 := (hasDerivAt_normSq_vec hdx hdy hdz).sub (hdotωγ.pow 2)
    have h4 := h2.add (h3.const_mul D)
    convert h4 using 1
    simp only [contactMomentum, inertiaDiag, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
      Vec3.sub_x, Vec3.sub_y, Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    ring
  -- Equating the two derivatives yields `K · ω' = 0`.
  have hzero : dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) ω' = 0 := by
    have hu := hd1.unique hd2
    linarith
  have hE : HasDerivAt (fun s => kineticEnergy I₁ I₂ I₃ D (γ s) (ω s))
      ((1 / 2 : ℝ) * dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) ω') t :=
    hd1.const_mul (1 / 2 : ℝ)
  simpa [hzero] using hE

/-- **First integral 4 (global):** kinetic energy `E(t) = ½ K(t) · ω(t)` is conserved for all
`t ∈ ℝ` along any physical Chaplygin sphere trajectory starting on the unit sphere `‖γ(0)‖² = 1`. -/
theorem energy_conserved {I₁ I₂ I₃ D : ℝ}
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hD : 0 ≤ D)
    {ω γ : ℝ → Vec3} (hγ0 : normSq (γ 0) = 1)
    (h : ∀ t, ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    ∀ t, kineticEnergy I₁ I₂ I₃ D (γ t) (ω t) = kineticEnergy I₁ I₂ I₃ D (γ 0) (ω 0) := by
  have hγ : ∀ t, normSq (γ t) = 1 := fun t => by
    rw [geometric_integral_conserved h t, hγ0]
  refine const_of_hasDerivAt_zero (fun t => energy_hasDerivAt (h t)
    (by linarith) (by linarith) (by linarith)
    (ne_of_gt (chaplyginDelta_pos I₁ I₂ I₃ D hI₁ hI₂ hI₃ hD (γ t) (hγ t))))

/-- All four Chaplygin first integrals (1903, §1) are simultaneously conserved along every
solution of Chaplygin's rolling-ball equations on the unit sphere. -/
theorem chaplygin_four_first_integrals {I₁ I₂ I₃ D : ℝ}
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hD : 0 ≤ D)
    {ω γ : ℝ → Vec3} (hγ0 : normSq (γ 0) = 1)
    (h : ∀ t, ChaplyginSphereAt I₁ I₂ I₃ D ω γ t) :
    (∀ t, normSq (γ t) = 1) ∧
    (∀ t, normSq (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) =
          normSq (contactMomentum I₁ I₂ I₃ D (γ 0) (ω 0))) ∧
    (∀ t, dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (γ t) =
          dot (contactMomentum I₁ I₂ I₃ D (γ 0) (ω 0)) (γ 0)) ∧
    (∀ t, kineticEnergy I₁ I₂ I₃ D (γ t) (ω t) =
          kineticEnergy I₁ I₂ I₃ D (γ 0) (ω 0)) :=
  ⟨fun t => by rw [geometric_integral_conserved h t, hγ0],
   momentum_sq_conserved h,
   area_integral_conserved h,
   energy_conserved hI₁ hI₂ hI₃ hD hγ0 h⟩

/-! ### 4. Chaplygin's invariant measure & Liouville divergence identity (1903, §2) -/

/-- The `K`-component `F(K, γ) = K × A_γ⁻¹ K` of the Chaplygin phase-space vector field on `ℝ⁶`. -/
noncomputable def chaplyginFieldK (I₁ I₂ I₃ D : ℝ) (K γ : Vec3) : Vec3 :=
  cross K (contactInv I₁ I₂ I₃ D γ K)

/-- The `γ`-component `G(K, γ) = γ × A_γ⁻¹ K` of the Chaplygin phase-space vector field on `ℝ⁶`. -/
noncomputable def chaplyginFieldG (I₁ I₂ I₃ D : ℝ) (K γ : Vec3) : Vec3 :=
  cross γ (contactInv I₁ I₂ I₃ D γ K)

/-- Chaplygin's invariant measure density `μ(γ) = Δ(γ)^(-1/2) = 1 / √Δ(γ)` in `(K, γ)` coordinates
(1903, §2). -/
noncomputable def chaplyginDensity (I₁ I₂ I₃ D : ℝ) (γ : Vec3) : ℝ :=
  (Real.sqrt (chaplyginDelta I₁ I₂ I₃ D γ))⁻¹

lemma chaplyginDensity_pos {I₁ I₂ I₃ D : ℝ} {γ : Vec3}
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D γ) :
    0 < chaplyginDensity I₁ I₂ I₃ D γ :=
  inv_pos.mpr (Real.sqrt_pos.mpr hΔ)

/-- Equivalence of `chaplyginDensity` with the real power `Δ(γ) ^ (-1/2)`. -/
theorem chaplyginDensity_eq_rpow {I₁ I₂ I₃ D : ℝ} {γ : Vec3}
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D γ) :
    chaplyginDensity I₁ I₂ I₃ D γ = (chaplyginDelta I₁ I₂ I₃ D γ) ^ (-(1 / 2 : ℝ)) := by
  unfold chaplyginDensity
  rw [Real.rpow_neg hΔ.le, Real.sqrt_eq_rpow]

/-- Exact gradient `∇_γ Δ(γ)` of Chaplygin's scalar function. -/
noncomputable def chaplyginDeltaGrad (I₁ I₂ I₃ D : ℝ) (γ : Vec3) : Vec3 :=
  ⟨-2 * D * γ.x / (I₁ + D), -2 * D * γ.y / (I₂ + D), -2 * D * γ.z / (I₃ + D)⟩

/-- `K`-divergence `∑_i ∂F_i/∂K_i` of a vector field component `F : ℝ³ × ℝ³ → ℝ³`. -/
noncomputable def divK (F : Vec3 → Vec3 → Vec3) (K γ : Vec3) : ℝ :=
  deriv (fun t => (F ⟨t, K.y, K.z⟩ γ).x) K.x +
  deriv (fun t => (F ⟨K.x, t, K.z⟩ γ).y) K.y +
  deriv (fun t => (F ⟨K.x, K.y, t⟩ γ).z) K.z

/-- `γ`-divergence `∑_i ∂G_i/∂γ_i` of a vector field component `G : ℝ³ × ℝ³ → ℝ³`. -/
noncomputable def divG (G : Vec3 → Vec3 → Vec3) (K γ : Vec3) : ℝ :=
  deriv (fun t => (G K ⟨t, γ.y, γ.z⟩).x) γ.x +
  deriv (fun t => (G K ⟨γ.x, t, γ.z⟩).y) γ.y +
  deriv (fun t => (G K ⟨γ.x, γ.y, t⟩).z) γ.z

/-- Total 6-dimensional phase-space divergence `div_{(K, γ)} (F, G) = div_K F + div_γ G`. -/
noncomputable def phaseDiv (F G : Vec3 → Vec3 → Vec3) (K γ : Vec3) : ℝ :=
  divK F K γ + divG G K γ

/-! #### Exact partial derivatives in `K` -/

private lemma hasDerivAt_contactInv_Kx (I₁ I₂ I₃ D : ℝ) (K γ : Vec3) :
    HasDerivAt (fun t => (contactInv I₁ I₂ I₃ D γ ⟨t, K.y, K.z⟩).y)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.x / (I₁ + D)) * (γ.y / (I₂ + D))) K.x ∧
    HasDerivAt (fun t => (contactInv I₁ I₂ I₃ D γ ⟨t, K.y, K.z⟩).z)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.x / (I₁ + D)) * (γ.z / (I₃ + D))) K.x := by
  set c := D / chaplyginDelta I₁ I₂ I₃ D γ
  have hdot : HasDerivAt (fun t => dot (diagInv I₁ I₂ I₃ D ⟨t, K.y, K.z⟩) γ)
      (γ.x / (I₁ + D)) K.x :=
    hasDerivAt_of_eq
      (((((hasDerivAt_id' K.x).div_const (I₁ + D)).mul_const γ.x).fun_add
        (hasDerivAt_const K.x (K.y / (I₂ + D) * γ.y))).fun_add
        (hasDerivAt_const K.x (K.z / (I₃ + D) * γ.z)))
      (by ring)
  exact ⟨
    hasDerivAt_of_eq
      ((hasDerivAt_const K.x (K.y / (I₂ + D))).fun_add
        ((hdot.const_mul c).mul_const (γ.y / (I₂ + D)))) (by ring),
    hasDerivAt_of_eq
      ((hasDerivAt_const K.x (K.z / (I₃ + D))).fun_add
        ((hdot.const_mul c).mul_const (γ.z / (I₃ + D)))) (by ring)⟩

private lemma hasDerivAt_contactInv_Ky (I₁ I₂ I₃ D : ℝ) (K γ : Vec3) :
    HasDerivAt (fun t => (contactInv I₁ I₂ I₃ D γ ⟨K.x, t, K.z⟩).x)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.y / (I₂ + D)) * (γ.x / (I₁ + D))) K.y ∧
    HasDerivAt (fun t => (contactInv I₁ I₂ I₃ D γ ⟨K.x, t, K.z⟩).z)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.y / (I₂ + D)) * (γ.z / (I₃ + D))) K.y := by
  set c := D / chaplyginDelta I₁ I₂ I₃ D γ
  have hdot : HasDerivAt (fun t => dot (diagInv I₁ I₂ I₃ D ⟨K.x, t, K.z⟩) γ)
      (γ.y / (I₂ + D)) K.y :=
    hasDerivAt_of_eq
      (((hasDerivAt_const K.y (K.x / (I₁ + D) * γ.x)).fun_add
        (((hasDerivAt_id' K.y).div_const (I₂ + D)).mul_const γ.y)).fun_add
        (hasDerivAt_const K.y (K.z / (I₃ + D) * γ.z)))
      (by ring)
  exact ⟨
    hasDerivAt_of_eq
      ((hasDerivAt_const K.y (K.x / (I₁ + D))).fun_add
        ((hdot.const_mul c).mul_const (γ.x / (I₁ + D)))) (by ring),
    hasDerivAt_of_eq
      ((hasDerivAt_const K.y (K.z / (I₃ + D))).fun_add
        ((hdot.const_mul c).mul_const (γ.z / (I₃ + D)))) (by ring)⟩

private lemma hasDerivAt_contactInv_Kz (I₁ I₂ I₃ D : ℝ) (K γ : Vec3) :
    HasDerivAt (fun t => (contactInv I₁ I₂ I₃ D γ ⟨K.x, K.y, t⟩).x)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.z / (I₃ + D)) * (γ.x / (I₁ + D))) K.z ∧
    HasDerivAt (fun t => (contactInv I₁ I₂ I₃ D γ ⟨K.x, K.y, t⟩).y)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.z / (I₃ + D)) * (γ.y / (I₂ + D))) K.z := by
  set c := D / chaplyginDelta I₁ I₂ I₃ D γ
  have hdot : HasDerivAt (fun t => dot (diagInv I₁ I₂ I₃ D ⟨K.x, K.y, t⟩) γ)
      (γ.z / (I₃ + D)) K.z :=
    hasDerivAt_of_eq
      (((hasDerivAt_const K.z (K.x / (I₁ + D) * γ.x)).fun_add
        (hasDerivAt_const K.z (K.y / (I₂ + D) * γ.y))).fun_add
        (((hasDerivAt_id' K.z).div_const (I₃ + D)).mul_const γ.z))
      (by ring)
  exact ⟨
    hasDerivAt_of_eq
      ((hasDerivAt_const K.z (K.x / (I₁ + D))).fun_add
        ((hdot.const_mul c).mul_const (γ.x / (I₁ + D)))) (by ring),
    hasDerivAt_of_eq
      ((hasDerivAt_const K.z (K.y / (I₂ + D))).fun_add
        ((hdot.const_mul c).mul_const (γ.y / (I₂ + D)))) (by ring)⟩

private lemma hasDerivAt_chaplyginFieldK_diag (I₁ I₂ I₃ D : ℝ) (K γ : Vec3) :
    HasDerivAt (fun t => (chaplyginFieldK I₁ I₂ I₃ D ⟨t, K.y, K.z⟩ γ).x)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.x / (I₁ + D)) *
        (K.y * (γ.z / (I₃ + D)) - K.z * (γ.y / (I₂ + D)))) K.x ∧
    HasDerivAt (fun t => (chaplyginFieldK I₁ I₂ I₃ D ⟨K.x, t, K.z⟩ γ).y)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.y / (I₂ + D)) *
        (K.z * (γ.x / (I₁ + D)) - K.x * (γ.z / (I₃ + D)))) K.y ∧
    HasDerivAt (fun t => (chaplyginFieldK I₁ I₂ I₃ D ⟨K.x, K.y, t⟩ γ).z)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (γ.z / (I₃ + D)) *
        (K.x * (γ.y / (I₂ + D)) - K.y * (γ.x / (I₁ + D)))) K.z := by
  obtain ⟨hx2, hx3⟩ := hasDerivAt_contactInv_Kx I₁ I₂ I₃ D K γ
  obtain ⟨hy1, hy3⟩ := hasDerivAt_contactInv_Ky I₁ I₂ I₃ D K γ
  obtain ⟨hz1, hz2⟩ := hasDerivAt_contactInv_Kz I₁ I₂ I₃ D K γ
  exact ⟨
    hasDerivAt_of_eq ((hx3.const_mul K.y).fun_sub (hx2.const_mul K.z)) (by ring),
    hasDerivAt_of_eq ((hy1.const_mul K.z).fun_sub (hy3.const_mul K.x)) (by ring),
    hasDerivAt_of_eq ((hz2.const_mul K.x).fun_sub (hz1.const_mul K.y)) (by ring)⟩

/-- The `K`-divergence of `K × A_γ⁻¹ K` vanishes identically (by symmetry of `A_γ⁻¹`). -/
theorem chaplygin_divK_eq_zero (I₁ I₂ I₃ D : ℝ) (K γ : Vec3) :
    divK (chaplyginFieldK I₁ I₂ I₃ D) K γ = 0 := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_chaplyginFieldK_diag I₁ I₂ I₃ D K γ
  unfold divK
  rw [h1.deriv, h2.deriv, h3.deriv]
  ring

/-! #### Exact partial derivatives in `γ` -/

private lemma hasDerivAt_chaplyginDelta_gx (I₁ I₂ I₃ D : ℝ) (γ : Vec3) :
    HasDerivAt (fun t => chaplyginDelta I₁ I₂ I₃ D ⟨t, γ.y, γ.z⟩)
      (chaplyginDeltaGrad I₁ I₂ I₃ D γ).x γ.x :=
  hasDerivAt_of_eq
    ((hasDerivAt_const γ.x (1 : ℝ)).fun_sub
      ((((((hasDerivAt_id' γ.x).pow 2).div_const (I₁ + D)).fun_add
        (hasDerivAt_const γ.x (γ.y ^ 2 / (I₂ + D)))).fun_add
        (hasDerivAt_const γ.x (γ.z ^ 2 / (I₃ + D)))).const_mul D))
    (by unfold chaplyginDeltaGrad; ring)

private lemma hasDerivAt_chaplyginDelta_gy (I₁ I₂ I₃ D : ℝ) (γ : Vec3) :
    HasDerivAt (fun t => chaplyginDelta I₁ I₂ I₃ D ⟨γ.x, t, γ.z⟩)
      (chaplyginDeltaGrad I₁ I₂ I₃ D γ).y γ.y :=
  hasDerivAt_of_eq
    ((hasDerivAt_const γ.y (1 : ℝ)).fun_sub
      ((((hasDerivAt_const γ.y (γ.x ^ 2 / (I₁ + D))).fun_add
        (((hasDerivAt_id' γ.y).pow 2).div_const (I₂ + D))).fun_add
        (hasDerivAt_const γ.y (γ.z ^ 2 / (I₃ + D)))).const_mul D))
    (by unfold chaplyginDeltaGrad; ring)

private lemma hasDerivAt_chaplyginDelta_gz (I₁ I₂ I₃ D : ℝ) (γ : Vec3) :
    HasDerivAt (fun t => chaplyginDelta I₁ I₂ I₃ D ⟨γ.x, γ.y, t⟩)
      (chaplyginDeltaGrad I₁ I₂ I₃ D γ).z γ.z :=
  hasDerivAt_of_eq
    ((hasDerivAt_const γ.z (1 : ℝ)).fun_sub
      ((((hasDerivAt_const γ.z (γ.x ^ 2 / (I₁ + D))).fun_add
        (hasDerivAt_const γ.z (γ.y ^ 2 / (I₂ + D)))).fun_add
        (((hasDerivAt_id' γ.z).pow 2).div_const (I₃ + D))).const_mul D))
    (by unfold chaplyginDeltaGrad; ring)

private lemma hasDerivAt_chaplyginFieldG_diag (I₁ I₂ I₃ D : ℝ) (K γ : Vec3)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    HasDerivAt (fun t => (chaplyginFieldG I₁ I₂ I₃ D K ⟨t, γ.y, γ.z⟩).x)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (K.x / (I₁ + D)) *
        (γ.y * (γ.z / (I₃ + D)) - γ.z * (γ.y / (I₂ + D))) +
       2 * D ^ 2 * dot (diagInv I₁ I₂ I₃ D K) γ / chaplyginDelta I₁ I₂ I₃ D γ ^ 2 *
        (γ.x / (I₁ + D)) * (γ.y * (γ.z / (I₃ + D)) - γ.z * (γ.y / (I₂ + D)))) γ.x ∧
    HasDerivAt (fun t => (chaplyginFieldG I₁ I₂ I₃ D K ⟨γ.x, t, γ.z⟩).y)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (K.y / (I₂ + D)) *
        (γ.z * (γ.x / (I₁ + D)) - γ.x * (γ.z / (I₃ + D))) +
       2 * D ^ 2 * dot (diagInv I₁ I₂ I₃ D K) γ / chaplyginDelta I₁ I₂ I₃ D γ ^ 2 *
        (γ.y / (I₂ + D)) * (γ.z * (γ.x / (I₁ + D)) - γ.x * (γ.z / (I₃ + D)))) γ.y ∧
    HasDerivAt (fun t => (chaplyginFieldG I₁ I₂ I₃ D K ⟨γ.x, γ.y, t⟩).z)
      (D / chaplyginDelta I₁ I₂ I₃ D γ * (K.z / (I₃ + D)) *
        (γ.x * (γ.y / (I₂ + D)) - γ.y * (γ.x / (I₁ + D))) +
       2 * D ^ 2 * dot (diagInv I₁ I₂ I₃ D K) γ / chaplyginDelta I₁ I₂ I₃ D γ ^ 2 *
        (γ.z / (I₃ + D)) * (γ.x * (γ.y / (I₂ + D)) - γ.y * (γ.x / (I₁ + D)))) γ.z := by
  set Δ := chaplyginDelta I₁ I₂ I₃ D γ
  set s := dot (diagInv I₁ I₂ I₃ D K) γ
  refine ⟨?_, ?_, ?_⟩
  · have hΔx := hasDerivAt_chaplyginDelta_gx I₁ I₂ I₃ D γ
    have hsx : HasDerivAt (fun t => dot (diagInv I₁ I₂ I₃ D K) ⟨t, γ.y, γ.z⟩)
        (K.x / (I₁ + D)) γ.x :=
      hasDerivAt_of_eq
        ((((hasDerivAt_id' γ.x).const_mul (K.x / (I₁ + D))).fun_add
          (hasDerivAt_const γ.x (K.y / (I₂ + D) * γ.y))).fun_add
          (hasDerivAt_const γ.x (K.z / (I₃ + D) * γ.z)))
        (by ring)
    have hc : HasDerivAt (fun t =>
        D / chaplyginDelta I₁ I₂ I₃ D ⟨t, γ.y, γ.z⟩ * dot (diagInv I₁ I₂ I₃ D K) ⟨t, γ.y, γ.z⟩)
        ((-(D * (chaplyginDeltaGrad I₁ I₂ I₃ D γ).x) / Δ ^ 2) * s +
          (D / Δ) * (K.x / (I₁ + D))) γ.x :=
      hasDerivAt_of_eq (((hasDerivAt_const γ.x D).fun_div hΔx hΔ).fun_mul hsx) (by ring)
    have hωy := (hasDerivAt_const γ.x (K.y / (I₂ + D))).fun_add (hc.mul_const (γ.y / (I₂ + D)))
    have hωz := (hasDerivAt_const γ.x (K.z / (I₃ + D))).fun_add (hc.mul_const (γ.z / (I₃ + D)))
    exact hasDerivAt_of_eq ((hωz.const_mul γ.y).fun_sub (hωy.const_mul γ.z)) (by
      unfold chaplyginDeltaGrad
      simp only [div_eq_mul_inv]
      ring)
  · have hΔy := hasDerivAt_chaplyginDelta_gy I₁ I₂ I₃ D γ
    have hsy : HasDerivAt (fun t => dot (diagInv I₁ I₂ I₃ D K) ⟨γ.x, t, γ.z⟩)
        (K.y / (I₂ + D)) γ.y :=
      hasDerivAt_of_eq
        (((hasDerivAt_const γ.y (K.x / (I₁ + D) * γ.x)).fun_add
          ((hasDerivAt_id' γ.y).const_mul (K.y / (I₂ + D)))).fun_add
          (hasDerivAt_const γ.y (K.z / (I₃ + D) * γ.z)))
        (by ring)
    have hc : HasDerivAt (fun t =>
        D / chaplyginDelta I₁ I₂ I₃ D ⟨γ.x, t, γ.z⟩ * dot (diagInv I₁ I₂ I₃ D K) ⟨γ.x, t, γ.z⟩)
        ((-(D * (chaplyginDeltaGrad I₁ I₂ I₃ D γ).y) / Δ ^ 2) * s +
          (D / Δ) * (K.y / (I₂ + D))) γ.y :=
      hasDerivAt_of_eq (((hasDerivAt_const γ.y D).fun_div hΔy hΔ).fun_mul hsy) (by ring)
    have hωx := (hasDerivAt_const γ.y (K.x / (I₁ + D))).fun_add (hc.mul_const (γ.x / (I₁ + D)))
    have hωz := (hasDerivAt_const γ.y (K.z / (I₃ + D))).fun_add (hc.mul_const (γ.z / (I₃ + D)))
    exact hasDerivAt_of_eq ((hωx.const_mul γ.z).fun_sub (hωz.const_mul γ.x)) (by
      unfold chaplyginDeltaGrad
      simp only [div_eq_mul_inv]
      ring)
  · have hΔz := hasDerivAt_chaplyginDelta_gz I₁ I₂ I₃ D γ
    have hsz : HasDerivAt (fun t => dot (diagInv I₁ I₂ I₃ D K) ⟨γ.x, γ.y, t⟩)
        (K.z / (I₃ + D)) γ.z :=
      hasDerivAt_of_eq
        (((hasDerivAt_const γ.z (K.x / (I₁ + D) * γ.x)).fun_add
          (hasDerivAt_const γ.z (K.y / (I₂ + D) * γ.y))).fun_add
          ((hasDerivAt_id' γ.z).const_mul (K.z / (I₃ + D))))
        (by ring)
    have hc : HasDerivAt (fun t =>
        D / chaplyginDelta I₁ I₂ I₃ D ⟨γ.x, γ.y, t⟩ * dot (diagInv I₁ I₂ I₃ D K) ⟨γ.x, γ.y, t⟩)
        ((-(D * (chaplyginDeltaGrad I₁ I₂ I₃ D γ).z) / Δ ^ 2) * s +
          (D / Δ) * (K.z / (I₃ + D))) γ.z :=
      hasDerivAt_of_eq (((hasDerivAt_const γ.z D).fun_div hΔz hΔ).fun_mul hsz) (by ring)
    have hωx := (hasDerivAt_const γ.z (K.x / (I₁ + D))).fun_add (hc.mul_const (γ.x / (I₁ + D)))
    have hωy := (hasDerivAt_const γ.z (K.y / (I₂ + D))).fun_add (hc.mul_const (γ.y / (I₂ + D)))
    exact hasDerivAt_of_eq ((hωy.const_mul γ.x).fun_sub (hωx.const_mul γ.y)) (by
      unfold chaplyginDeltaGrad
      simp only [div_eq_mul_inv]
      ring)

/-- Explicit rational formula for the `γ`-divergence (and total phase-space divergence) of the
Chaplygin vector field:
`div_γ (γ × A_γ⁻¹ K) = (D / Δ(γ)) (a₁(a₃ - a₂) K₁ γ₂ γ₃ + a₂(a₁ - a₃) K₂ γ₃ γ₁ + a₃(a₂ - a₁) K₃ γ₁ γ₂)`,
where `a_i = 1 / (I_i + D)`. -/
theorem chaplygin_divG_formula (I₁ I₂ I₃ D : ℝ) (K γ : Vec3)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    divG (chaplyginFieldG I₁ I₂ I₃ D) K γ =
      D / chaplyginDelta I₁ I₂ I₃ D γ *
        ((1 / (I₁ + D)) * (1 / (I₃ + D) - 1 / (I₂ + D)) * K.x * γ.y * γ.z +
         (1 / (I₂ + D)) * (1 / (I₁ + D) - 1 / (I₃ + D)) * K.y * γ.z * γ.x +
         (1 / (I₃ + D)) * (1 / (I₂ + D) - 1 / (I₁ + D)) * K.z * γ.x * γ.y) := by
  obtain ⟨h1, h2, h3⟩ := hasDerivAt_chaplyginFieldG_diag I₁ I₂ I₃ D K γ hΔ
  unfold divG
  rw [h1.deriv, h2.deriv, h3.deriv]
  ring

/-- Key divergence-gradient identity (Chaplygin 1903, §2):
`div_{(K, γ)} X = (1 / (2 Δ(γ))) (∇_γ Δ(γ) · (γ × A_γ⁻¹ K))`. -/
theorem chaplygin_phaseDiv_eq_half_grad_delta (I₁ I₂ I₃ D : ℝ) (K γ : Vec3)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    phaseDiv (chaplyginFieldK I₁ I₂ I₃ D) (chaplyginFieldG I₁ I₂ I₃ D) K γ =
      (1 / (2 * chaplyginDelta I₁ I₂ I₃ D γ)) *
        dot (chaplyginDeltaGrad I₁ I₂ I₃ D γ) (chaplyginFieldG I₁ I₂ I₃ D K γ) := by
  unfold phaseDiv
  rw [chaplygin_divK_eq_zero, zero_add, chaplygin_divG_formula I₁ I₂ I₃ D K γ hΔ]
  unfold dot chaplyginDeltaGrad chaplyginFieldG cross contactInv diagInv
  simp only [Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
  field_simp [hΔ]
  ring

private lemma hasDerivAt_chaplyginDensity_coords {I₁ I₂ I₃ D : ℝ} {γ : Vec3}
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D γ) :
    HasDerivAt (fun t => chaplyginDensity I₁ I₂ I₃ D ⟨t, γ.y, γ.z⟩)
      (-(chaplyginDensity I₁ I₂ I₃ D γ) / (2 * chaplyginDelta I₁ I₂ I₃ D γ) *
        (chaplyginDeltaGrad I₁ I₂ I₃ D γ).x) γ.x ∧
    HasDerivAt (fun t => chaplyginDensity I₁ I₂ I₃ D ⟨γ.x, t, γ.z⟩)
      (-(chaplyginDensity I₁ I₂ I₃ D γ) / (2 * chaplyginDelta I₁ I₂ I₃ D γ) *
        (chaplyginDeltaGrad I₁ I₂ I₃ D γ).y) γ.y ∧
    HasDerivAt (fun t => chaplyginDensity I₁ I₂ I₃ D ⟨γ.x, γ.y, t⟩)
      (-(chaplyginDensity I₁ I₂ I₃ D γ) / (2 * chaplyginDelta I₁ I₂ I₃ D γ) *
        (chaplyginDeltaGrad I₁ I₂ I₃ D γ).z) γ.z := by
  have hsq : Real.sqrt (chaplyginDelta I₁ I₂ I₃ D γ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ)
  have hsq2 : Real.sqrt (chaplyginDelta I₁ I₂ I₃ D γ) ^ 2 = chaplyginDelta I₁ I₂ I₃ D γ :=
    Real.sq_sqrt hΔ.le
  have hne : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0 := ne_of_gt hΔ
  exact ⟨
    hasDerivAt_of_eq
      (((Real.hasDerivAt_sqrt hne).comp γ.x
        (hasDerivAt_chaplyginDelta_gx I₁ I₂ I₃ D γ)).fun_inv hsq)
      (by unfold chaplyginDensity; rw [Function.comp_apply, hsq2]; field_simp [hsq, hne]),
    hasDerivAt_of_eq
      (((Real.hasDerivAt_sqrt hne).comp γ.y
        (hasDerivAt_chaplyginDelta_gy I₁ I₂ I₃ D γ)).fun_inv hsq)
      (by unfold chaplyginDensity; rw [Function.comp_apply, hsq2]; field_simp [hsq, hne]),
    hasDerivAt_of_eq
      (((Real.hasDerivAt_sqrt hne).comp γ.z
        (hasDerivAt_chaplyginDelta_gz I₁ I₂ I₃ D γ)).fun_inv hsq)
      (by unfold chaplyginDensity; rw [Function.comp_apply, hsq2]; field_simp [hsq, hne])⟩

/-- **Chaplygin's Invariant Measure Theorem (1903, §2 — Liouville Divergence Identity):**
For the weighted phase-space vector field `μ(γ) • X(K, γ)` with Chaplygin density
`μ(γ) = Δ(γ)^(-1/2) = 1 / √Δ(γ)`, the 6-dimensional divergence vanishes identically:
`div_{(K, γ)} (μ(γ) • (K × A_γ⁻¹ K, γ × A_γ⁻¹ K)) = 0`. -/
theorem chaplygin_invariant_measure_div_zero (I₁ I₂ I₃ D : ℝ) (K γ : Vec3)
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D γ) :
    phaseDiv
      (fun K' γ' => chaplyginDensity I₁ I₂ I₃ D γ' • chaplyginFieldK I₁ I₂ I₃ D K' γ')
      (fun K' γ' => chaplyginDensity I₁ I₂ I₃ D γ' • chaplyginFieldG I₁ I₂ I₃ D K' γ')
      K γ = 0 := by
  have hne : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0 := ne_of_gt hΔ
  obtain ⟨hK1, hK2, hK3⟩ := hasDerivAt_chaplyginFieldK_diag I₁ I₂ I₃ D K γ
  obtain ⟨hG1, hG2, hG3⟩ := hasDerivAt_chaplyginFieldG_diag I₁ I₂ I₃ D K γ hne
  obtain ⟨hμ1, hμ2, hμ3⟩ := hasDerivAt_chaplyginDensity_coords hΔ
  set μ := chaplyginDensity I₁ I₂ I₃ D γ
  -- K-divergence of `μ • F` vanishes because `μ` is independent of `K` and `div_K F = 0`.
  have hdK : divK (fun K' γ' => chaplyginDensity I₁ I₂ I₃ D γ' • chaplyginFieldK I₁ I₂ I₃ D K' γ')
      K γ = 0 := by
    unfold divK
    simp only [Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    rw [(hK1.const_mul μ).deriv, (hK2.const_mul μ).deriv, (hK3.const_mul μ).deriv]
    ring
  -- γ-divergence of `μ • G` equals `μ • div_γ G + ∇_γ μ · G = 0`.
  have hdG : divG (fun K' γ' => chaplyginDensity I₁ I₂ I₃ D γ' • chaplyginFieldG I₁ I₂ I₃ D K' γ')
      K γ =
      μ * divG (chaplyginFieldG I₁ I₂ I₃ D) K γ -
      μ / (2 * chaplyginDelta I₁ I₂ I₃ D γ) *
        dot (chaplyginDeltaGrad I₁ I₂ I₃ D γ) (chaplyginFieldG I₁ I₂ I₃ D K γ) := by
    unfold divG
    simp only [Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    rw [(hμ1.fun_mul hG1).deriv, (hμ2.fun_mul hG2).deriv, (hμ3.fun_mul hG3).deriv,
      hG1.deriv, hG2.deriv, hG3.deriv]
    unfold dot
    ring
  unfold phaseDiv
  rw [hdK, zero_add, hdG]
  have hrel := chaplygin_phaseDiv_eq_half_grad_delta I₁ I₂ I₃ D K γ hne
  unfold phaseDiv at hrel
  rw [chaplygin_divK_eq_zero, zero_add] at hrel
  rw [hrel]
  ring

/-- **Orbital Liouville Equation along Chaplygin trajectories:**
Along any solution `ChaplyginSphereAt I₁ I₂ I₃ D ω γ t` with `Δ(γ(t)) > 0`,
`d/dt (log μ(γ(t))) = -div_{(K, γ)} X(K(t), γ(t))`. -/
theorem chaplygin_orbital_liouville {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3} {t : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D (γ t)) :
    HasDerivAt (fun s => Real.log (chaplyginDensity I₁ I₂ I₃ D (γ s)))
      (-phaseDiv (chaplyginFieldK I₁ I₂ I₃ D) (chaplyginFieldG I₁ I₂ I₃ D)
        (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (γ t)) t := by
  have hne : chaplyginDelta I₁ I₂ I₃ D (γ t) ≠ 0 := ne_of_gt hΔ
  -- First differentiate `Δ(γ(s))` along the trajectory.
  have hdΔ : HasDerivAt (fun s => chaplyginDelta I₁ I₂ I₃ D (γ s))
      (dot (chaplyginDeltaGrad I₁ I₂ I₃ D (γ t)) (cross (γ t) (ω t))) t := by
    unfold chaplyginDelta
    have h1 := ((h.dgx.pow 2).div_const (I₁ + D)).fun_add ((h.dgy.pow 2).div_const (I₂ + D))
    have h2 := h1.fun_add ((h.dgz.pow 2).div_const (I₃ + D))
    have h3 := (hasDerivAt_const t (1 : ℝ)).fun_sub (h2.const_mul D)
    convert h3 using 1
    unfold dot chaplyginDeltaGrad
    ring
  -- Relate `log μ(γ(s)) = -(1/2) log Δ(γ(s))` on a neighborhood of `t` where `Δ > 0`.
  have hlogΔ : HasDerivAt (fun s => -(1 / 2 : ℝ) * Real.log (chaplyginDelta I₁ I₂ I₃ D (γ s)))
      (-(1 / 2 : ℝ) * (dot (chaplyginDeltaGrad I₁ I₂ I₃ D (γ t)) (cross (γ t) (ω t)) /
        chaplyginDelta I₁ I₂ I₃ D (γ t))) t :=
    (hdΔ.log hne).const_mul (-(1 / 2 : ℝ))
  have hev : ∀ᶠ s in nhds t, 0 < chaplyginDelta I₁ I₂ I₃ D (γ s) :=
    hdΔ.continuousAt.eventually (lt_mem_nhds hΔ)
  have heq : (fun s => Real.log (chaplyginDensity I₁ I₂ I₃ D (γ s))) =ᶠ[nhds t]
      (fun s => -(1 / 2 : ℝ) * Real.log (chaplyginDelta I₁ I₂ I₃ D (γ s))) := by
    filter_upwards [hev] with s hs
    rw [chaplyginDensity_eq_rpow hs, Real.log_rpow hs]
  have hlogμ := hlogΔ.congr_of_eventuallyEq heq
  convert hlogμ using 1
  rw [chaplygin_phaseDiv_eq_half_grad_delta I₁ I₂ I₃ D _ (γ t) hne]
  unfold chaplyginFieldG
  rw [chaplygin_inverse_left I₁ I₂ I₃ D (γ t) (ω t) hJ₁ hJ₂ hJ₃ hne]
  ring

/-- **Genuine non-Hamiltonianity:** whenever `D > 0` and the three principal moments of inertia
are not all equal, the Chaplygin sphere vector field has **nonzero** standard Lebesgue divergence
at physical unit-sphere states `‖γ‖² = 1`. Thus the system does not preserve Lebesgue volume in
`(K, γ)` coordinates, even though it preserves Chaplygin's weighted volume `Δ(γ)^(-1/2) dK dγ`. -/
theorem chaplygin_non_hamiltonian_div_ne_zero (I₁ I₂ I₃ D : ℝ)
    (hI₁ : 0 < I₁) (hI₂ : 0 < I₂) (hI₃ : 0 < I₃) (hD : 0 < D)
    (hne : I₁ ≠ I₂ ∨ I₂ ≠ I₃ ∨ I₃ ≠ I₁) :
    ∃ K γ : Vec3, normSq γ = 1 ∧
      phaseDiv (chaplyginFieldK I₁ I₂ I₃ D) (chaplyginFieldG I₁ I₂ I₃ D) K γ ≠ 0 := by
  have hJ₁ : 0 < I₁ + D := by linarith
  have hJ₂ : 0 < I₂ + D := by linarith
  have hJ₃ : 0 < I₃ + D := by linarith
  set r := (Real.sqrt 2)⁻¹
  have hr2 : r ^ 2 = 1 / 2 := by
    simp [r, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hrr : r * r = 1 / 2 := by simpa [sq] using hr2
  rcases hne with h12 | h23 | h31
  · -- Case `I₁ ≠ I₂`: pick `K = e₃` and `γ = (1/√2, 1/√2, 0)`.
    refine ⟨e₃, ⟨r, r, 0⟩, ?_, ?_⟩
    · rw [normSq_eq]; linarith
    · have hγ : normSq (⟨r, r, 0⟩ : Vec3) = 1 := by rw [normSq_eq]; linarith
      have hΔ : chaplyginDelta I₁ I₂ I₃ D ⟨r, r, 0⟩ ≠ 0 :=
        ne_of_gt (chaplyginDelta_pos I₁ I₂ I₃ D hI₁ hI₂ hI₃ hD.le _ hγ)
      unfold phaseDiv
      rw [chaplygin_divK_eq_zero, zero_add, chaplygin_divG_formula I₁ I₂ I₃ D _ _ hΔ]
      simp only [e₃, mul_zero, zero_mul, zero_add, add_zero, mul_one]
      have hdiff : 1 / (I₂ + D) - 1 / (I₁ + D) ≠ 0 := by
        intro h
        have heq : 1 / (I₂ + D) = 1 / (I₁ + D) := sub_eq_zero.mp h
        have : I₂ + D = I₁ + D := by
          field_simp [hJ₁.ne', hJ₂.ne'] at heq; linarith
        exact h12 (by linarith)
      have hpos : D / chaplyginDelta I₁ I₂ I₃ D ⟨r, r, 0⟩ ≠ 0 :=
        div_ne_zero hD.ne' hΔ
      have hfac : 1 / (I₃ + D) ≠ 0 := one_div_ne_zero hJ₃.ne'
      have hprod : r * r ≠ 0 := by rw [hrr]; norm_num
      have hrewrite :
          D / chaplyginDelta I₁ I₂ I₃ D ⟨r, r, 0⟩ *
            (1 / (I₃ + D) * (1 / (I₂ + D) - 1 / (I₁ + D)) * r * r) =
          (D / chaplyginDelta I₁ I₂ I₃ D ⟨r, r, 0⟩) *
            ((1 / (I₃ + D)) * ((1 / (I₂ + D) - 1 / (I₁ + D)) * (r * r))) := by ring
      rw [hrewrite]
      exact mul_ne_zero hpos (mul_ne_zero hfac (mul_ne_zero hdiff hprod))
  · -- Case `I₂ ≠ I₃`: pick `K = e₁` and `γ = (0, 1/√2, 1/√2)`.
    refine ⟨e₁, ⟨0, r, r⟩, ?_, ?_⟩
    · rw [normSq_eq]; linarith
    · have hγ : normSq (⟨0, r, r⟩ : Vec3) = 1 := by rw [normSq_eq]; linarith
      have hΔ : chaplyginDelta I₁ I₂ I₃ D ⟨0, r, r⟩ ≠ 0 :=
        ne_of_gt (chaplyginDelta_pos I₁ I₂ I₃ D hI₁ hI₂ hI₃ hD.le _ hγ)
      unfold phaseDiv
      rw [chaplygin_divK_eq_zero, zero_add, chaplygin_divG_formula I₁ I₂ I₃ D _ _ hΔ]
      simp only [e₁, mul_zero, zero_mul, add_zero, mul_one]
      have hdiff : 1 / (I₃ + D) - 1 / (I₂ + D) ≠ 0 := by
        intro h
        have heq : 1 / (I₃ + D) = 1 / (I₂ + D) := sub_eq_zero.mp h
        have : I₃ + D = I₂ + D := by
          field_simp [hJ₂.ne', hJ₃.ne'] at heq; linarith
        exact h23 (by linarith)
      have hpos : D / chaplyginDelta I₁ I₂ I₃ D ⟨0, r, r⟩ ≠ 0 :=
        div_ne_zero hD.ne' hΔ
      have hfac : 1 / (I₁ + D) ≠ 0 := one_div_ne_zero hJ₁.ne'
      have hprod : r * r ≠ 0 := by rw [hrr]; norm_num
      have hrewrite :
          D / chaplyginDelta I₁ I₂ I₃ D ⟨0, r, r⟩ *
            (1 / (I₁ + D) * (1 / (I₃ + D) - 1 / (I₂ + D)) * r * r) =
          (D / chaplyginDelta I₁ I₂ I₃ D ⟨0, r, r⟩) *
            ((1 / (I₁ + D)) * ((1 / (I₃ + D) - 1 / (I₂ + D)) * (r * r))) := by ring
      rw [hrewrite]
      exact mul_ne_zero hpos (mul_ne_zero hfac (mul_ne_zero hdiff hprod))
  · -- Case `I₃ ≠ I₁`: pick `K = e₂` and `γ = (1/√2, 0, 1/√2)`.
    refine ⟨e₂, ⟨r, 0, r⟩, ?_, ?_⟩
    · rw [normSq_eq]; linarith
    · have hγ : normSq (⟨r, 0, r⟩ : Vec3) = 1 := by rw [normSq_eq]; linarith
      have hΔ : chaplyginDelta I₁ I₂ I₃ D ⟨r, 0, r⟩ ≠ 0 :=
        ne_of_gt (chaplyginDelta_pos I₁ I₂ I₃ D hI₁ hI₂ hI₃ hD.le _ hγ)
      unfold phaseDiv
      rw [chaplygin_divK_eq_zero, zero_add, chaplygin_divG_formula I₁ I₂ I₃ D _ _ hΔ]
      simp only [e₂, mul_zero, zero_mul, zero_add, add_zero, mul_one]
      have hdiff : 1 / (I₁ + D) - 1 / (I₃ + D) ≠ 0 := by
        intro h
        have heq : 1 / (I₁ + D) = 1 / (I₃ + D) := sub_eq_zero.mp h
        have : I₁ + D = I₃ + D := by
          field_simp [hJ₁.ne', hJ₃.ne'] at heq; linarith
        exact h31 (by linarith)
      have hpos : D / chaplyginDelta I₁ I₂ I₃ D ⟨r, 0, r⟩ ≠ 0 :=
        div_ne_zero hD.ne' hΔ
      have hfac : 1 / (I₂ + D) ≠ 0 := one_div_ne_zero hJ₂.ne'
      have hprod : r * r ≠ 0 := by rw [hrr]; norm_num
      have hrewrite :
          D / chaplyginDelta I₁ I₂ I₃ D ⟨r, 0, r⟩ *
            (1 / (I₂ + D) * (1 / (I₁ + D) - 1 / (I₃ + D)) * r * r) =
          (D / chaplyginDelta I₁ I₂ I₃ D ⟨r, 0, r⟩) *
            ((1 / (I₂ + D)) * ((1 / (I₁ + D) - 1 / (I₃ + D)) * (r * r))) := by ring
      rw [hrewrite]
      exact mul_ne_zero hpos (mul_ne_zero hfac (mul_ne_zero hdiff hprod))

/-! ### 5. Special cases & steady rotations -/

/-- **Euler rigid-body limit (`D = 0`):** the contact momentum reduces to `I ω`. -/
theorem euler_limit_contactMomentum (I₁ I₂ I₃ : ℝ) (γ ω : Vec3) :
    contactMomentum I₁ I₂ I₃ 0 γ ω = inertiaDiag I₁ I₂ I₃ ω := by
  ext <;> simp [contactMomentum, inertiaDiag]

/-- **Euler rigid-body limit (`D = 0`):** Chaplygin's function is identically `1`. -/
theorem euler_limit_chaplyginDelta (I₁ I₂ I₃ : ℝ) (γ : Vec3) :
    chaplyginDelta I₁ I₂ I₃ 0 γ = 1 := by
  simp [chaplyginDelta]

/-- **Euler rigid-body limit (`D = 0`):** Chaplygin's invariant density is identically `1`. -/
theorem euler_limit_chaplyginDensity (I₁ I₂ I₃ : ℝ) (γ : Vec3) :
    chaplyginDensity I₁ I₂ I₃ 0 γ = 1 := by
  simp [chaplyginDensity, euler_limit_chaplyginDelta]

/-- **Euler rigid-body limit (`D = 0`):** the flow is Lebesgue volume-preserving (`div X = 0`). -/
theorem euler_limit_phaseDiv_zero (I₁ I₂ I₃ : ℝ) (K γ : Vec3) :
    phaseDiv (chaplyginFieldK I₁ I₂ I₃ 0) (chaplyginFieldG I₁ I₂ I₃ 0) K γ = 0 := by
  have hΔ : chaplyginDelta I₁ I₂ I₃ 0 γ ≠ 0 := by
    rw [euler_limit_chaplyginDelta]; norm_num
  unfold phaseDiv
  rw [chaplygin_divK_eq_zero, zero_add, chaplygin_divG_formula I₁ I₂ I₃ 0 K γ hΔ]
  ring

/-- **Euler rigid-body limit (`D = 0`):** `ChaplyginSphereAt I₁ I₂ I₃ 0 ω γ t` recovers
Euler's classical rigid-body equations `I₁ ω₁' = (I₂ - I₃) ω₂ ω₃`, etc. -/
theorem euler_limit_equations {I₁ I₂ I₃ : ℝ} {ω γ : ℝ → Vec3} {t : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ 0 ω γ t) :
    HasDerivAt (fun s => I₁ * (ω s).x) ((I₂ - I₃) * (ω t).y * (ω t).z) t ∧
    HasDerivAt (fun s => I₂ * (ω s).y) ((I₃ - I₁) * (ω t).z * (ω t).x) t ∧
    HasDerivAt (fun s => I₃ * (ω s).z) ((I₁ - I₂) * (ω t).x * (ω t).y) t := by
  refine ⟨?_, ?_, ?_⟩
  · convert h.dKx using 1
    · funext s; simp [contactMomentum, inertiaDiag]
    · simp [contactMomentum, inertiaDiag, cross]; ring
  · convert h.dKy using 1
    · funext s; simp [contactMomentum, inertiaDiag]
    · simp [contactMomentum, inertiaDiag, cross]; ring
  · convert h.dKz using 1
    · funext s; simp [contactMomentum, inertiaDiag]
    · simp [contactMomentum, inertiaDiag, cross]; ring

/-- **Steady vertical rotation about principal axis `e₁`:** `ω(t) = Ω e₁`, `γ(t) = e₁` is an
exact equilibrium of the Chaplygin sphere for every spin rate `Ω ∈ ℝ`, with `K = (I₁ Ω) e₁` and
`E = ½ I₁ Ω²`. -/
theorem steady_rotation_e₁ (I₁ I₂ I₃ D Ω : ℝ) :
    (∀ t, ChaplyginSphereAt I₁ I₂ I₃ D (fun _ => Ω • e₁) (fun _ => e₁) t) ∧
    contactMomentum I₁ I₂ I₃ D e₁ (Ω • e₁) = (I₁ * Ω) • e₁ ∧
    kineticEnergy I₁ I₂ I₃ D e₁ (Ω • e₁) = (1 / 2) * I₁ * Ω ^ 2 := by
  have hK : contactMomentum I₁ I₂ I₃ D e₁ (Ω • e₁) = (I₁ * Ω) • e₁ := by
    ext <;> simp [contactMomentum, inertiaDiag, dot, e₁]
  refine ⟨fun t => ?_, hK, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₁]
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₁]
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₁]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₁]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₁]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₁]
  · unfold kineticEnergy
    rw [hK]
    unfold dot e₁
    simp only [Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    ring

/-- **Steady vertical rotation about principal axis `e₂`:** `ω(t) = Ω e₂`, `γ(t) = e₂` is an
exact equilibrium of the Chaplygin sphere for every spin rate `Ω ∈ ℝ`. -/
theorem steady_rotation_e₂ (I₁ I₂ I₃ D Ω : ℝ) :
    (∀ t, ChaplyginSphereAt I₁ I₂ I₃ D (fun _ => Ω • e₂) (fun _ => e₂) t) ∧
    contactMomentum I₁ I₂ I₃ D e₂ (Ω • e₂) = (I₂ * Ω) • e₂ ∧
    kineticEnergy I₁ I₂ I₃ D e₂ (Ω • e₂) = (1 / 2) * I₂ * Ω ^ 2 := by
  have hK : contactMomentum I₁ I₂ I₃ D e₂ (Ω • e₂) = (I₂ * Ω) • e₂ := by
    ext <;> simp [contactMomentum, inertiaDiag, dot, e₂]
  refine ⟨fun t => ?_, hK, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₂]
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₂]
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₂]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₂]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₂]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₂]
  · unfold kineticEnergy
    rw [hK]
    unfold dot e₂
    simp only [Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    ring

/-- **Steady vertical rotation about principal axis `e₃`:** `ω(t) = Ω e₃`, `γ(t) = e₃` is an
exact equilibrium of the Chaplygin sphere for every spin rate `Ω ∈ ℝ`. -/
theorem steady_rotation_e₃ (I₁ I₂ I₃ D Ω : ℝ) :
    (∀ t, ChaplyginSphereAt I₁ I₂ I₃ D (fun _ => Ω • e₃) (fun _ => e₃) t) ∧
    contactMomentum I₁ I₂ I₃ D e₃ (Ω • e₃) = (I₃ * Ω) • e₃ ∧
    kineticEnergy I₁ I₂ I₃ D e₃ (Ω • e₃) = (1 / 2) * I₃ * Ω ^ 2 := by
  have hK : contactMomentum I₁ I₂ I₃ D e₃ (Ω • e₃) = (I₃ * Ω) • e₃ := by
    ext <;> simp [contactMomentum, inertiaDiag, dot, e₃]
  refine ⟨fun t => ?_, hK, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₃]
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₃]
    · convert hasDerivAt_const t _ using 1; rw [hK]; simp [cross, e₃]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₃]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₃]
    · convert hasDerivAt_const t _ using 1; simp [cross, e₃]
  · unfold kineticEnergy
    rw [hK]
    unfold dot e₃
    simp only [Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    ring

/-- **Dynamically symmetric ball (`I₁ = I₂ = I₃ = I₀`):** Chaplygin's function `Δ(γ)` is
constant on the unit sphere `‖γ‖² = 1`, equal to `I₀ / (I₀ + D)`. -/
theorem symmetric_ball_chaplyginDelta (I₀ D : ℝ) (γ : Vec3)
    (hJ : I₀ + D ≠ 0) (hγ : normSq γ = 1) :
    chaplyginDelta I₀ I₀ I₀ D γ = I₀ / (I₀ + D) := by
  rw [chaplyginDelta_eq_weighted_sum I₀ I₀ I₀ D γ hJ hJ hJ hγ]
  have h1 : γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2 = 1 := by simpa [normSq_eq] using hγ
  calc
    I₀ / (I₀ + D) * γ.x ^ 2 + I₀ / (I₀ + D) * γ.y ^ 2 + I₀ / (I₀ + D) * γ.z ^ 2
        = I₀ / (I₀ + D) * (γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2) := by ring
    _ = I₀ / (I₀ + D) := by rw [h1, mul_one]

/-- **Dynamically symmetric ball (`I₁ = I₂ = I₃ = I₀`):** the phase-space divergence vanishes
everywhere (`div X = 0`). -/
theorem symmetric_ball_phaseDiv_zero (I₀ D : ℝ) (K γ : Vec3)
    (hΔ : chaplyginDelta I₀ I₀ I₀ D γ ≠ 0) :
    phaseDiv (chaplyginFieldK I₀ I₀ I₀ D) (chaplyginFieldG I₀ I₀ I₀ D) K γ = 0 := by
  unfold phaseDiv
  rw [chaplygin_divK_eq_zero, zero_add, chaplygin_divG_formula I₀ I₀ I₀ D K γ hΔ]
  ring

private lemma symmetric_ball_dot_contactMomentum_gamma (I₀ D : ℝ) (γ ω : Vec3)
    (hγ : normSq γ = 1) :
    dot (contactMomentum I₀ I₀ I₀ D γ ω) γ = I₀ * dot ω γ := by
  have hs : γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2 = 1 := by simpa [normSq_eq] using hγ
  calc
    dot (contactMomentum I₀ I₀ I₀ D γ ω) γ
        = I₀ * dot ω γ + D * dot ω γ * (1 - (γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2)) := by
          simp only [contactMomentum, inertiaDiag, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
            Vec3.sub_x, Vec3.sub_y, Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
          ring
    _ = I₀ * dot ω γ := by rw [hs]; ring

/-- **Dynamically symmetric ball (`I₁ = I₂ = I₃ = I₀`):** along any rolling trajectory on the
unit sphere, the body-frame angular velocity `ω(t) = ω(0)` is strictly constant in time!
(Meanwhile `γ(t)` precesses about `ω(0)` via `γ' = γ × ω(0)` and
`K(t) = (I₀ + D) ω(0) - D (ω(0) · γ(0)) γ(t)`.) -/
theorem symmetric_ball_omega_const {I₀ D : ℝ} (hI₀ : 0 < I₀) (hD : 0 ≤ D)
    {ω γ : ℝ → Vec3} (hγ0 : normSq (γ 0) = 1)
    (h : ∀ t, ChaplyginSphereAt I₀ I₀ I₀ D ω γ t) :
    ∀ t, ω t = ω 0 := by
  have hJ : I₀ + D ≠ 0 := by linarith
  have hγ : ∀ t, normSq (γ t) = 1 := fun t => by
    rw [geometric_integral_conserved h t, hγ0]
  -- On `‖γ‖² = 1`, `K · γ = I₀ (ω · γ)`, so `ω · γ` is constant along the trajectory.
  have hspin : ∀ t, dot (ω t) (γ t) = dot (ω 0) (γ 0) := by
    intro t
    have harea := area_integral_conserved h t
    rw [symmetric_ball_dot_contactMomentum_gamma I₀ D (γ t) (ω t) (hγ t),
      symmetric_ball_dot_contactMomentum_gamma I₀ D (γ 0) (ω 0) (hγ 0)] at harea
    exact mul_left_cancel₀ hI₀.ne' harea
  set c := dot (ω 0) (γ 0)
  -- Express `(I₀ + D) ω(s) = K(s) + D c γ(s)` and differentiate using `K' = -D c (γ × ω) = -D c γ'`.
  have hident : ∀ s, (I₀ + D) • ω s =
      contactMomentum I₀ I₀ I₀ D (γ s) (ω s) + (D * c) • γ s := by
    intro s
    have hs := hspin s
    ext <;>
      (simp only [contactMomentum, inertiaDiag, Vec3.add_x, Vec3.add_y, Vec3.add_z,
        Vec3.sub_x, Vec3.sub_y, Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
       rw [hs]; ring)
  have hKcross : ∀ s, cross (contactMomentum I₀ I₀ I₀ D (γ s) (ω s)) (ω s) =
      (-(D * c)) • cross (γ s) (ω s) := by
    intro s
    have hs := hspin s
    ext <;>
      (simp only [contactMomentum, inertiaDiag, cross, Vec3.add_x, Vec3.add_y, Vec3.add_z,
        Vec3.sub_x, Vec3.sub_y, Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
       rw [hs]; ring)
  have hconst_x : ∀ t, (I₀ + D) * (ω t).x = (I₀ + D) * (ω 0).x := by
    refine const_of_hasDerivAt_zero (fun t => ?_)
    have heq : (fun s => (I₀ + D) * (ω s).x) =
        fun s => (contactMomentum I₀ I₀ I₀ D (γ s) (ω s)).x + (D * c) * (γ s).x := by
      funext s; exact congrArg Vec3.x (hident s)
    rw [heq]
    have hd := (h t).dKx.fun_add ((h t).dgx.const_mul (D * c))
    convert hd using 1
    rw [congrArg Vec3.x (hKcross t)]
    simp only [Vec3.smul_x]; ring
  have hconst_y : ∀ t, (I₀ + D) * (ω t).y = (I₀ + D) * (ω 0).y := by
    refine const_of_hasDerivAt_zero (fun t => ?_)
    have heq : (fun s => (I₀ + D) * (ω s).y) =
        fun s => (contactMomentum I₀ I₀ I₀ D (γ s) (ω s)).y + (D * c) * (γ s).y := by
      funext s; exact congrArg Vec3.y (hident s)
    rw [heq]
    have hd := (h t).dKy.fun_add ((h t).dgy.const_mul (D * c))
    convert hd using 1
    rw [congrArg Vec3.y (hKcross t)]
    simp only [Vec3.smul_y]; ring
  have hconst_z : ∀ t, (I₀ + D) * (ω t).z = (I₀ + D) * (ω 0).z := by
    refine const_of_hasDerivAt_zero (fun t => ?_)
    have heq : (fun s => (I₀ + D) * (ω s).z) =
        fun s => (contactMomentum I₀ I₀ I₀ D (γ s) (ω s)).z + (D * c) * (γ s).z := by
      funext s; exact congrArg Vec3.z (hident s)
    rw [heq]
    have hd := (h t).dKz.fun_add ((h t).dgz.const_mul (D * c))
    convert hd using 1
    rw [congrArg Vec3.z (hKcross t)]
    simp only [Vec3.smul_z]; ring
  intro t
  ext
  · exact mul_left_cancel₀ hJ (hconst_x t)
  · exact mul_left_cancel₀ hJ (hconst_y t)
  · exact mul_left_cancel₀ hJ (hconst_z t)

/-- **Dynamically symmetric ball (`I₁ = I₂ = I₃ = I₀`):** explicit body-frame evolution of the
contact angular momentum `K(t) + D (ω(0) · γ(0)) γ(t) = (I₀ + D) ω(0)`. -/
theorem symmetric_ball_contactMomentum_eq {I₀ D : ℝ} (hI₀ : 0 < I₀) (hD : 0 ≤ D)
    {ω γ : ℝ → Vec3} (hγ0 : normSq (γ 0) = 1)
    (h : ∀ t, ChaplyginSphereAt I₀ I₀ I₀ D ω γ t) :
    ∀ t, contactMomentum I₀ I₀ I₀ D (γ t) (ω t) + (D * dot (ω 0) (γ 0)) • γ t =
      (I₀ + D) • ω 0 := by
  intro t
  have hω := symmetric_ball_omega_const hI₀ hD hγ0 h t
  have hγ : ∀ s, normSq (γ s) = 1 := fun s => by rw [geometric_integral_conserved h s, hγ0]
  have harea := area_integral_conserved h t
  rw [symmetric_ball_dot_contactMomentum_gamma I₀ D (γ t) (ω t) (hγ t),
    symmetric_ball_dot_contactMomentum_gamma I₀ D (γ 0) (ω 0) (hγ 0)] at harea
  have hspin : dot (ω t) (γ t) = dot (ω 0) (γ 0) := mul_left_cancel₀ hI₀.ne' harea
  ext <;>
    (simp only [contactMomentum, inertiaDiag, Vec3.add_x, Vec3.add_y, Vec3.add_z,
      Vec3.sub_x, Vec3.sub_y, Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
     rw [hspin, hω]; ring)

end SovietLean.Chaplygin1903
