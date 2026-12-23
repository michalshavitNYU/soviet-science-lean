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
5. **Chaplygin's reducing multiplier & Borisov–Mamaev Hamiltonization on $K \cdot \gamma = 0$ (§2–§3):**
   - Setting $L = \Delta(\gamma)^{-1/2} K$ and reparametrizing time by $d\tau = \Delta(\gamma)^{-1/2}\, dt$
     ($dt/d\tau = \Delta(\gamma)^{1/2}$), the physical kinetic energy becomes the polynomial
     Borisov–Mamaev Hamiltonian $H_{\mathrm{BM}}(L, \gamma) = \frac{1}{2}\Delta(\gamma)(L \cdot J^{-1}L)
     + \frac{1}{2} D (L \cdot J^{-1}\gamma)^2$ (`borisovMamaevH_eq_kineticEnergy`).
   - On the zero-area level $K \cdot \gamma = 0$ ($L \cdot \gamma = 0$), the time-rescaled Chaplygin
     system coincides identically with the canonical $\mathfrak{e}(3)$ Lie–Poisson Hamiltonian system
     $\frac{dL}{d\tau} = L \times \nabla_L H_{\mathrm{BM}} + \gamma \times \nabla_\gamma H_{\mathrm{BM}}$,
     $\frac{d\gamma}{d\tau} = \gamma \times \nabla_L H_{\mathrm{BM}}$ (`borisov_mamaev_defect_identity`,
     `borisov_mamaev_hamiltonization`), conserving $H_{\mathrm{BM}}$, $\|\gamma\|^2$, $L \cdot \gamma$,
     and (on $L \cdot \gamma = 0$) $\Delta(\gamma)\|L\|^2 = \|K\|^2$ (`borisov_mamaev_integrals`),
     with identically vanishing 6D Liouville divergence $\operatorname{div}_{(L, \gamma)} = 0$
     (`borisov_mamaev_div_zero`).
6. **Sphero-conical separation of variables & genus-2 hyperelliptic quadratures (§3):**
   - Standard sphero-conical inversion and Vieta identities on $\|K\|^2 = k^2$ (`spheroConical_K_sq`,
     `spheroConical_weighted_K_sq`).
   - Chaplygin's weighted sphero-conical coordinates $(s_1, s_2)$ on the Poisson sphere $\|\gamma\|^2 = 1$,
     defined as the two roots of $R(\gamma, s) = \sum_{i=1}^3 \frac{I_i \gamma_i^2}{J_i - s} = 0$
     ($J_i = I_i + D$, equivalently standard sphero-conical coordinates $\lambda_r = (s_r - D)^{-1}$ of
     $\gamma$ with poles $I_i^{-1}$): existence and interlacing $D < J_1 < s_1 < J_2 < s_2 < J_3$
     (`chaplyginR_exists_roots`), exact inversion formulas (`chaplygin_spheroConical_gamma_sq`),
     factorization $\Delta(\gamma) = \frac{I_1 I_2 I_3}{J_1 J_2 J_3}\frac{s_1 s_2}{(s_1 - D)(s_2 - D)}$
     (`chaplyginDelta_spheroConical`), exact orthogonal eigenbasis of $A_\gamma^{-1}|_{\gamma^\perp}$
     (`chaplygin_eigenvec_contactInv`, `chaplygin_diagonalization`), separated genus-2 hyperelliptic
     ODEs $(s_1 - s_2)^2 (ds_r/d\tau)^2 = \Phi_{\mathrm{Chap}}(s_r)$ (`chaplygin_separation`,
     `chaplygin_separation_rescaled`), reciprocal degree-5 polynomial $\Psi_{\mathrm{Chap}}(u)$
     (`chaplyginPoly5_inv`), and Abel–Jacobi holomorphic 1-form quadratures
     (`chaplygin_abel_jacobi_quadrature`).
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

/-! ### 6. Chaplygin's reducing multiplier & Borisov–Mamaev Hamiltonization (1903, §2–§3) -/

/-- The **Borisov–Mamaev Hamiltonian** in rescaled momentum `L = Δ(γ)^(-1/2) K` and unit normal `γ`:
`H_BM(L, γ) = ½ Δ(γ) (L · J⁻¹ L) + ½ D (L · J⁻¹ γ)²`.
Notice that all denominators `Δ(γ)` cancel identically, leaving a polynomial in `(L, γ)`. -/
noncomputable def borisovMamaevH (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) : ℝ :=
  (1 / 2) * chaplyginDelta I₁ I₂ I₃ D γ * dot L (diagInv I₁ I₂ I₃ D L) +
    (1 / 2) * D * (dot L (diagInv I₁ I₂ I₃ D γ)) ^ 2

/-- Exact `L`-gradient `∇_L H_BM(L, γ) = Δ(γ) J⁻¹ L + D (L · J⁻¹ γ) J⁻¹ γ`. -/
noncomputable def borisovMamaevGradL (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) : Vec3 :=
  chaplyginDelta I₁ I₂ I₃ D γ • diagInv I₁ I₂ I₃ D L +
    (D * dot L (diagInv I₁ I₂ I₃ D γ)) • diagInv I₁ I₂ I₃ D γ

/-- Exact `γ`-gradient `∇_γ H_BM(L, γ) = -D (L · J⁻¹ L) J⁻¹ γ + D (L · J⁻¹ γ) J⁻¹ L`. -/
noncomputable def borisovMamaevGradG (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) : Vec3 :=
  (-D * dot L (diagInv I₁ I₂ I₃ D L)) • diagInv I₁ I₂ I₃ D γ +
    (D * dot L (diagInv I₁ I₂ I₃ D γ)) • diagInv I₁ I₂ I₃ D L

/-- The canonical `e(3)` Lie–Poisson Hamiltonian vector field (`L`-component) for `H_BM`:
`F_{e(3)}(L, γ) = L × ∇_L H_BM + γ × ∇_γ H_BM`. -/
noncomputable def borisovMamaevFieldL (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) : Vec3 :=
  cross L (borisovMamaevGradL I₁ I₂ I₃ D L γ) + cross γ (borisovMamaevGradG I₁ I₂ I₃ D L γ)

/-- The canonical `e(3)` Lie–Poisson Hamiltonian vector field (`γ`-component) for `H_BM`:
`G_{e(3)}(L, γ) = γ × ∇_L H_BM`. -/
noncomputable def borisovMamaevFieldG (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) : Vec3 :=
  cross γ (borisovMamaevGradL I₁ I₂ I₃ D L γ)

/-- The time-rescaled Chaplygin vector field (`L`-component) in `(L = Δ^(-1/2) K, γ)` coordinates
under Chaplygin's reducing-multiplier time reparametrization `dt = Δ(γ)^(1/2) dτ`:
`dL/dτ = L × ∇_L H_BM - (1 / (2 Δ)) (∇_γ Δ · G_{e(3)}) L`. -/
noncomputable def chaplyginRescaledFieldL (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) : Vec3 :=
  cross L (borisovMamaevGradL I₁ I₂ I₃ D L γ) -
    ((1 / (2 * chaplyginDelta I₁ I₂ I₃ D γ)) *
      dot (chaplyginDeltaGrad I₁ I₂ I₃ D γ) (borisovMamaevFieldG I₁ I₂ I₃ D L γ)) • L

/-- `∇_L H_BM(L, γ) = Δ(γ) A_γ⁻¹ L` whenever `Δ(γ) ≠ 0`. -/
theorem borisovMamaevGradL_eq_delta_contactInv (I₁ I₂ I₃ D : ℝ) (L γ : Vec3)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    borisovMamaevGradL I₁ I₂ I₃ D L γ =
      chaplyginDelta I₁ I₂ I₃ D γ • contactInv I₁ I₂ I₃ D γ L := by
  ext <;>
    (simp only [borisovMamaevGradL, contactInv, diagInv, dot,
       Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
     field_simp [hΔ])

/-- With `L = Δ(γ)^(-1/2) K`, the `L`-gradient of `H_BM` equals `Δ(γ)^(1/2) ω`. -/
theorem borisovMamaevGradL_rescaled (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D γ) :
    borisovMamaevGradL I₁ I₂ I₃ D
      ((Real.sqrt (chaplyginDelta I₁ I₂ I₃ D γ))⁻¹ • contactMomentum I₁ I₂ I₃ D γ ω) γ =
      Real.sqrt (chaplyginDelta I₁ I₂ I₃ D γ) • ω := by
  set Δ := chaplyginDelta I₁ I₂ I₃ D γ
  have hne : Δ ≠ 0 := ne_of_gt hΔ
  have hsq : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ)
  have hsq2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  rw [borisovMamaevGradL_eq_delta_contactInv I₁ I₂ I₃ D _ γ hne]
  have hlin : contactInv I₁ I₂ I₃ D γ ((Real.sqrt Δ)⁻¹ • contactMomentum I₁ I₂ I₃ D γ ω) =
      (Real.sqrt Δ)⁻¹ • contactInv I₁ I₂ I₃ D γ (contactMomentum I₁ I₂ I₃ D γ ω) := by
    ext <;>
      (simp only [contactInv, diagInv, dot,
         Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
       ring)
  rw [hlin, chaplygin_inverse_left I₁ I₂ I₃ D γ ω hJ₁ hJ₂ hJ₃ hne]
  have hsc : Δ * (Real.sqrt Δ)⁻¹ = Real.sqrt Δ := by
    calc
      Δ * (Real.sqrt Δ)⁻¹ = Real.sqrt Δ ^ 2 * (Real.sqrt Δ)⁻¹ := by rw [hsq2]
      _ = Real.sqrt Δ := by field_simp [hsq]
  ext <;> (simp only [Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; rw [← mul_assoc, hsc])

/-- **Energy equivalence:** for `L = Δ(γ)^(-1/2) K` (`Δ(γ) > 0`), the Borisov–Mamaev Hamiltonian
`H_BM(L, γ)` equals the physical kinetic energy `E = ½ K · ω`. -/
theorem borisovMamaevH_eq_kineticEnergy (I₁ I₂ I₃ D : ℝ) (γ ω : Vec3)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D γ) :
    borisovMamaevH I₁ I₂ I₃ D
      ((Real.sqrt (chaplyginDelta I₁ I₂ I₃ D γ))⁻¹ • contactMomentum I₁ I₂ I₃ D γ ω) γ =
      kineticEnergy I₁ I₂ I₃ D γ ω := by
  set Δ := chaplyginDelta I₁ I₂ I₃ D γ
  set K := contactMomentum I₁ I₂ I₃ D γ ω
  set L := (Real.sqrt Δ)⁻¹ • K
  have hsq : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ)
  have hgrad := borisovMamaevGradL_rescaled I₁ I₂ I₃ D γ ω hJ₁ hJ₂ hJ₃ hΔ
  have hquad : borisovMamaevH I₁ I₂ I₃ D L γ =
      (1 / 2) * dot L (borisovMamaevGradL I₁ I₂ I₃ D L γ) := by
    simp only [borisovMamaevH, borisovMamaevGradL, diagInv, dot,
      Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    ring
  rw [hquad, hgrad]
  unfold kineticEnergy
  have hdot : dot L (Real.sqrt Δ • ω) = dot K ω := by
    simp only [L, dot, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    field_simp [hsq]
  rw [hdot]

/-- Genuine Mathlib partial derivatives of `H_BM(L, γ)` with respect to `L₁, L₂, L₃`. -/
theorem hasDerivAt_borisovMamaevH_L (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) :
    HasDerivAt (fun t => borisovMamaevH I₁ I₂ I₃ D ⟨t, L.y, L.z⟩ γ)
      (borisovMamaevGradL I₁ I₂ I₃ D L γ).x L.x ∧
    HasDerivAt (fun t => borisovMamaevH I₁ I₂ I₃ D ⟨L.x, t, L.z⟩ γ)
      (borisovMamaevGradL I₁ I₂ I₃ D L γ).y L.y ∧
    HasDerivAt (fun t => borisovMamaevH I₁ I₂ I₃ D ⟨L.x, L.y, t⟩ γ)
      (borisovMamaevGradL I₁ I₂ I₃ D L γ).z L.z := by
  set Δ := chaplyginDelta I₁ I₂ I₃ D γ
  refine ⟨?_, ?_, ?_⟩
  · have hq : HasDerivAt (fun t => dot ⟨t, L.y, L.z⟩ (diagInv I₁ I₂ I₃ D ⟨t, L.y, L.z⟩))
        (2 * L.x / (I₁ + D)) L.x := by
      have h1 := ((hasDerivAt_id' L.x).fun_mul ((hasDerivAt_id' L.x).div_const (I₁ + D))).fun_add
        (hasDerivAt_const L.x (L.y * (L.y / (I₂ + D))))
      have h2 := h1.fun_add (hasDerivAt_const L.x (L.z * (L.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by ring)
    have hl : HasDerivAt (fun t => dot ⟨t, L.y, L.z⟩ (diagInv I₁ I₂ I₃ D γ))
        (γ.x / (I₁ + D)) L.x := by
      have h1 := ((hasDerivAt_id' L.x).mul_const (γ.x / (I₁ + D))).fun_add
        (hasDerivAt_const L.x (L.y * (γ.y / (I₂ + D))))
      have h2 := h1.fun_add (hasDerivAt_const L.x (L.z * (γ.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by ring)
    exact hasDerivAt_of_eq
      ((hq.const_mul ((1 / 2) * Δ)).fun_add ((hl.pow 2).const_mul ((1 / 2) * D)))
      (by simp only [borisovMamaevGradL, diagInv, dot, Vec3.add_x, Vec3.smul_x]; ring)
  · have hq : HasDerivAt (fun t => dot ⟨L.x, t, L.z⟩ (diagInv I₁ I₂ I₃ D ⟨L.x, t, L.z⟩))
        (2 * L.y / (I₂ + D)) L.y := by
      have h1 := (hasDerivAt_const L.y (L.x * (L.x / (I₁ + D)))).fun_add
        ((hasDerivAt_id' L.y).fun_mul ((hasDerivAt_id' L.y).div_const (I₂ + D)))
      have h2 := h1.fun_add (hasDerivAt_const L.y (L.z * (L.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by ring)
    have hl : HasDerivAt (fun t => dot ⟨L.x, t, L.z⟩ (diagInv I₁ I₂ I₃ D γ))
        (γ.y / (I₂ + D)) L.y := by
      have h1 := (hasDerivAt_const L.y (L.x * (γ.x / (I₁ + D)))).fun_add
        ((hasDerivAt_id' L.y).mul_const (γ.y / (I₂ + D)))
      have h2 := h1.fun_add (hasDerivAt_const L.y (L.z * (γ.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by ring)
    exact hasDerivAt_of_eq
      ((hq.const_mul ((1 / 2) * Δ)).fun_add ((hl.pow 2).const_mul ((1 / 2) * D)))
      (by simp only [borisovMamaevGradL, diagInv, dot, Vec3.add_y, Vec3.smul_y]; ring)
  · have hq : HasDerivAt (fun t => dot ⟨L.x, L.y, t⟩ (diagInv I₁ I₂ I₃ D ⟨L.x, L.y, t⟩))
        (2 * L.z / (I₃ + D)) L.z := by
      have h1 := (hasDerivAt_const L.z (L.x * (L.x / (I₁ + D)))).fun_add
        (hasDerivAt_const L.z (L.y * (L.y / (I₂ + D))))
      have h2 := h1.fun_add
        ((hasDerivAt_id' L.z).fun_mul ((hasDerivAt_id' L.z).div_const (I₃ + D)))
      exact hasDerivAt_of_eq h2 (by ring)
    have hl : HasDerivAt (fun t => dot ⟨L.x, L.y, t⟩ (diagInv I₁ I₂ I₃ D γ))
        (γ.z / (I₃ + D)) L.z := by
      have h1 := (hasDerivAt_const L.z (L.x * (γ.x / (I₁ + D)))).fun_add
        (hasDerivAt_const L.z (L.y * (γ.y / (I₂ + D))))
      have h2 := h1.fun_add ((hasDerivAt_id' L.z).mul_const (γ.z / (I₃ + D)))
      exact hasDerivAt_of_eq h2 (by ring)
    exact hasDerivAt_of_eq
      ((hq.const_mul ((1 / 2) * Δ)).fun_add ((hl.pow 2).const_mul ((1 / 2) * D)))
      (by simp only [borisovMamaevGradL, diagInv, dot, Vec3.add_z, Vec3.smul_z]; ring)

/-- Genuine Mathlib partial derivatives of `H_BM(L, γ)` with respect to `γ₁, γ₂, γ₃`. -/
theorem hasDerivAt_borisovMamaevH_G (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) :
    HasDerivAt (fun t => borisovMamaevH I₁ I₂ I₃ D L ⟨t, γ.y, γ.z⟩)
      (borisovMamaevGradG I₁ I₂ I₃ D L γ).x γ.x ∧
    HasDerivAt (fun t => borisovMamaevH I₁ I₂ I₃ D L ⟨γ.x, t, γ.z⟩)
      (borisovMamaevGradG I₁ I₂ I₃ D L γ).y γ.y ∧
    HasDerivAt (fun t => borisovMamaevH I₁ I₂ I₃ D L ⟨γ.x, γ.y, t⟩)
      (borisovMamaevGradG I₁ I₂ I₃ D L γ).z γ.z := by
  set Q := dot L (diagInv I₁ I₂ I₃ D L)
  refine ⟨?_, ?_, ?_⟩
  · have hΔ := hasDerivAt_chaplyginDelta_gx I₁ I₂ I₃ D γ
    have hl : HasDerivAt (fun t => dot L (diagInv I₁ I₂ I₃ D ⟨t, γ.y, γ.z⟩))
        (L.x / (I₁ + D)) γ.x := by
      have h1 := (((hasDerivAt_id' γ.x).div_const (I₁ + D)).const_mul L.x).fun_add
        (hasDerivAt_const γ.x (L.y * (γ.y / (I₂ + D))))
      have h2 := h1.fun_add (hasDerivAt_const γ.x (L.z * (γ.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by ring)
    exact hasDerivAt_of_eq
      (((hΔ.const_mul (1 / 2)).mul_const Q).fun_add ((hl.pow 2).const_mul ((1 / 2) * D)))
      (by simp only [borisovMamaevGradG, chaplyginDeltaGrad, diagInv, dot,
            Vec3.add_x, Vec3.smul_x, Q]; ring)
  · have hΔ := hasDerivAt_chaplyginDelta_gy I₁ I₂ I₃ D γ
    have hl : HasDerivAt (fun t => dot L (diagInv I₁ I₂ I₃ D ⟨γ.x, t, γ.z⟩))
        (L.y / (I₂ + D)) γ.y := by
      have h1 := (hasDerivAt_const γ.y (L.x * (γ.x / (I₁ + D)))).fun_add
        (((hasDerivAt_id' γ.y).div_const (I₂ + D)).const_mul L.y)
      have h2 := h1.fun_add (hasDerivAt_const γ.y (L.z * (γ.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by ring)
    exact hasDerivAt_of_eq
      (((hΔ.const_mul (1 / 2)).mul_const Q).fun_add ((hl.pow 2).const_mul ((1 / 2) * D)))
      (by simp only [borisovMamaevGradG, chaplyginDeltaGrad, diagInv, dot,
            Vec3.add_y, Vec3.smul_y, Q]; ring)
  · have hΔ := hasDerivAt_chaplyginDelta_gz I₁ I₂ I₃ D γ
    have hl : HasDerivAt (fun t => dot L (diagInv I₁ I₂ I₃ D ⟨γ.x, γ.y, t⟩))
        (L.z / (I₃ + D)) γ.z := by
      have h1 := (hasDerivAt_const γ.z (L.x * (γ.x / (I₁ + D)))).fun_add
        (hasDerivAt_const γ.z (L.y * (γ.y / (I₂ + D))))
      have h2 := h1.fun_add (((hasDerivAt_id' γ.z).div_const (I₃ + D)).const_mul L.z)
      exact hasDerivAt_of_eq h2 (by ring)
    exact hasDerivAt_of_eq
      (((hΔ.const_mul (1 / 2)).mul_const Q).fun_add ((hl.pow 2).const_mul ((1 / 2) * D)))
      (by simp only [borisovMamaevGradG, chaplyginDeltaGrad, diagInv, dot,
            Vec3.add_z, Vec3.smul_z, Q]; ring)

/-- **Exact algebraic defect between the `e(3)` Lie–Poisson field and the rescaled Chaplygin field:**
for all `L, γ ∈ ℝ³` with `Δ(γ) ≠ 0`,
`F_{e(3)}(L, γ) - F_{Chap, L}(L, γ) = -D (L · γ) (a₂ a₃ (L × γ)₁, a₃ a₁ (L × γ)₂, a₁ a₂ (L × γ)₃)`,
where `a_i = 1 / (I_i + D)`. Note that the denominator `Δ(γ)` cancels identically. -/
theorem borisov_mamaev_defect_identity (I₁ I₂ I₃ D : ℝ) (L γ : Vec3)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) :
    borisovMamaevFieldL I₁ I₂ I₃ D L γ - chaplyginRescaledFieldL I₁ I₂ I₃ D L γ =
      (-D * dot L γ) •
        ⟨(cross L γ).x / ((I₂ + D) * (I₃ + D)),
         (cross L γ).y / ((I₃ + D) * (I₁ + D)),
         (cross L γ).z / ((I₁ + D) * (I₂ + D))⟩ := by
  have hdot : dot (chaplyginDeltaGrad I₁ I₂ I₃ D γ) (borisovMamaevFieldG I₁ I₂ I₃ D L γ) =
      -2 * D * chaplyginDelta I₁ I₂ I₃ D γ *
        dot (diagInv I₁ I₂ I₃ D γ) (cross γ (diagInv I₁ I₂ I₃ D L)) := by
    simp only [chaplyginDeltaGrad, borisovMamaevFieldG, borisovMamaevGradL, diagInv, cross, dot,
      Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    ring
  have hcoeff : (1 / (2 * chaplyginDelta I₁ I₂ I₃ D γ)) *
      dot (chaplyginDeltaGrad I₁ I₂ I₃ D γ) (borisovMamaevFieldG I₁ I₂ I₃ D L γ) =
      -D * dot (diagInv I₁ I₂ I₃ D γ) (cross γ (diagInv I₁ I₂ I₃ D L)) := by
    rw [hdot]; field_simp [hΔ]
  unfold borisovMamaevFieldL chaplyginRescaledFieldL
  rw [hcoeff]
  ext <;>
    (simp only [borisovMamaevGradG, diagInv, cross, dot,
       Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z,
       Vec3.smul_x, Vec3.smul_y, Vec3.smul_z, div_eq_mul_inv, mul_inv]
     ring)

/-- **Exact coincidence on the zero-area level `L · γ = 0`:**
the time-rescaled Chaplygin vector field equals the canonical `e(3)` Lie–Poisson Hamiltonian
vector field identically whenever `L · γ = 0` and `Δ(γ) ≠ 0`. -/
theorem chaplygin_rescaled_eq_e3_on_zero_area (I₁ I₂ I₃ D : ℝ) (L γ : Vec3)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) (harea : dot L γ = 0) :
    chaplyginRescaledFieldL I₁ I₂ I₃ D L γ = borisovMamaevFieldL I₁ I₂ I₃ D L γ := by
  have hdef := borisov_mamaev_defect_identity I₁ I₂ I₃ D L γ hΔ
  rw [harea, mul_zero] at hdef
  ext
  · have hx := congrArg Vec3.x hdef; simp only [Vec3.sub_x, Vec3.smul_x, zero_mul] at hx; linarith
  · have hy := congrArg Vec3.y hdef; simp only [Vec3.sub_y, Vec3.smul_y, zero_mul] at hy; linarith
  · have hz := congrArg Vec3.z hdef; simp only [Vec3.sub_z, Vec3.smul_z, zero_mul] at hz; linarith

/-- **Canonical `e(3)` Lie–Poisson Hamiltonian system for `H_BM` at rescaled time `τ`.** -/
structure BorisovMamaevAt (I₁ I₂ I₃ D : ℝ) (L γ : ℝ → Vec3) (τ : ℝ) : Prop where
  dLx : HasDerivAt (fun s => (L s).x) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γ τ)).x τ
  dLy : HasDerivAt (fun s => (L s).y) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γ τ)).y τ
  dLz : HasDerivAt (fun s => (L s).z) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γ τ)).z τ
  dgx : HasDerivAt (fun s => (γ s).x) (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γ τ)).x τ
  dgy : HasDerivAt (fun s => (γ s).y) (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γ τ)).y τ
  dgz : HasDerivAt (fun s => (γ s).z) (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γ τ)).z τ

/-- **Borisov–Mamaev Hamiltonization Theorem (trajectory level, `K · γ = 0`):**
Given a Chaplygin sphere solution `(ω, γ)` at physical time `t(τ)` with Chaplygin time
reparametrization `dt/dτ = √Δ(γ(t(τ)))` (`Δ > 0`) on the zero-area level `K · γ = 0`, the
rescaled variables `L(s) = Δ(γ(t(s)))^(-1/2) K(t(s))` and `γ̃(s) = γ(t(s))` satisfy the exact
canonical `e(3)` Lie–Poisson Hamiltonian equations for `H_BM` at `τ`, with
`H_BM(L(τ), γ̃(τ)) = E(t(τ))`. -/
theorem borisov_mamaev_hamiltonization {I₁ I₂ I₃ D : ℝ} {ω γ : ℝ → Vec3} {t : ℝ → ℝ} {τ : ℝ}
    (h : ChaplyginSphereAt I₁ I₂ I₃ D ω γ (t τ))
    (ht : HasDerivAt t (Real.sqrt (chaplyginDelta I₁ I₂ I₃ D (γ (t τ)))) τ)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D (γ (t τ)))
    (harea : dot (contactMomentum I₁ I₂ I₃ D (γ (t τ)) (ω (t τ))) (γ (t τ)) = 0) :
    let L := fun s =>
      (Real.sqrt (chaplyginDelta I₁ I₂ I₃ D (γ (t s))))⁻¹ •
        contactMomentum I₁ I₂ I₃ D (γ (t s)) (ω (t s))
    let γt := fun s => γ (t s)
    BorisovMamaevAt I₁ I₂ I₃ D L γt τ ∧
    borisovMamaevH I₁ I₂ I₃ D (L τ) (γt τ) = kineticEnergy I₁ I₂ I₃ D (γ (t τ)) (ω (t τ)) := by
  intro L γt
  set Δ := chaplyginDelta I₁ I₂ I₃ D (γ (t τ))
  set K := fun s => contactMomentum I₁ I₂ I₃ D (γ s) (ω s)
  have hne : Δ ≠ 0 := ne_of_gt hΔ
  have hsq : Real.sqrt Δ ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hΔ)
  have hsq2 : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ.le
  have hgrad := borisovMamaevGradL_rescaled I₁ I₂ I₃ D (γ (t τ)) (ω (t τ)) hJ₁ hJ₂ hJ₃ hΔ
  have hareaL : dot (L τ) (γt τ) = 0 := by
    simp only [L, γt, dot, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    have ha : (K (t τ)).x * (γ (t τ)).x + (K (t τ)).y * (γ (t τ)).y +
        (K (t τ)).z * (γ (t τ)).z = 0 := harea
    calc
      (Real.sqrt Δ)⁻¹ * (K (t τ)).x * (γ (t τ)).x +
          (Real.sqrt Δ)⁻¹ * (K (t τ)).y * (γ (t τ)).y +
          (Real.sqrt Δ)⁻¹ * (K (t τ)).z * (γ (t τ)).z
          = (Real.sqrt Δ)⁻¹ * ((K (t τ)).x * (γ (t τ)).x + (K (t τ)).y * (γ (t τ)).y +
              (K (t τ)).z * (γ (t τ)).z) := by ring
      _ = 0 := by rw [ha, mul_zero]
  -- Chain rule for `γt(s) = γ(t(s))`:
  have hgx : HasDerivAt (fun s => (γt s).x) (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γt τ)).x τ := by
    have hc := h.dgx.comp τ ht
    refine hasDerivAt_of_eq hc ?_
    show (cross (γ (t τ)) (ω (t τ))).x * Real.sqrt Δ =
      (cross (γ (t τ)) (borisovMamaevGradL I₁ I₂ I₃ D (L τ) (γ (t τ)))).x
    rw [hgrad]
    simp only [cross, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
  have hgy : HasDerivAt (fun s => (γt s).y) (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γt τ)).y τ := by
    have hc := h.dgy.comp τ ht
    refine hasDerivAt_of_eq hc ?_
    show (cross (γ (t τ)) (ω (t τ))).y * Real.sqrt Δ =
      (cross (γ (t τ)) (borisovMamaevGradL I₁ I₂ I₃ D (L τ) (γ (t τ)))).y
    rw [hgrad]
    simp only [cross, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
  have hgz : HasDerivAt (fun s => (γt s).z) (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γt τ)).z τ := by
    have hc := h.dgz.comp τ ht
    refine hasDerivAt_of_eq hc ?_
    show (cross (γ (t τ)) (ω (t τ))).z * Real.sqrt Δ =
      (cross (γ (t τ)) (borisovMamaevGradL I₁ I₂ I₃ D (L τ) (γ (t τ)))).z
    rw [hgrad]
    simp only [cross, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
  -- Derivative of `Δ(γt(s))` and `(√Δ(γt(s)))⁻¹` with respect to `τ`:
  have hdΔ : HasDerivAt (fun s => chaplyginDelta I₁ I₂ I₃ D (γt s))
      (dot (chaplyginDeltaGrad I₁ I₂ I₃ D (γt τ))
        (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γt τ))) τ := by
    unfold chaplyginDelta
    have h1 := ((hgx.pow 2).div_const (I₁ + D)).fun_add ((hgy.pow 2).div_const (I₂ + D))
    have h2 := h1.fun_add ((hgz.pow 2).div_const (I₃ + D))
    have h3 := (hasDerivAt_const τ (1 : ℝ)).fun_sub (h2.const_mul D)
    exact hasDerivAt_of_eq h3 (by unfold dot chaplyginDeltaGrad; ring)
  have hdμ : HasDerivAt (fun s => (Real.sqrt (chaplyginDelta I₁ I₂ I₃ D (γt s)))⁻¹)
      (-(Real.sqrt Δ)⁻¹ / (2 * Δ) *
        dot (chaplyginDeltaGrad I₁ I₂ I₃ D (γt τ))
          (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γt τ))) τ := by
    have hs := ((Real.hasDerivAt_sqrt hne).comp τ hdΔ).fun_inv hsq
    refine hasDerivAt_of_eq hs ?_
    rw [Function.comp_apply, hsq2]
    field_simp [hsq, hne]
  -- Chain rule for `K(t(s))`:
  have hKx := h.dKx.comp τ ht
  have hKy := h.dKy.comp τ ht
  have hKz := h.dKz.comp τ ht
  -- Coincidence of `chaplyginRescaledFieldL` with `borisovMamaevFieldL` on `L · γ = 0`:
  have hcoinc := chaplygin_rescaled_eq_e3_on_zero_area I₁ I₂ I₃ D (L τ) (γt τ) hne hareaL
  -- Product rule for `L(s) = (√Δ(γt(s)))⁻¹ • K(t(s))`:
  have hLx : HasDerivAt (fun s => (L s).x) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γt τ)).x τ := by
    rw [← hcoinc]
    refine hasDerivAt_of_eq (hdμ.fun_mul hKx) ?_
    simp only [chaplyginRescaledFieldL, L, γt, Vec3.sub_x, Vec3.smul_x, cross]
    have hgy' : (borisovMamaevGradL I₁ I₂ I₃ D ((Real.sqrt Δ)⁻¹ • K (t τ)) (γ (t τ))).y =
        Real.sqrt Δ * (ω (t τ)).y := congrArg Vec3.y hgrad
    have hgz' : (borisovMamaevGradL I₁ I₂ I₃ D ((Real.sqrt Δ)⁻¹ • K (t τ)) (γ (t τ))).z =
        Real.sqrt Δ * (ω (t τ)).z := congrArg Vec3.z hgrad
    rw [hgy', hgz']
    simp only [Vec3.smul_y, Vec3.smul_z, Δ]
    ring
  have hLy : HasDerivAt (fun s => (L s).y) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γt τ)).y τ := by
    rw [← hcoinc]
    refine hasDerivAt_of_eq (hdμ.fun_mul hKy) ?_
    simp only [chaplyginRescaledFieldL, L, γt, Vec3.sub_y, Vec3.smul_y, cross]
    have hgx' : (borisovMamaevGradL I₁ I₂ I₃ D ((Real.sqrt Δ)⁻¹ • K (t τ)) (γ (t τ))).x =
        Real.sqrt Δ * (ω (t τ)).x := congrArg Vec3.x hgrad
    have hgz' : (borisovMamaevGradL I₁ I₂ I₃ D ((Real.sqrt Δ)⁻¹ • K (t τ)) (γ (t τ))).z =
        Real.sqrt Δ * (ω (t τ)).z := congrArg Vec3.z hgrad
    rw [hgx', hgz']
    simp only [Vec3.smul_x, Vec3.smul_z, Δ]
    ring
  have hLz : HasDerivAt (fun s => (L s).z) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γt τ)).z τ := by
    rw [← hcoinc]
    refine hasDerivAt_of_eq (hdμ.fun_mul hKz) ?_
    simp only [chaplyginRescaledFieldL, L, γt, Vec3.sub_z, Vec3.smul_z, cross]
    have hgx' : (borisovMamaevGradL I₁ I₂ I₃ D ((Real.sqrt Δ)⁻¹ • K (t τ)) (γ (t τ))).x =
        Real.sqrt Δ * (ω (t τ)).x := congrArg Vec3.x hgrad
    have hgy' : (borisovMamaevGradL I₁ I₂ I₃ D ((Real.sqrt Δ)⁻¹ • K (t τ)) (γ (t τ))).y =
        Real.sqrt Δ * (ω (t τ)).y := congrArg Vec3.y hgrad
    rw [hgx', hgy']
    simp only [Vec3.smul_x, Vec3.smul_y, Δ]
    ring
  exact ⟨⟨hLx, hLy, hLz, hgx, hgy, hgz⟩,
    borisovMamaevH_eq_kineticEnergy I₁ I₂ I₃ D (γ (t τ)) (ω (t τ)) hJ₁ hJ₂ hJ₃ hΔ⟩

/-- **Conservation of all four integrals under the canonical `e(3)` Borisov–Mamaev flow:**
Along any solution `BorisovMamaevAt I₁ I₂ I₃ D L γ τ`:
1. `dH_BM/dτ = 0` (energy),
2. `d(‖γ‖²)/dτ = 0` (`e(3)` Casimir 1),
3. `d(L · γ)/dτ = 0` (`e(3)` Casimir 2 — invariance of the zero-area leaf),
4. On `L · γ = 0`, `d(Δ(γ) ‖L‖²)/dτ = 0` (4th integral matching `‖K‖² = const`). -/
theorem borisov_mamaev_integrals {I₁ I₂ I₃ D : ℝ} {L γ : ℝ → Vec3} {τ : ℝ}
    (h : BorisovMamaevAt I₁ I₂ I₃ D L γ τ) :
    HasDerivAt (fun s => borisovMamaevH I₁ I₂ I₃ D (L s) (γ s)) 0 τ ∧
    HasDerivAt (fun s => normSq (γ s)) 0 τ ∧
    HasDerivAt (fun s => dot (L s) (γ s)) 0 τ ∧
    (dot (L τ) (γ τ) = 0 →
      HasDerivAt (fun s => chaplyginDelta I₁ I₂ I₃ D (γ s) * normSq (L s)) 0 τ) := by
  have hdΔ : HasDerivAt (fun s => chaplyginDelta I₁ I₂ I₃ D (γ s))
      (dot (chaplyginDeltaGrad I₁ I₂ I₃ D (γ τ))
        (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γ τ))) τ := by
    unfold chaplyginDelta
    have h1 := ((h.dgx.pow 2).div_const (I₁ + D)).fun_add ((h.dgy.pow 2).div_const (I₂ + D))
    have h2 := h1.fun_add ((h.dgz.pow 2).div_const (I₃ + D))
    have h3 := (hasDerivAt_const τ (1 : ℝ)).fun_sub (h2.const_mul D)
    exact hasDerivAt_of_eq h3 (by unfold dot chaplyginDeltaGrad; ring)
  have hdQ : HasDerivAt (fun s => dot (L s) (diagInv I₁ I₂ I₃ D (L s)))
      (2 * dot (diagInv I₁ I₂ I₃ D (L τ)) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γ τ))) τ := by
    have h1 := (h.dLx.fun_mul (h.dLx.div_const (I₁ + D))).fun_add
      (h.dLy.fun_mul (h.dLy.div_const (I₂ + D)))
    have h2 := h1.fun_add (h.dLz.fun_mul (h.dLz.div_const (I₃ + D)))
    exact hasDerivAt_of_eq h2 (by unfold dot diagInv; ring)
  have hdS : HasDerivAt (fun s => dot (L s) (diagInv I₁ I₂ I₃ D (γ s)))
      (dot (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γ τ)) (diagInv I₁ I₂ I₃ D (γ τ)) +
        dot (L τ) (diagInv I₁ I₂ I₃ D (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γ τ)))) τ := by
    have h1 := (h.dLx.fun_mul (h.dgx.div_const (I₁ + D))).fun_add
      (h.dLy.fun_mul (h.dgy.div_const (I₂ + D)))
    have h2 := h1.fun_add (h.dLz.fun_mul (h.dgz.div_const (I₃ + D)))
    exact hasDerivAt_of_eq h2 (by unfold dot diagInv; ring)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `dH_BM/dτ = ∇_L H_BM · F_{e(3)} + ∇_γ H_BM · G_{e(3)} = 0`
    have hdH := ((hdΔ.const_mul (1 / 2)).fun_mul hdQ).fun_add ((hdS.pow 2).const_mul ((1 / 2) * D))
    refine hasDerivAt_of_eq hdH ?_
    simp only [borisovMamaevFieldL, borisovMamaevFieldG, borisovMamaevGradL, borisovMamaevGradG,
      chaplyginDeltaGrad, diagInv, cross, dot,
      Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]
    ring
  · -- `d(‖γ‖²)/dτ = 2 γ · (γ × ∇_L H_BM) = 0`
    have hd := hasDerivAt_normSq_vec h.dgx h.dgy h.dgz
    refine hasDerivAt_of_eq hd ?_
    unfold borisovMamaevFieldG
    rw [dot_cross_self_left, mul_zero]
  · -- `d(L · γ)/dτ = F_{e(3)} · γ + L · G_{e(3)} = 0`
    have hd := hasDerivAt_dot_vec h.dLx h.dLy h.dLz h.dgx h.dgy h.dgz
    refine hasDerivAt_of_eq hd ?_
    simp only [borisovMamaevFieldL, borisovMamaevFieldG, cross, dot,
      Vec3.add_x, Vec3.add_y, Vec3.add_z]
    ring
  · -- On `L · γ = 0`: `d(Δ ‖L‖²)/dτ = 0`
    intro harea
    have hdLsq := hasDerivAt_normSq_vec h.dLx h.dLy h.dLz
    have hd := hdΔ.fun_mul hdLsq
    refine hasDerivAt_of_eq hd ?_
    have ha : (L τ).x * (γ τ).x + (L τ).y * (γ τ).y + (L τ).z * (γ τ).z = 0 := harea
    have hident :
        dot (chaplyginDeltaGrad I₁ I₂ I₃ D (γ τ))
          (borisovMamaevFieldG I₁ I₂ I₃ D (L τ) (γ τ)) * normSq (L τ) +
        chaplyginDelta I₁ I₂ I₃ D (γ τ) *
          (2 * dot (L τ) (borisovMamaevFieldL I₁ I₂ I₃ D (L τ) (γ τ))) =
        2 * D * ((L τ).x * (γ τ).x + (L τ).y * (γ τ).y + (L τ).z * (γ τ).z) *
          chaplyginDelta I₁ I₂ I₃ D (γ τ) *
          ((L τ).x * (L τ).y * (γ τ).z * ((I₁ + D)⁻¹ * (I₃ + D)⁻¹ - (I₂ + D)⁻¹ * (I₃ + D)⁻¹) +
           (L τ).y * (L τ).z * (γ τ).x * ((I₂ + D)⁻¹ * (I₁ + D)⁻¹ - (I₃ + D)⁻¹ * (I₁ + D)⁻¹) +
           (L τ).z * (L τ).x * (γ τ).y * ((I₃ + D)⁻¹ * (I₂ + D)⁻¹ - (I₁ + D)⁻¹ * (I₂ + D)⁻¹)) := by
      simp only [borisovMamaevFieldL, borisovMamaevFieldG, borisovMamaevGradL, borisovMamaevGradG,
        chaplyginDeltaGrad, chaplyginDelta, diagInv, cross, normSq, dot,
        Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z, div_eq_mul_inv]
      ring
    rw [hident, ha]; ring

private lemma hasDerivAt_borisovMamaevFieldL_diag (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) :
    HasDerivAt (fun t => (borisovMamaevFieldL I₁ I₂ I₃ D ⟨t, L.y, L.z⟩ γ).x)
      (-D / (I₁ + D) * (1 / (I₂ + D) - 1 / (I₃ + D)) *
        (-2 * L.x * γ.y * γ.z + L.y * γ.x * γ.z + L.z * γ.x * γ.y)) L.x ∧
    HasDerivAt (fun t => (borisovMamaevFieldL I₁ I₂ I₃ D ⟨L.x, t, L.z⟩ γ).y)
      (D / (I₂ + D) * (1 / (I₁ + D) - 1 / (I₃ + D)) *
        (L.x * γ.y * γ.z - 2 * L.y * γ.x * γ.z + L.z * γ.x * γ.y)) L.y ∧
    HasDerivAt (fun t => (borisovMamaevFieldL I₁ I₂ I₃ D ⟨L.x, L.y, t⟩ γ).z)
      (D / (I₃ + D) * (1 / (I₁ + D) - 1 / (I₂ + D)) *
        (-L.x * γ.y * γ.z - L.y * γ.x * γ.z + 2 * L.z * γ.x * γ.y)) L.z := by
  set a₁ := 1 / (I₁ + D)
  set a₂ := 1 / (I₂ + D)
  set a₃ := 1 / (I₃ + D)
  set Δ := chaplyginDelta I₁ I₂ I₃ D γ
  refine ⟨?_, ?_, ?_⟩
  · have heq : (fun t => (borisovMamaevFieldL I₁ I₂ I₃ D ⟨t, L.y, L.z⟩ γ).x) =
        fun t =>
          L.y * (Δ * (L.z * a₃) + D * (t * (γ.x * a₁) + L.y * (γ.y * a₂) + L.z * (γ.z * a₃)) * (γ.z * a₃)) -
          L.z * (Δ * (L.y * a₂) + D * (t * (γ.x * a₁) + L.y * (γ.y * a₂) + L.z * (γ.z * a₃)) * (γ.y * a₂)) +
          (γ.y * ((-D * (t * (t * a₁) + L.y * (L.y * a₂) + L.z * (L.z * a₃))) * (γ.z * a₃) +
                  D * (t * (γ.x * a₁) + L.y * (γ.y * a₂) + L.z * (γ.z * a₃)) * (L.z * a₃)) -
           γ.z * ((-D * (t * (t * a₁) + L.y * (L.y * a₂) + L.z * (L.z * a₃))) * (γ.y * a₂) +
                  D * (t * (γ.x * a₁) + L.y * (γ.y * a₂) + L.z * (γ.z * a₃)) * (L.y * a₂))) := by
      funext t
      simp only [borisovMamaevFieldL, borisovMamaevGradL, borisovMamaevGradG, diagInv, cross, dot,
        Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z, a₁, a₂, a₃, Δ]
      ring
    rw [heq]
    have hS : HasDerivAt (fun t => t * (γ.x * a₁) + L.y * (γ.y * a₂) + L.z * (γ.z * a₃))
        (γ.x * a₁) L.x :=
      hasDerivAt_of_eq
        ((((hasDerivAt_id' L.x).mul_const (γ.x * a₁)).fun_add (hasDerivAt_const L.x _)).fun_add
          (hasDerivAt_const L.x _)) (by ring)
    have hQ : HasDerivAt (fun t => t * (t * a₁) + L.y * (L.y * a₂) + L.z * (L.z * a₃))
        (2 * L.x * a₁) L.x :=
      hasDerivAt_of_eq
        ((((hasDerivAt_id' L.x).fun_mul ((hasDerivAt_id' L.x).mul_const a₁)).fun_add
          (hasDerivAt_const L.x _)).fun_add (hasDerivAt_const L.x _)) (by ring)
    have ht1 := ((hasDerivAt_const L.x (Δ * (L.z * a₃))).fun_add
      ((hS.const_mul D).mul_const (γ.z * a₃))).const_mul L.y
    have ht2 := ((hasDerivAt_const L.x (Δ * (L.y * a₂))).fun_add
      ((hS.const_mul D).mul_const (γ.y * a₂))).const_mul L.z
    have ht3 := (((hQ.const_mul (-D)).mul_const (γ.z * a₃)).fun_add
      ((hS.const_mul D).mul_const (L.z * a₃))).const_mul γ.y
    have ht4 := (((hQ.const_mul (-D)).mul_const (γ.y * a₂)).fun_add
      ((hS.const_mul D).mul_const (L.y * a₂))).const_mul γ.z
    exact hasDerivAt_of_eq ((ht1.fun_sub ht2).fun_add (ht3.fun_sub ht4)) (by
      simp only [a₁, a₂, a₃]; ring)
  · have heq : (fun t => (borisovMamaevFieldL I₁ I₂ I₃ D ⟨L.x, t, L.z⟩ γ).y) =
        fun t =>
          L.z * (Δ * (L.x * a₁) + D * (L.x * (γ.x * a₁) + t * (γ.y * a₂) + L.z * (γ.z * a₃)) * (γ.x * a₁)) -
          L.x * (Δ * (L.z * a₃) + D * (L.x * (γ.x * a₁) + t * (γ.y * a₂) + L.z * (γ.z * a₃)) * (γ.z * a₃)) +
          (γ.z * ((-D * (L.x * (L.x * a₁) + t * (t * a₂) + L.z * (L.z * a₃))) * (γ.x * a₁) +
                  D * (L.x * (γ.x * a₁) + t * (γ.y * a₂) + L.z * (γ.z * a₃)) * (L.x * a₁)) -
           γ.x * ((-D * (L.x * (L.x * a₁) + t * (t * a₂) + L.z * (L.z * a₃))) * (γ.z * a₃) +
                  D * (L.x * (γ.x * a₁) + t * (γ.y * a₂) + L.z * (γ.z * a₃)) * (L.z * a₃))) := by
      funext t
      simp only [borisovMamaevFieldL, borisovMamaevGradL, borisovMamaevGradG, diagInv, cross, dot,
        Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z, a₁, a₂, a₃, Δ]
      ring
    rw [heq]
    have hS : HasDerivAt (fun t => L.x * (γ.x * a₁) + t * (γ.y * a₂) + L.z * (γ.z * a₃))
        (γ.y * a₂) L.y :=
      hasDerivAt_of_eq
        (((hasDerivAt_const L.y _).fun_add ((hasDerivAt_id' L.y).mul_const (γ.y * a₂))).fun_add
          (hasDerivAt_const L.y _)) (by ring)
    have hQ : HasDerivAt (fun t => L.x * (L.x * a₁) + t * (t * a₂) + L.z * (L.z * a₃))
        (2 * L.y * a₂) L.y :=
      hasDerivAt_of_eq
        (((hasDerivAt_const L.y _).fun_add
          ((hasDerivAt_id' L.y).fun_mul ((hasDerivAt_id' L.y).mul_const a₂))).fun_add
          (hasDerivAt_const L.y _)) (by ring)
    have ht1 := ((hasDerivAt_const L.y (Δ * (L.x * a₁))).fun_add
      ((hS.const_mul D).mul_const (γ.x * a₁))).const_mul L.z
    have ht2 := ((hasDerivAt_const L.y (Δ * (L.z * a₃))).fun_add
      ((hS.const_mul D).mul_const (γ.z * a₃))).const_mul L.x
    have ht3 := (((hQ.const_mul (-D)).mul_const (γ.x * a₁)).fun_add
      ((hS.const_mul D).mul_const (L.x * a₁))).const_mul γ.z
    have ht4 := (((hQ.const_mul (-D)).mul_const (γ.z * a₃)).fun_add
      ((hS.const_mul D).mul_const (L.z * a₃))).const_mul γ.x
    exact hasDerivAt_of_eq ((ht1.fun_sub ht2).fun_add (ht3.fun_sub ht4)) (by
      simp only [a₁, a₂, a₃]; ring)
  · have heq : (fun t => (borisovMamaevFieldL I₁ I₂ I₃ D ⟨L.x, L.y, t⟩ γ).z) =
        fun t =>
          L.x * (Δ * (L.y * a₂) + D * (L.x * (γ.x * a₁) + L.y * (γ.y * a₂) + t * (γ.z * a₃)) * (γ.y * a₂)) -
          L.y * (Δ * (L.x * a₁) + D * (L.x * (γ.x * a₁) + L.y * (γ.y * a₂) + t * (γ.z * a₃)) * (γ.x * a₁)) +
          (γ.x * ((-D * (L.x * (L.x * a₁) + L.y * (L.y * a₂) + t * (t * a₃))) * (γ.y * a₂) +
                  D * (L.x * (γ.x * a₁) + L.y * (γ.y * a₂) + t * (γ.z * a₃)) * (L.y * a₂)) -
           γ.y * ((-D * (L.x * (L.x * a₁) + L.y * (L.y * a₂) + t * (t * a₃))) * (γ.x * a₁) +
                  D * (L.x * (γ.x * a₁) + L.y * (γ.y * a₂) + t * (γ.z * a₃)) * (L.x * a₁))) := by
      funext t
      simp only [borisovMamaevFieldL, borisovMamaevGradL, borisovMamaevGradG, diagInv, cross, dot,
        Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z, a₁, a₂, a₃, Δ]
      ring
    rw [heq]
    have hS : HasDerivAt (fun t => L.x * (γ.x * a₁) + L.y * (γ.y * a₂) + t * (γ.z * a₃))
        (γ.z * a₃) L.z :=
      hasDerivAt_of_eq
        (((hasDerivAt_const L.z _).fun_add (hasDerivAt_const L.z _)).fun_add
          ((hasDerivAt_id' L.z).mul_const (γ.z * a₃))) (by ring)
    have hQ : HasDerivAt (fun t => L.x * (L.x * a₁) + L.y * (L.y * a₂) + t * (t * a₃))
        (2 * L.z * a₃) L.z :=
      hasDerivAt_of_eq
        (((hasDerivAt_const L.z _).fun_add (hasDerivAt_const L.z _)).fun_add
          ((hasDerivAt_id' L.z).fun_mul ((hasDerivAt_id' L.z).mul_const a₃))) (by ring)
    have ht1 := ((hasDerivAt_const L.z (Δ * (L.y * a₂))).fun_add
      ((hS.const_mul D).mul_const (γ.y * a₂))).const_mul L.x
    have ht2 := ((hasDerivAt_const L.z (Δ * (L.x * a₁))).fun_add
      ((hS.const_mul D).mul_const (γ.x * a₁))).const_mul L.y
    have ht3 := (((hQ.const_mul (-D)).mul_const (γ.y * a₂)).fun_add
      ((hS.const_mul D).mul_const (L.y * a₂))).const_mul γ.x
    have ht4 := (((hQ.const_mul (-D)).mul_const (γ.x * a₁)).fun_add
      ((hS.const_mul D).mul_const (L.x * a₁))).const_mul γ.y
    exact hasDerivAt_of_eq ((ht1.fun_sub ht2).fun_add (ht3.fun_sub ht4)) (by
      simp only [a₁, a₂, a₃]; ring)

private lemma hasDerivAt_borisovMamaevFieldG_diag (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) :
    HasDerivAt (fun t => (borisovMamaevFieldG I₁ I₂ I₃ D L ⟨t, γ.y, γ.z⟩).x)
      (D / (I₁ + D) * (-L.x / (I₂ + D) * γ.y * γ.z + L.x / (I₃ + D) * γ.y * γ.z +
        2 * L.y / (I₂ + D) * γ.x * γ.z - 2 * L.z / (I₃ + D) * γ.x * γ.y)) γ.x ∧
    HasDerivAt (fun t => (borisovMamaevFieldG I₁ I₂ I₃ D L ⟨γ.x, t, γ.z⟩).y)
      (D / (I₂ + D) * (-2 * L.x / (I₁ + D) * γ.y * γ.z + L.y / (I₁ + D) * γ.x * γ.z -
        L.y / (I₃ + D) * γ.x * γ.z + 2 * L.z / (I₃ + D) * γ.x * γ.y)) γ.y ∧
    HasDerivAt (fun t => (borisovMamaevFieldG I₁ I₂ I₃ D L ⟨γ.x, γ.y, t⟩).z)
      (-D / (I₃ + D) * (-2 * L.x / (I₁ + D) * γ.y * γ.z + 2 * L.y / (I₂ + D) * γ.x * γ.z +
        L.z / (I₁ + D) * γ.x * γ.y - L.z / (I₂ + D) * γ.x * γ.y)) γ.z := by
  set a₁ := 1 / (I₁ + D)
  set a₂ := 1 / (I₂ + D)
  set a₃ := 1 / (I₃ + D)
  refine ⟨?_, ?_, ?_⟩
  · have hΔ := hasDerivAt_chaplyginDelta_gx I₁ I₂ I₃ D γ
    have hS : HasDerivAt (fun t => dot L (diagInv I₁ I₂ I₃ D ⟨t, γ.y, γ.z⟩))
        (L.x * a₁) γ.x := by
      have h1 := (((hasDerivAt_id' γ.x).div_const (I₁ + D)).const_mul L.x).fun_add
        (hasDerivAt_const γ.x (L.y * (γ.y / (I₂ + D))))
      have h2 := h1.fun_add (hasDerivAt_const γ.x (L.z * (γ.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by simp only [a₁]; ring)
    have hwy := (hΔ.mul_const (L.y / (I₂ + D))).fun_add ((hS.const_mul D).mul_const (γ.y / (I₂ + D)))
    have hwz := (hΔ.mul_const (L.z / (I₃ + D))).fun_add ((hS.const_mul D).mul_const (γ.z / (I₃ + D)))
    exact hasDerivAt_of_eq ((hwz.const_mul γ.y).fun_sub (hwy.const_mul γ.z)) (by
      simp only [chaplyginDeltaGrad, a₁]; ring)
  · have hΔ := hasDerivAt_chaplyginDelta_gy I₁ I₂ I₃ D γ
    have hS : HasDerivAt (fun t => dot L (diagInv I₁ I₂ I₃ D ⟨γ.x, t, γ.z⟩))
        (L.y * a₂) γ.y := by
      have h1 := (hasDerivAt_const γ.y (L.x * (γ.x / (I₁ + D)))).fun_add
        (((hasDerivAt_id' γ.y).div_const (I₂ + D)).const_mul L.y)
      have h2 := h1.fun_add (hasDerivAt_const γ.y (L.z * (γ.z / (I₃ + D))))
      exact hasDerivAt_of_eq h2 (by simp only [a₂]; ring)
    have hwx := (hΔ.mul_const (L.x / (I₁ + D))).fun_add ((hS.const_mul D).mul_const (γ.x / (I₁ + D)))
    have hwz := (hΔ.mul_const (L.z / (I₃ + D))).fun_add ((hS.const_mul D).mul_const (γ.z / (I₃ + D)))
    exact hasDerivAt_of_eq ((hwx.const_mul γ.z).fun_sub (hwz.const_mul γ.x)) (by
      simp only [chaplyginDeltaGrad, a₂]; ring)
  · have hΔ := hasDerivAt_chaplyginDelta_gz I₁ I₂ I₃ D γ
    have hS : HasDerivAt (fun t => dot L (diagInv I₁ I₂ I₃ D ⟨γ.x, γ.y, t⟩))
        (L.z * a₃) γ.z := by
      have h1 := (hasDerivAt_const γ.z (L.x * (γ.x / (I₁ + D)))).fun_add
        (hasDerivAt_const γ.z (L.y * (γ.y / (I₂ + D))))
      have h2 := h1.fun_add (((hasDerivAt_id' γ.z).div_const (I₃ + D)).const_mul L.z)
      exact hasDerivAt_of_eq h2 (by simp only [a₃]; ring)
    have hwx := (hΔ.mul_const (L.x / (I₁ + D))).fun_add ((hS.const_mul D).mul_const (γ.x / (I₁ + D)))
    have hwy := (hΔ.mul_const (L.y / (I₂ + D))).fun_add ((hS.const_mul D).mul_const (γ.y / (I₂ + D)))
    exact hasDerivAt_of_eq ((hwy.const_mul γ.x).fun_sub (hwx.const_mul γ.y)) (by
      simp only [chaplyginDeltaGrad, a₃]; ring)

/-- **Liouville 6D volume preservation in `(L, γ)` coordinates:**
the canonical `e(3)` Lie–Poisson Hamiltonian vector field `(F_{e(3)}, G_{e(3)})` for `H_BM` has
**identically zero 6-dimensional phase-space divergence** `div_{(L, γ)} = 0` everywhere on `ℝ⁶`,
confirming that Chaplygin's reducing multiplier transforms the non-volume-preserving flow into a
genuinely Liouville-measure-preserving Hamiltonian flow. -/
theorem borisov_mamaev_div_zero (I₁ I₂ I₃ D : ℝ) (L γ : Vec3) :
    phaseDiv (borisovMamaevFieldL I₁ I₂ I₃ D) (borisovMamaevFieldG I₁ I₂ I₃ D) L γ = 0 := by
  obtain ⟨hL1, hL2, hL3⟩ := hasDerivAt_borisovMamaevFieldL_diag I₁ I₂ I₃ D L γ
  obtain ⟨hG1, hG2, hG3⟩ := hasDerivAt_borisovMamaevFieldG_diag I₁ I₂ I₃ D L γ
  unfold phaseDiv divK divG
  rw [hL1.deriv, hL2.deriv, hL3.deriv, hG1.deriv, hG2.deriv, hG3.deriv]
  ring

/-! ### 7. Sphero-conical separation of variables & genus-2 hyperelliptic quadratures (1903, §3) -/

/-! #### 7a. Standard sphero-conical coordinates on a sphere -/

/-- Quadratic sphero-conical equation on `ℝ³` with poles `a₁, a₂, a₃`:
`K₁² / (a₁ - u) + K₂² / (a₂ - u) + K₃² / (a₃ - u) = 0`. -/
noncomputable def spheroConicalEq (a₁ a₂ a₃ : ℝ) (K : Vec3) (u : ℝ) : ℝ :=
  K.x ^ 2 / (a₁ - u) + K.y ^ 2 / (a₂ - u) + K.z ^ 2 / (a₃ - u)

/-- Cleared-denominator quadratic polynomial for sphero-conical coordinates:
`K₁² (a₂ - u)(a₃ - u) + K₂² (a₃ - u)(a₁ - u) + K₃² (a₁ - u)(a₂ - u)`. -/
def spheroConicalPoly (a₁ a₂ a₃ : ℝ) (K : Vec3) (u : ℝ) : ℝ :=
  K.x ^ 2 * (a₂ - u) * (a₃ - u) + K.y ^ 2 * (a₃ - u) * (a₁ - u) +
    K.z ^ 2 * (a₁ - u) * (a₂ - u)

private lemma quadratic_factor_of_two_roots (A B C r₁ r₂ : ℝ) (hr : r₁ ≠ r₂)
    (h1 : A * r₁ ^ 2 + B * r₁ + C = 0) (h2 : A * r₂ ^ 2 + B * r₂ + C = 0) :
    ∀ x, A * x ^ 2 + B * x + C = A * (x - r₁) * (x - r₂) := by
  have hsub : (r₁ - r₂) * (A * (r₁ + r₂) + B) = 0 := by linear_combination h1 - h2
  have hB : B = -A * (r₁ + r₂) := by
    have h0 := (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hr)
    linarith
  have hC : C = A * r₁ * r₂ := by
    rw [hB] at h1; linarith
  intro x
  rw [hB, hC]; ring

/-- **Exact sphero-conical inversion formulas on `‖K‖² = k²`:**
If `u₁ ≠ u₂` are the two roots of `K₁²/(a₁ - u) + K₂²/(a₂ - u) + K₃²/(a₃ - u) = 0` with distinct
poles `a₁, a₂, a₃`, then `K_i² = k² (a_i - u₁)(a_i - u₂) / ∏_{j ≠ i} (a_i - a_j)`. -/
theorem spheroConical_K_sq (a₁ a₂ a₃ k2 u₁ u₂ : ℝ) (K : Vec3)
    (hK : normSq K = k2) (h12 : a₁ ≠ a₂) (h23 : a₂ ≠ a₃) (h31 : a₃ ≠ a₁)
    (hu : u₁ ≠ u₂)
    (h1a : a₁ ≠ u₁) (h1b : a₂ ≠ u₁) (h1c : a₃ ≠ u₁)
    (h2a : a₁ ≠ u₂) (h2b : a₂ ≠ u₂) (h2c : a₃ ≠ u₂)
    (hr1 : spheroConicalEq a₁ a₂ a₃ K u₁ = 0) (hr2 : spheroConicalEq a₁ a₂ a₃ K u₂ = 0) :
    K.x ^ 2 = k2 * (a₁ - u₁) * (a₁ - u₂) / ((a₁ - a₂) * (a₁ - a₃)) ∧
    K.y ^ 2 = k2 * (a₂ - u₁) * (a₂ - u₂) / ((a₂ - a₁) * (a₂ - a₃)) ∧
    K.z ^ 2 = k2 * (a₃ - u₁) * (a₃ - u₂) / ((a₃ - a₁) * (a₃ - a₂)) := by
  have hk2 : K.x ^ 2 + K.y ^ 2 + K.z ^ 2 = k2 := by simpa [normSq_eq] using hK
  have hp : ∀ u, spheroConicalPoly a₁ a₂ a₃ K u =
      k2 * u ^ 2 + (-((a₂ + a₃) * K.x ^ 2 + (a₃ + a₁) * K.y ^ 2 + (a₁ + a₂) * K.z ^ 2)) * u +
      (a₂ * a₃ * K.x ^ 2 + a₃ * a₁ * K.y ^ 2 + a₁ * a₂ * K.z ^ 2) := by
    intro u; unfold spheroConicalPoly; rw [← hk2]; ring
  have hp1 : spheroConicalPoly a₁ a₂ a₃ K u₁ = 0 := by
    unfold spheroConicalPoly
    have h1 : a₁ - u₁ ≠ 0 := sub_ne_zero.mpr h1a
    have h2 : a₂ - u₁ ≠ 0 := sub_ne_zero.mpr h1b
    have h3 : a₃ - u₁ ≠ 0 := sub_ne_zero.mpr h1c
    have hmul : spheroConicalEq a₁ a₂ a₃ K u₁ * ((a₁ - u₁) * (a₂ - u₁) * (a₃ - u₁)) = 0 := by
      rw [hr1, zero_mul]
    unfold spheroConicalEq at hmul
    field_simp [h1, h2, h3] at hmul
    linarith
  have hp2 : spheroConicalPoly a₁ a₂ a₃ K u₂ = 0 := by
    unfold spheroConicalPoly
    have h1 : a₁ - u₂ ≠ 0 := sub_ne_zero.mpr h2a
    have h2 : a₂ - u₂ ≠ 0 := sub_ne_zero.mpr h2b
    have h3 : a₃ - u₂ ≠ 0 := sub_ne_zero.mpr h2c
    have hmul : spheroConicalEq a₁ a₂ a₃ K u₂ * ((a₁ - u₂) * (a₂ - u₂) * (a₃ - u₂)) = 0 := by
      rw [hr2, zero_mul]
    unfold spheroConicalEq at hmul
    field_simp [h1, h2, h3] at hmul
    linarith
  have hfac := quadratic_factor_of_two_roots k2
    (-((a₂ + a₃) * K.x ^ 2 + (a₃ + a₁) * K.y ^ 2 + (a₁ + a₂) * K.z ^ 2))
    (a₂ * a₃ * K.x ^ 2 + a₃ * a₁ * K.y ^ 2 + a₁ * a₂ * K.z ^ 2)
    u₁ u₂ hu (by rw [← hp]; exact hp1) (by rw [← hp]; exact hp2)
  have hpoly : ∀ u, spheroConicalPoly a₁ a₂ a₃ K u = k2 * (u - u₁) * (u - u₂) := fun u => by
    rw [hp u, hfac u]
  have hd12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd23 : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr h23
  have hd31 : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr h31
  refine ⟨?_, ?_, ?_⟩
  · have ev := hpoly a₁; unfold spheroConicalPoly at ev
    field_simp [hd12, hd31.symm]; linear_combination ev
  · have ev := hpoly a₂; unfold spheroConicalPoly at ev
    have hd21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h12.symm
    field_simp [hd21, hd23]; linear_combination ev
  · have ev := hpoly a₃; unfold spheroConicalPoly at ev
    have hd32 : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr h23.symm
    field_simp [hd31, hd32]; linear_combination ev

/-- **Exact Vieta identity for sphero-conical coordinates:**
`a₁ K₁² + a₂ K₂² + a₃ K₃² = k² (a₁ + a₂ + a₃ - u₁ - u₂)`. -/
theorem spheroConical_weighted_K_sq (a₁ a₂ a₃ k2 u₁ u₂ : ℝ) (K : Vec3)
    (hK : normSq K = k2) (h12 : a₁ ≠ a₂) (h23 : a₂ ≠ a₃) (h31 : a₃ ≠ a₁)
    (hu : u₁ ≠ u₂)
    (h1a : a₁ ≠ u₁) (h1b : a₂ ≠ u₁) (h1c : a₃ ≠ u₁)
    (h2a : a₁ ≠ u₂) (h2b : a₂ ≠ u₂) (h2c : a₃ ≠ u₂)
    (hr1 : spheroConicalEq a₁ a₂ a₃ K u₁ = 0) (hr2 : spheroConicalEq a₁ a₂ a₃ K u₂ = 0) :
    a₁ * K.x ^ 2 + a₂ * K.y ^ 2 + a₃ * K.z ^ 2 = k2 * (a₁ + a₂ + a₃ - u₁ - u₂) := by
  obtain ⟨hx, hy, hz⟩ :=
    spheroConical_K_sq a₁ a₂ a₃ k2 u₁ u₂ K hK h12 h23 h31 hu h1a h1b h1c h2a h2b h2c hr1 hr2
  rw [hx, hy, hz]
  have hd12 : a₁ - a₂ ≠ 0 := sub_ne_zero.mpr h12
  have hd23 : a₂ - a₃ ≠ 0 := sub_ne_zero.mpr h23
  have hd31 : a₃ - a₁ ≠ 0 := sub_ne_zero.mpr h31
  have hd13 : a₁ - a₃ ≠ 0 := sub_ne_zero.mpr h31.symm
  have hd21 : a₂ - a₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have hd32 : a₃ - a₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  field_simp [hd12, hd23, hd31, hd13, hd21, hd32]
  ring

/-! #### 7b. Chaplygin's §3 weighted sphero-conical coordinates on the Poisson sphere -/

/-- Chaplygin's rational coordinate function on the Poisson sphere `‖γ‖² = 1`:
`R(γ, s) = I₁ γ₁² / (J₁ - s) + I₂ γ₂² / (J₂ - s) + I₃ γ₃² / (J₃ - s)`, where `J_i = I_i + D`.
Its two roots `s₁, s₂` are the inverse eigenvalues of `A_γ⁻¹` restricted to `γ⊥` and separate
Chaplygin's equations on the zero-area level `K · γ = 0` into genus-2 hyperelliptic quadratures. -/
noncomputable def chaplyginR (I₁ I₂ I₃ D : ℝ) (γ : Vec3) (s : ℝ) : ℝ :=
  I₁ * γ.x ^ 2 / ((I₁ + D) - s) +
  I₂ * γ.y ^ 2 / ((I₂ + D) - s) +
  I₃ * γ.z ^ 2 / ((I₃ + D) - s)

/-- Derivative `∂R/∂s = I₁ γ₁² / (J₁ - s)² + I₂ γ₂² / (J₂ - s)² + I₃ γ₃² / (J₃ - s)²`. -/
noncomputable def chaplyginRDeriv (I₁ I₂ I₃ D : ℝ) (γ : Vec3) (s : ℝ) : ℝ :=
  I₁ * γ.x ^ 2 / ((I₁ + D) - s) ^ 2 +
  I₂ * γ.y ^ 2 / ((I₂ + D) - s) ^ 2 +
  I₃ * γ.z ^ 2 / ((I₃ + D) - s) ^ 2

/-- Cleared-denominator quadratic polynomial of `chaplyginR`:
`I₁ γ₁² (J₂ - s)(J₃ - s) + I₂ γ₂² (J₃ - s)(J₁ - s) + I₃ γ₃² (J₁ - s)(J₂ - s)`. -/
def chaplyginRPoly (I₁ I₂ I₃ D : ℝ) (γ : Vec3) (s : ℝ) : ℝ :=
  I₁ * γ.x ^ 2 * ((I₂ + D) - s) * ((I₃ + D) - s) +
  I₂ * γ.y ^ 2 * ((I₃ + D) - s) * ((I₁ + D) - s) +
  I₃ * γ.z ^ 2 * ((I₁ + D) - s) * ((I₂ + D) - s)

/-- Exact equivalence with standard sphero-conical coordinates of `γ` with inverse inertia poles
`(I₁⁻¹, I₂⁻¹, I₃⁻¹)` via `λ = (s - D)⁻¹`: `R(γ, s) = -λ · spheroConicalEq I₁⁻¹ I₂⁻¹ I₃⁻¹ γ λ`. -/
theorem chaplyginR_eq_spheroConical (I₁ I₂ I₃ D s : ℝ) (γ : Vec3)
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0)
    (hsD : s ≠ D) (hs1 : I₁ + D ≠ s) (hs2 : I₂ + D ≠ s) (hs3 : I₃ + D ≠ s) :
    chaplyginR I₁ I₂ I₃ D γ s =
      -(s - D)⁻¹ * spheroConicalEq I₁⁻¹ I₂⁻¹ I₃⁻¹ γ (s - D)⁻¹ := by
  have hd : s - D ≠ 0 := sub_ne_zero.mpr hsD
  have hterm : ∀ (I g : ℝ), I ≠ 0 → I + D ≠ s →
      I * g ^ 2 / ((I + D) - s) = -(s - D)⁻¹ * (g ^ 2 / (I⁻¹ - (s - D)⁻¹)) := by
    intro I g hI hsI
    have h1 : (I + D) - s ≠ 0 := sub_ne_zero.mpr hsI
    have hk : I⁻¹ - (s - D)⁻¹ ≠ 0 := by
      intro h; have : s - D = I := by field_simp [hI, hd] at h; linarith
      exact h1 (by linarith)
    have hdiff : I⁻¹ - (s - D)⁻¹ = -((I + D) - s) / (I * (s - D)) := by
      field_simp [hI, hd]; ring
    rw [hdiff]
    field_simp [hI, hd, h1]
  unfold chaplyginR spheroConicalEq
  rw [hterm I₁ γ.x hI₁ hs1, hterm I₂ γ.y hI₂ hs2, hterm I₃ γ.z hI₃ hs3]
  ring

/-- **Existence and interlacing of Chaplygin's sphero-conical coordinates (`s₁, s₂`):**
For distinct ordered moments `0 < I₁ < I₂ < I₃` and any generic point `γ` (`γ₁, γ₂, γ₃ ≠ 0`),
there exist two strictly interlaced roots `s₁ ∈ (J₁, J₂)` and `s₂ ∈ (J₂, J₃)` of
`chaplyginR I₁ I₂ I₃ D γ s = 0` (so `D < J₁ < s₁ < J₂ < s₂ < J₃`). -/
theorem chaplyginR_exists_roots (I₁ I₂ I₃ D : ℝ) (γ : Vec3)
    (hI₁ : 0 < I₁) (h12 : I₁ < I₂) (h23 : I₂ < I₃)
    (hx : γ.x ≠ 0) (hy : γ.y ≠ 0) (hz : γ.z ≠ 0) :
    ∃ s₁ s₂ : ℝ,
      I₁ + D < s₁ ∧ s₁ < I₂ + D ∧ I₂ + D < s₂ ∧ s₂ < I₃ + D ∧
      chaplyginR I₁ I₂ I₃ D γ s₁ = 0 ∧ chaplyginR I₁ I₂ I₃ D γ s₂ = 0 := by
  have hcont : Continuous (chaplyginRPoly I₁ I₂ I₃ D γ) := by
    unfold chaplyginRPoly; fun_prop
  have hI₂ : 0 < I₂ := lt_trans hI₁ h12
  have hI₃ : 0 < I₃ := lt_trans hI₂ h23
  have hJ1 : 0 < chaplyginRPoly I₁ I₂ I₃ D γ (I₁ + D) := by
    have heq : chaplyginRPoly I₁ I₂ I₃ D γ (I₁ + D) =
        I₁ * γ.x ^ 2 * (I₂ - I₁) * (I₃ - I₁) := by unfold chaplyginRPoly; ring
    rw [heq]
    exact mul_pos (mul_pos (mul_pos hI₁ (sq_pos_of_ne_zero hx)) (by linarith)) (by linarith)
  have hJ2 : chaplyginRPoly I₁ I₂ I₃ D γ (I₂ + D) < 0 := by
    have heq : chaplyginRPoly I₁ I₂ I₃ D γ (I₂ + D) =
        -(I₂ * γ.y ^ 2 * (I₃ - I₂) * (I₂ - I₁)) := by unfold chaplyginRPoly; ring
    rw [heq]
    have hpos : 0 < I₂ * γ.y ^ 2 * (I₃ - I₂) * (I₂ - I₁) :=
      mul_pos (mul_pos (mul_pos hI₂ (sq_pos_of_ne_zero hy)) (sub_pos.mpr h23)) (sub_pos.mpr h12)
    linarith
  have hJ3 : 0 < chaplyginRPoly I₁ I₂ I₃ D γ (I₃ + D) := by
    have heq : chaplyginRPoly I₁ I₂ I₃ D γ (I₃ + D) =
        I₃ * γ.z ^ 2 * (I₃ - I₁) * (I₃ - I₂) := by unfold chaplyginRPoly; ring
    rw [heq]
    exact mul_pos (mul_pos (mul_pos hI₃ (sq_pos_of_ne_zero hz)) (by linarith)) (by linarith)
  have hmem1 : (0 : ℝ) ∈ Set.Ioo (chaplyginRPoly I₁ I₂ I₃ D γ (I₂ + D))
      (chaplyginRPoly I₁ I₂ I₃ D γ (I₁ + D)) := ⟨hJ2, hJ1⟩
  obtain ⟨s₁, hs₁I, hs₁0⟩ :=
    intermediate_value_Ioo' (by linarith : I₁ + D ≤ I₂ + D) hcont.continuousOn hmem1
  have hmem2 : (0 : ℝ) ∈ Set.Ioo (chaplyginRPoly I₁ I₂ I₃ D γ (I₂ + D))
      (chaplyginRPoly I₁ I₂ I₃ D γ (I₃ + D)) := ⟨hJ2, hJ3⟩
  obtain ⟨s₂, hs₂I, hs₂0⟩ :=
    intermediate_value_Ioo (by linarith : I₂ + D ≤ I₃ + D) hcont.continuousOn hmem2
  have toR : ∀ s, (I₁ + D) - s ≠ 0 → (I₂ + D) - s ≠ 0 → (I₃ + D) - s ≠ 0 →
      chaplyginRPoly I₁ I₂ I₃ D γ s = 0 → chaplyginR I₁ I₂ I₃ D γ s = 0 := by
    intro s h1 h2 h3 hp
    unfold chaplyginR
    unfold chaplyginRPoly at hp
    field_simp [h1, h2, h3]
    linarith
  refine ⟨s₁, s₂, hs₁I.1, hs₁I.2, hs₂I.1, hs₂I.2, ?_, ?_⟩
  · exact toR s₁ (by linarith [hs₁I.1]) (by linarith [hs₁I.2]) (by linarith [hs₁I.2]) hs₁0
  · exact toR s₂ (by linarith [hs₂I.1]) (by linarith [hs₂I.1]) (by linarith [hs₂I.2]) hs₂0

private lemma chaplyginRPoly_factor (I₁ I₂ I₃ D s₁ s₂ : ℝ) (γ : Vec3)
    (hγ : normSq γ = 1) (hs : s₁ ≠ s₂)
    (hs1D : s₁ ≠ D) (hs2D : s₂ ≠ D)
    (h1a : I₁ + D ≠ s₁) (h1b : I₂ + D ≠ s₁) (h1c : I₃ + D ≠ s₁)
    (h2a : I₁ + D ≠ s₂) (h2b : I₂ + D ≠ s₂) (h2c : I₃ + D ≠ s₂)
    (hr1 : chaplyginR I₁ I₂ I₃ D γ s₁ = 0) (hr2 : chaplyginR I₁ I₂ I₃ D γ s₂ = 0) :
    ∀ s, chaplyginRPoly I₁ I₂ I₃ D γ s =
      I₁ * I₂ * I₃ / ((s₁ - D) * (s₂ - D)) * (s - s₁) * (s - s₂) := by
  have h1 : γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2 = 1 := by simpa [normSq_eq] using hγ
  set A := I₁ * γ.x ^ 2 + I₂ * γ.y ^ 2 + I₃ * γ.z ^ 2
  set B := -(I₁ * γ.x ^ 2 * ((I₂ + D) + (I₃ + D)) +
             I₂ * γ.y ^ 2 * ((I₃ + D) + (I₁ + D)) +
             I₃ * γ.z ^ 2 * ((I₁ + D) + (I₂ + D)))
  set C := I₁ * γ.x ^ 2 * (I₂ + D) * (I₃ + D) +
           I₂ * γ.y ^ 2 * (I₃ + D) * (I₁ + D) +
           I₃ * γ.z ^ 2 * (I₁ + D) * (I₂ + D)
  have hpoly : ∀ s, chaplyginRPoly I₁ I₂ I₃ D γ s = A * s ^ 2 + B * s + C := by
    intro s; unfold chaplyginRPoly; simp only [A, B, C]; ring
  have hp1 : A * s₁ ^ 2 + B * s₁ + C = 0 := by
    rw [← hpoly]
    have ha : (I₁ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1a
    have hb : (I₂ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1b
    have hc : (I₃ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1c
    have hmul : chaplyginR I₁ I₂ I₃ D γ s₁ *
        (((I₁ + D) - s₁) * ((I₂ + D) - s₁) * ((I₃ + D) - s₁)) = 0 := by
      rw [hr1, zero_mul]
    unfold chaplyginR at hmul; unfold chaplyginRPoly
    field_simp [ha, hb, hc] at hmul; linarith
  have hp2 : A * s₂ ^ 2 + B * s₂ + C = 0 := by
    rw [← hpoly]
    have ha : (I₁ + D) - s₂ ≠ 0 := sub_ne_zero.mpr h2a
    have hb : (I₂ + D) - s₂ ≠ 0 := sub_ne_zero.mpr h2b
    have hc : (I₃ + D) - s₂ ≠ 0 := sub_ne_zero.mpr h2c
    have hmul : chaplyginR I₁ I₂ I₃ D γ s₂ *
        (((I₁ + D) - s₂) * ((I₂ + D) - s₂) * ((I₃ + D) - s₂)) = 0 := by
      rw [hr2, zero_mul]
    unfold chaplyginR at hmul; unfold chaplyginRPoly
    field_simp [ha, hb, hc] at hmul; linarith
  have hfac := quadratic_factor_of_two_roots A B C s₁ s₂ hs hp1 hp2
  -- Evaluate at `s = D` using `‖γ‖² = 1` to determine `A = I₁ I₂ I₃ / ((s₁ - D)(s₂ - D))`:
  have hAtD : chaplyginRPoly I₁ I₂ I₃ D γ D = I₁ * I₂ * I₃ := by
    unfold chaplyginRPoly
    calc
      I₁ * γ.x ^ 2 * (I₂ + D - D) * (I₃ + D - D) +
          I₂ * γ.y ^ 2 * (I₃ + D - D) * (I₁ + D - D) +
          I₃ * γ.z ^ 2 * (I₁ + D - D) * (I₂ + D - D)
          = I₁ * I₂ * I₃ * (γ.x ^ 2 + γ.y ^ 2 + γ.z ^ 2) := by ring
      _ = I₁ * I₂ * I₃ := by rw [h1, mul_one]
  have hAeq : A * (D - s₁) * (D - s₂) = I₁ * I₂ * I₃ := by
    rw [← hfac D, ← hpoly D, hAtD]
  have hA : A = I₁ * I₂ * I₃ / ((s₁ - D) * (s₂ - D)) := by
    have hd1 : s₁ - D ≠ 0 := sub_ne_zero.mpr hs1D
    have hd2 : s₂ - D ≠ 0 := sub_ne_zero.mpr hs2D
    field_simp [hd1, hd2]
    linarith
  intro s
  rw [hpoly s, hfac s, hA]

/-- **Exact Chaplygin §3 sphero-conical inversion formulas for `γ₁², γ₂², γ₃²`:**
On the unit sphere `‖γ‖² = 1`, for distinct roots `s₁ ≠ s₂` of `R(γ, s) = 0`,
`γ_i² = (∏_{j ≠ i} I_j) (J_i - s₁)(J_i - s₂) / ((s₁ - D)(s₂ - D) ∏_{j ≠ i} (J_i - J_j))`. -/
theorem chaplygin_spheroConical_gamma_sq (I₁ I₂ I₃ D s₁ s₂ : ℝ) (γ : Vec3)
    (hγ : normSq γ = 1) (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0)
    (h12 : I₁ ≠ I₂) (h23 : I₂ ≠ I₃) (h31 : I₃ ≠ I₁)
    (hs : s₁ ≠ s₂) (hs1D : s₁ ≠ D) (hs2D : s₂ ≠ D)
    (h1a : I₁ + D ≠ s₁) (h1b : I₂ + D ≠ s₁) (h1c : I₃ + D ≠ s₁)
    (h2a : I₁ + D ≠ s₂) (h2b : I₂ + D ≠ s₂) (h2c : I₃ + D ≠ s₂)
    (hr1 : chaplyginR I₁ I₂ I₃ D γ s₁ = 0) (hr2 : chaplyginR I₁ I₂ I₃ D γ s₂ = 0) :
    γ.x ^ 2 = I₂ * I₃ * ((I₁ + D) - s₁) * ((I₁ + D) - s₂) /
      ((s₁ - D) * (s₂ - D) * (I₁ - I₂) * (I₁ - I₃)) ∧
    γ.y ^ 2 = I₃ * I₁ * ((I₂ + D) - s₁) * ((I₂ + D) - s₂) /
      ((s₁ - D) * (s₂ - D) * (I₂ - I₃) * (I₂ - I₁)) ∧
    γ.z ^ 2 = I₁ * I₂ * ((I₃ + D) - s₁) * ((I₃ + D) - s₂) /
      ((s₁ - D) * (s₂ - D) * (I₃ - I₁) * (I₃ - I₂)) := by
  have hfac := chaplyginRPoly_factor I₁ I₂ I₃ D s₁ s₂ γ hγ hs hs1D hs2D
    h1a h1b h1c h2a h2b h2c hr1 hr2
  have hd1 : s₁ - D ≠ 0 := sub_ne_zero.mpr hs1D
  have hd2 : s₂ - D ≠ 0 := sub_ne_zero.mpr hs2D
  have h12' : I₁ - I₂ ≠ 0 := sub_ne_zero.mpr h12
  have h23' : I₂ - I₃ ≠ 0 := sub_ne_zero.mpr h23
  have h31' : I₃ - I₁ ≠ 0 := sub_ne_zero.mpr h31
  have h13' : I₁ - I₃ ≠ 0 := sub_ne_zero.mpr h31.symm
  have h21' : I₂ - I₁ ≠ 0 := sub_ne_zero.mpr h12.symm
  have h32' : I₃ - I₂ ≠ 0 := sub_ne_zero.mpr h23.symm
  refine ⟨?_, ?_, ?_⟩
  · have ev := hfac (I₁ + D); unfold chaplyginRPoly at ev
    field_simp [hd1, hd2] at ev
    field_simp [hd1, hd2, h12', h13']
    exact mul_left_cancel₀ hI₁ (by linear_combination ev)
  · have ev := hfac (I₂ + D); unfold chaplyginRPoly at ev
    field_simp [hd1, hd2] at ev
    field_simp [hd1, hd2, h23', h21']
    exact mul_left_cancel₀ hI₂ (by linear_combination ev)
  · have ev := hfac (I₃ + D); unfold chaplyginRPoly at ev
    field_simp [hd1, hd2] at ev
    field_simp [hd1, hd2, h31', h32']
    exact mul_left_cancel₀ hI₃ (by linear_combination ev)

/-- **Exact factorization of Chaplygin's scalar function `Δ(γ)` in sphero-conical coordinates:**
`Δ(γ) = (I₁ I₂ I₃ / (J₁ J₂ J₃)) · (s₁ s₂) / ((s₁ - D)(s₂ - D))`. -/
theorem chaplyginDelta_spheroConical (I₁ I₂ I₃ D s₁ s₂ : ℝ) (γ : Vec3)
    (hγ : normSq γ = 1) (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hs : s₁ ≠ s₂) (hs1D : s₁ ≠ D) (hs2D : s₂ ≠ D)
    (h1a : I₁ + D ≠ s₁) (h1b : I₂ + D ≠ s₁) (h1c : I₃ + D ≠ s₁)
    (h2a : I₁ + D ≠ s₂) (h2b : I₂ + D ≠ s₂) (h2c : I₃ + D ≠ s₂)
    (hr1 : chaplyginR I₁ I₂ I₃ D γ s₁ = 0) (hr2 : chaplyginR I₁ I₂ I₃ D γ s₂ = 0) :
    chaplyginDelta I₁ I₂ I₃ D γ =
      I₁ * I₂ * I₃ * s₁ * s₂ /
        ((I₁ + D) * (I₂ + D) * (I₃ + D) * (s₁ - D) * (s₂ - D)) := by
  have hfac := chaplyginRPoly_factor I₁ I₂ I₃ D s₁ s₂ γ hγ hs hs1D hs2D
    h1a h1b h1c h2a h2b h2c hr1 hr2 0
  rw [chaplyginDelta_eq_weighted_sum I₁ I₂ I₃ D γ hJ₁ hJ₂ hJ₃ hγ]
  unfold chaplyginRPoly at hfac
  have hd1 : s₁ - D ≠ 0 := sub_ne_zero.mpr hs1D
  have hd2 : s₂ - D ≠ 0 := sub_ne_zero.mpr hs2D
  field_simp [hJ₁, hJ₂, hJ₃, hd1, hd2] at hfac ⊢
  linarith

/-- **Exact formula for `∂R/∂s` at the root `s₁`:**
`R'(s₁) = I₁ I₂ I₃ (s₁ - s₂) / ((s₁ - D)(s₂ - D)(J₁ - s₁)(J₂ - s₁)(J₃ - s₁))`. -/
theorem chaplyginRDeriv_spheroConical (I₁ I₂ I₃ D s₁ s₂ : ℝ) (γ : Vec3)
    (hγ : normSq γ = 1) (hs : s₁ ≠ s₂) (hs1D : s₁ ≠ D) (hs2D : s₂ ≠ D)
    (h1a : I₁ + D ≠ s₁) (h1b : I₂ + D ≠ s₁) (h1c : I₃ + D ≠ s₁)
    (h2a : I₁ + D ≠ s₂) (h2b : I₂ + D ≠ s₂) (h2c : I₃ + D ≠ s₂)
    (hr1 : chaplyginR I₁ I₂ I₃ D γ s₁ = 0) (hr2 : chaplyginR I₁ I₂ I₃ D γ s₂ = 0) :
    chaplyginRDeriv I₁ I₂ I₃ D γ s₁ =
      I₁ * I₂ * I₃ * (s₁ - s₂) /
        ((s₁ - D) * (s₂ - D) * ((I₁ + D) - s₁) * ((I₂ + D) - s₁) * ((I₃ + D) - s₁)) := by
  have hfac := chaplyginRPoly_factor I₁ I₂ I₃ D s₁ s₂ γ hγ hs hs1D hs2D
    h1a h1b h1c h2a h2b h2c hr1 hr2
  -- Differentiate both sides of `chaplyginRPoly ... s = C * (s - s₁) * (s - s₂)` at `s = s₁`:
  have hdL : HasDerivAt (fun s => chaplyginRPoly I₁ I₂ I₃ D γ s)
      (-(I₁ * γ.x ^ 2 * (((I₂ + D) - s₁) + ((I₃ + D) - s₁)) +
         I₂ * γ.y ^ 2 * (((I₃ + D) - s₁) + ((I₁ + D) - s₁)) +
         I₃ * γ.z ^ 2 * (((I₁ + D) - s₁) + ((I₂ + D) - s₁)))) s₁ := by
    unfold chaplyginRPoly
    have ht1 : HasDerivAt (fun s => I₁ * γ.x ^ 2 * ((I₂ + D) - s) * ((I₃ + D) - s))
        (-(I₁ * γ.x ^ 2 * (((I₂ + D) - s₁) + ((I₃ + D) - s₁)))) s₁ :=
      hasDerivAt_of_eq
        ((((hasDerivAt_const s₁ (I₂ + D)).fun_sub (hasDerivAt_id' s₁)).const_mul (I₁ * γ.x ^ 2)).fun_mul
          ((hasDerivAt_const s₁ (I₃ + D)).fun_sub (hasDerivAt_id' s₁))) (by ring)
    have ht2 : HasDerivAt (fun s => I₂ * γ.y ^ 2 * ((I₃ + D) - s) * ((I₁ + D) - s))
        (-(I₂ * γ.y ^ 2 * (((I₃ + D) - s₁) + ((I₁ + D) - s₁)))) s₁ :=
      hasDerivAt_of_eq
        ((((hasDerivAt_const s₁ (I₃ + D)).fun_sub (hasDerivAt_id' s₁)).const_mul (I₂ * γ.y ^ 2)).fun_mul
          ((hasDerivAt_const s₁ (I₁ + D)).fun_sub (hasDerivAt_id' s₁))) (by ring)
    have ht3 : HasDerivAt (fun s => I₃ * γ.z ^ 2 * ((I₁ + D) - s) * ((I₂ + D) - s))
        (-(I₃ * γ.z ^ 2 * (((I₁ + D) - s₁) + ((I₂ + D) - s₁)))) s₁ :=
      hasDerivAt_of_eq
        ((((hasDerivAt_const s₁ (I₁ + D)).fun_sub (hasDerivAt_id' s₁)).const_mul (I₃ * γ.z ^ 2)).fun_mul
          ((hasDerivAt_const s₁ (I₂ + D)).fun_sub (hasDerivAt_id' s₁))) (by ring)
    exact hasDerivAt_of_eq ((ht1.fun_add ht2).fun_add ht3) (by ring)
  set C := I₁ * I₂ * I₃ / ((s₁ - D) * (s₂ - D))
  have hdR : HasDerivAt (fun s => C * (s - s₁) * (s - s₂)) (C * (s₁ - s₂)) s₁ :=
    hasDerivAt_of_eq
      ((((hasDerivAt_id' s₁).sub_const s₁).const_mul C).fun_mul ((hasDerivAt_id' s₁).sub_const s₂))
      (by ring)
  have hfun : (fun s => chaplyginRPoly I₁ I₂ I₃ D γ s) = fun s => C * (s - s₁) * (s - s₂) :=
    funext hfac
  rw [hfun] at hdL
  have hderEq := hdL.unique hdR
  -- Relate `chaplyginRDeriv ... s₁` to `-P'(s₁) / ∏ (J_i - s₁)` using `R(s₁) = 0`:
  have ha : (I₁ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1a
  have hb : (I₂ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1b
  have hc : (I₃ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1c
  have hd1 : s₁ - D ≠ 0 := sub_ne_zero.mpr hs1D
  have hd2 : s₂ - D ≠ 0 := sub_ne_zero.mpr hs2D
  -- Exact identity: `R'(s₁) * ∏(J_i - s₁) = P'(s₁) + R(s₁) * (sum of pairwise products)`!
  -- Wait: `R(s) = P(s) / Q(s)` where `Q(s) = (J₁ - s)(J₂ - s)(J₃ - s)`,
  -- so at `P(s₁) = 0`: `R'(s₁) = P'(s₁) / Q(s₁)`!
  have hR_eq : chaplyginRDeriv I₁ I₂ I₃ D γ s₁ *
      (((I₁ + D) - s₁) * ((I₂ + D) - s₁) * ((I₃ + D) - s₁)) =
      -(I₁ * γ.x ^ 2 * (((I₂ + D) - s₁) + ((I₃ + D) - s₁)) +
        I₂ * γ.y ^ 2 * (((I₃ + D) - s₁) + ((I₁ + D) - s₁)) +
        I₃ * γ.z ^ 2 * (((I₁ + D) - s₁) + ((I₂ + D) - s₁))) +
      chaplyginR I₁ I₂ I₃ D γ s₁ *
        (((I₂ + D) - s₁) * ((I₃ + D) - s₁) +
         ((I₃ + D) - s₁) * ((I₁ + D) - s₁) +
         ((I₁ + D) - s₁) * ((I₂ + D) - s₁)) := by
    unfold chaplyginRDeriv chaplyginR
    field_simp [ha, hb, hc]; ring
  rw [hr1, zero_mul, add_zero, hderEq] at hR_eq
  dsimp only [C] at hR_eq
  field_simp [ha, hb, hc, hd1, hd2] at hR_eq ⊢
  linarith

/-! #### 7c. Exact orthogonal eigenbasis of `A_γ⁻¹` on `γ⊥` & simultaneous diagonalization -/

/-- The tangential eigenvector `v(γ, s) = (I₁ γ₁ / (J₁ - s), I₂ γ₂ / (J₂ - s), I₃ γ₃ / (J₃ - s))`
associated to a root `s` of `chaplyginR I₁ I₂ I₃ D γ s = 0`. -/
noncomputable def chaplyginEigenvec (I₁ I₂ I₃ D : ℝ) (γ : Vec3) (s : ℝ) : Vec3 :=
  ⟨I₁ * γ.x / ((I₁ + D) - s), I₂ * γ.y / ((I₂ + D) - s), I₃ * γ.z / ((I₃ + D) - s)⟩

/-- **Exact eigenvector identity for `A_γ` and `A_γ⁻¹` on `‖γ‖² = 1`:**
If `R(γ, s) = 0`, then `A_γ(v(s) - γ) = s • v(s)`, and hence
`A_γ⁻¹ v(s) = s⁻¹ • (v(s) - γ)` (so `v(s)` is an eigenvector of `A_γ⁻¹|_{γ⊥}` with eigenvalue `s⁻¹`). -/
theorem chaplygin_eigenvec_contactInv (I₁ I₂ I₃ D s : ℝ) (γ : Vec3)
    (hγ : normSq γ = 1) (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0) (hs : s ≠ 0)
    (ha : I₁ + D ≠ s) (hb : I₂ + D ≠ s) (hc : I₃ + D ≠ s)
    (hr : chaplyginR I₁ I₂ I₃ D γ s = 0) :
    contactMomentum I₁ I₂ I₃ D γ (chaplyginEigenvec I₁ I₂ I₃ D γ s - γ) =
      s • chaplyginEigenvec I₁ I₂ I₃ D γ s ∧
    contactInv I₁ I₂ I₃ D γ (chaplyginEigenvec I₁ I₂ I₃ D γ s) =
      s⁻¹ • (chaplyginEigenvec I₁ I₂ I₃ D γ s - γ) := by
  have h1 : (I₁ + D) - s ≠ 0 := sub_ne_zero.mpr ha
  have h2 : (I₂ + D) - s ≠ 0 := sub_ne_zero.mpr hb
  have h3 : (I₃ + D) - s ≠ 0 := sub_ne_zero.mpr hc
  have hvγ : dot (chaplyginEigenvec I₁ I₂ I₃ D γ s) γ = 0 := by
    have heq : dot (chaplyginEigenvec I₁ I₂ I₃ D γ s) γ = chaplyginR I₁ I₂ I₃ D γ s := by
      unfold dot chaplyginEigenvec chaplyginR; ring
    rw [heq, hr]
  have hdot : dot (chaplyginEigenvec I₁ I₂ I₃ D γ s - γ) γ = -1 := by
    have hlin : dot (chaplyginEigenvec I₁ I₂ I₃ D γ s - γ) γ =
        dot (chaplyginEigenvec I₁ I₂ I₃ D γ s) γ - normSq γ := by
      simp only [dot, normSq, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z]; ring
    rw [hlin, hvγ, hγ]; ring
  have hfwd : contactMomentum I₁ I₂ I₃ D γ (chaplyginEigenvec I₁ I₂ I₃ D γ s - γ) =
      s • chaplyginEigenvec I₁ I₂ I₃ D γ s := by
    ext
    · simp only [contactMomentum, inertiaDiag, Vec3.add_x, Vec3.sub_x, Vec3.smul_x]
      rw [hdot]; unfold chaplyginEigenvec; dsimp only; field_simp [h1]; ring
    · simp only [contactMomentum, inertiaDiag, Vec3.add_y, Vec3.sub_y, Vec3.smul_y]
      rw [hdot]; unfold chaplyginEigenvec; dsimp only; field_simp [h2]; ring
    · simp only [contactMomentum, inertiaDiag, Vec3.add_z, Vec3.sub_z, Vec3.smul_z]
      rw [hdot]; unfold chaplyginEigenvec; dsimp only; field_simp [h3]; ring
  refine ⟨hfwd, ?_⟩
  have hinv := congrArg (contactInv I₁ I₂ I₃ D γ) hfwd
  rw [chaplygin_inverse_left I₁ I₂ I₃ D γ _ hJ₁ hJ₂ hJ₃ hΔ] at hinv
  have hlin : contactInv I₁ I₂ I₃ D γ (s • chaplyginEigenvec I₁ I₂ I₃ D γ s) =
      s • contactInv I₁ I₂ I₃ D γ (chaplyginEigenvec I₁ I₂ I₃ D γ s) := by
    ext <;>
      (simp only [contactInv, diagInv, dot,
         Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring)
  rw [hlin] at hinv
  ext
  · have hx := congrArg Vec3.x hinv; simp only [Vec3.smul_x] at hx ⊢
    field_simp [hs]; linarith
  · have hy := congrArg Vec3.y hinv; simp only [Vec3.smul_y] at hy ⊢
    field_simp [hs]; linarith
  · have hz := congrArg Vec3.z hinv; simp only [Vec3.smul_z] at hz ⊢
    field_simp [hs]; linarith

/-- **Orthogonality and exact norm formula for the Chaplygin eigenbasis `{γ, v(s₁), v(s₂)}`:**
1. `v(s₁) · γ = 0`, `v(s₂) · γ = 0`, and `v(s₁) · v(s₂) = 0`,
2. `‖v(s_r)‖² = (s_r - D) · R'(s_r)`. -/
theorem chaplygin_eigenbasis_orthogonal (I₁ I₂ I₃ D s₁ s₂ : ℝ) (γ : Vec3)
    (hs : s₁ ≠ s₂)
    (h1a : I₁ + D ≠ s₁) (h1b : I₂ + D ≠ s₁) (h1c : I₃ + D ≠ s₁)
    (h2a : I₁ + D ≠ s₂) (h2b : I₂ + D ≠ s₂) (h2c : I₃ + D ≠ s₂)
    (hr1 : chaplyginR I₁ I₂ I₃ D γ s₁ = 0) (hr2 : chaplyginR I₁ I₂ I₃ D γ s₂ = 0) :
    dot (chaplyginEigenvec I₁ I₂ I₃ D γ s₁) γ = 0 ∧
    dot (chaplyginEigenvec I₁ I₂ I₃ D γ s₂) γ = 0 ∧
    dot (chaplyginEigenvec I₁ I₂ I₃ D γ s₁) (chaplyginEigenvec I₁ I₂ I₃ D γ s₂) = 0 ∧
    normSq (chaplyginEigenvec I₁ I₂ I₃ D γ s₁) = (s₁ - D) * chaplyginRDeriv I₁ I₂ I₃ D γ s₁ ∧
    normSq (chaplyginEigenvec I₁ I₂ I₃ D γ s₂) = (s₂ - D) * chaplyginRDeriv I₁ I₂ I₃ D γ s₂ := by
  have ha1 : (I₁ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1a
  have hb1 : (I₂ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1b
  have hc1 : (I₃ + D) - s₁ ≠ 0 := sub_ne_zero.mpr h1c
  have ha2 : (I₁ + D) - s₂ ≠ 0 := sub_ne_zero.mpr h2a
  have hb2 : (I₂ + D) - s₂ ≠ 0 := sub_ne_zero.mpr h2b
  have hc2 : (I₃ + D) - s₂ ≠ 0 := sub_ne_zero.mpr h2c
  have h12 : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have : dot (chaplyginEigenvec I₁ I₂ I₃ D γ s₁) γ = chaplyginR I₁ I₂ I₃ D γ s₁ := by
      unfold dot chaplyginEigenvec chaplyginR; ring
    rw [this, hr1]
  · have : dot (chaplyginEigenvec I₁ I₂ I₃ D γ s₂) γ = chaplyginR I₁ I₂ I₃ D γ s₂ := by
      unfold dot chaplyginEigenvec chaplyginR; ring
    rw [this, hr2]
  · have hident : (s₁ - s₂) *
        dot (chaplyginEigenvec I₁ I₂ I₃ D γ s₁) (chaplyginEigenvec I₁ I₂ I₃ D γ s₂) =
        (s₁ - D) * chaplyginR I₁ I₂ I₃ D γ s₁ - (s₂ - D) * chaplyginR I₁ I₂ I₃ D γ s₂ := by
      unfold dot chaplyginEigenvec chaplyginR
      field_simp [ha1, hb1, hc1, ha2, hb2, hc2]; ring
    rw [hr1, hr2] at hident
    exact (mul_eq_zero.mp (by linarith)).resolve_left h12
  · have hident : normSq (chaplyginEigenvec I₁ I₂ I₃ D γ s₁) =
        chaplyginR I₁ I₂ I₃ D γ s₁ + (s₁ - D) * chaplyginRDeriv I₁ I₂ I₃ D γ s₁ := by
      unfold normSq dot chaplyginEigenvec chaplyginR chaplyginRDeriv
      field_simp [ha1, hb1, hc1]; ring
    rw [hident, hr1, zero_add]
  · have hident : normSq (chaplyginEigenvec I₁ I₂ I₃ D γ s₂) =
        chaplyginR I₁ I₂ I₃ D γ s₂ + (s₂ - D) * chaplyginRDeriv I₁ I₂ I₃ D γ s₂ := by
      unfold normSq dot chaplyginEigenvec chaplyginR chaplyginRDeriv
      field_simp [ha2, hb2, hc2]; ring
    rw [hident, hr2, zero_add]

private lemma triple_sq_eq_gram (a b c : Vec3) :
    (dot (cross a b) c) ^ 2 =
      normSq a * normSq b * normSq c + 2 * dot a b * dot b c * dot c a -
      normSq a * (dot b c) ^ 2 - normSq b * (dot c a) ^ 2 - normSq c * (dot a b) ^ 2 := by
  unfold normSq dot cross; ring

private lemma cramer_vec3 (a b c r : Vec3) :
    dot (cross a b) c • r =
      dot r a • cross b c + dot r b • cross c a + dot r c • cross a b := by
  ext <;> simp [cross, dot] <;> ring

private lemma orthogonal_expansion_vec3 {a b c : Vec3}
    (hab : dot a b = 0) (hbc : dot b c = 0) (hca : dot c a = 0)
    (ha : normSq a ≠ 0) (hb : normSq b ≠ 0) (hc : normSq c ≠ 0) (x : Vec3) :
    x = (dot x a / normSq a) • a + (dot x b / normSq b) • b + (dot x c / normSq c) • c := by
  set r := x - ((dot x a / normSq a) • a + (dot x b / normSq b) • b + (dot x c / normSq c) • c)
  have htr2 : (dot (cross a b) c) ^ 2 = normSq a * normSq b * normSq c := by
    rw [triple_sq_eq_gram, hab, hbc, hca]; ring
  have htr : dot (cross a b) c ≠ 0 := by
    intro h0
    have hprod : normSq a * normSq b * normSq c = 0 := by rw [← htr2, h0]; ring
    exact mul_ne_zero (mul_ne_zero ha hb) hc hprod
  have hra : dot r a = 0 := by
    have h1 : dot r a = dot x a - (dot x a / normSq a) * normSq a -
        (dot x b / normSq b) * dot b a - (dot x c / normSq c) * dot c a := by
      simp only [r, dot, normSq, Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.sub_x, Vec3.sub_y,
        Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    rw [h1, dot_comm b a, hab, hca]; field_simp [ha]; ring
  have hrb : dot r b = 0 := by
    have h1 : dot r b = dot x b - (dot x a / normSq a) * dot a b -
        (dot x b / normSq b) * normSq b - (dot x c / normSq c) * dot c b := by
      simp only [r, dot, normSq, Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.sub_x, Vec3.sub_y,
        Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    rw [h1, hab, dot_comm c b, hbc]; field_simp [hb]; ring
  have hrc : dot r c = 0 := by
    have h1 : dot r c = dot x c - (dot x a / normSq a) * dot a c -
        (dot x b / normSq b) * dot b c - (dot x c / normSq c) * normSq c := by
      simp only [r, dot, normSq, Vec3.add_x, Vec3.add_y, Vec3.add_z, Vec3.sub_x, Vec3.sub_y,
        Vec3.sub_z, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    rw [h1, dot_comm a c, hca, hbc]; field_simp [hc]; ring
  have hcr := cramer_vec3 a b c r
  rw [hra, hrb, hrc] at hcr
  have hr0 : r = 0 := by
    ext
    · have hx := congrArg Vec3.x hcr; simp only [Vec3.add_x, Vec3.smul_x, zero_mul, add_zero] at hx
      exact (mul_eq_zero.mp hx).resolve_left htr
    · have hy := congrArg Vec3.y hcr; simp only [Vec3.add_y, Vec3.smul_y, zero_mul, add_zero] at hy
      exact (mul_eq_zero.mp hy).resolve_left htr
    · have hz := congrArg Vec3.z hcr; simp only [Vec3.add_z, Vec3.smul_z, zero_mul, add_zero] at hz
      exact (mul_eq_zero.mp hz).resolve_left htr
  ext
  · have hx := congrArg Vec3.x hr0; simp only [r, Vec3.sub_x, Vec3.zero_x] at hx; linarith
  · have hy := congrArg Vec3.y hr0; simp only [r, Vec3.sub_y, Vec3.zero_y] at hy; linarith
  · have hz := congrArg Vec3.z hr0; simp only [r, Vec3.sub_z, Vec3.zero_z] at hz; linarith

/-- **Simultaneous diagonalization of `‖K‖² = k²` and `2 E = K · A_γ⁻¹ K = h` on `K · γ = 0`:**
In the orthogonal eigenbasis `{v₁, v₂}` of `γ⊥`,
- `‖K‖² = (K · v₁)² / ‖v₁‖² + (K · v₂)² / ‖v₂‖²`,
- `K · A_γ⁻¹ K = s₁⁻¹ (K · v₁)² / ‖v₁‖² + s₂⁻¹ (K · v₂)² / ‖v₂‖²`,
and solving this `2 × 2` system explicitly yields:
- `(K · v₁)² / ‖v₁‖² = s₁ (h s₂ - k²) / (s₂ - s₁)`,
- `(K · v₂)² / ‖v₂‖² = s₂ (k² - h s₁) / (s₂ - s₁)`. -/
theorem chaplygin_diagonalization (I₁ I₂ I₃ D s₁ s₂ k2 h : ℝ) (K γ : Vec3)
    (hγ : normSq γ = 1) (harea : dot K γ = 0)
    (hK : normSq K = k2) (hE : dot K (contactInv I₁ I₂ I₃ D γ K) = h)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D γ ≠ 0)
    (hs : s₁ ≠ s₂) (hs10 : s₁ ≠ 0) (hs20 : s₂ ≠ 0)
    (h1a : I₁ + D ≠ s₁) (h1b : I₂ + D ≠ s₁) (h1c : I₃ + D ≠ s₁)
    (h2a : I₁ + D ≠ s₂) (h2b : I₂ + D ≠ s₂) (h2c : I₃ + D ≠ s₂)
    (hr1 : chaplyginR I₁ I₂ I₃ D γ s₁ = 0) (hr2 : chaplyginR I₁ I₂ I₃ D γ s₂ = 0)
    (hv1 : normSq (chaplyginEigenvec I₁ I₂ I₃ D γ s₁) ≠ 0)
    (hv2 : normSq (chaplyginEigenvec I₁ I₂ I₃ D γ s₂) ≠ 0) :
    let v₁ := chaplyginEigenvec I₁ I₂ I₃ D γ s₁
    let v₂ := chaplyginEigenvec I₁ I₂ I₃ D γ s₂
    (dot K v₁) ^ 2 / normSq v₁ = s₁ * (h * s₂ - k2) / (s₂ - s₁) ∧
    (dot K v₂) ^ 2 / normSq v₂ = s₂ * (k2 - h * s₁) / (s₂ - s₁) := by
  intro v₁ v₂
  obtain ⟨hv1γ, hv2γ, hv12, _, _⟩ :=
    chaplygin_eigenbasis_orthogonal I₁ I₂ I₃ D s₁ s₂ γ hs h1a h1b h1c h2a h2b h2c hr1 hr2
  have hγn : normSq γ ≠ 0 := by rw [hγ]; norm_num
  have hexp := orthogonal_expansion_vec3
    (dot_comm v₁ γ ▸ hv1γ) hv12 hv2γ hγn hv1 hv2 K
  rw [harea, zero_div] at hexp
  set α₁ := dot K v₁ / normSq v₁
  set α₂ := dot K v₂ / normSq v₂
  have hKeq : K = α₁ • v₁ + α₂ • v₂ := by
    ext
    · have hx := congrArg Vec3.x hexp; simp only [Vec3.add_x, Vec3.smul_x, zero_mul, zero_add] at hx
      simpa only [Vec3.add_x, Vec3.smul_x, α₁, α₂] using hx
    · have hy := congrArg Vec3.y hexp; simp only [Vec3.add_y, Vec3.smul_y, zero_mul, zero_add] at hy
      simpa only [Vec3.add_y, Vec3.smul_y, α₁, α₂] using hy
    · have hz := congrArg Vec3.z hexp; simp only [Vec3.add_z, Vec3.smul_z, zero_mul, zero_add] at hz
      simpa only [Vec3.add_z, Vec3.smul_z, α₁, α₂] using hz
  have heq1 : (dot K v₁) ^ 2 / normSq v₁ + (dot K v₂) ^ 2 / normSq v₂ = k2 := by
    have hns : normSq K = α₁ ^ 2 * normSq v₁ + α₂ ^ 2 * normSq v₂ + 2 * α₁ * α₂ * dot v₁ v₂ := by
      rw [hKeq]; simp only [normSq, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
        Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    rw [hv12, mul_zero, add_zero, hK] at hns
    dsimp only [α₁, α₂] at hns
    field_simp [hv1, hv2] at hns ⊢
    linarith
  obtain ⟨_, heig1⟩ := chaplygin_eigenvec_contactInv I₁ I₂ I₃ D s₁ γ hγ hJ₁ hJ₂ hJ₃ hΔ hs10
    h1a h1b h1c hr1
  obtain ⟨_, heig2⟩ := chaplygin_eigenvec_contactInv I₁ I₂ I₃ D s₂ γ hγ hJ₁ hJ₂ hJ₃ hΔ hs20
    h2a h2b h2c hr2
  have hlinInv : contactInv I₁ I₂ I₃ D γ K =
      α₁ • contactInv I₁ I₂ I₃ D γ v₁ + α₂ • contactInv I₁ I₂ I₃ D γ v₂ := by
    rw [hKeq]
    ext <;>
      (simp only [contactInv, diagInv, dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
         Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring)
  have heq2 : (dot K v₁) ^ 2 / normSq v₁ / s₁ + (dot K v₂) ^ 2 / normSq v₂ / s₂ = h := by
    have hdotE : dot K (contactInv I₁ I₂ I₃ D γ K) =
        α₁ * dot K (contactInv I₁ I₂ I₃ D γ v₁) + α₂ * dot K (contactInv I₁ I₂ I₃ D γ v₂) := by
      rw [hlinInv]; simp only [dot, Vec3.add_x, Vec3.add_y, Vec3.add_z,
        Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    have hd1 : dot K (contactInv I₁ I₂ I₃ D γ v₁) = s₁⁻¹ * dot K v₁ := by
      rw [heig1]
      have hsub : dot K (s₁⁻¹ • (v₁ - γ)) = s₁⁻¹ * (dot K v₁ - dot K γ) := by
        simp only [dot, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z,
          Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
      rw [hsub, harea, sub_zero]
    have hd2 : dot K (contactInv I₁ I₂ I₃ D γ v₂) = s₂⁻¹ * dot K v₂ := by
      rw [heig2]
      have hsub : dot K (s₂⁻¹ • (v₂ - γ)) = s₂⁻¹ * (dot K v₂ - dot K γ) := by
        simp only [dot, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z,
          Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
      rw [hsub, harea, sub_zero]
    rw [hd1, hd2, hE] at hdotE
    dsimp only [α₁, α₂] at hdotE
    field_simp [hv1, hv2, hs10, hs20] at hdotE ⊢
    linarith
  have h21 : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hs.symm
  refine ⟨?_, ?_⟩
  · field_simp [h21]
    have hcomb := congrArg (fun x => x * (s₁ * s₂)) heq2
    field_simp [hs10, hs20] at hcomb
    linear_combination hcomb - s₁ * heq1
  · field_simp [h21]
    have hcomb := congrArg (fun x => x * (s₁ * s₂)) heq2
    field_simp [hs10, hs20] at hcomb
    linear_combination s₂ * heq1 - hcomb

/-! #### 7d. Exact genus-2 hyperelliptic polynomials & separated differential equations (§3) -/

/-- **Chaplygin's exact degree-6 genus-2 hyperelliptic polynomial (`1903, §3`):**
`Φ_Chap(s) = (4 / (J₁ J₂ J₃)) · s (s - D)(h s - k²)(J₁ - s)(J₂ - s)(J₃ - s)`,
where `J_i = I_i + D`, `k² = ‖K‖²`, and `h = 2 E`. -/
noncomputable def chaplyginPoly6 (I₁ I₂ I₃ D h k2 s : ℝ) : ℝ :=
  4 / ((I₁ + D) * (I₂ + D) * (I₃ + D)) *
    s * (s - D) * (h * s - k2) * ((I₁ + D) - s) * ((I₂ + D) - s) * ((I₃ + D) - s)

/-- **Reciprocal degree-5 genus-2 hyperelliptic polynomial in `u = 1/s`** (with `a_i = (I_i + D)⁻¹`):
`Ψ_Chap(u) = 4 (1 - D u)(k² u - h)(a₁ - u)(a₂ - u)(a₃ - u)`. -/
noncomputable def chaplyginPoly5 (I₁ I₂ I₃ D h k2 u : ℝ) : ℝ :=
  4 * (1 - D * u) * (k2 * u - h) *
    ((I₁ + D)⁻¹ - u) * ((I₂ + D)⁻¹ - u) * ((I₃ + D)⁻¹ - u)

/-- Exact birational transformation between the degree-6 and degree-5 genus-2 polynomials:
`Ψ_Chap(s⁻¹) = Φ_Chap(s) / s⁶`. -/
theorem chaplyginPoly5_inv (I₁ I₂ I₃ D h k2 s : ℝ)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0) (hs : s ≠ 0) :
    chaplyginPoly5 I₁ I₂ I₃ D h k2 s⁻¹ = chaplyginPoly6 I₁ I₂ I₃ D h k2 s / s ^ 6 := by
  unfold chaplyginPoly5 chaplyginPoly6
  field_simp [hJ₁, hJ₂, hJ₃, hs]
  ring

private lemma chaplygin_separation_one {I₁ I₂ I₃ D k2 h : ℝ} {ω γ : ℝ → Vec3}
    {s₁ : ℝ → ℝ} {s₂_val t : ℝ}
    (htraj : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t)
    (hγ : normSq (γ t) = 1)
    (harea : dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (γ t) = 0)
    (hK : normSq (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) = k2)
    (hE : 2 * kineticEnergy I₁ I₂ I₃ D (γ t) (ω t) = h)
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D (γ t) ≠ 0)
    (hs1d : DifferentiableAt ℝ s₁ t)
    (hR_ev : ∀ᶠ u in nhds t, chaplyginR I₁ I₂ I₃ D (γ u) (s₁ u) = 0)
    (hr2 : chaplyginR I₁ I₂ I₃ D (γ t) s₂_val = 0)
    (hs : s₁ t ≠ s₂_val) (hs10 : s₁ t ≠ 0) (hs20 : s₂_val ≠ 0)
    (hs1D : s₁ t ≠ D) (hs2D : s₂_val ≠ D)
    (h1a : I₁ + D ≠ s₁ t) (h1b : I₂ + D ≠ s₁ t) (h1c : I₃ + D ≠ s₁ t)
    (h2a : I₁ + D ≠ s₂_val) (h2b : I₂ + D ≠ s₂_val) (h2c : I₃ + D ≠ s₂_val) :
    (s₁ t - s₂_val) ^ 2 * chaplyginDelta I₁ I₂ I₃ D (γ t) * (deriv s₁ t) ^ 2 =
      chaplyginPoly6 I₁ I₂ I₃ D h k2 (s₁ t) := by
  set K := contactMomentum I₁ I₂ I₃ D (γ t) (ω t)
  set g := γ t
  set w := ω t
  set u₁ := s₁ t
  set u₂ := s₂_val
  set v₁ := chaplyginEigenvec I₁ I₂ I₃ D g u₁
  set v₂ := chaplyginEigenvec I₁ I₂ I₃ D g u₂
  have hr1 : chaplyginR I₁ I₂ I₃ D g u₁ = 0 := hR_ev.self_of_nhds
  have ha1 : (I₁ + D) - u₁ ≠ 0 := sub_ne_zero.mpr h1a
  have hb1 : (I₂ + D) - u₁ ≠ 0 := sub_ne_zero.mpr h1b
  have hc1 : (I₃ + D) - u₁ ≠ 0 := sub_ne_zero.mpr h1c
  have ha2 : (I₁ + D) - u₂ ≠ 0 := sub_ne_zero.mpr h2a
  have hb2 : (I₂ + D) - u₂ ≠ 0 := sub_ne_zero.mpr h2b
  have hc2 : (I₃ + D) - u₂ ≠ 0 := sub_ne_zero.mpr h2c
  have hd1 : u₁ - D ≠ 0 := sub_ne_zero.mpr hs1D
  have hd2 : u₂ - D ≠ 0 := sub_ne_zero.mpr hs2D
  have h12 : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hs
  have h21 : u₂ - u₁ ≠ 0 := sub_ne_zero.mpr hs.symm
  -- Step 1: Differentiate `chaplyginR I₁ I₂ I₃ D (γ u) (s₁ u) = 0` at `t` to obtain
  -- `R'(u₁) · s₁'(t) = -2 · v₁ · (γ × ω) = 2 · ω · (γ × v₁)`.
  have hR_deriv : HasDerivAt (fun u => chaplyginR I₁ I₂ I₃ D (γ u) (s₁ u))
      (2 * dot v₁ (cross g w) + chaplyginRDeriv I₁ I₂ I₃ D g u₁ * deriv s₁ t) t := by
    unfold chaplyginR
    have hds := hs1d.hasDerivAt
    have ht1 : HasDerivAt (fun u => I₁ * (γ u).x ^ 2 / ((I₁ + D) - s₁ u))
        (2 * (I₁ * g.x / ((I₁ + D) - u₁)) * (cross g w).x +
          I₁ * g.x ^ 2 / ((I₁ + D) - u₁) ^ 2 * deriv s₁ t) t := by
      have hnum : HasDerivAt (fun u => I₁ * (γ u).x ^ 2) (2 * I₁ * g.x * (cross g w).x) t :=
        hasDerivAt_of_eq ((htraj.dgx.pow 2).const_mul I₁) (by dsimp only [g, w]; ring)
      have hden : HasDerivAt (fun u => (I₁ + D) - s₁ u) (-deriv s₁ t) t :=
        hasDerivAt_of_eq ((hasDerivAt_const t (I₁ + D)).fun_sub hds) (by ring)
      exact hasDerivAt_of_eq (hnum.fun_div hden ha1) (by dsimp only [g, u₁]; field_simp [ha1]; ring)
    have ht2 : HasDerivAt (fun u => I₂ * (γ u).y ^ 2 / ((I₂ + D) - s₁ u))
        (2 * (I₂ * g.y / ((I₂ + D) - u₁)) * (cross g w).y +
          I₂ * g.y ^ 2 / ((I₂ + D) - u₁) ^ 2 * deriv s₁ t) t := by
      have hnum : HasDerivAt (fun u => I₂ * (γ u).y ^ 2) (2 * I₂ * g.y * (cross g w).y) t :=
        hasDerivAt_of_eq ((htraj.dgy.pow 2).const_mul I₂) (by dsimp only [g, w]; ring)
      have hden : HasDerivAt (fun u => (I₂ + D) - s₁ u) (-deriv s₁ t) t :=
        hasDerivAt_of_eq ((hasDerivAt_const t (I₂ + D)).fun_sub hds) (by ring)
      exact hasDerivAt_of_eq (hnum.fun_div hden hb1) (by dsimp only [g, u₁]; field_simp [hb1]; ring)
    have ht3 : HasDerivAt (fun u => I₃ * (γ u).z ^ 2 / ((I₃ + D) - s₁ u))
        (2 * (I₃ * g.z / ((I₃ + D) - u₁)) * (cross g w).z +
          I₃ * g.z ^ 2 / ((I₃ + D) - u₁) ^ 2 * deriv s₁ t) t := by
      have hnum : HasDerivAt (fun u => I₃ * (γ u).z ^ 2) (2 * I₃ * g.z * (cross g w).z) t :=
        hasDerivAt_of_eq ((htraj.dgz.pow 2).const_mul I₃) (by dsimp only [g, w]; ring)
      have hden : HasDerivAt (fun u => (I₃ + D) - s₁ u) (-deriv s₁ t) t :=
        hasDerivAt_of_eq ((hasDerivAt_const t (I₃ + D)).fun_sub hds) (by ring)
      exact hasDerivAt_of_eq (hnum.fun_div hden hc1) (by dsimp only [g, u₁]; field_simp [hc1]; ring)
    exact hasDerivAt_of_eq ((ht1.fun_add ht2).fun_add ht3) (by
      simp only [dot, chaplyginEigenvec, chaplyginRDeriv, v₁]; ring)
  have hR_zero : HasDerivAt (fun u => chaplyginR I₁ I₂ I₃ D (γ u) (s₁ u)) 0 t :=
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hR_ev
  have hdot_eq : chaplyginRDeriv I₁ I₂ I₃ D g u₁ * deriv s₁ t = 2 * dot w (cross g v₁) := by
    have hu := hR_deriv.unique hR_zero
    have hcyc : dot v₁ (cross g w) = -dot w (cross g v₁) := by unfold dot cross; ring
    linarith
  -- Step 2: Nonvanishing of `R'(u₁)`, `R'(u₂)`, `‖v₁‖²`, `‖v₂‖²` from `chaplyginRDeriv_spheroConical`.
  have hRp1 := chaplyginRDeriv_spheroConical I₁ I₂ I₃ D u₁ u₂ g hγ hs hs1D hs2D
    h1a h1b h1c h2a h2b h2c hr1 hr2
  have hRp2 := chaplyginRDeriv_spheroConical I₁ I₂ I₃ D u₂ u₁ g hγ hs.symm hs2D hs1D
    h2a h2b h2c h1a h1b h1c hr2 hr1
  have hRp1_ne : chaplyginRDeriv I₁ I₂ I₃ D g u₁ ≠ 0 := by
    rw [hRp1]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hI₁ hI₂) hI₃) h12)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd1 hd2) ha1) hb1) hc1)
  have hRp2_ne : chaplyginRDeriv I₁ I₂ I₃ D g u₂ ≠ 0 := by
    rw [hRp2]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hI₁ hI₂) hI₃) h21)
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hd2 hd1) ha2) hb2) hc2)
  obtain ⟨hv1γ, hv2γ, hv12, hv1_sq, hv2_sq⟩ :=
    chaplygin_eigenbasis_orthogonal I₁ I₂ I₃ D u₁ u₂ g hs h1a h1b h1c h2a h2b h2c hr1 hr2
  have hv1_ne : normSq v₁ ≠ 0 := by rw [hv1_sq]; exact mul_ne_zero hd1 hRp1_ne
  have hv2_ne : normSq v₂ ≠ 0 := by rw [hv2_sq]; exact mul_ne_zero hd2 hRp2_ne
  -- Step 3: Express `g × v₁` along `v₂`, obtaining `(w · (g × v₁))² = (‖v₁‖² / ‖v₂‖²) (w · v₂)²`.
  have hγn : normSq g ≠ 0 := by rw [hγ]; norm_num
  have hcross_exp := orthogonal_expansion_vec3
    (dot_comm v₁ g ▸ hv1γ) hv12 hv2γ hγn hv1_ne hv2_ne (cross g v₁)
  have hcg : dot (cross g v₁) g = 0 := by rw [dot_comm]; exact dot_cross_self_left g v₁
  have hcv1 : dot (cross g v₁) v₁ = 0 := by rw [dot_comm]; exact dot_cross_self_right g v₁
  rw [hcg, hcv1, zero_div] at hcross_exp
  set c_par := dot (cross g v₁) v₂ / normSq v₂
  have hcross_eq : cross g v₁ = c_par • v₂ := by
    ext
    · have hx := congrArg Vec3.x hcross_exp
      simp only [Vec3.add_x, Vec3.smul_x, zero_div, zero_mul, zero_add] at hx
      simpa only [Vec3.smul_x, c_par] using hx
    · have hy := congrArg Vec3.y hcross_exp
      simp only [Vec3.add_y, Vec3.smul_y, zero_div, zero_mul, zero_add] at hy
      simpa only [Vec3.smul_y, c_par] using hy
    · have hz := congrArg Vec3.z hcross_exp
      simp only [Vec3.add_z, Vec3.smul_z, zero_div, zero_mul, zero_add] at hz
      simpa only [Vec3.smul_z, c_par] using hz
  have hc_par_sq : c_par ^ 2 = normSq v₁ / normSq v₂ := by
    have hlag := lagrange_identity g v₁
    rw [hγ, one_mul, dot_comm g v₁, hv1γ, zero_pow (by norm_num), sub_zero] at hlag
    have hns : normSq (cross g v₁) = c_par ^ 2 * normSq v₂ := by
      rw [hcross_eq]; simp only [normSq, dot, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    rw [hns] at hlag
    field_simp [hv2_ne]; linarith
  have hw_cross_sq : (dot w (cross g v₁)) ^ 2 = (normSq v₁ / normSq v₂) * (dot w v₂) ^ 2 := by
    rw [hcross_eq]
    have hsc : dot w (c_par • v₂) = c_par * dot w v₂ := by
      simp only [dot, Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    rw [hsc, mul_pow, hc_par_sq]
  -- Step 4: Evaluate `w · v₂ = (K · v₂) / u₂` via `A_γ⁻¹` symmetry and eigenvector identity.
  have hw_eq : w = contactInv I₁ I₂ I₃ D g K :=
    (chaplygin_inverse_left I₁ I₂ I₃ D g w hJ₁ hJ₂ hJ₃ hΔ).symm
  obtain ⟨_, heig2⟩ := chaplygin_eigenvec_contactInv I₁ I₂ I₃ D u₂ g hγ hJ₁ hJ₂ hJ₃ hΔ hs20
    h2a h2b h2c hr2
  have hwv2 : dot w v₂ = dot K v₂ / u₂ := by
    rw [hw_eq, dot_comm, contactInv_symmetric, dot_comm, heig2]
    have hsub : dot K (u₂⁻¹ • (v₂ - g)) = u₂⁻¹ * (dot K v₂ - dot K g) := by
      simp only [dot, Vec3.sub_x, Vec3.sub_y, Vec3.sub_z,
        Vec3.smul_x, Vec3.smul_y, Vec3.smul_z]; ring
    rw [hsub, harea, sub_zero]; ring
  -- Step 5: Plug in simultaneous diagonalization `(K · v₂)² / ‖v₂‖² = u₂ (k² - h u₁) / (u₂ - u₁)`
  -- and the exact factorization of `Δ` and `R'(u₁)`.
  have hE' : dot K (contactInv I₁ I₂ I₃ D g K) = h := by
    rw [← hw_eq]; unfold kineticEnergy at hE; linarith
  obtain ⟨_, hdiag2⟩ := chaplygin_diagonalization I₁ I₂ I₃ D u₁ u₂ k2 h K g hγ harea hK hE'
    hJ₁ hJ₂ hJ₃ hΔ hs hs10 hs20 h1a h1b h1c h2a h2b h2c hr1 hr2 hv1_ne hv2_ne
  have hDelta_fac := chaplyginDelta_spheroConical I₁ I₂ I₃ D u₁ u₂ g hγ hJ₁ hJ₂ hJ₃
    hs hs1D hs2D h1a h1b h1c h2a h2b h2c hr1 hr2
  have hsq_eq : (chaplyginRDeriv I₁ I₂ I₃ D g u₁) ^ 2 * (deriv s₁ t) ^ 2 =
      4 * normSq v₁ * ((k2 - h * u₁) / (u₂ * (u₂ - u₁))) := by
    calc
      (chaplyginRDeriv I₁ I₂ I₃ D g u₁) ^ 2 * (deriv s₁ t) ^ 2
          = (chaplyginRDeriv I₁ I₂ I₃ D g u₁ * deriv s₁ t) ^ 2 := by ring
      _ = (2 * dot w (cross g v₁)) ^ 2 := by rw [hdot_eq]
      _ = 4 * (dot w (cross g v₁)) ^ 2 := by ring
      _ = 4 * ((normSq v₁ / normSq v₂) * (dot w v₂) ^ 2) := by rw [hw_cross_sq]
      _ = 4 * normSq v₁ * (((dot K v₂) ^ 2 / normSq v₂) / u₂ ^ 2) := by
          rw [hwv2]; field_simp [hv2_ne, hs20]
      _ = 4 * normSq v₁ * ((u₂ * (k2 - h * u₁) / (u₂ - u₁)) / u₂ ^ 2) := by rw [hdiag2]
      _ = 4 * normSq v₁ * ((k2 - h * u₁) / (u₂ * (u₂ - u₁))) := by
          field_simp [hs20, h21]
  rw [hv1_sq] at hsq_eq
  -- Cancel one factor of `R'(u₁) ≠ 0`:
  have hRp_ds2 : chaplyginRDeriv I₁ I₂ I₃ D g u₁ * (deriv s₁ t) ^ 2 =
      4 * (u₁ - D) * (k2 - h * u₁) / (u₂ * (u₂ - u₁)) := by
    apply mul_left_cancel₀ hRp1_ne
    have hlhs : chaplyginRDeriv I₁ I₂ I₃ D g u₁ *
        (chaplyginRDeriv I₁ I₂ I₃ D g u₁ * (deriv s₁ t) ^ 2) =
        (chaplyginRDeriv I₁ I₂ I₃ D g u₁) ^ 2 * (deriv s₁ t) ^ 2 := by ring
    rw [hlhs, hsq_eq]
    field_simp [hs20, h21]
  -- Multiply by `(u₁ - u₂)² * Δ / R'(u₁)` and simplify via `hDelta_fac` and `hRp1`:
  have hmain : (u₁ - u₂) ^ 2 * chaplyginDelta I₁ I₂ I₃ D g * (deriv s₁ t) ^ 2 =
      (u₁ - u₂) ^ 2 * (chaplyginDelta I₁ I₂ I₃ D g / chaplyginRDeriv I₁ I₂ I₃ D g u₁) *
        (chaplyginRDeriv I₁ I₂ I₃ D g u₁ * (deriv s₁ t) ^ 2) := by
    field_simp [hRp1_ne]
  rw [hmain, hRp_ds2, hDelta_fac, hRp1]
  unfold chaplyginPoly6
  field_simp [hI₁, hI₂, hI₃, hJ₁, hJ₂, hJ₃, hd1, hd2, ha1, hb1, hc1, h12, h21, hs20]
  ring

/-- **Chaplygin's §3 Separation of Variables Theorem (physical time `t`, genus-2 hyperelliptic ODEs):**
Along any Chaplygin sphere solution on the unit sphere `‖γ‖² = 1` and zero-area level `K · γ = 0`
with `‖K‖² = k²` and `2 E = h`, the two sphero-conical roots `s₁(t), s₂(t)` satisfy the exact
separated genus-2 hyperelliptic differential equations:
- `(s₁ - s₂)² Δ(γ) (ds₁/dt)² = Φ_Chap(s₁)`,
- `(s₁ - s₂)² Δ(γ) (ds₂/dt)² = Φ_Chap(s₂)`,
where `Φ_Chap(s) = (4 / (J₁ J₂ J₃)) s (s - D)(h s - k²)(J₁ - s)(J₂ - s)(J₃ - s)`. -/
theorem chaplygin_separation {I₁ I₂ I₃ D k2 h : ℝ} {ω γ : ℝ → Vec3}
    {s₁ s₂ : ℝ → ℝ} {t : ℝ}
    (htraj : ChaplyginSphereAt I₁ I₂ I₃ D ω γ t)
    (hγ : normSq (γ t) = 1)
    (harea : dot (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) (γ t) = 0)
    (hK : normSq (contactMomentum I₁ I₂ I₃ D (γ t) (ω t)) = k2)
    (hE : 2 * kineticEnergy I₁ I₂ I₃ D (γ t) (ω t) = h)
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : chaplyginDelta I₁ I₂ I₃ D (γ t) ≠ 0)
    (hs1d : DifferentiableAt ℝ s₁ t) (hs2d : DifferentiableAt ℝ s₂ t)
    (hR1_ev : ∀ᶠ u in nhds t, chaplyginR I₁ I₂ I₃ D (γ u) (s₁ u) = 0)
    (hR2_ev : ∀ᶠ u in nhds t, chaplyginR I₁ I₂ I₃ D (γ u) (s₂ u) = 0)
    (hs : s₁ t ≠ s₂ t) (hs10 : s₁ t ≠ 0) (hs20 : s₂ t ≠ 0)
    (hs1D : s₁ t ≠ D) (hs2D : s₂ t ≠ D)
    (h1a : I₁ + D ≠ s₁ t) (h1b : I₂ + D ≠ s₁ t) (h1c : I₃ + D ≠ s₁ t)
    (h2a : I₁ + D ≠ s₂ t) (h2b : I₂ + D ≠ s₂ t) (h2c : I₃ + D ≠ s₂ t) :
    (s₁ t - s₂ t) ^ 2 * chaplyginDelta I₁ I₂ I₃ D (γ t) * (deriv s₁ t) ^ 2 =
      chaplyginPoly6 I₁ I₂ I₃ D h k2 (s₁ t) ∧
    (s₁ t - s₂ t) ^ 2 * chaplyginDelta I₁ I₂ I₃ D (γ t) * (deriv s₂ t) ^ 2 =
      chaplyginPoly6 I₁ I₂ I₃ D h k2 (s₂ t) := by
  refine ⟨?_, ?_⟩
  · exact chaplygin_separation_one htraj hγ harea hK hE hI₁ hI₂ hI₃ hJ₁ hJ₂ hJ₃ hΔ
      hs1d hR1_ev hR2_ev.self_of_nhds hs hs10 hs20 hs1D hs2D h1a h1b h1c h2a h2b h2c
  · have h2 := chaplygin_separation_one htraj hγ harea hK hE hI₁ hI₂ hI₃ hJ₁ hJ₂ hJ₃ hΔ
      hs2d hR2_ev hR1_ev.self_of_nhds hs.symm hs20 hs10 hs2D hs1D h2a h2b h2c h1a h1b h1c
    have hsq : (s₁ t - s₂ t) ^ 2 = (s₂ t - s₁ t) ^ 2 := by ring
    rw [hsq]; exact h2

/-- **Chaplygin's §3 Separated Genus-2 Hyperelliptic Equations in Rescaled Time `τ`:**
Under Chaplygin's reducing-multiplier time reparametrization `dt/dτ = √Δ(γ(t(τ)))` (`Δ > 0`),
the factor `Δ(γ)` is absorbed into `d/dτ = √Δ d/dt`, yielding pure genus-2 hyperelliptic equations:
- `(s₁(t(τ)) - s₂(t(τ)))² (d(s₁ ∘ t)/dτ)² = Φ_Chap(s₁(t(τ)))`,
- `(s₁(t(τ)) - s₂(t(τ)))² (d(s₂ ∘ t)/dτ)² = Φ_Chap(s₂(t(τ)))`. -/
theorem chaplygin_separation_rescaled {I₁ I₂ I₃ D k2 h : ℝ} {ω γ : ℝ → Vec3}
    {s₁ s₂ t : ℝ → ℝ} {τ : ℝ}
    (htraj : ChaplyginSphereAt I₁ I₂ I₃ D ω γ (t τ))
    (ht : HasDerivAt t (Real.sqrt (chaplyginDelta I₁ I₂ I₃ D (γ (t τ)))) τ)
    (hγ : normSq (γ (t τ)) = 1)
    (harea : dot (contactMomentum I₁ I₂ I₃ D (γ (t τ)) (ω (t τ))) (γ (t τ)) = 0)
    (hK : normSq (contactMomentum I₁ I₂ I₃ D (γ (t τ)) (ω (t τ))) = k2)
    (hE : 2 * kineticEnergy I₁ I₂ I₃ D (γ (t τ)) (ω (t τ)) = h)
    (hI₁ : I₁ ≠ 0) (hI₂ : I₂ ≠ 0) (hI₃ : I₃ ≠ 0)
    (hJ₁ : I₁ + D ≠ 0) (hJ₂ : I₂ + D ≠ 0) (hJ₃ : I₃ + D ≠ 0)
    (hΔ : 0 < chaplyginDelta I₁ I₂ I₃ D (γ (t τ)))
    (hs1d : DifferentiableAt ℝ s₁ (t τ)) (hs2d : DifferentiableAt ℝ s₂ (t τ))
    (hR1_ev : ∀ᶠ u in nhds (t τ), chaplyginR I₁ I₂ I₃ D (γ u) (s₁ u) = 0)
    (hR2_ev : ∀ᶠ u in nhds (t τ), chaplyginR I₁ I₂ I₃ D (γ u) (s₂ u) = 0)
    (hs : s₁ (t τ) ≠ s₂ (t τ)) (hs10 : s₁ (t τ) ≠ 0) (hs20 : s₂ (t τ) ≠ 0)
    (hs1D : s₁ (t τ) ≠ D) (hs2D : s₂ (t τ) ≠ D)
    (h1a : I₁ + D ≠ s₁ (t τ)) (h1b : I₂ + D ≠ s₁ (t τ)) (h1c : I₃ + D ≠ s₁ (t τ))
    (h2a : I₁ + D ≠ s₂ (t τ)) (h2b : I₂ + D ≠ s₂ (t τ)) (h2c : I₃ + D ≠ s₂ (t τ)) :
    (s₁ (t τ) - s₂ (t τ)) ^ 2 * (deriv (s₁ ∘ t) τ) ^ 2 =
      chaplyginPoly6 I₁ I₂ I₃ D h k2 (s₁ (t τ)) ∧
    (s₁ (t τ) - s₂ (t τ)) ^ 2 * (deriv (s₂ ∘ t) τ) ^ 2 =
      chaplyginPoly6 I₁ I₂ I₃ D h k2 (s₂ (t τ)) := by
  obtain ⟨hsep1, hsep2⟩ := chaplygin_separation htraj hγ harea hK hE hI₁ hI₂ hI₃ hJ₁ hJ₂ hJ₃
    (ne_of_gt hΔ) hs1d hs2d hR1_ev hR2_ev hs hs10 hs20 hs1D hs2D h1a h1b h1c h2a h2b h2c
  have hsq : Real.sqrt (chaplyginDelta I₁ I₂ I₃ D (γ (t τ))) ^ 2 =
      chaplyginDelta I₁ I₂ I₃ D (γ (t τ)) := Real.sq_sqrt hΔ.le
  have hd1 : deriv (s₁ ∘ t) τ =
      deriv s₁ (t τ) * Real.sqrt (chaplyginDelta I₁ I₂ I₃ D (γ (t τ))) :=
    (hs1d.hasDerivAt.comp τ ht).deriv
  have hd2 : deriv (s₂ ∘ t) τ =
      deriv s₂ (t τ) * Real.sqrt (chaplyginDelta I₁ I₂ I₃ D (γ (t τ))) :=
    (hs2d.hasDerivAt.comp τ ht).deriv
  refine ⟨?_, ?_⟩
  · rw [hd1, mul_pow, hsq]; linarith
  · rw [hd2, mul_pow, hsq]; linarith

/-- **Abel–Jacobi holomorphic 1-form quadratures on the genus-2 hyperelliptic curve
`y² = Φ_Chap(s)` (and equivalently `Y² = Ψ_Chap(u)` under `u = 1/s`):**
Given `s₁ ≠ s₂` and nonvanishing branch values `y₁, y₂` satisfying
`(s₁ - s₂) s₁' = y₁` and `(s₂ - s₁) s₂' = y₂` (with `y_r² = Φ_Chap(s_r)`), the two canonical
holomorphic differentials on the genus-2 hyperelliptic curve linearize the flow:
1. `s₁' / y₁ + s₂' / y₂ = 0`,
2. `s₁ s₁' / y₁ + s₂ s₂' / y₂ = 1`. -/
theorem chaplygin_abel_jacobi_quadrature (s₁ s₂ ds₁ ds₂ y₁ y₂ : ℝ)
    (hs : s₁ ≠ s₂) (hy1 : y₁ ≠ 0) (hy2 : y₂ ≠ 0)
    (h1 : (s₁ - s₂) * ds₁ = y₁) (h2 : (s₂ - s₁) * ds₂ = y₂) :
    ds₁ / y₁ + ds₂ / y₂ = 0 ∧
    s₁ * ds₁ / y₁ + s₂ * ds₂ / y₂ = 1 := by
  have h12 : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hs
  have hds1 : ds₁ / y₁ = 1 / (s₁ - s₂) := by
    field_simp [hy1, h12]; linarith
  have hds2 : ds₂ / y₂ = -1 / (s₁ - s₂) := by
    field_simp [hy2, h12]; linarith
  refine ⟨?_, ?_⟩
  · rw [hds1, hds2]; ring
  · calc
      s₁ * ds₁ / y₁ + s₂ * ds₂ / y₂
          = s₁ * (ds₁ / y₁) + s₂ * (ds₂ / y₂) := by ring
      _ = s₁ * (1 / (s₁ - s₂)) + s₂ * (-1 / (s₁ - s₂)) := by rw [hds1, hds2]
      _ = 1 := by field_simp [h12]; ring

end SovietLean.Chaplygin1903
