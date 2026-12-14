module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Kovalevskaya (1885), *Zusätze und Bemerkungen zu Laplace's Untersuchung
über die Gestalt der Saturnsringe*

Entry: `entries/physics/1885-kovalevskaya-saturn-rings/`.

**Setting.** In *Astronomische Nachrichten* 111, No. 2643 (1885), cols. 37–48, S. V. Kovalevskaya
(published as "Frau Sophie Kowalewsky in Stockholm", submitted by Hugo Gyldén) re-examines
Laplace's theory of the equilibrium figure of a homogeneous fluid ring rotating with uniform
angular velocity `n` around a central body of mass `M` (Saturn).

Taking the mean of the smallest and largest distances of the ring cross-section from the axis of
rotation as the unit of length, she parameterizes the ring surface (Eqs. (2), (5)–(6)) by
```
  x = (1 - a cos t) cos ψ,   y = (1 - a cos t) sin ψ,   z = a φ(t),
```
where `φ(t) = β sin t + β₁ sin 2t + β₂ sin 3t + ⋯`, with `a > 0` small (half the radial thickness)
and `β > 0` the aspect ratio (vertical semi-axis divided by radial semi-axis). Equilibrium of a
thin fluid layer covering the ring requires (Eq. (1))
```
  V + M / √(ρ₁² + z₁²) + (1/2) n² ρ₁² - C = 0
```
on the surface, where `V` is the ring's self-gravitational potential (with `G = 1` and ring
density `1`).

Kovalevskaya's contributions are twofold:
1. **Exact reduction of the ring potential via Gauss's surface integral (cols. 40–42, (3)–(10)).**
   Using Gauss's formula `V = -(1/2) ∬ cos Θ dσ` (3), she reduces `V` without invoking Laplace's
   infinite-cylinder approximation to an exact double integral `V = ∫₀^{2π} W dt` (8)–(9), where
   `W` is transformed by the substitution `√(A sin² ϑ + B) = √B · s` into complete elliptic
   integrals of modulus `k² = B / (A + B)` (10).
2. **Higher-order non-elliptical cross-section (`μ = 1`, `β₁ = a γ`, cols. 45–48).**
   Expanding the equilibrium condition in a cosine series in `t₁` through third order in `a`
   yields the algebraic system (11)–(12) and cols. 46–48 (1)–(3) for `(n², β, γ)`. At zeroth order
   in `a`, this recovers Laplace's equation `M (3 + β²) - 4 π β (1 - β) / (1 + β) = 0`, including
   Laplace's critical mass bound `M / (4π) ≤ 0.0543...` and the existence of two positive
   equilibrium aspect ratios below the maximum. At first order in `a`, the `cos 3t₁` condition
   determines the non-elliptical perturbation `γ`, showing that the equilibrium cross-section is
   strictly egg-shaped (asymmetric between the inner vertex `t = 0` facing Saturn and the outer
   vertex `t = π`), with opposite asymmetry on the two branches for sufficiently small `M`.

## Formal version and match with the paper

| Paper | Lean | Status |
|---|---|---|
| (5)–(7): `r² = B + A sin²((ψ - ψ₁)/2)` | `dist_sq_eq` | proved |
| (3)–(8): Gauss integrand numerator | `gauss_normal_dot_eq` | proved |
| col. 41, (8)–(10): elliptic substitution on `[u, v]` | `elliptic_subst_integral` | proved |
| col. 42: ellipse factorization of `B` | `coeffB_ellipse_factor` | proved |
| col. 42: positivity of elliptical factor | `ellipse_factor_pos` | proved |
| cols. 43, 46: centrifugal Fourier expansion | `centrifugal_fourier` | proved |
| col. 46: central-body potential 3rd-order expansion | `central_potential_taylor3` | proved |
| col. 47: Laplace equation `↔ M/(4π) = f(β)` | `laplaceEq_iff` | proved |
| col. 47: axis-ratio form `λ = 1/β` | `laplaceFunc_inv` | proved |
| col. 47: `M > 0, β > 0 → β < 1` | `laplace_beta_lt_one` | proved |
| col. 47: derivative `f'(β)` | `laplaceFunc_hasDerivAt` | proved |
| col. 47: unique maximizer `β_max ∈ (0, 1)` | `exists_unique_laplace_max` | proved |
| col. 47: `0.3855 < β_max < 0.3856`, `f ∈ (0.05430, 0.05431)` | `laplace_max_bounds` | proved |
| col. 47: no equilibrium for `M/(4π) ≥ 0.05431` | `laplace_no_equilibrium_above_max` | proved |
| cols. 47–48: two positive Laplace roots below max | `laplace_two_positive_roots` | proved |
| cols. 46–47, (2)–(3): reduction to `n² = M + a²N` & (3) | `eq2_eq3_reduction` | proved |
| col. 48: `F'(β) = 2Mβ + 4π - 8π/(1+β)²` | `laplaceEq_hasDerivAt` | proved |
| col. 48: `F'(β₀) ≠ 0` at both Laplace roots | `laplaceEq_deriv_ne_zero_at_roots` | proved |
| cols. 46–47, (1): exact `γ` on Laplace curve | `eq4_exact_solve_gamma` | proved |
| cols. 46–47, (1): Kovalevskaya `γ` (`π`-restored) | `eq4_kov_pi_solve_gamma` | proved |
| cols. 47–48: unique resonance `β_* ∈ (0.2399, 0.24)` | `exists_unique_resonance` | proved |
| cols. 47–48: sign flip of `γ` across `β_*` | `gammaExact_sign`, `gammaKovPi_sign` | proved |
| col. 39, (2): equatorial reflection symmetry | `crossSection_symmetry` | proved |
| col. 39, (2): inner & outer radial extrema | `crossSection_radial_bounds` | proved |
| col. 48: inner vertex curvature `κ(0)` | `crossSection_curvature_inner` | proved |
| col. 48: outer vertex curvature `κ(π)` | `crossSection_curvature_outer` | proved |
| col. 48: egg-shaped curvature asymmetry | `curvature_asymmetry_iff` | proved |

**Errata in the 1885 paper recorded in `notes.md`.** Direct verification of Kovalevskaya's
integral (8)–(9) and algebraic derivations uncovers several slips in the 1885 text:
- On col. 41, `W₁` and `W₂` print `a B φ'(t) / √(A + B)` instead of `a √(A + B) φ'(t)` in the
  terms multiplying `𝔍` and `𝔍̄`; on col. 42, `B₁` omits a factor of `2` for the pure ellipse;
- On col. 46, `v₂` and the `γ`-coefficient of `v₃` match the exact Gauss integral (8)–(9), while
  `v₀`, `v₁`, and the `γ = 0` term of `v₃` differ from the exact integral (the `γ = 0` term of `v₃`
  is twice the exact value);
- On col. 46 (bottom) and col. 47 Eq. (1), a factor `π` is omitted from the `γ`-coefficient in
  the fourth equation; on col. 48, the denominator of the Newton correction to `β` omits `π` and
  reverses the sign of the last two terms;
- In the final remark on col. 48, the direction of the curvature inequality at `t = 0` vs. `t = π`
  is reversed (it holds as stated for the *radius of curvature* `1/κ`, while `κ(0) < κ(π)` for the
  smaller root `β₀` and `κ(0) > κ(π)` for the larger root `β₀`).

We formalize both the exact potential result (`gammaExact`) and Kovalevskaya's `v₃` with the
omitted `π` restored (`gammaKovPi`), proving that both share the exact same resonance denominator
`15β³ + 11β² + 9β - 3` and the exact same strict sign behavior on `(0, β_*)` and `(β_*, 1)`.
-/

@[expose] public section

namespace SovietLean.Kovalevskaya1885

noncomputable section

open Real Set Filter Topology

/-! ### 1. Ring surface parameterization and Gauss surface-integral reduction (Eqs. (2)–(10)) -/

/-- A point on the surface of the ring parameterized by `(t, ψ)` as in Eqs. (5)–(6), col. 40. -/
def ringPoint (a : ℝ) (φ : ℝ → ℝ) (t ψ : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - a * cos t) * cos ψ, (1 - a * cos t) * sin ψ, a * φ t)

/-- Kovalevskaya's abbreviation `A` in Eq. (7), col. 40. -/
def coeffA (a t t₁ : ℝ) : ℝ :=
  4 * (1 - a * cos t) * (1 - a * cos t₁)

/-- Kovalevskaya's abbreviation `B` in Eq. (7), col. 40. -/
def coeffB (a : ℝ) (φ : ℝ → ℝ) (t t₁ : ℝ) : ℝ :=
  a ^ 2 * ((cos t - cos t₁) ^ 2 + (φ t - φ t₁) ^ 2)

/-- Kovalevskaya's abbreviation `C` in Eq. (7), col. 40, where `φ'` stands for `φ'(t)`. -/
def coeffC (a : ℝ) (φ : ℝ → ℝ) (φ' t t₁ : ℝ) : ℝ :=
  2 * a ^ 2 * (1 - a * cos t) * ((cos t - cos t₁) * φ' + sin t * (φ t - φ t₁))

/-- Eqs. (5)–(7) (col. 40): the squared Euclidean distance `r² = |P₁ - P|²` between two surface
points `P(t, ψ)` and `P₁(t₁, ψ₁)` equals `B + A sin²((ψ - ψ₁)/2)`. -/
theorem dist_sq_eq (a : ℝ) (φ : ℝ → ℝ) (t t₁ ψ ψ₁ : ℝ) :
    ((1 - a * cos t₁) * cos ψ₁ - (1 - a * cos t) * cos ψ) ^ 2 +
      ((1 - a * cos t₁) * sin ψ₁ - (1 - a * cos t) * sin ψ) ^ 2 +
      (a * φ t₁ - a * φ t) ^ 2 =
    coeffB a φ t t₁ + coeffA a t t₁ * sin ((ψ - ψ₁) / 2) ^ 2 := by
  unfold coeffA coeffB
  have hcos : cos (ψ - ψ₁) = 1 - 2 * sin ((ψ - ψ₁) / 2) ^ 2 := by
    have h := cos_two_mul ((ψ - ψ₁) / 2)
    have hs := sin_sq_add_cos_sq ((ψ - ψ₁) / 2)
    have h2 : 2 * ((ψ - ψ₁) / 2) = ψ - ψ₁ := by ring
    rw [h2] at h
    linarith
  have hsub : cos ψ * cos ψ₁ + sin ψ * sin ψ₁ = 1 - 2 * sin ((ψ - ψ₁) / 2) ^ 2 := by
    rw [← cos_sub, hcos]
  have h1 : sin ψ ^ 2 + cos ψ ^ 2 = 1 := sin_sq_add_cos_sq ψ
  have h2 : sin ψ₁ ^ 2 + cos ψ₁ ^ 2 = 1 := sin_sq_add_cos_sq ψ₁
  linear_combination
    (1 - a * cos t₁) ^ 2 * h2 + (1 - a * cos t) ^ 2 * h1 -
    2 * (1 - a * cos t) * (1 - a * cos t₁) * hsub

/-- Outward surface-element normal vector `∂_t P × ∂_ψ P` for the parameterization (5)
(where `φ'` denotes `φ'(t)`). At the outermost equator `t = π` (`φ'(π) = -β < 0`), it points in
the positive radial direction `(cos ψ, sin ψ, 0)`. -/
def outwardNormal (a φ' t ψ : ℝ) : ℝ × ℝ × ℝ :=
  (-a * φ' * (1 - a * cos t) * cos ψ,
   -a * φ' * (1 - a * cos t) * sin ψ,
   a * sin t * (1 - a * cos t))

/-- Eqs. (3)–(8) (col. 40): in Gauss's potential formula `V = -(1/2) ∬ cos Θ dσ`, the numerator
`-(1/2) (P₁ - P) · (∂_t P × ∂_ψ P)` equals `(1/4) (C - A a φ'(t) sin²((ψ - ψ₁)/2))`. -/
theorem gauss_normal_dot_eq (a : ℝ) (φ : ℝ → ℝ) (φ' t t₁ ψ ψ₁ : ℝ) :
    -(1 / 2 : ℝ) *
      (((1 - a * cos t₁) * cos ψ₁ - (1 - a * cos t) * cos ψ) *
          (-a * φ' * (1 - a * cos t) * cos ψ) +
       ((1 - a * cos t₁) * sin ψ₁ - (1 - a * cos t) * sin ψ) *
          (-a * φ' * (1 - a * cos t) * sin ψ) +
       (a * φ t₁ - a * φ t) * (a * sin t * (1 - a * cos t))) =
    (1 / 4 : ℝ) * (coeffC a φ φ' t t₁ - coeffA a t t₁ * a * φ' * sin ((ψ - ψ₁) / 2) ^ 2) := by
  unfold coeffA coeffC
  have hcos : cos (ψ - ψ₁) = 1 - 2 * sin ((ψ - ψ₁) / 2) ^ 2 := by
    have h := cos_two_mul ((ψ - ψ₁) / 2)
    have hs := sin_sq_add_cos_sq ((ψ - ψ₁) / 2)
    have h2 : 2 * ((ψ - ψ₁) / 2) = ψ - ψ₁ := by ring
    rw [h2] at h
    linarith
  have hsub : cos ψ * cos ψ₁ + sin ψ * sin ψ₁ = 1 - 2 * sin ((ψ - ψ₁) / 2) ^ 2 := by
    rw [← cos_sub, hcos]
  have h1 : sin ψ ^ 2 + cos ψ ^ 2 = 1 := sin_sq_add_cos_sq ψ
  linear_combination
    (1 / 2 : ℝ) * a * φ' * (1 - a * cos t) * (1 - a * cos t₁) * hsub -
    (1 / 2 : ℝ) * a * φ' * (1 - a * cos t) ^ 2 * h1

/-- Kovalevskaya's elliptic substitution `s(ϑ) = √(A sin² ϑ + B) / √B` on col. 41. -/
def ellipticSubst (A B ϑ : ℝ) : ℝ :=
  sqrt (A * sin ϑ ^ 2 + B) / sqrt B

/-- Col. 41, Eq. (10): exact derivative of the substitution `s(ϑ) = √(A sin² ϑ + B) / √B`. -/
theorem ellipticSubst_hasDerivAt {A B : ℝ} (hA : 0 < A) (hB : 0 < B) (ϑ : ℝ) :
    HasDerivAt (ellipticSubst A B)
      (A * sin ϑ * cos ϑ / (sqrt B * sqrt (A * sin ϑ ^ 2 + B))) ϑ := by
  unfold ellipticSubst
  have hpos : A * sin ϑ ^ 2 + B ≠ 0 := by positivity
  have hsin : HasDerivAt (fun x => A * sin x ^ 2 + B) (A * (2 * sin ϑ * cos ϑ)) ϑ := by
    have h1 := (((hasDerivAt_sin ϑ).pow 2).const_mul A).add_const B
    convert h1 using 1
    ring
  have hsq : HasDerivAt (fun x => sqrt (A * sin x ^ 2 + B))
      ((A * (2 * sin ϑ * cos ϑ)) / (2 * sqrt (A * sin ϑ ^ 2 + B))) ϑ :=
    hsin.sqrt hpos
  have hdiv := hsq.div_const (sqrt B)
  convert hdiv using 1
  field_simp [hpos, (sqrt_pos.mpr hB).ne']

/-- Col. 41, Eqs. (8)–(10): pointwise differential identity for Kovalevskaya's transformation of
the integral `W` with modulus `k² = B / (A + B)`. For any `ϑ ∈ (0, π/2)`, multiplying the
transformed `s`-integrand by `s'(ϑ)` recovers the original `ϑ`-integrand of Eq. (8). -/
theorem elliptic_subst_pointwise {A B C a φ' ϑ : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hϑ0 : 0 < ϑ) (hϑ1 : ϑ < π / 2) :
    (C + B * a * φ' - B * a * φ' * ellipticSubst A B ϑ ^ 2) /
      (sqrt (A + B) * sqrt (ellipticSubst A B ϑ ^ 2 - 1) *
        sqrt (1 - (B / (A + B)) * ellipticSubst A B ϑ ^ 2)) *
      (A * sin ϑ * cos ϑ / (sqrt B * sqrt (A * sin ϑ ^ 2 + B))) =
    (C - A * a * φ' * sin ϑ ^ 2) / sqrt (B + A * sin ϑ ^ 2) := by
  set ksq := B / (A + B)
  set s := ellipticSubst A B ϑ
  have hsin : 0 < sin ϑ := sin_pos_of_pos_of_lt_pi hϑ0 (by linarith [pi_pos])
  have hcos : 0 < cos ϑ := cos_pos_of_mem_Ioo ⟨by linarith, hϑ1⟩
  have hAB : 0 < A + B := by linarith
  have hdenom_pos : 0 < A * sin ϑ ^ 2 + B := by positivity
  have hs_sq : s ^ 2 = (A * sin ϑ ^ 2 + B) / B := by
    dsimp only [s, ellipticSubst]
    rw [div_pow, sq_sqrt hdenom_pos.le, sq_sqrt hB.le]
  have hs1 : s ^ 2 - 1 = A * sin ϑ ^ 2 / B := by
    rw [hs_sq]
    field_simp [hB.ne']
    ring
  have hs2 : 1 - ksq * s ^ 2 = A * cos ϑ ^ 2 / (A + B) := by
    rw [hs_sq]
    dsimp only [ksq]
    have hsc := sin_sq_add_cos_sq ϑ
    field_simp [hB.ne', hAB.ne']
    nlinarith
  have hsq1 : sqrt (s ^ 2 - 1) = sqrt A * sin ϑ / sqrt B := by
    rw [hs1, sqrt_div (by positivity), sqrt_mul hA.le, sqrt_sq hsin.le]
  have hsq2 : sqrt (1 - ksq * s ^ 2) = sqrt A * cos ϑ / sqrt (A + B) := by
    rw [hs2, sqrt_div (by positivity), sqrt_mul hA.le, sqrt_sq hcos.le]
  have hnum : C + B * a * φ' - B * a * φ' * s ^ 2 = C - A * a * φ' * sin ϑ ^ 2 := by
    rw [hs_sq]
    field_simp [hB.ne']
    ring
  rw [hnum, hsq1, hsq2]
  have hA_ne : sqrt A ≠ 0 := (sqrt_pos.mpr hA).ne'
  have hB_ne : sqrt B ≠ 0 := (sqrt_pos.mpr hB).ne'
  have hAB_ne : sqrt (A + B) ≠ 0 := (sqrt_pos.mpr hAB).ne'
  have hAsq : sqrt A ^ 2 = A := sq_sqrt hA.le
  have hBadd : B + A * sin ϑ ^ 2 = A * sin ϑ ^ 2 + B := by ring
  rw [hBadd]
  have hD_ne : sqrt (A * sin ϑ ^ 2 + B) ≠ 0 := (sqrt_pos.mpr hdenom_pos).ne'
  field_simp [hA_ne, hB_ne, hAB_ne, hD_ne, hsin.ne', hcos.ne']
  linear_combination (C - A * a * φ' * sin ϑ ^ 2) * (-hAsq)

/-- Col. 41, Eqs. (8)–(10): exact change-of-variables integral identity on every compact
subinterval `[u, v] ⊂ (0, π/2)` transforming the `ϑ`-integral of Eq. (8) into the `s`-integral
of col. 41 with `k² = B / (A + B)`. -/
theorem elliptic_subst_integral {A B C a φ' u v : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hu : 0 < u) (huv : u ≤ v) (hv : v < π / 2) :
    ∫ ϑ in u..v, (C - A * a * φ' * sin ϑ ^ 2) / sqrt (B + A * sin ϑ ^ 2) =
    ∫ s in (ellipticSubst A B u)..(ellipticSubst A B v),
      (C + B * a * φ' - B * a * φ' * s ^ 2) /
        (sqrt (A + B) * sqrt (s ^ 2 - 1) * sqrt (1 - (B / (A + B)) * s ^ 2)) := by
  let g : ℝ → ℝ := fun s =>
    (C + B * a * φ' - B * a * φ' * s ^ 2) /
      (sqrt (A + B) * sqrt (s ^ 2 - 1) * sqrt (1 - (B / (A + B)) * s ^ 2))
  let f' : ℝ → ℝ := fun ϑ =>
    A * sin ϑ * cos ϑ / (sqrt B * sqrt (A * sin ϑ ^ 2 + B))
  have hAB : 0 < A + B := by linarith
  have hderiv : ∀ x ∈ uIcc u v, HasDerivAt (ellipticSubst A B) (f' x) x := fun x _ =>
    ellipticSubst_hasDerivAt hA hB x
  have hcont_f' : ContinuousOn f' (uIcc u v) := by
    apply ContinuousOn.div
    · fun_prop
    · exact continuousOn_const.mul (Continuous.continuousOn (by fun_prop))
    · intro x _
      exact mul_ne_zero (sqrt_pos.mpr hB).ne' (sqrt_pos.mpr (by positivity)).ne'
  have hcont_g : ContinuousOn g (ellipticSubst A B '' uIcc u v) := by
    rintro s ⟨ϑ, hϑ, rfl⟩
    rw [uIcc_of_le huv] at hϑ
    have hϑ0 : 0 < ϑ := lt_of_lt_of_le hu hϑ.1
    have hϑ1 : ϑ < π / 2 := lt_of_le_of_lt hϑ.2 hv
    have hsin : 0 < sin ϑ := sin_pos_of_pos_of_lt_pi hϑ0 (by linarith [pi_pos])
    have hcos : 0 < cos ϑ := cos_pos_of_mem_Ioo ⟨by linarith, hϑ1⟩
    have hs_sq : ellipticSubst A B ϑ ^ 2 = (A * sin ϑ ^ 2 + B) / B := by
      unfold ellipticSubst
      rw [div_pow, sq_sqrt (by positivity), sq_sqrt hB.le]
    have hs1_pos : 0 < ellipticSubst A B ϑ ^ 2 - 1 := by
      rw [hs_sq]
      have : (A * sin ϑ ^ 2 + B) / B - 1 = A * sin ϑ ^ 2 / B := by field_simp [hB.ne']; ring
      rw [this]; positivity
    have hs2_pos : 0 < 1 - B / (A + B) * ellipticSubst A B ϑ ^ 2 := by
      rw [hs_sq]
      have hsc := sin_sq_add_cos_sq ϑ
      have : 1 - B / (A + B) * ((A * sin ϑ ^ 2 + B) / B) = A * cos ϑ ^ 2 / (A + B) := by
        field_simp [hB.ne', hAB.ne']; nlinarith
      rw [this]; positivity
    have hg_at : ContinuousAt g (ellipticSubst A B ϑ) := by
      apply ContinuousAt.div
      · fun_prop
      · fun_prop
      · exact mul_ne_zero
          (mul_ne_zero (sqrt_pos.mpr hAB).ne' (sqrt_pos.mpr hs1_pos).ne')
          (sqrt_pos.mpr hs2_pos).ne'
    exact hg_at.continuousWithinAt
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hderiv hcont_f' hcont_g
  rw [← hcomp]
  apply intervalIntegral.integral_congr
  intro ϑ hϑ
  rw [uIcc_of_le huv] at hϑ
  exact (elliptic_subst_pointwise hA hB (lt_of_lt_of_le hu hϑ.1) (lt_of_le_of_lt hϑ.2 hv)).symm

/-- Col. 42: exact factorization of `B` for the pure elliptical cross-section `φ(t) = β sin t`.
Note the factor of `2` relative to the expression `(1/2)(1+β²) - (1/2)(1-β²) cos(t+t₁)` printed
on col. 42. -/
theorem coeffB_ellipse_factor (a β t t₁ : ℝ) :
    coeffB a (fun x => β * sin x) t t₁ =
    a ^ 2 * (1 - cos (t - t₁)) * ((1 + β ^ 2) - (1 - β ^ 2) * cos (t + t₁)) := by
  have h1 : sin t ^ 2 = 1 - cos t ^ 2 := by linarith [sin_sq_add_cos_sq t]
  have h2 : sin t₁ ^ 2 = 1 - cos t₁ ^ 2 := by linarith [sin_sq_add_cos_sq t₁]
  unfold coeffB
  rw [cos_sub, cos_add]
  have hexp :
      a ^ 2 * ((cos t - cos t₁) ^ 2 + (β * sin t - β * sin t₁) ^ 2) =
      a ^ 2 * ((cos t - cos t₁) ^ 2 +
        β ^ 2 * (sin t ^ 2 - 2 * sin t * sin t₁ + sin t₁ ^ 2)) := by ring
  rw [hexp, h1, h2]
  have hrhs :
      a ^ 2 * (1 - (cos t * cos t₁ + sin t * sin t₁)) *
          (1 + β ^ 2 - (1 - β ^ 2) * (cos t * cos t₁ - sin t * sin t₁)) =
      a ^ 2 * ((1 - cos t * cos t₁) * (1 + β ^ 2 - (1 - β ^ 2) * cos t * cos t₁) -
        sin t * sin t₁ * (1 + β ^ 2 - (1 - β ^ 2) * cos t * cos t₁) +
        (1 - cos t * cos t₁) * (1 - β ^ 2) * sin t * sin t₁ -
        (1 - β ^ 2) * (sin t ^ 2 * sin t₁ ^ 2)) := by ring
  rw [hrhs, h1, h2]
  ring

/-- Col. 42: for `β > 0`, the elliptical factor `(1 + β²) - (1 - β²) cos(t + t₁)` is bounded
below by `2 min(1, β²) > 0` and therefore never vanishes for real `t, t₁`. -/
theorem ellipse_factor_pos {β : ℝ} (hβ : 0 < β) (t t₁ : ℝ) :
    0 < (1 + β ^ 2) - (1 - β ^ 2) * cos (t + t₁) := by
  have hle : cos (t + t₁) ≤ 1 := cos_le_one _
  have hge : -1 ≤ cos (t + t₁) := neg_one_le_cos _
  rcases le_or_gt β 1 with h | h
  · have h1 : 0 ≤ 1 - β ^ 2 := by nlinarith
    nlinarith
  · have h1 : 1 - β ^ 2 < 0 := by nlinarith
    nlinarith

/-! ### 2. Centrifugal and central-body potential expansions (cols. 43, 46) -/

/-- Cols. 43 and 46: exact Fourier cosine expansion of the centrifugal potential
`(1/2) n² ρ₁² = (1/2) n² (1 - a cos t₁)²`. -/
theorem centrifugal_fourier (n a t₁ : ℝ) :
    (1 / 2 : ℝ) * n ^ 2 * (1 - a * cos t₁) ^ 2 =
    (1 / 2 : ℝ) * n ^ 2 * (1 + (1 / 2 : ℝ) * a ^ 2) - n ^ 2 * a * cos t₁ +
      (1 / 4 : ℝ) * n ^ 2 * a ^ 2 * cos (2 * t₁) := by
  rw [cos_two_mul]
  ring

/-- Private helper: keeping the `a`-coefficients abstract avoids degree-10 multivariate expansion
and proves `D(a) P(a)² - 1 = a⁴ R(a)` with a continuous polynomial quotient `R`. -/
private lemma central_potential_poly_div (β γ t₁ : ℝ) :
    ∃ R : ℝ → ℝ, Continuous R ∧ ∀ a : ℝ,
      ((1 - a * cos t₁) ^ 2 + a ^ 2 * (β * sin t₁ + a * γ * sin (2 * t₁)) ^ 2) *
        ((1 + a ^ 2 * ((1 / 2 : ℝ) - (1 / 4 : ℝ) * β ^ 2)) +
         a * (1 + a ^ 2 * ((3 / 4 : ℝ) - (3 / 8 : ℝ) * β ^ 2 - (1 / 2 : ℝ) * β * γ)) * cos t₁ +
         a ^ 2 * ((1 / 4 : ℝ) * (2 + β ^ 2)) * cos (2 * t₁) +
         a ^ 3 * ((1 / 8 : ℝ) * (2 + 3 * β ^ 2) + (1 / 2 : ℝ) * β * γ) * cos (3 * t₁)) ^ 2 - 1 =
      a ^ 4 * R a := by
  set c := cos t₁
  set s := sin t₁
  set d1 : ℝ := -2 * c
  set d2 : ℝ := c ^ 2 + (1 - c ^ 2) * β ^ 2
  set d3 : ℝ := 4 * (1 - c ^ 2) * β * γ * c
  set d4 : ℝ := 4 * (1 - c ^ 2) * γ ^ 2 * c ^ 2
  set p1 : ℝ := c
  set p2 : ℝ := ((1 / 2 : ℝ) - (1 / 4 : ℝ) * β ^ 2) +
    ((1 / 4 : ℝ) * (2 + β ^ 2)) * (2 * c ^ 2 - 1)
  set p3 : ℝ := ((3 / 4 : ℝ) - (3 / 8 : ℝ) * β ^ 2 - (1 / 2 : ℝ) * β * γ) * c +
    ((1 / 8 : ℝ) * (2 + 3 * β ^ 2) + (1 / 2 : ℝ) * β * γ) * (4 * c ^ 3 - 3 * c)
  have hq1 : d1 + 2 * p1 = 0 := by dsimp only [d1, p1]; ring
  have hq2 : d2 + 2 * d1 * p1 + p1 ^ 2 + 2 * p2 = 0 := by dsimp only [d1, d2, p1, p2]; ring
  have hq3 : d3 + 2 * d2 * p1 + d1 * (p1 ^ 2 + 2 * p2) + 2 * p1 * p2 + 2 * p3 = 0 := by
    dsimp only [d1, d2, d3, p1, p2, p3]; ring
  let q4 : ℝ := d4 + 2 * d3 * p1 + d2 * (p1 ^ 2 + 2 * p2) + d1 * (2 * p1 * p2 + 2 * p3) +
    p2 ^ 2 + 2 * p1 * p3
  let q5 : ℝ := 2 * d4 * p1 + d3 * (p1 ^ 2 + 2 * p2) + d2 * (2 * p1 * p2 + 2 * p3) +
    d1 * (p2 ^ 2 + 2 * p1 * p3) + 2 * p2 * p3
  let q6 : ℝ := d4 * (p1 ^ 2 + 2 * p2) + d3 * (2 * p1 * p2 + 2 * p3) +
    d2 * (p2 ^ 2 + 2 * p1 * p3) + d1 * (2 * p2 * p3) + p3 ^ 2
  let q7 : ℝ := d4 * (2 * p1 * p2 + 2 * p3) + d3 * (p2 ^ 2 + 2 * p1 * p3) +
    d2 * (2 * p2 * p3) + d1 * p3 ^ 2
  let q8 : ℝ := d4 * (p2 ^ 2 + 2 * p1 * p3) + d3 * (2 * p2 * p3) + d2 * p3 ^ 2
  let q9 : ℝ := d4 * (2 * p2 * p3) + d3 * p3 ^ 2
  let q10 : ℝ := d4 * p3 ^ 2
  refine ⟨fun a => q4 + q5 * a + q6 * a ^ 2 + q7 * a ^ 3 + q8 * a ^ 4 + q9 * a ^ 5 + q10 * a ^ 6,
    by fun_prop, ?_⟩
  intro a
  have hc2 : cos (2 * t₁) = 2 * c ^ 2 - 1 := cos_two_mul t₁
  have hs2 : sin (2 * t₁) = 2 * s * c := sin_two_mul t₁
  have hc3 : cos (3 * t₁) = 4 * c ^ 3 - 3 * c := cos_three_mul t₁
  have hsc : s ^ 2 = 1 - c ^ 2 := by linarith [sin_sq_add_cos_sq t₁]
  have hD : (1 - a * c) ^ 2 + a ^ 2 * (β * s + a * γ * sin (2 * t₁)) ^ 2 =
      1 + d1 * a + d2 * a ^ 2 + d3 * a ^ 3 + d4 * a ^ 4 := by
    rw [hs2]
    have hsub : (β * s + a * γ * (2 * s * c)) ^ 2 = (1 - c ^ 2) * (β + 2 * a * γ * c) ^ 2 := by
      have : (β * s + a * γ * (2 * s * c)) ^ 2 = s ^ 2 * (β + 2 * a * γ * c) ^ 2 := by ring
      rw [this, hsc]
    rw [hsub]
    dsimp only [d1, d2, d3, d4]
    ring
  have hP : (1 + a ^ 2 * ((1 / 2 : ℝ) - (1 / 4 : ℝ) * β ^ 2)) +
      a * (1 + a ^ 2 * ((3 / 4 : ℝ) - (3 / 8 : ℝ) * β ^ 2 - (1 / 2 : ℝ) * β * γ)) * c +
      a ^ 2 * ((1 / 4 : ℝ) * (2 + β ^ 2)) * cos (2 * t₁) +
      a ^ 3 * ((1 / 8 : ℝ) * (2 + 3 * β ^ 2) + (1 / 2 : ℝ) * β * γ) * cos (3 * t₁) =
      1 + p1 * a + p2 * a ^ 2 + p3 * a ^ 3 := by
    rw [hc2, hc3]
    dsimp only [p1, p2, p3]
    ring
  rw [hD, hP]
  dsimp only [q4, q5, q6, q7, q8, q9, q10]
  linear_combination a * hq1 + a ^ 2 * hq2 + a ^ 3 * hq3

/-- Col. 46: Kovalevskaya's Fourier coefficients `m₀, m₁, m₂, m₃` for the central-body potential
`M / √((1 - a cos t₁)² + a² (β sin t₁ + a γ sin 2t₁)²)`, with the `O(a²)` term in `m₀` restored,
are exact through third order in `a`: the difference divided by `a³` tends to `0` as `a → 0`. -/
theorem central_potential_taylor3 (M β γ t₁ : ℝ) :
    Tendsto (fun a : ℝ =>
      (M / sqrt ((1 - a * cos t₁) ^ 2 + a ^ 2 * (β * sin t₁ + a * γ * sin (2 * t₁)) ^ 2) -
        (M * (1 + a ^ 2 * ((1 / 2 : ℝ) - (1 / 4 : ℝ) * β ^ 2)) +
         a * M * (1 + a ^ 2 * ((3 / 4 : ℝ) - (3 / 8 : ℝ) * β ^ 2 - (1 / 2 : ℝ) * β * γ)) * cos t₁ +
         a ^ 2 * M * ((1 / 4 : ℝ) * (2 + β ^ 2)) * cos (2 * t₁) +
         a ^ 3 * M * ((1 / 8 : ℝ) * (2 + 3 * β ^ 2) + (1 / 2 : ℝ) * β * γ) * cos (3 * t₁))) /
      a ^ 3) (𝓝[≠] 0) (𝓝 0) := by
  obtain ⟨R, hRcont, hReq⟩ := central_potential_poly_div β γ t₁
  let D : ℝ → ℝ := fun a =>
    (1 - a * cos t₁) ^ 2 + a ^ 2 * (β * sin t₁ + a * γ * sin (2 * t₁)) ^ 2
  let P : ℝ → ℝ := fun a =>
    (1 + a ^ 2 * ((1 / 2 : ℝ) - (1 / 4 : ℝ) * β ^ 2)) +
      a * (1 + a ^ 2 * ((3 / 4 : ℝ) - (3 / 8 : ℝ) * β ^ 2 - (1 / 2 : ℝ) * β * γ)) * cos t₁ +
      a ^ 2 * ((1 / 4 : ℝ) * (2 + β ^ 2)) * cos (2 * t₁) +
      a ^ 3 * ((1 / 8 : ℝ) * (2 + 3 * β ^ 2) + (1 / 2 : ℝ) * β * γ) * cos (3 * t₁)
  have hDcont : Continuous D := by dsimp only [D]; fun_prop
  have hPcont : Continuous P := by dsimp only [P]; fun_prop
  have hD0 : D 0 = 1 := by dsimp only [D]; ring
  have hP0 : P 0 = 1 := by dsimp only [P]; ring
  have hden_cont : Continuous (fun a => sqrt (D a) * (1 + P a * sqrt (D a))) := by
    have : Continuous (fun a => sqrt (D a)) := hDcont.sqrt
    exact this.mul (continuous_const.add (hPcont.mul this))
  have hden0 : sqrt (D 0) * (1 + P 0 * sqrt (D 0)) = 2 := by
    rw [hD0, hP0, sqrt_one]; norm_num
  have hlim : Tendsto (fun a => -M * a * R a / (sqrt (D a) * (1 + P a * sqrt (D a))))
      (𝓝[≠] 0) (𝓝 0) := by
    have ht : Tendsto (fun a => -M * a * R a / (sqrt (D a) * (1 + P a * sqrt (D a))))
        (𝓝 0) (𝓝 (-M * 0 * R 0 / (sqrt (D 0) * (1 + P 0 * sqrt (D 0))))) := by
      apply Tendsto.div
      · exact ((continuous_const.mul continuous_id).mul hRcont).tendsto 0
      · exact hden_cont.tendsto 0
      · rw [hden0]; norm_num
    rw [hden0] at ht
    simp only [mul_zero, zero_mul, zero_div] at ht
    exact ht.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  have hDpos : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < D a :=
    (hDcont.tendsto 0).eventually (by rw [hD0]; exact Ioi_mem_nhds zero_lt_one)
  have hdenpos : ∀ᶠ a in 𝓝 (0 : ℝ), 0 < 1 + P a * sqrt (D a) := by
    have hc : Continuous (fun a => 1 + P a * sqrt (D a)) :=
      continuous_const.add (hPcont.mul hDcont.sqrt)
    have h0 : 1 + P 0 * sqrt (D 0) = 2 := by rw [hD0, hP0, sqrt_one]; norm_num
    exact (hc.tendsto 0).eventually (by rw [h0]; exact Ioi_mem_nhds two_pos)
  filter_upwards [nhdsWithin_le_nhds hDpos, nhdsWithin_le_nhds hdenpos,
    self_mem_nhdsWithin] with a hDa hdena ha
  have hsq : sqrt (D a) ^ 2 = D a := sq_sqrt hDa.le
  have hsq_ne : sqrt (D a) ≠ 0 := (sqrt_pos.mpr hDa).ne'
  have hden_ne : 1 + P a * sqrt (D a) ≠ 0 := hdena.ne'
  have hPfac : M * (1 + a ^ 2 * ((1 / 2 : ℝ) - (1 / 4 : ℝ) * β ^ 2)) +
      a * M * (1 + a ^ 2 * ((3 / 4 : ℝ) - (3 / 8 : ℝ) * β ^ 2 - (1 / 2 : ℝ) * β * γ)) * cos t₁ +
      a ^ 2 * M * ((1 / 4 : ℝ) * (2 + β ^ 2)) * cos (2 * t₁) +
      a ^ 3 * M * ((1 / 8 : ℝ) * (2 + 3 * β ^ 2) + (1 / 2 : ℝ) * β * γ) * cos (3 * t₁) =
      M * P a := by dsimp only [P]; ring
  change -M * a * R a / (sqrt (D a) * (1 + P a * sqrt (D a))) =
    (M / sqrt (D a) - _) / a ^ 3
  rw [hPfac]
  have hpoly : D a * P a ^ 2 - 1 = a ^ 4 * R a := hReq a
  have hdiff : 1 - P a * sqrt (D a) = -a ^ 4 * R a / (1 + P a * sqrt (D a)) := by
    rw [eq_div_iff hden_ne]
    linear_combination -P a ^ 2 * hsq - hpoly
  have hstep : M / sqrt (D a) - M * P a = M * (1 - P a * sqrt (D a)) / sqrt (D a) := by
    field_simp [hsq_ne]
  rw [hstep, hdiff]
  field_simp [hsq_ne, hden_ne, ha]

/-! ### 3. Laplace's zeroth-order equilibrium equation and critical mass bound (cols. 47–48) -/

/-- Laplace's equilibrium function `f(β) = β (1 - β) / ((1 + β) (3 + β²))` relating the central
mass `M / (4π)` to the cross-section aspect ratio `β` (col. 47). -/
def laplaceFunc (β : ℝ) : ℝ :=
  β * (1 - β) / ((1 + β) * (3 + β ^ 2))

/-- The left-hand side of Laplace's equation on col. 47:
`F(M, β) = M (3 + β²) - 4 π β (1 - β) / (1 + β)`. -/
def laplaceEq (M β : ℝ) : ℝ :=
  M * (3 + β ^ 2) - 4 * π * β * (1 - β) / (1 + β)

/-- Col. 47: Laplace's equation `M (3 + β²) - 4 π β (1 - β) / (1 + β) = 0` is equivalent to
`M / (4π) = laplaceFunc β` (for `β ≠ -1`). -/
theorem laplaceEq_iff {M β : ℝ} (hβ : 1 + β ≠ 0) :
    laplaceEq M β = 0 ↔ M / (4 * π) = laplaceFunc β := by
  unfold laplaceEq laplaceFunc
  have hpi : (4 : ℝ) * π ≠ 0 := by positivity
  have h3 : 3 + β ^ 2 ≠ 0 := by positivity
  constructor
  · intro h
    have h1 : M * (3 + β ^ 2) = 4 * π * β * (1 - β) / (1 + β) := sub_eq_zero.mp h
    field_simp [hpi, hβ, h3]
    have h2 : M * (3 + β ^ 2) * (1 + β) = 4 * π * β * (1 - β) := by
      rw [h1]; field_simp [hβ]
    linarith
  · intro h
    have h1 : M * ((1 + β) * (3 + β ^ 2)) = 4 * π * (β * (1 - β)) := by
      have := (div_eq_div_iff hpi (mul_ne_zero hβ h3)).mp h
      linarith
    field_simp [hβ]
    linarith

/-- Equivalence with the classical major-to-minor axis ratio `λ = 1 / β`:
`laplaceFunc (1 / λ) = λ (λ - 1) / ((λ + 1) (3 λ² + 1))`. -/
theorem laplaceFunc_inv {lam : ℝ} (hlam : lam ≠ 0) :
    laplaceFunc (1 / lam) = lam * (lam - 1) / ((lam + 1) * (3 * lam ^ 2 + 1)) := by
  unfold laplaceFunc
  by_cases h1 : lam + 1 = 0
  · have hlam' : lam = -1 := by linarith
    subst hlam'
    norm_num
  · have h1' : 1 + 1 / lam ≠ 0 := by
      intro h; apply h1; field_simp [hlam] at h; linarith
    have h3 : 3 * lam ^ 2 + 1 ≠ 0 := by positivity
    have h3' : 3 + (1 / lam) ^ 2 ≠ 0 := by positivity
    field_simp [hlam, h1, h1', h3, h3']

/-- Col. 47 ("Die Grösse β ist positiv und darf, damit M positiv sei, nicht grösser als 1 sein"):
if `M > 0`, `β > 0`, and `laplaceEq M β = 0`, then `β < 1` (so the major axis of the generating
ellipse lies in the equatorial plane). -/
theorem laplace_beta_lt_one {M β : ℝ} (hM : 0 < M) (hβ : 0 < β) (heq : laplaceEq M β = 0) :
    β < 1 := by
  have h1 : 1 + β ≠ 0 := by linarith
  have h := (laplaceEq_iff h1).mp heq
  unfold laplaceFunc at h
  have hpos : 0 < M / (4 * π) := by positivity
  rw [h] at hpos
  have hden : 0 < (1 + β) * (3 + β ^ 2) := by positivity
  have hnum : 0 < β * (1 - β) := (div_pos_iff_of_pos_right hden).mp hpos
  nlinarith

/-- Exact derivative of Laplace's function `laplaceFunc β` for `β ≠ -1`:
`f'(β) = (β⁴ - 2β³ - 4β² - 6β + 3) / ((1 + β)² (3 + β²)²)`. -/
theorem laplaceFunc_hasDerivAt {β : ℝ} (hβ : 1 + β ≠ 0) :
    HasDerivAt laplaceFunc
      ((β ^ 4 - 2 * β ^ 3 - 4 * β ^ 2 - 6 * β + 3) / ((1 + β) ^ 2 * (3 + β ^ 2) ^ 2)) β := by
  unfold laplaceFunc
  have hnum : HasDerivAt (fun x : ℝ => x * (1 - x)) (1 - 2 * β) β := by
    have h1 : HasDerivAt (fun x : ℝ => x) 1 β := hasDerivAt_id β
    have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) β := by
      simpa using (hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id β)
    convert h1.fun_mul h2 using 1; ring
  have hden : HasDerivAt (fun x : ℝ => (1 + x) * (3 + x ^ 2))
      (3 + 2 * β + 3 * β ^ 2) β := by
    have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 β := by
      simpa using (hasDerivAt_const β (1 : ℝ)).fun_add (hasDerivAt_id β)
    have h2 : HasDerivAt (fun x : ℝ => 3 + x ^ 2) (2 * β) β := by
      have hp := hasDerivAt_pow 2 β
      convert (hasDerivAt_const β (3 : ℝ)).fun_add hp using 1; ring
    convert h1.fun_mul h2 using 1; ring
  have hden_ne : (1 + β) * (3 + β ^ 2) ≠ 0 := mul_ne_zero hβ (by positivity)
  have hq := hnum.fun_div hden hden_ne
  convert hq using 1
  field_simp [hβ, (show (3 : ℝ) + β ^ 2 ≠ 0 by positivity)]
  ring

/-- The numerator polynomial `q(β) = β⁴ - 2β³ - 4β² - 6β + 3` of `laplaceFunc'`. -/
def laplaceDerivNum (β : ℝ) : ℝ :=
  β ^ 4 - 2 * β ^ 3 - 4 * β ^ 2 - 6 * β + 3

private lemma laplaceDerivNum_strictAntiOn :
    StrictAntiOn laplaceDerivNum (Icc 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 1)
  · exact Continuous.continuousOn (by unfold laplaceDerivNum; fun_prop)
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt laplaceDerivNum (4 * x ^ 3 - 6 * x ^ 2 - 8 * x - 6) x := by
      unfold laplaceDerivNum
      have h4 := hasDerivAt_pow 4 x
      have h3 := (hasDerivAt_pow 3 x).const_mul 2
      have h2 := (hasDerivAt_pow 2 x).const_mul 4
      have h1 : HasDerivAt (fun y : ℝ => 6 * y) 6 x := by
        simpa using (hasDerivAt_id x).const_mul 6
      convert (((h4.fun_sub h3).fun_sub h2).fun_sub h1).add_const 3 using 1; ring
    rw [hd.deriv]
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2
    nlinarith [sq_nonneg x]

/-- Col. 47: `laplaceFunc` has a unique critical point `β_max ∈ (0, 1)`, is strictly increasing
on `[0, β_max]`, strictly decreasing on `[β_max, 1]`, and attains its strict global maximum on
`[0, 1]` at `β_max`. -/
theorem exists_unique_laplace_max :
    ∃! βmax : ℝ, βmax ∈ Ioo 0 1 ∧
      laplaceDerivNum βmax = 0 ∧
      StrictMonoOn laplaceFunc (Icc 0 βmax) ∧
      StrictAntiOn laplaceFunc (Icc βmax 1) ∧
      ∀ β ∈ Icc 0 1, laplaceFunc β ≤ laplaceFunc βmax := by
  have hcont : ContinuousOn laplaceDerivNum (Icc 0 1) :=
    Continuous.continuousOn (by unfold laplaceDerivNum; fun_prop)
  have h0 : laplaceDerivNum 0 = 3 := by unfold laplaceDerivNum; norm_num
  have h1 : laplaceDerivNum 1 = -8 := by unfold laplaceDerivNum; norm_num
  have hmem : (0 : ℝ) ∈ Icc (laplaceDerivNum 1) (laplaceDerivNum 0) := by
    rw [h0, h1]; constructor <;> norm_num
  obtain ⟨βmax, hβmem, hβzero⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
  have hβ0 : 0 < βmax := by
    rcases eq_or_lt_of_le hβmem.1 with rfl | h
    · linarith
    · exact h
  have hβ1 : βmax < 1 := by
    rcases eq_or_lt_of_le hβmem.2 with rfl | h
    · linarith
    · exact h
  have hmono : StrictMonoOn laplaceFunc (Icc 0 βmax) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 βmax)
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx; exact mul_ne_zero (by linarith [hx.1]) (by positivity)
    · intro x hx
      rw [interior_Icc] at hx
      rw [(laplaceFunc_hasDerivAt (by linarith [hx.1])).deriv]
      have hnum : 0 < laplaceDerivNum x := by
        rw [← hβzero]
        exact laplaceDerivNum_strictAntiOn ⟨hx.1.le, le_trans hx.2.le hβ1.le⟩ hβmem hx.2
      have hden : 0 < (1 + x) ^ 2 * (3 + x ^ 2) ^ 2 := by
        have hx1 : 0 < 1 + x := by linarith [hx.1]
        positivity
      exact div_pos hnum hden
  have hanti : StrictAntiOn laplaceFunc (Icc βmax 1) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc βmax 1)
    · apply ContinuousOn.div (by fun_prop) (by fun_prop)
      intro x hx; exact mul_ne_zero (by linarith [hx.1, hβ0]) (by positivity)
    · intro x hx
      rw [interior_Icc] at hx
      rw [(laplaceFunc_hasDerivAt (by linarith [hx.1, hβ0])).deriv]
      have hnum : laplaceDerivNum x < 0 := by
        rw [← hβzero]
        exact laplaceDerivNum_strictAntiOn hβmem ⟨le_trans hβ0.le hx.1.le, hx.2.le⟩ hx.1
      have hden : 0 < (1 + x) ^ 2 * (3 + x ^ 2) ^ 2 := by
        have hx1 : 0 < 1 + x := by linarith [hx.1, hβ0]
        positivity
      exact div_neg_of_neg_of_pos hnum hden
  have hmax : ∀ β ∈ Icc 0 1, laplaceFunc β ≤ laplaceFunc βmax := by
    intro β hβ
    rcases le_total β βmax with h | h
    · exact hmono.monotoneOn ⟨hβ.1, h⟩ ⟨hβ0.le, le_rfl⟩ h
    · exact hanti.antitoneOn ⟨le_rfl, hβ1.le⟩ ⟨h, hβ.2⟩ h
  refine ⟨βmax, ⟨⟨hβ0, hβ1⟩, hβzero, hmono, hanti, hmax⟩, ?_⟩
  rintro y ⟨hy, hyz, -, -, -⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := laplaceDerivNum_strictAntiOn ⟨hy.1.le, hy.2.le⟩ hβmem hlt
    linarith
  · have := laplaceDerivNum_strictAntiOn hβmem ⟨hy.1.le, hy.2.le⟩ hgt
    linarith

/-- Certified global upper bound `laplaceFunc β < 0.05431` for every `β ≥ 0` (col. 47). -/
theorem laplaceFunc_lt_bound {β : ℝ} (hβ : 0 ≤ β) :
    laplaceFunc β < 5431 / 100000 := by
  unfold laplaceFunc
  rw [div_lt_iff₀ (by positivity)]
  have hcert :
      (5431 / 100000 : ℝ) * ((1 + β) * (3 + β ^ 2)) - β * (1 - β) =
      (β - 3855 / 10000) ^ 2 * ((5431 / 100000 : ℝ) * β + 109618301 / 100000000) +
        (6431213 / 400000000000 : ℝ) * β + 10387535259 / 400000000000000 := by
    ring
  have hpos : 0 < (5431 / 100000 : ℝ) * ((1 + β) * (3 + β ^ 2)) - β * (1 - β) := by
    rw [hcert]
    have hsq : 0 ≤ (β - 3855 / 10000) ^ 2 := sq_nonneg _
    have hlin : 0 < (5431 / 100000 : ℝ) * β + 109618301 / 100000000 := by linarith
    have hprod : 0 ≤ (β - 3855 / 10000) ^ 2 * ((5431 / 100000 : ℝ) * β + 109618301 / 100000000) :=
      mul_nonneg hsq hlin.le
    linarith
  linarith

/-- Col. 47 ("dass M/(4π) eine gewisse Grösse (0.0543) nicht überschreiten darf"):
certified bounds on the unique maximizer `β_max` and the critical maximum `laplaceFunc β_max`:
`0.3855 < β_max < 0.3856` and `0.05430 < laplaceFunc β_max < 0.05431`. -/
theorem laplace_max_bounds {βmax : ℝ} (hmem : βmax ∈ Ioo 0 1)
    (hzero : laplaceDerivNum βmax = 0)
    (hmax : ∀ β ∈ Icc 0 1, laplaceFunc β ≤ laplaceFunc βmax) :
    (3855 / 10000 < βmax ∧ βmax < 3856 / 10000) ∧
    (5430 / 100000 < laplaceFunc βmax ∧ laplaceFunc βmax < 5431 / 100000) := by
  have hlo : 0 < laplaceDerivNum (3855 / 10000) := by unfold laplaceDerivNum; norm_num
  have hhi : laplaceDerivNum (3856 / 10000) < 0 := by unfold laplaceDerivNum; norm_num
  have hβlo : 3855 / 10000 < βmax := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hlt
    · linarith
    · have := laplaceDerivNum_strictAntiOn ⟨hmem.1.le, hmem.2.le⟩
        ⟨by norm_num, by norm_num⟩ hlt
      linarith
  have hβhi : βmax < 3856 / 10000 := by
    by_contra h
    push Not at h
    rcases eq_or_lt_of_le h with rfl | hlt
    · linarith
    · have := laplaceDerivNum_strictAntiOn ⟨by norm_num, by norm_num⟩
        ⟨hmem.1.le, hmem.2.le⟩ hlt
      linarith
  have hflo : (5430 / 100000 : ℝ) < laplaceFunc (3855 / 10000) := by
    unfold laplaceFunc; norm_num
  have hfge : laplaceFunc (3855 / 10000) ≤ laplaceFunc βmax :=
    hmax (3855 / 10000) ⟨by norm_num, by norm_num⟩
  exact ⟨⟨hβlo, hβhi⟩, ⟨lt_of_lt_of_le hflo hfge, laplaceFunc_lt_bound hmem.1.le⟩⟩

/-- Col. 47 (Laplace's critical mass bound): if `M / (4π) ≥ 0.05431`, then no positive aspect
ratio `β > 0` satisfies Laplace's equilibrium equation `laplaceEq M β = 0`. -/
theorem laplace_no_equilibrium_above_max {M : ℝ} (hM : 5431 / 100000 ≤ M / (4 * π)) :
    ∀ β > 0, laplaceEq M β ≠ 0 := by
  intro β hβ heq
  have h := (laplaceEq_iff (by linarith)).mp heq
  have hlt := laplaceFunc_lt_bound hβ.le
  linarith

/-- Cols. 47–48 ("Unter dieser Voraussetzung hat die Laplace'sche Gleichung zwei positive Wurzeln"):
for every `M > 0` strictly below Laplace's critical bound `M / (4π) < laplaceFunc βmax`, there
exist a unique smaller root `β₁ ∈ (0, βmax)` and a unique larger root `β₂ ∈ (βmax, 1)` of
`laplaceEq M β = 0`. -/
theorem laplace_two_positive_roots {M βmax : ℝ} (hM : 0 < M)
    (hmem : βmax ∈ Ioo 0 1)
    (hmono : StrictMonoOn laplaceFunc (Icc 0 βmax))
    (hanti : StrictAntiOn laplaceFunc (Icc βmax 1))
    (hbelow : M / (4 * π) < laplaceFunc βmax) :
    (∃! β₁, β₁ ∈ Ioo 0 βmax ∧ laplaceEq M β₁ = 0) ∧
    (∃! β₂, β₂ ∈ Ioo βmax 1 ∧ laplaceEq M β₂ = 0) := by
  have htarget_pos : 0 < M / (4 * π) := by positivity
  have hf0 : laplaceFunc 0 = 0 := by unfold laplaceFunc; norm_num
  have hf1 : laplaceFunc 1 = 0 := by unfold laplaceFunc; norm_num
  have hcont0 : ContinuousOn laplaceFunc (Icc 0 βmax) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; exact mul_ne_zero (by linarith [hx.1]) (by positivity)
  have hcont1 : ContinuousOn laplaceFunc (Icc βmax 1) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    intro x hx; exact mul_ne_zero (by linarith [hx.1, hmem.1]) (by positivity)
  constructor
  · obtain ⟨β₁, hβ₁mem, hβ₁eq⟩ := intermediate_value_Icc hmem.1.le hcont0
      ⟨by linarith [hf0], hbelow.le⟩
    have hβ₁0 : 0 < β₁ := by
      rcases eq_or_lt_of_le hβ₁mem.1 with rfl | h
      · linarith
      · exact h
    have hβ₁m : β₁ < βmax := by
      rcases eq_or_lt_of_le hβ₁mem.2 with rfl | h
      · linarith
      · exact h
    refine ⟨β₁, ⟨⟨hβ₁0, hβ₁m⟩, (laplaceEq_iff (by linarith)).mpr hβ₁eq.symm⟩, ?_⟩
    rintro y ⟨hy, hyeq⟩
    have hyf := (laplaceEq_iff (by linarith [hy.1])).mp hyeq
    exact hmono.injOn ⟨hy.1.le, hy.2.le⟩ hβ₁mem (hyf.symm.trans hβ₁eq.symm)
  · obtain ⟨β₂, hβ₂mem, hβ₂eq⟩ := intermediate_value_Icc' hmem.2.le hcont1
      ⟨by linarith [hf1], hbelow.le⟩
    have hβ₂m : βmax < β₂ := by
      rcases eq_or_lt_of_le hβ₂mem.1 with rfl | h
      · linarith
      · exact h
    have hβ₂1 : β₂ < 1 := by
      rcases eq_or_lt_of_le hβ₂mem.2 with rfl | h
      · linarith
      · exact h
    refine ⟨β₂, ⟨⟨hβ₂m, hβ₂1⟩, (laplaceEq_iff (by linarith [hmem.1])).mpr hβ₂eq.symm⟩, ?_⟩
    rintro y ⟨hy, hyeq⟩
    have hyf := (laplaceEq_iff (by linarith [hy.1, hmem.1])).mp hyeq
    exact hanti.injOn ⟨hy.1.le, hy.2.le⟩ hβ₂mem (hyf.symm.trans hβ₂eq.symm)

/-! ### 4. First-order reduction for `n²` and `β` (cols. 46–48, Eqs. (2)–(3)) -/

/-- Cols. 46–47, Eqs. (2)–(3): eliminating `n²` from the second and third conditional equations
`π a² v₁ + m₁ - a n² = 0` (with `π a² v₁ + m₁ = a (M + a² N)`) and
`π a² v₂ + m₂ + (1/4) a² n² = 0` (with `v₂ = -β(1-β)/(1+β)` and `m₂ = (1/4) a² M (2 + β²)`)
yields Eq. (2) `n² = M + a² N` and Eq. (3) `M (3 + β²) - 4 π β (1 - β) / (1 + β) + a² N = 0`. -/
theorem eq2_eq3_reduction {M n a β N : ℝ} (ha : a ≠ 0) (hβ : 1 + β ≠ 0)
    (heq2 : a * (M + a ^ 2 * N) - a * n ^ 2 = 0)
    (heq3 : π * a ^ 2 * (-β * (1 - β) / (1 + β)) +
        a ^ 2 * M * ((1 / 4 : ℝ) * (2 + β ^ 2)) + (1 / 4 : ℝ) * a ^ 2 * n ^ 2 = 0) :
    n ^ 2 = M + a ^ 2 * N ∧ laplaceEq M β + a ^ 2 * N = 0 := by
  have hn2 : n ^ 2 = M + a ^ 2 * N := by
    have h : a * (M + a ^ 2 * N - n ^ 2) = 0 := by linarith
    have h0 := (mul_eq_zero.mp h).resolve_left ha
    linarith
  refine ⟨hn2, ?_⟩
  unfold laplaceEq
  have ha2 : a ^ 2 ≠ 0 := pow_ne_zero 2 ha
  have hscaled : a ^ 2 * (-(4 * π * β * (1 - β) / (1 + β)) + M * (2 + β ^ 2) + n ^ 2) = 0 := by
    have : a ^ 2 * (-(4 * π * β * (1 - β) / (1 + β)) + M * (2 + β ^ 2) + n ^ 2) =
        4 * (π * a ^ 2 * (-β * (1 - β) / (1 + β)) +
          a ^ 2 * M * ((1 / 4 : ℝ) * (2 + β ^ 2)) + (1 / 4 : ℝ) * a ^ 2 * n ^ 2) := by
      field_simp [hβ]
    rw [this, heq3, mul_zero]
  have h0 := (mul_eq_zero.mp hscaled).resolve_left ha2
  rw [hn2] at h0
  linarith

/-- Col. 48: exact derivative of Laplace's residual `F(β) = M (3 + β²) - 4 π β (1 - β) / (1 + β)`
is `F'(β) = 2 M β + 4 π - 8 π / (1 + β)²` (correcting the printed denominator
`2 M β₀ - 4 + 8 / (1 + β₀)²` on col. 48, which omits `π` and reverses the signs of the last two
terms). -/
theorem laplaceEq_hasDerivAt (M : ℝ) {β : ℝ} (hβ : 1 + β ≠ 0) :
    HasDerivAt (laplaceEq M) (2 * M * β + 4 * π - 8 * π / (1 + β) ^ 2) β := by
  unfold laplaceEq
  have h1 : HasDerivAt (fun x : ℝ => M * (3 + x ^ 2)) (2 * M * β) β := by
    have hp := (hasDerivAt_const β (3 : ℝ)).fun_add (hasDerivAt_pow 2 β)
    convert hp.const_mul M using 1; ring
  have h2 : HasDerivAt (fun x : ℝ => 4 * π * x * (1 - x) / (1 + x))
      (4 * π * (-1 + 2 / (1 + β) ^ 2)) β := by
    have hnum : HasDerivAt (fun x : ℝ => 4 * π * x * (1 - x)) (4 * π * (1 - 2 * β)) β := by
      have ha : HasDerivAt (fun x : ℝ => 4 * π * x) (4 * π) β := by
        simpa using (hasDerivAt_id β).const_mul (4 * π)
      have hb : HasDerivAt (fun x : ℝ => 1 - x) (-1) β := by
        simpa using (hasDerivAt_const β (1 : ℝ)).fun_sub (hasDerivAt_id β)
      convert ha.fun_mul hb using 1; ring
    have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 β := by
      simpa using (hasDerivAt_const β (1 : ℝ)).fun_add (hasDerivAt_id β)
    have hq := hnum.fun_div hden hβ
    convert hq using 1
    field_simp [hβ]
    ring
  have h := h1.fun_sub h2
  convert h using 1
  field_simp [hβ]
  ring

/-- Col. 48: at any Laplace root `β₀ ∈ (0, 1)` (`laplaceEq M β₀ = 0`), the derivative `F'(β₀)`
equals `-4 π laplaceDerivNum β₀ / ((1 + β₀)² (3 + β₀²))`. Consequently `F'(β₀) < 0` at the smaller
root `β₀ ∈ (0, βmax)` and `F'(β₀) > 0` at the larger root `β₀ ∈ (βmax, 1)`, so the Newton
correction `β = β₀ - a² N₀ / F'(β₀)` is well-defined at both roots. -/
theorem laplaceEq_deriv_ne_zero_at_roots {M β₀ βmax : ℝ} (hβ₀ : β₀ ∈ Ioo 0 1)
    (hmem : βmax ∈ Ioo 0 1) (hzero : laplaceDerivNum βmax = 0)
    (heq : laplaceEq M β₀ = 0) :
    (2 * M * β₀ + 4 * π - 8 * π / (1 + β₀) ^ 2) =
      -4 * π * laplaceDerivNum β₀ / ((1 + β₀) ^ 2 * (3 + β₀ ^ 2)) ∧
    (β₀ < βmax → 2 * M * β₀ + 4 * π - 8 * π / (1 + β₀) ^ 2 < 0) ∧
    (βmax < β₀ → 0 < 2 * M * β₀ + 4 * π - 8 * π / (1 + β₀) ^ 2) := by
  have h1 : 1 + β₀ ≠ 0 := by linarith [hβ₀.1]
  have h3 : 3 + β₀ ^ 2 ≠ 0 := by positivity
  have hM : M = 4 * π * β₀ * (1 - β₀) / ((1 + β₀) * (3 + β₀ ^ 2)) := by
    have h := (laplaceEq_iff h1).mp heq
    unfold laplaceFunc at h
    have hpi : (4 : ℝ) * π ≠ 0 := by positivity
    rw [div_eq_iff hpi] at h
    rw [h]; ring
  have hid : 2 * M * β₀ + 4 * π - 8 * π / (1 + β₀) ^ 2 =
      -4 * π * laplaceDerivNum β₀ / ((1 + β₀) ^ 2 * (3 + β₀ ^ 2)) := by
    rw [hM]; unfold laplaceDerivNum
    field_simp [h1, h3]
    ring
  refine ⟨hid, ?_, ?_⟩
  · intro hlt
    rw [hid]
    have hpos : 0 < laplaceDerivNum β₀ := by
      rw [← hzero]
      exact laplaceDerivNum_strictAntiOn ⟨hβ₀.1.le, hβ₀.2.le⟩ ⟨hmem.1.le, hmem.2.le⟩ hlt
    have hnum : -4 * π * laplaceDerivNum β₀ < 0 := by nlinarith [pi_pos]
    have hden : 0 < (1 + β₀) ^ 2 * (3 + β₀ ^ 2) := by
      have : 0 < 1 + β₀ := by linarith [hβ₀.1]
      positivity
    exact div_neg_of_neg_of_pos hnum hden
  · intro hgt
    rw [hid]
    have hneg : laplaceDerivNum β₀ < 0 := by
      rw [← hzero]
      exact laplaceDerivNum_strictAntiOn ⟨hmem.1.le, hmem.2.le⟩ ⟨hβ₀.1.le, hβ₀.2.le⟩ hgt
    have hnum : 0 < -4 * π * laplaceDerivNum β₀ := by nlinarith [pi_pos]
    have hden : 0 < (1 + β₀) ^ 2 * (3 + β₀ ^ 2) := by
      have : 0 < 1 + β₀ := by linarith [hβ₀.1]
      positivity
    exact div_pos hnum hden

/-! ### 5. Kovalevskaya's non-elliptical perturbation `γ` and egg-shaped asymmetry (cols. 46–48) -/

/-- The common cubic resonance denominator `D(β) = 15 β³ + 11 β² + 9 β - 3` appearing in the
`cos 3t₁` equilibrium condition on the Laplace curve (both for the exact potential (8)–(9) and
for Kovalevskaya's col. 46 `v₃` with `π` restored). -/
def resonanceDenom (β : ℝ) : ℝ :=
  15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3

/-- Exact `O(a)` non-elliptical perturbation coefficient `γ` on the Laplace equilibrium curve
`M = 4 π laplaceFunc β`, derived directly from Gauss's potential integral (8)–(9). -/
def gammaExact (β : ℝ) : ℝ :=
  β * (β - 1) * (β + 1) * (15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9) /
    (8 * resonanceDenom β)

/-- Non-elliptical perturbation coefficient `γ` on the Laplace curve obtained from Kovalevskaya's
printed `v₃` on col. 46 with the omitted factor `π` restored in the `γ`-term of col. 47 Eq. (1). -/
def gammaKovPi (β : ℝ) : ℝ :=
  β * (β - 1) * (β + 1) * (6 * β ^ 3 + 8 * β ^ 2 - 3 * β + 3) /
    (4 * resonanceDenom β)

private lemma linear_eq_zero_iff {c₀ c₁ x : ℝ} (hc₁ : c₁ ≠ 0) :
    c₀ + c₁ * x = 0 ↔ x = -c₀ / c₁ := by
  constructor
  · intro h
    rw [eq_div_iff hc₁]
    linarith
  · intro h
    rw [h, mul_div_cancel₀ _ hc₁]
    ring

/-- Cols. 46–47, Eq. (1) (exact Gauss potential): on the Laplace equilibrium curve
`laplaceEq M β = 0` with `resonanceDenom β ≠ 0`, the fourth equilibrium condition
`π v₃^{exact} + m₃/a³ = 0` uniquely determines `γ = gammaExact β`. -/
theorem eq4_exact_solve_gamma {M β γ : ℝ} (hβ : 1 + β ≠ 0)
    (hres : resonanceDenom β ≠ 0) (hlap : laplaceEq M β = 0) :
    M * ((2 + 3 * β ^ 2) / 8) - π * β * (1 - β) * (1 + 3 * β) / (12 * (1 + β) ^ 2) +
      ((1 / 2 : ℝ) * M * β +
        π * (-2 + 6 * β + 6 * β ^ 2 + 6 * β ^ 3) / (3 * (1 + β) ^ 3)) * γ = 0 ↔
    γ = gammaExact β := by
  have h3 : 3 + β ^ 2 ≠ 0 := by positivity
  have hM : M = 4 * π * β * (1 - β) / ((1 + β) * (3 + β ^ 2)) := by
    have h := (laplaceEq_iff hβ).mp hlap
    unfold laplaceFunc at h
    have hpi : (4 : ℝ) * π ≠ 0 := by positivity
    rw [div_eq_iff hpi] at h
    rw [h]; ring
  rw [hM]
  unfold gammaExact resonanceDenom at *
  have hpi : π ≠ 0 := pi_pos.ne'
  have hcoeff : (1 / 2 : ℝ) * (4 * π * β * (1 - β) / ((1 + β) * (3 + β ^ 2))) * β +
      π * (-2 + 6 * β + 6 * β ^ 2 + 6 * β ^ 3) / (3 * (1 + β) ^ 3) =
      2 * π * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3) / (3 * (1 + β) ^ 3 * (3 + β ^ 2)) := by
    field_simp [hβ, h3]; ring
  have hconst : 4 * π * β * (1 - β) / ((1 + β) * (3 + β ^ 2)) * ((2 + 3 * β ^ 2) / 8) -
      π * β * (1 - β) * (1 + 3 * β) / (12 * (1 + β) ^ 2) =
      -π * β * (β - 1) * (15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9) /
        (12 * (1 + β) ^ 2 * (3 + β ^ 2)) := by
    field_simp [hβ, h3]; ring
  rw [hcoeff, hconst]
  have hA_ne : 2 * π * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3) /
      (3 * (1 + β) ^ 3 * (3 + β ^ 2)) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hres
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)) h3
  rw [linear_eq_zero_iff hA_ne]
  have hval :
      -(-π * β * (β - 1) * (15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9) /
          (12 * (1 + β) ^ 2 * (3 + β ^ 2))) /
        (2 * π * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3) / (3 * (1 + β) ^ 3 * (3 + β ^ 2))) =
      β * (β - 1) * (β + 1) * (15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9) /
        (8 * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3)) := by
    field_simp [hβ, h3, hpi, hres]
    ring
  rw [hval]

/-- Cols. 46–47, Eq. (1) (Kovalevskaya's printed `v₃` with the omitted `π` restored): on the
Laplace equilibrium curve `laplaceEq M β = 0` with `resonanceDenom β ≠ 0`, the fourth equilibrium
condition uniquely determines `γ = gammaKovPi β`. -/
theorem eq4_kov_pi_solve_gamma {M β γ : ℝ} (hβ : 1 + β ≠ 0)
    (hres : resonanceDenom β ≠ 0) (hlap : laplaceEq M β = 0) :
    M * ((2 + 3 * β ^ 2) / 8) - π * β * (1 - β) * (1 + 3 * β) / (6 * (1 + β) ^ 2) +
      ((1 / 2 : ℝ) * M * β +
        π * (-2 + 6 * β + 6 * β ^ 2 + 6 * β ^ 3) / (3 * (1 + β) ^ 3)) * γ = 0 ↔
    γ = gammaKovPi β := by
  have h3 : 3 + β ^ 2 ≠ 0 := by positivity
  have hM : M = 4 * π * β * (1 - β) / ((1 + β) * (3 + β ^ 2)) := by
    have h := (laplaceEq_iff hβ).mp hlap
    unfold laplaceFunc at h
    have hpi : (4 : ℝ) * π ≠ 0 := by positivity
    rw [div_eq_iff hpi] at h
    rw [h]; ring
  rw [hM]
  unfold gammaKovPi resonanceDenom at *
  have hpi : π ≠ 0 := pi_pos.ne'
  have hcoeff : (1 / 2 : ℝ) * (4 * π * β * (1 - β) / ((1 + β) * (3 + β ^ 2))) * β +
      π * (-2 + 6 * β + 6 * β ^ 2 + 6 * β ^ 3) / (3 * (1 + β) ^ 3) =
      2 * π * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3) / (3 * (1 + β) ^ 3 * (3 + β ^ 2)) := by
    field_simp [hβ, h3]; ring
  have hconst : 4 * π * β * (1 - β) / ((1 + β) * (3 + β ^ 2)) * ((2 + 3 * β ^ 2) / 8) -
      π * β * (1 - β) * (1 + 3 * β) / (6 * (1 + β) ^ 2) =
      -π * β * (β - 1) * (6 * β ^ 3 + 8 * β ^ 2 - 3 * β + 3) /
        (6 * (1 + β) ^ 2 * (3 + β ^ 2)) := by
    field_simp [hβ, h3]; ring
  rw [hcoeff, hconst]
  have hA_ne : 2 * π * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3) /
      (3 * (1 + β) ^ 3 * (3 + β ^ 2)) ≠ 0 := by
    apply div_ne_zero
    · exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) hres
    · exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 3 hβ)) h3
  rw [linear_eq_zero_iff hA_ne]
  have hval :
      -(-π * β * (β - 1) * (6 * β ^ 3 + 8 * β ^ 2 - 3 * β + 3) /
          (6 * (1 + β) ^ 2 * (3 + β ^ 2))) /
        (2 * π * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3) / (3 * (1 + β) ^ 3 * (3 + β ^ 2))) =
      β * (β - 1) * (β + 1) * (6 * β ^ 3 + 8 * β ^ 2 - 3 * β + 3) /
        (4 * (15 * β ^ 3 + 11 * β ^ 2 + 9 * β - 3)) := by
    field_simp [hβ, h3, hpi, hres]
    ring
  rw [hval]

private lemma resonanceDenom_strictMonoOn :
    StrictMonoOn resonanceDenom (Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact Continuous.continuousOn (by unfold resonanceDenom; fun_prop)
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt resonanceDenom (45 * x ^ 2 + 22 * x + 9) x := by
      unfold resonanceDenom
      have h3 := (hasDerivAt_pow 3 x).const_mul 15
      have h2 := (hasDerivAt_pow 2 x).const_mul 11
      have h1 : HasDerivAt (fun y : ℝ => 9 * y) 9 x := by
        simpa using (hasDerivAt_id x).const_mul 9
      convert ((h3.fun_add h2).fun_add h1).sub_const 3 using 1; ring
    rw [hd.deriv]
    nlinarith [hx.1]

/-- Cols. 47–48: the common resonance denominator `15 β³ + 11 β² + 9 β - 3` has a unique root
`β_* ∈ (0, 1)`, strictly localized in `(0.2399, 0.2400)` (hence strictly below `β_max ≈ 0.3855`). -/
theorem exists_unique_resonance :
    ∃! βstar : ℝ, βstar ∈ Ioo 0 1 ∧
      resonanceDenom βstar = 0 ∧
      2399 / 10000 < βstar ∧ βstar < 24 / 100 := by
  have hcont : ContinuousOn resonanceDenom (Icc (2399 / 10000) (24 / 100)) :=
    Continuous.continuousOn (by unfold resonanceDenom; fun_prop)
  have hlo : resonanceDenom (2399 / 10000) < 0 := by unfold resonanceDenom; norm_num
  have hhi : 0 < resonanceDenom (24 / 100) := by unfold resonanceDenom; norm_num
  obtain ⟨βstar, hmem, hzero⟩ :=
    intermediate_value_Icc (by norm_num : (2399 / 10000 : ℝ) ≤ 24 / 100) hcont ⟨hlo.le, hhi.le⟩
  have h1 : 2399 / 10000 < βstar := by
    rcases eq_or_lt_of_le hmem.1 with rfl | h
    · linarith
    · exact h
  have h2 : βstar < 24 / 100 := by
    rcases eq_or_lt_of_le hmem.2 with rfl | h
    · linarith
    · exact h
  refine ⟨βstar, ⟨⟨by linarith, by linarith⟩, hzero, h1, h2⟩, ?_⟩
  rintro y ⟨hy, hyz, -, -⟩
  exact resonanceDenom_strictMonoOn.injOn ⟨hy.1.le, hy.2.le⟩ ⟨by linarith, by linarith⟩
    (hyz.trans hzero.symm)

/-- Cols. 47–48: strict non-ellipticity and exact sign of `gammaExact β` across the two Laplace
regimes separated by the resonance `β_*`:
- for `β ∈ (0, β_*)` (the smaller Laplace root at sufficiently small `M`), `gammaExact β > 0`;
- for `β ∈ (β_*, 1)` (the larger Laplace root, and both roots near `β_max`), `gammaExact β < 0`. -/
theorem gammaExact_sign {β βstar : ℝ} (hβstar : βstar ∈ Ioo 0 1)
    (hres : resonanceDenom βstar = 0) :
    (β ∈ Ioo 0 βstar → 0 < gammaExact β) ∧
    (β ∈ Ioo βstar 1 → gammaExact β < 0) := by
  constructor
  · intro hβ
    unfold gammaExact
    have hD : resonanceDenom β < 0 := by
      rw [← hres]
      exact resonanceDenom_strictMonoOn ⟨hβ.1.le, le_trans hβ.2.le hβstar.2.le⟩
        ⟨hβstar.1.le, hβstar.2.le⟩ hβ.2
    have hβ0 : 0 < β := hβ.1
    have hβ1 : β < 1 := lt_trans hβ.2 hβstar.2
    have hpoly : 0 < 15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9 := by positivity
    have hnum : β * (β - 1) * (β + 1) * (15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9) < 0 := by
      have h1 : β * (β - 1) < 0 := mul_neg_of_pos_of_neg hβ0 (by linarith)
      have h2 : β * (β - 1) * (β + 1) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
      exact mul_neg_of_neg_of_pos h2 hpoly
    exact div_pos_of_neg_of_neg hnum (by linarith)
  · intro hβ
    unfold gammaExact
    have hD : 0 < resonanceDenom β := by
      rw [← hres]
      exact resonanceDenom_strictMonoOn ⟨hβstar.1.le, hβstar.2.le⟩
        ⟨le_trans hβstar.1.le hβ.1.le, hβ.2.le⟩ hβ.1
    have hβ0 : 0 < β := lt_trans hβstar.1 hβ.1
    have hpoly : 0 < 15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9 := by positivity
    have hnum : β * (β - 1) * (β + 1) * (15 * β ^ 3 + 17 * β ^ 2 + 3 * β + 9) < 0 := by
      have h1 : β * (β - 1) < 0 := mul_neg_of_pos_of_neg hβ0 (by linarith [hβ.2])
      have h2 : β * (β - 1) * (β + 1) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
      exact mul_neg_of_neg_of_pos h2 hpoly
    exact div_neg_of_neg_of_pos hnum (by linarith)

/-- Cols. 47–48: Kovalevskaya's `gammaKovPi β` (from col. 46 `v₃` with `π` restored) has the
exact same non-vanishing and sign-flip behavior: `gammaKovPi β > 0` on `(0, β_*)` and
`gammaKovPi β < 0` on `(β_*, 1)`. -/
theorem gammaKovPi_sign {β βstar : ℝ} (hβstar : βstar ∈ Ioo 0 1)
    (hres : resonanceDenom βstar = 0) :
    (β ∈ Ioo 0 βstar → 0 < gammaKovPi β) ∧
    (β ∈ Ioo βstar 1 → gammaKovPi β < 0) := by
  have hpoly_pos : ∀ x : ℝ, 0 < x → 0 < 6 * x ^ 3 + 8 * x ^ 2 - 3 * x + 3 := by
    intro x hx
    have h1 : 6 * x ^ 3 + 8 * x ^ 2 - 3 * x + 3 =
        6 * x ^ 3 + 8 * (x - 3 / 16) ^ 2 + 87 / 32 := by ring
    rw [h1]
    have : 0 ≤ 6 * x ^ 3 := by positivity
    have : 0 ≤ 8 * (x - 3 / 16) ^ 2 := by positivity
    linarith
  constructor
  · intro hβ
    unfold gammaKovPi
    have hD : resonanceDenom β < 0 := by
      rw [← hres]
      exact resonanceDenom_strictMonoOn ⟨hβ.1.le, le_trans hβ.2.le hβstar.2.le⟩
        ⟨hβstar.1.le, hβstar.2.le⟩ hβ.2
    have hβ1 : β < 1 := lt_trans hβ.2 hβstar.2
    have hnum : β * (β - 1) * (β + 1) * (6 * β ^ 3 + 8 * β ^ 2 - 3 * β + 3) < 0 := by
      have h1 : β * (β - 1) < 0 := mul_neg_of_pos_of_neg hβ.1 (by linarith)
      have h2 : β * (β - 1) * (β + 1) < 0 := mul_neg_of_neg_of_pos h1 (by linarith [hβ.1])
      exact mul_neg_of_neg_of_pos h2 (hpoly_pos β hβ.1)
    exact div_pos_of_neg_of_neg hnum (by linarith)
  · intro hβ
    unfold gammaKovPi
    have hD : 0 < resonanceDenom β := by
      rw [← hres]
      exact resonanceDenom_strictMonoOn ⟨hβstar.1.le, hβstar.2.le⟩
        ⟨le_trans hβstar.1.le hβ.1.le, hβ.2.le⟩ hβ.1
    have hβ0 : 0 < β := lt_trans hβstar.1 hβ.1
    have hnum : β * (β - 1) * (β + 1) * (6 * β ^ 3 + 8 * β ^ 2 - 3 * β + 3) < 0 := by
      have h1 : β * (β - 1) < 0 := mul_neg_of_pos_of_neg hβ0 (by linarith [hβ.2])
      have h2 : β * (β - 1) * (β + 1) < 0 := mul_neg_of_neg_of_pos h1 (by linarith)
      exact mul_neg_of_neg_of_pos h2 (hpoly_pos β hβ0)
    exact div_neg_of_neg_of_pos hnum (by linarith)

/-! ### 6. Cross-section geometry and vertex curvature asymmetry (cols. 39, 48) -/

/-- Radial coordinate `ρ(t) = 1 - a cos t` of the cross-section curve `L` in Eq. (2), col. 39. -/
def crossRho (a t : ℝ) : ℝ := 1 - a * cos t

/-- Vertical coordinate `z(t) = a (β sin t + a γ sin 2t)` of the `μ = 1` cross-section curve `L`
(Eq. (2), col. 39 with `β₁ = a γ`, col. 45). -/
def crossZ (a β γ t : ℝ) : ℝ := a * (β * sin t + a * γ * sin (2 * t))

/-- Planar curvature `κ(t) = |ρ'(t) z''(t) - z'(t) ρ''(t)| / (ρ'(t)² + z'(t)²)^(3/2)` of a
parametric curve `(ρ(t), z(t))`. -/
def planarCurvature (ρ z : ℝ → ℝ) (t : ℝ) : ℝ :=
  |deriv ρ t * deriv (deriv z) t - deriv z t * deriv (deriv ρ) t| /
    ((deriv ρ t ^ 2 + deriv z t ^ 2) ^ (3 / 2 : ℝ))

/-- Col. 39, Eq. (2): the cross-section curve `L` is symmetric across the equatorial plane
`z = 0` under `t ↦ -t`. -/
theorem crossSection_symmetry (a β γ t : ℝ) :
    crossRho a (-t) = crossRho a t ∧ crossZ a β γ (-t) = -crossZ a β γ t := by
  unfold crossRho crossZ
  rw [cos_neg, mul_neg, sin_neg, sin_neg]
  constructor <;> ring

/-- Col. 39, Eq. (2): for `a > 0`, `t = 0` is the point of the cross-section nearest to the
axis of rotation (`ρ(0) = 1 - a`) and `t = π` is the opposite farthest point (`ρ(π) = 1 + a`). -/
theorem crossSection_radial_bounds {a : ℝ} (ha : 0 < a) (t : ℝ) :
    crossRho a 0 ≤ crossRho a t ∧ crossRho a t ≤ crossRho a π := by
  unfold crossRho
  rw [cos_zero, cos_pi]
  have h1 := cos_le_one t
  have h2 := neg_one_le_cos t
  constructor <;> nlinarith

private lemma deriv_crossRho (a : ℝ) :
    deriv (crossRho a) = fun t => a * sin t := by
  ext t
  have h : HasDerivAt (crossRho a) (a * sin t) t := by
    unfold crossRho
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_cos t).const_mul a)
    convert h1 using 1; ring
  exact h.deriv

private lemma deriv2_crossRho (a : ℝ) :
    deriv (deriv (crossRho a)) = fun t => a * cos t := by
  rw [deriv_crossRho]
  ext t
  exact ((hasDerivAt_sin t).const_mul a).deriv

private lemma deriv_crossZ (a β γ : ℝ) :
    deriv (crossZ a β γ) = fun t => a * (β * cos t + 2 * a * γ * cos (2 * t)) := by
  ext t
  have h : HasDerivAt (crossZ a β γ) (a * (β * cos t + 2 * a * γ * cos (2 * t))) t := by
    unfold crossZ
    have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hs2 : HasDerivAt (fun x : ℝ => sin (2 * x)) (cos (2 * t) * 2) t :=
      (hasDerivAt_sin (2 * t)).comp t h2t
    have hsum := ((hasDerivAt_sin t).const_mul β).add (hs2.const_mul (a * γ))
    have hall := hsum.const_mul a
    convert hall using 1; ring
  exact h.deriv

private lemma deriv2_crossZ (a β γ : ℝ) :
    deriv (deriv (crossZ a β γ)) = fun t => a * (-β * sin t - 4 * a * γ * sin (2 * t)) := by
  rw [deriv_crossZ]
  ext t
  have h : HasDerivAt (fun x => a * (β * cos x + 2 * a * γ * cos (2 * x)))
      (a * (-β * sin t - 4 * a * γ * sin (2 * t))) t := by
    have h2t : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id t).const_mul 2
    have hc2 : HasDerivAt (fun x : ℝ => cos (2 * x)) (-sin (2 * t) * 2) t :=
      (hasDerivAt_cos (2 * t)).comp t h2t
    have hsum := ((hasDerivAt_cos t).const_mul β).add (hc2.const_mul (2 * a * γ))
    have hall := hsum.const_mul a
    convert hall using 1; ring
  exact h.deriv

/-- Col. 48: exact curvature of the `μ = 1` cross-section at the inner equatorial vertex `t = 0`
(nearest to Saturn): `κ(0) = 1 / (a (β + 2 a γ)²)`. -/
theorem crossSection_curvature_inner {a β γ : ℝ} (ha : 0 < a) (hpos : 0 < β + 2 * a * γ) :
    planarCurvature (crossRho a) (crossZ a β γ) 0 = 1 / (a * (β + 2 * a * γ) ^ 2) := by
  unfold planarCurvature
  rw [deriv2_crossRho, deriv2_crossZ, deriv_crossRho, deriv_crossZ]
  simp only [sin_zero, cos_zero, mul_zero, mul_one, zero_mul, zero_sub, abs_neg]
  have hz : 0 < a * (β + 2 * a * γ) := by positivity
  rw [show (0 : ℝ) ^ 2 + (a * (β + 2 * a * γ)) ^ 2 = (a * (β + 2 * a * γ)) ^ 2 by ring]
  rw [show (a * (β + 2 * a * γ)) ^ 2 = (a * (β + 2 * a * γ)) ^ (2 : ℝ) by norm_cast]
  rw [← rpow_mul hz.le, show (2 : ℝ) * (3 / 2 : ℝ) = (3 : ℝ) by norm_num]
  rw [rpow_ofNat, abs_of_pos (by positivity : 0 < a * (β + 2 * a * γ) * a)]
  field_simp [ha.ne', hpos.ne']

/-- Col. 48: exact curvature of the `μ = 1` cross-section at the outer equatorial vertex `t = π`
(farthest from Saturn): `κ(π) = 1 / (a (β - 2 a γ)²)`. -/
theorem crossSection_curvature_outer {a β γ : ℝ} (ha : 0 < a) (hpos : 0 < β - 2 * a * γ) :
    planarCurvature (crossRho a) (crossZ a β γ) π = 1 / (a * (β - 2 * a * γ) ^ 2) := by
  unfold planarCurvature
  rw [deriv2_crossRho, deriv2_crossZ, deriv_crossRho, deriv_crossZ]
  simp only [sin_pi, cos_pi, sin_two_mul, cos_two_mul]
  have hz : 0 < a * (β - 2 * a * γ) := by positivity
  rw [show a * 0 * (a * (-β * 0 - 4 * a * γ * (2 * 0 * -1))) -
      a * (β * -1 + 2 * a * γ * (2 * (-1) ^ 2 - 1)) * (a * -1) =
      -(a * (β - 2 * a * γ) * a) by ring]
  rw [show (a * 0) ^ 2 + (a * (β * -1 + 2 * a * γ * (2 * (-1) ^ 2 - 1))) ^ 2 =
      (a * (β - 2 * a * γ)) ^ 2 by ring]
  rw [show (a * (β - 2 * a * γ)) ^ 2 = (a * (β - 2 * a * γ)) ^ (2 : ℝ) by norm_cast]
  rw [← rpow_mul hz.le, show (2 : ℝ) * (3 / 2 : ℝ) = (3 : ℝ) by norm_num]
  rw [rpow_ofNat, abs_neg, abs_of_pos (by positivity : 0 < a * (β - 2 * a * γ) * a)]
  field_simp [ha.ne', hpos.ne']

/-- Col. 48 (egg-shaped asymmetry): for `a > 0` and `2 a |γ| < β`, the inner and outer vertex
curvatures are equal if and only if `γ = 0`; moreover `κ(0) < κ(π) ↔ γ > 0` and
`κ(0) > κ(π) ↔ γ < 0`. Combining this with `gammaExact_sign` / `gammaKovPi_sign` shows that for
sufficiently small `M`, the smaller Laplace root (`β₀ < β_*`, `γ > 0`) has *smaller* curvature
(larger radius of curvature) at the inner vertex `t = 0` than at `t = π`, while the larger
Laplace root (`β₀ > β_*`, `γ < 0`) has *greater* curvature at `t = 0` — the reverse of the verbal
statement in the final paragraph of col. 48. -/
theorem curvature_asymmetry_iff {a β γ : ℝ} (ha : 0 < a)
    (h1 : 0 < β + 2 * a * γ) (h2 : 0 < β - 2 * a * γ) :
    (planarCurvature (crossRho a) (crossZ a β γ) 0 =
        planarCurvature (crossRho a) (crossZ a β γ) π ↔ γ = 0) ∧
    (planarCurvature (crossRho a) (crossZ a β γ) 0 <
        planarCurvature (crossRho a) (crossZ a β γ) π ↔ 0 < γ) ∧
    (planarCurvature (crossRho a) (crossZ a β γ) π <
        planarCurvature (crossRho a) (crossZ a β γ) 0 ↔ γ < 0) := by
  rw [crossSection_curvature_inner ha h1, crossSection_curvature_outer ha h2]
  have hd1 : 0 < a * (β + 2 * a * γ) ^ 2 := by positivity
  have hd2 : 0 < a * (β - 2 * a * γ) ^ 2 := by positivity
  have hβ : 0 < β := by linarith
  have hcoef : 0 < 8 * a ^ 2 * β := by positivity
  have hdiff : a * (β + 2 * a * γ) ^ 2 - a * (β - 2 * a * γ) ^ 2 = 8 * a ^ 2 * β * γ := by ring
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro h
      have heq : a * (β - 2 * a * γ) ^ 2 = a * (β + 2 * a * γ) ^ 2 := by
        have := (div_eq_div_iff hd1.ne' hd2.ne').mp h; linarith
      have h0 : 8 * a ^ 2 * β * γ = 0 := by linarith
      exact (mul_eq_zero.mp h0).resolve_left hcoef.ne'
    · intro h; subst h; ring
  · rw [div_lt_div_iff₀ hd1 hd2]
    constructor
    · intro h
      have hpos : 0 < 8 * a ^ 2 * β * γ := by linarith
      exact (mul_pos_iff_of_pos_left hcoef).mp hpos
    · intro h
      have hpos : 0 < 8 * a ^ 2 * β * γ := mul_pos hcoef h
      linarith
  · rw [div_lt_div_iff₀ hd2 hd1]
    constructor
    · intro h
      have hneg : 8 * a ^ 2 * β * γ < 0 := by linarith
      by_contra hge
      push Not at hge
      linarith [mul_nonneg hcoef.le hge]
    · intro h
      have hneg : 8 * a ^ 2 * β * γ < 0 := mul_neg_of_pos_of_neg hcoef h
      linarith

end

end SovietLean.Kovalevskaya1885
