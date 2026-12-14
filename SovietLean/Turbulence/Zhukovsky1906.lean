module

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# Zhukovsky (1906), *On attached vortices* («О присоединенных вихрях»)

Entry: `entries/turbulence/1906-zhukovsky-attached-vortices/`.

Source: N. E. Zhukovsky, «О присоединенных вихрях» (*Trudy Otdeleniya fizicheskikh nauk
Imperatorskogo Obshchestva lyubitelei estestvoznaniya* 13 (1906), no. 2, 12–25; presented to
the Moscow Mathematical Society on 15 November 1905; read from *Polnoe sobranie sochinenii*,
Vol. 5, ONTI, Moscow–Leningrad, 1937, pp. 48–71).

## Overview of the paper and formalization

In this founding memoir of modern aerodynamic lift theory, Zhukovsky introduces the concept of
*attached vortices* (присоединённые вихри) enclosed within closed streamlines that act as solid
cylindrical bodies in a steady 2D incompressible irrotational flow.

### Sign and coordinate conventions
In Zhukovsky's figures (Figs. 1–3, 6), the $Ox$ axis points right and the $Oy$ axis points
downward. With velocity potential
$$f = ux + vy + \frac{1}{\pi}\sum_n k_n \arctan\frac{y-y_n}{x-x_n}$$
(Eq. (9)), each vortex of strength $k_n$ has circulation $\Gamma_n = 2k_n$ (in the positive-$\theta$
direction, clockwise in Fig. 1 / counterclockwise in standard complex coordinates $z = x + iy$),
and the complex velocity is
$$w'(z) = \frac{\partial f}{\partial x} - i\frac{\partial f}{\partial y}
  = (u - iv) - \frac{i}{\pi}\sum_{n} \frac{k_n}{z - z_n}.$$
The Blasius complex force and moment integrals on any enclosing circle $|z| = R$ are
$$P_x - i P_y = \frac{i\rho}{2}\oint_{|z|=R} (w'(z))^2\,dz,$$
$$L = \operatorname{Re}\!\left(-\frac{\rho}{2}\oint_{|z|=R} z (w'(z))^2\,dz\right)
    = -\rho R \int_0^{2\pi} f_R f_\theta\,d\theta.$$
Evaluating these yields Zhukovsky's exact formulas (Eqs. (10) and (13)):
$$P_x = 2\rho v \sum_n k_n, \qquad P_y = -2\rho u \sum_n k_n, \qquad
  L = -2\rho \sum_n k_n (x_n u + y_n v).$$
For a single body with total circulation $\Gamma = 2\sum_n k_n$ in horizontal flow $(u, 0)$, the
drag is $P_x = 0$ and the lift is $P_y = -\rho u \Gamma$ (or $+2\rho\pi y_1 u^2$ in § 5 where
$k = -\pi u y_1 < 0$).

## What this file proves

| Paper | Lean | Status |
|---|---|---|
| General Laurent circulation $\oint w'\,dz = \Gamma$ | `circulation_laurent` | proved |
| § 2 — D'Alembert's paradox ($\Gamma = 0$) | `dalembert_paradox_laurent` | proved |
| § 3 — Kutta–Zhukovsky force (Laurent) | `blasius_force_laurent` | proved |
| § 3 — Asymptotic Blasius–Zhukovsky force | `blasius_force_tendsto` | proved |
| § 3 — Force orthogonality and magnitude | `lift_orthogonal_and_norm` | proved |
| § 3, Eq. (9) — Circulation of $N$ vortices | `circulation_vortices` | proved |
| § 3, Eq. (10) — Force on $N$ vortices | `zhukovsky_force_vortices` | proved |
| § 3, Eq. (11) — Polar moment integral | `blasiusMoment_eq_polar_integral` | proved |
| § 3, Eq. (13) — Moment on $N$ vortices | `zhukovsky_moment_vortices` | proved |
| § 4, Eq. (17) — Center of vorticity velocity | `vortex_center_velocity` | proved |
| § 4, p. 56 — Moment-velocity identity | `vortex_moment_sum_eq` | proved |
| § 4, Eq. (18) — Moment of inertia invariant | `vortex_moment_of_inertia_conserved` | proved |
| Cylinder direct Bernoulli pressure force | `cylinder_pressure_force` | proved |
| Cylinder stagnation condition | `cylinder_stagnation_iff` | proved |
| § 5, Eqs. (21)–(22), (24) — Teardrop lift | `teardrop_stagnation_condition` | proved |
| § 5, Eqs. (25)–(27) — Direct loop integral | `teardrop_loop_direct_integral` | proved |
| § 5, p. 60 — Teardrop loop height bound | `teardrop_loop_height_bound` | proved |
| § 5, Eqs. (28)–(30) — Falling plate circle | `falling_plate_circular_trajectory` | proved |
| § 6, Eqs. (35)–(36) — Plate velocity reduction | `plate_twin_vortex_reduction` | proved |
| § 6, p. 66 — Velocity at plate edge $A$ | `plate_edge_velocity` | proved |
| § 6, Eqs. (35), (39)–(40) — Flat plate drag | `plate_drag_formula` | proved |

The circle-integral computations build on Mathlib's `circleIntegral` library (by Yury Kudryashov
and contributors), and the teardrop integral uses `intervalIntegral.integral_comp_mul_deriv` and
`integral_sqrt_one_sub_sq`.
-/

@[expose] public section

open Complex Real MeasureTheory Filter Finset Metric
open scoped Real

namespace SovietLean.Zhukovsky1906

/-! ### Core definitions -/

/-- The complex velocity `w'(z) = (u - v*I) - (I / π) * ∑ n, k n / (z - z₀ n)` of Zhukovsky's
2D flow with freestream `(u, v)` and `N` attached vortices of strengths `k n` at `z₀ n`
(§ 3, Eq. (9)). -/
noncomputable def complexVelVortices {N : ℕ} (u v : ℝ) (k : Fin N → ℝ) (z₀ : Fin N → ℂ)
    (z : ℂ) : ℂ :=
  ((u : ℂ) - (v : ℂ) * I) - (I / (π : ℂ)) * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)

/-- A finite Laurent expansion of a 2D complex velocity about the origin:
`V + c₁ / z + ∑ m, c m / z^(m + 2)`. -/
noncomputable def laurentVel {N : ℕ} (V c₁ : ℂ) (c : Fin N → ℂ) (z : ℂ) : ℂ :=
  V + c₁ / z + ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))

/-- Complex velocity of steady 2D flow past a circular cylinder of radius `a` with freestream `u`
and circulation `Γ` (where `Γ = 2k` in Zhukovsky's notation):
`w'(z) = u (1 - a²/z²) - i Γ / (2π z)`. -/
noncomputable def cylComplexVel (u a Γ : ℝ) (z : ℂ) : ℂ :=
  (u : ℂ) * (1 - (a : ℂ) ^ 2 / z ^ 2) - I * (Γ : ℂ) / (2 * (π : ℂ) * z)

/-- The Blasius complex hydrodynamic force integral `(i ρ / 2) ∮_{|z|=R} (w'(z))² dz`,
representing `P_x - i P_y`. -/
noncomputable def blasiusForce (ρ R : ℝ) (w' : ℂ → ℂ) : ℂ :=
  (I * (ρ : ℂ) / 2) * (∮ z in C(0, R), (w' z) ^ 2)

/-- The Blasius–Zhukovsky hydrodynamic moment integral `Re (-(ρ / 2) ∮_{|z|=R} z (w'(z))² dz)`,
which equals `-ρ R ∫₀^{2π} f_R f_θ dθ` (§ 3, Eq. (11)). -/
noncomputable def blasiusMoment (ρ R : ℝ) (w' : ℂ → ℂ) : ℝ :=
  (-(ρ : ℂ) / 2 * (∮ z in C(0, R), z * (w' z) ^ 2)).re

/-- The `x`-component `u_n` of the velocity of the `n`-th vortex center induced by the freestream
`(u, v)` and all other vortices `m ≠ n` (§ 4). -/
noncomputable def vortexVelX {N : ℕ} (u : ℝ) (k x y : Fin N → ℝ) (n : Fin N) : ℝ :=
  u - (1 / π) * ∑ m ∈ Finset.univ.erase n,
    k m * (y n - y m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)

/-- The `y`-component `v_n` of the velocity of the `n`-th vortex center induced by the freestream
`(u, v)` and all other vortices `m ≠ n` (§ 4). -/
noncomputable def vortexVelY {N : ℕ} (v : ℝ) (k x y : Fin N → ℝ) (n : Fin N) : ℝ :=
  v + (1 / π) * ∑ m ∈ Finset.univ.erase n,
    k m * (x n - x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)

/-! ### Helper lemmas for circle integrals -/

private lemma circleIntegrable_const_mul (a : ℂ) {f : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) : CircleIntegrable (fun z ↦ a * f z) c R :=
  hf.const_smul (a := a)

private lemma circleIntegrable_add' {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (fun z ↦ f z + g z) c R :=
  hf.add hg

private lemma circleIntegrable_sub' {f g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hg : CircleIntegrable g c R) :
    CircleIntegrable (fun z ↦ f z - g z) c R :=
  hf.sub hg

private lemma circleIntegrable_zpow_of_pos (R : ℝ) (hR : 0 < R) (n : ℤ) :
    CircleIntegrable (fun z : ℂ ↦ z ^ n) 0 R := by
  have h := circleIntegrable_sub_zpow_iff (c := (0 : ℂ)) (w := (0 : ℂ)) (R := R) (n := n)
  simpa using h.mpr (Or.inr (Or.inr (by simp [abs_of_pos hR, hR.ne])))

private lemma circleIntegral_zpow_eq_zero (R : ℝ) (n : ℤ) (hn : n ≠ -1) :
    (∮ z in C(0, R), z ^ n) = 0 := by
  simpa using circleIntegral.integral_sub_zpow_of_ne hn (0 : ℂ) (0 : ℂ) R

private lemma circleIntegral_inv_zero (R : ℝ) (hR : 0 < R) :
    (∮ z in C(0, R), z⁻¹) = 2 * π * I := by
  have := circleIntegral.integral_sub_center_inv (0 : ℂ) hR.ne'
  simpa using this

private lemma circleIntegrable_sub_inv_of_norm_lt {R : ℝ} {w : ℂ} (hw : ‖w‖ < R) :
    CircleIntegrable (fun z : ℂ ↦ (z - w)⁻¹) 0 R := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg w) hw
  refine circleIntegrable_sub_inv_iff.mpr (Or.inr ?_)
  simp only [Metric.mem_sphere, dist_zero_right, abs_of_pos hR]
  exact hw.ne

private lemma circleIntegral_sub_inv_of_norm_lt {R : ℝ} {w : ℂ} (hw : ‖w‖ < R) :
    (∮ z in C(0, R), (z - w)⁻¹) = 2 * π * I := by
  refine circleIntegral.integral_sub_inv_of_mem_ball ?_
  simpa [Metric.mem_ball, dist_zero_right] using hw

private lemma circleIntegral_inv_mul_inv_of_norm_lt {R : ℝ} {w₁ w₂ : ℂ}
    (h₁ : ‖w₁‖ < R) (h₂ : ‖w₂‖ < R) :
    (∮ z in C(0, R), (z - w₁)⁻¹ * (z - w₂)⁻¹) = 0 := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg w₁) h₁
  by_cases heq : w₁ = w₂
  · subst heq
    have hfun : (fun z : ℂ ↦ (z - w₁)⁻¹ * (z - w₁)⁻¹) = fun z ↦ (z - w₁) ^ (-2 : ℤ) := by
      funext z; simp [zpow_neg, pow_two]
    rw [hfun]
    exact circleIntegral.integral_sub_zpow_of_ne (by decide) 0 w₁ R
  · have hne : w₁ - w₂ ≠ 0 := sub_ne_zero.mpr heq
    have hcongr : Set.EqOn (fun z : ℂ ↦ (z - w₁)⁻¹ * (z - w₂)⁻¹)
        (fun z : ℂ ↦ (w₁ - w₂)⁻¹ * ((z - w₁)⁻¹ - (z - w₂)⁻¹)) (sphere 0 R) := by
      intro z hz
      have hz1 : z - w₁ ≠ 0 := by
        intro h0
        have : z = w₁ := sub_eq_zero.mp h0
        rw [Metric.mem_sphere, dist_zero_right, this] at hz
        linarith
      have hz2 : z - w₂ ≠ 0 := by
        intro h0
        have : z = w₂ := sub_eq_zero.mp h0
        rw [Metric.mem_sphere, dist_zero_right, this] at hz
        linarith
      field_simp [hne, hz1, hz2]
      ring
    rw [circleIntegral.integral_congr hR.le hcongr, circleIntegral.integral_const_mul,
      circleIntegral.integral_sub (circleIntegrable_sub_inv_of_norm_lt h₁)
        (circleIntegrable_sub_inv_of_norm_lt h₂),
      circleIntegral_sub_inv_of_norm_lt h₁, circleIntegral_sub_inv_of_norm_lt h₂,
      sub_self, mul_zero]

private lemma circleIntegrable_inv_mul_inv_of_norm_lt {R : ℝ} {w₁ w₂ : ℂ}
    (h₁ : ‖w₁‖ < R) (h₂ : ‖w₂‖ < R) :
    CircleIntegrable (fun z : ℂ ↦ (z - w₁)⁻¹ * (z - w₂)⁻¹) 0 R := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg w₁) h₁
  have hcont : ContinuousOn (fun z : ℂ ↦ (z - w₁)⁻¹ * (z - w₂)⁻¹) (sphere 0 R) := by
    refine ContinuousOn.mul ?_ ?_
    · refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ ?_
      intro h0
      have : z = w₁ := sub_eq_zero.mp h0
      rw [Metric.mem_sphere, dist_zero_right, this] at hz
      linarith
    · refine (continuousOn_id.sub continuousOn_const).inv₀ fun z hz ↦ ?_
      intro h0
      have : z = w₂ := sub_eq_zero.mp h0
      rw [Metric.mem_sphere, dist_zero_right, this] at hz
      linarith
  exact hcont.circleIntegrable hR.le

private lemma circleIntegral_z_mul_inv_mul_inv_of_norm_lt {R : ℝ} {w₁ w₂ : ℂ}
    (h₁ : ‖w₁‖ < R) (h₂ : ‖w₂‖ < R) :
    (∮ z in C(0, R), z * ((z - w₁)⁻¹ * (z - w₂)⁻¹)) = 2 * π * I := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg w₁) h₁
  have hcongr : Set.EqOn (fun z : ℂ ↦ z * ((z - w₁)⁻¹ * (z - w₂)⁻¹))
      (fun z : ℂ ↦ (z - w₂)⁻¹ + w₁ * ((z - w₁)⁻¹ * (z - w₂)⁻¹)) (sphere 0 R) := by
    intro z hz
    have hz1 : z - w₁ ≠ 0 := by
      intro h0
      have : z = w₁ := sub_eq_zero.mp h0
      rw [Metric.mem_sphere, dist_zero_right, this] at hz
      linarith
    have hz2 : z - w₂ ≠ 0 := by
      intro h0
      have : z = w₂ := sub_eq_zero.mp h0
      rw [Metric.mem_sphere, dist_zero_right, this] at hz
      linarith
    field_simp [hz1, hz2]
    ring
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_add (circleIntegrable_sub_inv_of_norm_lt h₂)
      (circleIntegrable_const_mul w₁ (circleIntegrable_inv_mul_inv_of_norm_lt h₁ h₂)),
    circleIntegral.integral_const_mul,
    circleIntegral_inv_mul_inv_of_norm_lt h₁ h₂, mul_zero, add_zero,
    circleIntegral_sub_inv_of_norm_lt h₂]

private lemma circleIntegral_z_mul_inv_of_norm_lt {R : ℝ} {w : ℂ} (hw : ‖w‖ < R) :
    (∮ z in C(0, R), z * (z - w)⁻¹) = 2 * π * I * w := by
  have hR : 0 < R := lt_of_le_of_lt (norm_nonneg w) hw
  have hcongr : Set.EqOn (fun z : ℂ ↦ z * (z - w)⁻¹)
      (fun z : ℂ ↦ (1 : ℂ) + w * (z - w)⁻¹) (sphere 0 R) := by
    intro z hz
    have hzw : z - w ≠ 0 := by
      intro h0
      have : z = w := sub_eq_zero.mp h0
      rw [Metric.mem_sphere, dist_zero_right, this] at hz
      linarith
    field_simp [hzw]
    ring
  rw [circleIntegral.integral_congr hR.le hcongr,
    circleIntegral.integral_add (circleIntegrable_const 1 0 R)
      (circleIntegrable_const_mul w (circleIntegrable_sub_inv_of_norm_lt hw)),
    show (∮ _ in C((0 : ℂ), R), (1 : ℂ)) = 0 by
      simpa using circleIntegral_zpow_eq_zero R 0 (by decide),
    zero_add, circleIntegral.integral_const_mul, circleIntegral_sub_inv_of_norm_lt hw]
  ring

private lemma circleIntegrable_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (c : ℂ) (R : ℝ)
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c R) :
    CircleIntegrable (fun z ↦ ∑ i ∈ s, f i z) c R := by
  induction s using Finset.cons_induction with
  | empty => simp [circleIntegrable_const]
  | cons a s ha ih =>
    have hfun : (fun z ↦ ∑ i ∈ s.cons a ha, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z := by
      funext z; simp
    rw [hfun]
    exact circleIntegrable_add' (hf a (Finset.mem_cons_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_cons.mpr (Or.inr hi))))

/-! ### Part 1: Laurent-series & asymptotic Blasius–Kutta–Zhukovsky theorems (§§ 2–3) -/

/-- **Circulation of a Laurent complex velocity**: for
`w'(z) = (u - iv) - iΓ/(2πz) + ∑ c_m z^{-(m+2)}` and any radius `R > 0`, the contour integral
`∮_{|z|=R} w'(z) dz` equals the circulation `Γ`. -/
theorem circulation_laurent {N : ℕ} (u v Γ : ℝ) (c : Fin N → ℂ) (R : ℝ) (hR : 0 < R) :
    (∮ z in C(0, R), laurentVel ((u : ℂ) - (v : ℂ) * I) (-I * (Γ : ℂ) / (2 * (π : ℂ))) c z) =
      (Γ : ℂ) := by
  unfold laurentVel
  have h1 : CircleIntegrable (fun _ : ℂ ↦ (u : ℂ) - (v : ℂ) * I) 0 R :=
    circleIntegrable_const _ 0 R
  have h2 : CircleIntegrable (fun z : ℂ ↦ -I * (Γ : ℂ) / (2 * (π : ℂ)) / z) 0 R := by
    simpa [div_eq_mul_inv] using
      circleIntegrable_const_mul (-I * (Γ : ℂ) / (2 * (π : ℂ)))
        (circleIntegrable_zpow_of_pos R hR (-1))
  have h3 : CircleIntegrable (fun z : ℂ ↦ ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun m _ ↦
      circleIntegrable_const_mul (c m) (circleIntegrable_zpow_of_pos R hR _)
  rw [circleIntegral.integral_add (circleIntegrable_add' h1 h2) h3,
    circleIntegral.integral_add h1 h2]
  have i1 : (∮ _ in C((0 : ℂ), R), ((u : ℂ) - (v : ℂ) * I)) = 0 := by
    rw [show (fun _ : ℂ ↦ (u : ℂ) - (v : ℂ) * I) = fun z ↦ ((u : ℂ) - (v : ℂ) * I) * z ^ (0 : ℤ)
      by funext z; simp, circleIntegral.integral_const_mul,
      circleIntegral_zpow_eq_zero R 0 (by decide), mul_zero]
  have i2 : (∮ z in C(0, R), -I * (Γ : ℂ) / (2 * (π : ℂ)) / z) = (Γ : ℂ) := by
    simp_rw [div_eq_mul_inv]
    rw [circleIntegral.integral_const_mul, circleIntegral_inv_zero R hR]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring_nf
    simp [Complex.I_sq]
  have i3 : (∮ z in C(0, R), ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) = 0 := by
    rw [circleIntegral.integral_fun_sum fun m _ ↦
      circleIntegrable_const_mul (c m) (circleIntegrable_zpow_of_pos R hR _)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [circleIntegral.integral_const_mul,
      circleIntegral_zpow_eq_zero R (-(m.val + 2 : ℤ)) (by omega), mul_zero]
  rw [i1, i2, i3, zero_add, add_zero]

/-- **Blasius–Kutta–Zhukovsky force for finite Laurent flows (§ 3)**:
for `w'(z) = (u - iv) - iΓ/(2πz) + ∑ c_m z^{-(m+2)}` and every `R > 0`,
`P_x - i P_y = (iρ/2) ∮_{|z|=R} (w'(z))² dz = ρΓ(v + iu)`, i.e., `P_x = ρvΓ` and `P_y = -ρuΓ`. -/
theorem blasius_force_laurent {N : ℕ} (ρ u v Γ : ℝ) (c : Fin N → ℂ) (R : ℝ) (hR : 0 < R) :
    blasiusForce ρ R (laurentVel ((u : ℂ) - (v : ℂ) * I) (-I * (Γ : ℂ) / (2 * (π : ℂ))) c) =
      ((ρ * Γ * v : ℝ) : ℂ) + ((ρ * Γ * u : ℝ) : ℂ) * I := by
  unfold blasiusForce laurentVel
  set V : ℂ := (u : ℂ) - (v : ℂ) * I
  set c₁ : ℂ := -I * (Γ : ℂ) / (2 * (π : ℂ))
  have hexp : ∀ z : ℂ, z ≠ 0 →
      (V + c₁ / z + ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) ^ 2 =
        V ^ 2 + (2 * V * c₁) * z⁻¹ + c₁ ^ 2 * z ^ (-2 : ℤ) +
        (∑ m : Fin N, (2 * V * c m) * z ^ (-(m.val + 2 : ℤ))) +
        (∑ m : Fin N, (2 * c₁ * c m) * z ^ (-(m.val + 3 : ℤ))) +
        (∑ m : Fin N, ∑ l : Fin N, (c m * c l) * z ^ (-((m.val + l.val + 4 : ℕ) : ℤ))) := by
    intro z hz
    have hpow : ∀ m l : Fin N,
        z ^ (-(m.val + 2 : ℤ)) * z ^ (-(l.val + 2 : ℤ)) =
          z ^ (-((m.val + l.val + 4 : ℕ) : ℤ)) := by
      intro m l
      rw [← zpow_add₀ hz]
      congr 1; push_cast; ring
    have hpow1 : ∀ m : Fin N,
        z⁻¹ * z ^ (-(m.val + 2 : ℤ)) = z ^ (-(m.val + 3 : ℤ)) := by
      intro m
      rw [show z⁻¹ = z ^ (-1 : ℤ) from (zpow_neg_one z).symm, ← zpow_add₀ hz]
      congr 1; ring
    have hsq : (∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) ^ 2 =
        ∑ m : Fin N, ∑ l : Fin N, (c m * c l) * z ^ (-((m.val + l.val + 4 : ℕ) : ℤ)) := by
      rw [pow_two, Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [← hpow m l]; ring
    have hcross1 : 2 * V * ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ)) =
        ∑ m : Fin N, (2 * V * c m) * z ^ (-(m.val + 2 : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ by ring
    have hcross2 : 2 * (c₁ / z) * ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ)) =
        ∑ m : Fin N, (2 * c₁ * c m) * z ^ (-(m.val + 3 : ℤ)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [div_eq_mul_inv, ← hpow1 m]; ring
    have hz2 : (c₁ / z) ^ 2 = c₁ ^ 2 * z ^ (-2 : ℤ) := by
      simp only [div_eq_mul_inv, zpow_neg, zpow_ofNat, mul_pow, inv_pow]
    calc
      (V + c₁ / z + ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) ^ 2
          = V ^ 2 + 2 * V * (c₁ / z) + (c₁ / z) ^ 2 +
            2 * V * (∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) +
            2 * (c₁ / z) * (∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) +
            (∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) ^ 2 := by ring
      _ = _ := by rw [hz2, hcross1, hcross2, hsq]; ring
  have hcongr : Set.EqOn
      (fun z : ℂ ↦ (V + c₁ / z + ∑ m : Fin N, c m * z ^ (-(m.val + 2 : ℤ))) ^ 2)
      (fun z : ℂ ↦ V ^ 2 + (2 * V * c₁) * z⁻¹ + c₁ ^ 2 * z ^ (-2 : ℤ) +
        (∑ m : Fin N, (2 * V * c m) * z ^ (-(m.val + 2 : ℤ))) +
        (∑ m : Fin N, (2 * c₁ * c m) * z ^ (-(m.val + 3 : ℤ))) +
        (∑ m : Fin N, ∑ l : Fin N, (c m * c l) * z ^ (-((m.val + l.val + 4 : ℕ) : ℤ))))
      (sphere 0 R) := by
    intro z hz
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact hexp z (norm_pos_iff.mp (hz.symm ▸ hR))
  rw [circleIntegral.integral_congr hR.le hcongr]
  have hi0 : CircleIntegrable (fun _ : ℂ ↦ V ^ 2) 0 R := circleIntegrable_const _ 0 R
  have hi1 : CircleIntegrable (fun z : ℂ ↦ (2 * V * c₁) * z⁻¹) 0 R := by
    simpa [zpow_neg_one] using
      circleIntegrable_const_mul (2 * V * c₁) (circleIntegrable_zpow_of_pos R hR (-1))
  have hi2 : CircleIntegrable (fun z : ℂ ↦ c₁ ^ 2 * z ^ (-2 : ℤ)) 0 R :=
    circleIntegrable_const_mul (c₁ ^ 2) (circleIntegrable_zpow_of_pos R hR (-2))
  have hi3 : CircleIntegrable
      (fun z : ℂ ↦ ∑ m : Fin N, (2 * V * c m) * z ^ (-(m.val + 2 : ℤ))) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun m _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_zpow_of_pos R hR _)
  have hi4 : CircleIntegrable
      (fun z : ℂ ↦ ∑ m : Fin N, (2 * c₁ * c m) * z ^ (-(m.val + 3 : ℤ))) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun m _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_zpow_of_pos R hR _)
  have hi5 : CircleIntegrable
      (fun z : ℂ ↦ ∑ m : Fin N, ∑ l : Fin N,
        (c m * c l) * z ^ (-((m.val + l.val + 4 : ℕ) : ℤ))) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun m _ ↦
      circleIntegrable_sum Finset.univ _ 0 R fun l _ ↦
        circleIntegrable_const_mul _ (circleIntegrable_zpow_of_pos R hR _)
  rw [circleIntegral.integral_add
        (circleIntegrable_add' (circleIntegrable_add' (circleIntegrable_add'
          (circleIntegrable_add' hi0 hi1) hi2) hi3) hi4) hi5,
    circleIntegral.integral_add
      (circleIntegrable_add' (circleIntegrable_add' (circleIntegrable_add' hi0 hi1) hi2) hi3) hi4,
    circleIntegral.integral_add (circleIntegrable_add' (circleIntegrable_add' hi0 hi1) hi2) hi3,
    circleIntegral.integral_add (circleIntegrable_add' hi0 hi1) hi2,
    circleIntegral.integral_add hi0 hi1]
  have j0 : (∮ _ in C((0 : ℂ), R), V ^ 2) = 0 := by
    rw [show (fun _ : ℂ ↦ V ^ 2) = fun z ↦ V ^ 2 * z ^ (0 : ℤ) by funext z; simp,
      circleIntegral.integral_const_mul, circleIntegral_zpow_eq_zero R 0 (by decide), mul_zero]
  have j1 : (∮ z in C(0, R), (2 * V * c₁) * z⁻¹) = 2 * V * c₁ * (2 * π * I) := by
    rw [circleIntegral.integral_const_mul, circleIntegral_inv_zero R hR]
  have j2 : (∮ z in C(0, R), c₁ ^ 2 * z ^ (-2 : ℤ)) = 0 := by
    rw [circleIntegral.integral_const_mul, circleIntegral_zpow_eq_zero R (-2) (by decide), mul_zero]
  have j3 : (∮ z in C(0, R), ∑ m : Fin N, (2 * V * c m) * z ^ (-(m.val + 2 : ℤ))) = 0 := by
    rw [circleIntegral.integral_fun_sum fun m _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_zpow_of_pos R hR _)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [circleIntegral.integral_const_mul, circleIntegral_zpow_eq_zero R _ (by omega), mul_zero]
  have j4 : (∮ z in C(0, R), ∑ m : Fin N, (2 * c₁ * c m) * z ^ (-(m.val + 3 : ℤ))) = 0 := by
    rw [circleIntegral.integral_fun_sum fun m _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_zpow_of_pos R hR _)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [circleIntegral.integral_const_mul, circleIntegral_zpow_eq_zero R _ (by omega), mul_zero]
  have j5 : (∮ z in C(0, R),
      ∑ m : Fin N, ∑ l : Fin N, (c m * c l) * z ^ (-((m.val + l.val + 4 : ℕ) : ℤ))) = 0 := by
    rw [circleIntegral.integral_fun_sum fun m _ ↦
      circleIntegrable_sum Finset.univ _ 0 R fun l _ ↦
        circleIntegrable_const_mul _ (circleIntegrable_zpow_of_pos R hR _)]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [circleIntegral.integral_fun_sum fun l _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_zpow_of_pos R hR _)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    rw [circleIntegral.integral_const_mul, circleIntegral_zpow_eq_zero R _ (by omega), mul_zero]
  rw [j0, j1, j2, j3, j4, j5]
  simp only [zero_add, add_zero, V, c₁]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring_nf
  simp

/-- **D'Alembert's paradox (§ 2)**: when the circulation vanishes (`Γ = 0`), the resultant
hydrodynamic force on the body is identically zero (`P_x = 0`, `P_y = 0`). -/
theorem dalembert_paradox_laurent {N : ℕ} (ρ u v : ℝ) (c : Fin N → ℂ) (R : ℝ) (hR : 0 < R) :
    blasiusForce ρ R (laurentVel ((u : ℂ) - (v : ℂ) * I) 0 c) = 0 := by
  have h := blasius_force_laurent ρ u v 0 c R hR
  simpa using h

/-- **Asymptotic Blasius–Kutta–Zhukovsky theorem (§ 3)**: for *any* complex velocity
`w'(z) = (u - iv) - iΓ/(2πz) + g(z)` where `g` is continuous on large circles and decays as
`‖g(z)‖ ≤ C / ‖z‖²`, the Blasius force integral converges as `R → ∞` to `ρΓ(v + iu)`
(so `P_x = ρvΓ`, `P_y = -ρuΓ`). -/
theorem blasius_force_tendsto (ρ u v Γ R₀ C : ℝ) (hR₀ : 0 < R₀) (hC : 0 ≤ C)
    (g : ℂ → ℂ) (hcont : ∀ R ≥ R₀, ContinuousOn g (sphere 0 R))
    (hdecay : ∀ z : ℂ, R₀ ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖ ^ 2) :
    Tendsto (fun R : ℝ ↦ blasiusForce ρ R
        (fun z ↦ ((u : ℂ) - (v : ℂ) * I) - I * (Γ : ℂ) / (2 * (π : ℂ) * z) + g z))
      atTop (nhds (((ρ * Γ * v : ℝ) : ℂ) + ((ρ * Γ * u : ℝ) : ℂ) * I)) := by
  set V : ℂ := (u : ℂ) - (v : ℂ) * I
  set c₁ : ℂ := -I * (Γ : ℂ) / (2 * (π : ℂ))
  set L : ℂ := ((ρ * Γ * v : ℝ) : ℂ) + ((ρ * Γ * u : ℝ) : ℂ) * I
  set rem : ℂ → ℂ := fun z ↦ 2 * V * g z + 2 * c₁ * (g z / z) + g z ^ 2
  have hdiff : ∀ᶠ R : ℝ in atTop,
      ‖blasiusForce ρ R (fun z ↦ V - I * (Γ : ℂ) / (2 * (π : ℂ) * z) + g z) - L‖ ≤
        (|ρ| * π * (2 * ‖V‖ * C + 2 * ‖c₁‖ * C / R₀ + C ^ 2 / R₀ ^ 2)) / R := by
    filter_upwards [eventually_ge_atTop R₀] with R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR₀ hR
    have hcontR : ContinuousOn g (sphere 0 R) := hcont R hR
    have hinv_cont : ContinuousOn (fun z : ℂ ↦ z⁻¹) (sphere 0 R) := by
      refine continuousOn_id.inv₀ fun z hz ↦ ?_
      rw [Metric.mem_sphere, dist_zero_right] at hz
      exact norm_pos_iff.mp (hz.symm ▸ hRpos)
    have hrem_cont : ContinuousOn rem (sphere 0 R) := by
      refine ((continuousOn_const.mul hcontR).add
        (continuousOn_const.mul (hcontR.mul hinv_cont))).add (hcontR.pow 2)
    have hrem_int : CircleIntegrable rem 0 R := hrem_cont.circleIntegrable hRpos.le
    have hbase := blasius_force_laurent ρ u v Γ (Fin.elim0) R hRpos
    have hbase_int : CircleIntegrable (fun z : ℂ ↦ (V + c₁ / z) ^ 2) 0 R := by
      have hc : ContinuousOn (fun z : ℂ ↦ (V + c₁ * z⁻¹) ^ 2) (sphere 0 R) :=
        (continuousOn_const.add (continuousOn_const.mul hinv_cont)).pow 2
      simpa [div_eq_mul_inv] using hc.circleIntegrable hRpos.le
    have hcongr : Set.EqOn
        (fun z : ℂ ↦ (V - I * (Γ : ℂ) / (2 * (π : ℂ) * z) + g z) ^ 2)
        (fun z : ℂ ↦ (V + c₁ / z) ^ 2 + rem z) (sphere 0 R) := by
      intro z _
      simp only [rem, c₁]
      ring
    have heq_force :
        blasiusForce ρ R (fun z ↦ V - I * (Γ : ℂ) / (2 * (π : ℂ) * z) + g z) - L =
          (I * (ρ : ℂ) / 2) * (∮ z in C(0, R), rem z) := by
      have hbase' : (I * (ρ : ℂ) / 2) * (∮ z in C(0, R), (V + c₁ / z) ^ 2) = L := by
        simpa [blasiusForce, laurentVel, V, c₁, L] using hbase
      unfold blasiusForce
      rw [circleIntegral.integral_congr hRpos.le hcongr,
        circleIntegral.integral_add hbase_int hrem_int, mul_add, hbase']
      ring
    rw [heq_force, norm_mul]
    have hfac : ‖I * (ρ : ℂ) / 2‖ = |ρ| / 2 := by
      simp [Complex.norm_I, Complex.norm_real]
    rw [hfac]
    have hbound : ∀ z ∈ sphere (0 : ℂ) R,
        ‖rem z‖ ≤ (2 * ‖V‖ * C + 2 * ‖c₁‖ * C / R₀ + C ^ 2 / R₀ ^ 2) / R ^ 2 := by
      intro z hz
      rw [Metric.mem_sphere, dist_zero_right] at hz
      have hgz : ‖g z‖ ≤ C / R ^ 2 := by
        have := hdecay z (hz.symm ▸ hR)
        rwa [hz] at this
      have h1 : ‖2 * V * g z‖ ≤ 2 * ‖V‖ * C / R ^ 2 := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
        calc
          2 * ‖V‖ * ‖g z‖ ≤ 2 * ‖V‖ * (C / R ^ 2) := by gcongr
          _ = 2 * ‖V‖ * C / R ^ 2 := by ring
      have h2 : ‖2 * c₁ * (g z / z)‖ ≤ (2 * ‖c₁‖ * C / R₀) / R ^ 2 := by
        rw [norm_mul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, norm_div (g z) z, hz]
        calc
          2 * ‖c₁‖ * (‖g z‖ / R) ≤ 2 * ‖c₁‖ * ((C / R ^ 2) / R) := by gcongr
          _ = (2 * ‖c₁‖ * C / R) / R ^ 2 := by ring
          _ ≤ (2 * ‖c₁‖ * C / R₀) / R ^ 2 := by gcongr
      have h3 : ‖g z ^ 2‖ ≤ (C ^ 2 / R₀ ^ 2) / R ^ 2 := by
        rw [norm_pow]
        have hsq : ‖g z‖ ^ 2 ≤ (C / R ^ 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hgz 2
        calc
          ‖g z‖ ^ 2 ≤ (C / R ^ 2) ^ 2 := hsq
          _ = (C ^ 2 / R ^ 2) / R ^ 2 := by ring
          _ ≤ (C ^ 2 / R₀ ^ 2) / R ^ 2 := by gcongr
      have htri1 := norm_add_le (2 * V * g z + 2 * c₁ * (g z / z)) (g z ^ 2)
      have htri2 := norm_add_le (2 * V * g z) (2 * c₁ * (g z / z))
      have halg : (2 * ‖V‖ * C + 2 * ‖c₁‖ * C / R₀ + C ^ 2 / R₀ ^ 2) / R ^ 2 =
          2 * ‖V‖ * C / R ^ 2 + 2 * ‖c₁‖ * C / R₀ / R ^ 2 + C ^ 2 / R₀ ^ 2 / R ^ 2 := by ring
      dsimp only [rem]
      linarith
    have hint_le := circleIntegral.norm_integral_le_of_norm_le_const hRpos.le hbound
    calc
      |ρ| / 2 * ‖∮ z in C(0, R), rem z‖
          ≤ |ρ| / 2 *
              (2 * π * R * ((2 * ‖V‖ * C + 2 * ‖c₁‖ * C / R₀ + C ^ 2 / R₀ ^ 2) / R ^ 2)) := by
            gcongr
      _ = (|ρ| * π * (2 * ‖V‖ * C + 2 * ‖c₁‖ * C / R₀ + C ^ 2 / R₀ ^ 2)) / R := by
            field_simp [hRpos.ne']
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hdiff ?_
  simpa using tendsto_const_nhds.div_atTop tendsto_id

/-- **Orthogonality and magnitude of the Zhukovsky lift force (§ 3)**:
the force `(P_x, P_y) = (ρ v Γ, -ρ u Γ)` is perpendicular to the freestream velocity `(u, v)`
and has squared magnitude `(ρ Γ)² (u² + v²)`. -/
theorem lift_orthogonal_and_norm (ρ u v Γ : ℝ) :
    (ρ * v * Γ) * u + (-ρ * u * Γ) * v = 0 ∧
      (ρ * v * Γ) ^ 2 + (-ρ * u * Γ) ^ 2 = (ρ * Γ) ^ 2 * (u ^ 2 + v ^ 2) := by
  constructor <;> ring

/-! ### Part 2: Zhukovsky's § 3 system of `N` attached vortices (Eqs. (9)–(13)) -/

/-- **Circulation of `N` attached vortices (§ 3, Eq. (9))**:
for any circle `|z| = R` enclosing all vortex centers `z₀ n`, the velocity circulation equals
`2 ∑ k_n`. -/
theorem circulation_vortices {N : ℕ} (u v : ℝ) (k : Fin N → ℝ) (z₀ : Fin N → ℂ)
    (R : ℝ) (hball : ∀ n, ‖z₀ n‖ < R) :
    (∮ z in C(0, R), complexVelVortices u v k z₀ z) = 2 * ∑ n : Fin N, (k n : ℂ) := by
  unfold complexVelVortices
  have h1 : CircleIntegrable (fun _ : ℂ ↦ (u : ℂ) - (v : ℂ) * I) 0 R :=
    circleIntegrable_const _ 0 R
  have h2 : CircleIntegrable
      (fun z : ℂ ↦ (I / (π : ℂ)) * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) 0 R :=
    circleIntegrable_const_mul (I / (π : ℂ))
      (circleIntegrable_sum Finset.univ _ 0 R fun n _ ↦ by
        simpa [div_eq_mul_inv] using
          circleIntegrable_const_mul (k n : ℂ) (circleIntegrable_sub_inv_of_norm_lt (hball n)))
  rw [circleIntegral.integral_sub h1 h2]
  have i1 : (∮ _ in C((0 : ℂ), R), ((u : ℂ) - (v : ℂ) * I)) = 0 := by
    rw [show (fun _ : ℂ ↦ (u : ℂ) - (v : ℂ) * I) = fun z ↦ ((u : ℂ) - (v : ℂ) * I) * z ^ (0 : ℤ)
      by funext z; simp, circleIntegral.integral_const_mul,
      circleIntegral_zpow_eq_zero R 0 (by decide), mul_zero]
  have i2 : (∮ z in C(0, R), (I / (π : ℂ)) * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) =
      -2 * ∑ n : Fin N, (k n : ℂ) := by
    rw [circleIntegral.integral_const_mul,
      circleIntegral.integral_fun_sum fun n _ ↦ by
        simpa [div_eq_mul_inv] using
          circleIntegrable_const_mul (k n : ℂ) (circleIntegrable_sub_inv_of_norm_lt (hball n))]
    have hterm : ∀ n : Fin N,
        (∮ z in C(0, R), (k n : ℂ) / (z - z₀ n)) = (k n : ℂ) * (2 * π * I) := by
      intro n
      simp_rw [div_eq_mul_inv]
      rw [circleIntegral.integral_const_mul, circleIntegral_sub_inv_of_norm_lt (hball n)]
    simp_rw [hterm, ← Finset.sum_mul]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    field_simp [hpi]
    ring_nf
    simp [Complex.I_sq]
  rw [i1, i2]; ring

/-- **Zhukovsky's Lift Theorem for a system of `N` attached vortices (§ 3, Eq. (10))**:
for any circle `|z| = R` enclosing all vortex centers `z₀ n`, the exact Blasius force integral
equals `P_x - i P_y = 2ρ(v + iu) ∑ k_n`, i.e., `P_x = 2ρv ∑ k_n` and `P_y = -2ρu ∑ k_n`. -/
theorem zhukovsky_force_vortices {N : ℕ} (ρ u v : ℝ) (k : Fin N → ℝ) (z₀ : Fin N → ℂ)
    (R : ℝ) (hball : ∀ n, ‖z₀ n‖ < R) :
    blasiusForce ρ R (complexVelVortices u v k z₀) =
      ((2 * ρ * v * ∑ n : Fin N, k n : ℝ) : ℂ) +
      ((2 * ρ * u * ∑ n : Fin N, k n : ℝ) : ℂ) * I := by
  unfold blasiusForce complexVelVortices
  set V : ℂ := (u : ℂ) - (v : ℂ) * I
  set c : ℂ := I / (π : ℂ)
  have hexp : ∀ z : ℂ,
      (V - c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 =
        V ^ 2 - (∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z - z₀ n)⁻¹) +
        (∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
          ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹)) := by
    intro z
    have h1 : 2 * V * (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) =
        ∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z - z₀ n)⁻¹ := by
      rw [← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by rw [div_eq_mul_inv]; ring
    have h2 : (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 =
        ∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
          ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹) := by
      rw [mul_pow, show (∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 =
        (∑ m : Fin N, (k m : ℂ) / (z - z₀ m)) * (∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) from
        pow_two _, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by simp only [div_eq_mul_inv]; ring
    calc
      (V - c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2
          = V ^ 2 - 2 * V * (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) +
            (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  simp_rw [hexp]
  have hi0 : CircleIntegrable (fun _ : ℂ ↦ V ^ 2) 0 R := circleIntegrable_const _ 0 R
  have hi1 : CircleIntegrable
      (fun z : ℂ ↦ ∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z - z₀ n)⁻¹) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun n _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_sub_inv_of_norm_lt (hball n))
  have hi2 : CircleIntegrable
      (fun z : ℂ ↦ ∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
        ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹)) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun m _ ↦
      circleIntegrable_sum Finset.univ _ 0 R fun n _ ↦
        circleIntegrable_const_mul _ (circleIntegrable_inv_mul_inv_of_norm_lt (hball m) (hball n))
  rw [circleIntegral.integral_add (circleIntegrable_sub' hi0 hi1) hi2,
    circleIntegral.integral_sub hi0 hi1]
  have j0 : (∮ _ in C((0 : ℂ), R), V ^ 2) = 0 := by
    rw [show (fun _ : ℂ ↦ V ^ 2) = fun z ↦ V ^ 2 * z ^ (0 : ℤ) by funext z; simp,
      circleIntegral.integral_const_mul, circleIntegral_zpow_eq_zero R 0 (by decide), mul_zero]
  have j1 : (∮ z in C(0, R), ∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z - z₀ n)⁻¹) =
      (2 * V * c * (2 * π * I)) * ∑ n : Fin N, (k n : ℂ) := by
    rw [circleIntegral.integral_fun_sum fun n _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_sub_inv_of_norm_lt (hball n))]
    have ht : ∀ n : Fin N,
        (∮ z in C(0, R), (2 * V * c * (k n : ℂ)) * (z - z₀ n)⁻¹) =
          (2 * V * c * (2 * π * I)) * (k n : ℂ) := fun n ↦ by
      rw [circleIntegral.integral_const_mul, circleIntegral_sub_inv_of_norm_lt (hball n)]
      ring
    simp_rw [ht, ← Finset.mul_sum]
  have j2 : (∮ z in C(0, R), ∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
      ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹)) = 0 := by
    rw [circleIntegral.integral_fun_sum fun m _ ↦
      circleIntegrable_sum Finset.univ _ 0 R fun n _ ↦
        circleIntegrable_const_mul _ (circleIntegrable_inv_mul_inv_of_norm_lt (hball m) (hball n))]
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [circleIntegral.integral_fun_sum fun n _ ↦
      circleIntegrable_const_mul _ (circleIntegrable_inv_mul_inv_of_norm_lt (hball m) (hball n))]
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [circleIntegral.integral_const_mul,
      circleIntegral_inv_mul_inv_of_norm_lt (hball m) (hball n), mul_zero]
  rw [j0, j1, j2, zero_sub, add_zero]
  simp only [V, c]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hpi]
  ring_nf
  simp

/-- **Polar form of Zhukovsky's moment integral (§ 3, Eq. (11))**:
`blasiusMoment ρ R w' = -ρ R ∫₀^{2π} f_R(θ) f_θ(θ) dθ`, where along `z = R e^{iθ}`,
`R f_R(θ) = Re(z w'(z))` and `f_θ(θ) = -Im(z w'(z))`. -/
theorem blasiusMoment_eq_polar_integral (ρ R : ℝ) (w' : ℂ → ℂ)
    (hint : CircleIntegrable (fun z ↦ z * (w' z) ^ 2) 0 R) :
    blasiusMoment ρ R w' =
      -ρ * ∫ θ in (0 : ℝ)..2 * π,
        (circleMap 0 R θ * w' (circleMap 0 R θ)).re *
        (-(circleMap 0 R θ * w' (circleMap 0 R θ)).im) := by
  unfold blasiusMoment
  rw [circleIntegral]
  have hfun : ∀ θ : ℝ,
      (-(ρ : ℂ) / 2) * (deriv (circleMap 0 R) θ •
        (circleMap 0 R θ * (w' (circleMap 0 R θ)) ^ 2)) =
      (-(ρ : ℂ) / 2) * (I * (circleMap 0 R θ * w' (circleMap 0 R θ)) ^ 2) := by
    intro θ
    rw [deriv_circleMap, smul_eq_mul]
    ring
  rw [← intervalIntegral.integral_const_mul]
  simp_rw [hfun]
  have hre : ∀ θ : ℝ,
      ((-(ρ : ℂ) / 2) * (I * (circleMap 0 R θ * w' (circleMap 0 R θ)) ^ 2)).re =
      -ρ * ((circleMap 0 R θ * w' (circleMap 0 R θ)).re *
        (-(circleMap 0 R θ * w' (circleMap 0 R θ)).im)) := by
    intro θ
    set ζ := circleMap 0 R θ * w' (circleMap 0 R θ)
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.neg_re, Complex.neg_im,
      Complex.ofReal_re, Complex.ofReal_im, pow_two]
    ring
  have hint' : IntervalIntegrable
      (fun θ : ℝ ↦ (-(ρ : ℂ) / 2) * (I * (circleMap 0 R θ * w' (circleMap 0 R θ)) ^ 2))
      volume 0 (2 * π) := by
    have h0 : IntervalIntegrable
        (fun θ : ℝ ↦ deriv (circleMap 0 R) θ • (circleMap 0 R θ * (w' (circleMap 0 R θ)) ^ 2))
        volume 0 (2 * π) := hint.out
    have h1 := h0.const_mul (-(ρ : ℂ) / 2)
    exact h1.congr fun θ _ ↦ hfun θ
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm hint'
  change (Complex.reCLM (∫ θ in (0 : ℝ)..2 * π,
      (-(ρ : ℂ) / 2) * (I * (circleMap 0 R θ * w' (circleMap 0 R θ)) ^ 2))) = _
  rw [← hcomm]
  simp only [Complex.reCLM_apply]
  simp_rw [hre]
  rw [intervalIntegral.integral_const_mul]

/-- **Zhukovsky's Moment Theorem for a system of `N` attached vortices (§ 3, Eq. (13))**:
for any circle `|z| = R` enclosing all vortex centers `z₀ n`, the exact hydrodynamic moment about
the origin equals `-2ρ ∑ k_n (x_n u + y_n v)`, matching the sum of moments of the individual
rotated force vectors `(2ρ k_n v, -2ρ k_n u)` applied at `(x_n, y_n)`. -/
theorem zhukovsky_moment_vortices {N : ℕ} (ρ u v : ℝ) (k : Fin N → ℝ) (z₀ : Fin N → ℂ)
    (R : ℝ) (hR : 0 < R) (hball : ∀ n, ‖z₀ n‖ < R) :
    blasiusMoment ρ R (complexVelVortices u v k z₀) =
      -2 * ρ * ∑ n : Fin N, k n * ((z₀ n).re * u + (z₀ n).im * v) := by
  unfold blasiusMoment complexVelVortices
  set V : ℂ := (u : ℂ) - (v : ℂ) * I
  set c : ℂ := I / (π : ℂ)
  have hexp : ∀ z : ℂ,
      z * (V - c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 =
        V ^ 2 * z - (∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z * (z - z₀ n)⁻¹)) +
        (∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
          (z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹))) := by
    intro z
    have h1 : z * (2 * V * (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n))) =
        ∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z * (z - z₀ n)⁻¹) := by
      rw [← mul_assoc, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by rw [div_eq_mul_inv]; ring
    have h2 : z * (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 =
        ∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
          (z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹)) := by
      rw [mul_pow, show (∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 =
        (∑ m : Fin N, (k m : ℂ) / (z - z₀ m)) * (∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) from
        pow_two _, Finset.sum_mul, ← mul_assoc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ by simp only [div_eq_mul_inv]; ring
    calc
      z * (V - c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2
          = V ^ 2 * z - z * (2 * V * (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n))) +
            z * (c * ∑ n : Fin N, (k n : ℂ) / (z - z₀ n)) ^ 2 := by ring
      _ = _ := by rw [h1, h2]
  simp_rw [hexp]
  have hi0 : CircleIntegrable (fun z : ℂ ↦ V ^ 2 * z) 0 R :=
    circleIntegrable_const_mul (V ^ 2) (circleIntegrable_id 0 R)
  have hz_inv : ∀ n : Fin N, CircleIntegrable (fun z : ℂ ↦ z * (z - z₀ n)⁻¹) 0 R := fun n ↦ by
    have hcont : ContinuousOn (fun z : ℂ ↦ z * (z - z₀ n)⁻¹) (sphere 0 R) :=
      continuousOn_id.mul ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
        have : z = z₀ n := sub_eq_zero.mp h0
        rw [Metric.mem_sphere, dist_zero_right, this] at hz
        linarith [hball n])
    exact hcont.circleIntegrable hR.le
  have hz_inv2 : ∀ m n : Fin N,
      CircleIntegrable (fun z : ℂ ↦ z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹)) 0 R := fun m n ↦ by
    have hcont : ContinuousOn (fun z : ℂ ↦ z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹)) (sphere 0 R) :=
      continuousOn_id.mul (ContinuousOn.mul
        ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
          have : z = z₀ m := sub_eq_zero.mp h0
          rw [Metric.mem_sphere, dist_zero_right, this] at hz
          linarith [hball m])
        ((continuousOn_id.sub continuousOn_const).inv₀ fun z hz h0 ↦ by
          have : z = z₀ n := sub_eq_zero.mp h0
          rw [Metric.mem_sphere, dist_zero_right, this] at hz
          linarith [hball n]))
    exact hcont.circleIntegrable hR.le
  have hi1 : CircleIntegrable
      (fun z : ℂ ↦ ∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z * (z - z₀ n)⁻¹)) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun n _ ↦ circleIntegrable_const_mul _ (hz_inv n)
  have hi2 : CircleIntegrable
      (fun z : ℂ ↦ ∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
        (z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹))) 0 R :=
    circleIntegrable_sum Finset.univ _ 0 R fun m _ ↦
      circleIntegrable_sum Finset.univ _ 0 R fun n _ ↦ circleIntegrable_const_mul _ (hz_inv2 m n)
  rw [circleIntegral.integral_add (circleIntegrable_sub' hi0 hi1) hi2,
    circleIntegral.integral_sub hi0 hi1]
  have j0 : (∮ z in C(0, R), V ^ 2 * z) = 0 := by
    rw [circleIntegral.integral_const_mul,
      show (fun z : ℂ ↦ z) = fun z ↦ z ^ (1 : ℤ) by funext z; simp,
      circleIntegral_zpow_eq_zero R 1 (by decide), mul_zero]
  have j1 : (∮ z in C(0, R), ∑ n : Fin N, (2 * V * c * (k n : ℂ)) * (z * (z - z₀ n)⁻¹)) =
      (2 * V * c * (2 * π * I)) * ∑ n : Fin N, (k n : ℂ) * z₀ n := by
    rw [circleIntegral.integral_fun_sum fun n _ ↦ circleIntegrable_const_mul _ (hz_inv n)]
    have ht : ∀ n : Fin N,
        (∮ z in C(0, R), (2 * V * c * (k n : ℂ)) * (z * (z - z₀ n)⁻¹)) =
          (2 * V * c * (2 * π * I)) * ((k n : ℂ) * z₀ n) := fun n ↦ by
      rw [circleIntegral.integral_const_mul, circleIntegral_z_mul_inv_of_norm_lt (hball n)]
      ring
    simp_rw [ht, ← Finset.mul_sum]
  have j2 : (∮ z in C(0, R), ∑ m : Fin N, ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
      (z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹))) =
      (c ^ 2 * (2 * π * I)) * (∑ n : Fin N, (k n : ℂ)) ^ 2 := by
    rw [circleIntegral.integral_fun_sum fun m _ ↦
      circleIntegrable_sum Finset.univ _ 0 R fun n _ ↦ circleIntegrable_const_mul _ (hz_inv2 m n)]
    have hinner : ∀ m : Fin N,
        (∮ z in C(0, R), ∑ n : Fin N, (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
          (z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹))) =
        (c ^ 2 * (2 * π * I)) * ((k m : ℂ) * ∑ n : Fin N, (k n : ℂ)) := fun m ↦ by
      rw [circleIntegral.integral_fun_sum fun n _ ↦ circleIntegrable_const_mul _ (hz_inv2 m n)]
      have ht : ∀ n : Fin N,
          (∮ z in C(0, R), (c ^ 2 * (k m : ℂ) * (k n : ℂ)) *
            (z * ((z - z₀ m)⁻¹ * (z - z₀ n)⁻¹))) =
          (c ^ 2 * (2 * π * I) * (k m : ℂ)) * (k n : ℂ) := fun n ↦ by
        rw [circleIntegral.integral_const_mul,
          circleIntegral_z_mul_inv_mul_inv_of_norm_lt (hball m) (hball n)]
        ring
      simp_rw [ht, ← Finset.mul_sum]
      ring
    simp_rw [hinner, ← Finset.mul_sum, ← Finset.sum_mul, pow_two]
  rw [j0, j1, j2, zero_sub]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsimp :
      -(ρ : ℂ) / 2 *
        (-((2 * V * c * (2 * π * I)) * ∑ n : Fin N, (k n : ℂ) * z₀ n) +
          (c ^ 2 * (2 * π * I)) * (∑ n : Fin N, (k n : ℂ)) ^ 2) =
      (-2 * (ρ : ℂ) * V) * (∑ n : Fin N, (k n : ℂ) * z₀ n) +
        I * (((ρ / π) * (∑ n : Fin N, k n) ^ 2 : ℝ) : ℂ) := by
    simp only [c]
    push_cast
    field_simp [hpi]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hsimp, Complex.add_re]
  have himag : (I * (((ρ / π) * (∑ n : Fin N, k n) ^ 2 : ℝ) : ℂ)).re = 0 := by
    simp only [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, one_mul, sub_self]
  rw [himag, add_zero, Finset.mul_sum, Complex.re_sum]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [V, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-! ### Part 3: Zhukovsky's § 4 Helmholtz–Kirchhoff vortex invariants (Eqs. (17)–(18)) -/

/-- **Uniform rectilinear motion of the center of vorticity (§ 4, Eq. (17))**:
in a stream `(u, v)` without fixed walls, the weighted sum of vortex velocities equals
`(u ∑ k_n, v ∑ k_n)`. -/
theorem vortex_center_velocity {N : ℕ} (u v : ℝ) (k x y : Fin N → ℝ) :
    (∑ n : Fin N, k n * vortexVelX u k x y n = u * ∑ n : Fin N, k n) ∧
    (∑ n : Fin N, k n * vortexVelY v k x y n = v * ∑ n : Fin N, k n) := by
  have hanti : ∀ (A : Fin N → Fin N → ℝ), (∀ m n, A n m = -A m n) →
      ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, A n m = 0 := by
    intro A hA
    have hdiag : ∀ n : Fin N, A n n = 0 := fun n ↦ by linarith [hA n n]
    have hfull : ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, A n m =
        ∑ n : Fin N, ∑ m : Fin N, A n m := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun m ↦ A n m) (Finset.mem_univ n),
        hdiag n, zero_add]
    rw [hfull]
    have hswap : ∑ n : Fin N, ∑ m : Fin N, A n m = -(∑ n : Fin N, ∑ m : Fin N, A n m) := by
      calc
        ∑ n : Fin N, ∑ m : Fin N, A n m
            = ∑ m : Fin N, ∑ n : Fin N, A n m := Finset.sum_comm
        _ = ∑ m : Fin N, ∑ n : Fin N, (-A m n) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hA m n
        _ = -(∑ m : Fin N, ∑ n : Fin N, A m n) := by
            simp [Finset.sum_neg_distrib]
    linarith
  constructor
  · unfold vortexVelX
    have h1 : ∑ n : Fin N, k n * (u - (1 / π) * ∑ m ∈ Finset.univ.erase n,
          k m * (y n - y m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)) =
        u * (∑ n : Fin N, k n) - (1 / π) * ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
          k n * k m * (y n - y m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ by ring
      · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, hanti (fun n m ↦ k n * k m * (y n - y m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2))
      (fun m n ↦ by
        have hden : (x n - x m) ^ 2 + (y n - y m) ^ 2 = (x m - x n) ^ 2 + (y m - y n) ^ 2 := by ring
        rw [hden]; ring),
      mul_zero, sub_zero]
  · unfold vortexVelY
    have h1 : ∑ n : Fin N, k n * (v + (1 / π) * ∑ m ∈ Finset.univ.erase n,
          k m * (x n - x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)) =
        v * (∑ n : Fin N, k n) + (1 / π) * ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
          k n * k m * (x n - x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n _ ↦ by ring
      · refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h1, hanti (fun n m ↦ k n * k m * (x n - x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2))
      (fun m n ↦ by
        have hden : (x n - x m) ^ 2 + (y n - y m) ^ 2 = (x m - x n) ^ 2 + (y m - y n) ^ 2 := by ring
        rw [hden]; ring),
      mul_zero, add_zero]

/-- **Moment-velocity balance identity (§ 4, p. 56)**:
comparing the total moment Eq. (13) with the sum of individual body moments Eq. (16) yields
`∑ k_n (u_n x_n + v_n y_n) = u ∑ k_n x_n + v ∑ k_n y_n`. -/
theorem vortex_moment_sum_eq {N : ℕ} (u v : ℝ) (k x y : Fin N → ℝ) :
    ∑ n : Fin N, k n * (vortexVelX u k x y n * x n + vortexVelY v k x y n * y n) =
      u * (∑ n : Fin N, k n * x n) + v * (∑ n : Fin N, k n * y n) := by
  have hanti : ∀ (A : Fin N → Fin N → ℝ), (∀ m n, A n m = -A m n) →
      ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, A n m = 0 := by
    intro A hA
    have hdiag : ∀ n : Fin N, A n n = 0 := fun n ↦ by linarith [hA n n]
    have hfull : ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n, A n m =
        ∑ n : Fin N, ∑ m : Fin N, A n m := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← Finset.add_sum_erase Finset.univ (fun m ↦ A n m) (Finset.mem_univ n),
        hdiag n, zero_add]
    rw [hfull]
    have hswap : ∑ n : Fin N, ∑ m : Fin N, A n m = -(∑ n : Fin N, ∑ m : Fin N, A n m) := by
      calc
        ∑ n : Fin N, ∑ m : Fin N, A n m
            = ∑ m : Fin N, ∑ n : Fin N, A n m := Finset.sum_comm
        _ = ∑ m : Fin N, ∑ n : Fin N, (-A m n) := by
            refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun n _ ↦ hA m n
        _ = -(∑ m : Fin N, ∑ n : Fin N, A m n) := by simp [Finset.sum_neg_distrib]
    linarith
  unfold vortexVelX vortexVelY
  have hsplit :
      ∑ n : Fin N, k n *
        ((u - (1 / π) * ∑ m ∈ Finset.univ.erase n,
            k m * (y n - y m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)) * x n +
         (v + (1 / π) * ∑ m ∈ Finset.univ.erase n,
            k m * (x n - x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)) * y n) =
      u * (∑ n : Fin N, k n * x n) + v * (∑ n : Fin N, k n * y n) +
        (1 / π) * ∑ n : Fin N, ∑ m ∈ Finset.univ.erase n,
          k n * k m * (x n * y m - y n * x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcomb :
        -(k n * ((1 / π * ∑ m ∈ Finset.univ.erase n,
            k m * (y n - y m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)) * x n)) +
        k n * ((1 / π * ∑ m ∈ Finset.univ.erase n,
            k m * (x n - x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2)) * y n) =
        (1 / π) * ∑ m ∈ Finset.univ.erase n,
          k n * k m * (x n * y m - y n * x m) / ((x n - x m) ^ 2 + (y n - y m) ^ 2) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    linarith
  rw [hsplit, hanti (fun n m ↦ k n * k m * (x n * y m - y n * x m) /
      ((x n - x m) ^ 2 + (y n - y m) ^ 2))
    (fun m n ↦ by
      have hden : (x n - x m) ^ 2 + (y n - y m) ^ 2 = (x m - x n) ^ 2 + (y m - y n) ^ 2 := by ring
      rw [hden]; ring),
    mul_zero, add_zero]

/-- **Conservation of the moment of inertia of free vortices (§ 4, Eq. (18))**:
along any differentiable trajectory `(x_n(t), y_n(t))` moving with the induced vortex velocities
`(u_n, v_n)`, the weighted moment of inertia relative to a center moving with the freestream
`∑ k_n ((x_n(t) - ut)² + (y_n(t) - vt)²)` is constant in time. -/
theorem vortex_moment_of_inertia_conserved {N : ℕ} (u v : ℝ) (k : Fin N → ℝ)
    (x y : ℝ → Fin N → ℝ)
    (hx : ∀ t n, HasDerivAt (fun s ↦ x s n) (vortexVelX u k (x t) (y t) n) t)
    (hy : ∀ t n, HasDerivAt (fun s ↦ y s n) (vortexVelY v k (x t) (y t) n) t)
    (t : ℝ) :
    ∑ n : Fin N, k n * ((x t n - u * t) ^ 2 + (y t n - v * t) ^ 2) =
      ∑ n : Fin N, k n * (x 0 n ^ 2 + y 0 n ^ 2) := by
  have hd : ∀ s, HasDerivAt
      (fun τ ↦ ∑ n : Fin N, k n * ((x τ n - u * τ) ^ 2 + (y τ n - v * τ) ^ 2)) 0 s := by
    intro s
    have hterm : ∀ n : Fin N, HasDerivAt
        (fun τ ↦ k n * ((x τ n - u * τ) ^ 2 + (y τ n - v * τ) ^ 2))
        (2 * (k n * ((vortexVelX u k (x s) (y s) n - u) * (x s n - u * s) +
          (vortexVelY v k (x s) (y s) n - v) * (y s n - v * s)))) s := by
      intro n
      have hdx : HasDerivAt (fun τ ↦ x τ n - u * τ) (vortexVelX u k (x s) (y s) n - u) s := by
        simpa using (hx s n).fun_sub ((hasDerivAt_id s).const_mul u)
      have hdy : HasDerivAt (fun τ ↦ y τ n - v * τ) (vortexVelY v k (x s) (y s) n - v) s := by
        simpa using (hy s n).fun_sub ((hasDerivAt_id s).const_mul v)
      have hsq := ((hdx.pow 2).add (hdy.pow 2)).const_mul (k n)
      convert hsq using 1
      simp; ring
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) (fun n _ ↦ hterm n)
    have hzero :
        (∑ n : Fin N, 2 * (k n * ((vortexVelX u k (x s) (y s) n - u) * (x s n - u * s) +
          (vortexVelY v k (x s) (y s) n - v) * (y s n - v * s)))) = 0 := by
      have ⟨hcx, hcy⟩ := vortex_center_velocity u v k (x s) (y s)
      have hmom := vortex_moment_sum_eq u v k (x s) (y s)
      rw [← Finset.mul_sum]
      have hinner :
          ∑ n : Fin N, k n * ((vortexVelX u k (x s) (y s) n - u) * (x s n - u * s) +
            (vortexVelY v k (x s) (y s) n - v) * (y s n - v * s)) =
          (∑ n : Fin N, k n * (vortexVelX u k (x s) (y s) n * x s n +
              vortexVelY v k (x s) (y s) n * y s n)) -
          (u * ∑ n : Fin N, k n * x s n + v * ∑ n : Fin N, k n * y s n) -
          u * s * ((∑ n : Fin N, k n * vortexVelX u k (x s) (y s) n) - u * ∑ n : Fin N, k n) -
          v * s * ((∑ n : Fin N, k n * vortexVelY v k (x s) (y s) n) - v * ∑ n : Fin N, k n) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ by ring
      rw [hinner, hmom, hcx, hcy]; ring
    rwa [hzero] at hsum
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hd s).differentiableAt)
    (fun s ↦ (hd s).deriv) t 0
  simpa using hconst

/-! ### Part 4: Direct Bernoulli pressure integration on the cylinder & § 5 teardrop loop -/

/-- **Direct Bernoulli pressure integration on a circular cylinder**:
for steady flow `w'(z) = u(1 - a²/z²) - iΓ/(2πz)` around the circle `|z| = a`, integrating
Bernoulli's pressure `p(θ) = p₀ - (ρ/2) ‖w'(a e^{iθ})‖²` directly around `[0, 2π]` gives
zero drag (`∫ (-p cos θ) a dθ = 0`) and exact Kutta–Zhukovsky lift
(`∫ (-p sin θ) a dθ = -ρ u Γ`). -/
theorem cylinder_pressure_force (ρ u a Γ p₀ : ℝ) (ha : a ≠ 0) :
    (∫ θ in (0 : ℝ)..2 * π,
      -(p₀ - (ρ / 2) * ‖cylComplexVel u a Γ (circleMap 0 a θ)‖ ^ 2) * Real.cos θ * a) = 0 ∧
    (∫ θ in (0 : ℝ)..2 * π,
      -(p₀ - (ρ / 2) * ‖cylComplexVel u a Γ (circleMap 0 a θ)‖ ^ 2) * Real.sin θ * a) =
      -ρ * u * Γ := by
  have hspeed : ∀ θ : ℝ,
      ‖cylComplexVel u a Γ (circleMap 0 a θ)‖ ^ 2 =
        (2 * u * Real.sin θ - Γ / (2 * π * a)) ^ 2 := by
    intro θ
    unfold cylComplexVel
    have hcm : circleMap 0 a θ = (a : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      simp [circleMap]
    rw [hcm]
    have hnorm_e : ‖Complex.exp ((θ : ℂ) * I)‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
    have hexp_ne : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have ha_ne : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hpi_ne : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfact :
        (u : ℂ) * (1 - (a : ℂ) ^ 2 / ((a : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ 2) -
          I * (Γ : ℂ) / (2 * (π : ℂ) * ((a : ℂ) * Complex.exp ((θ : ℂ) * I))) =
        (I * (Complex.exp ((θ : ℂ) * I))⁻¹) *
          (((2 * u * Real.sin θ - Γ / (2 * π * a) : ℝ) : ℂ)) := by
      have hsin : (2 : ℂ) * (Real.sin θ : ℂ) * I =
          Complex.exp ((θ : ℂ) * I) - (Complex.exp ((θ : ℂ) * I))⁻¹ := by
        rw [← Complex.exp_neg, show -((θ : ℂ) * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I]
        simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
        push_cast; ring
      have h1 : (1 : ℂ) - (a : ℂ) ^ 2 / ((a : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ 2 =
          (Complex.exp ((θ : ℂ) * I))⁻¹ *
            (Complex.exp ((θ : ℂ) * I) - (Complex.exp ((θ : ℂ) * I))⁻¹) := by
        field_simp [ha_ne, hexp_ne]
      rw [h1, ← hsin]
      push_cast
      field_simp [ha_ne, hpi_ne, hexp_ne]
    rw [hfact, norm_mul, norm_mul, Complex.norm_I, norm_inv, hnorm_e, inv_one, mul_one, one_mul,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp_rw [hspeed]
  have ic : (∫ θ in (0 : ℝ)..2 * π, Real.cos θ) = 0 := by
    rw [integral_cos]; simp
  have is : (∫ θ in (0 : ℝ)..2 * π, Real.sin θ) = 0 := by
    rw [integral_sin]; simp
  have isc : (∫ θ in (0 : ℝ)..2 * π, Real.sin θ * Real.cos θ) = 0 := by
    rw [integral_sin_mul_cos₁]; simp
  have is2c : (∫ θ in (0 : ℝ)..2 * π, Real.sin θ ^ 2 * Real.cos θ) = 0 := by
    rw [integral_sin_sq_mul_cos]; simp
  have is2 : (∫ θ in (0 : ℝ)..2 * π, Real.sin θ ^ 2) = π := by
    rw [integral_sin_sq]; simp
  have is3 : (∫ θ in (0 : ℝ)..2 * π, Real.sin θ ^ 3) = 0 := by
    rw [integral_sin_pow_three]; simp
  set C0 : ℝ := -p₀ * a + (ρ / 2) * (Γ / (2 * π * a)) ^ 2 * a
  set C1 : ℝ := -(ρ / 2) * (4 * u * (Γ / (2 * π * a))) * a
  set C2 : ℝ := (ρ / 2) * (4 * u ^ 2) * a
  constructor
  · have hfun : ∀ θ : ℝ,
        -(p₀ - (ρ / 2) * (2 * u * Real.sin θ - Γ / (2 * π * a)) ^ 2) * Real.cos θ * a =
        C0 * Real.cos θ + C1 * (Real.sin θ * Real.cos θ) + C2 * (Real.sin θ ^ 2 * Real.cos θ) := by
      intro θ; simp only [C0, C1, C2]; ring
    simp_rw [hfun]
    have i1 : IntervalIntegrable (fun θ ↦ C0 * Real.cos θ) volume 0 (2 * π) :=
      (Real.continuous_cos.const_mul C0).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ ↦ C1 * (Real.sin θ * Real.cos θ)) volume 0 (2 * π) :=
      ((Real.continuous_sin.mul Real.continuous_cos).const_mul C1).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun θ ↦ C2 * (Real.sin θ ^ 2 * Real.cos θ)) volume 0 (2 * π) :=
      (((Real.continuous_sin.pow 2).mul Real.continuous_cos).const_mul C2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ic, isc, is2c]
    ring
  · have hfun : ∀ θ : ℝ,
        -(p₀ - (ρ / 2) * (2 * u * Real.sin θ - Γ / (2 * π * a)) ^ 2) * Real.sin θ * a =
        C0 * Real.sin θ + C1 * Real.sin θ ^ 2 + C2 * Real.sin θ ^ 3 := by
      intro θ; simp only [C0, C1, C2]; ring
    simp_rw [hfun]
    have i1 : IntervalIntegrable (fun θ ↦ C0 * Real.sin θ) volume 0 (2 * π) :=
      (Real.continuous_sin.const_mul C0).intervalIntegrable _ _
    have i2 : IntervalIntegrable (fun θ ↦ C1 * Real.sin θ ^ 2) volume 0 (2 * π) :=
      ((Real.continuous_sin.pow 2).const_mul C1).intervalIntegrable _ _
    have i3 : IntervalIntegrable (fun θ ↦ C2 * Real.sin θ ^ 3) volume 0 (2 * π) :=
      ((Real.continuous_sin.pow 3).const_mul C2).intervalIntegrable _ _
    rw [intervalIntegral.integral_add (i1.add i2) i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, is, is2, is3]
    simp only [C1, mul_zero, zero_add, add_zero]
    have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
    field_simp [ha, hpi]
    ring

/-- **Stagnation-point condition on the circular cylinder**:
the surface tangential speed `2 u sin θ - Γ / (2πa)` vanishes at some angle `θ` on the cylinder
`|z| = a > 0` if and only if `|Γ| ≤ 4π a |u|`. -/
theorem cylinder_stagnation_iff (u a Γ : ℝ) (ha : 0 < a) :
    (∃ θ : ℝ, 2 * u * Real.sin θ - Γ / (2 * π * a) = 0) ↔ |Γ| ≤ 4 * π * a * |u| := by
  have h2pa : 0 < 2 * π * a := by positivity
  constructor
  · rintro ⟨θ, hθ⟩
    have heq : Γ = 4 * π * a * u * Real.sin θ := by
      have : Γ / (2 * π * a) = 2 * u * Real.sin θ := by linarith
      rw [div_eq_iff h2pa.ne'] at this
      linarith
    rw [heq, abs_mul, abs_mul, abs_mul, abs_mul,
      abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_of_pos Real.pi_pos, abs_of_pos ha]
    calc
      4 * π * a * |u| * |Real.sin θ| ≤ 4 * π * a * |u| * 1 := by
        gcongr; exact Real.abs_sin_le_one θ
      _ = 4 * π * a * |u| := mul_one _
  · intro hle
    by_cases hu : u = 0
    · subst hu
      simp only [abs_zero, mul_zero, abs_nonpos_iff] at hle
      exact ⟨0, by simp [hle]⟩
    · set s : ℝ := Γ / (4 * π * a * u)
      have hs : |s| ≤ 1 := by
        rw [abs_div, abs_mul, abs_mul, abs_mul,
          abs_of_pos (show (0 : ℝ) < 4 by norm_num), abs_of_pos Real.pi_pos, abs_of_pos ha]
        exact (div_le_one (by positivity)).mpr hle
      have ⟨hs1, hs2⟩ := abs_le.mp hs
      refine ⟨Real.arcsin s, ?_⟩
      rw [Real.sin_arcsin hs1 hs2]
      simp only [s]
      field_simp [hu, ha.ne', Real.pi_ne_zero]
      ring

/-- **§ 5, Eqs. (21)–(22), (24) — Single attached vortex at `(0, y₁)`**:
the origin `(0, 0)` is a stagnation point of the single-vortex flow iff `k = -π u y₁`, in which
case Zhukovsky's lift formula gives `P_y = -2ρ k u = 2ρπ y₁ u²`. -/
theorem teardrop_stagnation_condition (ρ u y₁ k : ℝ) (hy₁ : y₁ ≠ 0) :
    (u - (k / π) * ((0 - y₁) / (0 ^ 2 + (0 - y₁) ^ 2)) = 0 ↔ k = -π * u * y₁) ∧
    (k = -π * u * y₁ → -2 * ρ * k * u = 2 * ρ * π * y₁ * u ^ 2) := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  constructor
  · constructor
    · intro h
      have h1 : u * π * y₁ ^ 2 + k * y₁ = 0 := by
        field_simp [hpi, hy₁] at h
        linarith
      have h2 : y₁ * (u * π * y₁ + k) = 0 := by linarith
      have h3 : u * π * y₁ + k = 0 := (mul_eq_zero.mp h2).resolve_left hy₁
      linarith
    · intro hk
      subst hk
      field_simp [hpi, hy₁]
      ring
  · intro hk
    subst hk
    ring

/-- **§ 5, pp. 59–60, Eqs. (25)–(27) — Direct verification of Zhukovsky's teardrop loop integral**:
with `y₁ > 0` and loop height `y₂` satisfying `y₂ / y₁ = 1 + exp(-y₂ / y₁)`, the substitution
`t = (y/y₁ - 1) exp(y/y₁)` evaluates the direct pressure integral along the loop to
`4ρ u² y₁ ∫_{-1}^{1} √(1 - t²) dt = 2ρ u² y₁ π`. -/
theorem teardrop_loop_direct_integral (ρ u y₁ y₂ : ℝ)
    (hy₂ : y₂ / y₁ = 1 + Real.exp (-(y₂ / y₁))) :
    4 * ρ * u ^ 2 * y₁ *
      (∫ y in (0 : ℝ)..y₂,
        Real.exp (y / y₁) * (y / y₁) *
          Real.sqrt (1 - ((y / y₁ - 1) * Real.exp (y / y₁)) ^ 2) * (1 / y₁)) =
      2 * ρ * u ^ 2 * y₁ * π := by
  set φ : ℝ → ℝ := fun y ↦ (y / y₁ - 1) * Real.exp (y / y₁)
  set φ' : ℝ → ℝ := fun y ↦ Real.exp (y / y₁) * (y / y₁) * (1 / y₁)
  have hderiv : ∀ y ∈ Set.uIcc 0 y₂, HasDerivAt φ (φ' y) y := by
    intro y _
    have h1 : HasDerivAt (fun s : ℝ ↦ s / y₁ - 1) (1 / y₁) y := by
      simpa using ((hasDerivAt_id y).div_const y₁).sub_const 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s / y₁)) (Real.exp (y / y₁) * (1 / y₁)) y := by
      have := ((hasDerivAt_id y).div_const y₁).exp
      simpa using this
    convert h1.mul h2 using 1
    simp only [φ']
    ring
  have hcont_φ' : ContinuousOn φ' (Set.uIcc 0 y₂) := by
    refine Continuous.continuousOn ?_
    exact ((Real.continuous_exp.comp (continuous_id.div_const y₁)).mul
      (continuous_id.div_const y₁)).mul continuous_const
  have hcont_g : Continuous (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))
  have hsub := intervalIntegral.integral_comp_mul_deriv hderiv hcont_φ' hcont_g
  dsimp only [Function.comp_def] at hsub
  have hφ0 : φ 0 = -1 := by simp [φ]
  have hφ2 : φ y₂ = 1 := by
    simp only [φ]
    have h1 : y₂ / y₁ - 1 = Real.exp (-(y₂ / y₁)) := by linarith
    rw [h1, ← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hrew :
      (∫ y in (0 : ℝ)..y₂,
        Real.exp (y / y₁) * (y / y₁) *
          Real.sqrt (1 - ((y / y₁ - 1) * Real.exp (y / y₁)) ^ 2) * (1 / y₁)) =
      ∫ y in (0 : ℝ)..y₂, Real.sqrt (1 - (φ y) ^ 2) * φ' y := by
    refine intervalIntegral.integral_congr fun y _ ↦ ?_
    simp only [φ, φ']; ring
  rw [hrew, hsub, hφ0, hφ2, integral_sqrt_one_sub_sq]
  ring

/-- **§ 5, p. 60 — Bound on the teardrop loop height**:
if `y₂ / y₁ = 1 + exp(-y₂ / y₁)`, then `1 < y₂/y₁ < 1 + e⁻¹ < 3/2`. -/
theorem teardrop_loop_height_bound (y₁ y₂ : ℝ)
    (hy₂ : y₂ / y₁ = 1 + Real.exp (-(y₂ / y₁))) :
    1 < y₂ / y₁ ∧ y₂ / y₁ < 1 + (Real.exp 1)⁻¹ ∧ y₂ / y₁ < 3 / 2 := by
  have hgt1 : 1 < y₂ / y₁ := by linarith [Real.exp_pos (-(y₂ / y₁))]
  have hlt_e : y₂ / y₁ < 1 + (Real.exp 1)⁻¹ := by
    rw [hy₂, ← Real.exp_neg]
    have : Real.exp (-(y₂ / y₁)) < Real.exp (-1) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have hinv : (Real.exp 1)⁻¹ < 1 / 2 := by
    rw [inv_eq_one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) he_gt2
  exact ⟨hgt1, hlt_e, by linarith⟩

/-- **§ 5, Eqs. (28)–(30), pp. 61–62 — Circular trajectory of the falling rotating plate**:
with radius `α = 3m / (4πρ y₁)` (Eq. (29)), the circular arc `ξ(θ) = α(1 - cos θ)`,
`η(θ) = α sin θ` satisfies `(ξ - α)² + η² = α²` (Eq. (30)), the vis-viva + lift normal
force balance `2πρ y₁ u² = m u² / α + m g (dξ/ds)` with `u² = 2gη` (Eq. (28)), and
Zhukovsky's slope equation `(dη/dξ)² = α²/η² - 1` (p. 62). -/
theorem falling_plate_circular_trajectory (ρ y₁ m g θ α ξ η u_sq : ℝ)
    (hρ : ρ ≠ 0) (hy₁ : y₁ ≠ 0) (hm : m ≠ 0) (hsin : Real.sin θ ≠ 0)
    (hα : α = 3 * m / (4 * π * ρ * y₁))
    (hξ : ξ = α * (1 - Real.cos θ))
    (hη : η = α * Real.sin θ)
    (hu : u_sq = 2 * g * η) :
    (ξ - α) ^ 2 + η ^ 2 = α ^ 2 ∧
    2 * π * ρ * y₁ * u_sq = m * u_sq / α + m * g * Real.sin θ ∧
    (Real.cos θ / Real.sin θ) ^ 2 = α ^ 2 / η ^ 2 - 1 := by
  subst hα; subst hξ; subst hη; subst hu
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hα' : 3 * m / (4 * π * ρ * y₁) ≠ 0 := by
    refine div_ne_zero (mul_ne_zero (by norm_num) hm) ?_
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) hρ) hy₁
  refine ⟨?_, ?_, ?_⟩
  · have hcs := Real.cos_sq_add_sin_sq θ
    calc
      (3 * m / (4 * π * ρ * y₁) * (1 - Real.cos θ) - 3 * m / (4 * π * ρ * y₁)) ^ 2 +
          (3 * m / (4 * π * ρ * y₁) * Real.sin θ) ^ 2
          = (3 * m / (4 * π * ρ * y₁)) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (3 * m / (4 * π * ρ * y₁)) ^ 2 := by rw [hcs, mul_one]
  · field_simp [hpi, hρ, hy₁, hm]
    ring
  · have hcs := Real.cos_sq_add_sin_sq θ
    field_simp [hα', hsin]
    linarith

/-! ### Part 5: Zhukovsky's § 6 flat plate with twin attached vortices (Eqs. (35)–(40)) -/

/-- **§ 6, Eqs. (35)–(36) — Algebraic reduction of the twin-vortex plate velocity**:
when the finiteness condition at the plate edges `u = (ki/π)(1/w₁ - 1/w₂)` (Eq. (35), with
`w = √(a² + z²)` and `w_j = √(a² + z_j²)`) holds, the complex velocity Eq. (32) simplifies
identically to Eq. (36). -/
theorem plate_twin_vortex_reduction (u k : ℝ) (z w w₁ w₂ : ℂ)
    (hw : w ≠ 0) (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) (h1 : w - w₁ ≠ 0) (h2 : w - w₂ ≠ 0)
    (hfin : (u : ℂ) = (k : ℂ) * I / (π : ℂ) * (1 / w₁ - 1 / w₂)) :
    ((u : ℂ) + (k : ℂ) * I / (π : ℂ) * (1 / (w - w₁) - 1 / (w - w₂))) * (z / w) =
      (k : ℂ) * I / (π : ℂ) * (1 / (w₁ * (w - w₁)) - 1 / (w₂ * (w - w₂))) * z := by
  rw [hfin]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hw, hw₁, hw₂, h1, h2, hpi]
  ring

/-- **§ 6, p. 66 — Velocity at the plate edge `A` (`z = a i`, `w = 0`)**:
evaluating Eq. (36) at `z = a i` with `z₁ = m + n i`, `z₂ = m - n i` gives
`∂f/∂x = 0` and `∂f/∂y = 4 k a m n / (π ((a² + m² - n²)² + 4 m² n²))`.
(In the 1937 PSS print on p. 66, the factor `π` in the denominator of the final fraction was
typographically omitted.) -/
theorem plate_edge_velocity (k a m n : ℝ) (z₁ z₂ w'A : ℂ)
    (hden : (a ^ 2 + m ^ 2 - n ^ 2) ^ 2 + 4 * m ^ 2 * n ^ 2 ≠ 0)
    (hz₁ : z₁ = (m : ℂ) + (n : ℂ) * I)
    (hz₂ : z₂ = (m : ℂ) - (n : ℂ) * I)
    (hw' : w'A = (k : ℂ) * I / (π : ℂ) *
        (1 / (-((a : ℂ) ^ 2 + z₁ ^ 2)) - 1 / (-((a : ℂ) ^ 2 + z₂ ^ 2))) * ((a : ℂ) * I)) :
    w'A.re = 0 ∧
    -w'A.im = 4 * k * a * m * n / (π * ((a ^ 2 + m ^ 2 - n ^ 2) ^ 2 + 4 * m ^ 2 * n ^ 2)) := by
  subst hz₁; subst hz₂; subst hw'
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  set z₁ : ℂ := (m : ℂ) + (n : ℂ) * I
  set z₂ : ℂ := (m : ℂ) - (n : ℂ) * I
  have hz12 : ((a : ℂ) ^ 2 + z₁ ^ 2) * ((a : ℂ) ^ 2 + z₂ ^ 2) =
      (((a ^ 2 + m ^ 2 - n ^ 2) ^ 2 + 4 * m ^ 2 * n ^ 2 : ℝ) : ℂ) := by
    simp only [z₁, z₂]
    push_cast
    ring_nf
    simp [Complex.I_sq]
    ring
  have hprod_ne : ((a : ℂ) ^ 2 + z₁ ^ 2) * ((a : ℂ) ^ 2 + z₂ ^ 2) ≠ 0 := by
    rw [hz12]
    exact Complex.ofReal_ne_zero.mpr hden
  have h1_ne : (a : ℂ) ^ 2 + z₁ ^ 2 ≠ 0 := left_ne_zero_of_mul hprod_ne
  have h2_ne : (a : ℂ) ^ 2 + z₂ ^ 2 ≠ 0 := right_ne_zero_of_mul hprod_ne
  set r : ℝ := 4 * k * a * m * n / (π * ((a ^ 2 + m ^ 2 - n ^ 2) ^ 2 + 4 * m ^ 2 * n ^ 2))
  have hval :
      (k : ℂ) * I / (π : ℂ) *
        (1 / (-((a : ℂ) ^ 2 + z₁ ^ 2)) - 1 / (-((a : ℂ) ^ 2 + z₂ ^ 2))) * ((a : ℂ) * I) =
      -I * (r : ℂ) := by
    have hnum : -((a : ℂ) ^ 2 + z₂ ^ 2) + ((a : ℂ) ^ 2 + z₁ ^ 2) =
        (4 : ℂ) * (m : ℂ) * (n : ℂ) * I := by
      simp only [z₁, z₂]; ring_nf
    have hsub : 1 / (-((a : ℂ) ^ 2 + z₁ ^ 2)) - 1 / (-((a : ℂ) ^ 2 + z₂ ^ 2)) =
        ((4 : ℂ) * (m : ℂ) * (n : ℂ) * I) /
          (((a ^ 2 + m ^ 2 - n ^ 2) ^ 2 + 4 * m ^ 2 * n ^ 2 : ℝ) : ℂ) := by
      rw [← hz12]
      field_simp [h1_ne, h2_ne]
      linear_combination hnum
    rw [hsub]
    have hdenC : (((a ^ 2 + m ^ 2 - n ^ 2) ^ 2 + 4 * m ^ 2 * n ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr hden
    simp only [r]
    push_cast
    field_simp [hpi, hdenC]
    ring_nf
    simp [Complex.I_sq]
  rw [hval]
  simp only [Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  constructor <;> ring

/-- **§ 6, Eqs. (35), (39)–(40) — Drag force on the flat plate with twin attached vortices**:
from Eq. (35) with `√(a² + z₁²) = M + N i` and `√(a² + z₂²) = M - N i`, we obtain
`u = (2k/π) N / (M² + N²)`, and substituting `k = π u (M² + N²) / (2N)` into Eq. (39)
`R = (2 k² / (π N)) ((Mn + Nm) / (M² + N²)) ρ` yields Eq. (40)
`R = (π / 2) ((Mn + Nm)(M² + N²) / N³) ρ u²`.
(In Eq. (40) on p. 69, the fluid density factor `ρ` was typographically omitted.) -/
theorem plate_drag_formula (ρ u k m n M N : ℝ) (hN : N ≠ 0) (hMN : M ^ 2 + N ^ 2 ≠ 0)
    (h35 : (u : ℂ) = (k : ℂ) * I / (π : ℂ) *
      (1 / ((M : ℂ) + (N : ℂ) * I) - 1 / ((M : ℂ) - (N : ℂ) * I))) :
    u = (2 * k / π) * (N / (M ^ 2 + N ^ 2)) ∧
    (2 * k ^ 2 / (π * N)) * ((M * n + N * m) / (M ^ 2 + N ^ 2)) * ρ =
      (π / 2) * ((M * n + N * m) * (M ^ 2 + N ^ 2) / N ^ 3) * ρ * u ^ 2 := by
  have hpi : (π : ℝ) ≠ 0 := Real.pi_ne_zero
  have hpiC : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi
  have hprod : ((M : ℂ) + (N : ℂ) * I) * ((M : ℂ) - (N : ℂ) * I) = ((M ^ 2 + N ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; simp [Complex.I_sq]
  have hprod_ne : ((M : ℂ) + (N : ℂ) * I) * ((M : ℂ) - (N : ℂ) * I) ≠ 0 := by
    rw [hprod]; exact Complex.ofReal_ne_zero.mpr hMN
  have h1_ne : (M : ℂ) + (N : ℂ) * I ≠ 0 := left_ne_zero_of_mul hprod_ne
  have h2_ne : (M : ℂ) - (N : ℂ) * I ≠ 0 := right_ne_zero_of_mul hprod_ne
  have huC : (u : ℂ) = (((2 * k / π) * (N / (M ^ 2 + N ^ 2)) : ℝ) : ℂ) := by
    rw [h35]
    have hsub : 1 / ((M : ℂ) + (N : ℂ) * I) - 1 / ((M : ℂ) - (N : ℂ) * I) =
        (-2 * (N : ℂ) * I) / ((M ^ 2 + N ^ 2 : ℝ) : ℂ) := by
      rw [← hprod]
      field_simp [h1_ne, h2_ne]
      ring
    rw [hsub]
    have hMNC : ((M ^ 2 + N ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hMN
    push_cast
    field_simp [hpiC, hMNC]
    ring_nf
    simp [Complex.I_sq]
  have hu : u = (2 * k / π) * (N / (M ^ 2 + N ^ 2)) := Complex.ofReal_injective huC
  refine ⟨hu, ?_⟩
  rw [hu]
  field_simp [hpi, hN, hMN]

end SovietLean.Zhukovsky1906
