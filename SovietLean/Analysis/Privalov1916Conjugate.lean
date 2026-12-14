module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Analysis.PSeries

/-!
# Privalov (1916), *Sur les fonctions conjuguées*

Entry: `entries/analysis/1916-privalov-conjugate-functions/`.

I. I. Privalov's four-page note in the *Bulletin de la Société Mathématique de France*
(t. 44, 1916, pp. 100–103; signed "I. Priwaloff") refines Fatou's 1906 theorem on harmonic
conjugates on the unit disk by proving **Privalov's theorem**:

> *Si la fonction `f(θ)` satisfait à une condition de Lipschitz à exposant `α ≠ 1`,*
> *(L) `|f(θ + δ) - f(θ)| < K |δ|^α`,*
> *la fonction conjuguée `g(θ)` satisfait à une condition de même forme, l'exposant ayant la même
> valeur `α`. Si `f(θ)` est à nombres dérivés bornés, c'est-à-dire si `α = 1`, la fonction `g(θ)`
> satisfait à une condition de Lipschitz d'exposant aussi voisin qu'on voudra de `1`.*

Privalov starts from Fatou's singular integral formula on the unit circle (p. 100),
`g(θ) = -(1 / (2π)) ∫_{-π}^{π} [f(t) - f(θ)] cot((t - θ) / 2) dt`,
splits the difference `g(θ + Δθ) - g(θ)` (Eq. (1)) using the trigonometric decomposition (Eq. (2))
with cutoff `ε = 3 |Δθ|` (pp. 101–102), observes that `α > 1` forces `f` to be constant
(Footnote (1), p. 101), establishes both the `0 < α < 1` bound `O(|Δθ|^α)` and the `α = 1`
logarithmic modulus `C₁' |Δθ| log(1 / |Δθ|) + C₂ |Δθ| < C |Δθ|^{1-η}` (p. 102), and concludes
with an explicit counterexample family `f(θ) = ∑_{n=1}^∞ (a_n / n²) cos(nθ)` with `a_n ↓ 0` and
`∑ a_n / n = +∞` showing that `α = 1` is not preserved (pp. 102–103).

## Formal version

| Paper | Lean | Status |
|---|---|---|
| Poisson kernel positivity (`P_r > 0`) | `poissonKernel_pos` | proved |
| Poisson kernel normalization (`∫ P_r = 2π`) | `integral_poissonKernel` | proved |
| Conjugate Poisson kernel (`∫ Q_r = 0`) | `integral_conjPoissonKernel` | proved |
| Complex Schwarz kernel (`P_r + i Q_r`) | `schwarzKernel_eq` | proved |
| Fatou rate `O((1 - r)^α)` (p. 100) | `conjPoissonIntegral_sub_conjugateFunction_bound` | proved |
| Fatou limit `v(r, θ) → g(θ)` (p. 100) | `conjPoissonIntegral_tendsto_conjugateFunction` | proved |
| Periodicity of `g` | `conjugateFunction_periodic` | proved |
| Footnote (1) (p. 101): `α > 1 ⇒ f` constant | `const_of_holder_gt_one` | proved |
| Eq. (2) (p. 101): integrand splitting | `privalov_integrand_identity` | proved |
| p. 102: second term of (2) integrates to `0` | `integral_cot_outer_eq_zero` | proved |
| Main theorem, `0 < α < 1` (pp. 100, 102) | `privalov_theorem_holder` | proved |
| Main theorem, `α = 1`, log bound (p. 102) | `privalov_theorem_lipschitz_log` | proved |
| Main theorem, `α = 1`, `Lip_{1-η}` (p. 102) | `privalov_theorem_lipschitz_holder` | proved |
| Counterexample: uniform limit `f'` (p. 102) | `counterexampleFDeriv_tendstoUniformly` | proved |
| Counterexample: `f` is `C¹` (p. 102) | `counterexampleF_hasDerivAt` | proved |
| Counterexample: `f ∈ Lip₁` (p. 102) | `counterexampleF_lipschitz` | proved |
| Counterexample: exact conjugate `g` (p. 102) | `counterexample_conjugateFunction_eq` | proved |
| Counterexample: `g ∉ Lip₁` (pp. 102–103) | `counterexample_conjugate_not_lipschitz` | proved |
| Explicit `Lip₁` function with `g ∉ Lip₁` | `exists_lipschitz_conjugate_not_lipschitz` | proved |

How the formal statements match the paper:

* **Circle functions.** Functions on the circumference of the unit circle `C` are modeled as
  `2π`-periodic functions `f : ℝ → ℝ` (`Function.Periodic f (2 * Real.pi)`).
* **Condition `(L)`.** The paper writes strict inequality `|f(θ + δ) - f(θ)| < K |δ|^α`
  (implicitly for `δ ≠ 0`). We use the standard non-strict `≤ K * |δ| ^ α`, which holds at
  `δ = 0` as well and is equivalent up to enlarging `K`.
* **Cotangent.** We define `cot x = cos x / sin x`, proved equal to `(Real.tan x)⁻¹` everywhere
  (`cot_eq_tan_inv`), avoiding spurious discontinuities at odd multiples of `π / 2`.
* **Periodicity shift in Eq. (1).** Privalov splits `[-π, π]` at `θ ± ε` while implicitly centering
  the period interval at `θ` so that `|sin((t - θ) / 2)|` is bounded below by `c |t - θ|`. We
  make this rotation-invariance step explicit via `conjugateFunction_eq_centered`, obtaining
  global constants valid for all `θ, Δ ∈ ℝ`.
* **Sign in the counterexample (p. 102).** With Fatou's formula
  `g(θ) = -(1 / (2π)) ∫ [f(t) - f(θ)] cot((t - θ) / 2) dt`, the conjugate of `cos(nθ)` is
  `+sin(nθ)` (`conjugateFunction_cos_nat`), so the conjugate of `∑ (a_n / n²) cos(nθ)` is
  `+∑ (a_n / n²) sin(nθ)` (`counterexample_conjugateFunction_eq`), whereas p. 102 prints a
  leading minus sign (and then drops it on p. 103). This sign does not affect Lipschitzness.
* **Conditional convergence of `f'`.** Because `∑ a_n / n = +∞`, the derivative sine series on
  p. 102 converges uniformly but only conditionally, so `counterexampleFDeriv` is defined as the
  ordered limit of partial sums (`limUnder atTop`) rather than an unconditional `tsum`.
-/

@[expose] public section

open MeasureTheory Filter Set Real
open scoped Topology

namespace SovietLean.Privalov1916

/-! ### Part 1: Cotangent, Poisson kernel, Conjugate Poisson kernel, and Schwarz kernel -/

/-- Cotangent function `cot x = cos x / sin x`. Agreeing with `(tan x)⁻¹` everywhere on `ℝ`
(taking `0` at multiples of `π`), this form avoids spurious discontinuities at odd multiples of
`π / 2`. -/
noncomputable def cot (x : ℝ) : ℝ := Real.cos x / Real.sin x

theorem cot_eq_tan_inv (x : ℝ) : cot x = (Real.tan x)⁻¹ := by
  rw [cot, Real.tan_eq_sin_div_cos, inv_div]

theorem cot_neg (x : ℝ) : cot (-x) = -cot x := by
  simp [cot, Real.cos_neg, Real.sin_neg, div_neg]

theorem cot_add_pi (x : ℝ) : cot (x + Real.pi) = cot x := by
  simp [cot, Real.cos_add_pi, Real.sin_add_pi]

theorem cot_half_periodic : Function.Periodic (fun t ↦ cot (t / 2)) (2 * Real.pi) := by
  intro t
  dsimp only
  have h : (t + 2 * Real.pi) / 2 = t / 2 + Real.pi := by ring
  rw [h, cot_add_pi]

lemma measurable_cot : Measurable cot :=
  Real.continuous_cos.measurable.div Real.continuous_sin.measurable

/-- The Poisson kernel `P_r(θ) = (1 - r²) / (1 - 2r cos θ + r²)` on the unit disk (`0 ≤ r < 1`). -/
noncomputable def poissonKernel (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- The conjugate Poisson kernel `Q_r(θ) = (2r sin θ) / (1 - 2r cos θ + r²)`. -/
noncomputable def conjPoissonKernel (r θ : ℝ) : ℝ :=
  (2 * r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2)

/-- Exact rewriting of the Poisson denominator:
`1 - 2r cos θ + r² = (1 - r)² + 4r sin²(θ / 2)`. -/
theorem poissonDenom_eq (r θ : ℝ) :
    1 - 2 * r * Real.cos θ + r ^ 2 = (1 - r) ^ 2 + 4 * r * (Real.sin (θ / 2)) ^ 2 := by
  have hcos : Real.cos θ = 1 - 2 * (Real.sin (θ / 2)) ^ 2 := by
    have := Real.cos_two_mul' (θ / 2)
    have h1 : 2 * (θ / 2) = θ := by ring
    rw [h1] at this
    have h2 := Real.sin_sq_add_cos_sq (θ / 2)
    linarith
  rw [hcos]
  ring

theorem poissonDenom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  rw [poissonDenom_eq]
  have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 ≤ 4 * r * (Real.sin (θ / 2)) ^ 2 := by positivity
  linarith

/-- Positivity of the Poisson kernel `P_r(θ) > 0` for `0 ≤ r < 1`. -/
theorem poissonKernel_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < poissonKernel r θ := by
  unfold poissonKernel
  apply div_pos
  · nlinarith
  · exact poissonDenom_pos hr0 hr1 θ

theorem poissonKernel_periodic (r : ℝ) :
    Function.Periodic (poissonKernel r) (2 * Real.pi) := by
  intro θ
  simp [poissonKernel, Real.cos_add_two_pi]

theorem conjPoissonKernel_periodic (r : ℝ) :
    Function.Periodic (conjPoissonKernel r) (2 * Real.pi) := by
  intro θ
  simp [conjPoissonKernel, Real.sin_add_two_pi, Real.cos_add_two_pi]

theorem conjPoissonKernel_neg (r θ : ℝ) :
    conjPoissonKernel r (-θ) = -conjPoissonKernel r θ := by
  simp [conjPoissonKernel, Real.sin_neg, Real.cos_neg, neg_div]

theorem continuous_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (poissonKernel r) := by
  unfold poissonKernel
  refine continuous_const.div ?_ fun θ ↦ (poissonDenom_pos hr0 hr1 θ).ne'
  fun_prop

theorem continuous_conjPoissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (conjPoissonKernel r) := by
  unfold conjPoissonKernel
  refine (continuous_const.mul Real.continuous_sin).div ?_ fun θ ↦
    (poissonDenom_pos hr0 hr1 θ).ne'
  fun_prop

/-- The complex Schwarz kernel identity:
`(1 + r e^{iθ}) / (1 - r e^{iθ}) = P_r(θ) + i Q_r(θ)` for `0 ≤ r < 1`. -/
theorem schwarzKernel_eq {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    (1 + (r : ℂ) * Complex.exp (Complex.I * θ)) /
      (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) =
    (poissonKernel r θ : ℂ) + Complex.I * (conjPoissonKernel r θ : ℂ) := by
  have hden : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := (poissonDenom_pos hr0 hr1 θ).ne'
  have hdenC : (1 - 2 * (r : ℂ) * (Real.cos θ : ℂ) + (r : ℂ) ^ 2) ≠ 0 := by
    exact_mod_cast hden
  have hexp : Complex.exp (Complex.I * θ) = (Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ) := by
    rw [mul_comm, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]
  have h1 : (1 : ℂ) - (r : ℂ) * Complex.exp (Complex.I * θ) ≠ 0 := by
    intro h
    have hnorm : ‖(r : ℂ) * Complex.exp (Complex.I * θ)‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
        mul_comm Complex.I (θ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
    have h2 : (r : ℂ) * Complex.exp (Complex.I * θ) = 1 := (sub_eq_zero.mp h).symm
    rw [h2, norm_one] at hnorm
    linarith
  rw [div_eq_iff h1, poissonKernel, conjPoissonKernel, hexp]
  simp only [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
    Complex.ofReal_pow, Complex.ofReal_one, Complex.ofReal_ofNat]
  apply mul_right_cancel₀ hdenC
  have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  have hmul : ((1 - (r : ℂ) ^ 2) / (1 - 2 * (r : ℂ) * (Real.cos θ : ℂ) + (r : ℂ) ^ 2) +
      Complex.I * (2 * (r : ℂ) * (Real.sin θ : ℂ) /
        (1 - 2 * (r : ℂ) * (Real.cos θ : ℂ) + (r : ℂ) ^ 2))) *
      (1 - (r : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) *
      (1 - 2 * (r : ℂ) * (Real.cos θ : ℂ) + (r : ℂ) ^ 2) =
      ((1 - (r : ℂ) ^ 2) + Complex.I * (2 * (r : ℂ) * (Real.sin θ : ℂ))) *
      (1 - (r : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) := by
    have hadd : (1 - (r : ℂ) ^ 2) / (1 - 2 * (r : ℂ) * (Real.cos θ : ℂ) + (r : ℂ) ^ 2) +
        Complex.I * (2 * (r : ℂ) * (Real.sin θ : ℂ) /
          (1 - 2 * (r : ℂ) * (Real.cos θ : ℂ) + (r : ℂ) ^ 2)) =
        ((1 - (r : ℂ) ^ 2) + Complex.I * (2 * (r : ℂ) * (Real.sin θ : ℂ))) /
          (1 - 2 * (r : ℂ) * (Real.cos θ : ℂ) + (r : ℂ) ^ 2) := by
      rw [← mul_div_assoc, ← add_div]
    rw [hadd, mul_right_comm, div_mul_cancel₀ _ hdenC]
  rw [hmul]
  linear_combination -2 * (r : ℂ) ^ 2 * hsc + 2 * (r : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 * hI

/-- The integral of the conjugate Poisson kernel over `[-π, π]` vanishes by oddness. -/
theorem integral_conjPoissonKernel (r : ℝ) :
    ∫ θ in (-Real.pi)..Real.pi, conjPoissonKernel r θ = 0 := by
  have h : ∫ θ in (-Real.pi)..Real.pi, conjPoissonKernel r (-θ) =
      ∫ θ in (-Real.pi)..Real.pi, conjPoissonKernel r θ := by
    rw [intervalIntegral.integral_comp_neg]
    simp
  have h2 : ∫ θ in (-Real.pi)..Real.pi, conjPoissonKernel r (-θ) =
      -(∫ θ in (-Real.pi)..Real.pi, conjPoissonKernel r θ) := by
    simp_rw [conjPoissonKernel_neg, intervalIntegral.integral_neg]
  linarith

/-- Normalization of the Poisson kernel: `(1 / (2π)) ∫_{-π}^{π} P_r(θ) dθ = 1` for `0 ≤ r < 1`. -/
theorem integral_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, poissonKernel r θ = 1 := by
  set a : ℝ := (1 + r) / (1 - r)
  have hr1' : 0 < 1 - r := by linarith
  have ha : 0 < a := div_pos (by linarith) hr1'
  let F : ℝ → ℝ := fun θ ↦ 2 * Real.arctan (a * Real.tan (θ / 2))
  have hderiv : ∀ θ, -Real.pi < θ → θ < Real.pi → HasDerivAt F (poissonKernel r θ) θ := by
    intro θ hθ1 hθ2
    have hcos : Real.cos (θ / 2) ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
    have h1 : HasDerivAt (fun x ↦ x / 2) (1 / 2) θ := (hasDerivAt_id θ).div_const 2
    have h2 : HasDerivAt (fun x ↦ Real.tan (x / 2)) (1 / Real.cos (θ / 2) ^ 2 * (1 / 2)) θ := by
      simpa [Function.comp_def] using (Real.hasDerivAt_tan hcos).comp θ h1
    have h3 : HasDerivAt (fun x ↦ a * Real.tan (x / 2))
        (a * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))) θ := h2.const_mul a
    have h4 : HasDerivAt F (2 * ((1 + (a * Real.tan (θ / 2)) ^ 2)⁻¹ *
        (a * (1 / Real.cos (θ / 2) ^ 2 * (1 / 2))))) θ := by
      simpa [F, Function.comp_def] using
        ((Real.hasDerivAt_arctan (a * Real.tan (θ / 2))).comp θ h3).const_mul 2
    convert h4 using 1
    have hden : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := (poissonDenom_pos hr0 hr1 θ).ne'
    have hdouble : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul' (θ / 2)
      have h : 2 * (θ / 2) = θ := by ring
      rw [h] at this
      have hsc := Real.sin_sq_add_cos_sq (θ / 2)
      linarith
    have hsc : Real.sin (θ / 2) ^ 2 + Real.cos (θ / 2) ^ 2 = 1 := Real.sin_sq_add_cos_sq (θ / 2)
    have hden' : 1 - 2 * r * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) + r ^ 2 ≠ 0 := by
      rwa [← hdouble]
    have hden2 : (1 - r) ^ 2 * Real.cos (θ / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (θ / 2) ^ 2 =
        1 - 2 * r * (Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2) + r ^ 2 := by
      linear_combination (1 + r ^ 2) * hsc
    rw [poissonKernel, hdouble, Real.tan_eq_sin_div_cos]
    simp only [a]
    have hcos2 : Real.cos (θ / 2) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    have h1r2 : (1 - r) ^ 2 ≠ 0 := pow_ne_zero 2 hr1'.ne'
    have hdenom_eq : 1 + ((1 + r) / (1 - r) * (Real.sin (θ / 2) / Real.cos (θ / 2))) ^ 2 =
        ((1 - r) ^ 2 * Real.cos (θ / 2) ^ 2 + (1 + r) ^ 2 * Real.sin (θ / 2) ^ 2) /
          ((1 - r) ^ 2 * Real.cos (θ / 2) ^ 2) := by
      rw [mul_pow, div_pow, div_pow, ← mul_div_mul_comm,
        one_add_div (mul_ne_zero h1r2 hcos2)]
    rw [hdenom_eq, hden2, inv_div]
    field_simp [hden', hcos, hr1'.ne']
    ring
  have hsub : ∀ b, 0 < b → b < Real.pi →
      ∫ θ in (-b)..b, poissonKernel r θ = 4 * Real.arctan (a * Real.tan (b / 2)) := by
    intro b hb0 hbpi
    have hint : IntervalIntegrable (poissonKernel r) volume (-b) b :=
      (continuous_poissonKernel hr0 hr1).intervalIntegrable _ _
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := poissonKernel r)
      (a := -b) (b := b)
      (fun θ hθ ↦ by
        rw [Set.uIcc_of_le (by linarith)] at hθ
        exact hderiv θ (by linarith [hθ.1]) (by linarith [hθ.2]))
      hint
    rw [hftc]
    dsimp only [F]
    have hneg : (-b) / 2 = -(b / 2) := by ring
    rw [hneg, Real.tan_neg, mul_neg, Real.arctan_neg]
    ring
  have hcont_int : Continuous (fun b : ℝ ↦ ∫ θ in (-b)..b, poissonKernel r θ) := by
    have h1 : Continuous (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..b, poissonKernel r θ) :=
      intervalIntegral.continuous_primitive (μ := volume) (fun a b ↦
        (continuous_poissonKernel hr0 hr1).intervalIntegrable a b) 0
    have h2 : Continuous (fun b : ℝ ↦ ∫ θ in (0 : ℝ)..(-b), poissonKernel r θ) :=
      h1.comp continuous_neg
    have heq : (fun b : ℝ ↦ ∫ θ in (-b)..b, poissonKernel r θ) =
        fun b ↦ (∫ θ in (0 : ℝ)..b, poissonKernel r θ) -
          (∫ θ in (0 : ℝ)..(-b), poissonKernel r θ) := by
      ext b
      have := intervalIntegral.integral_add_adjacent_intervals
        ((continuous_poissonKernel hr0 hr1).intervalIntegrable (μ := volume) (-b) 0)
        ((continuous_poissonKernel hr0 hr1).intervalIntegrable (μ := volume) 0 b)
      rw [intervalIntegral.integral_symm 0 (-b)] at this
      linarith
    rw [heq]
    exact h1.sub h2
  have hlim_lhs : Tendsto (fun b : ℝ ↦ ∫ θ in (-b)..b, poissonKernel r θ)
      (𝓝[<] Real.pi) (𝓝 (∫ θ in (-Real.pi)..Real.pi, poissonKernel r θ)) :=
    (hcont_int.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hlim_rhs : Tendsto (fun b : ℝ ↦ 4 * Real.arctan (a * Real.tan (b / 2)))
      (𝓝[<] Real.pi) (𝓝 (2 * Real.pi)) := by
    have hdiv : Tendsto (fun b : ℝ ↦ b / 2) (𝓝[<] Real.pi) (𝓝[<] (Real.pi / 2)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · exact ((continuous_id.div_const 2).tendsto Real.pi).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with b hb
        exact div_lt_div_of_pos_right hb two_pos
    have htan : Tendsto (fun b : ℝ ↦ Real.tan (b / 2)) (𝓝[<] Real.pi) atTop := by
      have hsin : Tendsto (fun x : ℝ ↦ Real.sin x) (𝓝[<] (Real.pi / 2)) (𝓝 1) := by
        simpa [Real.sin_pi_div_two] using
          (Real.continuous_sin.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
      have hcos : Tendsto (fun x : ℝ ↦ Real.cos x) (𝓝[<] (Real.pi / 2)) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · simpa [Real.cos_pi_div_two] using
            (Real.continuous_cos.tendsto (Real.pi / 2)).mono_left nhdsWithin_le_nhds
        · filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -(Real.pi / 2) < Real.pi / 2)]
            with x hx
          exact Real.cos_pos_of_mem_Ioo hx
      have htan0 : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := by
        have hfun : Real.tan = fun x ↦ Real.sin x * (Real.cos x)⁻¹ := by
          ext x; rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
        rw [hfun]
        exact Filter.Tendsto.pos_mul_atTop one_pos hsin (tendsto_inv_nhdsGT_zero.comp hcos)
      exact htan0.comp hdiv
    have hatan : Tendsto (fun b : ℝ ↦ Real.arctan (a * Real.tan (b / 2)))
        (𝓝[<] Real.pi) (𝓝 (Real.pi / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp (htan.const_mul_atTop ha)
    simpa [show (4 : ℝ) * (Real.pi / 2) = 2 * Real.pi by ring] using hatan.const_mul 4
  have hlim_eq : Tendsto (fun b : ℝ ↦ ∫ θ in (-b)..b, poissonKernel r θ)
      (𝓝[<] Real.pi) (𝓝 (2 * Real.pi)) := by
    refine hlim_rhs.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT Real.pi_pos] with b hb
    exact (hsub b hb.1 hb.2).symm
  have hint_eq : ∫ θ in (-Real.pi)..Real.pi, poissonKernel r θ = 2 * Real.pi :=
    tendsto_nhds_unique hlim_lhs hlim_eq
  rw [hint_eq]
  field_simp [Real.pi_ne_zero]

/-- The Poisson integral `u(r, θ) = (1 / (2π)) ∫_{-π}^{π} f(t) P_r(θ - t) dt`. -/
noncomputable def poissonIntegral (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, f t * poissonKernel r (θ - t)

/-- The conjugate Poisson integral `v(r, θ) = (1 / (2π)) ∫_{-π}^{π} f(t) Q_r(θ - t) dt`. -/
noncomputable def conjPoissonIntegral (f : ℝ → ℝ) (r θ : ℝ) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, f t * conjPoissonKernel r (θ - t)

/-- Fatou's integral representation of the boundary conjugate function (Privalov 1916, p. 100):
`g(θ) = -(1 / (2π)) ∫_{-π}^{π} [f(t) - f(θ)] cot((t - θ) / 2) dt`. -/
noncomputable def conjugateFunction (f : ℝ → ℝ) (θ : ℝ) : ℝ :=
  -(1 / (2 * Real.pi)) * ∫ t in (-Real.pi)..Real.pi, (f t - f θ) * cot ((t - θ) / 2)

/-! ### Part 2: Elementary trigonometric and integral bounds & Fatou's formula -/

lemma continuous_of_holder {f : ℝ → ℝ} {α K : ℝ} (hα : 0 < α) (hK : 0 ≤ K)
    (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x ε hε
  by_cases hK0 : K = 0
  · refine ⟨1, one_pos, fun y _ ↦ ?_⟩
    rw [Real.dist_eq]
    have h := hf x (y - x)
    rw [add_sub_cancel, hK0, zero_mul] at h
    linarith [abs_nonneg (f y - f x)]
  · have hKpos : 0 < K := lt_of_le_of_ne hK (Ne.symm hK0)
    refine ⟨(ε / (2 * K)) ^ (1 / α), Real.rpow_pos_of_pos (by positivity) _, fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have h := hf x (y - x)
    rw [add_sub_cancel] at h
    calc |f y - f x| ≤ K * |y - x| ^ α := h
      _ ≤ K * ((ε / (2 * K)) ^ (1 / α)) ^ α := by
        gcongr
      _ = K * (ε / (2 * K)) := by
        rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hα.ne', Real.rpow_one]
      _ = ε / 2 := by field_simp [hKpos.ne']
      _ < ε := by linarith

/-- Elementary sine lower bound: `|x| / (2π) ≤ |sin (x / 2)|` for `|x| ≤ 4π / 3`. -/
lemma abs_sin_half_ge {x : ℝ} (hx : |x| ≤ 4 * Real.pi / 3) :
    |x| / (2 * Real.pi) ≤ |Real.sin (x / 2)| := by
  have hy0 : 0 ≤ |x| / 2 := by positivity
  have hy_pi : |x| / 2 ≤ Real.pi := by linarith [Real.pi_pos]
  have hsin_eq : |Real.sin (x / 2)| = Real.sin (|x| / 2) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
        rw [abs_of_nonneg h] at hy_pi; exact hy_pi))]
    · rw [abs_of_nonpos h]
      have h1 : x / 2 = -((-x) / 2) := by ring
      rw [h1, Real.sin_neg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by
        rw [abs_of_nonpos h] at hy_pi; exact hy_pi)
  rw [hsin_eq]
  by_cases hhalf : |x| / 2 ≤ Real.pi / 2
  · have h := Real.mul_le_sin hy0 hhalf
    have hpi : 0 < Real.pi := Real.pi_pos
    calc |x| / (2 * Real.pi) ≤ 2 / Real.pi * (|x| / 2) := by
          field_simp [hpi.ne']; linarith [abs_nonneg x]
      _ ≤ Real.sin (|x| / 2) := h
  · push Not at hhalf
    have hz0 : 0 ≤ Real.pi - |x| / 2 := by linarith
    have hz1 : Real.pi - |x| / 2 ≤ Real.pi / 2 := by linarith
    have hz_ge : Real.pi / 3 ≤ Real.pi - |x| / 2 := by linarith
    have h := Real.mul_le_sin hz0 hz1
    rw [Real.sin_pi_sub] at h
    have hpi : 0 < Real.pi := Real.pi_pos
    calc |x| / (2 * Real.pi) ≤ 2 / 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      _ = 2 / Real.pi * (Real.pi / 3) := by field_simp [hpi.ne']
      _ ≤ 2 / Real.pi * (Real.pi - |x| / 2) := by gcongr
      _ ≤ Real.sin (|x| / 2) := h

/-- Elementary cotangent bound: `|cot (x / 2)| ≤ 2π / |x|` for `0 < |x| ≤ 4π / 3`. -/
lemma abs_cot_half_le {x : ℝ} (hx0 : x ≠ 0) (hx : |x| ≤ 4 * Real.pi / 3) :
    |cot (x / 2)| ≤ 2 * Real.pi / |x| := by
  have hax : 0 < |x| := abs_pos.mpr hx0
  have hsin : |x| / (2 * Real.pi) ≤ |Real.sin (x / 2)| := abs_sin_half_ge hx
  have hsin_pos : 0 < |Real.sin (x / 2)| := lt_of_lt_of_le (by positivity) hsin
  rw [cot, abs_div]
  calc |Real.cos (x / 2)| / |Real.sin (x / 2)|
      ≤ 1 / |Real.sin (x / 2)| := by
        gcongr
        exact Real.abs_cos_le_one _
    _ ≤ 1 / (|x| / (2 * Real.pi)) := by
        gcongr
    _ = 2 * Real.pi / |x| := by
        rw [one_div_div]

lemma intervalIntegrable_abs_rpow {α : ℝ} (hα : 0 < α) (a b : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ (α - 1)) volume a b := by
  have h1 : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ ↦ |x| ^ (α - 1)) volume 0 c := by
    intro c hc
    have hr :=
      intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := c) (r := α - 1) (by linarith)
    refine hr.congr fun x hx ↦ ?_
    rw [Set.uIoc_of_le hc] at hx
    simp only [abs_of_pos hx.1]
  have h2 : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ |x| ^ (α - 1)) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact h1 c hc
    · have hneg := (IntervalIntegrable.iff_comp_neg (a := 0) (b := -c)).mp (h1 (-c) (by linarith))
      simp only [neg_zero, neg_neg, abs_neg] at hneg
      exact hneg
  exact (h2 a).symm.trans (h2 b)

lemma integral_abs_rpow_zero {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ∫ x in (0 : ℝ)..a, |x| ^ (α - 1) = a ^ α / α := by
  have hcongr : ∫ x in (0 : ℝ)..a, |x| ^ (α - 1) = ∫ x in (0 : ℝ)..a, x ^ (α - 1) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with x hx
    rw [Set.uIoc_of_le ha] at hx
    rw [abs_of_pos hx.1]
  rw [hcongr, integral_rpow (Or.inl (by linarith))]
  simp [Real.zero_rpow hα.ne']

lemma integral_abs_rpow_symm {α a : ℝ} (hα : 0 < α) (ha : 0 ≤ a) :
    ∫ x in (-a)..a, |x| ^ (α - 1) = 2 * a ^ α / α := by
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_abs_rpow hα (-a) 0)
    (intervalIntegrable_abs_rpow hα 0 a)).symm
  rw [hsplit]
  have hleft : ∫ x in (-a)..(0 : ℝ), |x| ^ (α - 1) = ∫ x in (0 : ℝ)..a, |x| ^ (α - 1) := by
    have h := intervalIntegral.integral_comp_neg (fun x : ℝ ↦ |x| ^ (α - 1)) (a := -a) (b := 0)
    simpa [abs_neg] using h
  rw [hleft, integral_abs_rpow_zero hα ha]
  ring

lemma intervalIntegrable_conjugate_centered {f : ℝ → ℝ} {α K : ℝ}
    (hα : 0 < α) (hK : 0 ≤ K) (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α) (θ : ℝ) :
    IntervalIntegrable (fun u ↦ (f (θ + u) - f θ) * cot (u / 2)) volume (-Real.pi) Real.pi := by
  have hcont : Continuous f := continuous_of_holder hα hK hf
  have hmeas : AEStronglyMeasurable (fun u ↦ (f (θ + u) - f θ) * cot (u / 2))
      (volume.restrict (uIoc (-Real.pi) Real.pi)) := by
    refine (((hcont.measurable.comp (measurable_const.add measurable_id)).sub measurable_const).mul
      (measurable_cot.comp (measurable_id.div_const 2))).aestronglyMeasurable
  refine ((intervalIntegrable_abs_rpow hα (-Real.pi) Real.pi).const_mul
    (2 * Real.pi * K)).mono_fun' hmeas ?_
  refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
  refine Filter.Eventually.of_forall fun u hu ↦ ?_
  rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
  dsimp only
  rw [Real.norm_eq_abs, abs_mul]
  by_cases hu0 : u = 0
  · subst hu0
    simp only [add_zero, sub_self, abs_zero, zero_mul]
    positivity
  · have hu_le : |u| ≤ 4 * Real.pi / 3 := by
      rw [abs_le]
      constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
    have hcot := abs_cot_half_le hu0 hu_le
    have hfu := hf θ u
    calc |f (θ + u) - f θ| * |cot (u / 2)|
        ≤ (K * |u| ^ α) * (2 * Real.pi / |u|) := by gcongr
      _ = 2 * Real.pi * K * (|u| ^ α / |u|) := by ring
      _ = 2 * Real.pi * K * |u| ^ (α - 1) := by
          congr 1
          rw [Real.rpow_sub (abs_pos.mpr hu0), Real.rpow_one]

/-- Centered form of Fatou's integral (shifting `t = θ + u` by `2π`-periodicity):
`g(θ) = -(1 / (2π)) ∫_{-π}^{π} [f(θ + u) - f(θ)] cot(u / 2) du`. -/
theorem conjugateFunction_eq_centered {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) (θ : ℝ) :
    conjugateFunction f θ =
      -(1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, (f (θ + u) - f θ) * cot (u / 2) := by
  unfold conjugateFunction
  congr 1
  have hper_int : Function.Periodic (fun t ↦ (f t - f θ) * cot ((t - θ) / 2)) (2 * Real.pi) := by
    intro t
    dsimp only
    rw [hper t]
    have h : (t + 2 * Real.pi - θ) / 2 = (t - θ) / 2 + Real.pi := by ring
    rw [h, cot_add_pi]
  have hshift_eq : ∫ t in (θ - Real.pi)..(θ + Real.pi), (f t - f θ) * cot ((t - θ) / 2) =
      ∫ u in (-Real.pi)..Real.pi, (f (θ + u) - f θ) * cot (u / 2) := by
    rw [show θ - Real.pi = -Real.pi + θ by ring, show θ + Real.pi = Real.pi + θ by ring,
      ← intervalIntegral.integral_comp_add_right (fun t ↦ (f t - f θ) * cot ((t - θ) / 2)) θ]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    ring_nf
  have hper_eq := hper_int.intervalIntegral_add_eq (-Real.pi) (θ - Real.pi)
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
    show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring] at hper_eq
  rw [hper_eq, hshift_eq]

/-- Periodicity of the conjugate function: if `f` is `2π`-periodic, then `g` is `2π`-periodic. -/
theorem conjugateFunction_periodic {f : ℝ → ℝ}
    (hper : Function.Periodic f (2 * Real.pi)) :
    Function.Periodic (conjugateFunction f) (2 * Real.pi) := by
  intro θ
  rw [conjugateFunction_eq_centered hper (θ + 2 * Real.pi),
    conjugateFunction_eq_centered hper θ]
  congr 1
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  have h1 : θ + 2 * Real.pi + u = θ + u + 2 * Real.pi := by ring
  rw [h1, hper (θ + u), hper θ]

/-- Exact kernel difference identity connecting the conjugate Poisson kernel to `cot (u / 2)`:
`Q_r(-u) + cot(u / 2) = (1 - r)² cot(u / 2) / ((1 - r)² + 4r sin²(u / 2))`. -/
theorem conjPoissonKernel_add_cot {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {u : ℝ}
    (hsin : Real.sin (u / 2) ≠ 0) :
    conjPoissonKernel r (-u) + cot (u / 2) =
      (1 - r) ^ 2 * cot (u / 2) / ((1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2) := by
  rw [conjPoissonKernel_neg, conjPoissonKernel, cot, poissonDenom_eq]
  have hden : (1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2 ≠ 0 := by
    rw [← poissonDenom_eq]
    exact (poissonDenom_pos hr0 hr1 u).ne'
  have hsin2 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
    have := Real.sin_two_mul (u / 2)
    have h : 2 * (u / 2) = u := by ring
    rwa [h] at this
  rw [hsin2]
  field_simp [hden, hsin]
  ring

/-- **Quantitative Fatou formula** (p. 100): for `2π`-periodic `f` satisfying `(L)` with
`0 < α ≤ 1`, the conjugate Poisson integral `v(r, θ)` converges uniformly to Fatou's boundary
conjugate `g(θ)` as `r → 1⁻` with rate `O((1 - r)^α)`. -/
theorem conjPoissonIntegral_sub_conjugateFunction_bound {f : ℝ → ℝ} {α K : ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α)
    {r : ℝ} (hr0 : 1 / 2 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    |conjPoissonIntegral f r θ - conjugateFunction f θ| ≤
      (2 / α + 4 * Real.pi ^ 2 / (2 - α)) * K * (1 - r) ^ α := by
  have hr_nonneg : 0 ≤ r := by linarith
  have hcont_f : Continuous f := continuous_of_holder hα0 hK hf
  have hcont_Q : Continuous (conjPoissonKernel r) := continuous_conjPoissonKernel hr_nonneg hr1
  have hv_centered : conjPoissonIntegral f r θ =
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (f (θ + u) - f θ) * conjPoissonKernel r (-u) := by
    unfold conjPoissonIntegral
    congr 1
    have hper_integrand : Function.Periodic (fun t ↦ f t * conjPoissonKernel r (θ - t))
        (2 * Real.pi) := by
      intro t; dsimp only
      rw [hper t]
      have h : θ - (t + 2 * Real.pi) = (θ - t) - 2 * Real.pi := by ring
      rw [h, (conjPoissonKernel_periodic r).sub_eq]
    have hper_eq := hper_integrand.intervalIntegral_add_eq (-Real.pi) (θ - Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show θ - Real.pi + 2 * Real.pi = θ + Real.pi by ring] at hper_eq
    rw [hper_eq, show θ - Real.pi = -Real.pi + θ by ring,
      show θ + Real.pi = Real.pi + θ by ring,
      ← intervalIntegral.integral_comp_add_right (fun t ↦ f t * conjPoissonKernel r (θ - t)) θ]
    have hsimp : (fun u ↦ f (u + θ) * conjPoissonKernel r (θ - (u + θ))) =
        fun u ↦ f (θ + u) * conjPoissonKernel r (-u) := by
      ext u; congr 1 <;> ring_nf
    rw [hsimp]
    have hint1 : IntervalIntegrable (fun u ↦ f (θ + u) * conjPoissonKernel r (-u))
        volume (-Real.pi) Real.pi :=
      ((hcont_f.comp (continuous_const.add continuous_id)).mul
        (hcont_Q.comp continuous_neg)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun u ↦ f θ * conjPoissonKernel r (-u))
        volume (-Real.pi) Real.pi :=
      (continuous_const.mul (hcont_Q.comp continuous_neg)).intervalIntegrable _ _
    have hzero : ∫ u in (-Real.pi)..Real.pi, f θ * conjPoissonKernel r (-u) = 0 := by
      rw [intervalIntegral.integral_const_mul]
      simp_rw [conjPoissonKernel_neg, intervalIntegral.integral_neg]
      rw [integral_conjPoissonKernel r]
      ring
    have hsub : (fun u ↦ (f (θ + u) - f θ) * conjPoissonKernel r (-u)) =
        fun u ↦ f (θ + u) * conjPoissonKernel r (-u) - f θ * conjPoissonKernel r (-u) := by
      ext u; ring
    rw [hsub, intervalIntegral.integral_sub hint1 hint2, hzero, sub_zero]
  rw [hv_centered, conjugateFunction_eq_centered hper θ]
  have hint_Q : IntervalIntegrable (fun u ↦ (f (θ + u) - f θ) * conjPoissonKernel r (-u))
      volume (-Real.pi) Real.pi :=
    (((hcont_f.comp (continuous_const.add continuous_id)).sub continuous_const).mul
      (hcont_Q.comp continuous_neg)).intervalIntegrable _ _
  have hint_cot : IntervalIntegrable (fun u ↦ (f (θ + u) - f θ) * cot (u / 2))
      volume (-Real.pi) Real.pi :=
    intervalIntegrable_conjugate_centered hα0 hK hf θ
  have hdiff_eq : (1 / (2 * Real.pi)) *
      (∫ u in (-Real.pi)..Real.pi, (f (θ + u) - f θ) * conjPoissonKernel r (-u)) -
      -(1 / (2 * Real.pi)) *
      (∫ u in (-Real.pi)..Real.pi, (f (θ + u) - f θ) * cot (u / 2)) =
      (1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (f (θ + u) - f θ) * (conjPoissonKernel r (-u) + cot (u / 2)) := by
    have hadd := intervalIntegral.integral_add hint_Q hint_cot
    have hfun : (fun u ↦ (f (θ + u) - f θ) * (conjPoissonKernel r (-u) + cot (u / 2))) =
        fun u ↦ (f (θ + u) - f θ) * conjPoissonKernel r (-u) +
          (f (θ + u) - f θ) * cot (u / 2) := by
      ext u; ring
    rw [hfun, hadd]
    ring
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  set δ : ℝ := 1 - r
  have hδ0 : 0 < δ := by linarith
  have hδ_le_pi : δ ≤ Real.pi := by linarith [Real.pi_gt_three]
  let H : ℝ → ℝ := fun u ↦ (f (θ + u) - f θ) * (conjPoissonKernel r (-u) + cot (u / 2))
  have hH_int : IntervalIntegrable H volume (-Real.pi) Real.pi := by
    have hfun : H = fun u ↦ (f (θ + u) - f θ) * conjPoissonKernel r (-u) +
        (f (θ + u) - f θ) * cot (u / 2) := by
      ext u; dsimp only [H]; ring
    rw [hfun]; exact hint_Q.add hint_cot
  have hmem_neg_δ : -δ ∈ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith, by linarith⟩
  have hmem_δ : δ ∈ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith, by linarith⟩
  have hH_split : ∫ u in (-Real.pi)..Real.pi, H u =
      (∫ u in (-Real.pi)..(-δ), H u) + (∫ u in (-δ)..δ, H u) + (∫ u in δ..Real.pi, H u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (a := -Real.pi) (b := -δ) (c := δ)
      (hH_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_neg_δ))
      (hH_int.mono_set (Set.uIcc_subset_uIcc hmem_neg_δ hmem_δ))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (a := -Real.pi) (b := δ) (c := Real.pi)
      (hH_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_δ))
      (hH_int.mono_set (Set.uIcc_subset_uIcc hmem_δ Set.right_mem_uIcc))
    linarith
  have hH_inner_pt : ∀ u ∈ Set.Icc (-δ) δ, |H u| ≤ 2 * Real.pi * K * |u| ^ (α - 1) := by
    intro u hu
    dsimp only [H]
    by_cases hu0 : u = 0
    · subst hu0; simp only [add_zero, sub_self, zero_mul, abs_zero]; positivity
    · have hu_le : |u| ≤ 4 * Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
      have hsin_ge : |u| / (2 * Real.pi) ≤ |Real.sin (u / 2)| := abs_sin_half_ge hu_le
      have hsin_ne : Real.sin (u / 2) ≠ 0 := by
        intro hs; rw [hs, abs_zero] at hsin_ge
        have : 0 < |u| / (2 * Real.pi) := div_pos (abs_pos.mpr hu0) (by positivity)
        linarith
      rw [conjPoissonKernel_add_cot hr_nonneg hr1 hsin_ne, abs_mul, abs_div]
      have hfrac_le : |(1 - r) ^ 2| / |(1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2| ≤ 1 := by
        rw [abs_of_pos (sq_pos_of_pos hδ0), abs_of_pos (by positivity)]
        rw [div_le_one (by positivity)]
        have : 0 ≤ 4 * r * (Real.sin (u / 2)) ^ 2 := by positivity
        linarith
      have hcot := abs_cot_half_le hu0 hu_le
      have hfu := hf θ u
      calc |f (θ + u) - f θ| * (|(1 - r) ^ 2 * cot (u / 2)| /
            |(1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2|)
          = |f (θ + u) - f θ| * (|(1 - r) ^ 2| /
            |(1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2|) * |cot (u / 2)| := by
            rw [abs_mul]; ring
        _ ≤ (K * |u| ^ α) * 1 * (2 * Real.pi / |u|) := by gcongr
        _ = 2 * Real.pi * K * |u| ^ (α - 1) := by
            rw [mul_one, Real.rpow_sub (abs_pos.mpr hu0), Real.rpow_one]; ring
  have hH_outer_pt : ∀ u, δ ≤ |u| → |u| ≤ Real.pi →
      |H u| ≤ 4 * Real.pi ^ 3 * K * δ ^ 2 * |u| ^ (α - 3) := by
    intro u hu1 hu2
    dsimp only [H]
    have hu0 : u ≠ 0 := by
      intro h; rw [h, abs_zero] at hu1; linarith
    have hu_le : |u| ≤ 4 * Real.pi / 3 := by linarith [Real.pi_pos]
    have hsin_ge : |u| / (2 * Real.pi) ≤ |Real.sin (u / 2)| := abs_sin_half_ge hu_le
    have hsin_ne : Real.sin (u / 2) ≠ 0 := by
      intro hs; rw [hs, abs_zero] at hsin_ge
      have : 0 < |u| / (2 * Real.pi) := div_pos (abs_pos.mpr hu0) (by positivity)
      linarith
    rw [conjPoissonKernel_add_cot hr_nonneg hr1 hsin_ne, abs_mul, abs_div, abs_mul]
    have hden_ge : |u| ^ 2 / (2 * Real.pi ^ 2) ≤
        (1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2 := by
      have hsq : (|u| / (2 * Real.pi)) ^ 2 ≤ (Real.sin (u / 2)) ^ 2 := by
        rw [← sq_abs (Real.sin (u / 2))]
        exact pow_le_pow_left₀ (by positivity) hsin_ge 2
      have h1 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
      have h2 : 2 * (|u| / (2 * Real.pi)) ^ 2 ≤ 4 * r * (Real.sin (u / 2)) ^ 2 := by
        calc 2 * (|u| / (2 * Real.pi)) ^ 2
            ≤ 4 * r * (|u| / (2 * Real.pi)) ^ 2 := by nlinarith [sq_nonneg (|u| / (2 * Real.pi))]
          _ ≤ 4 * r * (Real.sin (u / 2)) ^ 2 := by gcongr
      calc |u| ^ 2 / (2 * Real.pi ^ 2) = 2 * (|u| / (2 * Real.pi)) ^ 2 := by ring
        _ ≤ (1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2 := by linarith
    have hden_pos : 0 < |u| ^ 2 / (2 * Real.pi ^ 2) := by positivity
    have hcot := abs_cot_half_le hu0 hu_le
    have hfu := hf θ u
    calc |f (θ + u) - f θ| * (|(1 - r) ^ 2| * |cot (u / 2)| /
          |(1 - r) ^ 2 + 4 * r * (Real.sin (u / 2)) ^ 2|)
        ≤ (K * |u| ^ α) * (δ ^ 2 * (2 * Real.pi / |u|) / (|u| ^ 2 / (2 * Real.pi ^ 2))) := by
          rw [abs_of_pos (sq_pos_of_pos hδ0), abs_of_pos (lt_of_lt_of_le hden_pos hden_ge)]
          gcongr
      _ = 4 * Real.pi ^ 3 * K * δ ^ 2 * (|u| ^ α / |u| ^ (3 : ℝ)) := by
          rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [(abs_pos.mpr hu0).ne', Real.pi_ne_zero]
          ring
      _ = 4 * Real.pi ^ 3 * K * δ ^ 2 * |u| ^ (α - 3) := by
          rw [Real.rpow_sub (abs_pos.mpr hu0)]
  have hinner : |∫ u in (-δ)..δ, H u| ≤ 4 * Real.pi * K * δ ^ α / α := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := H)
      (a := -δ) (b := δ) (by linarith)
    have hmono : ∫ u in (-δ)..δ, |H u| ≤ ∫ u in (-δ)..δ, 2 * Real.pi * K * |u| ^ (α - 1) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hH_int.mono_set (Set.uIcc_subset_uIcc hmem_neg_δ hmem_δ)).abs
        ((intervalIntegrable_abs_rpow hα0 (-δ) δ).const_mul _) hH_inner_pt
    rw [intervalIntegral.integral_const_mul, integral_abs_rpow_symm hα0 hδ0.le] at hmono
    calc |∫ u in (-δ)..δ, H u| ≤ 2 * Real.pi * K * (2 * δ ^ α / α) := hle.trans hmono
      _ = 4 * Real.pi * K * δ ^ α / α := by ring
  have houter_eval : 4 * Real.pi ^ 3 * K * δ ^ 2 *
      ((Real.pi ^ (α - 3 + 1) - δ ^ (α - 3 + 1)) / (α - 3 + 1)) ≤
      4 * Real.pi ^ 3 * K * δ ^ α / (2 - α) := by
    have h2a : 0 < 2 - α := by linarith
    have heq : (Real.pi ^ (α - 3 + 1) - δ ^ (α - 3 + 1)) / (α - 3 + 1) =
        (δ ^ (α - 2) - Real.pi ^ (α - 2)) / (2 - α) := by
      have h2 : α - 3 + 1 = α - 2 := by ring
      rw [h2, div_eq_div_iff (by linarith) h2a.ne']
      ring
    rw [heq]
    have hpi_nn : 0 ≤ Real.pi ^ (α - 2) := Real.rpow_nonneg Real.pi_pos.le _
    have hstep : δ ^ 2 * ((δ ^ (α - 2) - Real.pi ^ (α - 2)) / (2 - α)) ≤
        δ ^ α / (2 - α) := by
      calc δ ^ 2 * ((δ ^ (α - 2) - Real.pi ^ (α - 2)) / (2 - α))
          ≤ δ ^ 2 * (δ ^ (α - 2) / (2 - α)) := by gcongr; linarith
        _ = (δ ^ (2 : ℝ) * δ ^ (α - 2)) / (2 - α) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ = δ ^ α / (2 - α) := by
            rw [← Real.rpow_add hδ0, show (2 : ℝ) + (α - 2) = α by ring]
    calc 4 * Real.pi ^ 3 * K * δ ^ 2 * ((δ ^ (α - 2) - Real.pi ^ (α - 2)) / (2 - α))
        = 4 * Real.pi ^ 3 * K * (δ ^ 2 * ((δ ^ (α - 2) - Real.pi ^ (α - 2)) / (2 - α))) := by ring
      _ ≤ 4 * Real.pi ^ 3 * K * (δ ^ α / (2 - α)) := by gcongr
      _ = 4 * Real.pi ^ 3 * K * δ ^ α / (2 - α) := by ring
  have hrpow_pos_int : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 3)) volume δ Real.pi :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr fun h ↦ by
      rw [Set.uIcc_of_le hδ_le_pi] at h; linarith [h.1])
  have hright : |∫ u in δ..Real.pi, H u| ≤ 4 * Real.pi ^ 3 * K * δ ^ α / (2 - α) := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := H)
      (a := δ) (b := Real.pi) hδ_le_pi
    have hmono : ∫ u in δ..Real.pi, |H u| ≤
        ∫ u in δ..Real.pi, 4 * Real.pi ^ 3 * K * δ ^ 2 * u ^ (α - 3) := by
      refine intervalIntegral.integral_mono_on hδ_le_pi
        (hH_int.mono_set (Set.uIcc_subset_uIcc hmem_δ Set.right_mem_uIcc)).abs
        (hrpow_pos_int.const_mul _) fun u hu ↦ ?_
      have h := hH_outer_pt u (by rw [abs_of_pos (lt_of_lt_of_le hδ0 hu.1)]; exact hu.1)
        (by rw [abs_of_pos (lt_of_lt_of_le hδ0 hu.1)]; exact hu.2)
      rwa [abs_of_pos (lt_of_lt_of_le hδ0 hu.1)] at h
    rw [intervalIntegral.integral_const_mul,
      integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
        rw [Set.uIcc_of_le hδ_le_pi] at h; linarith [h.1]⟩)] at hmono
    exact (hle.trans hmono).trans houter_eval
  have hleft : |∫ u in (-Real.pi)..(-δ), H u| ≤ 4 * Real.pi ^ 3 * K * δ ^ α / (2 - α) := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := H)
      (a := -Real.pi) (b := -δ) (by linarith)
    have hrpow_neg_int : IntervalIntegrable (fun u : ℝ ↦ (-u) ^ (α - 3)) volume (-Real.pi) (-δ) :=
      ((IntervalIntegrable.iff_comp_neg (a := δ) (b := Real.pi)).mp hrpow_pos_int).symm
    have hmono : ∫ u in (-Real.pi)..(-δ), |H u| ≤
        ∫ u in (-Real.pi)..(-δ), 4 * Real.pi ^ 3 * K * δ ^ 2 * (-u) ^ (α - 3) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (hH_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_neg_δ)).abs
        (hrpow_neg_int.const_mul _) fun u hu ↦ ?_
      have h := hH_outer_pt u (by rw [abs_of_neg (a := u) (by linarith [hu.2])]; linarith [hu.2])
        (by rw [abs_of_neg (a := u) (by linarith [hu.2])]; linarith [hu.1])
      rwa [abs_of_neg (a := u) (by linarith [hu.2])] at h
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun x ↦ x ^ (α - 3)), neg_neg, neg_neg,
      integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
        rw [Set.uIcc_of_le hδ_le_pi] at h; linarith [h.1]⟩)] at hmono
    exact (hle.trans hmono).trans houter_eval
  have htot : |∫ u in (-Real.pi)..Real.pi, H u| ≤
      4 * Real.pi * K * δ ^ α / α + 8 * Real.pi ^ 3 * K * δ ^ α / (2 - α) := by
    rw [hH_split]
    calc |(∫ u in (-Real.pi)..(-δ), H u) + (∫ u in (-δ)..δ, H u) + (∫ u in δ..Real.pi, H u)|
        ≤ |(∫ u in (-Real.pi)..(-δ), H u) + (∫ u in (-δ)..δ, H u)| +
          |∫ u in δ..Real.pi, H u| := abs_add_le _ _
      _ ≤ |∫ u in (-Real.pi)..(-δ), H u| + |∫ u in (-δ)..δ, H u| +
          |∫ u in δ..Real.pi, H u| := by gcongr; exact abs_add_le _ _
      _ ≤ 4 * Real.pi ^ 3 * K * δ ^ α / (2 - α) + 4 * Real.pi * K * δ ^ α / α +
          4 * Real.pi ^ 3 * K * δ ^ α / (2 - α) := by linarith
      _ = 4 * Real.pi * K * δ ^ α / α + 8 * Real.pi ^ 3 * K * δ ^ α / (2 - α) := by ring
  calc 1 / (2 * Real.pi) * |∫ u in (-Real.pi)..Real.pi, H u|
      ≤ 1 / (2 * Real.pi) * (4 * Real.pi * K * δ ^ α / α +
          8 * Real.pi ^ 3 * K * δ ^ α / (2 - α)) := by gcongr
    _ = (2 / α + 4 * Real.pi ^ 2 / (2 - α)) * K * δ ^ α := by
        field_simp [Real.pi_ne_zero]
        ring

/-- **Fatou's formula** (Privalov 1916, p. 100): for `2π`-periodic `f` satisfying `(L)` with
`0 < α ≤ 1`, the conjugate Poisson integral `v(r, θ)` converges to `g(θ)` as `r → 1⁻`. -/
theorem conjPoissonIntegral_tendsto_conjugateFunction {f : ℝ → ℝ} {α K : ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α) (θ : ℝ) :
    Tendsto (fun r ↦ conjPoissonIntegral f r θ) (𝓝[<] 1) (𝓝 (conjugateFunction f θ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set C : ℝ := (2 / α + 4 * Real.pi ^ 2 / (2 - α)) * K
  have hC : 0 ≤ C := by
    have : 0 < 2 - α := by linarith
    positivity
  have hlim : Tendsto (fun r : ℝ ↦ C * (1 - r) ^ α) (𝓝[<] 1) (𝓝 0) := by
    have h1 : Tendsto (fun r : ℝ ↦ 1 - r) (𝓝[<] 1) (𝓝 0) := by
      have hc : Continuous (fun r : ℝ ↦ 1 - r) := continuous_const.sub continuous_id
      simpa using (hc.tendsto 1).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun r : ℝ ↦ (1 - r) ^ α) (𝓝[<] 1) (𝓝 (0 ^ α)) :=
      (Real.continuous_rpow_const hα0.le).continuousAt.tendsto.comp h1
    rw [Real.zero_rpow hα0.ne'] at h2
    simpa using h2.const_mul C
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 / 2 : ℝ) < 1),
    hlim.eventually (gt_mem_nhds hε)] with r hr hCε
  rw [Real.dist_eq]
  exact lt_of_le_of_lt
    (conjPoissonIntegral_sub_conjugateFunction_bound hper hα0 hα1 hK hf hr.1.le hr.2 θ) hCε

/-! ### Part 3: Privalov's proof of the main theorem (pp. 100–102) -/

/-- **Footnote (1) (p. 101):** If `f` satisfies a Lipschitz condition of exponent `α > 1`, then
`f` reduces to a constant (*dans le cas α > 1, la fonction se réduit à une constante*). -/
theorem const_of_holder_gt_one {f : ℝ → ℝ} {α K : ℝ} (hα : 1 < α)
    (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α) (x y : ℝ) :
    f x = f y := by
  have hderiv : ∀ t : ℝ, HasDerivAt f 0 t := by
    intro t
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim : Tendsto (fun s : ℝ ↦ K * |s - t| ^ (α - 1)) (𝓝[≠] t) (𝓝 0) := by
      have h1 : Tendsto (fun s : ℝ ↦ |s - t|) (𝓝[≠] t) (𝓝 0) := by
        have hc : Continuous (fun s : ℝ ↦ |s - t|) :=
          continuous_abs.comp (continuous_id.sub continuous_const)
        simpa using (hc.tendsto t).mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun s : ℝ ↦ |s - t| ^ (α - 1)) (𝓝[≠] t) (𝓝 (0 ^ (α - 1))) :=
        (Real.continuous_rpow_const (by linarith)).continuousAt.tendsto.comp h1
      rw [Real.zero_rpow (by linarith)] at h2
      simpa using h2.const_mul K
    filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds hε)] with s hs hbound
    rw [Real.dist_eq, sub_zero, slope_def_field, abs_div]
    have hst : s - t ≠ 0 := sub_ne_zero.mpr hs
    have h := hf t (s - t)
    rw [add_sub_cancel] at h
    calc |f s - f t| / |s - t| ≤ (K * |s - t| ^ α) / |s - t| := by gcongr
      _ = K * (|s - t| ^ α / |s - t|) := by ring
      _ = K * |s - t| ^ (α - 1) := by
          congr 1; rw [Real.rpow_sub (abs_pos.mpr hst), Real.rpow_one]
      _ < ε := hbound
  exact is_const_of_deriv_eq_zero (fun t ↦ (hderiv t).differentiableAt)
    (fun t ↦ (hderiv t).deriv) x y

/-- **Equation (2) (p. 101):** Privalov's exact algebraic splitting of the integrand of (1). -/
theorem privalov_integrand_identity (f : ℝ → ℝ) (t θ Δ : ℝ)
    (h1 : Real.sin ((t - θ) / 2) ≠ 0) (h2 : Real.sin ((t - θ - Δ) / 2) ≠ 0) :
    (f t - f (θ + Δ)) * cot ((t - θ - Δ) / 2) - (f t - f θ) * cot ((t - θ) / 2) =
      (f t - f (θ + Δ)) / (Real.sin ((t - θ) / 2) * Real.sin ((t - θ - Δ) / 2)) *
        Real.sin (Δ / 2) +
      (f θ - f (θ + Δ)) * cot ((t - θ) / 2) := by
  rw [cot, cot]
  have hsub : Real.sin (Δ / 2) =
      Real.sin ((t - θ) / 2) * Real.cos ((t - θ - Δ) / 2) -
      Real.cos ((t - θ) / 2) * Real.sin ((t - θ - Δ) / 2) := by
    have h : Δ / 2 = (t - θ) / 2 - (t - θ - Δ) / 2 := by ring
    rw [h, Real.sin_sub]
  rw [hsub]
  field_simp [h1, h2]
  ring

/-- **Vanishing of the second term of (2) (p. 102):** integrating `cot(u / 2)` over the symmetric
outer region `[-π, -ε] ∪ [ε, π]` yields `0`. -/
theorem integral_cot_outer_eq_zero {ε : ℝ} :
    (∫ u in (-Real.pi)..(-ε), cot (u / 2)) + (∫ u in ε..Real.pi, cot (u / 2)) = 0 := by
  have h : ∫ u in (-Real.pi)..(-ε), cot (u / 2) = -(∫ u in ε..Real.pi, cot (u / 2)) := by
    have hcomp := intervalIntegral.integral_comp_neg (fun u ↦ cot (u / 2)) (a := -Real.pi) (b := -ε)
    simp only [neg_neg] at hcomp
    have hneg : (fun u ↦ cot (-u / 2)) = fun u ↦ -cot (u / 2) := by
      ext u
      rw [show -u / 2 = -(u / 2) by ring, cot_neg]
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    linarith
  linarith

/-- Uniform bound on `|g(θ)|` for `2π`-periodic `f` satisfying `(L)` with `0 < α ≤ 1`. -/
lemma abs_conjugateFunction_le {f : ℝ → ℝ} {α K : ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hα : 0 < α) (hK : 0 ≤ K) (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α) (θ : ℝ) :
    |conjugateFunction f θ| ≤ 2 * Real.pi ^ α / α * K := by
  rw [conjugateFunction_eq_centered hper θ, abs_mul, abs_neg,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
    (f := fun u ↦ (f (θ + u) - f θ) * cot (u / 2)) (a := -Real.pi) (b := Real.pi)
    (by linarith [Real.pi_pos])
  have hmono : ∫ u in (-Real.pi)..Real.pi, |(f (θ + u) - f θ) * cot (u / 2)| ≤
      ∫ u in (-Real.pi)..Real.pi, 2 * Real.pi * K * |u| ^ (α - 1) := by
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (intervalIntegrable_conjugate_centered hα hK hf θ).abs
      ((intervalIntegrable_abs_rpow hα (-Real.pi) Real.pi).const_mul _) fun u hu ↦ ?_
    rw [abs_mul]
    by_cases hu0 : u = 0
    · subst hu0; simp only [add_zero, sub_self, abs_zero, zero_mul]; positivity
    · have hu_le : |u| ≤ 4 * Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
      calc |f (θ + u) - f θ| * |cot (u / 2)|
          ≤ (K * |u| ^ α) * (2 * Real.pi / |u|) := by
            gcongr
            · exact hf θ u
            · exact abs_cot_half_le hu0 hu_le
        _ = 2 * Real.pi * K * |u| ^ (α - 1) := by
            rw [Real.rpow_sub (abs_pos.mpr hu0), Real.rpow_one]; ring
  rw [intervalIntegral.integral_const_mul, integral_abs_rpow_symm hα Real.pi_pos.le] at hmono
  calc 1 / (2 * Real.pi) * |∫ u in (-Real.pi)..Real.pi, (f (θ + u) - f θ) * cot (u / 2)|
      ≤ 1 / (2 * Real.pi) * (2 * Real.pi * K * (2 * Real.pi ^ α / α)) := by
        gcongr; exact hle.trans hmono
    _ = 2 * Real.pi ^ α / α * K := by field_simp [Real.pi_ne_zero]

/-- Core Privalov small-increment decomposition (pp. 101–102):
for `0 < |Δ| ≤ π / 6`, splitting at `ε = 3 |Δ|` bounds `|g(θ + Δ) - g(θ)|` by the sum of the
outer integral (from the first term of (2)) and the inner integral `C₂ |Δ|^α`. -/
lemma privalov_small_increment_bound {f : ℝ → ℝ} {α K : ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hK : 0 ≤ K)
    (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α)
    (θ : ℝ) {Δ : ℝ} (hΔ0 : Δ ≠ 0) (hΔ_le : |Δ| ≤ Real.pi / 6) :
    |conjugateFunction f (θ + Δ) - conjugateFunction f θ| ≤
      (3 * Real.pi * K * |Δ|) * (∫ u in (3 * |Δ|)..Real.pi, u ^ (α - 2)) +
      (14 / α) * K * |Δ| ^ α := by
  set ε : ℝ := 3 * |Δ|
  have hε0 : 0 < ε := by positivity
  have hε_le : ε ≤ Real.pi / 2 := by linarith
  have hε_pi : ε ≤ Real.pi := by linarith [Real.pi_pos]
  have hper_g : Function.Periodic (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2))
      (2 * Real.pi) := by
    intro u; dsimp only
    have h1 : θ + (u + 2 * Real.pi) = (θ + u) + 2 * Real.pi := by ring
    have h2 : (u + 2 * Real.pi - Δ) / 2 = (u - Δ) / 2 + Real.pi := by ring
    rw [h1, hper (θ + u), h2, cot_add_pi]
  have hg1 : conjugateFunction f (θ + Δ) =
      -(1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi,
        (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2) := by
    rw [conjugateFunction_eq_centered hper (θ + Δ)]
    congr 1
    have hpeq := hper_g.intervalIntegral_add_eq (-Real.pi) (Δ - Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring,
      show Δ - Real.pi + 2 * Real.pi = Δ + Real.pi by ring] at hpeq
    rw [hpeq, show Δ - Real.pi = -Real.pi + Δ by ring,
      show Δ + Real.pi = Real.pi + Δ by ring,
      ← intervalIntegral.integral_comp_add_right
        (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)) Δ]
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    have h1 : θ + (v + Δ) = θ + Δ + v := by ring
    have h2 : v + Δ - Δ = v := by ring
    rw [h1, h2]
  have hint_shift : IntervalIntegrable
      (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)) volume (-Real.pi) Real.pi := by
    have h0 := (intervalIntegrable_conjugate_centered hα0 hK hf (θ + Δ)).comp_sub_right Δ
    have h1 : IntervalIntegrable (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2))
        volume (-Real.pi + Δ) (Real.pi + Δ) := by
      have hfun : (fun u ↦ (f (θ + Δ + (u - Δ)) - f (θ + Δ)) * cot ((u - Δ) / 2)) =
          fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2) := by
        ext u; rw [show θ + Δ + (u - Δ) = θ + u by ring]
      simpa [hfun] using h0
    have h2 : IntervalIntegrable (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2))
        volume (-Real.pi + Δ - 2 * Real.pi) (-Real.pi + Δ) := by
      have h := h1.comp_add_right (2 * Real.pi)
      have hfun : (fun u ↦ (f (θ + (u + 2 * Real.pi)) - f (θ + Δ)) *
          cot ((u + 2 * Real.pi - Δ) / 2)) =
          fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2) := by
        ext u; exact hper_g u
      rw [hfun, show -Real.pi + Δ - 2 * Real.pi = -Real.pi + Δ - 2 * Real.pi by rfl,
        show Real.pi + Δ - 2 * Real.pi = -Real.pi + Δ by ring] at h
      exact h
    have h3 : IntervalIntegrable (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2))
        volume (Real.pi + Δ) (Real.pi + Δ + 2 * Real.pi) := by
      have h := h1.comp_sub_right (2 * Real.pi)
      have hfun : (fun u ↦ (f (θ + (u - 2 * Real.pi)) - f (θ + Δ)) *
          cot ((u - 2 * Real.pi - Δ) / 2)) =
          fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2) := by
        ext u; exact hper_g.sub_eq u
      rw [hfun, show -Real.pi + Δ + 2 * Real.pi = Real.pi + Δ by ring] at h
      exact h
    have hbig : IntervalIntegrable (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2))
        volume (-Real.pi + Δ - 2 * Real.pi) (Real.pi + Δ + 2 * Real.pi) :=
      (h2.trans h1).trans h3
    refine hbig.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      have hΔb := abs_le.mp hΔ_le
      constructor <;> linarith [Real.pi_pos]
    · rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]
      have hΔb := abs_le.mp hΔ_le
      constructor <;> linarith [Real.pi_pos]
  have hint_base := intervalIntegrable_conjugate_centered hα0 hK hf θ
  let D : ℝ → ℝ := fun u ↦
    (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2) - (f (θ + u) - f θ) * cot (u / 2)
  have hD_int : IntervalIntegrable D volume (-Real.pi) Real.pi := hint_shift.sub hint_base
  rw [hg1, conjugateFunction_eq_centered hper θ]
  have hsub_eq : -(1 / (2 * Real.pi)) *
      (∫ u in (-Real.pi)..Real.pi, (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)) -
      -(1 / (2 * Real.pi)) *
      (∫ u in (-Real.pi)..Real.pi, (f (θ + u) - f θ) * cot (u / 2)) =
      -(1 / (2 * Real.pi)) * ∫ u in (-Real.pi)..Real.pi, D u := by
    rw [← mul_sub, ← intervalIntegral.integral_sub hint_shift hint_base]
  rw [hsub_eq, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  have hmem_neg_ε : -ε ∈ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith, by linarith⟩
  have hmem_ε : ε ∈ Set.uIcc (-Real.pi) Real.pi := by
    rw [Set.uIcc_of_le (by linarith [Real.pi_pos])]; exact ⟨by linarith, by linarith⟩
  have hD_split : ∫ u in (-Real.pi)..Real.pi, D u =
      ((∫ u in (-Real.pi)..(-ε), D u) + (∫ u in ε..Real.pi, D u)) +
      (∫ u in (-ε)..ε, D u) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals (a := -Real.pi) (b := -ε) (c := ε)
      (hD_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_neg_ε))
      (hD_int.mono_set (Set.uIcc_subset_uIcc hmem_neg_ε hmem_ε))
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (a := -Real.pi) (b := ε) (c := Real.pi)
      (hD_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_ε))
      (hD_int.mono_set (Set.uIcc_subset_uIcc hmem_ε Set.right_mem_uIcc))
    linarith
  let T1 : ℝ → ℝ := fun u ↦
    (f (θ + u) - f (θ + Δ)) / (Real.sin (u / 2) * Real.sin ((u - Δ) / 2)) * Real.sin (Δ / 2)
  let T2 : ℝ → ℝ := fun u ↦ (f θ - f (θ + Δ)) * cot (u / 2)
  have hD_eq_T : ∀ u, ε ≤ |u| → |u| ≤ Real.pi → D u = T1 u + T2 u := by
    intro u hu1 hu2
    have hu0 : u ≠ 0 := fun h ↦ by rw [h, abs_zero] at hu1; linarith
    have huΔ_ge : 2 * |Δ| ≤ |u - Δ| := by
      have := abs_sub_abs_le_abs_sub u Δ
      linarith
    have huΔ0 : u - Δ ≠ 0 := fun h ↦ by rw [h, abs_zero] at huΔ_ge; linarith [abs_pos.mpr hΔ0]
    have hsin1 : Real.sin (u / 2) ≠ 0 := by
      intro hs
      have hge := abs_sin_half_ge (x := u) (by linarith [Real.pi_pos])
      rw [hs, abs_zero] at hge
      have : 0 < |u| / (2 * Real.pi) := div_pos (abs_pos.mpr hu0) (by positivity)
      linarith
    have hsin2 : Real.sin ((u - Δ) / 2) ≠ 0 := by
      intro hs
      have hle : |u - Δ| ≤ 4 * Real.pi / 3 := by
        calc |u - Δ| ≤ |u| + |Δ| := abs_sub u Δ
          _ ≤ Real.pi + Real.pi / 6 := by linarith
          _ ≤ 4 * Real.pi / 3 := by linarith [Real.pi_pos]
      have hge := abs_sin_half_ge hle
      rw [hs, abs_zero] at hge
      have : 0 < |u - Δ| / (2 * Real.pi) := div_pos (abs_pos.mpr huΔ0) (by positivity)
      linarith
    have hid := privalov_integrand_identity f (θ + u) θ Δ
      (by simpa [add_sub_cancel_left] using hsin1)
      (by
        have h : (θ + u - θ - Δ) / 2 = (u - Δ) / 2 := by ring
        rwa [h])
    simpa [D, T1, T2, show θ + u - θ = u by ring, show θ + u - θ - Δ = u - Δ by ring] using hid
  have hT1_bound : ∀ u, ε ≤ |u| → |u| ≤ Real.pi →
      |T1 u| ≤ 3 * Real.pi ^ 2 * K * |Δ| * |u| ^ (α - 2) := by
    intro u hu1 hu2
    dsimp only [T1]
    have hu_pos : 0 < |u| := lt_of_lt_of_le hε0 hu1
    have huΔ_ge : (2 / 3 : ℝ) * |u| ≤ |u - Δ| := by
      have h1 : |u| - |Δ| ≤ |u - Δ| := abs_sub_abs_le_abs_sub u Δ
      linarith
    have huΔ_pos : 0 < |u - Δ| := by linarith
    have huΔ_le : |u - Δ| ≤ 4 * Real.pi / 3 := by
      calc |u - Δ| ≤ |u| + |Δ| := abs_sub u Δ
        _ ≤ Real.pi + Real.pi / 6 := by linarith
        _ ≤ 4 * Real.pi / 3 := by linarith [Real.pi_pos]
    have hsin1 := abs_sin_half_ge (x := u) (by linarith [Real.pi_pos])
    have hsin2 := abs_sin_half_ge huΔ_le
    have hsinΔ : |Real.sin (Δ / 2)| ≤ |Δ| / 2 := by
      calc |Real.sin (Δ / 2)| ≤ |Δ / 2| := Real.abs_sin_le_abs
        _ = |Δ| / 2 := by rw [abs_div, abs_of_pos (a := (2 : ℝ)) two_pos]
    have hfu : |f (θ + u) - f (θ + Δ)| ≤ K * |u - Δ| ^ α := by
      have h := hf (θ + Δ) (u - Δ)
      rwa [show θ + Δ + (u - Δ) = θ + u by ring] at h
    have h1a : 0 ≤ 1 - α := by linarith
    have h23 : (2 / 3 : ℝ) ≤ (2 / 3 : ℝ) ^ (1 - α) := by
      calc (2 / 3 : ℝ) = (2 / 3 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (2 / 3 : ℝ) ^ (1 - α) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
    have hpow_ge : (2 / 3 : ℝ) * |u| ^ (1 - α) ≤ |u - Δ| ^ (1 - α) := by
      calc (2 / 3 : ℝ) * |u| ^ (1 - α)
          ≤ (2 / 3 : ℝ) ^ (1 - α) * |u| ^ (1 - α) := by gcongr
        _ = ((2 / 3 : ℝ) * |u|) ^ (1 - α) := (Real.mul_rpow (by norm_num) hu_pos.le).symm
        _ ≤ |u - Δ| ^ (1 - α) := Real.rpow_le_rpow (by positivity) huΔ_ge h1a
    rw [abs_mul, abs_div, abs_mul]
    calc |f (θ + u) - f (θ + Δ)| / (|Real.sin (u / 2)| * |Real.sin ((u - Δ) / 2)|) *
          |Real.sin (Δ / 2)|
        ≤ (K * |u - Δ| ^ α) / ((|u| / (2 * Real.pi)) * (|u - Δ| / (2 * Real.pi))) *
          (|Δ| / 2) := by
          gcongr
      _ = 2 * Real.pi ^ 2 * K * |Δ| / (|u| * |u - Δ| ^ (1 - α)) := by
          have hpow : |u - Δ| / |u - Δ| ^ α = |u - Δ| ^ (1 - α) := by
            rw [Real.rpow_sub huΔ_pos, Real.rpow_one]
          rw [← hpow]
          field_simp [hu_pos.ne', huΔ_pos.ne', (Real.rpow_pos_of_pos huΔ_pos α).ne',
            Real.pi_ne_zero]
      _ ≤ 2 * Real.pi ^ 2 * K * |Δ| / (|u| * ((2 / 3 : ℝ) * |u| ^ (1 - α))) := by
          gcongr
      _ = 3 * Real.pi ^ 2 * K * |Δ| * |u| ^ (α - 2) := by
          have hpow2 : |u| * |u| ^ (1 - α) = |u| ^ (2 - α) := by
            calc |u| * |u| ^ (1 - α) = |u| ^ (1 : ℝ) * |u| ^ (1 - α) := by rw [Real.rpow_one]
              _ = |u| ^ (1 + (1 - α)) := (Real.rpow_add hu_pos 1 (1 - α)).symm
              _ = |u| ^ (2 - α) := by congr 1; ring
          have hpow3 : (|u| ^ (2 - α))⁻¹ = |u| ^ (α - 2) := by
            rw [← Real.rpow_neg hu_pos.le]
            congr 1; ring
          rw [show |u| * (2 / 3 * |u| ^ (1 - α)) = 2 / 3 * (|u| * |u| ^ (1 - α)) by ring, hpow2]
          rw [← hpow3]
          field_simp [(Real.rpow_pos_of_pos hu_pos (2 - α)).ne']
  have hcot_cont_pos : ContinuousOn (fun u ↦ cot (u / 2)) (Set.Icc ε Real.pi) := by
    refine ContinuousOn.div (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn fun u hu ↦ ?_
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.1]) (by linarith [hu.2, Real.pi_pos])).ne'
  have hcot_cont_neg : ContinuousOn (fun u ↦ cot (u / 2)) (Set.Icc (-Real.pi) (-ε)) := by
    refine ContinuousOn.div (Real.continuous_cos.comp (continuous_id.div_const 2)).continuousOn
      (Real.continuous_sin.comp (continuous_id.div_const 2)).continuousOn fun u hu ↦ ?_
    have h1 : Real.sin (u / 2) = -Real.sin ((-u) / 2) := by
      rw [show u / 2 = -((-u) / 2) by ring, Real.sin_neg]
    rw [h1]
    exact neg_ne_zero.mpr
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hu.2]) (by linarith [hu.1, Real.pi_pos])).ne'
  have hT2_int_pos : IntervalIntegrable T2 volume ε Real.pi :=
    (hcot_cont_pos.const_mul (f θ - f (θ + Δ))).intervalIntegrable_of_Icc hε_pi
  have hT2_int_neg : IntervalIntegrable T2 volume (-Real.pi) (-ε) :=
    (hcot_cont_neg.const_mul (f θ - f (θ + Δ))).intervalIntegrable_of_Icc (by linarith)
  have hT2_zero : (∫ u in (-Real.pi)..(-ε), T2 u) + (∫ u in ε..Real.pi, T2 u) = 0 := by
    dsimp only [T2]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← mul_add,
      integral_cot_outer_eq_zero, mul_zero]
  have hD_int_pos : IntervalIntegrable D volume ε Real.pi :=
    hD_int.mono_set (Set.uIcc_subset_uIcc hmem_ε Set.right_mem_uIcc)
  have hD_int_neg : IntervalIntegrable D volume (-Real.pi) (-ε) :=
    hD_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hmem_neg_ε)
  have hT1_int_pos : IntervalIntegrable T1 volume ε Real.pi := by
    refine (hD_int_pos.sub hT2_int_pos).congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le hε_pi] at hu
    have h := hD_eq_T u (by rw [abs_of_pos (lt_of_lt_of_le hε0 hu.1.le)]; exact hu.1.le)
      (by rw [abs_of_pos (lt_of_lt_of_le hε0 hu.1.le)]; exact hu.2)
    change D u - T2 u = T1 u
    linarith
  have hT1_int_neg : IntervalIntegrable T1 volume (-Real.pi) (-ε) := by
    refine (hD_int_neg.sub hT2_int_neg).congr fun u hu ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hu
    have h := hD_eq_T u (by rw [abs_of_neg (a := u) (by linarith [hu.2])]; linarith [hu.2])
      (by rw [abs_of_neg (a := u) (by linarith [hu.2])]; linarith [hu.1])
    change D u - T2 u = T1 u
    linarith
  have houter_eq : (∫ u in (-Real.pi)..(-ε), D u) + (∫ u in ε..Real.pi, D u) =
      (∫ u in (-Real.pi)..(-ε), T1 u) + (∫ u in ε..Real.pi, T1 u) := by
    have hpos : ∫ u in ε..Real.pi, D u =
        (∫ u in ε..Real.pi, T1 u) + (∫ u in ε..Real.pi, T2 u) := by
      rw [← intervalIntegral.integral_add hT1_int_pos hT2_int_pos]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le hε_pi] at hu
      exact hD_eq_T u (by rw [abs_of_pos (lt_of_lt_of_le hε0 hu.1)]; exact hu.1)
        (by rw [abs_of_pos (lt_of_lt_of_le hε0 hu.1)]; exact hu.2)
    have hneg : ∫ u in (-Real.pi)..(-ε), D u =
        (∫ u in (-Real.pi)..(-ε), T1 u) + (∫ u in (-Real.pi)..(-ε), T2 u) := by
      rw [← intervalIntegral.integral_add hT1_int_neg hT2_int_neg]
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hu
      exact hD_eq_T u (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.2])
        (by rw [abs_of_neg (by linarith [hu.2])]; linarith [hu.1])
    rw [hpos, hneg]
    linarith
  have hrpow_outer : IntervalIntegrable (fun u : ℝ ↦ u ^ (α - 2)) volume ε Real.pi :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr fun h ↦ by
      rw [Set.uIcc_of_le hε_pi] at h; linarith [h.1])
  have hT1_pos_le : |∫ u in ε..Real.pi, T1 u| ≤
      3 * Real.pi ^ 2 * K * |Δ| * ∫ u in ε..Real.pi, u ^ (α - 2) := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (a := ε) (b := Real.pi)
      hε_pi (f := T1)
    have hmono : ∫ u in ε..Real.pi, |T1 u| ≤
        ∫ u in ε..Real.pi, 3 * Real.pi ^ 2 * K * |Δ| * u ^ (α - 2) := by
      refine intervalIntegral.integral_mono_on hε_pi hT1_int_pos.abs
        (hrpow_outer.const_mul _) fun u hu ↦ ?_
      have h := hT1_bound u (by rw [abs_of_pos (lt_of_lt_of_le hε0 hu.1)]; exact hu.1)
        (by rw [abs_of_pos (lt_of_lt_of_le hε0 hu.1)]; exact hu.2)
      rwa [abs_of_pos (a := u) (lt_of_lt_of_le hε0 hu.1)] at h
    rw [intervalIntegral.integral_const_mul] at hmono
    exact hle.trans hmono
  have hT1_neg_le : |∫ u in (-Real.pi)..(-ε), T1 u| ≤
      3 * Real.pi ^ 2 * K * |Δ| * ∫ u in ε..Real.pi, u ^ (α - 2) := by
    have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
      (a := -Real.pi) (b := -ε) (by linarith) (f := T1)
    have hrpow_neg : IntervalIntegrable (fun u : ℝ ↦ (-u) ^ (α - 2)) volume (-Real.pi) (-ε) :=
      ((IntervalIntegrable.iff_comp_neg (a := ε) (b := Real.pi)).mp hrpow_outer).symm
    have hmono : ∫ u in (-Real.pi)..(-ε), |T1 u| ≤
        ∫ u in (-Real.pi)..(-ε), 3 * Real.pi ^ 2 * K * |Δ| * (-u) ^ (α - 2) := by
      refine intervalIntegral.integral_mono_on (by linarith) hT1_int_neg.abs
        (hrpow_neg.const_mul _) fun u hu ↦ ?_
      have h := hT1_bound u (by rw [abs_of_neg (a := u) (by linarith [hu.2])]; linarith [hu.2])
        (by rw [abs_of_neg (a := u) (by linarith [hu.2])]; linarith [hu.1])
      rwa [abs_of_neg (a := u) (by linarith [hu.2])] at h
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_neg (fun x ↦ x ^ (α - 2)), neg_neg, neg_neg] at hmono
    exact hle.trans hmono
  have hinner_le : |∫ u in (-ε)..ε, D u| ≤ 28 * Real.pi / α * K * |Δ| ^ α := by
    have hint_s_in : IntervalIntegrable
        (fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)) volume (-ε) ε :=
      hint_shift.mono_set (Set.uIcc_subset_uIcc hmem_neg_ε hmem_ε)
    have hint_b_in : IntervalIntegrable
        (fun u ↦ (f (θ + u) - f θ) * cot (u / 2)) volume (-ε) ε :=
      hint_base.mono_set (Set.uIcc_subset_uIcc hmem_neg_ε hmem_ε)
    have hD_in : ∫ u in (-ε)..ε, D u =
        (∫ u in (-ε)..ε, (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)) -
        (∫ u in (-ε)..ε, (f (θ + u) - f θ) * cot (u / 2)) :=
      intervalIntegral.integral_sub hint_s_in hint_b_in
    have hbase_le : |∫ u in (-ε)..ε, (f (θ + u) - f θ) * cot (u / 2)| ≤
        12 * Real.pi / α * K * |Δ| ^ α := by
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (a := -ε) (b := ε) (by linarith)
        (f := fun u ↦ (f (θ + u) - f θ) * cot (u / 2))
      have hmono : ∫ u in (-ε)..ε, |(f (θ + u) - f θ) * cot (u / 2)| ≤
          ∫ u in (-ε)..ε, 2 * Real.pi * K * |u| ^ (α - 1) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint_b_in.abs
          ((intervalIntegrable_abs_rpow hα0 (-ε) ε).const_mul _) fun u hu ↦ ?_
        rw [abs_mul]
        by_cases hu0 : u = 0
        · subst hu0; simp only [add_zero, sub_self, abs_zero, zero_mul]; positivity
        · have hu_le : |u| ≤ 4 * Real.pi / 3 := by
            rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
          calc |f (θ + u) - f θ| * |cot (u / 2)|
              ≤ (K * |u| ^ α) * (2 * Real.pi / |u|) := by
                gcongr
                · exact hf θ u
                · exact abs_cot_half_le hu0 hu_le
            _ = 2 * Real.pi * K * |u| ^ (α - 1) := by
                rw [Real.rpow_sub (abs_pos.mpr hu0), Real.rpow_one]; ring
      rw [intervalIntegral.integral_const_mul, integral_abs_rpow_symm hα0 hε0.le] at hmono
      have h3a : (3 : ℝ) ^ α ≤ 3 := by
        calc (3 : ℝ) ^ α ≤ (3 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
          _ = 3 := Real.rpow_one 3
      calc |∫ u in (-ε)..ε, (f (θ + u) - f θ) * cot (u / 2)|
          ≤ 2 * Real.pi * K * (2 * (3 * |Δ|) ^ α / α) := hle.trans hmono
        _ = 4 * Real.pi * (3 : ℝ) ^ α / α * K * |Δ| ^ α := by
            rw [Real.mul_rpow (by norm_num) (abs_nonneg Δ)]; ring
        _ ≤ 4 * Real.pi * 3 / α * K * |Δ| ^ α := by gcongr
        _ = 12 * Real.pi / α * K * |Δ| ^ α := by ring
    have hshift_le : |∫ u in (-ε)..ε, (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)| ≤
        16 * Real.pi / α * K * |Δ| ^ α := by
      have hle := intervalIntegral.abs_integral_le_integral_abs (μ := volume)
        (a := -ε) (b := ε) (by linarith)
        (f := fun u ↦ (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2))
      have hint_rpow_s : IntervalIntegrable (fun u : ℝ ↦ |u - Δ| ^ (α - 1)) volume (-ε) ε := by
        simpa using (intervalIntegrable_abs_rpow hα0 (-ε - Δ) (ε - Δ)).comp_sub_right Δ
      have hmono : ∫ u in (-ε)..ε, |(f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)| ≤
          ∫ u in (-ε)..ε, 2 * Real.pi * K * |u - Δ| ^ (α - 1) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint_s_in.abs
          (hint_rpow_s.const_mul _) fun u hu ↦ ?_
        rw [abs_mul]
        by_cases huΔ : u - Δ = 0
        · have hu_eq : u = Δ := sub_eq_zero.mp huΔ
          subst hu_eq; simp only [sub_self, abs_zero, zero_mul]; positivity
        · have hle4 : |u - Δ| ≤ 4 * Real.pi / 3 := by
            have hu_b : |u| ≤ ε := abs_le.mpr hu
            calc |u - Δ| ≤ |u| + |Δ| := abs_sub u Δ
              _ ≤ 4 * |Δ| := by linarith
              _ ≤ 4 * (Real.pi / 6) := by linarith
              _ ≤ 4 * Real.pi / 3 := by linarith [Real.pi_pos]
          have hfu : |f (θ + u) - f (θ + Δ)| ≤ K * |u - Δ| ^ α := by
            have h := hf (θ + Δ) (u - Δ)
            rwa [show θ + Δ + (u - Δ) = θ + u by ring] at h
          calc |f (θ + u) - f (θ + Δ)| * |cot ((u - Δ) / 2)|
              ≤ (K * |u - Δ| ^ α) * (2 * Real.pi / |u - Δ|) := by
                gcongr; exact abs_cot_half_le huΔ hle4
            _ = 2 * Real.pi * K * |u - Δ| ^ (α - 1) := by
                rw [Real.rpow_sub (abs_pos.mpr huΔ), Real.rpow_one]; ring
      rw [intervalIntegral.integral_const_mul,
        intervalIntegral.integral_comp_sub_right (fun v ↦ |v| ^ (α - 1)) Δ] at hmono
      have hsub_int : ∫ v in (-ε - Δ)..(ε - Δ), |v| ^ (α - 1) ≤
          ∫ v in (-(4 * |Δ|))..(4 * |Δ|), |v| ^ (α - 1) := by
        have hΔb := abs_le.mp (le_refl |Δ|)
        have h1 : -(4 * |Δ|) ≤ -ε - Δ := by linarith [hΔb.1, hΔb.2]
        have h3 : ε - Δ ≤ 4 * |Δ| := by linarith [hΔb.1, hΔb.2]
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_abs_rpow hα0 (-(4 * |Δ|)) (-ε - Δ))
          (intervalIntegrable_abs_rpow hα0 (-ε - Δ) (ε - Δ))).symm
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_abs_rpow hα0 (-(4 * |Δ|)) (ε - Δ))
          (intervalIntegrable_abs_rpow hα0 (ε - Δ) (4 * |Δ|))).symm
        have hnn1 : 0 ≤ ∫ v in (-(4 * |Δ|))..(-ε - Δ), |v| ^ (α - 1) :=
          intervalIntegral.integral_nonneg h1 fun v _ ↦ Real.rpow_nonneg (abs_nonneg v) _
        have hnn2 : 0 ≤ ∫ v in (ε - Δ)..(4 * |Δ|), |v| ^ (α - 1) :=
          intervalIntegral.integral_nonneg h3 fun v _ ↦ Real.rpow_nonneg (abs_nonneg v) _
        linarith
      rw [integral_abs_rpow_symm hα0 (by positivity)] at hsub_int
      have h4a : (4 : ℝ) ^ α ≤ 4 := by
        calc (4 : ℝ) ^ α ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1
          _ = 4 := Real.rpow_one 4
      calc |∫ u in (-ε)..ε, (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)|
          ≤ 2 * Real.pi * K * (2 * (4 * |Δ|) ^ α / α) :=
            (hle.trans hmono).trans
              (mul_le_mul_of_nonneg_left hsub_int (by positivity : 0 ≤ 2 * Real.pi * K))
        _ = 4 * Real.pi * (4 : ℝ) ^ α / α * K * |Δ| ^ α := by
            rw [Real.mul_rpow (by norm_num) (abs_nonneg Δ)]; ring
        _ ≤ 4 * Real.pi * 4 / α * K * |Δ| ^ α := by gcongr
        _ = 16 * Real.pi / α * K * |Δ| ^ α := by ring
    rw [hD_in]
    calc |(∫ u in (-ε)..ε, (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)) -
          (∫ u in (-ε)..ε, (f (θ + u) - f θ) * cot (u / 2))|
        ≤ |∫ u in (-ε)..ε, (f (θ + u) - f (θ + Δ)) * cot ((u - Δ) / 2)| +
          |∫ u in (-ε)..ε, (f (θ + u) - f θ) * cot (u / 2)| := abs_sub _ _
      _ ≤ 16 * Real.pi / α * K * |Δ| ^ α + 12 * Real.pi / α * K * |Δ| ^ α := by linarith
      _ = 28 * Real.pi / α * K * |Δ| ^ α := by ring
  have htot : |∫ u in (-Real.pi)..Real.pi, D u| ≤
      6 * Real.pi ^ 2 * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2)) +
      28 * Real.pi / α * K * |Δ| ^ α := by
    rw [hD_split, houter_eq]
    calc |((∫ u in (-Real.pi)..(-ε), T1 u) + (∫ u in ε..Real.pi, T1 u)) +
          (∫ u in (-ε)..ε, D u)|
        ≤ |(∫ u in (-Real.pi)..(-ε), T1 u) + (∫ u in ε..Real.pi, T1 u)| +
          |∫ u in (-ε)..ε, D u| := abs_add_le _ _
      _ ≤ |∫ u in (-Real.pi)..(-ε), T1 u| + |∫ u in ε..Real.pi, T1 u| +
          |∫ u in (-ε)..ε, D u| := by gcongr; exact abs_add_le _ _
      _ ≤ 3 * Real.pi ^ 2 * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2)) +
          3 * Real.pi ^ 2 * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2)) +
          28 * Real.pi / α * K * |Δ| ^ α := by linarith
      _ = 6 * Real.pi ^ 2 * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2)) +
          28 * Real.pi / α * K * |Δ| ^ α := by ring
  calc 1 / (2 * Real.pi) * |∫ u in (-Real.pi)..Real.pi, D u|
      ≤ 1 / (2 * Real.pi) * (6 * Real.pi ^ 2 * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2)) +
          28 * Real.pi / α * K * |Δ| ^ α) := by gcongr
    _ = 3 * Real.pi * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2)) +
        14 / α * K * |Δ| ^ α := by
        field_simp [Real.pi_ne_zero]
        ring

/-- **Privalov's Main Theorem (1916, pp. 100 & 102), case `0 < α < 1`:**
If a `2π`-periodic function `f` satisfies a Lipschitz/Hölder condition of exponent `α ∈ (0, 1)`
with constant `K`, then its conjugate function `g` satisfies a Lipschitz/Hölder condition with
the *same* exponent `α` and explicit constant `(3π / (1 - α) + 24 / α) * K`. -/
theorem privalov_theorem_holder {f : ℝ → ℝ} {α K : ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hα0 : 0 < α) (hα1 : α < 1) (hK : 0 ≤ K)
    (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ α) (θ Δ : ℝ) :
    |conjugateFunction f (θ + Δ) - conjugateFunction f θ| ≤
      (3 * Real.pi / (1 - α) + 24 / α) * K * |Δ| ^ α := by
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    simp only [add_zero, sub_self, abs_zero]
    have : 0 < 1 - α := by linarith
    positivity
  · by_cases hsmall : |Δ| ≤ Real.pi / 6
    · have hmain := privalov_small_increment_bound hper hα0 hα1.le hK hf θ hΔ0 hsmall
      set ε : ℝ := 3 * |Δ|
      have hε0 : 0 < ε := by positivity
      have hε_pi : ε ≤ Real.pi := by linarith [Real.pi_pos]
      have hint_val : ∫ u in ε..Real.pi, u ^ (α - 2) =
          (ε ^ (α - 1) - Real.pi ^ (α - 1)) / (1 - α) := by
        rw [integral_rpow (Or.inr ⟨by linarith, fun h ↦ by
          rw [Set.uIcc_of_le hε_pi] at h; linarith [h.1]⟩)]
        have h1 : α - 2 + 1 = α - 1 := by ring
        rw [h1, div_eq_div_iff (by linarith) (by linarith)]
        ring
      have hint_le : ∫ u in ε..Real.pi, u ^ (α - 2) ≤ |Δ| ^ (α - 1) / (1 - α) := by
        rw [hint_val]
        have h1a : 0 < 1 - α := by linarith
        have hpi_nn : 0 ≤ Real.pi ^ (α - 1) := Real.rpow_nonneg Real.pi_pos.le _
        have hε_le_Δ : ε ^ (α - 1) ≤ |Δ| ^ (α - 1) :=
          Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hΔ0) (by linarith) (by linarith)
        gcongr
        linarith
      have hΔ_prod : |Δ| * (|Δ| ^ (α - 1) / (1 - α)) = |Δ| ^ α / (1 - α) := by
        have h1 : |Δ| * |Δ| ^ (α - 1) = |Δ| ^ α := by
          calc |Δ| * |Δ| ^ (α - 1) = |Δ| ^ (1 : ℝ) * |Δ| ^ (α - 1) := by rw [Real.rpow_one]
            _ = |Δ| ^ (1 + (α - 1)) := (Real.rpow_add (abs_pos.mpr hΔ0) 1 (α - 1)).symm
            _ = |Δ| ^ α := by congr 1; ring
        rw [← mul_div_assoc, h1]
      have hstep1 : 3 * Real.pi * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2)) ≤
          3 * Real.pi / (1 - α) * K * |Δ| ^ α := by
        calc 3 * Real.pi * K * |Δ| * (∫ u in ε..Real.pi, u ^ (α - 2))
            ≤ 3 * Real.pi * K * |Δ| * (|Δ| ^ (α - 1) / (1 - α)) := by gcongr
          _ = 3 * Real.pi * K * (|Δ| * (|Δ| ^ (α - 1) / (1 - α))) := by ring
          _ = 3 * Real.pi * K * (|Δ| ^ α / (1 - α)) := by rw [hΔ_prod]
          _ = 3 * Real.pi / (1 - α) * K * |Δ| ^ α := by ring
      have hstep2 : 14 / α * K * |Δ| ^ α ≤ 24 / α * K * |Δ| ^ α := by
        have : 0 ≤ K * |Δ| ^ α := by positivity
        have : (14 : ℝ) / α ≤ 24 / α := by gcongr; norm_num
        nlinarith
      linarith
    · push Not at hsmall
      have hb1 := abs_conjugateFunction_le hper hα0 hK hf (θ + Δ)
      have hb2 := abs_conjugateFunction_le hper hα0 hK hf θ
      have h6a : (6 : ℝ) ^ α ≤ 6 := by
        calc (6 : ℝ) ^ α ≤ (6 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hα1.le
          _ = 6 := Real.rpow_one 6
      have hpi_le : Real.pi ^ α ≤ 6 * |Δ| ^ α := by
        calc Real.pi ^ α = (6 * (Real.pi / 6)) ^ α := by ring_nf
          _ = (6 : ℝ) ^ α * (Real.pi / 6) ^ α := Real.mul_rpow (by norm_num) (by positivity)
          _ ≤ 6 * |Δ| ^ α := by gcongr
      calc |conjugateFunction f (θ + Δ) - conjugateFunction f θ|
          ≤ |conjugateFunction f (θ + Δ)| + |conjugateFunction f θ| := abs_sub _ _
        _ ≤ 2 * Real.pi ^ α / α * K + 2 * Real.pi ^ α / α * K := by linarith
        _ = 4 / α * K * Real.pi ^ α := by ring
        _ ≤ 4 / α * K * (6 * |Δ| ^ α) := by gcongr
        _ = 24 / α * K * |Δ| ^ α := by ring
        _ ≤ (3 * Real.pi / (1 - α) + 24 / α) * K * |Δ| ^ α := by
            have : 0 ≤ 3 * Real.pi / (1 - α) * K * |Δ| ^ α := by
              have : 0 < 1 - α := by linarith
              positivity
            linarith

/-- **Privalov's Theorem for `α = 1` (p. 102), logarithmic modulus of continuity:**
If `f` is `2π`-periodic and Lipschitz (`|f(θ + δ) - f(θ)| ≤ K |δ|`), then for
`0 < |Δ| ≤ 1 / 2`,
`|g(θ + Δ) - g(θ)| ≤ 6π K |Δ| log(1 / |Δ|) + 14 K |Δ|`. -/
theorem privalov_theorem_lipschitz_log {f : ℝ → ℝ} {K : ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hK : 0 ≤ K) (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ|)
    (θ : ℝ) {Δ : ℝ} (hΔ0 : Δ ≠ 0) (hΔ_le : |Δ| ≤ 1 / 2) :
    |conjugateFunction f (θ + Δ) - conjugateFunction f θ| ≤
      6 * Real.pi * K * |Δ| * Real.log (1 / |Δ|) + 14 * K * |Δ| := by
  have hf1 : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ (1 : ℝ) := by
    intro θ' δ'; simpa [Real.rpow_one] using hf θ' δ'
  have hΔ_pi6 : |Δ| ≤ Real.pi / 6 := by linarith [Real.pi_gt_three]
  have hmain := privalov_small_increment_bound hper zero_lt_one le_rfl hK hf1 θ hΔ0 hΔ_pi6
  set ε : ℝ := 3 * |Δ|
  have hε0 : 0 < ε := by positivity
  have hint_val : ∫ u in ε..Real.pi, u ^ ((1 : ℝ) - 2) = Real.log (Real.pi / ε) := by
    have hcongr : ∫ u in ε..Real.pi, u ^ ((1 : ℝ) - 2) = ∫ u in ε..Real.pi, u⁻¹ := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      rw [show (1 : ℝ) - 2 = -1 by norm_num, Real.rpow_neg_one]
    rw [hcongr, integral_inv_of_pos hε0 Real.pi_pos]
  have hlog_le : Real.log (Real.pi / ε) ≤ 2 * Real.log (1 / |Δ|) := by
    have hsplit : Real.pi / ε = (Real.pi / 3) * (1 / |Δ|) := by
      dsimp only [ε]; field_simp [(abs_pos.mpr hΔ0).ne']
    rw [hsplit, Real.log_mul (by positivity) (by positivity)]
    have h1 : Real.pi / 3 ≤ 1 / |Δ| := by
      have h2 : (2 : ℝ) ≤ 1 / |Δ| := by
        rw [le_div_iff₀ (abs_pos.mpr hΔ0)]; linarith
      linarith [Real.pi_lt_four]
    have h2 : Real.log (Real.pi / 3) ≤ Real.log (1 / |Δ|) :=
      Real.log_le_log (by positivity) h1
    linarith
  rw [hint_val, Real.rpow_one, div_one] at hmain
  calc |conjugateFunction f (θ + Δ) - conjugateFunction f θ|
      ≤ 3 * Real.pi * K * |Δ| * Real.log (Real.pi / ε) + 14 * K * |Δ| := hmain
    _ ≤ 3 * Real.pi * K * |Δ| * (2 * Real.log (1 / |Δ|)) + 14 * K * |Δ| := by gcongr
    _ = 6 * Real.pi * K * |Δ| * Real.log (1 / |Δ|) + 14 * K * |Δ| := by ring

/-- **Privalov's Theorem for `α = 1` (pp. 100 & 102), Hölder corollary:**
If `f` is `2π`-periodic and Lipschitz (`α = 1`), then for every `η ∈ (0, 1)`, its conjugate
function `g` satisfies a Lipschitz/Hölder condition of exponent `1 - η`
(*d'exposant aussi voisin qu'on voudra de 1*). -/
theorem privalov_theorem_lipschitz_holder {f : ℝ → ℝ} {K : ℝ}
    (hper : Function.Periodic f (2 * Real.pi))
    (hK : 0 ≤ K) (hf : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ|)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) (θ Δ : ℝ) :
    |conjugateFunction f (θ + Δ) - conjugateFunction f θ| ≤
      (6 * Real.pi / η + 8 * Real.pi) * K * |Δ| ^ (1 - η) := by
  have hf1 : ∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ| ^ (1 : ℝ) := by
    intro θ' δ'; simpa [Real.rpow_one] using hf θ' δ'
  by_cases hΔ0 : Δ = 0
  · subst hΔ0
    simp only [add_zero, sub_self, abs_zero]
    positivity
  · by_cases hsmall : |Δ| ≤ 1 / 2
    · have hlog := privalov_theorem_lipschitz_log hper hK hf θ hΔ0 hsmall
      have hxpos : 0 < |Δ| := abs_pos.mpr hΔ0
      have hlog_pow : |Δ| ^ η * Real.log (1 / |Δ|) ≤ 1 / η := by
        have h1 : Real.log (1 / |Δ| ^ η) ≤ 1 / |Δ| ^ η := by
          have := Real.log_le_sub_one_of_pos (div_pos one_pos (Real.rpow_pos_of_pos hxpos η))
          linarith
        have h2 : Real.log (1 / |Δ| ^ η) = η * Real.log (1 / |Δ|) := by
          rw [one_div, Real.log_inv, Real.log_rpow hxpos, one_div, Real.log_inv]
          ring
        rw [h2] at h1
        have h3 : |Δ| ^ η * (η * Real.log (1 / |Δ|)) ≤ 1 := by
          calc |Δ| ^ η * (η * Real.log (1 / |Δ|))
              ≤ |Δ| ^ η * (1 / |Δ| ^ η) := by gcongr
            _ = 1 := mul_one_div_cancel (Real.rpow_pos_of_pos hxpos η).ne'
        rw [le_div_iff₀ hη0]
        linarith
      have hΔ_split : |Δ| = |Δ| ^ η * |Δ| ^ (1 - η) := by
        rw [← Real.rpow_add hxpos, show η + (1 - η) = 1 by ring, Real.rpow_one]
      have hΔ_le1 : |Δ| ^ η ≤ 1 := Real.rpow_le_one hxpos.le (by linarith) hη0.le
      have hterm1 : 6 * Real.pi * K * |Δ| * Real.log (1 / |Δ|) ≤
          6 * Real.pi / η * K * |Δ| ^ (1 - η) := by
        calc 6 * Real.pi * K * |Δ| * Real.log (1 / |Δ|)
            = 6 * Real.pi * K * (|Δ| ^ η * |Δ| ^ (1 - η)) * Real.log (1 / |Δ|) := by
                rw [← hΔ_split]
          _ = 6 * Real.pi * K * (|Δ| ^ η * Real.log (1 / |Δ|)) * |Δ| ^ (1 - η) := by ring
          _ ≤ 6 * Real.pi * K * (1 / η) * |Δ| ^ (1 - η) := by gcongr
          _ = 6 * Real.pi / η * K * |Δ| ^ (1 - η) := by ring
      have hterm2 : 14 * K * |Δ| ≤ 8 * Real.pi * K * |Δ| ^ (1 - η) := by
        have h14 : (14 : ℝ) ≤ 8 * Real.pi := by linarith [Real.pi_gt_three]
        calc 14 * K * |Δ|
            = 14 * K * (|Δ| ^ η * |Δ| ^ (1 - η)) := by rw [← hΔ_split]
          _ = 14 * K * |Δ| ^ η * |Δ| ^ (1 - η) := by ring
          _ ≤ 8 * Real.pi * K * 1 * |Δ| ^ (1 - η) := by gcongr
          _ = 8 * Real.pi * K * |Δ| ^ (1 - η) := by ring
      calc |conjugateFunction f (θ + Δ) - conjugateFunction f θ|
          ≤ 6 * Real.pi * K * |Δ| * Real.log (1 / |Δ|) + 14 * K * |Δ| := hlog
        _ ≤ 6 * Real.pi / η * K * |Δ| ^ (1 - η) + 8 * Real.pi * K * |Δ| ^ (1 - η) :=
            add_le_add hterm1 hterm2
        _ = (6 * Real.pi / η + 8 * Real.pi) * K * |Δ| ^ (1 - η) := by ring
    · push Not at hsmall
      have hb1 := abs_conjugateFunction_le hper zero_lt_one hK hf1 (θ + Δ)
      have hb2 := abs_conjugateFunction_le hper zero_lt_one hK hf1 θ
      rw [Real.rpow_one, div_one] at hb1 hb2
      have h2_le : (1 / 2 : ℝ) ≤ |Δ| ^ (1 - η) := by
        calc (1 / 2 : ℝ) = (1 / 2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 2 : ℝ) ^ (1 - η) :=
              Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith)
          _ ≤ |Δ| ^ (1 - η) := Real.rpow_le_rpow (by norm_num) hsmall.le (by linarith)
      calc |conjugateFunction f (θ + Δ) - conjugateFunction f θ|
          ≤ |conjugateFunction f (θ + Δ)| + |conjugateFunction f θ| := abs_sub _ _
        _ ≤ 2 * Real.pi * K + 2 * Real.pi * K := by linarith
        _ = 8 * Real.pi * K * (1 / 2) := by ring
        _ ≤ 8 * Real.pi * K * |Δ| ^ (1 - η) := by gcongr
        _ ≤ (6 * Real.pi / η + 8 * Real.pi) * K * |Δ| ^ (1 - η) := by
            have : 0 ≤ 6 * Real.pi / η * K * |Δ| ^ (1 - η) := by positivity
            linarith

/-! ### Part 4: Privalov's counterexample for `α = 1` (pp. 102–103) -/

/-- Privalov's counterexample function (p. 102):
`f(θ) = ∑_{n=1}^∞ (a_n / n²) cos(nθ)` (indexed by `n : ℕ` with frequency `n + 1`). -/
noncomputable def counterexampleF (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑' n : ℕ, a n * Real.cos ((n + 1 : ℝ) * θ) / ((n + 1 : ℝ) ^ 2)

/-- The conjugate Fourier series of `counterexampleF a`:
`g(θ) = ∑_{n=1}^∞ (a_n / n²) sin(nθ)` (p. 102 prints a minus sign in front of the sum,
while the boundary integral of Fatou gives `+∑`; both share identical Lipschitz behavior). -/
noncomputable def counterexampleG (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  ∑' n : ℕ, a n * Real.sin ((n + 1 : ℝ) * θ) / ((n + 1 : ℝ) ^ 2)

/-- The derivative series of `counterexampleF a` (p. 102):
`f'(θ) = -∑_{n=1}^∞ (a_n / n) sin(nθ)`, defined as the ordered limit of partial sums
(since the sine series converges uniformly but only conditionally when `∑ a_n / n = ∞`). -/
noncomputable def counterexampleFDeriv (a : ℕ → ℝ) (θ : ℝ) : ℝ :=
  limUnder atTop
    (fun N ↦ -∑ n ∈ Finset.range N, a n * Real.sin ((n + 1 : ℝ) * θ) / (n + 1 : ℝ))

lemma summable_inv_nat_succ_sq : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ 2)) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

lemma summable_inv_nat_succ_three_halves :
    Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℝ) ^ (3 / 2 : ℝ))) := by
  have h : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.mpr (by norm_num)
  simpa [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h

lemma summable_counterexampleF_term {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n) (θ : ℝ) :
    Summable (fun n : ℕ ↦ a n * Real.cos ((n + 1 : ℝ) * θ) / ((n + 1 : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded (summable_inv_nat_succ_sq.mul_left (a 0)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (ha_nn n),
    abs_of_pos (a := ((n + 1 : ℝ) ^ 2)) (by positivity)]
  calc a n * |Real.cos ((n + 1 : ℝ) * θ)| / (n + 1 : ℝ) ^ 2
      ≤ a 0 * 1 / (n + 1 : ℝ) ^ 2 := by
        gcongr
        · exact ha_nn 0
        · exact ha_anti (Nat.zero_le n)
        · exact Real.abs_cos_le_one _
    _ = a 0 * (1 / (n + 1 : ℝ) ^ 2) := by ring

lemma summable_counterexampleG_term {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n) (θ : ℝ) :
    Summable (fun n : ℕ ↦ a n * Real.sin ((n + 1 : ℝ) * θ) / ((n + 1 : ℝ) ^ 2)) := by
  refine Summable.of_norm_bounded (summable_inv_nat_succ_sq.mul_left (a 0)) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (ha_nn n),
    abs_of_pos (a := ((n + 1 : ℝ) ^ 2)) (by positivity)]
  calc a n * |Real.sin ((n + 1 : ℝ) * θ)| / (n + 1 : ℝ) ^ 2
      ≤ a 0 * 1 / (n + 1 : ℝ) ^ 2 := by
        gcongr
        · exact ha_nn 0
        · exact ha_anti (Nat.zero_le n)
        · exact Real.abs_sin_le_one _
    _ = a 0 * (1 / (n + 1 : ℝ) ^ 2) := by ring

theorem counterexampleF_periodic (a : ℕ → ℝ) :
    Function.Periodic (counterexampleF a) (2 * Real.pi) := by
  intro θ
  unfold counterexampleF
  congr 1; ext n
  have h : (n + 1 : ℝ) * (θ + 2 * Real.pi) =
      (n + 1 : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_add_nat_mul_two_pi]

/-- Telescoping identity for the conjugate Dirichlet sine sum. -/
lemma two_mul_sin_half_mul_sum_sin (θ : ℝ) (k : ℕ) :
    2 * Real.sin (θ / 2) * (∑ j ∈ Finset.range k, Real.sin ((j + 1 : ℝ) * θ)) =
      Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ) := by
  induction k with
  | zero =>
    simp [div_eq_inv_mul]
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have htrig : 2 * Real.sin (θ / 2) * Real.sin (((k : ℝ) + 1) * θ) =
        Real.cos (((k : ℝ) + 1 / 2) * θ) - Real.cos ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) := by
      have h1 : (((k : ℝ) + 1 / 2) * θ) = ((k : ℝ) + 1) * θ - θ / 2 := by ring
      have h2 : ((((k + 1 : ℕ) : ℝ) + 1 / 2) * θ) = ((k : ℝ) + 1) * θ + θ / 2 := by
        push_cast; ring
      rw [h1, h2, Real.cos_sub, Real.cos_add]
      ring
    linarith

/-- Uniform Dirichlet-type bound `|∑_{j=1}^k sin(jθ)| ≤ π / θ` for `0 < θ ≤ π`. -/
lemma abs_sum_sin_le {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ Real.pi) (k : ℕ) :
    |∑ j ∈ Finset.range k, Real.sin ((j + 1 : ℝ) * θ)| ≤ Real.pi / θ := by
  have hsin_ge : θ / Real.pi ≤ Real.sin (θ / 2) := by
    have h := Real.mul_le_sin (by linarith : 0 ≤ θ / 2) (by linarith : θ / 2 ≤ Real.pi / 2)
    have heq : 2 / Real.pi * (θ / 2) = θ / Real.pi := by ring
    linarith
  have hsin_pos : 0 < Real.sin (θ / 2) := lt_of_lt_of_le (div_pos hθ0 Real.pi_pos) hsin_ge
  have hprod : |2 * Real.sin (θ / 2) * (∑ j ∈ Finset.range k, Real.sin ((j + 1 : ℝ) * θ))| ≤ 2 := by
    rw [two_mul_sin_half_mul_sum_sin]
    calc |Real.cos (θ / 2) - Real.cos (((k : ℝ) + 1 / 2) * θ)|
        ≤ |Real.cos (θ / 2)| + |Real.cos (((k : ℝ) + 1 / 2) * θ)| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
      _ = 2 := by norm_num
  rw [abs_mul, abs_of_pos (by linarith : 0 < 2 * Real.sin (θ / 2))] at hprod
  have hle1 : |∑ j ∈ Finset.range k, Real.sin ((j + 1 : ℝ) * θ)| ≤ 1 / Real.sin (θ / 2) := by
    rw [le_div_iff₀ hsin_pos]; linarith
  calc |∑ j ∈ Finset.range k, Real.sin ((j + 1 : ℝ) * θ)|
      ≤ 1 / Real.sin (θ / 2) := hle1
    _ ≤ 1 / (θ / Real.pi) := by gcongr
    _ = Real.pi / θ := one_div_div _ _

/-- Abel summation by parts on `Finset.Ico P (P + m + 1)`. -/
lemma sum_Ico_abel (b D : ℕ → ℝ) (P m : ℕ) :
    ∑ n ∈ Finset.Ico P (P + m + 1), b n * (D (n + 1) - D n) =
      b (P + m) * D (P + m + 1) - b P * D P +
      ∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1)) * D (n + 1) := by
  induction m with
  | zero =>
    simp
    ring
  | succ m ih =>
    have h1 : P + (m + 1) + 1 = (P + m + 1) + 1 := by omega
    have h2 : P + (m + 1) = (P + m) + 1 := by omega
    rw [h1, Finset.sum_Ico_succ_top (by omega), ih, h2, Finset.sum_Ico_succ_top (by omega)]
    ring

/-- Telescoping sum of differences on `Finset.Ico P (P + m)`. -/
lemma sum_Ico_sub_succ (b : ℕ → ℝ) (P m : ℕ) :
    ∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1)) = b P - b (P + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h : P + (m + 1) = (P + m) + 1 := by omega
    rw [h, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- Uniform Cauchy tail bound for Privalov's derivative sine series (Chaundy–Jolliffe criterion):
for antitone `a_n ≥ 0`, `|∑_{n=M}^{N-1} (a_n / (n + 1)) sin((n + 1) θ)| ≤ (π + 2) a_M`
uniformly for all `θ ∈ ℝ` and all `M ≤ N`. -/
lemma abs_sum_Ico_deriv_le {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ n, 0 ≤ a n)
    {M N : ℕ} (hMN : M ≤ N) (θ : ℝ) :
    |∑ n ∈ Finset.Ico M N, a n * Real.sin ((n + 1 : ℝ) * θ) / (n + 1 : ℝ)| ≤
      (Real.pi + 2) * a M := by
  -- Reduce θ to [0, π] by 2π-periodicity and oddness of sin
  suffices hred : ∀ φ : ℝ, 0 ≤ φ → φ ≤ Real.pi →
      |∑ n ∈ Finset.Ico M N, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)| ≤
        (Real.pi + 2) * a M by
    set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
    set ψ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hψ_ge : -Real.pi ≤ ψ := by
      have hk : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have := (le_div_iff₀ h2pi).mp hk
      linarith
    have hψ_le : ψ ≤ Real.pi := by
      have hk : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have := (div_lt_iff₀ h2pi).mp hk
      linarith
    have hper_sum : ∑ n ∈ Finset.Ico M N, a n * Real.sin ((n + 1 : ℝ) * θ) / (n + 1 : ℝ) =
        ∑ n ∈ Finset.Ico M N, a n * Real.sin ((n + 1 : ℝ) * ψ) / (n + 1 : ℝ) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have heq : (n + 1 : ℝ) * θ =
          (n + 1 : ℝ) * ψ + (((n + 1 : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) := by
        push_cast; simp only [ψ]; ring
      rw [heq, Real.sin_add_int_mul_two_pi]
    rw [hper_sum]
    rcases le_total 0 ψ with hψ0 | hψ0
    · exact hred ψ hψ0 hψ_le
    · have hodd : ∑ n ∈ Finset.Ico M N, a n * Real.sin ((n + 1 : ℝ) * ψ) / (n + 1 : ℝ) =
          -(∑ n ∈ Finset.Ico M N, a n * Real.sin ((n + 1 : ℝ) * (-ψ)) / (n + 1 : ℝ)) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [mul_neg, Real.sin_neg]; ring
      rw [hodd, abs_neg]
      exact hred (-ψ) (by linarith) (by linarith)
  intro φ hφ0 hφ1
  rcases hφ0.eq_or_lt with rfl | hφ_pos
  · simp only [mul_zero, Real.sin_zero, mul_zero, zero_div, Finset.sum_const_zero, abs_zero]
    have := ha_nn M
    positivity
  -- Split Ico M N at P = min N (max M K) where K = ⌊π / φ⌋₊
  set K : ℕ := ⌊Real.pi / φ⌋₊
  set Q : ℕ := max M K
  set P : ℕ := min N Q
  have hMP : M ≤ P := le_min hMN (le_max_left M K)
  have hPN : P ≤ N := min_le_left N Q
  have hsplit : ∑ n ∈ Finset.Ico M N, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ) =
      (∑ n ∈ Finset.Ico M P, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)) +
      (∑ n ∈ Finset.Ico P N, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)) :=
    (Finset.sum_Ico_consecutive _ hMP hPN).symm
  -- First piece: n ∈ Ico M P (empty if M ≥ K, otherwise at most K terms each ≤ a M * φ)
  have hpart1 : |∑ n ∈ Finset.Ico M P, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)| ≤
      Real.pi * a M := by
    by_cases hMK : M ≥ K
    · have hP : P = M := by omega
      rw [hP, Finset.Ico_self, Finset.sum_empty, abs_zero]
      have := ha_nn M; positivity
    · have hPK : P ≤ K := by omega
      calc |∑ n ∈ Finset.Ico M P, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)|
          ≤ ∑ n ∈ Finset.Ico M P, |a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Ico M P, (a M * φ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hnM : M ≤ n := (Finset.mem_Ico.mp hn).1
            rw [abs_div, abs_mul, abs_of_nonneg (ha_nn n),
              abs_of_pos (a := (n + 1 : ℝ)) (by positivity)]
            have hsin : |Real.sin ((n + 1 : ℝ) * φ)| ≤ (n + 1 : ℝ) * φ := by
              calc |Real.sin ((n + 1 : ℝ) * φ)| ≤ |(n + 1 : ℝ) * φ| := Real.abs_sin_le_abs
                _ = (n + 1 : ℝ) * φ := abs_of_pos (by positivity)
            calc a n * |Real.sin ((n + 1 : ℝ) * φ)| / (n + 1 : ℝ)
                ≤ a M * ((n + 1 : ℝ) * φ) / (n + 1 : ℝ) := by
                  gcongr
                  · exact ha_nn M
                  · exact ha_anti hnM
              _ = a M * φ := by field_simp [(by positivity : (0 : ℝ) < n + 1).ne']
        _ = ((Finset.Ico M P).card : ℝ) * (a M * φ) := by simp
        _ ≤ (K : ℝ) * (a M * φ) := by
            have hcard : (Finset.Ico M P).card ≤ K := by rw [Nat.card_Ico]; omega
            have hnn : 0 ≤ a M * φ := mul_nonneg (ha_nn M) hφ_pos.le
            gcongr
        _ ≤ (Real.pi / φ) * (a M * φ) := by
            have hK_le : (K : ℝ) ≤ Real.pi / φ := Nat.floor_le (div_nonneg Real.pi_pos.le hφ_pos.le)
            have hnn : 0 ≤ a M * φ := mul_nonneg (ha_nn M) hφ_pos.le
            gcongr
        _ = Real.pi * a M := by field_simp [hφ_pos.ne']
  -- Second piece: n ∈ Ico P N via Abel summation
  have hpart2 : |∑ n ∈ Finset.Ico P N, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)| ≤
      2 * a M := by
    by_cases hPN_eq : P = N
    · rw [hPN_eq, Finset.Ico_self, Finset.sum_empty, abs_zero]
      have := ha_nn M; positivity
    · have hPQ : P = Q := by omega
      have hPN_lt : P < N := lt_of_le_of_ne hPN hPN_eq
      set m : ℕ := N - P - 1
      have hN_eq : N = P + m + 1 := by omega
      let b : ℕ → ℝ := fun n ↦ a n / (n + 1 : ℝ)
      let D : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, Real.sin ((j + 1 : ℝ) * φ)
      have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ div_nonneg (ha_nn n) (by positivity)
      have hb_anti : Antitone b := fun i j hij ↦ by
        dsimp only [b]
        exact div_le_div₀ (ha_nn i) (ha_anti hij) (by positivity) (by gcongr)
      have hrewrite : ∑ n ∈ Finset.Ico P N, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ) =
          ∑ n ∈ Finset.Ico P (P + m + 1), b n * (D (n + 1) - D n) := by
        rw [hN_eq]
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        dsimp only [b, D]
        rw [Finset.sum_range_succ, add_sub_cancel_left]
        ring
      rw [hrewrite, sum_Ico_abel]
      have hD_le : ∀ k, |D k| ≤ Real.pi / φ := abs_sum_sin_le hφ_pos hφ1
      have hsum_le : |∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1)) * D (n + 1)| ≤
          (b P - b (P + m)) * (Real.pi / φ) := by
        calc |∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1)) * D (n + 1)|
            ≤ ∑ n ∈ Finset.Ico P (P + m), |(b n - b (n + 1)) * D (n + 1)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1)) * (Real.pi / φ) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              have hdiff_nn : 0 ≤ b n - b (n + 1) := sub_nonneg.mpr (hb_anti (Nat.le_succ n))
              rw [abs_mul, abs_of_nonneg hdiff_nn]
              gcongr
              exact hD_le (n + 1)
          _ = (∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1))) * (Real.pi / φ) :=
              (Finset.sum_mul _ _ _).symm
          _ = (b P - b (P + m)) * (Real.pi / φ) := by rw [sum_Ico_sub_succ]
      have hP_ge_K : K ≤ P := by omega
      have hP_gt : Real.pi / φ < (P : ℝ) + 1 := by
        have h1 : Real.pi / φ < (K : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (K : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr hP_ge_K
        linarith
      have hbP_bound : b P * (Real.pi / φ) ≤ a M := by
        dsimp only [b]
        calc a P / ((P : ℝ) + 1) * (Real.pi / φ)
            = a P * ((Real.pi / φ) / ((P : ℝ) + 1)) := by ring
          _ ≤ a M * 1 := by
              gcongr
              · exact ha_nn M
              · exact ha_anti hMP
              · exact (div_le_one (by positivity)).mpr hP_gt.le
          _ = a M := mul_one _
      calc |b (P + m) * D (P + m + 1) - b P * D P +
            ∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1)) * D (n + 1)|
          ≤ |b (P + m) * D (P + m + 1) - b P * D P| +
            |∑ n ∈ Finset.Ico P (P + m), (b n - b (n + 1)) * D (n + 1)| := abs_add_le _ _
        _ ≤ |b (P + m) * D (P + m + 1)| + |b P * D P| +
            (b P - b (P + m)) * (Real.pi / φ) := by
            gcongr
            exact abs_sub _ _
        _ ≤ b (P + m) * (Real.pi / φ) + b P * (Real.pi / φ) +
            (b P - b (P + m)) * (Real.pi / φ) := by
            rw [abs_mul, abs_of_nonneg (hb_nn (P + m)), abs_mul, abs_of_nonneg (hb_nn P)]
            gcongr
            · exact hb_nn (P + m)
            · exact hD_le (P + m + 1)
            · exact hb_nn P
            · exact hD_le P
        _ = 2 * (b P * (Real.pi / φ)) := by ring
        _ ≤ 2 * a M := by linarith
  rw [hsplit]
  calc |(∑ n ∈ Finset.Ico M P, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)) +
        (∑ n ∈ Finset.Ico P N, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ))|
      ≤ |∑ n ∈ Finset.Ico M P, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)| +
        |∑ n ∈ Finset.Ico P N, a n * Real.sin ((n + 1 : ℝ) * φ) / (n + 1 : ℝ)| := abs_add_le _ _
    _ ≤ Real.pi * a M + 2 * a M := add_le_add hpart1 hpart2
    _ = (Real.pi + 2) * a M := by ring

/-- **Uniform convergence of the derivative series (p. 102):**
For antitone `a_n ≥ 0` with `a_n → 0`, the partial sums `-∑_{n=1}^N (a_n / n) sin(nθ)` converge
uniformly on `ℝ` to `counterexampleFDeriv a`. -/
theorem counterexampleFDeriv_tendstoUniformly {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n) (ha_lim : Tendsto a atTop (𝓝 0)) :
    TendstoUniformly
      (fun N θ ↦ -∑ n ∈ Finset.range N, a n * Real.sin ((n + 1 : ℝ) * θ) / (n + 1 : ℝ))
      (counterexampleFDeriv a) atTop := by
  let S : ℕ → ℝ → ℝ :=
    fun N θ ↦ -∑ n ∈ Finset.range N, a n * Real.sin ((n + 1 : ℝ) * θ) / (n + 1 : ℝ)
  have htail : ∀ {M N : ℕ}, M ≤ N → ∀ θ : ℝ, |S N θ - S M θ| ≤ (Real.pi + 2) * a M := by
    intro M N hMN θ
    have hsub : S N θ - S M θ =
        -(∑ k ∈ Finset.Ico M N, a k * Real.sin ((k + 1 : ℝ) * θ) / (k + 1 : ℝ)) := by
      dsimp only [S]
      have := Finset.sum_range_add_sum_Ico
        (fun k ↦ a k * Real.sin ((k + 1 : ℝ) * θ) / (k + 1 : ℝ)) hMN
      linarith
    rw [hsub, abs_neg]
    exact abs_sum_Ico_deriv_le ha_anti ha_nn hMN θ
  have hpt : ∀ θ : ℝ, Tendsto (fun N ↦ S N θ) atTop (𝓝 (counterexampleFDeriv a θ)) := by
    intro θ
    have hcauchy : CauchySeq (fun N ↦ S N θ) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      have hlim : Tendsto (fun M ↦ (Real.pi + 2) * a M) atTop (𝓝 0) := by
        simpa using ha_lim.const_mul (Real.pi + 2)
      obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim) ε hε
      refine ⟨M₀, fun m hm n hn ↦ ?_⟩
      rw [Real.dist_eq]
      rcases le_total m n with hmn | hnm
      · rw [abs_sub_comm]
        have hM := hM₀ m hm
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (ha_nn m))] at hM
        exact lt_of_le_of_lt (htail hmn θ) hM
      · have hM := hM₀ n hn
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (ha_nn n))] at hM
        exact lt_of_le_of_lt (htail hnm θ) hM
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have heq : counterexampleFDeriv a θ = L := hL.limUnder_eq
    rwa [heq]
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun M ↦ (Real.pi + 2) * a M) atTop (𝓝 0) := by
    simpa using ha_lim.const_mul (Real.pi + 2)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε / 2) (by linarith)
  rw [Filter.eventually_atTop]
  refine ⟨M₀, fun M hM θ ↦ ?_⟩
  rw [Real.dist_eq]
  have hlim_sub : Tendsto (fun N ↦ |S N θ - S M θ|) atTop (𝓝 |counterexampleFDeriv a θ - S M θ|) :=
    ((hpt θ).sub tendsto_const_nhds).abs
  have hle : |counterexampleFDeriv a θ - S M θ| ≤ (Real.pi + 2) * a M := by
    refine le_of_tendsto hlim_sub ?_
    filter_upwards [Filter.eventually_ge_atTop M] with N hMN
    exact htail hMN θ
  have hM_lt := hM₀ M hM
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (ha_nn M))] at hM_lt
  linarith

/-- **Continuous differentiability of `counterexampleF` (p. 102):**
`f(θ) = ∑ (a_n / n²) cos(nθ)` has continuous derivative `f'(θ) = -∑ (a_n / n) sin(nθ)`. -/
theorem counterexampleF_hasDerivAt {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n) (ha_lim : Tendsto a atTop (𝓝 0)) (θ : ℝ) :
    HasDerivAt (counterexampleF a) (counterexampleFDeriv a θ) θ := by
  let F : ℕ → ℝ → ℝ :=
    fun N x ↦ ∑ n ∈ Finset.range N, a n * Real.cos ((n + 1 : ℝ) * x) / ((n + 1 : ℝ) ^ 2)
  let F' : ℕ → ℝ → ℝ :=
    fun N x ↦ -∑ n ∈ Finset.range N, a n * Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ)
  have hunif : TendstoUniformly F' (counterexampleFDeriv a) atTop :=
    counterexampleFDeriv_tendstoUniformly ha_anti ha_nn ha_lim
  have hderiv : ∀ N x, HasDerivAt (F N) (F' N x) x := by
    intro N x
    have hsum : HasDerivAt (F N)
        (∑ n ∈ Finset.range N, -(a n * Real.sin ((n + 1 : ℝ) * x) / (n + 1 : ℝ))) x := by
      dsimp only [F]
      refine HasDerivAt.fun_sum fun n _ ↦ ?_
      have h1 : HasDerivAt (fun y : ℝ ↦ (n + 1 : ℝ) * y) (n + 1 : ℝ) x := by
        simpa using (hasDerivAt_id x).const_mul (n + 1 : ℝ)
      have h2 : HasDerivAt (fun y : ℝ ↦ Real.cos ((n + 1 : ℝ) * y))
          (-Real.sin ((n + 1 : ℝ) * x) * (n + 1 : ℝ)) x := by
        simpa [Function.comp_def] using (Real.hasDerivAt_cos ((n + 1 : ℝ) * x)).comp x h1
      have h3 := (h2.const_mul (a n)).div_const ((n + 1 : ℝ) ^ 2)
      convert h3 using 1
      have hn : (n + 1 : ℝ) ≠ 0 := by positivity
      field_simp [hn]
    simpa [F', Finset.sum_neg_distrib] using hsum
  have hpt : ∀ x : ℝ, Tendsto (fun N ↦ F N x) atTop (𝓝 (counterexampleF a x)) := fun x ↦
    (summable_counterexampleF_term ha_anti ha_nn x).hasSum.tendsto_sum_nat
  exact hasDerivAt_of_tendstoUniformly hunif (Filter.Eventually.of_forall hderiv) hpt θ

/-- **Lipschitz property (`α = 1`) of `counterexampleF` (p. 102):**
Since `f'` is continuous and `2π`-periodic, `f'` is bounded and `f` satisfies a Lipschitz
condition of exponent `1`. -/
theorem counterexampleF_lipschitz {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n) (ha_lim : Tendsto a atTop (𝓝 0)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ θ δ : ℝ, |counterexampleF a (θ + δ) - counterexampleF a θ| ≤ K * |δ| := by
  have hunif := counterexampleFDeriv_tendstoUniformly ha_anti ha_nn ha_lim
  have hcont_deriv : Continuous (counterexampleFDeriv a) := by
    refine hunif.continuous (Filter.Eventually.of_forall fun N ↦ ?_).frequently
    refine Continuous.neg ?_
    refine continuous_finsetSum _ fun n _ ↦ ?_
    fun_prop
  have hper_deriv : Function.Periodic (counterexampleFDeriv a) (2 * Real.pi) := by
    intro θ
    have h1 := hunif.tendsto_at (θ + 2 * Real.pi)
    have h2 := hunif.tendsto_at θ
    have heq : ∀ N, -(∑ n ∈ Finset.range N,
        a n * Real.sin ((n + 1 : ℝ) * (θ + 2 * Real.pi)) / (n + 1 : ℝ)) =
        -(∑ n ∈ Finset.range N, a n * Real.sin ((n + 1 : ℝ) * θ) / (n + 1 : ℝ)) := by
      intro N
      congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_
      have h : (n + 1 : ℝ) * (θ + 2 * Real.pi) =
          (n + 1 : ℝ) * θ + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
      rw [h, Real.sin_add_nat_mul_two_pi]
    simp_rw [heq] at h1
    exact tendsto_nhds_unique h1 h2
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (-Real.pi) Real.pi) hcont_deriv.continuousOn
  set K : ℝ := max M 0
  have hK0 : 0 ≤ K := le_max_right M 0
  have hbound : ∀ x : ℝ, ‖counterexampleFDeriv a x‖ ≤ K := by
    intro x
    set k : ℤ := ⌊(x + Real.pi) / (2 * Real.pi)⌋
    set y : ℝ := x - (k : ℝ) * (2 * Real.pi)
    have hy_mem : y ∈ Set.Icc (-Real.pi) Real.pi := by
      have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hk1 : (k : ℝ) ≤ (x + Real.pi) / (2 * Real.pi) := Int.floor_le _
      have hk2 : (x + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
      constructor
      · linarith [(le_div_iff₀ h2pi).mp hk1]
      · linarith [(div_lt_iff₀ h2pi).mp hk2]
    have hxy : counterexampleFDeriv a x = counterexampleFDeriv a y := by
      have h : x = y + (k : ℝ) * (2 * Real.pi) := by simp only [y]; ring
      rw [h, hper_deriv.int_mul k y]
    rw [hxy]
    exact (hM y hy_mem).trans (le_max_left M 0)
  refine ⟨K, hK0, fun θ δ ↦ ?_⟩
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := counterexampleF a) (f' := counterexampleFDeriv a) (s := Set.univ) (C := K)
    (fun x _ ↦ (counterexampleF_hasDerivAt ha_anti ha_nn ha_lim x).hasDerivWithinAt)
    (fun x _ ↦ hbound x) convex_univ (Set.mem_univ θ) (Set.mem_univ (θ + δ))
  simpa [Real.norm_eq_abs, add_sub_cancel_left] using hmvt

/-- Elementary integral `∫_{-π}^{π} cos(k u) du = 0` for `k ≥ 1`. -/
lemma integral_cos_nat_succ (n : ℕ) :
    ∫ u in (-Real.pi)..Real.pi, Real.cos ((n + 1 : ℝ) * u) = 0 := by
  have hk : (n + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ x ∈ Set.uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun u ↦ Real.sin ((n + 1 : ℝ) * u) / (n + 1 : ℝ))
        (Real.cos ((n + 1 : ℝ) * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun u : ℝ ↦ (n + 1 : ℝ) * u) (n + 1 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n + 1 : ℝ)
    have h2 : HasDerivAt (fun u : ℝ ↦ Real.sin ((n + 1 : ℝ) * u))
        (Real.cos ((n + 1 : ℝ) * x) * (n + 1 : ℝ)) x := by
      simpa [Function.comp_def] using (Real.hasDerivAt_sin ((n + 1 : ℝ) * x)).comp x h1
    simpa [mul_div_cancel_right₀ _ hk] using h2.div_const (n + 1 : ℝ)
  have hint : IntervalIntegrable (fun u ↦ Real.cos ((n + 1 : ℝ) * u)) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h1 : Real.sin ((n + 1 : ℝ) * Real.pi) = 0 := by
    simpa [Nat.cast_add, Nat.cast_one] using Real.sin_nat_mul_pi (n + 1)
  have h2 : Real.sin ((n + 1 : ℝ) * (-Real.pi)) = 0 := by
    rw [mul_neg, Real.sin_neg, h1, neg_zero]
  rw [h1, h2]
  ring

/-- Fundamental trigonometric conjugate integral:
`∫_{-π}^{π} sin((n + 1) u) cot(u / 2) du = 2π` for all `n : ℕ`. -/
lemma integral_sin_mul_cot (n : ℕ) :
    ∫ u in (-Real.pi)..Real.pi, Real.sin ((n + 1 : ℝ) * u) * cot (u / 2) = 2 * Real.pi := by
  induction n with
  | zero =>
    have hcongr : ∫ u in (-Real.pi)..Real.pi, Real.sin ((0 + 1 : ℝ) * u) * cot (u / 2) =
        ∫ u in (-Real.pi)..Real.pi, (1 + Real.cos u) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu0 hu
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
      have hu_ne : u ≠ 0 := hu0
      have hsin_ne : Real.sin (u / 2) ≠ 0 := by
        have hge := abs_sin_half_ge (x := u) (by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos])
        intro hs; rw [hs, abs_zero] at hge
        have : 0 < |u| / (2 * Real.pi) := div_pos (abs_pos.mpr hu_ne) (by positivity)
        linarith
      rw [zero_add, one_mul, cot]
      have hsin2 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
        have := Real.sin_two_mul (u / 2); rwa [show 2 * (u / 2) = u by ring] at this
      have hcos2 : Real.cos u = 2 * Real.cos (u / 2) ^ 2 - 1 := by
        have := Real.cos_two_mul (u / 2); rwa [show 2 * (u / 2) = u by ring] at this
      rw [hsin2, hcos2]
      field_simp [hsin_ne]
      ring
    simp only [Nat.cast_zero]
    rw [hcongr, intervalIntegral.integral_add intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _)]
    have hcos0 : ∫ u in (-Real.pi)..Real.pi, Real.cos u = 0 := by simp
    rw [hcos0, add_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  | succ n ih =>
    have hdiff : ∫ u in (-Real.pi)..Real.pi,
        (Real.sin (((n + 1 : ℕ) + 1 : ℝ) * u) - Real.sin ((n + 1 : ℝ) * u)) * cot (u / 2) =
        ∫ u in (-Real.pi)..Real.pi,
          (Real.cos (((n + 1 : ℕ) + 1 : ℝ) * u) + Real.cos ((n + 1 : ℝ) * u)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with u hu0 hu
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
      have hsin_ne : Real.sin (u / 2) ≠ 0 := by
        have hge := abs_sin_half_ge (x := u) (by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos])
        intro hs; rw [hs, abs_zero] at hge
        have : 0 < |u| / (2 * Real.pi) := div_pos (abs_pos.mpr hu0) (by positivity)
        linarith
      rw [cot]
      have h1 : (((n + 1 : ℕ) + 1 : ℝ) * u) = ((n : ℝ) + 3 / 2) * u + u / 2 := by
        push_cast; ring
      have h2 : ((n + 1 : ℝ) * u) = ((n : ℝ) + 3 / 2) * u - u / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub, Real.cos_add, Real.cos_sub]
      field_simp [hsin_ne]
      ring
    have hint_n : ∀ m : ℕ, IntervalIntegrable (fun u ↦ Real.sin ((m + 1 : ℝ) * u) * cot (u / 2))
        volume (-Real.pi) Real.pi := by
      intro m
      have hmeas : AEStronglyMeasurable (fun u ↦ Real.sin ((m + 1 : ℝ) * u) * cot (u / 2))
          (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.mul
          (measurable_cot.comp (measurable_id.div_const 2))).aestronglyMeasurable
      refine (intervalIntegrable_const (c := 2 * Real.pi * (m + 1 : ℝ))).mono_fun' hmeas ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
      dsimp only
      rw [Real.norm_eq_abs, abs_mul]
      by_cases hu0 : u = 0
      · subst hu0; simp only [mul_zero, Real.sin_zero, abs_zero, zero_mul]; positivity
      · have hle : |u| ≤ 4 * Real.pi / 3 := by
          rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
        have hsin : |Real.sin ((m + 1 : ℝ) * u)| ≤ (m + 1 : ℝ) * |u| := by
          calc |Real.sin ((m + 1 : ℝ) * u)| ≤ |(m + 1 : ℝ) * u| := Real.abs_sin_le_abs
            _ = (m + 1 : ℝ) * |u| := by rw [abs_mul, abs_of_pos (by positivity)]
        calc |Real.sin ((m + 1 : ℝ) * u)| * |cot (u / 2)|
            ≤ ((m + 1 : ℝ) * |u|) * (2 * Real.pi / |u|) := by
              gcongr; exact abs_cot_half_le hu0 hle
          _ = 2 * Real.pi * (m + 1 : ℝ) := by field_simp [(abs_pos.mpr hu0).ne']
    have hsub_eq : ∫ u in (-Real.pi)..Real.pi,
        (Real.sin (((n + 1 : ℕ) + 1 : ℝ) * u) - Real.sin ((n + 1 : ℝ) * u)) * cot (u / 2) =
        (∫ u in (-Real.pi)..Real.pi, Real.sin (((n + 1 : ℕ) + 1 : ℝ) * u) * cot (u / 2)) -
        (∫ u in (-Real.pi)..Real.pi, Real.sin ((n + 1 : ℝ) * u) * cot (u / 2)) := by
      have hfun : (fun u ↦ (Real.sin (((n + 1 : ℕ) + 1 : ℝ) * u) -
            Real.sin ((n + 1 : ℝ) * u)) * cot (u / 2)) =
          fun u ↦ Real.sin (((n + 1 : ℕ) + 1 : ℝ) * u) * cot (u / 2) -
            Real.sin ((n + 1 : ℝ) * u) * cot (u / 2) := by ext u; ring
      rw [hfun, intervalIntegral.integral_sub (hint_n (n + 1)) (hint_n n)]
    have hcos_sum : ∫ u in (-Real.pi)..Real.pi,
        (Real.cos (((n + 1 : ℕ) + 1 : ℝ) * u) + Real.cos ((n + 1 : ℝ) * u)) = 0 := by
      have hc1 : IntervalIntegrable (fun u ↦ Real.cos (((n + 1 : ℕ) + 1 : ℝ) * u))
          volume (-Real.pi) Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      have hc2 : IntervalIntegrable (fun u ↦ Real.cos ((n + 1 : ℝ) * u))
          volume (-Real.pi) Real.pi :=
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hc1 hc2,
        integral_cos_nat_succ (n + 1), integral_cos_nat_succ n, add_zero]
    rw [hsub_eq, hcos_sum] at hdiff
    linarith

/-- The conjugate function of `t ↦ cos((n + 1) t)` is `θ ↦ sin((n + 1) θ)`. -/
theorem conjugateFunction_cos_nat (n : ℕ) (θ : ℝ) :
    conjugateFunction (fun t ↦ Real.cos ((n + 1 : ℝ) * t)) θ = Real.sin ((n + 1 : ℝ) * θ) := by
  have hper : Function.Periodic (fun t ↦ Real.cos ((n + 1 : ℝ) * t)) (2 * Real.pi) := by
    intro t; dsimp only
    have h : (n + 1 : ℝ) * (t + 2 * Real.pi) =
        (n + 1 : ℝ) * t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi]
  rw [conjugateFunction_eq_centered hper θ]
  have hexpand : (fun u ↦ (Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)) *
      cot (u / 2)) =
      fun u ↦ Real.cos ((n + 1 : ℝ) * θ) * ((Real.cos ((n + 1 : ℝ) * u) - 1) * cot (u / 2)) -
        Real.sin ((n + 1 : ℝ) * θ) * (Real.sin ((n + 1 : ℝ) * u) * cot (u / 2)) := by
    ext u
    rw [mul_add, Real.cos_add]
    ring
  rw [hexpand]
  have hint_even : IntervalIntegrable
      (fun u ↦ (Real.cos ((n + 1 : ℝ) * u) - 1) * cot (u / 2)) volume (-Real.pi) Real.pi := by
    have hmeas : AEStronglyMeasurable
        (fun u ↦ (Real.cos ((n + 1 : ℝ) * u) - 1) * cot (u / 2))
        (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
      (((Real.continuous_cos.comp (continuous_const.mul continuous_id)).sub
        continuous_const).measurable.mul
        (measurable_cot.comp (measurable_id.div_const 2))).aestronglyMeasurable
    refine (intervalIntegrable_const (c := 2 * Real.pi * (n + 1 : ℝ))).mono_fun' hmeas ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
    dsimp only; rw [Real.norm_eq_abs, abs_mul]
    by_cases hu0 : u = 0
    · subst hu0; simp only [mul_zero, Real.cos_zero, sub_self, abs_zero, zero_mul]; positivity
    · have hle : |u| ≤ 4 * Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
      have hcos_sub : |Real.cos ((n + 1 : ℝ) * u) - 1| ≤ (n + 1 : ℝ) * |u| := by
        calc |Real.cos ((n + 1 : ℝ) * u) - 1|
            = |Real.cos ((n + 1 : ℝ) * u) - Real.cos 0| := by rw [Real.cos_zero]
          _ ≤ |(n + 1 : ℝ) * u - 0| := Real.abs_cos_sub_cos_le _ _
          _ = (n + 1 : ℝ) * |u| := by rw [sub_zero, abs_mul, abs_of_pos (by positivity)]
      calc |Real.cos ((n + 1 : ℝ) * u) - 1| * |cot (u / 2)|
          ≤ ((n + 1 : ℝ) * |u|) * (2 * Real.pi / |u|) := by
            gcongr; exact abs_cot_half_le hu0 hle
        _ = 2 * Real.pi * (n + 1 : ℝ) := by field_simp [(abs_pos.mpr hu0).ne']
  have hint_odd : IntervalIntegrable
      (fun u ↦ Real.sin ((n + 1 : ℝ) * u) * cot (u / 2)) volume (-Real.pi) Real.pi := by
    have hmeas : AEStronglyMeasurable (fun u ↦ Real.sin ((n + 1 : ℝ) * u) * cot (u / 2))
        (volume.restrict (uIoc (-Real.pi) Real.pi)) :=
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable.mul
        (measurable_cot.comp (measurable_id.div_const 2))).aestronglyMeasurable
    refine (intervalIntegrable_const (c := 2 * Real.pi * (n + 1 : ℝ))).mono_fun' hmeas ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr ?_
    refine Filter.Eventually.of_forall fun u hu ↦ ?_
    rw [Set.uIoc_of_le (by linarith [Real.pi_pos])] at hu
    dsimp only; rw [Real.norm_eq_abs, abs_mul]
    by_cases hu0 : u = 0
    · subst hu0; simp only [mul_zero, Real.sin_zero, abs_zero, zero_mul]; positivity
    · have hle : |u| ≤ 4 * Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
      have hsin : |Real.sin ((n + 1 : ℝ) * u)| ≤ (n + 1 : ℝ) * |u| := by
        calc |Real.sin ((n + 1 : ℝ) * u)| ≤ |(n + 1 : ℝ) * u| := Real.abs_sin_le_abs
          _ = (n + 1 : ℝ) * |u| := by rw [abs_mul, abs_of_pos (by positivity)]
      calc |Real.sin ((n + 1 : ℝ) * u)| * |cot (u / 2)|
          ≤ ((n + 1 : ℝ) * |u|) * (2 * Real.pi / |u|) := by
            gcongr; exact abs_cot_half_le hu0 hle
        _ = 2 * Real.pi * (n + 1 : ℝ) := by field_simp [(abs_pos.mpr hu0).ne']
  have hzero : ∫ u in (-Real.pi)..Real.pi, (Real.cos ((n + 1 : ℝ) * u) - 1) * cot (u / 2) = 0 := by
    have hcomp := intervalIntegral.integral_comp_neg
      (fun u ↦ (Real.cos ((n + 1 : ℝ) * u) - 1) * cot (u / 2)) (a := -Real.pi) (b := Real.pi)
    simp only [neg_neg] at hcomp
    have hneg : (fun u ↦ (Real.cos ((n + 1 : ℝ) * (-u)) - 1) * cot (-u / 2)) =
        fun u ↦ -((Real.cos ((n + 1 : ℝ) * u) - 1) * cot (u / 2)) := by
      ext u
      rw [mul_neg, Real.cos_neg, show -u / 2 = -(u / 2) by ring, cot_neg]
      ring
    rw [hneg, intervalIntegral.integral_neg] at hcomp
    linarith
  rw [intervalIntegral.integral_sub (hint_even.const_mul _) (hint_odd.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hzero, integral_sin_mul_cot n]
  field_simp [Real.pi_ne_zero]
  ring

/-- **Conjugate function of Privalov's counterexample (p. 102):**
`conjugateFunction (counterexampleF a) θ = counterexampleG a θ`. -/
theorem counterexample_conjugateFunction_eq {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n) (θ : ℝ) :
    conjugateFunction (counterexampleF a) θ = counterexampleG a θ := by
  rw [conjugateFunction_eq_centered (counterexampleF_periodic a) θ]
  let F : ℕ → ℝ → ℝ := fun n u ↦
    (a n / ((n + 1 : ℝ) ^ 2)) *
      (Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)) * cot (u / 2)
  have hsum_eq : ∀ u : ℝ, (counterexampleF a (θ + u) - counterexampleF a θ) * cot (u / 2) =
      ∑' n : ℕ, F n u := by
    intro u
    unfold counterexampleF
    rw [← (summable_counterexampleF_term ha_anti ha_nn (θ + u)).tsum_sub
      (summable_counterexampleF_term ha_anti ha_nn θ), ← tsum_mul_right]
    congr 1; ext n; dsimp only [F]; ring
  simp_rw [hsum_eq]
  rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  set μ : Measure ℝ := volume.restrict (Set.Ioc (-Real.pi) Real.pi)
  have hcos_half : ∀ x y : ℝ, |Real.cos x - Real.cos y| ≤ 2 * |x - y| ^ (1 / 2 : ℝ) := by
    intro x y
    by_cases h1 : |x - y| ≤ 1
    · calc |Real.cos x - Real.cos y| ≤ |x - y| := Real.abs_cos_sub_cos_le x y
        _ = |x - y| ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ |x - y| ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) h1 (by norm_num) (by norm_num)
        _ ≤ 2 * |x - y| ^ (1 / 2 : ℝ) := by
            have := Real.rpow_nonneg (abs_nonneg (x - y)) (1 / 2 : ℝ); linarith
    · push Not at h1
      calc |Real.cos x - Real.cos y|
          ≤ |Real.cos x| + |Real.cos y| := abs_sub _ _
        _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
        _ = 2 * 1 ^ (1 / 2 : ℝ) := by norm_num
        _ ≤ 2 * |x - y| ^ (1 / 2 : ℝ) := by gcongr
  have hint_half : Integrable (fun u : ℝ ↦ |u| ^ (-(1 / 2) : ℝ)) μ := by
    have h := intervalIntegrable_abs_rpow (α := 1 / 2) (by norm_num) (-Real.pi) Real.pi
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num] at h
    exact h.1
  have hF_bound : ∀ n : ℕ, ∀ u ∈ Set.Ioc (-Real.pi) Real.pi,
      ‖F n u‖ ≤ (4 * Real.pi * a 0 / (n + 1 : ℝ) ^ (3 / 2 : ℝ)) * |u| ^ (-(1 / 2) : ℝ) := by
    intro n u hu
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_div, abs_of_nonneg (ha_nn n),
      abs_of_pos (by positivity)]
    by_cases hu0 : u = 0
    · subst hu0
      simp only [add_zero, sub_self, abs_zero, mul_zero, zero_mul]
      have := ha_nn 0; positivity
    · have hu_le : |u| ≤ 4 * Real.pi / 3 := by
        rw [abs_le]; constructor <;> linarith [hu.1, hu.2, Real.pi_pos]
      have hc := hcos_half ((n + 1 : ℝ) * (θ + u)) ((n + 1 : ℝ) * θ)
      have hdiff : (n + 1 : ℝ) * (θ + u) - (n + 1 : ℝ) * θ = (n + 1 : ℝ) * u := by ring
      have hn_pos : (0 : ℝ) < n + 1 := by positivity
      have hu_pos : 0 < |u| := abs_pos.mpr hu0
      have ha_le : a n ≤ a 0 := ha_anti (Nat.zero_le n)
      have ha0_nn : 0 ≤ a 0 := ha_nn 0
      rw [hdiff, abs_mul, abs_of_pos hn_pos,
        Real.mul_rpow hn_pos.le (abs_nonneg u)] at hc
      have hcot := abs_cot_half_le hu0 hu_le
      calc a n / (n + 1 : ℝ) ^ 2 *
            |Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)| *
            |cot (u / 2)|
          ≤ a 0 / (n + 1 : ℝ) ^ 2 * (2 * (n + 1 : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ)) *
            (2 * Real.pi / |u|) := by
            have hc' : |Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)| ≤
                2 * (n + 1 : ℝ) ^ (1 / 2 : ℝ) * |u| ^ (1 / 2 : ℝ) := by linarith
            gcongr
        _ = 4 * Real.pi * a 0 * ((n + 1 : ℝ) ^ (1 / 2 : ℝ) / (n + 1 : ℝ) ^ (2 : ℝ)) *
            (|u| ^ (1 / 2 : ℝ) / |u| ^ (1 : ℝ)) := by
            rw [Real.rpow_one, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            ring
        _ = (4 * Real.pi * a 0 / (n + 1 : ℝ) ^ (3 / 2 : ℝ)) * |u| ^ (-(1 / 2) : ℝ) := by
            rw [← Real.rpow_sub hn_pos, ← Real.rpow_sub hu_pos,
              show (1 / 2 : ℝ) - 2 = -(3 / 2) by norm_num,
              show (1 / 2 : ℝ) - 1 = -(1 / 2) by norm_num,
              Real.rpow_neg hn_pos.le, div_eq_mul_inv]
            ring
  have hF_int : ∀ n : ℕ, Integrable (F n) μ := by
    intro n
    have hmeas : AEStronglyMeasurable (F n) μ := by
      dsimp only [F]
      refine ((measurable_const.mul
        (((Real.continuous_cos.comp (continuous_const.mul (continuous_const.add continuous_id))).sub
          continuous_const).measurable)).mul
        (measurable_cot.comp (measurable_id.div_const 2))).aestronglyMeasurable
    refine (hint_half.const_mul (4 * Real.pi * a 0 / (n + 1 : ℝ) ^ (3 / 2 : ℝ))).mono' hmeas ?_
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_
    exact Filter.Eventually.of_forall (hF_bound n)
  have hF_sum : Summable (fun n : ℕ ↦ ∫ u, ‖F n u‖ ∂μ) := by
    set I0 : ℝ := ∫ u, |u| ^ (-(1 / 2) : ℝ) ∂μ
    have hI0_nn : 0 ≤ I0 := integral_nonneg fun u ↦ Real.rpow_nonneg (abs_nonneg u) _
    refine Summable.of_nonneg_of_le
      (fun n ↦ integral_nonneg fun u ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_inv_nat_succ_three_halves.mul_left (4 * Real.pi * a 0 * I0))
    have hle : ∫ u, ‖F n u‖ ∂μ ≤
        ∫ u, (4 * Real.pi * a 0 / (n + 1 : ℝ) ^ (3 / 2 : ℝ)) * |u| ^ (-(1 / 2) : ℝ) ∂μ := by
      refine integral_mono_ae (hF_int n).norm (hint_half.const_mul _) ?_
      refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr ?_
      exact Filter.Eventually.of_forall (hF_bound n)
    rw [integral_const_mul] at hle
    calc ∫ u, ‖F n u‖ ∂μ ≤ 4 * Real.pi * a 0 / (n + 1 : ℝ) ^ (3 / 2 : ℝ) * I0 := hle
      _ = 4 * Real.pi * a 0 * I0 * (1 / (n + 1 : ℝ) ^ (3 / 2 : ℝ)) := by ring
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, ← tsum_mul_left]
  unfold counterexampleG
  congr 1; ext n
  dsimp only [F, μ]
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hfactor : (fun u ↦ a n / (n + 1 : ℝ) ^ 2 *
      (Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)) * cot (u / 2)) =
      fun u ↦ (a n / (n + 1 : ℝ) ^ 2) *
        ((Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)) * cot (u / 2)) := by
    ext u; ring
  rw [hfactor, intervalIntegral.integral_const_mul]
  have hcos_conj := conjugateFunction_cos_nat n θ
  have hper_cos : Function.Periodic (fun t ↦ Real.cos ((n + 1 : ℝ) * t)) (2 * Real.pi) := by
    intro t; dsimp only
    have h : (n + 1 : ℝ) * (t + 2 * Real.pi) =
        (n + 1 : ℝ) * t + ((n + 1 : ℕ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [h, Real.cos_add_nat_mul_two_pi]
  rw [conjugateFunction_eq_centered hper_cos θ] at hcos_conj
  have hrearr : -(1 / (2 * Real.pi)) * (a n / (n + 1 : ℝ) ^ 2 *
      ∫ u in (-Real.pi)..Real.pi,
        (Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)) * cot (u / 2)) =
      (a n / (n + 1 : ℝ) ^ 2) * (-(1 / (2 * Real.pi)) *
        ∫ u in (-Real.pi)..Real.pi,
          (Real.cos ((n + 1 : ℝ) * (θ + u)) - Real.cos ((n + 1 : ℝ) * θ)) * cot (u / 2)) := by
    ring
  rw [hrearr, hcos_conj]
  ring

/-- **Non-Lipschitzness of the conjugate function (pp. 102–103):**
For any antitone `a_n ≥ 0` with `∑ a_n / (n + 1) = +∞`, the conjugate function
`g = conjugateFunction (counterexampleF a)` does NOT satisfy a Lipschitz condition of
exponent `1`. -/
theorem counterexample_conjugate_not_lipschitz {a : ℕ → ℝ} (ha_anti : Antitone a)
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_div : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n / (n + 1 : ℝ)) atTop atTop) :
    ∀ C : ℝ, ∃ θ δ : ℝ,
      |conjugateFunction (counterexampleF a) (θ + δ) - conjugateFunction (counterexampleF a) θ| >
        C * |δ| := by
  intro C
  set B : ℝ := (Real.pi / 2) * (max C 0 + 1) + a 0
  obtain ⟨N, hN⟩ := (Filter.tendsto_atTop_atTop.mp ha_div) B
  set M : ℕ := max N 1
  have hM_ge : B ≤ ∑ n ∈ Finset.range M, a n / (n + 1 : ℝ) := hN M (le_max_left N 1)
  have hM_pos : 0 < M := lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1)
  set δ : ℝ := Real.pi / (2 * (M : ℝ))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨0, δ, ?_⟩
  rw [zero_add, counterexample_conjugateFunction_eq ha_anti ha_nn δ,
    counterexample_conjugateFunction_eq ha_anti ha_nn 0]
  have hg0 : counterexampleG a 0 = 0 := by
    simp [counterexampleG]
  rw [hg0, sub_zero, abs_of_pos hδ_pos]
  -- Split counterexampleG a δ into Finset.range M and the tail ∑' k, term (M + k)
  have hsumG := summable_counterexampleG_term ha_anti ha_nn δ
  have hsplit := (hsumG.sum_add_tsum_nat_add M).symm
  -- Lower bound the finite sum over range M
  have hhead : (2 / Real.pi) * δ * (∑ n ∈ Finset.range M, a n / (n + 1 : ℝ)) ≤
      ∑ n ∈ Finset.range M, a n * Real.sin ((n + 1 : ℝ) * δ) / ((n + 1 : ℝ) ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn_lt : n < M := Finset.mem_range.mp hn
    have harg_le : (n + 1 : ℝ) * δ ≤ Real.pi / 2 := by
      have hn1 : (n + 1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hn_lt
      dsimp only [δ]
      calc (n + 1 : ℝ) * (Real.pi / (2 * (M : ℝ)))
          ≤ (M : ℝ) * (Real.pi / (2 * (M : ℝ))) := by gcongr
        _ = Real.pi / 2 := by field_simp [(Nat.cast_pos.mpr hM_pos).ne']
    have hsin := Real.mul_le_sin (by positivity : 0 ≤ (n + 1 : ℝ) * δ) harg_le
    calc 2 / Real.pi * δ * (a n / (n + 1 : ℝ))
        = a n * (2 / Real.pi * ((n + 1 : ℝ) * δ)) / ((n + 1 : ℝ) ^ 2) := by
          field_simp [(by positivity : (0 : ℝ) < n + 1).ne', Real.pi_ne_zero]
      _ ≤ a n * Real.sin ((n + 1 : ℝ) * δ) / ((n + 1 : ℝ) ^ 2) := by
          gcongr
          exact ha_nn n
  -- Upper bound the magnitude of the tail via telescoping 1 / (m * (m + 1))
  have htail_bound : |∑' k : ℕ,
      a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) / (((M + k : ℕ) + 1 : ℝ) ^ 2)| ≤
      (2 * a 0 / Real.pi) * δ := by
    have htelesc : HasSum (fun k : ℕ ↦ (1 : ℝ) / ((M + k : ℕ) : ℝ) -
        (1 : ℝ) / (((M + k : ℕ) + 1 : ℝ))) (1 / (M : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hpart : ∀ K : ℕ, (∑ k ∈ Finset.range K,
            ((1 : ℝ) / ((M + k : ℕ) : ℝ) - 1 / (((M + k : ℕ) + 1 : ℝ)))) =
            1 / (M : ℝ) - 1 / ((M + K : ℕ) : ℝ) := by
          intro K
          induction K with
          | zero => simp
          | succ K ih =>
            rw [Finset.sum_range_succ, ih]
            push_cast
            ring
        simp_rw [hpart]
        have hzero : Tendsto (fun K : ℕ ↦ (1 : ℝ) / ((M + K : ℕ) : ℝ)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun K : ℕ ↦ ((M + K : ℕ) : ℝ)) atTop atTop := by
            simp_rw [Nat.cast_add]
            exact tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop (R := ℝ))
          exact tendsto_const_nhds.div_atTop h1
        simpa using tendsto_const_nhds.sub hzero
      · intro k
        have h1 : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by
          have : 0 < M + k := Nat.add_pos_left hM_pos k
          exact_mod_cast this
        have h2 : ((M + k : ℕ) : ℝ) ≤ ((M + k : ℕ) + 1 : ℝ) := by linarith
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    have htail_sum : Summable (fun k : ℕ ↦
        a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) / (((M + k : ℕ) + 1 : ℝ) ^ 2)) :=
      hsumG.comp_injective (add_right_injective M)
    have hnorm_le : ∀ k : ℕ,
        ‖a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) / (((M + k : ℕ) + 1 : ℝ) ^ 2)‖ ≤
        a 0 * ((1 : ℝ) / ((M + k : ℕ) : ℝ) - (1 : ℝ) / (((M + k : ℕ) + 1 : ℝ))) := by
      intro k
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (ha_nn (M + k)),
        abs_of_pos (a := (((M + k : ℕ) + 1 : ℝ) ^ 2)) (by positivity)]
      have hm_pos : (0 : ℝ) < ((M + k : ℕ) : ℝ) := by
        have : 0 < M + k := Nat.add_pos_left hM_pos k
        exact_mod_cast this
      have hfrac : (1 : ℝ) / (((M + k : ℕ) + 1 : ℝ) ^ 2) ≤
          (1 : ℝ) / ((M + k : ℕ) : ℝ) - (1 : ℝ) / (((M + k : ℕ) + 1 : ℝ)) := by
        have heq : (1 : ℝ) / ((M + k : ℕ) : ℝ) - (1 : ℝ) / (((M + k : ℕ) + 1 : ℝ)) =
            1 / (((M + k : ℕ) : ℝ) * (((M + k : ℕ) + 1 : ℝ))) := by
          field_simp [hm_pos.ne', (by linarith : ((M + k : ℕ) : ℝ) + 1 ≠ 0)]
          ring
        rw [heq]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      calc a (M + k) * |Real.sin (((M + k : ℕ) + 1 : ℝ) * δ)| / (((M + k : ℕ) + 1 : ℝ) ^ 2)
          ≤ a 0 * 1 / (((M + k : ℕ) + 1 : ℝ) ^ 2) := by
            gcongr
            · exact ha_nn 0
            · exact ha_anti (Nat.zero_le _)
            · exact Real.abs_sin_le_one _
        _ = a 0 * (1 / (((M + k : ℕ) + 1 : ℝ) ^ 2)) := by ring
        _ ≤ a 0 * ((1 : ℝ) / ((M + k : ℕ) : ℝ) - (1 : ℝ) / (((M + k : ℕ) + 1 : ℝ))) := by
            gcongr; exact ha_nn 0
    calc |∑' k : ℕ,
          a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) / (((M + k : ℕ) + 1 : ℝ) ^ 2)|
        = ‖∑' k : ℕ,
          a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) / (((M + k : ℕ) + 1 : ℝ) ^ 2)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∑' k : ℕ,
          ‖a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) / (((M + k : ℕ) + 1 : ℝ) ^ 2)‖ :=
          norm_tsum_le_tsum_norm htail_sum.norm
      _ ≤ ∑' k : ℕ,
          a 0 * ((1 : ℝ) / ((M + k : ℕ) : ℝ) - (1 : ℝ) / (((M + k : ℕ) + 1 : ℝ))) :=
          htail_sum.norm.tsum_le_tsum hnorm_le (htelesc.summable.mul_left (a 0))
      _ = a 0 * (1 / (M : ℝ)) := by rw [tsum_mul_left, htelesc.tsum_eq]
      _ = (2 * a 0 / Real.pi) * δ := by
          dsimp only [δ]; field_simp [Real.pi_ne_zero, (Nat.cast_pos.mpr hM_pos).ne']
  -- Combine head lower bound and tail upper bound
  have hg_ge : ((2 / Real.pi) * (∑ n ∈ Finset.range M, a n / (n + 1 : ℝ)) -
      2 * a 0 / Real.pi) * δ ≤ counterexampleG a δ := by
    unfold counterexampleG
    rw [hsplit]
    have htail_ge : -((2 * a 0 / Real.pi) * δ) ≤
        ∑' k : ℕ, a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) /
          (((M + k : ℕ) + 1 : ℝ) ^ 2) := (abs_le.mp htail_bound).1
    have hcomm : (∑' k : ℕ, a (k + M) * Real.sin ((((k + M : ℕ) : ℝ) + 1) * δ) /
        ((((k + M : ℕ) : ℝ) + 1) ^ 2)) =
        ∑' k : ℕ, a (M + k) * Real.sin (((M + k : ℕ) + 1 : ℝ) * δ) /
          (((M + k : ℕ) + 1 : ℝ) ^ 2) := by
      congr 1; ext k; rw [Nat.add_comm k M]
    rw [hcomm]
    linarith
  have hgt : C * δ < counterexampleG a δ := by
    have hstep1 : (max C 0 + 1) * δ ≤
        ((2 / Real.pi) * (∑ n ∈ Finset.range M, a n / (n + 1 : ℝ)) - 2 * a 0 / Real.pi) * δ := by
      gcongr
      have h1 : 2 / Real.pi * B - 2 * a 0 / Real.pi = max C 0 + 1 := by
        dsimp only [B]; field_simp [Real.pi_ne_zero]; ring
      have h2 : 2 / Real.pi * B ≤ 2 / Real.pi * ∑ n ∈ Finset.range M, a n / (n + 1 : ℝ) := by
        gcongr
      linarith
    have hstep2 : C * δ < (max C 0 + 1) * δ := by
      have : C < max C 0 + 1 := lt_of_le_of_lt (le_max_left C 0) (by linarith)
      exact mul_lt_mul_of_pos_right this hδ_pos
    linarith
  exact lt_of_lt_of_le hgt (le_abs_self _)

/-- **Existence of a `Lip₁` (`C¹`) `2π`-periodic function whose conjugate is NOT `Lip₁`
(Privalov 1916, pp. 102–103):**
Instantiates Privalov's counterexample with the explicit decreasing sequence
`a_n = 1 / log(n + 3)`. -/
theorem exists_lipschitz_conjugate_not_lipschitz :
    ∃ (f : ℝ → ℝ) (K : ℝ), Function.Periodic f (2 * Real.pi) ∧ 0 ≤ K ∧
      (∀ θ δ : ℝ, |f (θ + δ) - f θ| ≤ K * |δ|) ∧
      ∀ C : ℝ, ∃ θ δ : ℝ,
        |conjugateFunction f (θ + δ) - conjugateFunction f θ| > C * |δ| := by
  let a : ℕ → ℝ := fun n ↦ 1 / Real.log (n + 3 : ℝ)
  have hlog_pos : ∀ n : ℕ, 0 < Real.log (n + 3 : ℝ) := fun n ↦
    Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n] : (1 : ℝ) < n + 3)
  have ha_nn : ∀ n : ℕ, 0 ≤ a n := fun n ↦ div_nonneg zero_le_one (hlog_pos n).le
  have ha_anti : Antitone a := fun i j hij ↦ by
    dsimp only [a]
    apply one_div_le_one_div_of_le (hlog_pos i)
    exact Real.log_le_log (by positivity) (by gcongr)
  have ha_lim : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ (n : ℝ) + 3) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp h1)
  have ha_div : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, a n / (n + 1 : ℝ)) atTop atTop := by
    -- Compare term-by-term against ∫_{n+3}^{n+4} dx / (x log x) = log(log(n+4)) - log(log(n+3))
    have hterm : ∀ n : ℕ,
        Real.log (Real.log ((n + 1 : ℕ) + 3 : ℝ)) - Real.log (Real.log (n + 3 : ℝ)) ≤
        a n / (n + 1 : ℝ) := by
      intro n
      have hx1 : (1 : ℝ) < (n + 3 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hderiv : ∀ x ∈ Set.uIcc (n + 3 : ℝ) (n + 4 : ℝ),
          HasDerivAt (fun t ↦ Real.log (Real.log t)) (1 / (x * Real.log x)) x := by
        intro x hx
        rw [Set.uIcc_of_le (by linarith)] at hx
        have hx_gt1 : 1 < x := lt_of_lt_of_le hx1 hx.1
        have hx_ne : x ≠ 0 := by linarith
        have hlogx_ne : Real.log x ≠ 0 := (Real.log_pos hx_gt1).ne'
        have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_ne
        have h2 : HasDerivAt (fun t ↦ Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x := by
          simpa [Function.comp_def] using (Real.hasDerivAt_log hlogx_ne).comp x h1
        convert h2 using 1
        field_simp [hx_ne, hlogx_ne]
      have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (x * Real.log x))
          (Set.Icc (n + 3 : ℝ) (n + 4 : ℝ)) := by
        refine continuousOn_const.div (continuousOn_id.mul ?_) fun x hx ↦ ?_
        · exact Real.continuousOn_log.mono fun x hx ↦
            ne_of_gt (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])
        · exact mul_ne_zero (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])
            (Real.log_pos (by linarith [hx.1, Nat.cast_nonneg (α := ℝ) n])).ne'
      have hint := hcont.intervalIntegrable_of_Icc (μ := volume) (by linarith)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      have hcast : ((n + 1 : ℕ) + 3 : ℝ) = (n + 4 : ℝ) := by push_cast; ring
      rw [hcast, ← hftc]
      have hmono : ∫ x in (n + 3 : ℝ)..(n + 4 : ℝ), 1 / (x * Real.log x) ≤
          ∫ _x in (n + 3 : ℝ)..(n + 4 : ℝ), a n / (n + 1 : ℝ) := by
        refine intervalIntegral.integral_mono_on (by linarith) hint intervalIntegrable_const
          fun x hx ↦ ?_
        dsimp only [a]
        rw [div_div]
        apply one_div_le_one_div_of_le (by
          have := hlog_pos n; positivity)
        have hlog_le : Real.log (n + 3 : ℝ) ≤ Real.log x :=
          Real.log_le_log (by positivity) hx.1
        have hx_ge : (n + 1 : ℝ) ≤ x := by linarith [hx.1]
        have := hlog_pos n
        calc Real.log (n + 3 : ℝ) * (n + 1 : ℝ)
            ≤ Real.log x * x := by gcongr; linarith
          _ = x * Real.log x := mul_comm _ _
      have h43 : (n + 4 : ℝ) - (n + 3 : ℝ) = 1 := by ring
      simpa [intervalIntegral.integral_const, smul_eq_mul, h43] using hmono
    have hsum_ge : ∀ N : ℕ,
        Real.log (Real.log (N + 3 : ℝ)) - Real.log (Real.log 3) ≤
        ∑ n ∈ Finset.range N, a n / (n + 1 : ℝ) := by
      intro N
      have htelesc : ∑ n ∈ Finset.range N,
          (Real.log (Real.log ((n + 1 : ℕ) + 3 : ℝ)) - Real.log (Real.log (n + 3 : ℝ))) =
          Real.log (Real.log (N + 3 : ℝ)) - Real.log (Real.log 3) := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      rw [← htelesc]
      exact Finset.sum_le_sum fun n _ ↦ hterm n
    have hloglog : Tendsto (fun N : ℕ ↦ Real.log (Real.log (N + 3 : ℝ)) - Real.log (Real.log 3))
        atTop atTop := by
      have h1 : Tendsto (fun N : ℕ ↦ (N : ℝ) + 3) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      exact (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp h1)).atTop_add
        tendsto_const_nhds
    exact Filter.tendsto_atTop_mono hsum_ge hloglog
  obtain ⟨K, hK0, hK⟩ := counterexampleF_lipschitz ha_anti ha_nn ha_lim
  exact ⟨counterexampleF a, K, counterexampleF_periodic a, hK0, hK,
    counterexample_conjugate_not_lipschitz ha_anti ha_nn ha_div⟩

end SovietLean.Privalov1916

