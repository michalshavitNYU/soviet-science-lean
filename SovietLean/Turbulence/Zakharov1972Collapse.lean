module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Zakharov (1972), *Collapse of Langmuir Waves*

Entry: `entries/turbulence/1972-zakharov-langmuir-collapse/`.

This module formalizes the core mathematical results of V. E. Zakharov,
*Коллапс ленгмюровских волн* (*Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki*
**62** (1972), no. 5, 1745–1759; English translation: *Soviet Physics JETP* **35** (1972),
no. 5, 908–914), introducing the **Zakharov equations** for strong Langmuir plasma turbulence,
deriving **1D subsonic Langmuir bright solitons**, establishing the **modulational instability**
of uniform Langmuir waves, and proving the **Zakharov–Vlasov–Petrishchev–Talanov virial
finite-time collapse theorem**:

1. **Exact 1D Coupled Zakharov System & Subsonic Bright Langmuir Solitons (1972, §§1–2)**:
   For the coupled 1D Zakharov PDEs with ion-acoustic speed `c_s > 0`,
   `i ∂_t ψ + ∂_{xx} ψ = n ψ` and `∂_{tt} n - c_s^2 ∂_{xx} n = ∂_{xx} (‖ψ‖^2)`,
   the subsonic envelope-cavern pair (`|v| < c_s`, `η > 0`)
   `ψ(x, t) = √(2 (c_s^2 - v^2)) η sech(η (x - v t)) exp(i (v x / 2 + (η^2 - v^2 / 4) t))`,
   `n(x, t) = -2 η^2 sech^2(η (x - v t))`
   satisfies **both coupled nonlinear PDEs everywhere in `ℝ^2`** via genuine Mathlib `HasDerivAt`
   certificates. The ion density perturbation `n` is strictly negative everywhere (a ponderomotive
   **density cavern** with global minimum `-2 η^2` at `x = v t`), the soliton amplitude vanishes as
   `|v| → c_s⁻` (forbidding supersonic solitons), the exact total plasmon number is
   `∫ ‖ψ(x, t)‖^2 dx = 4 (c_s^2 - v^2) η`, and in the static subsonic limit `c_s = 1, v = 0`,
   `ψ(x, t) = √2 η sech(η x) exp(i η^2 t)` solves the 1D focusing cubic NLS
   `i ψ_t + ψ_xx + ‖ψ‖^2 ψ = 0` identically.

2. **Exact Conservation Laws & Local Balance Identities (1D & `d`-Dimensional, 1972, §2)**:
   In arbitrary spatial dimension `d : ℕ`, for both the full coupled hydrodynamic Zakharov system
   (`i ψ_t + Δψ = n ψ`, `n_t = -ΔΦ`, `Φ_t = -(c_s^2 n + ‖ψ‖^2)`, which implies the ion-acoustic
   wave equation `n_{tt} - c_s^2 Δn = Δ(‖ψ‖^2)`) and its subsonic focusing cubic NLS limit
   (`i ψ_t + Δψ + ‖ψ‖^2 ψ = 0`), we establish exact pointwise divergence-form continuity equations
   and global conservation of:
   - **Plasmon number** `N(t) = ∫ ‖ψ‖^2` (`∂_t (‖ψ‖^2) + div(2 Im(ψ̄ ∇ψ)) = 0`),
   - **NLS Hamiltonian** `H_NLS(t) = ∫ (‖∇ψ‖^2 - ½ ‖ψ‖^4)`,
   - **Full Zakharov Hamiltonian** `H_Z(t) = ∫ (‖∇ψ‖^2 + n ‖ψ‖^2 + ½ (c_s^2 n^2 + ‖∇Φ‖^2))`.

3. **Zakharov–Vlasov–Petrishchev–Talanov Virial Identity, Finite-Time Collapse & Scaling
   Trichotomy (1972, §3)**:
   For `V(t) = ∫ ‖x‖^2 ‖ψ(x, t)‖^2 dx` in arbitrary dimension `d : ℕ`:
   - Exact pointwise & integral first-derivative identity: `V'(t) = 4 Im ∫ (x · ∇ψ) ψ̄ dx`.
   - Exact pointwise & integral second-derivative identity for any real potential `W`:
     `V''(t) = 8 ∫ ‖∇ψ‖^2 - 4 ∫ (x · ∇W) ‖ψ‖^2`.
   - Exact `d`-dimensional **focusing cubic NLS virial identity**:
     `V''(t) = 8 ∫ ‖∇ψ‖^2 - 2 d ∫ ‖ψ‖^4 = 8 H_NLS + 2 (2 - d) ∫ ‖ψ‖^4`.
   - Exact `d`-dimensional **full coupled Zakharov virial identity**:
     `d/dt (V'(t) + 4 ∫ n (x · ∇Φ)) = 4 d H_Z - 4 (d - 2) ∫ ‖∇ψ‖^2 - 4 (d - 1) ∫ ‖∇Φ‖^2`,
     yielding `≤ 4 d H_Z` for every `d ≥ 2`.
   - **Finite-time virial blow-up obstruction & explicit collapse time bound**: any nonnegative
     `V` with `V''(t) ≤ -c < 0` obeys `V(t) ≤ V(0) + V'(0) t - (c/2) t^2`, forbids any global
     solution on `[0, ∞)`, and must collapse before
     `T_* = (V'(0) + √(V'(0)^2 + 2 c V(0))) / c`. Consequently, for **every `d ≥ 2`**,
     `H_NLS < 0` forces finite-time collapse before
     `T_* = (V'(0) + √(V'(0)^2 - 16 H_NLS V(0))) / (-8 H_NLS)`.
   - **Dimension-dependent mass-preserving scaling trichotomy**: under `ψ_λ(x) = λ^(d/2) ψ(λ x)`,
     mass is invariant while `H_NLS(ψ_λ) = λ^2 K - ½ λ^d P`: bounded below (`≥ -P^2 / (16 K)`)
     in subcritical `d = 1` (stable 1D solitons), scale-invariant with threshold `P > 2 K` in
     critical `d = 2`, and unbounded below (`→ -∞` as `λ → +∞`) in supercritical `d ≥ 3`
     (every nonzero 3D cavern can be compressed to negative energy and collapse).

4. **Modulational (Benjamin–Feir / Zakharov) Instability of Uniform Langmuir Waves (1972, §1)**:
   Linearizing the focusing cubic NLS around the exact uniform Langmuir wave
   `ψ_0(x, t) = E_0 exp(i E_0^2 t)` yields the coupled perturbation PDE `u_t = -w_xx`,
   `w_t = u_xx + 2 E_0^2 u`, whose normal modes satisfy `Ω^2 = k^2 (2 E_0^2 - k^2)`:
   exponentially unstable iff `0 < |k| < √2 E_0`, with maximum growth rate `Ω_max = E_0^2`
   attained uniquely at `|k| = E_0`. In the full coupled Zakharov system, the exact dispersion
   quartic `(Ω^2 + k^4)(Ω^2 + c_s^2 k^2) = 2 E_0^2 k^4` yields instability iff
   `0 < |k| < √2 E_0 / c_s`.
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory BigOperators
open scoped Topology ComplexConjugate

namespace SovietLean.Zakharov1972

/-! ## Section 0: Calculus, Hyperbolic & Complex Helpers -/

/-- Hyperbolic secant `sech z = (cosh z)⁻¹`. -/
def sech (z : ℝ) : ℝ := (Real.cosh z)⁻¹

private lemma hasDerivAt_comp_fn {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun w => f (g w)) (f' * g') x :=
  hf.comp x hg

private lemma cosh_pos (z : ℝ) : 0 < Real.cosh z := Real.cosh_pos z

private lemma cosh_ne_zero (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'

lemma sech_pos (z : ℝ) : 0 < sech z := inv_pos.mpr (Real.cosh_pos z)

lemma sech_le_one (z : ℝ) : sech z ≤ 1 := by
  unfold sech
  exact inv_le_one_of_one_le₀ (Real.one_le_cosh z)

lemma sech_zero : sech 0 = 1 := by
  simp [sech]

lemma sech_sq_add_tanh_sq (z : ℝ) : (sech z) ^ 2 + (Real.tanh z) ^ 2 = 1 := by
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh z ≠ 0 := cosh_ne_zero z
  have hcs := Real.cosh_sq_sub_sinh_sq z
  field_simp [hc]
  linarith

lemma hasDerivAt_sech (z : ℝ) : HasDerivAt sech (-(sech z * Real.tanh z)) z := by
  unfold sech
  have h := (Real.hasDerivAt_cosh z).inv (cosh_ne_zero z)
  convert h using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh z ≠ 0 := cosh_ne_zero z
  field_simp [hc]

lemma hasDerivAt_tanh (z : ℝ) : HasDerivAt Real.tanh ((sech z) ^ 2) z := by
  have heq : Real.tanh = fun w => Real.sinh w / Real.cosh w :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [heq]
  have h := (Real.hasDerivAt_sinh z).fun_div (Real.hasDerivAt_cosh z) (cosh_ne_zero z)
  convert h using 1
  unfold sech
  have hc : Real.cosh z ≠ 0 := cosh_ne_zero z
  have hcs := Real.cosh_sq_sub_sinh_sq z
  field_simp [hc]
  linarith

lemma hasDerivAt_sech_sq (z : ℝ) :
    HasDerivAt (fun w => (sech w) ^ 2) (-2 * (sech z) ^ 2 * Real.tanh z) z := by
  have h := (hasDerivAt_sech z).fun_pow 2
  convert h using 1
  ring

lemma hasDerivAt_sech_sq_deriv (z : ℝ) :
    HasDerivAt (fun w => -2 * (sech w) ^ 2 * Real.tanh w)
      (2 * (sech z) ^ 2 * (2 - 3 * (sech z) ^ 2)) z := by
  have h1 := (hasDerivAt_sech_sq z).const_mul (-2 : ℝ)
  have h2 := hasDerivAt_tanh z
  have h := h1.fun_mul h2
  convert h using 1
  have hst := sech_sq_add_tanh_sq z
  have ht2 : (Real.tanh z) ^ 2 = 1 - (sech z) ^ 2 := by linarith
  calc
    2 * sech z ^ 2 * (2 - 3 * sech z ^ 2)
      = 4 * sech z ^ 2 * (1 - sech z ^ 2) - 2 * sech z ^ 4 := by ring
    _ = 4 * sech z ^ 2 * (Real.tanh z) ^ 2 - 2 * sech z ^ 4 := by rw [ht2]
    _ = -2 * (-2 * sech z ^ 2 * Real.tanh z) * Real.tanh z +
          -2 * sech z ^ 2 * sech z ^ 2 := by ring

lemma hasDerivAt_neg_sech_mul_tanh (z : ℝ) :
    HasDerivAt (fun w => -(sech w * Real.tanh w))
      (sech z * (1 - 2 * (sech z) ^ 2)) z := by
  have h := ((hasDerivAt_sech z).fun_mul (hasDerivAt_tanh z)).fun_neg
  convert h using 1
  have hst := sech_sq_add_tanh_sq z
  have ht2 : (Real.tanh z) ^ 2 = 1 - (sech z) ^ 2 := by linarith
  calc
    sech z * (1 - 2 * sech z ^ 2)
      = sech z * (1 - sech z ^ 2) - sech z ^ 3 := by ring
    _ = sech z * (Real.tanh z) ^ 2 - sech z ^ 3 := by rw [ht2]
    _ = -(-(sech z * Real.tanh z) * Real.tanh z + sech z * sech z ^ 2) := by ring

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun w : ℝ => (f w : ℂ)) (f' : ℂ) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf
  simpa [Function.comp_def] using h

private lemma hasDerivAt_cexp_I_mul_ofReal {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun w : ℝ => Complex.exp (Complex.I * (φ w : ℂ)))
      (Complex.I * (φ' : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))) x := by
  have h1 : HasDerivAt (fun w : ℝ => Complex.I * (φ w : ℂ)) (Complex.I * (φ' : ℂ)) x :=
    (hasDerivAt_ofReal_comp hφ).const_mul Complex.I
  have h2 := h1.cexp
  convert h2 using 1
  ring

lemma hasDerivAt_re_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_im_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_conj_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => conj (f s)) (conj f') t := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  simpa [Function.comp_def] using h

lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => ‖f s‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have hre : HasDerivAt (fun s : ℝ => (f s).re) f'.re t := hasDerivAt_re_complex hf
  have him : HasDerivAt (fun s : ℝ => (f s).im) f'.im t := hasDerivAt_im_complex hf
  have hsq : HasDerivAt (fun s : ℝ => (f s).re ^ 2 + (f s).im ^ 2)
      (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
    have h1 := hre.fun_pow 2
    have h2 := him.fun_pow 2
    convert h1.fun_add h2 using 1
    ring
  have heq : (fun s : ℝ => ‖f s‖ ^ 2) = (fun s : ℝ => (f s).re ^ 2 + (f s).im ^ 2) := by
    funext s
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [heq]
  convert hsq using 1
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma tendsto_tanh_atTop : Tendsto Real.tanh atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => Real.exp (-(2 * x))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop two_pos))
  have hnum : Tendsto (fun x : ℝ => 1 - Real.exp (-(2 * x))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub h0
  have hden : Tendsto (fun x : ℝ => 1 + Real.exp (-(2 * x))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add h0
  have hq : Tendsto (fun x : ℝ => (1 - Real.exp (-(2 * x))) / (1 + Real.exp (-(2 * x))))
      atTop (𝓝 1) := by
    have h := hnum.div hden one_ne_zero
    rw [div_one] at h
    exact h
  refine hq.congr fun x => ?_
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub]
    congr 1; ring
  rw [h2]
  field_simp [hexp]

private lemma tendsto_tanh_atBot : Tendsto Real.tanh atBot (𝓝 (-1)) := by
  have h := (tendsto_tanh_atTop.comp tendsto_neg_atBot_atTop).neg
  refine h.congr fun x => ?_
  simp [Real.tanh_neg]

private lemma integrable_of_even_nonneg_hasDerivAt {f F : ℝ → ℝ} {L : ℝ}
    (hF : ∀ x, HasDerivAt F (f x) x)
    (hnonneg : ∀ x, 0 ≤ f x)
    (heven : ∀ x, f (-x) = f x)
    (hTop : Tendsto F atTop (𝓝 L)) :
    Integrable f := by
  have hf_Ioi : IntegrableOn f (Ioi (0 : ℝ)) :=
    integrableOn_Ioi_deriv_of_nonneg' (a := (0 : ℝ))
      (fun x _ => hF x) (fun x _ => hnonneg x) hTop
  have hf_Ici : IntegrableOn f (Ici (0 : ℝ)) :=
    hf_Ioi.congr_set_ae Ioi_ae_eq_Ici.symm
  have hf_Iio : IntegrableOn f (Iio (0 : ℝ)) := by
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (f := f) (s := Ioi (0 : ℝ))
    have hpre : Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio (0 : ℝ) := by ext x; simp
    have hcomp : f ∘ Neg.neg = f := funext heven
    rw [hpre, hcomp] at hmp
    exact hmp.mpr hf_Ioi
  rw [← integrableOn_univ]
  have huniv : (univ : Set ℝ) = Iio (0 : ℝ) ∪ Ici (0 : ℝ) := by ext x; simp
  rw [huniv]
  exact hf_Iio.union hf_Ici

/-! ## Section 1: Exact 1D Coupled Zakharov System & Bright Langmuir Soliton (1972, §§1–2) -/

/-- Exact pointwise predicate certifying that `(ψ, n)` satisfies both coupled 1D Zakharov
equations at `(x, t) ∈ ℝ²` with ion-acoustic speed `c_s`:
1. `i ∂_t ψ + ∂_{xx} ψ = n ψ`,
2. `∂_{tt} n - c_s^2 ∂_{xx} n = ∂_{xx} (‖ψ‖^2)`,
via genuine Mathlib `HasDerivAt` certificates for all partial derivatives. -/
def SolvesZakharov1DAt (c_s : ℝ) (ψ : ℝ → ℝ → ℂ) (n : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ∃ (ψ_t ψ_x ψ_xx : ℂ) (n_t n_tt n_x n_xx p_x p_xx : ℝ)
    (ψ_x_fn : ℝ → ℂ) (n_t_fn n_x_fn p_x_fn : ℝ → ℝ),
    HasDerivAt (fun s => ψ x s) ψ_t t ∧
    (∀ y, HasDerivAt (fun z => ψ z t) (ψ_x_fn y) y) ∧
    ψ_x_fn x = ψ_x ∧
    HasDerivAt ψ_x_fn ψ_xx x ∧
    (∀ s, HasDerivAt (fun τ => n x τ) (n_t_fn s) s) ∧
    n_t_fn t = n_t ∧
    HasDerivAt n_t_fn n_tt t ∧
    (∀ y, HasDerivAt (fun z => n z t) (n_x_fn y) y) ∧
    n_x_fn x = n_x ∧
    HasDerivAt n_x_fn n_xx x ∧
    (∀ y, HasDerivAt (fun z => ‖ψ z t‖ ^ 2) (p_x_fn y) y) ∧
    p_x_fn x = p_x ∧
    HasDerivAt p_x_fn p_xx x ∧
    Complex.I * ψ_t + ψ_xx = (n x t : ℂ) * ψ x t ∧
    n_tt - c_s ^ 2 * n_xx = p_xx

/-- Exact pointwise predicate certifying that `ψ` solves the 1D focusing cubic NLS
`i ∂_t ψ + ∂_{xx} ψ + ‖ψ‖^2 ψ = 0` at `(x, t) ∈ ℝ²` (Zakharov's static/subsonic limit). -/
def SolvesNLS1DAt (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  ∃ (ψ_t ψ_x ψ_xx : ℂ) (ψ_x_fn : ℝ → ℂ),
    HasDerivAt (fun s => ψ x s) ψ_t t ∧
    (∀ y, HasDerivAt (fun z => ψ z t) (ψ_x_fn y) y) ∧
    ψ_x_fn x = ψ_x ∧
    HasDerivAt ψ_x_fn ψ_xx x ∧
    Complex.I * ψ_t + ψ_xx + ((‖ψ x t‖ ^ 2 : ℝ) : ℂ) * ψ x t = 0

/-- Exact 1D subsonic bright Langmuir soliton envelope (Zakharov 1972, §2):
`ψ(x, t) = √(2 (c_s^2 - v^2)) η sech(η (x - v t)) exp(i (v x / 2 + (η^2 - v^2 / 4) t))`. -/
def langmuirSoliton (c_s η v x t : ℝ) : ℂ :=
  ((Real.sqrt (2 * (c_s ^ 2 - v ^ 2)) * η * sech (η * (x - v * t)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((v * x / 2 + (η ^ 2 - v ^ 2 / 4) * t : ℝ) : ℂ))

/-- Associated ponderomotive ion-density cavern (depletion well):
`n(x, t) = -2 η^2 sech^2(η (x - v t))`. -/
def ionCavern (η v x t : ℝ) : ℝ :=
  -(2 * η ^ 2 * (sech (η * (x - v * t))) ^ 2)

/-- Exact intensity profile `‖langmuirSoliton c_s η v x t‖^2 = 2 (c_s^2 - v^2) η^2 sech^2(η(x - v t))`
in the subsonic regime `|v| ≤ c_s` (i.e. `v^2 ≤ c_s^2`). -/
theorem langmuirSoliton_normSq {c_s η v : ℝ} (hv : v ^ 2 ≤ c_s ^ 2) (x t : ℝ) :
    ‖langmuirSoliton c_s η v x t‖ ^ 2 =
      2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (η * (x - v * t))) ^ 2 := by
  unfold langmuirSoliton
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.norm_eq_abs, sq_abs]
  have hnonneg : 0 ≤ 2 * (c_s ^ 2 - v ^ 2) := by linarith
  calc
    (Real.sqrt (2 * (c_s ^ 2 - v ^ 2)) * η * sech (η * (x - v * t))) ^ 2
      = (Real.sqrt (2 * (c_s ^ 2 - v ^ 2))) ^ 2 * η ^ 2 * (sech (η * (x - v * t))) ^ 2 := by ring
    _ = 2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (η * (x - v * t))) ^ 2 := by
        rw [Real.sq_sqrt hnonneg]

/-- **Zakharov (1972, §2) Exact 1D Subsonic Langmuir Bright Soliton:**
For any ion-acoustic speed `c_s`, inverse width `η`, and subsonic speed `|v| ≤ c_s` (`v^2 ≤ c_s^2`),
the coupled envelope-cavern pair `(langmuirSoliton c_s η v, ionCavern η v)` satisfies **both**
coupled 1D Zakharov PDEs at every `(x, t) ∈ ℝ²`:
`i ∂_t ψ + ∂_{xx} ψ = n ψ` and `∂_{tt} n - c_s^2 ∂_{xx} n = ∂_{xx} (‖ψ‖^2)`. -/
theorem langmuirSoliton_solves_zakharov {c_s η v : ℝ} (hv : v ^ 2 ≤ c_s ^ 2) (x t : ℝ) :
    SolvesZakharov1DAt c_s (langmuirSoliton c_s η v) (ionCavern η v) x t := by
  let A : ℝ := Real.sqrt (2 * (c_s ^ 2 - v ^ 2)) * η
  let ω : ℝ := η ^ 2 - v ^ 2 / 4
  let θ : ℝ → ℝ → ℝ := fun y s => η * (y - v * s)
  let φ : ℝ → ℝ → ℝ := fun y s => v * y / 2 + ω * s
  let E : ℝ → ℝ → ℂ := fun y s => Complex.exp (Complex.I * (φ y s : ℂ))
  -- Exact partial derivatives of ψ
  let ψ_t : ℂ :=
    (((A * (η * v * sech (θ x t) * Real.tanh (θ x t)) : ℝ) : ℂ) +
      Complex.I * (ω : ℂ) * ((A * sech (θ x t) : ℝ) : ℂ)) * E x t
  let ψ_x_fn : ℝ → ℂ := fun y =>
    (((A * (-η * sech (θ y t) * Real.tanh (θ y t)) : ℝ) : ℂ) +
      Complex.I * ((v / 2 : ℝ) : ℂ) * ((A * sech (θ y t) : ℝ) : ℂ)) * E y t
  let ψ_xx : ℂ :=
    (((A * (η ^ 2 * sech (θ x t) * (1 - 2 * (sech (θ x t)) ^ 2)) : ℝ) : ℂ) +
      Complex.I * ((v / 2 : ℝ) : ℂ) *
        ((A * (-η * sech (θ x t) * Real.tanh (θ x t)) : ℝ) : ℂ) +
      Complex.I * ((v / 2 : ℝ) : ℂ) *
        (((A * (-η * sech (θ x t) * Real.tanh (θ x t)) : ℝ) : ℂ) +
          Complex.I * ((v / 2 : ℝ) : ℂ) * ((A * sech (θ x t) : ℝ) : ℂ))) * E x t
  -- Exact partial derivatives of n and ‖ψ‖^2
  let n_t_fn : ℝ → ℝ := fun s =>
    -(2 * η ^ 2 * (-2 * (sech (θ x s)) ^ 2 * Real.tanh (θ x s) * (-(η * v))))
  let n_tt : ℝ :=
    -(2 * η ^ 2 * (2 * (sech (θ x t)) ^ 2 * (2 - 3 * (sech (θ x t)) ^ 2) * (η ^ 2 * v ^ 2)))
  let n_x_fn : ℝ → ℝ := fun y =>
    -(2 * η ^ 2 * (-2 * (sech (θ y t)) ^ 2 * Real.tanh (θ y t) * η))
  let n_xx : ℝ :=
    -(2 * η ^ 2 * (2 * (sech (θ x t)) ^ 2 * (2 - 3 * (sech (θ x t)) ^ 2) * η ^ 2))
  let p_x_fn : ℝ → ℝ := fun y =>
    2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (-2 * (sech (θ y t)) ^ 2 * Real.tanh (θ y t) * η)
  let p_xx : ℝ :=
    2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (2 * (sech (θ x t)) ^ 2 * (2 - 3 * (sech (θ x t)) ^ 2) * η ^ 2)
  -- Helper derivatives of θ and φ
  have hθ_t : ∀ s, HasDerivAt (fun τ => θ x τ) (-(η * v)) s := fun s => by
    have h1 : HasDerivAt (fun τ => x - v * τ) (-v) s := by
      have h := (hasDerivAt_const s x).fun_sub ((hasDerivAt_id' s).const_mul v)
      convert h using 1; ring
    have h2 := h1.const_mul η
    convert h2 using 1; ring
  have hθ_x : ∀ y, HasDerivAt (fun z => θ z t) η y := fun y => by
    have h1 : HasDerivAt (fun z => z - v * t) 1 y := by
      simpa using (hasDerivAt_id' y).sub_const (v * t)
    have h2 := h1.const_mul η
    convert h2 using 1; ring
  have hφ_t : HasDerivAt (fun s => φ x s) ω t := by
    have h := (hasDerivAt_const t (v * x / 2)).fun_add ((hasDerivAt_id' t).const_mul ω)
    convert h using 1; ring
  have hφ_x : ∀ y, HasDerivAt (fun z => φ z t) (v / 2) y := fun y => by
    have h := (((hasDerivAt_id' y).const_mul v).div_const 2).add_const (ω * t)
    convert h using 1; ring
  -- 1. Time derivative of ψ
  have hψ_t : HasDerivAt (fun s => langmuirSoliton c_s η v x s) ψ_t t := by
    have hsech_t : HasDerivAt (fun s => A * sech (θ x s))
        (A * (η * v * sech (θ x t) * Real.tanh (θ x t))) t := by
      have h := (hasDerivAt_comp_fn (hθ_t t) (hasDerivAt_sech (θ x t))).const_mul A
      convert h using 1; ring
    have hE_t : HasDerivAt (fun s => E x s) (Complex.I * (ω : ℂ) * E x t) t :=
      hasDerivAt_cexp_I_mul_ofReal hφ_t
    have hprod := (hasDerivAt_ofReal_comp hsech_t).fun_mul hE_t
    have hfn : (fun s => langmuirSoliton c_s η v x s) =
        (fun s => ((A * sech (θ x s) : ℝ) : ℂ) * E x s) := by
      funext s; simp [langmuirSoliton, A, θ, E, φ, ω]
    rw [hfn]
    convert hprod using 1
    simp only [ψ_t]; ring
  -- 2. First spatial derivative of ψ
  have hψ_x : ∀ y, HasDerivAt (fun z => langmuirSoliton c_s η v z t) (ψ_x_fn y) y := by
    intro y
    have hsech_x : HasDerivAt (fun z => A * sech (θ z t))
        (A * (-η * sech (θ y t) * Real.tanh (θ y t))) y := by
      have h := (hasDerivAt_comp_fn (hθ_x y) (hasDerivAt_sech (θ y t))).const_mul A
      convert h using 1; ring
    have hE_x : HasDerivAt (fun z => E z t) (Complex.I * ((v / 2 : ℝ) : ℂ) * E y t) y :=
      hasDerivAt_cexp_I_mul_ofReal (hφ_x y)
    have hprod := (hasDerivAt_ofReal_comp hsech_x).fun_mul hE_x
    have hfn : (fun z => langmuirSoliton c_s η v z t) =
        (fun z => ((A * sech (θ z t) : ℝ) : ℂ) * E z t) := by
      funext z; simp [langmuirSoliton, A, θ, E, φ, ω]
    rw [hfn]
    convert hprod using 1
    simp only [ψ_x_fn]; ring
  -- 3. Second spatial derivative of ψ
  have hψ_xx : HasDerivAt ψ_x_fn ψ_xx x := by
    have h1r : HasDerivAt (fun z => A * (-η * sech (θ z t) * Real.tanh (θ z t)))
        (A * (η ^ 2 * sech (θ x t) * (1 - 2 * (sech (θ x t)) ^ 2))) x := by
      have hcore := hasDerivAt_comp_fn (hθ_x x) (hasDerivAt_neg_sech_mul_tanh (θ x t))
      have h := (hcore.const_mul η).const_mul A
      have hfn : (fun z => A * (-η * sech (θ z t) * Real.tanh (θ z t))) =
          (fun z => A * (η * (-(sech (θ z t) * Real.tanh (θ z t))))) := by
        funext z; ring
      rw [hfn]
      convert h using 1; ring
    have h2r : HasDerivAt (fun z => A * sech (θ z t))
        (A * (-η * sech (θ x t) * Real.tanh (θ x t))) x := by
      have h := (hasDerivAt_comp_fn (hθ_x x) (hasDerivAt_sech (θ x t))).const_mul A
      convert h using 1; ring
    have hfac : HasDerivAt
        (fun z => ((A * (-η * sech (θ z t) * Real.tanh (θ z t)) : ℝ) : ℂ) +
          Complex.I * ((v / 2 : ℝ) : ℂ) * ((A * sech (θ z t) : ℝ) : ℂ))
        (((A * (η ^ 2 * sech (θ x t) * (1 - 2 * (sech (θ x t)) ^ 2)) : ℝ) : ℂ) +
          Complex.I * ((v / 2 : ℝ) : ℂ) *
            ((A * (-η * sech (θ x t) * Real.tanh (θ x t)) : ℝ) : ℂ)) x :=
      (hasDerivAt_ofReal_comp h1r).fun_add
        ((hasDerivAt_ofReal_comp h2r).const_mul (Complex.I * ((v / 2 : ℝ) : ℂ)))
    have hE_x : HasDerivAt (fun z => E z t) (Complex.I * ((v / 2 : ℝ) : ℂ) * E x t) x :=
      hasDerivAt_cexp_I_mul_ofReal (hφ_x x)
    have hprod := hfac.fun_mul hE_x
    convert hprod using 1
    simp only [ψ_xx]; ring
  -- 4. Time derivatives of n
  have hn_t : ∀ s, HasDerivAt (fun τ => ionCavern η v x τ) (n_t_fn s) s := by
    intro s
    have h := ((hasDerivAt_comp_fn (hθ_t s) (hasDerivAt_sech_sq (θ x s))).const_mul
      (2 * η ^ 2)).fun_neg
    have hfn : (fun τ => ionCavern η v x τ) = (fun τ => -(2 * η ^ 2 * (sech (θ x τ)) ^ 2)) := rfl
    rw [hfn]
    exact h
  have hn_tt : HasDerivAt n_t_fn n_tt t := by
    have hcore := hasDerivAt_comp_fn (hθ_t t) (hasDerivAt_sech_sq_deriv (θ x t))
    have h := ((hcore.mul_const (-(η * v))).const_mul (2 * η ^ 2)).fun_neg
    have hfn : n_t_fn = fun s =>
        -(2 * η ^ 2 * ((-2 * (sech (θ x s)) ^ 2 * Real.tanh (θ x s)) * (-(η * v)))) := rfl
    rw [hfn]
    convert h using 1
    simp only [n_tt]; ring
  -- 5. Spatial derivatives of n
  have hn_x : ∀ y, HasDerivAt (fun z => ionCavern η v z t) (n_x_fn y) y := by
    intro y
    have h := ((hasDerivAt_comp_fn (hθ_x y) (hasDerivAt_sech_sq (θ y t))).const_mul
      (2 * η ^ 2)).fun_neg
    have hfn : (fun z => ionCavern η v z t) = (fun z => -(2 * η ^ 2 * (sech (θ z t)) ^ 2)) := rfl
    rw [hfn]
    exact h
  have hn_xx : HasDerivAt n_x_fn n_xx x := by
    have hcore := hasDerivAt_comp_fn (hθ_x x) (hasDerivAt_sech_sq_deriv (θ x t))
    have h := ((hcore.mul_const η).const_mul (2 * η ^ 2)).fun_neg
    have hfn : n_x_fn = fun y =>
        -(2 * η ^ 2 * ((-2 * (sech (θ y t)) ^ 2 * Real.tanh (θ y t)) * η)) := rfl
    rw [hfn]
    convert h using 1
    simp only [n_xx]; ring
  -- 6. Spatial derivatives of ‖ψ‖^2
  have hp_x : ∀ y, HasDerivAt (fun z => ‖langmuirSoliton c_s η v z t‖ ^ 2) (p_x_fn y) y := by
    intro y
    have hfn : (fun z => ‖langmuirSoliton c_s η v z t‖ ^ 2) =
        (fun z => 2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (θ z t)) ^ 2) := by
      funext z; exact langmuirSoliton_normSq hv z t
    rw [hfn]
    exact (hasDerivAt_comp_fn (hθ_x y) (hasDerivAt_sech_sq (θ y t))).const_mul
      (2 * (c_s ^ 2 - v ^ 2) * η ^ 2)
  have hp_xx : HasDerivAt p_x_fn p_xx x := by
    have hcore := hasDerivAt_comp_fn (hθ_x x) (hasDerivAt_sech_sq_deriv (θ x t))
    have h := (hcore.mul_const η).const_mul (2 * (c_s ^ 2 - v ^ 2) * η ^ 2)
    have hfn : p_x_fn = fun y =>
        2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * ((-2 * (sech (θ y t)) ^ 2 * Real.tanh (θ y t)) * η) := rfl
    rw [hfn]
    convert h using 1
    simp only [p_xx]; ring
  -- 7. Algebraic verification of BOTH coupled Zakharov PDEs
  refine ⟨ψ_t, ψ_x_fn x, ψ_xx, n_t_fn t, n_tt, n_x_fn x, n_xx, p_x_fn x, p_xx,
    ψ_x_fn, n_t_fn, n_x_fn, p_x_fn,
    hψ_t, hψ_x, rfl, hψ_xx, hn_t, rfl, hn_tt, hn_x, rfl, hn_xx, hp_x, rfl, hp_xx, ?_, ?_⟩
  · -- Schrödinger equation: i ψ_t + ψ_xx = n ψ
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hsol : langmuirSoliton c_s η v x t = ((A * sech (θ x t) : ℝ) : ℂ) * E x t := by
      simp [langmuirSoliton, A, θ, E, φ, ω]
    rw [hsol]
    simp only [ψ_t, ψ_xx, ionCavern, ω]
    push_cast
    linear_combination (A : ℂ) * (sech (θ x t) : ℂ) * E x t * ((η ^ 2 : ℂ) * hI2)
  · -- Ion-acoustic wave equation: n_tt - c_s^2 n_xx = (‖ψ‖^2)_xx
    simp only [n_tt, n_xx, p_xx]
    ring

/-- **Ion-density cavern negativity & global minimum:**
For `η > 0`, the ion-density perturbation `ionCavern η v x t` is strictly negative everywhere
(a ponderomotive plasma density depletion / cavern), bounded below by `-2 η^2`, and attains its
exact global minimum `-2 η^2` at the moving cavern center `x = v t`. -/
theorem ionCavern_nonpos_and_min {η : ℝ} (hη : 0 < η) (v : ℝ) :
    (∀ x t, ionCavern η v x t < 0) ∧
    (∀ x t, -(2 * η ^ 2) ≤ ionCavern η v x t) ∧
    (∀ t, ionCavern η v (v * t) t = -(2 * η ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x t
    unfold ionCavern
    have hs : 0 < (sech (η * (x - v * t))) ^ 2 := sq_pos_of_pos (sech_pos _)
    have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
    nlinarith
  · intro x t
    unfold ionCavern
    have hs0 : 0 ≤ sech (η * (x - v * t)) := (sech_pos _).le
    have hs1 : sech (η * (x - v * t)) ≤ 1 := sech_le_one _
    have hsq : (sech (η * (x - v * t))) ^ 2 ≤ 1 := by nlinarith
    have hη2 : 0 ≤ η ^ 2 := sq_nonneg η
    nlinarith
  · intro t
    unfold ionCavern
    simp [sech_zero]

/-- **Peak intensity and subsonic existence threshold:**
The peak electric-field intensity `‖ψ(v t, t)‖^2 = 2 (c_s^2 - v^2) η^2` is strictly positive for
subsonic speeds `|v| < c_s` (`η > 0`) and collapses to `0` at the sonic boundary `|v| = c_s`
(no supersonic bright Langmuir solitons exist). -/
theorem langmuirSoliton_peak_and_sonic_limit {c_s η v t : ℝ} (hη : 0 < η) :
    (v ^ 2 ≤ c_s ^ 2 →
      ‖langmuirSoliton c_s η v (v * t) t‖ ^ 2 = 2 * (c_s ^ 2 - v ^ 2) * η ^ 2) ∧
    (v ^ 2 < c_s ^ 2 → 0 < ‖langmuirSoliton c_s η v (v * t) t‖ ^ 2) ∧
    (c_s ^ 2 ≤ v ^ 2 → ∀ x s, langmuirSoliton c_s η v x s = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv
    rw [langmuirSoliton_normSq hv (v * t) t]
    simp [sech_zero]
  · intro hv
    rw [langmuirSoliton_normSq hv.le (v * t) t]
    simp only [sub_self, mul_zero, sech_zero, one_pow, mul_one]
    have h1 : 0 < c_s ^ 2 - v ^ 2 := by linarith
    have h2 : 0 < η ^ 2 := sq_pos_of_pos hη
    positivity
  · intro hv x s
    unfold langmuirSoliton
    have hle : 2 * (c_s ^ 2 - v ^ 2) ≤ 0 := by linarith
    rw [Real.sqrt_eq_zero_of_nonpos hle]
    simp

/-- **Exact total plasmon number of the 1D Langmuir soliton:**
For `η > 0` and `v^2 ≤ c_s^2`,
`∫_{-∞}^{∞} ‖langmuirSoliton c_s η v x t‖^2 dx = 4 (c_s^2 - v^2) η`,
independent of time `t` (demonstrating plasmon-number conservation along the soliton). -/
theorem langmuirSoliton_plasmon_number {c_s η v : ℝ} (hη : 0 < η) (hv : v ^ 2 ≤ c_s ^ 2) (t : ℝ) :
    ∫ x : ℝ, ‖langmuirSoliton c_s η v x t‖ ^ 2 = 4 * (c_s ^ 2 - v ^ 2) * η := by
  have hfn : (fun x : ℝ => ‖langmuirSoliton c_s η v x t‖ ^ 2) =
      fun x => 2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (η * (x - v * t))) ^ 2 := by
    funext x; exact langmuirSoliton_normSq hv x t
  rw [hfn]
  -- Shift x ↦ x + v * t by translation invariance of Lebesgue measure
  have hshift :
      (∫ x : ℝ, 2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (η * (x - v * t))) ^ 2) =
      ∫ y : ℝ, 2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (η * y)) ^ 2 := by
    have h := MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ => 2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (η * y)) ^ 2) (v * t)
    simpa using h
  rw [hshift]
  let C : ℝ := 2 * (c_s ^ 2 - v ^ 2) * η
  let f : ℝ → ℝ := fun y => C * η * (sech (η * y)) ^ 2
  let F : ℝ → ℝ := fun y => C * Real.tanh (η * y)
  have hfeq : (fun y : ℝ => 2 * (c_s ^ 2 - v ^ 2) * η ^ 2 * (sech (η * y)) ^ 2) = f := by
    funext y; simp only [f, C]; ring
  rw [hfeq]
  have hF : ∀ y, HasDerivAt F (f y) y := by
    intro y
    have h := (hasDerivAt_comp_fn ((hasDerivAt_id' y).const_mul η)
      (hasDerivAt_tanh (η * y))).const_mul C
    convert h using 1
    simp only [f]; ring
  have hTop : Tendsto F atTop (𝓝 C) := by
    have h := (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop hη)).const_mul C
    simpa [F] using h
  have hBot : Tendsto F atBot (𝓝 (-C)) := by
    have h := (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot hη)).const_mul C
    simpa [F] using h
  have hCnonneg : 0 ≤ C := by
    have hsub : 0 ≤ c_s ^ 2 - v ^ 2 := by linarith
    dsimp only [C]; positivity
  have hint : Integrable f :=
    integrable_of_even_nonneg_hasDerivAt hF
      (fun y => by dsimp only [f]; positivity)
      (fun y => by dsimp only [f, sech]; rw [mul_neg, Real.cosh_neg])
      hTop
  have hFTC := integral_of_hasDerivAt_of_tendsto hF hint hBot hTop
  dsimp only [C] at hFTC
  linarith

/-- **Static / subsonic focusing cubic NLS limit (`c_s = 1, v = 0`):**
The standing soliton `ψ(x, t) = √2 η sech(η x) exp(i η^2 t) = langmuirSoliton 1 η 0 x t`
solves the 1D focusing cubic NLS `i ∂_t ψ + ∂_{xx} ψ + ‖ψ‖^2 ψ = 0` everywhere in `ℝ²`. -/
theorem nls_soliton_solves_focusing_nls (η x t : ℝ) :
    SolvesNLS1DAt (langmuirSoliton 1 η 0) x t := by
  have hv : (0 : ℝ) ^ 2 ≤ (1 : ℝ) ^ 2 := by norm_num
  rcases langmuirSoliton_solves_zakharov hv x t with
    ⟨ψ_t, ψ_x, ψ_xx, _, _, _, _, _, _, ψ_x_fn, _, _, _,
      hψ_t, hψ_x, hψ_x_eq, hψ_xx, _, _, _, _, _, _, _, _, _, hSchr, _⟩
  refine ⟨ψ_t, ψ_x, ψ_xx, ψ_x_fn, hψ_t, hψ_x, hψ_x_eq, hψ_xx, ?_⟩
  have hn_eq : ionCavern η 0 x t = -(‖langmuirSoliton 1 η 0 x t‖ ^ 2) := by
    rw [langmuirSoliton_normSq hv x t]
    unfold ionCavern
    ring
  rw [hn_eq] at hSchr
  push_cast at hSchr ⊢
  linear_combination hSchr

/-! ## Section 2: Exact Conservation Laws & Local Balance Identities (1D & `d`-Dimensional) -/

/-- **Hydrodynamic Zakharov system implies the ion-acoustic wave equation:**
For the first-order hydrodynamic ion equations `n_t = -ΔΦ` and `Φ_t = -(c_s^2 n + ‖ψ‖^2)`
(with ion velocity `v = ∇Φ`), differentiating in time recovers the exact second-order
ion-acoustic wave equation `n_{tt} - c_s^2 Δn = Δ(‖ψ‖^2)` in any dimension. -/
theorem zakharov_hydro_implies_wave {c_s n_tt : ℝ}
    {ΔΦ_t Δn Δρ : ℝ}
    (hnt_t : n_tt = -ΔΦ_t)
    (hΦt_lap : ΔΦ_t = -(c_s ^ 2 * Δn + Δρ)) :
    n_tt - c_s ^ 2 * Δn = Δρ := by
  linarith

/-- **Pointwise Madelung / Plasmon-Number Continuity Identity (arbitrary dimension `d`):**
At any point `(x, t) ∈ ℝ^d × ℝ` where `ψ` solves `i ψ_t + Δψ = W ψ` for ANY real potential
`W : ℝ` (covering both the full Zakharov equation `W = n` and the focusing cubic NLS
`W = -‖ψ‖^2`), the plasmon density `ρ = ‖ψ‖^2` and Madelung current
`J_j = 2 Im(ψ̄ ∂_j ψ)` satisfy the exact continuity identity
`∂_t (‖ψ‖^2) + ∑_j ∂_j (2 Im(ψ̄ ∂_j ψ)) = 0`. -/
theorem nls_mass_continuity_pointwise {d : ℕ}
    {ψ : (Fin d → ℝ) → ℝ → ℂ} {ψ_t : ℂ} {dψ : (Fin d → ℝ) → Fin d → ℂ}
    {Hψ : Fin d → Fin d → ℂ} {W : ℝ} {x : Fin d → ℝ} {t : ℝ}
    (hψt : HasDerivAt (fun s => ψ x s) ψ_t t)
    (hdψ : ∀ j y, HasDerivAt (fun s => ψ (Function.update y j s) t) (dψ y j) (y j))
    (hHψ : ∀ j, HasDerivAt (fun s => dψ (Function.update x j s) j) (Hψ j j) (x j))
    (hPDE : Complex.I * ψ_t + ∑ j : Fin d, Hψ j j = (W : ℂ) * ψ x t) :
    ∃ (ρ_t : ℝ) (divJ : Fin d → ℝ),
      HasDerivAt (fun s => ‖ψ x s‖ ^ 2) ρ_t t ∧
      (∀ j, HasDerivAt
        (fun s => 2 * (conj (ψ (Function.update x j s) t) *
          dψ (Function.update x j s) j).im)
        (divJ j) (x j)) ∧
      ρ_t + ∑ j : Fin d, divJ j = 0 := by
  have hρt := hasDerivAt_normSq_complex hψt
  have hdiv : ∀ j : Fin d, HasDerivAt
      (fun s => 2 * (conj (ψ (Function.update x j s) t) *
        dψ (Function.update x j s) j).im)
      (2 * (conj (dψ x j) * dψ x j + conj (ψ x t) * Hψ j j).im) (x j) := by
    intro j
    have h1 : HasDerivAt (fun s => ψ (Function.update x j s) t) (dψ x j) (x j) := by
      simpa using hdψ j x
    have h2 : HasDerivAt (fun s => conj (ψ (Function.update x j s) t))
        (conj (dψ x j)) (x j) := hasDerivAt_conj_complex h1
    have h3 : HasDerivAt (fun s => conj (ψ (Function.update x j s) t) *
        dψ (Function.update x j s) j)
        (conj (dψ x j) * dψ x j + conj (ψ x t) * Hψ j j) (x j) := by
      have h := h2.fun_mul (hHψ j)
      simpa [Function.update_eq_self] using h
    exact (hasDerivAt_im_complex h3).const_mul 2
  refine ⟨2 * (conj (ψ x t) * ψ_t).re,
    fun j => 2 * (conj (dψ x j) * dψ x j + conj (ψ x t) * Hψ j j).im,
    hρt, hdiv, ?_⟩
  -- Simplify ∑_j divJ_j = 2 Im(ψ̄ Δψ)
  have hsum : ∑ j : Fin d, 2 * (conj (dψ x j) * dψ x j + conj (ψ x t) * Hψ j j).im =
      2 * (conj (ψ x t) * ∑ j : Fin d, Hψ j j).im := by
    have hterm : ∀ j : Fin d,
        2 * (conj (dψ x j) * dψ x j + conj (ψ x t) * Hψ j j).im =
          2 * (conj (ψ x t) * Hψ j j).im := by
      intro j
      rw [Complex.add_im]
      have hzero : (conj (dψ x j) * dψ x j).im = 0 := by
        simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
      rw [hzero, zero_add]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.mul_sum, Complex.im_sum]
  rw [hsum]
  -- From I * ψ_t + Δψ = W * ψ, solve Δψ = W * ψ - I * ψ_t
  have hΔ : ∑ j : Fin d, Hψ j j = (W : ℂ) * ψ x t - Complex.I * ψ_t := by
    linear_combination hPDE
  rw [hΔ, mul_sub, Complex.sub_im]
  have hWzero : (conj (ψ x t) * ((W : ℂ) * ψ x t)).im = 0 := by
    simp [Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  have hIre : (conj (ψ x t) * (Complex.I * ψ_t)).im = (conj (ψ x t) * ψ_t).re := by
    simp [Complex.mul_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  rw [hWzero, hIre]
  ring

/-- **1D Divergence-Vanishing Lemma (Bochner integral via improper FTC):**
If `J : ℝ → ℝ` has derivative `J'` everywhere, `J'` is integrable, and `J(x) → 0` as `x → ±∞`,
then `∫ x : ℝ, J' x = 0`. -/
theorem integral_deriv_eq_zero_of_tendsto_zero {J J' : ℝ → ℝ}
    (hJ : ∀ x, HasDerivAt J (J' x) x)
    (hint : Integrable J')
    (hBot : Tendsto J atBot (𝓝 0))
    (hTop : Tendsto J atTop (𝓝 0)) :
    ∫ x : ℝ, J' x = 0 := by
  have h := integral_of_hasDerivAt_of_tendsto hJ hint hBot hTop
  linarith

/-- **Global Conservation from Zero Time Derivative:**
If a real-valued conserved quantity `Q : ℝ → ℝ` has `HasDerivAt Q 0 t` for all `t`,
then `Q t = Q 0` for all `t ∈ ℝ`. -/
theorem conserved_of_hasDerivAt_zero {Q : ℝ → ℝ} (hQ : ∀ t, HasDerivAt Q 0 t) (t : ℝ) :
    Q t = Q 0 := by
  have h := is_const_of_deriv_eq_zero (fun s => (hQ s).differentiableAt)
    (fun s => (hQ s).deriv) t 0
  exact h

/-- **Global Plasmon Number Conservation (1972, §2):**
If the total plasmon number `N(t) = ∫ ‖ψ(x, t)‖^2 dx` has time derivative equal to the spatial
integral of `∂_t (‖ψ‖^2)` and the Madelung current flux integral vanishes (e.g. decaying fields),
then `dN/dt = 0` and `N(t) = N(0)` for all `t ∈ ℝ`. -/
theorem zakharov_plasmon_number_conserved {d : ℕ}
    {N : ℝ → ℝ} {ρ_t : (Fin d → ℝ) → ℝ → ℝ} {divJ : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    (hN_deriv : ∀ t, HasDerivAt N (∫ x : Fin d → ℝ, ρ_t x t) t)
    (hcont : ∀ x t, ρ_t x t + ∑ j : Fin d, divJ x t j = 0)
    (hflux : ∀ t, ∫ x : Fin d → ℝ, (∑ j : Fin d, divJ x t j) = 0) :
    (∀ t, HasDerivAt N 0 t) ∧ (∀ t, N t = N 0) := by
  have h0 : ∀ t, HasDerivAt N 0 t := by
    intro t
    have hρeq : (fun x : Fin d → ℝ => ρ_t x t) = fun x => -(∑ j : Fin d, divJ x t j) := by
      funext x; linarith [hcont x t]
    have hint0 : ∫ x : Fin d → ℝ, ρ_t x t = 0 := by
      rw [hρeq, integral_neg, hflux t, neg_zero]
    rw [← hint0]
    exact hN_deriv t
  exact ⟨h0, conserved_of_hasDerivAt_zero h0⟩

/-- **Pointwise Focusing Cubic NLS Energy Continuity Identity (arbitrary dimension `d`):**
For `i ψ_t + Δψ + ‖ψ‖^2 ψ = 0`, the NLS Hamiltonian density
`e_NLS = ∑_j ‖∂_j ψ‖^2 - ½ (‖ψ‖^2)^2` satisfies the exact local conservation law
`∂_t e_NLS = ∑_j ∂_j (2 Re(conj(∂_j ψ) ψ_t))`. -/
theorem nls_energy_continuity_pointwise {d : ℕ}
    {ψ ψ_t : ℂ} {dψ dψ_t : Fin d → ℂ} {Hψ : Fin d → Fin d → ℂ}
    (hPDE : Complex.I * ψ_t + ∑ j : Fin d, Hψ j j + ((‖ψ‖ ^ 2 : ℝ) : ℂ) * ψ = 0) :
    (∑ j : Fin d, 2 * (conj (dψ j) * dψ_t j).re) -
        2 * ‖ψ‖ ^ 2 * (conj ψ * ψ_t).re =
      ∑ j : Fin d, (2 * (conj (Hψ j j) * ψ_t).re + 2 * (conj (dψ j) * dψ_t j).re) := by
  rw [Finset.sum_add_distrib]
  have hsum_H : ∑ j : Fin d, 2 * (conj (Hψ j j) * ψ_t).re =
      2 * (conj (∑ j : Fin d, Hψ j j) * ψ_t).re := by
    rw [← Finset.mul_sum, map_sum, Finset.sum_mul, Complex.re_sum]
  rw [hsum_H]
  have hΔ : ∑ j : Fin d, Hψ j j = -Complex.I * ψ_t - ((‖ψ‖ ^ 2 : ℝ) : ℂ) * ψ := by
    linear_combination hPDE
  rw [hΔ, map_sub, sub_mul, Complex.sub_re]
  have hI : (conj (-Complex.I * ψ_t) * ψ_t).re = 0 := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hW : (conj (((‖ψ‖ ^ 2 : ℝ) : ℂ) * ψ) * ψ_t).re = ‖ψ‖ ^ 2 * (conj ψ * ψ_t).re := by
    set r : ℝ := ‖ψ‖ ^ 2
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  rw [hI, hW]
  ring

/-- **Global Focusing Cubic NLS Hamiltonian Conservation (`H_NLS(t) = H_NLS(0)`):**
When the energy-flux divergence integral vanishes, the focusing NLS Hamiltonian
`H_NLS(t) = ∫ (‖∇ψ‖^2 - ½ ‖ψ‖^4)` is conserved for all time. -/
theorem nls_hamiltonian_conserved {d : ℕ}
    {H : ℝ → ℝ} {e_t : (Fin d → ℝ) → ℝ → ℝ} {divF : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    (hH_deriv : ∀ t, HasDerivAt H (∫ x : Fin d → ℝ, e_t x t) t)
    (hcont : ∀ x t, e_t x t = ∑ j : Fin d, divF x t j)
    (hflux : ∀ t, ∫ x : Fin d → ℝ, (∑ j : Fin d, divF x t j) = 0) :
    (∀ t, HasDerivAt H 0 t) ∧ (∀ t, H t = H 0) := by
  have h0 : ∀ t, HasDerivAt H 0 t := by
    intro t
    have heq : (fun x : Fin d → ℝ => e_t x t) = fun x => ∑ j : Fin d, divF x t j := by
      funext x; exact hcont x t
    have hint0 : ∫ x : Fin d → ℝ, e_t x t = 0 := by rw [heq, hflux t]
    rw [← hint0]; exact hH_deriv t
  exact ⟨h0, conserved_of_hasDerivAt_zero h0⟩

/-- **Pointwise Full Zakharov Energy Continuity Identity (arbitrary dimension `d`, 1972, §2):**
For the coupled `d`-dimensional hydrodynamic Zakharov system
`i ψ_t + Δψ = n ψ`, `n_t = -ΔΦ`, `Φ_t = -(c_s^2 n + ‖ψ‖^2)`,
the full Zakharov energy density
`e_Z = ∑_j ‖∂_j ψ‖^2 + n ‖ψ‖^2 + ½ (c_s^2 n^2 + ∑_j (∂_j Φ)^2)`
satisfies the exact local conservation law
`∂_t e_Z = ∑_j ∂_j (2 Re(conj(∂_j ψ) ψ_t) + (∂_j Φ) Φ_t)`. -/
theorem zakharov_energy_continuity_pointwise {d : ℕ}
    {c_s n n_t Φ_t : ℝ} {dΦ dΦ_t : Fin d → ℝ} {HΦ : Fin d → Fin d → ℝ}
    {ψ ψ_t : ℂ} {dψ dψ_t : Fin d → ℂ} {Hψ : Fin d → Fin d → ℂ}
    (hSchr : Complex.I * ψ_t + ∑ j : Fin d, Hψ j j = (n : ℂ) * ψ)
    (hnt : n_t = -(∑ j : Fin d, HΦ j j))
    (hΦt : Φ_t = -(c_s ^ 2 * n + ‖ψ‖ ^ 2)) :
    (∑ j : Fin d, 2 * (conj (dψ j) * dψ_t j).re) +
        (n_t * ‖ψ‖ ^ 2 + 2 * n * (conj ψ * ψ_t).re) +
        (c_s ^ 2 * n * n_t + ∑ j : Fin d, dΦ j * dΦ_t j) =
      ∑ j : Fin d,
        ((2 * (conj (Hψ j j) * ψ_t).re + 2 * (conj (dψ j) * dψ_t j).re) +
          (HΦ j j * Φ_t + dΦ j * dΦ_t j)) := by
  -- Split the RHS sum
  have hrhs :
      ∑ j : Fin d,
          ((2 * (conj (Hψ j j) * ψ_t).re + 2 * (conj (dψ j) * dψ_t j).re) +
            (HΦ j j * Φ_t + dΦ j * dΦ_t j)) =
        2 * (conj (∑ j : Fin d, Hψ j j) * ψ_t).re +
          (∑ j : Fin d, 2 * (conj (dψ j) * dψ_t j).re) +
          (∑ j : Fin d, HΦ j j) * Φ_t +
          (∑ j : Fin d, dΦ j * dΦ_t j) := by
    simp_rw [Finset.sum_add_distrib]
    have h1 : ∑ j : Fin d, 2 * (conj (Hψ j j) * ψ_t).re =
        2 * (conj (∑ j : Fin d, Hψ j j) * ψ_t).re := by
      rw [← Finset.mul_sum, map_sum, Finset.sum_mul, Complex.re_sum]
    have h2 : ∑ j : Fin d, HΦ j j * Φ_t = (∑ j : Fin d, HΦ j j) * Φ_t := by
      rw [Finset.sum_mul]
    rw [h1, h2]; ring
  rw [hrhs]
  have hΔ : ∑ j : Fin d, Hψ j j = (n : ℂ) * ψ - Complex.I * ψ_t := by
    linear_combination hSchr
  rw [hΔ, map_sub, sub_mul, Complex.sub_re]
  have hI : (conj (Complex.I * ψ_t) * ψ_t).re = 0 := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hnre : (conj ((n : ℂ) * ψ) * ψ_t).re = n * (conj ψ * ψ_t).re := by
    simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hI, hnre, hnt, hΦt]
  ring

/-- **Global Full Zakharov Energy Conservation (`H_Z(t) = H_Z(0)`, 1972, §2):**
When the total Zakharov energy-flux divergence integral vanishes, the full Zakharov Hamiltonian
`H_Z(t) = ∫ (‖∇ψ‖^2 + n ‖ψ‖^2 + ½ (c_s^2 n^2 + ‖∇Φ‖^2))` is conserved for all time. -/
theorem zakharov_energy_conserved {d : ℕ}
    {H_Z : ℝ → ℝ} {e_t : (Fin d → ℝ) → ℝ → ℝ} {divF : (Fin d → ℝ) → ℝ → Fin d → ℝ}
    (hH_deriv : ∀ t, HasDerivAt H_Z (∫ x : Fin d → ℝ, e_t x t) t)
    (hcont : ∀ x t, e_t x t = ∑ j : Fin d, divF x t j)
    (hflux : ∀ t, ∫ x : Fin d → ℝ, (∑ j : Fin d, divF x t j) = 0) :
    (∀ t, HasDerivAt H_Z 0 t) ∧ (∀ t, H_Z t = H_Z 0) :=
  nls_hamiltonian_conserved hH_deriv hcont hflux

/-! ## Section 3: Zakharov–Vlasov–Petrishchev–Talanov Virial Identity & Collapse (1972, §3) -/

/-- Squared Euclidean norm `‖x‖^2 = ∑_j x_j^2` on `Fin d → ℝ`. -/
def sqNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ j : Fin d, (x j) ^ 2

lemma sqNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ sqNorm x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Pointwise Virial First-Derivative Identity (arbitrary dimension `d`, 1972, §3):**
For any solution of `i ψ_t + Δψ = W ψ` (`W` real, covering both full Zakharov and focusing NLS),
multiplying the plasmon continuity equation by `‖x‖^2` yields the exact divergence identity
`∂_t (‖x‖^2 ‖ψ‖^2) = 4 ∑_j x_j Im(ψ̄ ∂_j ψ) - ∑_j ∂_j (2 ‖x‖^2 Im(ψ̄ ∂_j ψ))`.
Integrating over `ℝ^d` gives `V'(t) = 4 Im ∫ (x · ∇ψ) ψ̄ dx`. -/
theorem virial_first_deriv_identity {d : ℕ}
    {x : Fin d → ℝ} {ρ_t : ℝ} {J divJ : Fin d → ℝ}
    (hcont : ρ_t + ∑ j : Fin d, divJ j = 0) :
    sqNorm x * ρ_t =
      (∑ j : Fin d, 2 * x j * J j) -
        ∑ j : Fin d, (2 * x j * J j + sqNorm x * divJ j) := by
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsum : ∑ j : Fin d, divJ j = -ρ_t := by linarith
  rw [hsum]
  ring

/-- **Pointwise Virial Second-Derivative Identity for General Real Potential `W` (1972, §3):**
For `i ψ_t + Δψ = W ψ` on `ℝ^d` (with symmetric spatial Hessian `Hψ j k = Hψ k j` and
third derivatives `Tψ k j = ∂_k ∂_{jj} ψ`), the virial momentum density
`4 ∑_k x_k Im(ψ̄ ∂_k ψ)` satisfies the exact pointwise divergence identity
`∂_t (4 ∑_k x_k Im(ψ̄ ∂_k ψ)) = 8 ∑_j ‖∂_j ψ‖^2 - 4 (∑_k x_k ∂_k W) ‖ψ‖^2 + ∑_j ∂_j (Flux_j)`,
where `Flux_j = 2 x_j Δ(‖ψ‖^2) - 2 d ∂_j(‖ψ‖^2) - 8 ∑_k x_k Re(conj(∂_k ψ) ∂_j ψ)`.
In particular:
- Setting `W = n` gives the exact Schrödinger-side virial identity of the full Zakharov system:
  `V''(t) = 8 ∫ ‖∇ψ‖^2 - 4 ∫ (x · ∇n) ‖ψ‖^2`.
- Setting `W = -‖ψ‖^2` gives the exact `d`-dimensional focusing NLS virial identity! -/
theorem virial_second_deriv_potential_pointwise {d : ℕ}
    {x : Fin d → ℝ} {ψ ψ_t : ℂ} {dψ dψ_t : Fin d → ℂ}
    {Hψ : Fin d → Fin d → ℂ} {Tψ : Fin d → Fin d → ℂ}
    {W : ℝ} {dW : Fin d → ℝ}
    (hSym : ∀ j k, Hψ j k = Hψ k j)
    (hPDE : Complex.I * ψ_t + ∑ j : Fin d, Hψ j j = (W : ℂ) * ψ)
    (hPDE_diff : ∀ k,
      Complex.I * dψ_t k + ∑ j : Fin d, Tψ k j = (dW k : ℂ) * ψ + (W : ℂ) * dψ k) :
    -- LHS: ∂_t (4 ∑_k x_k Im(ψ̄ ∂_k ψ))
    (∑ k : Fin d, 4 * x k * (conj ψ_t * dψ k + conj ψ * dψ_t k).im) =
    -- Interior virial terms: 8 ‖∇ψ‖^2 - 4 (x · ∇W) ‖ψ‖^2
      8 * (∑ j : Fin d, ‖dψ j‖ ^ 2) -
        4 * (∑ k : Fin d, x k * dW k) * ‖ψ‖ ^ 2 +
    -- Pure divergence terms:
    -- (1) ∑_k ∂_k (2 x_k Δρ - 2 d ∂_k ρ)
      (∑ k : Fin d,
        (2 * (∑ j : Fin d, (2 * ‖dψ j‖ ^ 2 + 2 * (conj ψ * Hψ j j).re)) +
          2 * x k * (∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
          2 * (d : ℝ) * (2 * ‖dψ k‖ ^ 2 + 2 * (conj ψ * Hψ k k).re))) -
    -- (2) ∑_j ∂_j (8 ∑_k x_k Re(conj(∂_k ψ) ∂_j ψ))
      (∑ j : Fin d,
        (8 * ‖dψ j‖ ^ 2 +
          8 * ∑ k : Fin d, x k * (conj (Hψ j k) * dψ j + conj (dψ k) * Hψ j j).re)) := by
  -- Step 1: Simplify the (2 Δρ - 2 d ∂_kk ρ) cancellation in divergence (1)
  have hcancel1 :
      (∑ k : Fin d,
        (2 * (∑ j : Fin d, (2 * ‖dψ j‖ ^ 2 + 2 * (conj ψ * Hψ j j).re)) +
          2 * x k * (∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
          2 * (d : ℝ) * (2 * ‖dψ k‖ ^ 2 + 2 * (conj ψ * Hψ k k).re))) =
      ∑ k : Fin d, 2 * x k * (∑ j : Fin d,
        (4 * (conj (dψ j) * Hψ k j).re +
          2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) := by
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsplit_inner :
        ∑ x : Fin d, (2 * ‖dψ x‖ ^ 2 + 2 * (conj ψ * Hψ x x).re) =
          2 * (∑ x : Fin d, ‖dψ x‖ ^ 2) + 2 * (∑ x : Fin d, (conj ψ * Hψ x x).re) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsplit_inner]
    ring
  rw [hcancel1]
  -- Step 2: Simplify divergence (2) and cancel 8 ∑_j ‖dψ j‖^2
  have hcancel2 :
      ∑ j : Fin d,
        (8 * ‖dψ j‖ ^ 2 +
          8 * ∑ k : Fin d, x k * (conj (Hψ j k) * dψ j + conj (dψ k) * Hψ j j).re) =
      8 * (∑ j : Fin d, ‖dψ j‖ ^ 2) +
        ∑ k : Fin d, 8 * x k *
          (∑ j : Fin d, (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re) := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hSym j k]
    ring
  rw [hcancel2]
  -- Step 3: Reduce to a per-k identity after combining sums over k
  have hcomb :
      8 * (∑ j : Fin d, ‖dψ j‖ ^ 2) - 4 * (∑ k : Fin d, x k * dW k) * ‖ψ‖ ^ 2 +
        (∑ k : Fin d, 2 * x k * (∑ j : Fin d,
          (4 * (conj (dψ j) * Hψ k j).re +
            2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re))) -
        (8 * (∑ j : Fin d, ‖dψ j‖ ^ 2) +
          ∑ k : Fin d, 8 * x k *
            (∑ j : Fin d, (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re)) =
      ∑ k : Fin d, x k *
        (-4 * dW k * ‖ψ‖ ^ 2 +
          (2 * (∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
          8 * (∑ j : Fin d, (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re))) := by
    have hWsum : 4 * (∑ k : Fin d, x k * dW k) * ‖ψ‖ ^ 2 =
        ∑ k : Fin d, 4 * (x k * dW k) * ‖ψ‖ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hWsum]
    calc
      8 * (∑ j : Fin d, ‖dψ j‖ ^ 2) - (∑ k : Fin d, 4 * (x k * dW k) * ‖ψ‖ ^ 2) +
          (∑ k : Fin d, 2 * x k * ∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
          (8 * (∑ j : Fin d, ‖dψ j‖ ^ 2) +
            ∑ k : Fin d, 8 * x k * ∑ j : Fin d,
              (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re)
        = (∑ k : Fin d, 2 * x k * ∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
          (∑ k : Fin d, 4 * (x k * dW k) * ‖ψ‖ ^ 2) -
          (∑ k : Fin d, 8 * x k * ∑ j : Fin d,
            (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re) := by ring
      _ = ∑ k : Fin d, x k *
            (-4 * dW k * ‖ψ‖ ^ 2 +
              (2 * (∑ j : Fin d,
                (4 * (conj (dψ j) * Hψ k j).re +
                  2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
              8 * (∑ j : Fin d, (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re))) := by
          simp_rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
  rw [hcomb]
  -- Step 4: Prove the exact per-k identity
  refine Finset.sum_congr rfl fun k _ => ?_
  -- Express ψ_t and dψ_t k from the PDE and differentiated PDE
  have hψt_eq : ψ_t = Complex.I * (∑ j : Fin d, Hψ j j - (W : ℂ) * ψ) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -Complex.I * hPDE + ψ_t * hI2
  have hdψt_eq : dψ_t k = Complex.I * (∑ j : Fin d, Tψ k j - (dW k : ℂ) * ψ - (W : ℂ) * dψ k) := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    linear_combination -Complex.I * (hPDE_diff k) + dψ_t k * hI2
  -- Notice (conj (dψ j) * Hψ k j).re = (conj (Hψ k j) * dψ j).re!
  have hconj_sym : ∀ j : Fin d, (conj (dψ j) * Hψ k j).re = (conj (Hψ k j) * dψ j).re := by
    intro j; simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  have hsum_simp :
      2 * (∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
        8 * (∑ j : Fin d, (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re) =
      4 * (conj ψ * ∑ j : Fin d, Tψ k j).re - 4 * (conj (dψ k) * ∑ j : Fin d, Hψ j j).re := by
    have h1 : ∀ j : Fin d,
        2 * (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re) -
          8 * (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re =
        4 * (conj ψ * Tψ k j).re - 4 * (conj (dψ k) * Hψ j j).re := by
      intro j
      rw [Complex.add_re, Complex.add_re, hconj_sym j]
      ring
    calc
      2 * (∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
          8 * (∑ j : Fin d, (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re)
        = ∑ j : Fin d,
            (2 * (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re) -
              8 * (conj (Hψ k j) * dψ j + conj (dψ k) * Hψ j j).re) := by
            rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      _ = ∑ j : Fin d, (4 * (conj ψ * Tψ k j).re - 4 * (conj (dψ k) * Hψ j j).re) :=
            Finset.sum_congr rfl fun j _ => h1 j
      _ = 4 * (conj ψ * ∑ j : Fin d, Tψ k j).re - 4 * (conj (dψ k) * ∑ j : Fin d, Hψ j j).re := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
            congr 1
            · congr 1; rw [Finset.mul_sum, Complex.re_sum]
            · congr 1; rw [Finset.mul_sum, Complex.re_sum]
  rw [hsum_simp, hψt_eq, hdψt_eq]
  -- Pure complex algebra!
  set Δψ : ℂ := ∑ j : Fin d, Hψ j j
  set Δψ_k : ℂ := ∑ j : Fin d, Tψ k j
  have hnorm : ‖ψ‖ ^ 2 = ψ.re ^ 2 + ψ.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [hnorm]
  simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Pointwise `d`-Dimensional Focusing Cubic NLS Virial Second-Derivative Identity (1972, §3):**
Specializing to `W = -‖ψ‖^2` (so `∂_k W = -2 Re(ψ̄ ∂_k ψ)`) transforms the potential virial term
`-4 (∑_k x_k ∂_k W) ‖ψ‖^2` into `∑_k ∂_k (2 x_k ‖ψ‖^4) - 2 d ‖ψ‖^4`, yielding the exact
`d`-dimensional **Zakharov–Vlasov–Petrishchev–Talanov virial identity**:
`8 ‖∇ψ‖^2 - 2 d ‖ψ‖^4 = 8 e_NLS + 2 (2 - d) ‖ψ‖^4` (modulo exact spatial divergence)! -/
theorem virial_second_deriv_identity {d : ℕ}
    {x : Fin d → ℝ} {ψ ψ_t : ℂ} {dψ dψ_t : Fin d → ℂ}
    {Hψ : Fin d → Fin d → ℂ} {Tψ : Fin d → Fin d → ℂ}
    (hSym : ∀ j k, Hψ j k = Hψ k j)
    (hPDE : Complex.I * ψ_t + ∑ j : Fin d, Hψ j j + ((‖ψ‖ ^ 2 : ℝ) : ℂ) * ψ = 0)
    (hPDE_diff : ∀ k,
      Complex.I * dψ_t k + ∑ j : Fin d, Tψ k j +
        ((2 * (conj ψ * dψ k).re : ℝ) : ℂ) * ψ + ((‖ψ‖ ^ 2 : ℝ) : ℂ) * dψ k = 0) :
    (∑ k : Fin d, 4 * x k * (conj ψ_t * dψ k + conj ψ * dψ_t k).im) =
      8 * ((∑ j : Fin d, ‖dψ j‖ ^ 2) - (1 / 2) * (‖ψ‖ ^ 2) ^ 2) +
        2 * (2 - (d : ℝ)) * (‖ψ‖ ^ 2) ^ 2 +
      -- Exact divergence term ∑_k ∂_k (2 x_k ‖ψ‖^4)
      (∑ k : Fin d, (2 * (‖ψ‖ ^ 2) ^ 2 + 2 * x k * (4 * ‖ψ‖ ^ 2 * (conj ψ * dψ k).re))) +
      -- Remaining exact divergence terms from the kinetic part
      (∑ k : Fin d,
        (2 * (∑ j : Fin d, (2 * ‖dψ j‖ ^ 2 + 2 * (conj ψ * Hψ j j).re)) +
          2 * x k * (∑ j : Fin d,
            (4 * (conj (dψ j) * Hψ k j).re +
              2 * (conj (dψ k) * Hψ j j + conj ψ * Tψ k j).re)) -
          2 * (d : ℝ) * (2 * ‖dψ k‖ ^ 2 + 2 * (conj ψ * Hψ k k).re))) -
      (∑ j : Fin d,
        (8 * ‖dψ j‖ ^ 2 +
          8 * ∑ k : Fin d, x k * (conj (Hψ j k) * dψ j + conj (dψ k) * Hψ j j).re)) := by
  have hW : Complex.I * ψ_t + ∑ j : Fin d, Hψ j j = ((-(‖ψ‖ ^ 2) : ℝ) : ℂ) * ψ := by
    push_cast at hPDE ⊢; linear_combination hPDE
  have hdW : ∀ k, Complex.I * dψ_t k + ∑ j : Fin d, Tψ k j =
      ((-(2 * (conj ψ * dψ k).re) : ℝ) : ℂ) * ψ + ((-(‖ψ‖ ^ 2) : ℝ) : ℂ) * dψ k := by
    intro k; have hk := hPDE_diff k; push_cast at hk ⊢; linear_combination hk
  have hbase := virial_second_deriv_potential_pointwise (x := x) hSym hW hdW
  rw [hbase]
  have hdiv_pot :
      ∑ k : Fin d, (2 * (‖ψ‖ ^ 2) ^ 2 + 2 * x k * (4 * ‖ψ‖ ^ 2 * (conj ψ * dψ k).re)) =
        2 * (d : ℝ) * (‖ψ‖ ^ 2) ^ 2 -
          4 * (∑ k : Fin d, x k * (-(2 * (conj ψ * dψ k).re))) * ‖ψ‖ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    have h2 : ∑ k : Fin d, 2 * x k * (4 * ‖ψ‖ ^ 2 * (conj ψ * dψ k).re) =
        -(∑ k : Fin d, 4 * (x k * -(2 * (conj ψ * dψ k).re)) * ‖ψ‖ ^ 2) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    linarith
  linarith

/-- **Integrated `d`-Dimensional Zakharov–Vlasov–Petrishchev–Talanov Virial Identity (1972, §3):**
For any `d`-dimensional focusing cubic NLS solution with conserved Hamiltonian
`H_NLS = K(t) - ½ P(t)` (where `K(t) = ∫ ‖∇ψ‖^2`, `P(t) = ∫ ‖ψ‖^4 ≥ 0`), the virial
`V(t) = ∫ ‖x‖^2 ‖ψ‖^2 dx` obeys
`V''(t) = 8 K(t) - 2 d P(t) = 8 H_NLS + 2 (2 - d) P(t)`,
and in every dimension `d ≥ 2`, `V''(t) ≤ 8 H_NLS`. -/
theorem zakharov_virial_identity {d : ℕ}
    {V'' K P H_NLS : ℝ}
    (hH : H_NLS = K - (1 / 2) * P)
    (hV'' : V'' = 8 * K - 2 * (d : ℝ) * P) :
    V'' = 8 * H_NLS + 2 * (2 - (d : ℝ)) * P ∧
    (2 ≤ d → 0 ≤ P → V'' ≤ 8 * H_NLS) := by
  have heq : V'' = 8 * H_NLS + 2 * (2 - (d : ℝ)) * P := by linarith
  refine ⟨heq, fun hd hP => ?_⟩
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hnonpos : 2 * (2 - (d : ℝ)) * P ≤ 0 := by nlinarith
  linarith

/-- **Pointwise Full Coupled Zakharov Virial Identity (arbitrary dimension `d`, 1972, §§2–3):**
For the full `d`-dimensional coupled Zakharov system
`i ψ_t + Δψ = n ψ`, `n_t = -ΔΦ`, `Φ_t = -(c_s^2 n + ‖ψ‖^2)`,
adding the ion virial momentum density `4 n (x · ∇Φ)` to `4 x · Im(ψ̄ ∇ψ)` cancels the
ponderomotive force term `±4 (x · ∇n) ‖ψ‖^2` identically and yields, modulo exact divergence,
`∂_t (4 x · Im(ψ̄ ∇ψ) + 4 n (x · ∇Φ))`
`= 4 d e_Z - 4 (d - 2) ‖∇ψ‖^2 - 4 (d - 1) ‖∇Φ‖^2 + div(Flux_Z)`,
where `e_Z = ‖∇ψ‖^2 + n ‖ψ‖^2 + ½ (c_s^2 n^2 + ‖∇Φ‖^2)`. -/
theorem zakharov_full_virial_ion_pointwise {d : ℕ}
    {c_s n n_t : ℝ} {x dn dΦ dΦ_t : Fin d → ℝ} {HΦ : Fin d → Fin d → ℝ}
    {ρ : ℝ} {dρ : Fin d → ℝ}
    (hSymΦ : ∀ j k, HΦ j k = HΦ k j)
    (hnt : n_t = -(∑ j : Fin d, HΦ j j))
    (hdΦt : ∀ k, dΦ_t k = -(c_s ^ 2 * dn k + dρ k)) :
    -- LHS: ∂_t (4 n ∑_k x_k ∂_k Φ)
    (4 * n_t * (∑ k : Fin d, x k * dΦ k) + 4 * n * (∑ k : Fin d, x k * dΦ_t k)) =
    -- Interior terms: +4 (x · ∇n) ρ + 4 d n ρ + 2 d c_s^2 n^2 + (4 - 2 d) ‖∇Φ‖^2
      4 * (∑ k : Fin d, x k * dn k) * ρ +
      4 * (d : ℝ) * n * ρ +
      2 * (d : ℝ) * c_s ^ 2 * n ^ 2 +
      (4 - 2 * (d : ℝ)) * (∑ k : Fin d, (dΦ k) ^ 2) +
    -- Exact divergence: ∑_j ∂_j (-4 (∂_j Φ)(x · ∇Φ) + 2 x_j ‖∇Φ‖^2 - 2 c_s^2 x_j n^2 - 4 x_j n ρ)
      (∑ j : Fin d,
        (-4 * HΦ j j * (∑ k : Fin d, x k * dΦ k) -
          4 * (dΦ j) ^ 2 -
          4 * dΦ j * (∑ k : Fin d, x k * HΦ j k) +
          2 * (∑ k : Fin d, (dΦ k) ^ 2) +
          4 * x j * (∑ k : Fin d, dΦ k * HΦ j k) -
          2 * c_s ^ 2 * n ^ 2 - 4 * c_s ^ 2 * x j * n * dn j -
          4 * n * ρ - 4 * x j * dn j * ρ - 4 * x j * n * dρ j)) := by
  -- Cancel the symmetric triple-product sums ∑_{j,k} dΦ_j x_k HΦ_{jk} and ∑_{j,k} x_j dΦ_k HΦ_{jk}
  have htriple :
      ∑ j : Fin d, (4 * x j * (∑ k : Fin d, dΦ k * HΦ j k)) =
      ∑ j : Fin d, (4 * dΦ j * (∑ k : Fin d, x k * HΦ j k)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hSymΦ k j]
    ring
  -- Expand the divergence sum cleanly
  have hdiv :
      ∑ j : Fin d,
        (-4 * HΦ j j * (∑ k : Fin d, x k * dΦ k) -
          4 * (dΦ j) ^ 2 -
          4 * dΦ j * (∑ k : Fin d, x k * HΦ j k) +
          2 * (∑ k : Fin d, (dΦ k) ^ 2) +
          4 * x j * (∑ k : Fin d, dΦ k * HΦ j k) -
          2 * c_s ^ 2 * n ^ 2 - 4 * c_s ^ 2 * x j * n * dn j -
          4 * n * ρ - 4 * x j * dn j * ρ - 4 * x j * n * dρ j) =
      -4 * (∑ j : Fin d, HΦ j j) * (∑ k : Fin d, x k * dΦ k) +
        (2 * (d : ℝ) - 4) * (∑ k : Fin d, (dΦ k) ^ 2) -
        2 * (d : ℝ) * c_s ^ 2 * n ^ 2 -
        4 * c_s ^ 2 * n * (∑ k : Fin d, x k * dn k) -
        4 * (d : ℝ) * n * ρ -
        4 * (∑ k : Fin d, x k * dn k) * ρ -
        4 * n * (∑ k : Fin d, x k * dρ k) := by
    have hsplit : ∀ j : Fin d,
        -4 * HΦ j j * (∑ k : Fin d, x k * dΦ k) -
          4 * (dΦ j) ^ 2 -
          4 * dΦ j * (∑ k : Fin d, x k * HΦ j k) +
          2 * (∑ k : Fin d, (dΦ k) ^ 2) +
          4 * x j * (∑ k : Fin d, dΦ k * HΦ j k) -
          2 * c_s ^ 2 * n ^ 2 - 4 * c_s ^ 2 * x j * n * dn j -
          4 * n * ρ - 4 * x j * dn j * ρ - 4 * x j * n * dρ j =
        ((-4 * HΦ j j * (∑ k : Fin d, x k * dΦ k)) +
          (-4 * (dΦ j) ^ 2) +
          (2 * (∑ k : Fin d, (dΦ k) ^ 2)) +
          (-2 * c_s ^ 2 * n ^ 2) +
          (-4 * c_s ^ 2 * x j * n * dn j) +
          (-4 * n * ρ) +
          (-4 * x j * dn j * ρ) +
          (-4 * x j * n * dρ j)) +
        (4 * x j * (∑ k : Fin d, dΦ k * HΦ j k) -
          4 * dΦ j * (∑ k : Fin d, x k * HΦ j k)) := fun j => by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, htriple, sub_self, add_zero]
    simp_rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have s1 : ∑ j : Fin d, -4 * HΦ j j * (∑ k : Fin d, x k * dΦ k) =
        -4 * (∑ j : Fin d, HΦ j j) * (∑ k : Fin d, x k * dΦ k) := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    have s2 : ∑ j : Fin d, -4 * (dΦ j) ^ 2 = -4 * ∑ j : Fin d, (dΦ j) ^ 2 := by
      rw [Finset.mul_sum]
    have s3 : ∑ j : Fin d, -4 * c_s ^ 2 * x j * n * dn j =
        -4 * c_s ^ 2 * n * ∑ j : Fin d, x j * dn j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have s4 : ∑ j : Fin d, -4 * x j * dn j * ρ = -4 * (∑ j : Fin d, x j * dn j) * ρ := by
      rw [← Finset.sum_mul]
      refine congrArg (· * ρ) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    have s5 : ∑ j : Fin d, -4 * x j * n * dρ j = -4 * n * ∑ j : Fin d, x j * dρ j := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    rw [s1, s2, s3, s4, s5]
    ring
  rw [hdiv, hnt]
  have hΦsum : ∑ k : Fin d, x k * dΦ_t k =
      -(c_s ^ 2 * (∑ k : Fin d, x k * dn k) + ∑ k : Fin d, x k * dρ k) := by
    simp_rw [hdΦt]
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  rw [hΦsum]
  ring

/-- **Integrated Full Coupled Zakharov Virial Identity & Inequality (`d ≥ 2`):**
Combining the Schrödinger virial identity `V'' = 8 K - 4 I_pond` with the ion virial identity
`M_ion' = 4 I_pond + 4 d I_int + 2 d E_n + (4 - 2 d) E_Φ` cancels the ponderomotive force
`±4 I_pond` and expresses the total virial rate directly in terms of the conserved full
Zakharov Hamiltonian `H_Z = K + I_int + ½ (E_n + E_Φ)`:
`V'' + M_ion' = 4 d H_Z - 4 (d - 2) K - 4 (d - 1) E_Φ ≤ 4 d H_Z` for all `d ≥ 2`! -/
theorem zakharov_full_virial_identity {d : ℕ}
    {V'' M_ion' K I_pond I_int E_n E_Φ H_Z : ℝ}
    (hHZ : H_Z = K + I_int + (1 / 2) * (E_n + E_Φ))
    (hV'' : V'' = 8 * K - 4 * I_pond)
    (hM : M_ion' = 4 * I_pond + 4 * (d : ℝ) * I_int + 2 * (d : ℝ) * E_n +
      (4 - 2 * (d : ℝ)) * E_Φ) :
    V'' + M_ion' = 4 * (d : ℝ) * H_Z - 4 * ((d : ℝ) - 2) * K - 4 * ((d : ℝ) - 1) * E_Φ ∧
    (2 ≤ d → 0 ≤ K → 0 ≤ E_Φ → V'' + M_ion' ≤ 4 * (d : ℝ) * H_Z) := by
  have heq :
      V'' + M_ion' = 4 * (d : ℝ) * H_Z - 4 * ((d : ℝ) - 2) * K - 4 * ((d : ℝ) - 1) * E_Φ := by
    rw [hHZ, hV'', hM]; ring
  refine ⟨heq, fun hd hK hEΦ => ?_⟩
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h1 : 0 ≤ 4 * ((d : ℝ) - 2) * K := by nlinarith
  have h2 : 0 ≤ 4 * ((d : ℝ) - 1) * E_Φ := by nlinarith
  linarith

/-- **Concave Quadratic Upper Bound from `V''(t) ≤ -c`:**
If `V, V', V'' : ℝ → ℝ` satisfy `HasDerivAt V (V' t) t`, `HasDerivAt V' (V'' t) t`, and
`V'' t ≤ -c` for all `t ∈ [0, T]`, then
`V t ≤ V 0 + V' 0 * t - (c / 2) * t ^ 2` for every `t ∈ [0, T]`. -/
theorem virial_quadratic_upper_bound {V V' V'' : ℝ → ℝ} {c T : ℝ}
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (V' t) t)
    (hV' : ∀ t ∈ Icc 0 T, HasDerivAt V' (V'' t) t)
    (hbound : ∀ t ∈ Icc 0 T, V'' t ≤ -c) :
    ∀ t ∈ Icc 0 T, V t ≤ V 0 + V' 0 * t - (c / 2) * t ^ 2 := by
  let g : ℝ → ℝ := fun t => V t - (V 0 + V' 0 * t - (c / 2) * t ^ 2)
  let g' : ℝ → ℝ := fun t => V' t - (V' 0 - c * t)
  have hg' : ∀ t ∈ Icc 0 T, HasDerivAt g (g' t) t := by
    intro t ht
    have hq : HasDerivAt (fun s => V 0 + V' 0 * s - (c / 2) * s ^ 2) (V' 0 - c * t) t := by
      have h1 := (hasDerivAt_const t (V 0)).fun_add ((hasDerivAt_id' t).const_mul (V' 0))
      have h2 := (hasDerivAt_pow 2 t).const_mul (c / 2)
      convert h1.fun_sub h2 using 1; ring
    exact (hV t ht).fun_sub hq
  have hg'' : ∀ t ∈ Icc 0 T, HasDerivAt g' (V'' t + c) t := by
    intro t ht
    have hq' : HasDerivAt (fun s => V' 0 - c * s) (-c) t := by
      have h := (hasDerivAt_const t (V' 0)).fun_sub ((hasDerivAt_id' t).const_mul c)
      convert h using 1; ring
    have h := (hV' t ht).fun_sub hq'
    convert h using 1; ring
  have hg'_anti : AntitoneOn g' (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun t ht => (hg'' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg'' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg'' t (interior_subset ht)).deriv]
      linarith [hbound t (interior_subset ht)]
  have hg'_nonpos : ∀ t ∈ Icc 0 T, g' t ≤ 0 := by
    intro t ht
    have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, le_trans ht.1 ht.2⟩
    have hle := hg'_anti h0 ht ht.1
    have hg'0 : g' 0 = 0 := by simp [g']
    linarith
  have hg_anti : AntitoneOn g (Icc 0 T) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
    · exact fun t ht => (hg' t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg' t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hg' t (interior_subset ht)).deriv]
      exact hg'_nonpos t (interior_subset ht)
  intro t ht
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, le_trans ht.1 ht.2⟩
  have hle := hg_anti h0 ht ht.1
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g t ≤ 0 := by linarith
  dsimp only [g] at hgt
  linarith

/-- **Explicit Quantitative Collapse-Time Upper Bound (Zakharov 1972, §3):**
If a nonnegative virial `V` exists on `[0, T]` (`T ≥ 0`, `V 0 ≥ 0`, `V T ≥ 0`) and satisfies
`V'' t ≤ -c` (`c > 0`) on `[0, T]`, then the existence time `T` is strictly bounded above by
`T ≤ (V' 0 + √((V' 0)^2 + 2 c V 0)) / c`. -/
theorem collapse_time_upper_bound {V V' V'' : ℝ → ℝ} {c T : ℝ}
    (hc : 0 < c) (hT : 0 ≤ T)
    (hV0 : 0 ≤ V 0) (hVT : 0 ≤ V T)
    (hV : ∀ t ∈ Icc 0 T, HasDerivAt V (V' t) t)
    (hV' : ∀ t ∈ Icc 0 T, HasDerivAt V' (V'' t) t)
    (hbound : ∀ t ∈ Icc 0 T, V'' t ≤ -c) :
    T ≤ (V' 0 + Real.sqrt ((V' 0) ^ 2 + 2 * c * V 0)) / c := by
  have hquad := virial_quadratic_upper_bound hV hV' hbound T ⟨hT, le_rfl⟩
  have hdisc : 0 ≤ (V' 0) ^ 2 + 2 * c * V 0 := by positivity
  have hsq : (c * T - V' 0) ^ 2 ≤ (V' 0) ^ 2 + 2 * c * V 0 := by
    have h1 : 0 ≤ V 0 + V' 0 * T - (c / 2) * T ^ 2 := le_trans hVT hquad
    nlinarith
  have hsqrt : c * T - V' 0 ≤ Real.sqrt ((V' 0) ^ 2 + 2 * c * V 0) := by
    calc
      c * T - V' 0 ≤ |c * T - V' 0| := le_abs_self _
      _ = Real.sqrt ((c * T - V' 0) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((V' 0) ^ 2 + 2 * c * V 0) := Real.sqrt_le_sqrt hsq
  rw [le_div_iff₀ hc]
  linarith

/-- **Finite-Time Virial Obstruction Lemma:**
No globally defined nonnegative function `V : ℝ → ℝ` on `[0, ∞)` can satisfy `V''(t) ≤ -c`
for a positive constant `c > 0`. -/
theorem finite_time_collapse_of_second_deriv_le {V V' V'' : ℝ → ℝ} {c : ℝ}
    (hc : 0 < c)
    (hnonneg : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hV : ∀ t, 0 ≤ t → HasDerivAt V (V' t) t)
    (hV' : ∀ t, 0 ≤ t → HasDerivAt V' (V'' t) t)
    (hbound : ∀ t, 0 ≤ t → V'' t ≤ -c) :
    False := by
  let Tstar : ℝ := (V' 0 + Real.sqrt ((V' 0) ^ 2 + 2 * c * V 0)) / c
  have hV0 : 0 ≤ V 0 := hnonneg 0 le_rfl
  have hTstar_nonneg : 0 ≤ Tstar := by
    apply div_nonneg _ hc.le
    have h1 : (V' 0) ^ 2 ≤ (V' 0) ^ 2 + 2 * c * V 0 := by nlinarith
    have h2 : |V' 0| ≤ Real.sqrt ((V' 0) ^ 2 + 2 * c * V 0) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt h1
    linarith [neg_abs_le (V' 0)]
  let T : ℝ := Tstar + 1
  have hT : 0 ≤ T := by linarith
  have hle := collapse_time_upper_bound hc hT hV0 (hnonneg T hT)
    (fun t ht => hV t ht.1) (fun t ht => hV' t ht.1) (fun t ht => hbound t ht.1)
  dsimp only [T, Tstar] at hle
  linarith

/-- **Zakharov–Vlasov–Petrishchev–Talanov Finite-Time Collapse Theorem (`d ≥ 2`, 1972, §3):**
In any dimension `d ≥ 2` (critical `d = 2` and supercritical `d = 3`), for any solution of the
focusing cubic NLS with conserved negative Hamiltonian `H_NLS < 0` and nonnegative quartic norm
`P(t) = ∫ ‖ψ‖^4 ≥ 0` satisfying the virial identity `V''(t) = 8 H_NLS + 2 (2 - d) P(t)`:
1. Any solution on `[0, T]` must obey the explicit collapse-time bound
   `T ≤ (V'(0) + √(V'(0)^2 - 16 H_NLS V(0))) / (-8 H_NLS)`.
2. No global solution on `[0, ∞)` exists! -/
theorem zakharov_finite_time_collapse {d : ℕ} (hd : 2 ≤ d)
    {V V' V'' P : ℝ → ℝ} {H_NLS : ℝ} (hHneg : H_NLS < 0) :
    (∀ T ≥ 0,
      0 ≤ V 0 → 0 ≤ V T →
      (∀ t ∈ Icc 0 T, 0 ≤ P t) →
      (∀ t ∈ Icc 0 T, HasDerivAt V (V' t) t) →
      (∀ t ∈ Icc 0 T, HasDerivAt V' (V'' t) t) →
      (∀ t ∈ Icc 0 T, V'' t = 8 * H_NLS + 2 * (2 - (d : ℝ)) * P t) →
      T ≤ (V' 0 + Real.sqrt ((V' 0) ^ 2 - 16 * H_NLS * V 0)) / (-8 * H_NLS)) ∧
    ((∀ t ≥ 0, 0 ≤ V t) →
      (∀ t ≥ 0, 0 ≤ P t) →
      (∀ t ≥ 0, HasDerivAt V (V' t) t) →
      (∀ t ≥ 0, HasDerivAt V' (V'' t) t) →
      (∀ t ≥ 0, V'' t = 8 * H_NLS + 2 * (2 - (d : ℝ)) * P t) →
      False) := by
  have hc : 0 < -8 * H_NLS := by linarith
  have hd' : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  constructor
  · intro T hT hV0 hVT hP hV hV' hvir
    have hbound : ∀ t ∈ Icc 0 T, V'' t ≤ -(-8 * H_NLS) := by
      intro t ht
      have hPt := hP t ht
      rw [hvir t ht]
      nlinarith
    have h := collapse_time_upper_bound hc hT hV0 hVT hV hV' hbound
    convert h using 2
    ring
  · intro hVnonneg hP hV hV' hvir
    have hbound : ∀ t ≥ 0, V'' t ≤ -(-8 * H_NLS) := by
      intro t ht
      have hPt := hP t ht
      rw [hvir t ht]
      nlinarith
    exact finite_time_collapse_of_second_deriv_le hc hVnonneg hV hV' hbound

/-- Mass-preserving `L²`-rescaling of a `d`-dimensional wave profile:
`ψ_λ(x) = λ^(d/2) ψ(λ x)`. -/
def massPreservingScale {d : ℕ} (ψ : (Fin d → ℝ) → ℂ) (lam : ℝ) (x : Fin d → ℝ) : ℂ :=
  ((lam ^ ((d : ℝ) / 2) : ℝ) : ℂ) * ψ (lam • x)

/-- Rescaled NLS Hamiltonian functional `H_scale d K P λ = λ^2 K - ½ λ^d P`. -/
def nlsScaledHamiltonian (d : ℕ) (K P lam : ℝ) : ℝ :=
  lam ^ 2 * K - (1 / 2) * lam ^ d * P

/-- **Exact `d`-Dimensional Mass-Preserving Rescaling Integrals (Bochner integral on `Fin d → ℝ`):**
For any `λ > 0` and wave profile `ψ : (Fin d → ℝ) → ℂ`, under `ψ_λ(x) = λ^(d/2) ψ(λ x)`:
1. Total plasmon number (mass) is **strictly invariant**: `∫ ‖ψ_λ‖^2 = ∫ ‖ψ‖^2`,
2. Quartic self-focusing potential scales as **`λ^d`**: `∫ ‖ψ_λ‖^4 = λ^d ∫ ‖ψ‖^4`,
3. Gradient kinetic term (for `∇ψ_λ(x) = λ^(d/2 + 1) (∇ψ)(λ x)`) scales as **`λ^2`**:
   `∫ ∑_j ‖λ^(d/2 + 1) (dψ (λ • x) j)‖^2 = λ^2 ∫ ∑_j ‖dψ x j‖^2`. -/
theorem nls_rescaling_integrals {d : ℕ} (ψ : (Fin d → ℝ) → ℂ) (dψ : (Fin d → ℝ) → Fin d → ℂ)
    {lam : ℝ} (hlam : 0 < lam) :
    (∫ x : Fin d → ℝ, ‖massPreservingScale ψ lam x‖ ^ 2 = ∫ x : Fin d → ℝ, ‖ψ x‖ ^ 2) ∧
    (∫ x : Fin d → ℝ, (‖massPreservingScale ψ lam x‖ ^ 2) ^ 2 =
      lam ^ d * ∫ x : Fin d → ℝ, (‖ψ x‖ ^ 2) ^ 2) ∧
    (∫ x : Fin d → ℝ, ∑ j : Fin d, ‖((lam ^ ((d : ℝ) / 2 + 1) : ℝ) : ℂ) * dψ (lam • x) j‖ ^ 2 =
      lam ^ 2 * ∫ x : Fin d → ℝ, ∑ j : Fin d, ‖dψ x j‖ ^ 2) := by
  have hfinrank : Module.finrank ℝ (Fin d → ℝ) = d := Module.finrank_fin_fun ℝ
  have hscale_int : ∀ f : (Fin d → ℝ) → ℝ,
      ∫ x : Fin d → ℝ, f (lam • x) = (lam ^ d)⁻¹ * ∫ x : Fin d → ℝ, f x := by
    intro f
    let e : (Fin d → ℝ) ≃ᵐ (Fin d → ℝ) := MeasurableEquiv.smul (Units.mk0 lam hlam.ne')
    have he_fun : (e : (Fin d → ℝ) → (Fin d → ℝ)) = fun x => lam • x := rfl
    have hmap : Measure.map e (volume : Measure (Fin d → ℝ)) =
        ENNReal.ofReal |(lam ^ d)⁻¹| • (volume : Measure (Fin d → ℝ)) := by
      ext s hs
      rw [Measure.map_apply e.measurable hs, he_fun, Measure.smul_apply, smul_eq_mul]
      have hpre := MeasureTheory.Measure.addHaar_preimage_smul
        (volume : Measure (Fin d → ℝ)) hlam.ne' s
      rw [hfinrank] at hpre
      exact hpre
    have h1 := MeasureTheory.integral_map_equiv e f (μ := (volume : Measure (Fin d → ℝ)))
    rw [hmap, MeasureTheory.integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
      abs_of_pos (inv_pos.mpr (pow_pos hlam d)), smul_eq_mul] at h1
    simpa [he_fun] using h1.symm
  have hpow2 : (lam ^ ((d : ℝ) / 2)) ^ 2 = lam ^ d := by
    rw [← Real.rpow_natCast (lam ^ ((d : ℝ) / 2)) 2, ← Real.rpow_mul hlam.le]
    have h2 : (d : ℝ) / 2 * (2 : ℕ) = (d : ℝ) := by push_cast; ring
    rw [h2, Real.rpow_natCast]
  have hpow2_plus1 : (lam ^ ((d : ℝ) / 2 + 1)) ^ 2 = lam ^ d * lam ^ 2 := by
    rw [Real.rpow_add hlam, Real.rpow_one, mul_pow, hpow2]
  have hlamd_ne : lam ^ d ≠ 0 := pow_ne_zero d hlam.ne'
  refine ⟨?_, ?_, ?_⟩
  · -- Mass invariance
    have hfn : (fun x : Fin d → ℝ => ‖massPreservingScale ψ lam x‖ ^ 2) =
        fun x => lam ^ d * ‖ψ (lam • x)‖ ^ 2 := by
      funext x
      unfold massPreservingScale
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlam _),
        mul_pow, hpow2]
    rw [hfn, integral_const_mul, hscale_int (fun x => ‖ψ x‖ ^ 2)]
    field_simp [hlamd_ne]
  · -- Quartic potential scaling λ^d
    have hfn : (fun x : Fin d → ℝ => (‖massPreservingScale ψ lam x‖ ^ 2) ^ 2) =
        fun x => (lam ^ d) ^ 2 * (‖ψ (lam • x)‖ ^ 2) ^ 2 := by
      funext x
      unfold massPreservingScale
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlam _),
        mul_pow, hpow2, mul_pow]
    rw [hfn, integral_const_mul, hscale_int (fun x => (‖ψ x‖ ^ 2) ^ 2)]
    field_simp [hlamd_ne]
  · -- Kinetic energy scaling λ^2
    have hfn :
        (fun x : Fin d → ℝ =>
          ∑ j : Fin d, ‖((lam ^ ((d : ℝ) / 2 + 1) : ℝ) : ℂ) * dψ (lam • x) j‖ ^ 2) =
        fun x => (lam ^ d * lam ^ 2) * ∑ j : Fin d, ‖dψ (lam • x) j‖ ^ 2 := by
      funext x
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hlam _),
        mul_pow, hpow2_plus1]
    rw [hfn, integral_const_mul, hscale_int (fun x => ∑ j : Fin d, ‖dψ x j‖ ^ 2)]
    field_simp [hlamd_ne]

/-- **Dimension-Dependent NLS Scaling Trichotomy (1972, §3):**
For any nonzero wave profile with kinetic energy `K > 0` and quartic norm `P > 0`, the rescaled
Hamiltonian `H_scale d K P λ = λ^2 K - ½ λ^d P` exhibits a sharp dimensional trichotomy:
1. **Subcritical `d = 1`:** bounded below for all `λ > 0` by `-P^2 / (16 K)`, attained at
   `λ_min = P / (4 K) > 0` (explaining the energetic stability of 1D Langmuir solitons).
2. **Critical `d = 2`:** scale-invariant (`λ^2 (K - ½ P)`): negative for some `λ > 0`
   (and unbounded below) **if and only if** `2 K < P` (critical Townes mass threshold).
3. **Supercritical `d ≥ 3` (including physical `d = 3`):** unbounded below
   (`H_scale d K P λ → -∞` as `λ → +∞`), so **every** nonzero profile can be compressed to
   strictly negative Hamiltonian (`∃ λ > 0, H_scale d K P λ < 0`), making 3D Langmuir caverns
   unconditionally unstable to finite-time collapse! -/
theorem nls_scaling_trichotomy {K P : ℝ} (hK : 0 < K) (hP : 0 < P) :
    -- (1) Subcritical d = 1: exact lower bound and minimizer
    ((∀ lam : ℝ, -(P ^ 2) / (16 * K) ≤ nlsScaledHamiltonian 1 K P lam) ∧
      nlsScaledHamiltonian 1 K P (P / (4 * K)) = -(P ^ 2) / (16 * K)) ∧
    -- (2) Critical d = 2: sharp sign threshold 2 K < P
    (((∃ lam > 0, nlsScaledHamiltonian 2 K P lam < 0) ↔ 2 * K < P) ∧
      (P ≤ 2 * K → ∀ lam > 0, 0 ≤ nlsScaledHamiltonian 2 K P lam)) ∧
    -- (3) Supercritical d ≥ 3: tends to -∞ and admits negative energy for EVERY K, P > 0
    (∀ d : ℕ, 3 ≤ d →
      Tendsto (nlsScaledHamiltonian d K P) atTop atBot ∧
      ∃ lam > 0, nlsScaledHamiltonian d K P lam < 0) := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · -- d = 1 lower bound
    intro lam
    unfold nlsScaledHamiltonian
    have hsq : 0 ≤ K * (lam - P / (4 * K)) ^ 2 := by positivity
    have hident :
        lam ^ 2 * K - 1 / 2 * lam ^ 1 * P - (-(P ^ 2) / (16 * K)) =
          K * (lam - P / (4 * K)) ^ 2 := by
      field_simp [hK.ne']; ring
    linarith
  · -- d = 1 minimizer value
    unfold nlsScaledHamiltonian
    field_simp [hK.ne']; ring
  · -- d = 2 iff 2 K < P
    constructor
    · rintro ⟨lam, hlam, hneg⟩
      unfold nlsScaledHamiltonian at hneg
      have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
      have hfact : lam ^ 2 * (K - (1 / 2) * P) < 0 := by linarith
      nlinarith
    · intro hlt
      refine ⟨1, one_pos, ?_⟩
      unfold nlsScaledHamiltonian
      linarith
  · -- d = 2 nonneg when P ≤ 2 K
    intro hle lam hlam
    unfold nlsScaledHamiltonian
    have hlam2 : 0 ≤ lam ^ 2 := sq_nonneg lam
    nlinarith
  · -- d ≥ 3: tends to -∞ and ∃ lam > 0, H < 0
    intro d hd
    have hlim : Tendsto (nlsScaledHamiltonian d K P) atTop atBot := by
      -- For lam ≥ 1, lam^d ≥ lam^3, so H(lam) ≤ lam^2 * (K - (1/2) * lam * P)
      -- For lam ≥ max 1 (2 * K / P + 1), H(lam) ≤ -(P / 2) * lam^2 → -∞
      rw [tendsto_atBot]
      intro M
      filter_upwards [eventually_ge_atTop (max 1 (max (2 * K / P + 1) (2 * |M| / P + 1)))]
        with lam hlam
      have h1 : 1 ≤ lam := le_trans (le_max_left _ _) hlam
      have h2 : 2 * K / P + 1 ≤ lam :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlam
      have h3 : 2 * |M| / P + 1 ≤ lam :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlam
      have hpow : lam ^ 3 ≤ lam ^ d := pow_le_pow_right₀ h1 hd
      have hK_le : K ≤ (1 / 2) * P * (lam - 1) := by
        have := (div_le_iff₀ hP).mp (by linarith : 2 * K / P ≤ lam - 1)
        linarith
      have hM_le : |M| ≤ (1 / 2) * P * lam := by
        have := (div_le_iff₀ hP).mp (by linarith : 2 * |M| / P ≤ lam)
        linarith
      have hlam2 : 1 ≤ lam ^ 2 := by nlinarith
      have hH_le : nlsScaledHamiltonian d K P lam ≤ -(1 / 2) * P * lam ^ 2 := by
        unfold nlsScaledHamiltonian
        have hstep1 : lam ^ 2 * K - (1 / 2) * lam ^ d * P ≤
            lam ^ 2 * K - (1 / 2) * lam ^ 3 * P := by nlinarith
        have hstep2 : lam ^ 2 * K - (1 / 2) * lam ^ 3 * P =
            lam ^ 2 * (K - (1 / 2) * P * lam) := by ring
        have hstep3 : K - (1 / 2) * P * lam ≤ -(1 / 2) * P := by linarith
        nlinarith
      have hlam_le_sq : lam ≤ lam ^ 2 := by nlinarith
      have hnegM : -(1 / 2) * P * lam ^ 2 ≤ M := by
        have h1' : -|M| ≤ M := neg_abs_le M
        nlinarith
      linarith
    refine ⟨hlim, ?_⟩
    have hev : ∀ᶠ lam in atTop, nlsScaledHamiltonian d K P lam < 0 :=
      hlim.eventually (eventually_lt_atBot 0)
    rcases (hev.and (eventually_gt_atTop (0 : ℝ))).exists with ⟨lam, hneg, hpos⟩
    exact ⟨lam, hpos, hneg⟩

/-! ## Section 4: Modulational (Benjamin–Feir / Zakharov) Instability (1972, §1) -/

/-- Uniform monochromatic Langmuir wave of real amplitude `E₀`:
`ψ₀(x, t) = E₀ exp(i E₀^2 t)`. -/
def uniformLangmuirWave (E₀ _x t : ℝ) : ℂ :=
  (E₀ : ℂ) * Complex.exp (Complex.I * ((E₀ ^ 2 * t : ℝ) : ℂ))

/-- **Exact Uniform Langmuir Wave Solution of the Focusing Cubic NLS:**
For every `E₀ ∈ ℝ`, `uniformLangmuirWave E₀` solves `i ψ_t + ψ_xx + ‖ψ‖^2 ψ = 0`
at every `(x, t) ∈ ℝ²`. -/
theorem uniformLangmuirWave_solves_nls (E₀ x t : ℝ) :
    SolvesNLS1DAt (uniformLangmuirWave E₀) x t := by
  have hφ : HasDerivAt (fun s => E₀ ^ 2 * s) (E₀ ^ 2) t := by
    simpa using (hasDerivAt_id' t).const_mul (E₀ ^ 2)
  have hψ_t : HasDerivAt (fun s => uniformLangmuirWave E₀ x s)
      (Complex.I * ((E₀ ^ 2 : ℝ) : ℂ) * uniformLangmuirWave E₀ x t) t := by
    have h := (hasDerivAt_cexp_I_mul_ofReal hφ).const_mul (E₀ : ℂ)
    have hfn : (fun s => uniformLangmuirWave E₀ x s) =
        fun s => (E₀ : ℂ) * Complex.exp (Complex.I * ((E₀ ^ 2 * s : ℝ) : ℂ)) := rfl
    rw [hfn]
    convert h using 1
    unfold uniformLangmuirWave; ring
  have hψ_x : ∀ y, HasDerivAt (fun z => uniformLangmuirWave E₀ z t) 0 y := fun y =>
    hasDerivAt_const y _
  have hψ_xx : HasDerivAt (fun _ : ℝ => (0 : ℂ)) 0 x := hasDerivAt_const x 0
  refine ⟨_, 0, 0, fun _ => 0, hψ_t, hψ_x, rfl, hψ_xx, ?_⟩
  have hnorm : ‖uniformLangmuirWave E₀ x t‖ ^ 2 = E₀ ^ 2 := by
    unfold uniformLangmuirWave
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
      Real.norm_eq_abs, sq_abs]
  rw [hnorm]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination ((E₀ ^ 2 : ℝ) : ℂ) * uniformLangmuirWave E₀ x t * hI2

/-- **Linearization of the Focusing Cubic NLS around the Uniform Langmuir Wave (1972, §1):**
Substituting `ψ_ε(x, t) = (E₀ + ε (u + i w)) exp(i E₀^2 t)` into the NLS residual
`R(ε) = i ψ_t + ψ_xx + ‖ψ‖^2 ψ` and differentiating with respect to `ε` at `ε = 0` yields
`R'(0) = ((-w_t + u_xx + 2 E₀^2 u) + i (u_t + w_xx)) exp(i E₀^2 t)`,
so the linearized modulation system is `u_t = -w_xx`, `w_t = u_xx + 2 E₀^2 u`. -/
theorem nls_linearization_about_uniform_wave (E₀ u w u_t w_t u_xx w_xx t : ℝ) :
    let E : ℂ := Complex.exp (Complex.I * ((E₀ ^ 2 * t : ℝ) : ℂ))
    let R : ℝ → ℂ := fun ε =>
      Complex.I * ((((ε * u_t : ℝ) : ℂ) + Complex.I * ((ε * w_t : ℝ) : ℂ)) +
          Complex.I * ((E₀ ^ 2 : ℝ) : ℂ) *
            (((E₀ + ε * u : ℝ) : ℂ) + Complex.I * ((ε * w : ℝ) : ℂ))) * E +
      (((ε * u_xx : ℝ) : ℂ) + Complex.I * ((ε * w_xx : ℝ) : ℂ)) * E +
      ((((E₀ + ε * u) ^ 2 + (ε * w) ^ 2 : ℝ) : ℂ) *
        (((E₀ + ε * u : ℝ) : ℂ) + Complex.I * ((ε * w : ℝ) : ℂ))) * E
    HasDerivAt R
      ((((-w_t + u_xx + 2 * E₀ ^ 2 * u : ℝ) : ℂ) +
        Complex.I * ((u_t + w_xx : ℝ) : ℂ)) * E) 0 := by
  intro E R
  -- Decompose R(ε) = (R_re(ε) + I * R_im(ε)) * E
  let R_re : ℝ → ℝ := fun ε =>
    -ε * w_t - E₀ ^ 2 * (E₀ + ε * u) + ε * u_xx +
      ((E₀ + ε * u) ^ 2 + (ε * w) ^ 2) * (E₀ + ε * u)
  let R_im : ℝ → ℝ := fun ε =>
    ε * u_t - E₀ ^ 2 * (ε * w) + ε * w_xx +
      ((E₀ + ε * u) ^ 2 + (ε * w) ^ 2) * (ε * w)
  have hReq : R = fun ε => ((R_re ε : ℂ) + Complex.I * (R_im ε : ℂ)) * E := by
    funext ε
    dsimp only [R, R_re, R_im]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    push_cast
    linear_combination
      E * (((ε * w_t : ℂ) + (E₀ ^ 2 : ℂ) * ((E₀ + ε * u : ℂ) + Complex.I * (ε * w : ℂ))) * hI2)
  rw [hReq]
  have hpoly_re : HasDerivAt R_re (-w_t + u_xx + 2 * E₀ ^ 2 * u) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => -ε * w_t) (-w_t) 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).fun_neg.mul_const w_t
      convert h using 1; ring
    have h2 : HasDerivAt (fun ε : ℝ => E₀ ^ 2 * (E₀ + ε * u)) (E₀ ^ 2 * u) 0 := by
      have h := ((hasDerivAt_const (0 : ℝ) E₀).fun_add
        ((hasDerivAt_id' (0 : ℝ)).mul_const u)).const_mul (E₀ ^ 2)
      convert h using 1; ring
    have h3 : HasDerivAt (fun ε : ℝ => ε * u_xx) u_xx 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).mul_const u_xx
      convert h using 1; ring
    have hlin : HasDerivAt (fun ε : ℝ => E₀ + ε * u) u 0 := by
      have h := (hasDerivAt_const (0 : ℝ) E₀).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const u)
      convert h using 1; ring
    have hsq1 : HasDerivAt (fun ε : ℝ => (E₀ + ε * u) ^ 2) (2 * E₀ * u) 0 := by
      have h := hlin.fun_pow 2
      convert h using 1; ring
    have hsq2 : HasDerivAt (fun ε : ℝ => (ε * w) ^ 2) 0 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const w).fun_pow 2
      convert h using 1; ring
    have h4 : HasDerivAt (fun ε : ℝ => ((E₀ + ε * u) ^ 2 + (ε * w) ^ 2) * (E₀ + ε * u))
        (3 * E₀ ^ 2 * u) 0 := by
      have h := (hsq1.fun_add hsq2).fun_mul hlin
      convert h using 1; ring
    have hall := ((h1.fun_sub h2).fun_add h3).fun_add h4
    convert hall using 1; ring
  have hpoly_im : HasDerivAt R_im (u_t + w_xx) 0 := by
    have h1 : HasDerivAt (fun ε : ℝ => ε * u_t) u_t 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).mul_const u_t
      convert h using 1; ring
    have h2 : HasDerivAt (fun ε : ℝ => E₀ ^ 2 * (ε * w)) (E₀ ^ 2 * w) 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const w).const_mul (E₀ ^ 2)
      convert h using 1; ring
    have h3 : HasDerivAt (fun ε : ℝ => ε * w_xx) w_xx 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).mul_const w_xx
      convert h using 1; ring
    have hlin : HasDerivAt (fun ε : ℝ => E₀ + ε * u) u 0 := by
      have h := (hasDerivAt_const (0 : ℝ) E₀).fun_add ((hasDerivAt_id' (0 : ℝ)).mul_const u)
      convert h using 1; ring
    have hsq1 : HasDerivAt (fun ε : ℝ => (E₀ + ε * u) ^ 2) (2 * E₀ * u) 0 := by
      have h := hlin.fun_pow 2
      convert h using 1; ring
    have hsq2 : HasDerivAt (fun ε : ℝ => (ε * w) ^ 2) 0 0 := by
      have h := ((hasDerivAt_id' (0 : ℝ)).mul_const w).fun_pow 2
      convert h using 1; ring
    have hlinw : HasDerivAt (fun ε : ℝ => ε * w) w 0 := by
      have h := (hasDerivAt_id' (0 : ℝ)).mul_const w
      convert h using 1; ring
    have h4 : HasDerivAt (fun ε : ℝ => ((E₀ + ε * u) ^ 2 + (ε * w) ^ 2) * (ε * w))
        (E₀ ^ 2 * w) 0 := by
      have h := (hsq1.fun_add hsq2).fun_mul hlinw
      convert h using 1; ring
    have hall := ((h1.fun_sub h2).fun_add h3).fun_add h4
    convert hall using 1; ring
  have hc := ((hasDerivAt_ofReal_comp hpoly_re).fun_add
    ((hasDerivAt_ofReal_comp hpoly_im).const_mul Complex.I)).mul_const E
  convert hc using 1

/-- Linearized NLS modulation PDE predicate (`u_t = -w_xx`, `w_t = u_xx + 2 E₀^2 u`)
at `(x, t) ∈ ℝ²` via genuine Mathlib `HasDerivAt` certificates. -/
def SolvesLinearizedNLSAt (E₀ : ℝ) (u w : ℝ → ℝ → ℝ) (x t : ℝ) : Prop :=
  ∃ (u_t w_t u_xx w_xx : ℝ) (u_x_fn w_x_fn : ℝ → ℝ),
    HasDerivAt (fun s => u x s) u_t t ∧
    HasDerivAt (fun s => w x s) w_t t ∧
    (∀ y, HasDerivAt (fun z => u z t) (u_x_fn y) y) ∧
    HasDerivAt u_x_fn u_xx x ∧
    (∀ y, HasDerivAt (fun z => w z t) (w_x_fn y) y) ∧
    HasDerivAt w_x_fn w_xx x ∧
    u_t = -w_xx ∧
    w_t = u_xx + 2 * E₀ ^ 2 * u x t

/-- **Modulational (Benjamin–Feir / Zakharov) Instability Dispersion Relation (1972, §1):**
A nontrivial harmonic normal mode `(u, w) = (A e^{Ω t} cos(k x), B e^{Ω t} cos(k x))`
(`(A, B) ≠ (0, 0)`) solves the linearized focusing NLS modulation PDEs everywhere in `ℝ²`
**if and only if** `Ω A = k^2 B` and `Ω B = (2 E₀^2 - k^2) A`; in particular, there exists a
nontrivial normal mode with growth rate `Ω` and wavenumber `k` **if and only if**
`Ω ^ 2 = k ^ 2 * (2 * E₀ ^ 2 - k ^ 2)`. -/
theorem modulational_instability_dispersion (E₀ k Ω : ℝ) :
    (∃ A B : ℝ, (A ≠ 0 ∨ B ≠ 0) ∧
      ∀ x t, SolvesLinearizedNLSAt E₀
        (fun y s => A * Real.exp (Ω * s) * Real.cos (k * y))
        (fun y s => B * Real.exp (Ω * s) * Real.cos (k * y)) x t) ↔
    Ω ^ 2 = k ^ 2 * (2 * E₀ ^ 2 - k ^ 2) := by
  have hmode : ∀ A B x t,
      SolvesLinearizedNLSAt E₀
        (fun y s => A * Real.exp (Ω * s) * Real.cos (k * y))
        (fun y s => B * Real.exp (Ω * s) * Real.cos (k * y)) x t ↔
      (A * Ω * Real.exp (Ω * t) * Real.cos (k * x) =
          B * k ^ 2 * Real.exp (Ω * t) * Real.cos (k * x) ∧
        B * Ω * Real.exp (Ω * t) * Real.cos (k * x) =
          A * (2 * E₀ ^ 2 - k ^ 2) * Real.exp (Ω * t) * Real.cos (k * x)) := by
    intro A B x t
    have hut : HasDerivAt (fun s => A * Real.exp (Ω * s) * Real.cos (k * x))
        (A * Ω * Real.exp (Ω * t) * Real.cos (k * x)) t := by
      have h := (((((hasDerivAt_id' t).const_mul Ω).exp).const_mul A).mul_const (Real.cos (k * x)))
      convert h using 1; ring
    have hwt : HasDerivAt (fun s => B * Real.exp (Ω * s) * Real.cos (k * x))
        (B * Ω * Real.exp (Ω * t) * Real.cos (k * x)) t := by
      have h := (((((hasDerivAt_id' t).const_mul Ω).exp).const_mul B).mul_const (Real.cos (k * x)))
      convert h using 1; ring
    have hux : ∀ y, HasDerivAt (fun z => A * Real.exp (Ω * t) * Real.cos (k * z))
        (-(A * Real.exp (Ω * t) * k * Real.sin (k * y))) y := fun y => by
      have h := (hasDerivAt_comp_fn ((hasDerivAt_id' y).const_mul k)
        (Real.hasDerivAt_cos (k * y))).const_mul (A * Real.exp (Ω * t))
      convert h using 1; ring
    have huxx : HasDerivAt (fun y => -(A * Real.exp (Ω * t) * k * Real.sin (k * y)))
        (-(A * k ^ 2 * Real.exp (Ω * t) * Real.cos (k * x))) x := by
      have h := ((hasDerivAt_comp_fn ((hasDerivAt_id' x).const_mul k)
        (Real.hasDerivAt_sin (k * x))).const_mul (A * Real.exp (Ω * t) * k)).fun_neg
      convert h using 1; ring
    have hwx : ∀ y, HasDerivAt (fun z => B * Real.exp (Ω * t) * Real.cos (k * z))
        (-(B * Real.exp (Ω * t) * k * Real.sin (k * y))) y := fun y => by
      have h := (hasDerivAt_comp_fn ((hasDerivAt_id' y).const_mul k)
        (Real.hasDerivAt_cos (k * y))).const_mul (B * Real.exp (Ω * t))
      convert h using 1; ring
    have hwxx : HasDerivAt (fun y => -(B * Real.exp (Ω * t) * k * Real.sin (k * y)))
        (-(B * k ^ 2 * Real.exp (Ω * t) * Real.cos (k * x))) x := by
      have h := ((hasDerivAt_comp_fn ((hasDerivAt_id' x).const_mul k)
        (Real.hasDerivAt_sin (k * x))).const_mul (B * Real.exp (Ω * t) * k)).fun_neg
      convert h using 1; ring
    constructor
    · rintro ⟨u_t, w_t, u_xx, w_xx, u_x_fn, w_x_fn, hu_t, hw_t, hu_x, hu_xx, hw_x, hw_xx, h1, h2⟩
      have heq_ut : u_t = A * Ω * Real.exp (Ω * t) * Real.cos (k * x) := hu_t.unique hut
      have heq_wt : w_t = B * Ω * Real.exp (Ω * t) * Real.cos (k * x) := hw_t.unique hwt
      have heq_ux_fn : u_x_fn = fun y => -(A * Real.exp (Ω * t) * k * Real.sin (k * y)) :=
        funext fun y => (hu_x y).unique (hux y)
      have heq_wx_fn : w_x_fn = fun y => -(B * Real.exp (Ω * t) * k * Real.sin (k * y)) :=
        funext fun y => (hw_x y).unique (hwx y)
      rw [heq_ux_fn] at hu_xx
      rw [heq_wx_fn] at hw_xx
      have heq_uxx : u_xx = -(A * k ^ 2 * Real.exp (Ω * t) * Real.cos (k * x)) :=
        hu_xx.unique huxx
      have heq_wxx : w_xx = -(B * k ^ 2 * Real.exp (Ω * t) * Real.cos (k * x)) :=
        hw_xx.unique hwxx
      constructor <;> linarith
    · rintro ⟨h1, h2⟩
      refine ⟨_, _, _, _, _, _, hut, hwt, hux, huxx, hwx, hwxx, ?_, ?_⟩ <;> linarith
  constructor
  · rintro ⟨A, B, hAB, hall⟩
    have h00 := (hmode A B 0 0).mp (hall 0 0)
    simp only [mul_zero, Real.exp_zero, Real.cos_zero, mul_one] at h00
    rcases h00 with ⟨h1, h2⟩
    rcases hAB with hA | hB
    · have hmul : A * (Ω ^ 2 - k ^ 2 * (2 * E₀ ^ 2 - k ^ 2)) = 0 := by
        linear_combination Ω * h1 + k ^ 2 * h2
      have := (mul_eq_zero.mp hmul).resolve_left hA
      linarith
    · have hmul : B * (Ω ^ 2 - k ^ 2 * (2 * E₀ ^ 2 - k ^ 2)) = 0 := by
        linear_combination (2 * E₀ ^ 2 - k ^ 2) * h1 + Ω * h2
      have := (mul_eq_zero.mp hmul).resolve_left hB
      linarith
  · intro hdisp
    by_cases hk : k = 0
    · -- At k = 0, Ω = 0; take A = 0, B = 1
      have hΩ : Ω = 0 := by
        rw [hk] at hdisp
        nlinarith
      refine ⟨0, 1, Or.inr one_ne_zero, fun x t => (hmode 0 1 x t).mpr ?_⟩
      simp [hk, hΩ]
    · -- For k ≠ 0, take A = k^2 ≠ 0, B = Ω
      refine ⟨k ^ 2, Ω, Or.inl (pow_ne_zero 2 hk), fun x t => (hmode (k ^ 2) Ω x t).mpr ?_⟩
      constructor
      · ring
      · rw [show Ω * Ω = Ω ^ 2 by ring, hdisp]

/-- **Modulational Instability Band Criterion (1972, §1):**
For a uniform Langmuir wave of amplitude `E₀ > 0`, a perturbation at wavenumber `k` is
exponentially unstable (`∃ Ω > 0, Ω^2 = k^2 (2 E₀^2 - k^2)`) **if and only if**
`0 < |k| ∧ |k| < √2 * E₀`. -/
theorem modulational_instability_band_iff {E₀ : ℝ} (hE₀ : 0 < E₀) (k : ℝ) :
    (∃ Ω : ℝ, 0 < Ω ∧ Ω ^ 2 = k ^ 2 * (2 * E₀ ^ 2 - k ^ 2)) ↔
      0 < |k| ∧ |k| < Real.sqrt 2 * E₀ := by
  constructor
  · rintro ⟨Ω, hΩ, hdisp⟩
    have hpos : 0 < k ^ 2 * (2 * E₀ ^ 2 - k ^ 2) := by rw [← hdisp]; positivity
    have hk_ne : k ≠ 0 := by
      intro hk0; rw [hk0] at hpos; norm_num at hpos
    have hk2_pos : 0 < k ^ 2 := sq_pos_of_ne_zero hk_ne
    have hfac : 0 < 2 * E₀ ^ 2 - k ^ 2 := by nlinarith
    refine ⟨abs_pos.mpr hk_ne, ?_⟩
    have hsq : |k| ^ 2 < (Real.sqrt 2 * E₀) ^ 2 := by
      rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  · rintro ⟨hk_pos, hk_lt⟩
    have hpos : 0 < k ^ 2 * (2 * E₀ ^ 2 - k ^ 2) := by
      have h1 : 0 < k ^ 2 := by rw [← sq_abs]; positivity
      have h2 : k ^ 2 < 2 * E₀ ^ 2 := by
        have hsq : |k| ^ 2 < (Real.sqrt 2 * E₀) ^ 2 :=
          sq_lt_sq' (by linarith [abs_nonneg k, Real.sqrt_nonneg 2]) hk_lt
        rw [sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
        exact hsq
      nlinarith
    exact ⟨Real.sqrt (k ^ 2 * (2 * E₀ ^ 2 - k ^ 2)), Real.sqrt_pos.mpr hpos,
      Real.sq_sqrt hpos.le⟩

/-- **Maximum Modulational Instability Growth Rate (1972, §1):**
For `E₀ > 0`, the squared growth rate `k^2 (2 E₀^2 - k^2)` achieves its global maximum `E₀^4`
**if and only if** `|k| = E₀`, yielding the exact maximum growth rate **`Ω_max = E₀^2`**
at `|k| = E₀`. -/
theorem modulational_instability_max_growth {E₀ : ℝ} (hE₀ : 0 < E₀) :
    (∀ k : ℝ, k ^ 2 * (2 * E₀ ^ 2 - k ^ 2) ≤ E₀ ^ 4) ∧
    (∀ k : ℝ, k ^ 2 * (2 * E₀ ^ 2 - k ^ 2) = E₀ ^ 4 ↔ |k| = E₀) ∧
    (∀ k Ω : ℝ, Ω ^ 2 = k ^ 2 * (2 * E₀ ^ 2 - k ^ 2) → Ω ≤ E₀ ^ 2) ∧
    ((E₀ ^ 2) ^ 2 = E₀ ^ 2 * (2 * E₀ ^ 2 - E₀ ^ 2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k
    have hsq : 0 ≤ (k ^ 2 - E₀ ^ 2) ^ 2 := sq_nonneg _
    linarith
  · intro k
    constructor
    · intro heq
      have hsq : (k ^ 2 - E₀ ^ 2) ^ 2 = 0 := by linarith
      have hk2 : k ^ 2 = E₀ ^ 2 := by nlinarith
      rw [← sq_abs] at hk2
      nlinarith [abs_nonneg k]
    · intro habs
      have hk2 : k ^ 2 = E₀ ^ 2 := by rw [← sq_abs, habs]
      rw [hk2]; ring
  · intro k Ω hdisp
    have hle : Ω ^ 2 ≤ (E₀ ^ 2) ^ 2 := by
      have hsq : 0 ≤ (k ^ 2 - E₀ ^ 2) ^ 2 := sq_nonneg _
      linarith
    nlinarith [sq_nonneg E₀]
  · ring

/-- **Full Coupled Zakharov Modulational Dispersion Quartic & Instability Band (1972, §1):**
In the full coupled 1D Zakharov system with ion-acoustic speed `c_s > 0`, linearizing around
`(ψ, n) = (E₀, 0)` yields the coupled normal-mode algebraic system
`Ω A = k^2 B`, `Ω B = -k^2 A - E₀ C`, `(Ω^2 + c_s^2 k^2) C = -2 k^2 E₀ A`,
which admits a nontrivial solution `(A, B, C) ≠ (0, 0, 0)` iff
`(Ω^2 + k^4)(Ω^2 + c_s^2 k^2) = 2 E₀^2 k^4`.
For `c_s > 0` and `E₀ > 0`, a strictly growing mode (`Ω > 0`) exists **if and only if**
`0 < |k| ∧ |k| < √2 * E₀ / c_s`. -/
theorem zakharov_full_modulational_dispersion (c_s E₀ k Ω : ℝ) :
    (∃ A B C : ℝ, (A ≠ 0 ∨ B ≠ 0 ∨ C ≠ 0) ∧
      Ω * A = k ^ 2 * B ∧
      Ω * B = -k ^ 2 * A - E₀ * C ∧
      (Ω ^ 2 + c_s ^ 2 * k ^ 2) * C = -2 * k ^ 2 * E₀ * A) ↔
    (Ω ^ 2 + k ^ 4) * (Ω ^ 2 + c_s ^ 2 * k ^ 2) = 2 * E₀ ^ 2 * k ^ 4 := by
  constructor
  · rintro ⟨A, B, C, hne, h1, h2, h3⟩
    have hElimA : (Ω ^ 2 + k ^ 4) * A = -k ^ 2 * E₀ * C := by
      linear_combination Ω * h1 + k ^ 2 * h2
    have hA_eq : A * ((Ω ^ 2 + k ^ 4) * (Ω ^ 2 + c_s ^ 2 * k ^ 2) - 2 * E₀ ^ 2 * k ^ 4) = 0 := by
      linear_combination (Ω ^ 2 + c_s ^ 2 * k ^ 2) * hElimA - k ^ 2 * E₀ * h3
    have hC_eq : C * ((Ω ^ 2 + k ^ 4) * (Ω ^ 2 + c_s ^ 2 * k ^ 2) - 2 * E₀ ^ 2 * k ^ 4) = 0 := by
      linear_combination (Ω ^ 2 + k ^ 4) * h3 - 2 * k ^ 2 * E₀ * hElimA
    by_cases hA : A ≠ 0
    · linarith [(mul_eq_zero.mp hA_eq).resolve_left hA]
    · have hA0 : A = 0 := not_ne_iff.mp hA
      by_cases hC : C ≠ 0
      · linarith [(mul_eq_zero.mp hC_eq).resolve_left hC]
      · have hC0 : C = 0 := not_ne_iff.mp hC
        have hB : B ≠ 0 := by
          rcases hne with h | h | h
          · exact absurd hA0 h
          · exact h
          · exact absurd hC0 h
        rw [hA0] at h1
        rw [hA0, hC0] at h2
        have hΩ0 : Ω = 0 := by
          have : Ω * B = 0 := by linarith
          exact (mul_eq_zero.mp this).resolve_right hB
        have hk0 : k = 0 := by
          have : k ^ 2 * B = 0 := by linarith
          have hk2 := (mul_eq_zero.mp this).resolve_right hB
          exact eq_zero_of_pow_eq_zero hk2
        simp [hΩ0, hk0]
  · intro hdisp
    by_cases hk : k = 0
    · have hΩ : Ω = 0 := by
        rw [hk] at hdisp
        have hΩ4 : Ω ^ 4 = 0 := by linarith
        exact eq_zero_of_pow_eq_zero hΩ4
      exact ⟨0, 1, 0, Or.inr (Or.inl one_ne_zero), by simp [hk, hΩ], by simp [hk, hΩ],
        by simp [hk, hΩ]⟩
    · by_cases hden : Ω ^ 2 + c_s ^ 2 * k ^ 2 = 0
      · -- Only possible if Ω = 0 and c_s = 0 (since k ≠ 0); then hdisp gives E₀ = 0
        have hΩ : Ω = 0 := by nlinarith [sq_nonneg Ω, sq_nonneg (c_s * k)]
        have hcs : c_s = 0 := by
          have : (c_s * k) ^ 2 = 0 := by nlinarith [sq_nonneg Ω]
          exact (mul_eq_zero.mp (eq_zero_of_pow_eq_zero this)).resolve_right hk
        have hE0 : E₀ = 0 := by
          rw [hden, mul_zero] at hdisp
          have h1 : E₀ ^ 2 * k ^ 4 = 0 := by linarith
          have h2 := (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 4 hk)
          exact eq_zero_of_pow_eq_zero h2
        exact ⟨0, 0, 1, Or.inr (Or.inr one_ne_zero), by simp [hΩ], by simp [hΩ, hE0],
          by simp [hΩ, hcs]⟩
      · -- Generic case: A = k^2 (Ω^2 + c_s^2 k^2) ≠ 0
        let A := k ^ 2 * (Ω ^ 2 + c_s ^ 2 * k ^ 2)
        let B := Ω * (Ω ^ 2 + c_s ^ 2 * k ^ 2)
        let C := -2 * k ^ 4 * E₀
        refine ⟨A, B, C, Or.inl (mul_ne_zero (pow_ne_zero 2 hk) hden), ?_, ?_, ?_⟩
        · dsimp only [A, B]; ring
        · dsimp only [A, B, C]; linarith
        · dsimp only [A, C]; ring

/-- **Full Zakharov Modulational Instability Band (`0 < |k| < √2 E₀ / c_s`, 1972, §1):**
For `c_s > 0` and `E₀ > 0`, the full Zakharov dispersion quartic
`(Ω^2 + k^4)(Ω^2 + c_s^2 k^2) = 2 E₀^2 k^4` has a strictly positive growth rate `Ω > 0`
**if and only if** `0 < |k| ∧ |k| < √2 * E₀ / c_s`. -/
theorem zakharov_full_modulational_band_iff {c_s E₀ : ℝ} (hcs : 0 < c_s) (hE₀ : 0 < E₀) (k : ℝ) :
    (∃ Ω : ℝ, 0 < Ω ∧ (Ω ^ 2 + k ^ 4) * (Ω ^ 2 + c_s ^ 2 * k ^ 2) = 2 * E₀ ^ 2 * k ^ 4) ↔
      0 < |k| ∧ |k| < Real.sqrt 2 * E₀ / c_s := by
  constructor
  · rintro ⟨Ω, hΩ, hdisp⟩
    have hk_ne : k ≠ 0 := by
      intro hk0
      rw [hk0] at hdisp
      have hΩ4 : Ω ^ 4 = 0 := by linarith
      exact hΩ.ne' (eq_zero_of_pow_eq_zero hΩ4)
    have hΩ2 : 0 < Ω ^ 2 := sq_pos_of_pos hΩ
    have hk4 : 0 < k ^ 4 := by positivity
    have hlt : c_s ^ 2 * k ^ 6 < 2 * E₀ ^ 2 * k ^ 4 := by
      have h1 : k ^ 4 * (c_s ^ 2 * k ^ 2) < (Ω ^ 2 + k ^ 4) * (Ω ^ 2 + c_s ^ 2 * k ^ 2) := by
        nlinarith [sq_nonneg (c_s * k), sq_nonneg (k ^ 2)]
      linarith
    have hk2 : c_s ^ 2 * k ^ 2 < 2 * E₀ ^ 2 := by nlinarith
    refine ⟨abs_pos.mpr hk_ne, ?_⟩
    rw [lt_div_iff₀ hcs]
    have hsq : (|k| * c_s) ^ 2 < (Real.sqrt 2 * E₀) ^ 2 := by
      rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  · rintro ⟨hk_pos, hk_lt⟩
    rw [lt_div_iff₀ hcs] at hk_lt
    have hk2 : c_s ^ 2 * k ^ 2 < 2 * E₀ ^ 2 := by
      have hsq : (|k| * c_s) ^ 2 < (Real.sqrt 2 * E₀) ^ 2 :=
        sq_lt_sq' (by nlinarith [abs_nonneg k, Real.sqrt_nonneg 2]) hk_lt
      rw [mul_pow, sq_abs, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at hsq
      linarith
    have hk4 : 0 < k ^ 4 := by
      have hk_ne : k ≠ 0 := abs_pos.mp hk_pos
      positivity
    -- Solve quadratic in s = Ω^2: s^2 + b s + q = 0 with b = k^4 + c_s^2 k^2 > 0, q < 0
    let b : ℝ := k ^ 4 + c_s ^ 2 * k ^ 2
    let q : ℝ := c_s ^ 2 * k ^ 6 - 2 * E₀ ^ 2 * k ^ 4
    have hq_neg : q < 0 := by dsimp only [q]; nlinarith
    have hdisc_pos : 0 < b ^ 2 - 4 * q := by nlinarith [sq_nonneg b]
    let s : ℝ := (-b + Real.sqrt (b ^ 2 - 4 * q)) / 2
    have hs_pos : 0 < s := by
      have hb_lt : |b| < Real.sqrt (b ^ 2 - 4 * q) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg b) (by linarith)
      have hb_le : b ≤ |b| := le_abs_self b
      dsimp only [s]; linarith
    refine ⟨Real.sqrt s, Real.sqrt_pos.mpr hs_pos, ?_⟩
    rw [Real.sq_sqrt hs_pos.le]
    have hquad : s ^ 2 + b * s + q = 0 := by
      dsimp only [s]
      have hsq : (Real.sqrt (b ^ 2 - 4 * q)) ^ 2 = b ^ 2 - 4 * q :=
        Real.sq_sqrt hdisc_pos.le
      nlinarith
    dsimp only [b, q] at hquad
    linarith

end SovietLean.Zakharov1972
