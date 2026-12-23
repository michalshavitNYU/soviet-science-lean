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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Zakharov & Shabat (1971), *Exact Theory of Two-Dimensional Self-Focusing and
One-Dimensional Self-Modulation of Waves in Nonlinear Media*

Entry: `entries/turbulence/1971-zakharov-shabat-lax-pair/`.

This module formalizes the core mathematical discoveries of V. E. Zakharov and A. B. Shabat,
*Точная теория двумерной самофокусировки и одномерной автомодуляции волн в нелинейных средах*
(*Zhurnal Eksperimental'noi i Teoreticheskoi Fiziki* **61** (1971), no. 1, 118–134; English
translation: *Soviet Physics JETP* **34** (1972), no. 1, 62–69), which discovered the
**$2 \times 2$ Zakharov–Shabat Lax pair / zero-curvature representation** and the **Inverse
Scattering Transform (IST)** for the canonical 1D focusing cubic Nonlinear Schrödinger (NLS)
equation
`i ψ_t + ψ_xx + 2 ‖ψ‖^2 ψ = 0`:

1. **Exact $2 \times 2$ Zakharov–Shabat Zero-Curvature / AKNS Representation (1971, §1)**:
   For `zsU lam ψ = !![-i λ, ψ; -ψ̄, i λ]` and
   `zsV lam ψ ψ_x = !![-2 i λ^2 + i |ψ|^2, 2 λ ψ + i ψ_x; -2 λ ψ̄ + i ψ̄_x, 2 i λ^2 - i |ψ|^2]`,
   the curvature matrix satisfies the exact identity
   `∂_t U - ∂_x V + [U, V] = !![0, -i R; -i R̄, 0]`,
   where `R = i ψ_t + ψ_xx + 2 |ψ|^2 ψ` is the focusing cubic NLS residual. Hence zero curvature
   holds for all `λ ∈ ℂ` (indeed, for any single `λ ∈ ℂ`) **if and only if** `ψ` solves the
   focusing cubic NLS (`zs_zero_curvature_exact`, `zs_zero_curvature_iff_nls`,
   `zs_zero_curvature_hasDerivAt_iff_nls`). We also establish the companion zero-curvature pair
   for the **defocusing cubic NLS** `i ψ_t + ψ_xx - 2 |ψ|^2 ψ = 0` (`zs_defocusing_zero_curvature_iff`).

2. **Symmetries of the Spectral Problem, Self-Adjointness Dichotomy & Isospectrality (1971, §§1–2)**:
   - Both `zsU` and `zsV` are traceless (`sl(2, ℂ)`), so the Wronskian `W(v, w) = v₀ w₁ - v₁ w₀`
     of any two solutions of `v_x = zsU lam ψ *ᵥ v` is strictly independent of `x`
     (`zs_wronskian_conserved`).
   - Involution symmetry: `(v₀, v₁) ↦ (-v̄₁, v̄₀)` maps solutions at `λ` to solutions at `λ̄` for
     both the `x`- and `t`-systems (`zs_eigenfunction_symmetry`, `zs_eigenfunction_symmetry_t`),
     pairing discrete eigenvalues in conjugate pairs `(λ, λ̄)`.
   - Self-adjointness dichotomy: in the **defocusing** spectral problem,
     `∂_x (‖v₀‖^2 - ‖v₁‖^2) = 2 Im(λ) (‖v₀‖^2 + ‖v₁‖^2)`, forbidding any non-real `L^2`
     eigenvalues (`zs_defocusing_no_nonreal_eigenvalues`). In the **focusing** problem,
     `∂_x (‖v₀‖^2 + ‖v₁‖^2) = 2 Im(λ) (‖v₀‖^2 - ‖v₁‖^2)`, permitting complex discrete eigenvalues
     with exact spinor equipartition `∫ ‖v₀‖^2 = ∫ ‖v₁‖^2` (`zs_focusing_bound_state_equipartition`).
   - **Isospectrality**: along any NLS solution, any nontrivial joint eigenfunction of
     `v_x = zsU (λ(t)) ψ *ᵥ v` and `v_t = zsV (λ(t)) ψ ψ_x *ᵥ v` forces `λ'(t) = 0`
     (`zs_isospectral_eigenvalue`).

3. **Zakharov–Shabat Riccati Recursion & Infinite Hierarchy of Conservation Laws (1971, §2)**:
   - Setting `Γ = v₁ / v₀` yields the exact Riccati ODE `Γ_x = 2 i λ Γ - ψ̄ - ψ Γ^2`
     (`zs_riccati_ode`) and the exact generating conservation law
     `∂_t (ψ Γ) = ∂_x (i |ψ|^2 + (2 λ ψ + i ψ_x) Γ)` (`zs_riccati_conservation_law`).
   - Defining the recursive coefficients `c₀ = ψ̄`, `c_{n+1} = c_n' + ψ ∑_{j+k=n-1} c_j c_k`
     (`zsRiccatiCoeff`) generates the infinite sequence of conserved densities `I_n = ψ c_n`.
   - We prove exact local continuity equations `∂_t ρ_k = ∂_x J_k` via genuine `HasDerivAt`
     certificates for the first **four** conservation laws — **mass** (`ρ₁ = ‖ψ‖^2`),
     **momentum** (`ρ₂ = Im(ψ̄ ψ_x)`), **Hamiltonian energy** (`ρ₃ = ‖ψ_x‖^2 - ‖ψ‖^4`), and the
     **fourth higher-order integrable invariant**
     (`ρ₄ = Im(ψ̄_x ψ_xx) - 3 ‖ψ‖^2 Im(ψ̄ ψ_x)`) — together with global conservation
     `d/dt ∫ ρ_k dx = 0` under spatial decay.

4. **Exact 1-Soliton, Explicit $L^2$ Bound-State Eigenfunction & Trace Formulas (1971, §3)**:
   For any `η > 0` and `ξ, x₀, φ₀ ∈ ℝ`, the moving 1-soliton
   `ψ(x, t) = 2 η sech(2 η (x - x₀ + 4 ξ t)) exp(i (-2 ξ x + 4 (η^2 - ξ^2) t + φ₀))`
   solves the focusing cubic NLS everywhere in `ℝ^2` (`zsSoliton_solves_nls`), admits an explicit
   $L^2$-normalizable joint bound-state eigenfunction of both `v_x = zsU (ξ + i η) ψ *ᵥ v` and
   `v_t = zsV (ξ + i η) ψ ψ_x *ᵥ v` with exact $L^2$ norm `∫ (‖v₀‖^2 + ‖v₁‖^2) dx = π / η`
   (normalized `1 / η`) and component equipartition `∫ ‖v₀‖^2 = ∫ ‖v₁‖^2 = π / (2 η)`
   (`zs_1soliton_bound_state`), and has exact conserved charges
   `I₁ = 4 η`, `I₂ = -8 ξ η`, `I₃ = 16 ξ^2 η - (16/3) η^3`, `I₄ = 32 ξ η (η^2 - ξ^2)`,
   matching Zakharov–Shabat's spectral trace formulas
   `I_n = (-1)^(n-1) (2^(n+1) / n) Im((ξ + i η)^n)` (`zsSoliton_mass_energy`,
   `zsSoliton_trace_formulas`).
-/

@[expose] public section

noncomputable section

open Real Set Filter MeasureTheory BigOperators Matrix
open scoped Topology

namespace SovietLean.ZakharovShabat1971

/-! ## Section 0: Calculus, Hyperbolic, Complex & Improper Integral Helpers -/

/-- Hyperbolic secant `sech z = (cosh z)⁻¹`. -/
def sech (z : ℝ) : ℝ := (Real.cosh z)⁻¹

private lemma hasDerivAt_comp_fn {f g : ℝ → ℝ} {f' g' x : ℝ}
    (hg : HasDerivAt g g' x) (hf : HasDerivAt f f' (g x)) :
    HasDerivAt (fun w => f (g w)) (f' * g') x :=
  hf.comp x hg

private lemma cosh_ne_zero (z : ℝ) : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'

lemma sech_pos (z : ℝ) : 0 < sech z := inv_pos.mpr (Real.cosh_pos z)

lemma sech_zero : sech 0 = 1 := by simp [sech]

lemma sech_neg (z : ℝ) : sech (-z) = sech z := by simp [sech, Real.cosh_neg]

lemma sech_sq_add_tanh_sq (z : ℝ) : (sech z) ^ 2 + (Real.tanh z) ^ 2 = 1 := by
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh]
  have hc : Real.cosh z ≠ 0 := cosh_ne_zero z
  have hcs := Real.cosh_sq_sub_sinh_sq z
  field_simp [hc]
  linarith

lemma exp_mul_sech (z : ℝ) : Real.exp z * sech z = 1 + Real.tanh z := by
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hc : (Real.exp z + Real.exp (-z)) / 2 ≠ 0 := by
    rw [← Real.cosh_eq]; exact cosh_ne_zero z
  field_simp [hc]
  ring

lemma exp_neg_mul_sech (z : ℝ) : Real.exp (-z) * sech z = 1 - Real.tanh z := by
  unfold sech
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hc : (Real.exp z + Real.exp (-z)) / 2 ≠ 0 := by
    rw [← Real.cosh_eq]; exact cosh_ne_zero z
  field_simp [hc]
  ring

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

lemma hasDerivAt_neg_sech_mul_tanh (z : ℝ) :
    HasDerivAt (fun w => -(sech w * Real.tanh w)) (sech z * (1 - 2 * (sech z) ^ 2)) z := by
  have h := ((hasDerivAt_sech z).fun_mul (hasDerivAt_tanh z)).fun_neg
  convert h using 1
  have ht2 : (Real.tanh z) ^ 2 = 1 - (sech z) ^ 2 := by linarith [sech_sq_add_tanh_sq z]
  calc
    sech z * (1 - 2 * (sech z) ^ 2)
      = sech z * (1 - (sech z) ^ 2) - (sech z) ^ 3 := by ring
    _ = sech z * (Real.tanh z) ^ 2 - (sech z) ^ 3 := by rw [ht2]
    _ = -(-(sech z * Real.tanh z) * Real.tanh z + sech z * (sech z) ^ 2) := by ring

private lemma hasDerivAt_ofReal_comp {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun w : ℝ => (f w : ℂ)) (f' : ℂ) x := by
  have h := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x hf
  simpa [Function.comp_def] using h

private lemma hasDerivAt_cexp_I_mul_ofReal {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun w : ℝ => Complex.exp (Complex.I * (φ w : ℂ)))
      (Complex.I * (φ' : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))) x := by
  have h1 : HasDerivAt (fun w : ℝ => Complex.I * (φ w : ℂ)) (Complex.I * (φ' : ℂ)) x :=
    (hasDerivAt_ofReal_comp hφ).const_mul Complex.I
  convert h1.cexp using 1
  ring

private lemma hasDerivAt_cexp_neg_I_mul_ofReal {φ : ℝ → ℝ} {φ' x : ℝ} (hφ : HasDerivAt φ φ' x) :
    HasDerivAt (fun w : ℝ => Complex.exp (-(Complex.I * (φ w : ℂ))))
      (-(Complex.I * (φ' : ℂ)) * Complex.exp (-(Complex.I * (φ x : ℂ)))) x := by
  have h1 : HasDerivAt (fun w : ℝ => -(Complex.I * (φ w : ℂ))) (-(Complex.I * (φ' : ℂ))) x :=
    ((hasDerivAt_ofReal_comp hφ).const_mul Complex.I).fun_neg
  convert h1.cexp using 1
  ring

lemma hasDerivAt_re_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_im_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

lemma hasDerivAt_star_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => star (f s)) (star f') t := by
  have h := Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf
  simpa [Function.comp_def, Complex.star_def] using h

lemma mul_star_self_eq_normSq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

lemma star_mul_self_eq_normSq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_star_self_eq_normSq]

lemma hasDerivAt_normSq_complex {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s : ℝ => ‖f s‖ ^ 2) (2 * (star (f t) * f').re) t := by
  have hre := hasDerivAt_re_complex hf
  have him := hasDerivAt_im_complex hf
  have hsq : HasDerivAt (fun s : ℝ => (f s).re ^ 2 + (f s).im ^ 2)
      (2 * (f t).re * f'.re + 2 * (f t).im * f'.im) t := by
    convert (hre.fun_pow 2).fun_add (him.fun_pow 2) using 1; ring
  have heq : (fun s : ℝ => ‖f s‖ ^ 2) = (fun s : ℝ => (f s).re ^ 2 + (f s).im ^ 2) := by
    funext s; rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]
  convert hsq using 1
  simp [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring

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
    rw [div_one] at h; exact h
  refine hq.congr fun x => ?_
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
  have h2 : Real.exp (-(2 * x)) = Real.exp (-x) / Real.exp x := by
    rw [← Real.exp_sub]; congr 1; ring
  rw [h2]; field_simp [hexp]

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

private lemma integral_sech_scaled {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ x : ℝ, sech (a * (x - c)) = Real.pi / a := by
  have hshift : (∫ x : ℝ, sech (a * (x - c))) = ∫ y : ℝ, sech (a * y) := by
    simpa using MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ => sech (a * y)) c
  rw [hshift]
  let F : ℝ → ℝ := fun y => (2 / a) * Real.arctan (Real.exp (a * y))
  have hF : ∀ y, HasDerivAt F (sech (a * y)) y := by
    intro y
    have h1 : HasDerivAt (fun w => Real.exp (a * w)) (Real.exp (a * y) * a) y := by
      have h := ((hasDerivAt_id' y).const_mul a).exp
      convert h using 1; ring
    have h2 : HasDerivAt (fun w => Real.arctan (Real.exp (a * w)))
        ((1 / (1 + (Real.exp (a * y)) ^ 2)) * (Real.exp (a * y) * a)) y :=
      hasDerivAt_comp_fn h1 (Real.hasDerivAt_arctan (Real.exp (a * y)))
    have h3 := h2.const_mul (2 / a)
    convert h3 using 1
    unfold sech
    rw [Real.cosh_eq]
    have ha0 : a ≠ 0 := ha.ne'
    have hexp : Real.exp (a * y) ≠ 0 := Real.exp_ne_zero _
    have hden : 1 + (Real.exp (a * y)) ^ 2 ≠ 0 := by positivity
    have hsum : Real.exp (a * y) + Real.exp (-(a * y)) ≠ 0 := by positivity
    have hneg : Real.exp (-(a * y)) = (Real.exp (a * y))⁻¹ := Real.exp_neg (a * y)
    rw [hneg]
    field_simp [ha0, hexp, hden, hsum]
    ring
  have hTop : Tendsto F atTop (𝓝 (Real.pi / a)) := by
    have h1 : Tendsto (fun y => Real.exp (a * y)) atTop atTop :=
      Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
    have h2 : Tendsto (fun y => Real.arctan (Real.exp (a * y))) atTop (𝓝 (Real.pi / 2)) :=
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1
    have h3 := h2.const_mul (2 / a)
    have hval : (2 / a) * (Real.pi / 2) = Real.pi / a := by field_simp [ha.ne']
    simpa [F, hval] using h3
  have hBot : Tendsto F atBot (𝓝 0) := by
    have h1 : Tendsto (fun y => Real.exp (a * y)) atBot (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot ha)
    have h2 : Tendsto (fun y => Real.arctan (Real.exp (a * y))) atBot (𝓝 0) := by
      have hc := (Real.continuous_arctan.tendsto 0).comp h1
      simpa [Function.comp_def, Real.arctan_zero] using hc
    simpa [F] using h2.const_mul (2 / a)
  have hint : Integrable (fun y => sech (a * y)) :=
    integrable_of_even_nonneg_hasDerivAt hF
      (fun y => (sech_pos _).le)
      (fun y => by rw [mul_neg, sech_neg])
      hTop
  have hFTC := integral_of_hasDerivAt_of_tendsto hF hint hBot hTop
  linarith

private lemma integral_sech_sq_scaled {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ x : ℝ, (sech (a * (x - c))) ^ 2 = 2 / a := by
  have hshift : (∫ x : ℝ, (sech (a * (x - c))) ^ 2) = ∫ y : ℝ, (sech (a * y)) ^ 2 := by
    simpa using MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ => (sech (a * y)) ^ 2) c
  rw [hshift]
  let F : ℝ → ℝ := fun y => Real.tanh (a * y) / a
  have hF : ∀ y, HasDerivAt F ((sech (a * y)) ^ 2) y := by
    intro y
    have h := (hasDerivAt_comp_fn ((hasDerivAt_id' y).const_mul a)
      (hasDerivAt_tanh (a * y))).div_const a
    convert h using 1
    have ha0 : a ≠ 0 := ha.ne'
    field_simp [ha0]
  have hTop : Tendsto F atTop (𝓝 (1 / a)) := by
    simpa [F] using (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop ha)).div_const a
  have hBot : Tendsto F atBot (𝓝 (-(1 / a))) := by
    have h := (tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot ha)).div_const a
    simpa [F, neg_div] using h
  have hint : Integrable (fun y => (sech (a * y)) ^ 2) :=
    integrable_of_even_nonneg_hasDerivAt hF
      (fun y => sq_nonneg _)
      (fun y => by rw [mul_neg, sech_neg])
      hTop
  have hFTC := integral_of_hasDerivAt_of_tendsto hF hint hBot hTop
  rw [hFTC]; ring

private lemma integral_sech_pow_four_scaled {a : ℝ} (ha : 0 < a) (c : ℝ) :
    ∫ x : ℝ, (sech (a * (x - c))) ^ 4 = 4 / (3 * a) := by
  have hshift : (∫ x : ℝ, (sech (a * (x - c))) ^ 4) = ∫ y : ℝ, (sech (a * y)) ^ 4 := by
    simpa using MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
      (fun y : ℝ => (sech (a * y)) ^ 4) c
  rw [hshift]
  let F : ℝ → ℝ := fun y => (Real.tanh (a * y) - (Real.tanh (a * y)) ^ 3 / 3) / a
  have hF : ∀ y, HasDerivAt F ((sech (a * y)) ^ 4) y := by
    intro y
    have hlin : HasDerivAt (fun w : ℝ => a * w) a y := by
      simpa using (hasDerivAt_id' y).const_mul a
    have ht : HasDerivAt (fun w => Real.tanh (a * w)) ((sech (a * y)) ^ 2 * a) y :=
      hasDerivAt_comp_fn hlin (hasDerivAt_tanh (a * y))
    have ht3 : HasDerivAt (fun w => (Real.tanh (a * w)) ^ 3 / 3)
        ((Real.tanh (a * y)) ^ 2 * ((sech (a * y)) ^ 2 * a)) y := by
      have h := (ht.fun_pow 3).div_const (3 : ℝ)
      convert h using 1; ring
    have h := (ht.fun_sub ht3).div_const a
    convert h using 1
    have ha0 : a ≠ 0 := ha.ne'
    have hst : (Real.tanh (a * y)) ^ 2 = 1 - (sech (a * y)) ^ 2 := by
      linarith [sech_sq_add_tanh_sq (a * y)]
    rw [hst]
    field_simp [ha0]
    ring
  have hTop : Tendsto F atTop (𝓝 (2 / (3 * a))) := by
    have ht : Tendsto (fun y => Real.tanh (a * y)) atTop (𝓝 1) :=
      tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop ha)
    have hsub : Tendsto F atTop (𝓝 ((1 - (1 : ℝ) ^ 3 / 3) / a)) :=
      (ht.sub ((ht.pow 3).div_const (3 : ℝ))).div_const a
    have hval : (1 - (1 : ℝ) ^ 3 / 3) / a = 2 / (3 * a) := by field_simp [ha.ne']; ring
    rwa [hval] at hsub
  have hBot : Tendsto F atBot (𝓝 (-(2 / (3 * a)))) := by
    have ht : Tendsto (fun y => Real.tanh (a * y)) atBot (𝓝 (-1)) :=
      tendsto_tanh_atBot.comp (tendsto_id.const_mul_atBot ha)
    have hsub : Tendsto F atBot (𝓝 ((-1 - (-1 : ℝ) ^ 3 / 3) / a)) :=
      (ht.sub ((ht.pow 3).div_const (3 : ℝ))).div_const a
    have hval : (-1 - (-1 : ℝ) ^ 3 / 3) / a = -(2 / (3 * a)) := by field_simp [ha.ne']; ring
    rwa [hval] at hsub
  have hint : Integrable (fun y => (sech (a * y)) ^ 4) :=
    integrable_of_even_nonneg_hasDerivAt hF
      (fun y => by positivity)
      (fun y => by rw [mul_neg, sech_neg])
      hTop
  have hFTC := integral_of_hasDerivAt_of_tendsto hF hint hBot hTop
  rw [hFTC]; ring

private lemma integrable_sech_sq_scaled {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun x : ℝ => (sech (a * (x - c))) ^ 2) := by
  have hint0 : Integrable (fun y : ℝ => (sech (a * y)) ^ 2) := by
    let F : ℝ → ℝ := fun y => Real.tanh (a * y) / a
    have hF : ∀ y, HasDerivAt F ((sech (a * y)) ^ 2) y := by
      intro y
      have h := (hasDerivAt_comp_fn ((hasDerivAt_id' y).const_mul a)
        (hasDerivAt_tanh (a * y))).div_const a
      convert h using 1; field_simp [ha.ne']
    have hTop : Tendsto F atTop (𝓝 (1 / a)) := by
      simpa [F] using (tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop ha)).div_const a
    exact integrable_of_even_nonneg_hasDerivAt hF
      (fun _ => sq_nonneg _) (fun y => by rw [mul_neg, sech_neg]) hTop
  simpa using hint0.comp_sub_right c

private lemma integrable_sech_pow_four_scaled {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (fun x : ℝ => (sech (a * (x - c))) ^ 4) := by
  have hint0 : Integrable (fun y : ℝ => (sech (a * y)) ^ 4) := by
    let F : ℝ → ℝ := fun y => (Real.tanh (a * y) - (Real.tanh (a * y)) ^ 3 / 3) / a
    have hF : ∀ y, HasDerivAt F ((sech (a * y)) ^ 4) y := by
      intro y
      have hlin : HasDerivAt (fun w : ℝ => a * w) a y := by
        simpa using (hasDerivAt_id' y).const_mul a
      have ht : HasDerivAt (fun w => Real.tanh (a * w)) ((sech (a * y)) ^ 2 * a) y :=
        hasDerivAt_comp_fn hlin (hasDerivAt_tanh (a * y))
      have ht3 : HasDerivAt (fun w => (Real.tanh (a * w)) ^ 3 / 3)
          ((Real.tanh (a * y)) ^ 2 * ((sech (a * y)) ^ 2 * a)) y := by
        convert (ht.fun_pow 3).div_const (3 : ℝ) using 1; ring
      have h := (ht.fun_sub ht3).div_const a
      convert h using 1
      have hst : (Real.tanh (a * y)) ^ 2 = 1 - (sech (a * y)) ^ 2 := by
        linarith [sech_sq_add_tanh_sq (a * y)]
      rw [hst]; field_simp [ha.ne']; ring
    have hTop : Tendsto F atTop (𝓝 (2 / (3 * a))) := by
      have ht : Tendsto (fun y => Real.tanh (a * y)) atTop (𝓝 1) :=
        tendsto_tanh_atTop.comp (tendsto_id.const_mul_atTop ha)
      have hsub : Tendsto F atTop (𝓝 ((1 - (1 : ℝ) ^ 3 / 3) / a)) :=
        (ht.sub ((ht.pow 3).div_const (3 : ℝ))).div_const a
      have hval : (1 - (1 : ℝ) ^ 3 / 3) / a = 2 / (3 * a) := by field_simp [ha.ne']; ring
      rwa [hval] at hsub
    exact integrable_of_even_nonneg_hasDerivAt hF
      (fun _ => by positivity) (fun y => by rw [mul_neg, sech_neg]) hTop
  simpa using hint0.comp_sub_right c

/-! ## Section 1: Exact 2 × 2 Zakharov–Shabat Zero-Curvature Representation (1971, §1) -/

/-- Focusing cubic NLS residual `i ψ_t + ψ_xx + 2 |ψ|^2 ψ` (written algebraically with
`|ψ|^2 = ψ * star ψ`). -/
def nlsResidual (ψ ψ_t ψ_xx : ℂ) : ℂ :=
  Complex.I * ψ_t + ψ_xx + 2 * (ψ * star ψ) * ψ

/-- Defocusing cubic NLS residual `i ψ_t + ψ_xx - 2 |ψ|^2 ψ`. -/
def defocusingNlsResidual (ψ ψ_t ψ_xx : ℂ) : ℂ :=
  Complex.I * ψ_t + ψ_xx - 2 * (ψ * star ψ) * ψ

/-- Zakharov–Shabat spatial spectral matrix `U(λ, ψ)` for the focusing cubic NLS (1971, §1):
`U = !![-i λ, ψ; -ψ̄, i λ]`. -/
def zsU (lam ψ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * lam, ψ; -star ψ, Complex.I * lam]

/-- Zakharov–Shabat temporal evolution matrix `V(λ, ψ, ψ_x)` for the focusing cubic NLS (1971, §1):
`V = !![-2 i λ^2 + i |ψ|^2, 2 λ ψ + i ψ_x; -2 λ ψ̄ + i ψ̄_x, 2 i λ^2 - i |ψ|^2]`. -/
def zsV (lam ψ ψ_x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * Complex.I * lam ^ 2 + Complex.I * ψ * star ψ, 2 * lam * ψ + Complex.I * ψ_x;
     -2 * lam * star ψ + Complex.I * star ψ_x, 2 * Complex.I * lam ^ 2 - Complex.I * ψ * star ψ]

/-- Time derivative `∂_t U(λ, ψ)` of the Zakharov–Shabat spatial matrix. -/
def zsUt (ψ_t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ψ_t; -star ψ_t, 0]

/-- Spatial derivative `∂_x V(λ, ψ, ψ_x)` of the Zakharov–Shabat temporal matrix. -/
def zsVx (lam ψ ψ_x ψ_xx : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * (ψ_x * star ψ + ψ * star ψ_x), 2 * lam * ψ_x + Complex.I * ψ_xx;
     -2 * lam * star ψ_x + Complex.I * star ψ_xx, -Complex.I * (ψ_x * star ψ + ψ * star ψ_x)]

/-- **Zakharov–Shabat (1971, §1) Exact Zero-Curvature Identity:**
For every spectral parameter `λ ∈ ℂ` and arbitrary complex jets `(ψ, ψ_t, ψ_x, ψ_xx)`,
`∂_t U - ∂_x V + [U, V] = !![0, -i R; -i R̄, 0]`,
where `R = i ψ_t + ψ_xx + 2 (ψ * star ψ) * ψ` is the focusing cubic NLS residual. -/
theorem zs_zero_curvature_exact (lam ψ ψ_t ψ_x ψ_xx : ℂ) :
    zsUt ψ_t - zsVx lam ψ ψ_x ψ_xx +
        zsU lam ψ * zsV lam ψ ψ_x - zsV lam ψ ψ_x * zsU lam ψ =
      !![0, -Complex.I * nlsResidual ψ ψ_t ψ_xx;
         -Complex.I * star (nlsResidual ψ ψ_t ψ_xx), 0] := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hstarI : star Complex.I = -Complex.I := by simp
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [zsUt, zsVx, zsU, zsV, nlsResidual, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    ring
  | 0, 1 =>
    simp only [zsUt, zsVx, zsU, zsV, nlsResidual, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    linear_combination (ψ_t - 2 * lam * ψ_x) * hI2
  | 1, 0 =>
    simp only [zsUt, zsVx, zsU, zsV, nlsResidual, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, star_add, star_mul', star_star,
      star_ofNat, hstarI]
    linear_combination (-star ψ_t + 2 * lam * star ψ_x) * hI2
  | 1, 1 =>
    simp only [zsUt, zsVx, zsU, zsV, nlsResidual, Matrix.sub_apply, Matrix.add_apply,
      Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    ring

/-- **Zero-Curvature Equivalence for Focusing Cubic NLS (single `λ`):**
For ANY spectral parameter `λ ∈ ℂ`, the Zakharov–Shabat zero-curvature condition
`∂_t U - ∂_x V + [U, V] = 0` holds **if and only if** `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0`. -/
theorem zs_zero_curvature_iff_nls (lam ψ ψ_t ψ_x ψ_xx : ℂ) :
    zsUt ψ_t - zsVx lam ψ ψ_x ψ_xx +
        zsU lam ψ * zsV lam ψ ψ_x - zsV lam ψ ψ_x * zsU lam ψ = 0 ↔
      nlsResidual ψ ψ_t ψ_xx = 0 := by
  rw [zs_zero_curvature_exact]
  constructor
  · intro h
    have h01 : (!![0, -Complex.I * nlsResidual ψ ψ_t ψ_xx;
        -Complex.I * star (nlsResidual ψ ψ_t ψ_xx), 0] : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      rw [h]; rfl
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue] at h01
    have hnegI : -Complex.I ≠ 0 := neg_ne_zero.mpr Complex.I_ne_zero
    exact (mul_eq_zero.mp h01).resolve_left hnegI
  · intro hR
    rw [hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-- **Zero-Curvature Equivalence for Focusing Cubic NLS (universal in `λ ∈ ℂ`):**
The zero-curvature equation `∂_t U(λ) - ∂_x V(λ) + [U(λ), V(λ)] = 0` holds identically for all
`λ ∈ ℂ` if and only if `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0`. -/
theorem zs_zero_curvature_forall_iff_nls (ψ ψ_t ψ_x ψ_xx : ℂ) :
    (∀ lam : ℂ, zsUt ψ_t - zsVx lam ψ ψ_x ψ_xx +
        zsU lam ψ * zsV lam ψ ψ_x - zsV lam ψ ψ_x * zsU lam ψ = 0) ↔
      nlsResidual ψ ψ_t ψ_xx = 0 := by
  constructor
  · intro h; exact (zs_zero_curvature_iff_nls 0 ψ ψ_t ψ_x ψ_xx).mp (h 0)
  · intro h lam; exact (zs_zero_curvature_iff_nls lam ψ ψ_t ψ_x ψ_xx).mpr h

/-- **Genuine `HasDerivAt` Matrix PDE Form of Zakharov–Shabat Zero Curvature:**
Given a field `ψ(x, t)` with partial derivatives `ψ_t`, `ψ_x`, `ψ_xx`, the matrix entries of
`zsU lam (ψ x s)` and `zsV lam (ψ y t) (ψ_x_fn y)` have exact derivatives `zsUt ψ_t` and
`zsVx lam (ψ x t) ψ_x ψ_xx`, and the resulting zero-curvature PDE holds for all `λ ∈ ℂ`
**if and only if** `ψ` satisfies the focusing cubic NLS `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0` at `(x, t)`. -/
theorem zs_zero_curvature_hasDerivAt_iff_nls {ψ : ℝ → ℝ → ℂ} {ψ_x_fn : ℝ → ℂ}
    {ψ_t ψ_x ψ_xx : ℂ} {x t : ℝ}
    (hψ_t : HasDerivAt (fun s => ψ x s) ψ_t t)
    (hψ_x : HasDerivAt (fun y => ψ y t) ψ_x x)
    (_hψ_x_eq : ψ_x_fn x = ψ_x)
    (hψ_xx : HasDerivAt ψ_x_fn ψ_xx x) :
    (∀ lam : ℂ, ∀ i j : Fin 2,
      HasDerivAt (fun s => zsU lam (ψ x s) i j) (zsUt ψ_t i j) t ∧
      HasDerivAt (fun y => zsV lam (ψ y t) (ψ_x_fn y) i j)
        (zsVx lam (ψ x t) ψ_x ψ_xx i j) x) ∧
    ((∀ lam : ℂ, zsUt ψ_t - zsVx lam (ψ x t) ψ_x ψ_xx +
        zsU lam (ψ x t) * zsV lam (ψ x t) ψ_x -
        zsV lam (ψ x t) ψ_x * zsU lam (ψ x t) = 0) ↔
      nlsResidual (ψ x t) ψ_t ψ_xx = 0) := by
  refine ⟨fun lam i j => ?_, zs_zero_curvature_forall_iff_nls (ψ x t) ψ_t ψ_x ψ_xx⟩
  have hstar_t := hasDerivAt_star_complex hψ_t
  have hstar_x := hasDerivAt_star_complex hψ_x
  have hstar_xx := hasDerivAt_star_complex hψ_xx
  have hnorm_x : HasDerivAt (fun y => Complex.I * ψ y t * star (ψ y t))
      (Complex.I * (ψ_x * star (ψ x t) + ψ x t * star ψ_x)) x := by
    have h := (hψ_x.const_mul Complex.I).fun_mul hstar_x
    convert h using 1; ring
  match i, j with
  | 0, 0 =>
    simp only [zsU, zsUt, zsV, zsVx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_fin_one, Fin.isValue]
    refine ⟨hasDerivAt_const t _, ?_⟩
    convert (hasDerivAt_const x (-2 * Complex.I * lam ^ 2)).fun_add hnorm_x using 1; ring
  | 0, 1 =>
    simp only [zsU, zsUt, zsV, zsVx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    refine ⟨hψ_t, ?_⟩
    exact (hψ_x.const_mul (2 * lam)).fun_add (hψ_xx.const_mul Complex.I)
  | 1, 0 =>
    simp only [zsU, zsUt, zsV, zsVx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    refine ⟨hstar_t.fun_neg, ?_⟩
    exact (hstar_x.const_mul (-2 * lam)).fun_add (hstar_xx.const_mul Complex.I)
  | 1, 1 =>
    simp only [zsU, zsUt, zsV, zsVx, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue]
    refine ⟨hasDerivAt_const t _, ?_⟩
    convert (hasDerivAt_const x (2 * Complex.I * lam ^ 2)).fun_sub hnorm_x using 1; ring

/-- Companion spatial matrix `U_defoc(λ, ψ)` for the **defocusing** cubic NLS
`i ψ_t + ψ_xx - 2 |ψ|^2 ψ = 0`, obtained by replacing `-ψ̄` with `+ψ̄` (`su(1, 1)` reduction). -/
def zsU_defoc (lam ψ : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * lam, ψ; star ψ, Complex.I * lam]

/-- Companion temporal matrix `V_defoc(λ, ψ, ψ_x)` for the **defocusing** cubic NLS. -/
def zsV_defoc (lam ψ ψ_x : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-2 * Complex.I * lam ^ 2 - Complex.I * ψ * star ψ, 2 * lam * ψ + Complex.I * ψ_x;
     2 * lam * star ψ - Complex.I * star ψ_x, 2 * Complex.I * lam ^ 2 + Complex.I * ψ * star ψ]

/-- Time derivative `∂_t U_defoc(λ, ψ)`. -/
def zsUt_defoc (ψ_t : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, ψ_t; star ψ_t, 0]

/-- Spatial derivative `∂_x V_defoc(λ, ψ, ψ_x)`. -/
def zsVx_defoc (lam ψ ψ_x ψ_xx : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * (ψ_x * star ψ + ψ * star ψ_x), 2 * lam * ψ_x + Complex.I * ψ_xx;
     2 * lam * star ψ_x - Complex.I * star ψ_xx, Complex.I * (ψ_x * star ψ + ψ * star ψ_x)]

/-- Exact zero-curvature identity for the **defocusing** cubic NLS companion Lax pair. -/
theorem zs_defocusing_zero_curvature_exact (lam ψ ψ_t ψ_x ψ_xx : ℂ) :
    zsUt_defoc ψ_t - zsVx_defoc lam ψ ψ_x ψ_xx +
        zsU_defoc lam ψ * zsV_defoc lam ψ ψ_x - zsV_defoc lam ψ ψ_x * zsU_defoc lam ψ =
      !![0, -Complex.I * defocusingNlsResidual ψ ψ_t ψ_xx;
         Complex.I * star (defocusingNlsResidual ψ ψ_t ψ_xx), 0] := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hstarI : star Complex.I = -Complex.I := by simp
  ext i j
  match i, j with
  | 0, 0 =>
    simp only [zsUt_defoc, zsVx_defoc, zsU_defoc, zsV_defoc, defocusingNlsResidual,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    ring
  | 0, 1 =>
    simp only [zsUt_defoc, zsVx_defoc, zsU_defoc, zsV_defoc, defocusingNlsResidual,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    linear_combination (ψ_t - 2 * lam * ψ_x) * hI2
  | 1, 0 =>
    simp only [zsUt_defoc, zsVx_defoc, zsU_defoc, zsV_defoc, defocusingNlsResidual,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, star_sub, star_add, star_mul', star_star, star_ofNat, hstarI]
    linear_combination (star ψ_t - 2 * lam * star ψ_x) * hI2
  | 1, 1 =>
    simp only [zsUt_defoc, zsVx_defoc, zsU_defoc, zsV_defoc, defocusingNlsResidual,
      Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue]
    ring

/-- **Zero-Curvature Equivalence for Defocusing Cubic NLS:**
The defocusing zero-curvature condition holds for `λ ∈ ℂ` **if and only if**
`i ψ_t + ψ_xx - 2 |ψ|^2 ψ = 0`. -/
theorem zs_defocusing_zero_curvature_iff (lam ψ ψ_t ψ_x ψ_xx : ℂ) :
    zsUt_defoc ψ_t - zsVx_defoc lam ψ ψ_x ψ_xx +
        zsU_defoc lam ψ * zsV_defoc lam ψ ψ_x - zsV_defoc lam ψ ψ_x * zsU_defoc lam ψ = 0 ↔
      defocusingNlsResidual ψ ψ_t ψ_xx = 0 := by
  rw [zs_defocusing_zero_curvature_exact]
  constructor
  · intro h
    have h01 : (!![0, -Complex.I * defocusingNlsResidual ψ ψ_t ψ_xx;
        Complex.I * star (defocusingNlsResidual ψ ψ_t ψ_xx), 0] :
        Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by rw [h]; rfl
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Fin.isValue] at h01
    exact (mul_eq_zero.mp h01).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · intro hR
    rw [hR]
    ext i j
    fin_cases i <;> fin_cases j <;> simp

/-! ## Section 2: Symmetries of the Spectral Problem & Isospectrality (1971, §§1–2) -/

/-- Both Zakharov–Shabat matrices `zsU` and `zsV` are traceless (`sl(2, ℂ)`-valued). -/
theorem zs_trace_zero (lam ψ ψ_x : ℂ) :
    Matrix.trace (zsU lam ψ) = 0 ∧ Matrix.trace (zsV lam ψ ψ_x) = 0 := by
  constructor
  · simp [Matrix.trace, Matrix.diag, zsU, Fin.sum_univ_two]
  · simp [Matrix.trace, Matrix.diag, zsV, Fin.sum_univ_two]

/-- Wronskian `W(v, w) = v₀ w₁ - v₁ w₀` of two 2-component spinors. -/
def wronskian (v w : Fin 2 → ℂ) : ℂ := v 0 * w 1 - v 1 * w 0

/-- **Wronskian Conservation (Liouville's formula for traceless `zsU`):**
For any two solutions `v, w` of `v_x = zsU lam (ψ x) *ᵥ v`, their Wronskian `W(v, w)` has
vanishing spatial derivative `∂_x W(v, w) = 0`. -/
theorem zs_wronskian_conserved {lam : ℂ} {ψ : ℝ → ℂ} {v w : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hv : ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU lam (ψ x) *ᵥ v x) i) x)
    (hw : ∀ i : Fin 2, HasDerivAt (fun y => w y i) ((zsU lam (ψ x) *ᵥ w x) i) x) :
    HasDerivAt (fun y => wronskian (v y) (w y)) 0 x := by
  unfold wronskian
  have h := ((hv 0).fun_mul (hw 1)).fun_sub ((hv 1).fun_mul (hw 0))
  convert h using 1
  simp only [zsU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue]
  ring

/-- Global constancy of the Wronskian along `ℝ`. -/
theorem zs_wronskian_const {lam : ℂ} {ψ : ℝ → ℂ} {v w : ℝ → Fin 2 → ℂ}
    (hv : ∀ x, ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU lam (ψ x) *ᵥ v x) i) x)
    (hw : ∀ x, ∀ i : Fin 2, HasDerivAt (fun y => w y i) ((zsU lam (ψ x) *ᵥ w x) i) x)
    (x : ℝ) :
    wronskian (v x) (w x) = wronskian (v 0) (w 0) :=
  is_const_of_deriv_eq_zero
    (fun y => (zs_wronskian_conserved (hv y) (hw y)).differentiableAt)
    (fun y => (zs_wronskian_conserved (hv y) (hw y)).deriv) x 0

/-- Antilinear involution `J(v₀, v₁) = (-v̄₁, v̄₀)` of the focusing Zakharov–Shabat system
(satisfies `J² = -Id` and pairs `λ ↔ λ̄`). -/
def zsInvolution (v : Fin 2 → ℂ) : Fin 2 → ℂ := ![-star (v 1), star (v 0)]

/-- **Spatial Involution Symmetry (1971, §1):**
If `v = (v₀, v₁)` solves `v_x = zsU lam ψ *ᵥ v` at spectral parameter `λ`, then
`w = (-v̄₁, v̄₀) = zsInvolution v` solves `w_x = zsU (star lam) ψ *ᵥ w` at `λ̄`.
Hence discrete eigenvalues of the focusing Zakharov–Shabat operator come in conjugate pairs. -/
theorem zs_eigenfunction_symmetry {lam : ℂ} {ψ : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hv : ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU lam (ψ x) *ᵥ v x) i) x) :
    ∀ i : Fin 2, HasDerivAt (fun y => zsInvolution (v y) i)
      ((zsU (star lam) (ψ x) *ᵥ zsInvolution (v x)) i) x := by
  have hstarI : star Complex.I = -Complex.I := by simp
  intro i
  match i with
  | 0 =>
    have h := (hasDerivAt_star_complex (hv 1)).fun_neg
    simp only [zsInvolution, Matrix.cons_val_zero, Fin.isValue]
    convert h using 1
    simp only [zsU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, star_add, star_mul', star_neg, star_star, hstarI]
    ring
  | 1 =>
    have h := hasDerivAt_star_complex (hv 0)
    simp only [zsInvolution, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    convert h using 1
    simp only [zsU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, star_add, star_mul', star_neg, hstarI]
    ring

/-- **Temporal Involution Symmetry:**
The involution `zsInvolution` also maps solutions of `v_t = zsV lam ψ ψ_x *ᵥ v` at `λ` to
solutions of `w_t = zsV (star lam) ψ ψ_x *ᵥ w` at `λ̄`. -/
theorem zs_eigenfunction_symmetry_t {lam : ℂ} {ψ ψ_x : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hv : ∀ i : Fin 2, HasDerivAt (fun s => v s i) ((zsV lam (ψ t) (ψ_x t) *ᵥ v t) i) t) :
    ∀ i : Fin 2, HasDerivAt (fun s => zsInvolution (v s) i)
      ((zsV (star lam) (ψ t) (ψ_x t) *ᵥ zsInvolution (v t)) i) t := by
  have hstarI : star Complex.I = -Complex.I := by simp
  intro i
  match i with
  | 0 =>
    have h := (hasDerivAt_star_complex (hv 1)).fun_neg
    simp only [zsInvolution, Matrix.cons_val_zero, Fin.isValue]
    convert h using 1
    simp only [zsV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, star_add, star_sub, star_mul', star_neg, star_pow, star_star, star_ofNat,
      hstarI]
    ring
  | 1 =>
    have h := hasDerivAt_star_complex (hv 0)
    simp only [zsInvolution, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    convert h using 1
    simp only [zsV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Fin.isValue, star_add, star_mul', star_neg, star_pow, star_star, star_ofNat, hstarI]
    ring

/-- The Wronskian of `v` with its involution partner `zsInvolution v` equals `‖v₀‖^2 + ‖v₁‖^2`,
so `v` and `zsInvolution v` are linearly independent whenever `v ≠ 0`. -/
theorem zs_wronskian_with_involution (v : Fin 2 → ℂ) :
    wronskian v (zsInvolution v) = ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ) := by
  simp only [wronskian, zsInvolution, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.isValue]
  rw [Complex.ofReal_add, ← mul_star_self_eq_normSq (v 0), ← mul_star_self_eq_normSq (v 1)]
  ring

/-- **Focusing Zakharov–Shabat Spinor Norm Identity:**
For any solution of the focusing spectral problem `v_x = zsU lam ψ *ᵥ v`,
`∂_x (‖v₀‖^2 + ‖v₁‖^2) = 2 Im(λ) (‖v₀‖^2 - ‖v₁‖^2)`. -/
theorem zs_focusing_norm_deriv {lam : ℂ} {ψ : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hv : ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU lam (ψ x) *ᵥ v x) i) x) :
    HasDerivAt (fun y => ‖v y 0‖ ^ 2 + ‖v y 1‖ ^ 2)
      (2 * lam.im * (‖v x 0‖ ^ 2 - ‖v x 1‖ ^ 2)) x := by
  have h0 := hasDerivAt_normSq_complex (hv 0)
  have h1 := hasDerivAt_normSq_complex (hv 1)
  convert h0.fun_add h1 using 1
  simp only [zsU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Exact Spinor Equipartition for Focusing Bound States:**
For any decaying `L^2` bound-state eigenfunction `v` of the focusing Zakharov–Shabat problem at a
non-real discrete eigenvalue (`Im(λ) ≠ 0`), the two spinor components carry equal `L^2` norm:
`∫ ‖v₀‖^2 dx = ∫ ‖v₁‖^2 dx`. -/
theorem zs_focusing_bound_state_equipartition {lam : ℂ} {ψ : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ}
    (him : lam.im ≠ 0)
    (hv : ∀ x, ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU lam (ψ x) *ᵥ v x) i) x)
    (hint0 : Integrable (fun x => ‖v x 0‖ ^ 2))
    (hint1 : Integrable (fun x => ‖v x 1‖ ^ 2))
    (hBot : Tendsto (fun x => ‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2) atBot (𝓝 0))
    (hTop : Tendsto (fun x => ‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2) atTop (𝓝 0)) :
    (∫ x : ℝ, ‖v x 0‖ ^ 2) = ∫ x : ℝ, ‖v x 1‖ ^ 2 := by
  have hJ : ∀ x, HasDerivAt (fun y => ‖v y 0‖ ^ 2 + ‖v y 1‖ ^ 2)
      (2 * lam.im * (‖v x 0‖ ^ 2 - ‖v x 1‖ ^ 2)) x := fun x => zs_focusing_norm_deriv (hv x)
  have hintJ : Integrable (fun x => 2 * lam.im * (‖v x 0‖ ^ 2 - ‖v x 1‖ ^ 2)) :=
    (hint0.sub hint1).const_mul (2 * lam.im)
  have hzero := integral_deriv_eq_zero_of_tendsto_zero hJ hintJ hBot hTop
  rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_sub hint0 hint1] at hzero
  have h2im : 2 * lam.im ≠ 0 := mul_ne_zero two_ne_zero him
  have hsub : (∫ x : ℝ, ‖v x 0‖ ^ 2) - (∫ x : ℝ, ‖v x 1‖ ^ 2) = 0 :=
    (mul_eq_zero.mp hzero).resolve_left h2im
  linarith

/-- **Defocusing Zakharov–Shabat Self-Adjointness Identity:**
For any solution of the defocusing spectral problem `v_x = zsU_defoc lam ψ *ᵥ v`,
`∂_x (‖v₀‖^2 - ‖v₁‖^2) = 2 Im(λ) (‖v₀‖^2 + ‖v₁‖^2)`. -/
theorem zs_defocusing_norm_diff_deriv {lam : ℂ} {ψ : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hv : ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU_defoc lam (ψ x) *ᵥ v x) i) x) :
    HasDerivAt (fun y => ‖v y 0‖ ^ 2 - ‖v y 1‖ ^ 2)
      (2 * lam.im * (‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2)) x := by
  have h0 := hasDerivAt_normSq_complex (hv 0)
  have h1 := hasDerivAt_normSq_complex (hv 1)
  convert h0.fun_sub h1 using 1
  simp only [zsU_defoc, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, Complex.sq_norm, Complex.normSq_apply, Complex.star_def, Complex.add_re,
    Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Self-Adjointness Obstruction for Defocusing NLS (No Non-Real Bound States):**
In the defocusing Zakharov–Shabat problem (`su(1, 1)` reduction), the associated Dirac operator
is formally self-adjoint: any decaying `L^2` eigenfunction with positive `L^2` norm must have a
strictly real eigenvalue `Im(λ) = 0` (forbidding bright solitons). -/
theorem zs_defocusing_no_nonreal_eigenvalues {lam : ℂ} {ψ : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ}
    (hv : ∀ x, ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU_defoc lam (ψ x) *ᵥ v x) i) x)
    (hint : Integrable (fun x => ‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2))
    (hpos : 0 < ∫ x : ℝ, (‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2))
    (hBot : Tendsto (fun x => ‖v x 0‖ ^ 2 - ‖v x 1‖ ^ 2) atBot (𝓝 0))
    (hTop : Tendsto (fun x => ‖v x 0‖ ^ 2 - ‖v x 1‖ ^ 2) atTop (𝓝 0)) :
    lam.im = 0 := by
  have hJ : ∀ x, HasDerivAt (fun y => ‖v y 0‖ ^ 2 - ‖v y 1‖ ^ 2)
      (2 * lam.im * (‖v x 0‖ ^ 2 + ‖v x 1‖ ^ 2)) x := fun x => zs_defocusing_norm_diff_deriv (hv x)
  have hzero := integral_deriv_eq_zero_of_tendsto_zero hJ (hint.const_mul (2 * lam.im)) hBot hTop
  rw [MeasureTheory.integral_const_mul] at hzero
  have h2im : 2 * lam.im = 0 := (mul_eq_zero.mp hzero).resolve_right hpos.ne'
  linarith

/-- **Isospectrality of the Zakharov–Shabat Flow (1971, §§1–2):**
Along any solution `ψ` of the focusing cubic NLS `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0`, if a nonzero
joint eigenfunction `v(x, t)` satisfies both `v_x = zsU (λ(t)) ψ *ᵥ v` and
`v_t = zsV (λ(t)) ψ ψ_x *ᵥ v` with compatible mixed partials `∂_t (v_x) = ∂_x (v_t)`, then the
spectral parameter is an exact constant of motion: `λ'(t) = 0`. -/
theorem zs_isospectral_eigenvalue
    {lam : ℝ → ℂ} {lam' : ℂ} {ψ ψ_x : ℝ → ℝ → ℂ} {ψ_t ψ_xx : ℂ}
    {v : ℝ → ℝ → Fin 2 → ℂ} {x t : ℝ}
    (hlam : HasDerivAt lam lam' t)
    (hψ_t : HasDerivAt (fun s => ψ x s) ψ_t t)
    (hψ_x : HasDerivAt (fun y => ψ y t) (ψ_x x t) x)
    (hψ_xx : HasDerivAt (fun y => ψ_x y t) ψ_xx x)
    (hNLS : nlsResidual (ψ x t) ψ_t ψ_xx = 0)
    (hvx_t : ∀ i : Fin 2, HasDerivAt (fun y => v y t i) ((zsU (lam t) (ψ x t) *ᵥ v x t) i) x)
    (hvt_x : ∀ i : Fin 2, HasDerivAt (fun s => v x s i)
      ((zsV (lam t) (ψ x t) (ψ_x x t) *ᵥ v x t) i) t)
    (hcompat : ∀ i : Fin 2, ∃ w : ℂ,
      HasDerivAt (fun s => (zsU (lam s) (ψ x s) *ᵥ v x s) i) w t ∧
      HasDerivAt (fun y => (zsV (lam t) (ψ y t) (ψ_x y t) *ᵥ v y t) i) w x)
    (hne : v x t 0 ≠ 0 ∨ v x t 1 ≠ 0) :
    lam' = 0 := by
  have hzc : zsUt ψ_t - zsVx (lam t) (ψ x t) (ψ_x x t) ψ_xx +
      zsU (lam t) (ψ x t) * zsV (lam t) (ψ x t) (ψ_x x t) -
      zsV (lam t) (ψ x t) (ψ_x x t) * zsU (lam t) (ψ x t) = 0 :=
    (zs_zero_curvature_iff_nls (lam t) (ψ x t) ψ_t (ψ_x x t) ψ_xx).mpr hNLS
  have hstar_t := hasDerivAt_star_complex hψ_t
  have hstar_x := hasDerivAt_star_complex hψ_x
  have hstar_xx := hasDerivAt_star_complex hψ_xx
  -- Compute ∂_t (U(λ(s), ψ(x, s)) v(x, s)) and ∂_x (V(λ(t), ψ(y, t), ψ_x(y, t)) v(y, t))
  have hUt_v : ∀ i : Fin 2,
      HasDerivAt (fun s => (zsU (lam s) (ψ x s) *ᵥ v x s) i)
        ((!![-Complex.I * lam', 0; 0, Complex.I * lam'] *ᵥ v x t) i +
          (zsUt ψ_t *ᵥ v x t) i +
          ((zsU (lam t) (ψ x t) * zsV (lam t) (ψ x t) (ψ_x x t)) *ᵥ v x t) i) t := by
    intro i
    match i with
    | 0 =>
      have h00 : HasDerivAt (fun s => -Complex.I * lam s * v x s 0)
          ((-Complex.I * lam') * v x t 0 + (-Complex.I * lam t) *
            ((zsV (lam t) (ψ x t) (ψ_x x t) *ᵥ v x t) 0)) t :=
        (hlam.const_mul (-Complex.I)).fun_mul (hvt_x 0)
      have h01 : HasDerivAt (fun s => ψ x s * v x s 1)
          (ψ_t * v x t 1 + ψ x t * ((zsV (lam t) (ψ x t) (ψ_x x t) *ᵥ v x t) 1)) t :=
        hψ_t.fun_mul (hvt_x 1)
      have hsum := h00.fun_add h01
      convert hsum using 1
      · funext s
        simp [zsU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [zsU, zsUt, zsV, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        ring
    | 1 =>
      have h10 : HasDerivAt (fun s => -star (ψ x s) * v x s 0)
          ((-star ψ_t) * v x t 0 + (-star (ψ x t)) *
            ((zsV (lam t) (ψ x t) (ψ_x x t) *ᵥ v x t) 0)) t :=
        hstar_t.fun_neg.fun_mul (hvt_x 0)
      have h11 : HasDerivAt (fun s => Complex.I * lam s * v x s 1)
          ((Complex.I * lam') * v x t 1 + (Complex.I * lam t) *
            ((zsV (lam t) (ψ x t) (ψ_x x t) *ᵥ v x t) 1)) t :=
        (hlam.const_mul Complex.I).fun_mul (hvt_x 1)
      have hsum := h10.fun_add h11
      convert hsum using 1
      · funext s
        simp [zsU, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [zsU, zsUt, zsV, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        ring
  have hVx_v : ∀ i : Fin 2,
      HasDerivAt (fun y => (zsV (lam t) (ψ y t) (ψ_x y t) *ᵥ v y t) i)
        ((zsVx (lam t) (ψ x t) (ψ_x x t) ψ_xx *ᵥ v x t) i +
          ((zsV (lam t) (ψ x t) (ψ_x x t) * zsU (lam t) (ψ x t)) *ᵥ v x t) i) x := by
    have hnorm_x : HasDerivAt (fun y => Complex.I * ψ y t * star (ψ y t))
        (Complex.I * (ψ_x x t * star (ψ x t) + ψ x t * star (ψ_x x t))) x := by
      convert (hψ_x.const_mul Complex.I).fun_mul hstar_x using 1; ring
    intro i
    match i with
    | 0 =>
      have hV00 : HasDerivAt (fun y => -2 * Complex.I * lam t ^ 2 +
          Complex.I * ψ y t * star (ψ y t))
          (Complex.I * (ψ_x x t * star (ψ x t) + ψ x t * star (ψ_x x t))) x := by
        convert (hasDerivAt_const x (-2 * Complex.I * lam t ^ 2)).fun_add hnorm_x using 1; ring
      have hV01 : HasDerivAt (fun y => 2 * lam t * ψ y t + Complex.I * ψ_x y t)
          (2 * lam t * ψ_x x t + Complex.I * ψ_xx) x :=
        (hψ_x.const_mul (2 * lam t)).fun_add (hψ_xx.const_mul Complex.I)
      have hsum := (hV00.fun_mul (hvx_t 0)).fun_add (hV01.fun_mul (hvx_t 1))
      convert hsum using 1
      · funext y
        simp [zsV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [zsU, zsV, zsVx, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        ring
    | 1 =>
      have hV10 : HasDerivAt (fun y => -2 * lam t * star (ψ y t) +
          Complex.I * star (ψ_x y t))
          (-2 * lam t * star (ψ_x x t) + Complex.I * star ψ_xx) x :=
        (hstar_x.const_mul (-2 * lam t)).fun_add (hstar_xx.const_mul Complex.I)
      have hV11 : HasDerivAt (fun y => 2 * Complex.I * lam t ^ 2 -
          Complex.I * ψ y t * star (ψ y t))
          (-Complex.I * (ψ_x x t * star (ψ x t) + ψ x t * star (ψ_x x t))) x := by
        convert (hasDerivAt_const x (2 * Complex.I * lam t ^ 2)).fun_sub hnorm_x using 1; ring
      have hsum := (hV10.fun_mul (hvx_t 0)).fun_add (hV11.fun_mul (hvx_t 1))
      convert hsum using 1
      · funext y
        simp [zsV, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      · simp only [zsU, zsV, zsVx, Matrix.mulVec, Matrix.mul_apply, dotProduct, Fin.sum_univ_two,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, Fin.isValue]
        ring
  -- Equate derivatives via uniqueness of HasDerivAt and apply zero curvature
  have hdiff : ∀ i : Fin 2,
      (!![-Complex.I * lam', 0; 0, Complex.I * lam'] *ᵥ v x t) i = 0 := by
    intro i
    rcases hcompat i with ⟨w, hwt, hwx⟩
    have heq1 := (hUt_v i).unique hwt
    have heq2 := (hVx_v i).unique hwx
    have hzc_v : ((zsUt ψ_t - zsVx (lam t) (ψ x t) (ψ_x x t) ψ_xx +
        zsU (lam t) (ψ x t) * zsV (lam t) (ψ x t) (ψ_x x t) -
        zsV (lam t) (ψ x t) (ψ_x x t) * zsU (lam t) (ψ x t)) *ᵥ v x t) i = 0 := by
      rw [hzc, Matrix.zero_mulVec, Pi.zero_apply]
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Pi.sub_apply, Pi.add_apply] at hzc_v
    linear_combination heq1 - heq2 - hzc_v
  rcases hne with hv0 | hv1
  · have h0 := hdiff 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, zero_mul,
      add_zero] at h0
    have h1 := (mul_eq_zero.mp h0).resolve_right hv0
    exact (mul_eq_zero.mp h1).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  · have h1 := hdiff 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, zero_mul,
      zero_add] at h1
    have h2 := (mul_eq_zero.mp h1).resolve_right hv1
    exact (mul_eq_zero.mp h2).resolve_left Complex.I_ne_zero

/-! ## Section 3: Zakharov–Shabat Riccati Recursion & Infinite Conservation Laws (1971, §2) -/

/-- **Zakharov–Shabat Spatial Riccati Equation (1971, §2):**
If `v = (v₀, v₁)` solves `v_x = zsU lam ψ *ᵥ v` with `v₀(x) ≠ 0`, then the ratio
`Γ(x) = v₁(x) / v₀(x)` satisfies the exact complex Riccati ODE
`Γ_x = 2 i λ Γ - ψ̄ - ψ Γ^2`. -/
theorem zs_riccati_ode {lam : ℂ} {ψ : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ} {x : ℝ}
    (hv : ∀ i : Fin 2, HasDerivAt (fun y => v y i) ((zsU lam (ψ x) *ᵥ v x) i) x)
    (hv0 : v x 0 ≠ 0) :
    HasDerivAt (fun y => v y 1 / v y 0)
      (2 * Complex.I * lam * (v x 1 / v x 0) - star (ψ x) - ψ x * (v x 1 / v x 0) ^ 2) x := by
  have h := (hv 1).fun_div (hv 0) hv0
  convert h using 1
  simp only [zsU, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue]
  field_simp [hv0]
  ring

/-- **Zakharov–Shabat Temporal Riccati Equation:**
If `v = (v₀, v₁)` solves `v_t = zsV lam ψ ψ_x *ᵥ v` with `v₀(t) ≠ 0`, then `Γ(t) = v₁(t) / v₀(t)`
satisfies the exact temporal Riccati ODE
`Γ_t = (-2 λ ψ̄ + i ψ̄_x) + (4 i λ^2 - 2 i |ψ|^2) Γ - (2 λ ψ + i ψ_x) Γ^2`. -/
theorem zs_riccati_t_ode {lam : ℂ} {ψ ψ_x : ℝ → ℂ} {v : ℝ → Fin 2 → ℂ} {t : ℝ}
    (hv : ∀ i : Fin 2, HasDerivAt (fun s => v s i) ((zsV lam (ψ t) (ψ_x t) *ᵥ v t) i) t)
    (hv0 : v t 0 ≠ 0) :
    HasDerivAt (fun s => v s 1 / v s 0)
      ((-2 * lam * star (ψ t) + Complex.I * star (ψ_x t)) +
        (4 * Complex.I * lam ^ 2 - 2 * Complex.I * (ψ t * star (ψ t))) * (v t 1 / v t 0) -
        (2 * lam * ψ t + Complex.I * ψ_x t) * (v t 1 / v t 0) ^ 2) t := by
  have h := (hv 1).fun_div (hv 0) hv0
  convert h using 1
  simp only [zsV, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue]
  field_simp [hv0]
  ring

/-- **Zakharov–Shabat Generating Riccati Conservation Law (1971, §2):**
Along any solution `ψ` of `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0` and any solution `Γ(x, t)` of the
coupled Zakharov–Shabat Riccati `(x, t)`-system, the generating density `ψ Γ` and generating flux
`i |ψ|^2 + (2 λ ψ + i ψ_x) Γ` obey the exact one-parameter family of continuity equations
`∂_t (ψ Γ) = ∂_x (i |ψ|^2 + (2 λ ψ + i ψ_x) Γ)` for every `λ ∈ ℂ`. -/
theorem zs_riccati_conservation_law {lam : ℂ} {ψ ψ_x Γ : ℝ → ℝ → ℂ}
    {ψ_t ψ_xx : ℂ} {x t : ℝ}
    (hψ_t : HasDerivAt (fun s => ψ x s) ψ_t t)
    (hψ_x : HasDerivAt (fun y => ψ y t) (ψ_x x t) x)
    (hψ_xx : HasDerivAt (fun y => ψ_x y t) ψ_xx x)
    (hNLS : nlsResidual (ψ x t) ψ_t ψ_xx = 0)
    (hΓ_x : HasDerivAt (fun y => Γ y t)
      (2 * Complex.I * lam * Γ x t - star (ψ x t) - ψ x t * (Γ x t) ^ 2) x)
    (hΓ_t : HasDerivAt (fun s => Γ x s)
      ((-2 * lam * star (ψ x t) + Complex.I * star (ψ_x x t)) +
        (4 * Complex.I * lam ^ 2 - 2 * Complex.I * (ψ x t * star (ψ x t))) * Γ x t -
        (2 * lam * ψ x t + Complex.I * ψ_x x t) * (Γ x t) ^ 2) t) :
    ∃ D : ℂ,
      HasDerivAt (fun s => ψ x s * Γ x s) D t ∧
      HasDerivAt (fun y => Complex.I * (ψ y t * star (ψ y t)) +
        (2 * lam * ψ y t + Complex.I * ψ_x y t) * Γ y t) D x := by
  have hdt := hψ_t.fun_mul hΓ_t
  have hstar_x := hasDerivAt_star_complex hψ_x
  have hnorm_x : HasDerivAt (fun y => Complex.I * (ψ y t * star (ψ y t)))
      (Complex.I * (ψ_x x t * star (ψ x t) + ψ x t * star (ψ_x x t))) x :=
    (hψ_x.fun_mul hstar_x).const_mul Complex.I
  have hcoeff_x : HasDerivAt (fun y => 2 * lam * ψ y t + Complex.I * ψ_x y t)
      (2 * lam * ψ_x x t + Complex.I * ψ_xx) x :=
    (hψ_x.const_mul (2 * lam)).fun_add (hψ_xx.const_mul Complex.I)
  have hdx := hnorm_x.fun_add (hcoeff_x.fun_mul hΓ_x)
  refine ⟨_, hdt, ?_⟩
  convert hdx using 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hres : Complex.I * ψ_t + ψ_xx + 2 * (ψ x t * star (ψ x t)) * ψ x t = 0 := hNLS
  linear_combination -Complex.I * Γ x t * hres + (ψ_t - 2 * lam * ψ_x x t) * Γ x t * hI2

/-- **Recursive Zakharov–Shabat Riccati Expansion Coefficients (1971, §2):**
Expanding `Γ(λ, x) ∼ ∑_{n ≥ 0} c_n(x) / (2 i λ)^{n+1}` in the Riccati ODE
`2 i λ Γ = ψ̄ + Γ_x + ψ Γ^2` yields the exact universal recursion:
- `c₀ = ψ̄`,
- `c_{n+1} = ∂_x c_n + ψ * ∑_{j=0}^{n-1} c_j * c_{n-1-j}`. -/
def zsRiccatiCoeff (ψ : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => fun x => star (ψ x)
  | n + 1 => fun x =>
      deriv (zsRiccatiCoeff ψ n) x +
        ψ x * ∑ j : Fin n, zsRiccatiCoeff ψ j.1 x * zsRiccatiCoeff ψ (n - 1 - j.1) x

/-- The `n`-th Zakharov–Shabat recursive conserved density `I_n(x) = ψ(x) * c_n(x)`. -/
def zsConservedDensity (ψ : ℝ → ℂ) (n : ℕ) (x : ℝ) : ℂ :=
  ψ x * zsRiccatiCoeff ψ n x

/-- **Exact Formal Riccati Recursion Identity (all orders `n : ℕ`):**
Every coefficient `c_{n+1}` of `zsRiccatiCoeff` satisfies the exact Riccati balance
`c_{n+1} - ∂_x c_n - ψ * ∑_{j < n} c_j c_{n-1-j} = 0`, matching the coefficient of
`(2 i λ)^{-(n+1)}` in `2 i λ Γ - ψ̄ - Γ_x - ψ Γ^2 = 0`. -/
theorem zsRiccatiCoeff_recursion (ψ : ℝ → ℂ) (n : ℕ) (x : ℝ) :
    zsRiccatiCoeff ψ (n + 1) x =
      deriv (zsRiccatiCoeff ψ n) x +
        ψ x * ∑ j : Fin n, zsRiccatiCoeff ψ j.1 x * zsRiccatiCoeff ψ (n - 1 - j.1) x := by
  simp [zsRiccatiCoeff]

/-- **First Four Explicit Zakharov–Shabat Riccati Coefficients & Conserved Densities:**
For a `C^3` field `ψ` with derivatives `ψ_x`, `ψ_xx`, `ψ_xxx`:
1. `c₀ = ψ̄` ⇒ `I₀ = ψ c₀ = ‖ψ‖^2` (**mass**),
2. `c₁ = ψ̄_x` ⇒ `I₁ = ψ ψ̄_x`, with `-Im(I₁) = Im(ψ̄ ψ_x)` (**momentum**),
3. `c₂ = ψ̄_xx + |ψ|^2 ψ̄` ⇒ `I₂ = ψ ψ̄_xx + ‖ψ‖^4 = ∂_x (ψ ψ̄_x) - (‖ψ_x‖^2 - ‖ψ‖^4)` (**energy**),
4. `c₃ = ψ̄_xxx + ψ_x ψ̄^2 + 4 |ψ|^2 ψ̄_x` ⇒
   `Im(I₃) = ∂_x Im(ψ ψ̄_xx) + (Im(ψ̄_x ψ_xx) - 3 ‖ψ‖^2 Im(ψ̄ ψ_x))` (**fourth invariant**). -/
theorem zsConservedDensity_first_four {ψ ψ_x ψ_xx ψ_xxx : ℝ → ℂ} {x : ℝ}
    (h1 : ∀ y, HasDerivAt ψ (ψ_x y) y)
    (h2 : ∀ y, HasDerivAt ψ_x (ψ_xx y) y)
    (h3 : ∀ y, HasDerivAt ψ_xx (ψ_xxx y) y) :
    zsConservedDensity ψ 0 x = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) ∧
    zsConservedDensity ψ 1 x = ψ x * star (ψ_x x) ∧
    zsConservedDensity ψ 2 x = ψ x * star (ψ_xx x) + ((‖ψ x‖ ^ 4 : ℝ) : ℂ) ∧
    zsConservedDensity ψ 3 x =
      ψ x * star (ψ_xxx x) + ψ x * ψ_x x * (star (ψ x)) ^ 2 +
        4 * (ψ x * star (ψ x)) * (ψ x * star (ψ_x x)) := by
  have hc0 : zsRiccatiCoeff ψ 0 = fun y => star (ψ y) := by
    funext y; simp [zsRiccatiCoeff]
  have hc1_eq : zsRiccatiCoeff ψ 1 = fun y => star (ψ_x y) := by
    funext y
    simp only [zsRiccatiCoeff, Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero]
    exact (hasDerivAt_star_complex (h1 y)).deriv
  have hc2_eq : zsRiccatiCoeff ψ 2 = fun y => star (ψ_xx y) + ψ y * (star (ψ y)) ^ 2 := by
    funext y
    rw [zsRiccatiCoeff_recursion ψ 1 y]
    simp only [Fin.sum_univ_one, Fin.val_zero, Nat.sub_self, hc0, hc1_eq]
    have hd := (hasDerivAt_star_complex (h2 y)).deriv
    rw [hd]; ring
  have hc3_val : zsRiccatiCoeff ψ 3 x =
      star (ψ_xxx x) + ψ_x x * (star (ψ x)) ^ 2 + 4 * ψ x * star (ψ x) * star (ψ_x x) := by
    rw [zsRiccatiCoeff_recursion ψ 2 x]
    simp only [Fin.sum_univ_two, Fin.val_zero, Fin.val_one, Nat.reduceSub, hc0, hc1_eq, hc2_eq]
    have hd2 : HasDerivAt (fun y => star (ψ_xx y) + ψ y * (star (ψ y)) ^ 2)
        (star (ψ_xxx x) + ψ_x x * (star (ψ x)) ^ 2 + 2 * ψ x * star (ψ x) * star (ψ_x x)) x := by
      have ha := hasDerivAt_star_complex (h3 x)
      have hb := (h1 x).fun_mul ((hasDerivAt_star_complex (h1 x)).fun_pow 2)
      convert ha.fun_add hb using 1; ring
    rw [hd2.deriv]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold zsConservedDensity
    rw [hc0, mul_star_self_eq_normSq]
  · unfold zsConservedDensity
    rw [hc1_eq]
  · unfold zsConservedDensity
    rw [hc2_eq]
    have h4 : ((‖ψ x‖ ^ 4 : ℝ) : ℂ) = (ψ x * star (ψ x)) ^ 2 := by
      rw [mul_star_self_eq_normSq]; push_cast; ring
    rw [h4]; ring
  · unfold zsConservedDensity
    rw [hc3_val]; ring

/-- **First Zakharov–Shabat Conservation Law — Mass / Particle Number (`ρ₁ = ‖ψ‖^2`):**
Along any solution of `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0`,
`∂_t (‖ψ‖^2) = ∂_x (2 Im(ψ * star ψ_x))`. -/
theorem zs_conservation_mass {ψ ψ_x : ℝ → ℝ → ℂ} {ψ_t ψ_xx : ℂ} {x t : ℝ}
    (hψ_t : HasDerivAt (fun s => ψ x s) ψ_t t)
    (hψ_x : HasDerivAt (fun y => ψ y t) (ψ_x x t) x)
    (hψ_xx : HasDerivAt (fun y => ψ_x y t) ψ_xx x)
    (hNLS : nlsResidual (ψ x t) ψ_t ψ_xx = 0) :
    ∃ D : ℝ,
      HasDerivAt (fun s => ‖ψ x s‖ ^ 2) D t ∧
      HasDerivAt (fun y => 2 * (ψ y t * star (ψ_x y t)).im) D x := by
  have hρt := hasDerivAt_normSq_complex hψ_t
  have hJx : HasDerivAt (fun y => 2 * (ψ y t * star (ψ_x y t)).im)
      (2 * (ψ_x x t * star (ψ_x x t) + ψ x t * star ψ_xx).im) x :=
    (hasDerivAt_im_complex (hψ_x.fun_mul (hasDerivAt_star_complex hψ_xx))).const_mul 2
  refine ⟨_, hρt, ?_⟩
  convert hJx using 1
  have hψt_eq : ψ_t = Complex.I * ψ_xx + 2 * Complex.I * (ψ x t * star (ψ x t)) * ψ x t := by
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hres : Complex.I * ψ_t + ψ_xx + 2 * (ψ x t * star (ψ x t)) * ψ x t = 0 := hNLS
    linear_combination -Complex.I * hres + ψ_t * hI2
  rw [hψt_eq]
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- **Second Zakharov–Shabat Conservation Law — Momentum (`ρ₂ = Im(ψ̄ ψ_x)`):**
Along any solution of `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0` (differentiated once in `x`),
`∂_t (Im(ψ̄ ψ_x)) = ∂_x (Re(ψ̄ ψ_xx) - ‖ψ_x‖^2 + ‖ψ‖^4)`,
equivalently `∂_t (Im(ψ̄ ψ_x)) + ∂_x (‖ψ_x‖^2 - Re(ψ̄ ψ_xx) - ‖ψ‖^4) = 0`. -/
theorem zs_conservation_momentum {ψ ψ_x ψ_xx : ℝ → ℝ → ℂ} {ψ_t ψ_xt ψ_xxx : ℂ} {x t : ℝ}
    (hψ_t : HasDerivAt (fun s => ψ x s) ψ_t t)
    (hψ_xt : HasDerivAt (fun s => ψ_x x s) ψ_xt t)
    (hψ_x : HasDerivAt (fun y => ψ y t) (ψ_x x t) x)
    (hψ_xx : HasDerivAt (fun y => ψ_x y t) (ψ_xx x t) x)
    (hψ_xxx : HasDerivAt (fun y => ψ_xx y t) ψ_xxx x)
    (hNLS : nlsResidual (ψ x t) ψ_t (ψ_xx x t) = 0)
    (hNLS_x : Complex.I * ψ_xt + ψ_xxx +
      2 * (2 * (ψ x t * star (ψ x t)) * ψ_x x t + (ψ x t) ^ 2 * star (ψ_x x t)) = 0) :
    ∃ D : ℝ,
      HasDerivAt (fun s => (star (ψ x s) * ψ_x x s).im) D t ∧
      HasDerivAt (fun y =>
        (star (ψ y t) * ψ_xx y t).re - ‖ψ_x y t‖ ^ 2 + ‖ψ y t‖ ^ 4) D x := by
  have hρt : HasDerivAt (fun s => (star (ψ x s) * ψ_x x s).im)
      ((star ψ_t * ψ_x x t + star (ψ x t) * ψ_xt).im) t :=
    hasDerivAt_im_complex ((hasDerivAt_star_complex hψ_t).fun_mul hψ_xt)
  have hJ1 : HasDerivAt (fun y => (star (ψ y t) * ψ_xx y t).re)
      ((star (ψ_x x t) * ψ_xx x t + star (ψ x t) * ψ_xxx).re) x :=
    hasDerivAt_re_complex ((hasDerivAt_star_complex hψ_x).fun_mul hψ_xxx)
  have hJ2 := hasDerivAt_normSq_complex hψ_xx
  have hJ3 : HasDerivAt (fun y => ‖ψ y t‖ ^ 4)
      (4 * ‖ψ x t‖ ^ 2 * (star (ψ x t) * ψ_x x t).re) x := by
    have h := (hasDerivAt_normSq_complex hψ_x).fun_pow 2
    have heq : (fun y => ‖ψ y t‖ ^ 4) = (fun y => (‖ψ y t‖ ^ 2) ^ 2) := by funext y; ring
    rw [heq]; convert h using 1; ring
  have hJx := (hJ1.fun_sub hJ2).fun_add hJ3
  refine ⟨_, hρt, ?_⟩
  convert hJx using 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hψt_eq : ψ_t = Complex.I * ψ_xx x t + 2 * Complex.I * (ψ x t * star (ψ x t)) * ψ x t := by
    have hres : Complex.I * ψ_t + ψ_xx x t + 2 * (ψ x t * star (ψ x t)) * ψ x t = 0 := hNLS
    linear_combination -Complex.I * hres + ψ_t * hI2
  have hψxt_eq : ψ_xt = Complex.I * ψ_xxx +
      2 * Complex.I * (2 * (ψ x t * star (ψ x t)) * ψ_x x t +
        (ψ x t) ^ 2 * star (ψ_x x t)) := by
    linear_combination -Complex.I * hNLS_x + ψ_xt * hI2
  rw [hψt_eq, hψxt_eq, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat, sq]
  ring

/-- **Third Zakharov–Shabat Conservation Law — NLS Hamiltonian Energy (`ρ₃ = ‖ψ_x‖^2 - ‖ψ‖^4`):**
Along any solution of `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0`,
`∂_t (‖ψ_x‖^2 - ‖ψ‖^4) = ∂_x (2 Re(ψ_t * star ψ_x))`,
and the energy flux also admits the purely spatial representation
`2 Re(ψ_t * star ψ_x) = -2 Im(star ψ_x * ψ_xx) + 4 ‖ψ‖^2 Im(star ψ * ψ_x)`. -/
theorem zs_conservation_energy {ψ ψ_x ψ_t_fn : ℝ → ℝ → ℂ} {ψ_xt ψ_xx : ℂ} {x t : ℝ}
    (hψ_t : HasDerivAt (fun s => ψ x s) (ψ_t_fn x t) t)
    (hψ_xt_t : HasDerivAt (fun s => ψ_x x s) ψ_xt t)
    (hψ_xt_x : HasDerivAt (fun y => ψ_t_fn y t) ψ_xt x)
    (hψ_xx : HasDerivAt (fun y => ψ_x y t) ψ_xx x)
    (hNLS : nlsResidual (ψ x t) (ψ_t_fn x t) ψ_xx = 0) :
    (∃ D : ℝ,
      HasDerivAt (fun s => ‖ψ_x x s‖ ^ 2 - ‖ψ x s‖ ^ 4) D t ∧
      HasDerivAt (fun y => 2 * (ψ_t_fn y t * star (ψ_x y t)).re) D x) ∧
    2 * (ψ_t_fn x t * star (ψ_x x t)).re =
      -2 * (star (ψ_x x t) * ψ_xx).im + 4 * ‖ψ x t‖ ^ 2 * (star (ψ x t) * ψ_x x t).im := by
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hψt_eq : ψ_t_fn x t =
      Complex.I * ψ_xx + 2 * Complex.I * (ψ x t * star (ψ x t)) * ψ x t := by
    have hres : Complex.I * ψ_t_fn x t + ψ_xx + 2 * (ψ x t * star (ψ x t)) * ψ x t = 0 := hNLS
    linear_combination -Complex.I * hres + ψ_t_fn x t * hI2
  constructor
  · have h1 := hasDerivAt_normSq_complex hψ_xt_t
    have h2 : HasDerivAt (fun s => ‖ψ x s‖ ^ 4)
        (4 * ‖ψ x t‖ ^ 2 * (star (ψ x t) * ψ_t_fn x t).re) t := by
      have h := (hasDerivAt_normSq_complex hψ_t).fun_pow 2
      have heq : (fun s => ‖ψ x s‖ ^ 4) = (fun s => (‖ψ x s‖ ^ 2) ^ 2) := by funext s; ring
      rw [heq]; convert h using 1; ring
    have hρt := h1.fun_sub h2
    have hJx : HasDerivAt (fun y => 2 * (ψ_t_fn y t * star (ψ_x y t)).re)
        (2 * (ψ_xt * star (ψ_x x t) + ψ_t_fn x t * star ψ_xx).re) x :=
      (hasDerivAt_re_complex (hψ_xt_x.fun_mul (hasDerivAt_star_complex hψ_xx))).const_mul 2
    refine ⟨_, hρt, ?_⟩
    convert hJx using 1
    have hψxx_eq : ψ_xx = -(Complex.I * ψ_t_fn x t) - 2 * (ψ x t * star (ψ x t)) * ψ x t := by
      have hres : Complex.I * ψ_t_fn x t + ψ_xx + 2 * (ψ x t * star (ψ x t)) * ψ x t = 0 := hNLS
      linear_combination hres
    rw [hψxx_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  · rw [hψt_eq, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring

/-- **Fourth Zakharov–Shabat Higher-Order Integrable Conservation Law (1971, §2):**
Beyond mass, momentum, and energy (which exist for general non-integrable NLS equations),
integrability of the 1D focusing cubic NLS produces an infinite tower of higher-order local
conservation laws. The fourth density
`ρ₄ = Im(ψ̄_x ψ_xx) - 3 ‖ψ‖^2 Im(ψ̄ ψ_x)`
and fourth flux
`J₄ = Re(ψ̄_x ψ_xxx) - ‖ψ_xx‖^2 + 6 ‖ψ‖^2 ‖ψ_x‖^2 - 3 ‖ψ‖^2 Re(ψ̄ ψ_xx) - 2 ‖ψ‖^6`
satisfy the exact local continuity equation `∂_t ρ₄ = ∂_x J₄` along any smooth NLS solution. -/
theorem zs_conservation_fourth
    {ψ ψ_x ψ_xx ψ_xxx : ℝ → ℝ → ℂ} {ψ_t ψ_xt ψ_xxt ψ_xxxx : ℂ} {x t : ℝ}
    (hψ_t : HasDerivAt (fun s => ψ x s) ψ_t t)
    (hψ_xt : HasDerivAt (fun s => ψ_x x s) ψ_xt t)
    (hψ_xxt : HasDerivAt (fun s => ψ_xx x s) ψ_xxt t)
    (hψ_x : HasDerivAt (fun y => ψ y t) (ψ_x x t) x)
    (hψ_xx : HasDerivAt (fun y => ψ_x y t) (ψ_xx x t) x)
    (hψ_xxx : HasDerivAt (fun y => ψ_xx y t) (ψ_xxx x t) x)
    (hψ_xxxx : HasDerivAt (fun y => ψ_xxx y t) ψ_xxxx x)
    (hNLS : nlsResidual (ψ x t) ψ_t (ψ_xx x t) = 0)
    (hNLS_x : Complex.I * ψ_xt + ψ_xxx x t +
      2 * (2 * (ψ x t * star (ψ x t)) * ψ_x x t + (ψ x t) ^ 2 * star (ψ_x x t)) = 0)
    (hNLS_xx : Complex.I * ψ_xxt + ψ_xxxx +
      2 * (2 * (ψ x t * star (ψ x t)) * ψ_xx x t + (ψ x t) ^ 2 * star (ψ_xx x t) +
        2 * star (ψ x t) * (ψ_x x t) ^ 2 + 4 * ψ x t * (ψ_x x t * star (ψ_x x t))) = 0) :
    ∃ D : ℝ,
      HasDerivAt (fun s => (star (ψ_x x s) * ψ_xx x s).im -
        3 * ‖ψ x s‖ ^ 2 * (star (ψ x s) * ψ_x x s).im) D t ∧
      HasDerivAt (fun y =>
        (star (ψ_x y t) * ψ_xxx y t).re - ‖ψ_xx y t‖ ^ 2 +
          6 * ‖ψ y t‖ ^ 2 * ‖ψ_x y t‖ ^ 2 -
          3 * ‖ψ y t‖ ^ 2 * (star (ψ y t) * ψ_xx y t).re -
          2 * ‖ψ y t‖ ^ 6) D x := by
  -- Time derivative of ρ₄
  have ht1 : HasDerivAt (fun s => (star (ψ_x x s) * ψ_xx x s).im)
      ((star ψ_xt * ψ_xx x t + star (ψ_x x t) * ψ_xxt).im) t :=
    hasDerivAt_im_complex ((hasDerivAt_star_complex hψ_xt).fun_mul hψ_xxt)
  have ht2 : HasDerivAt (fun s => 3 * ‖ψ x s‖ ^ 2 * (star (ψ x s) * ψ_x x s).im)
      ((3 * (2 * (star (ψ x t) * ψ_t).re)) * (star (ψ x t) * ψ_x x t).im +
        (3 * ‖ψ x t‖ ^ 2) * (star ψ_t * ψ_x x t + star (ψ x t) * ψ_xt).im) t :=
    ((hasDerivAt_normSq_complex hψ_t).const_mul 3).fun_mul
      (hasDerivAt_im_complex ((hasDerivAt_star_complex hψ_t).fun_mul hψ_xt))
  have hρt := ht1.fun_sub ht2
  -- Space derivative of J₄
  have hx1 : HasDerivAt (fun y => (star (ψ_x y t) * ψ_xxx y t).re)
      ((star (ψ_xx x t) * ψ_xxx x t + star (ψ_x x t) * ψ_xxxx).re) x :=
    hasDerivAt_re_complex ((hasDerivAt_star_complex hψ_xx).fun_mul hψ_xxxx)
  have hx2 := hasDerivAt_normSq_complex hψ_xxx
  have hx3 : HasDerivAt (fun y => 6 * ‖ψ y t‖ ^ 2 * ‖ψ_x y t‖ ^ 2)
      ((6 * (2 * (star (ψ x t) * ψ_x x t).re)) * ‖ψ_x x t‖ ^ 2 +
        (6 * ‖ψ x t‖ ^ 2) * (2 * (star (ψ_x x t) * ψ_xx x t).re)) x :=
    ((hasDerivAt_normSq_complex hψ_x).const_mul 6).fun_mul (hasDerivAt_normSq_complex hψ_xx)
  have hx4 : HasDerivAt (fun y => 3 * ‖ψ y t‖ ^ 2 * (star (ψ y t) * ψ_xx y t).re)
      ((3 * (2 * (star (ψ x t) * ψ_x x t).re)) * (star (ψ x t) * ψ_xx x t).re +
        (3 * ‖ψ x t‖ ^ 2) * (star (ψ_x x t) * ψ_xx x t + star (ψ x t) * ψ_xxx x t).re) x :=
    ((hasDerivAt_normSq_complex hψ_x).const_mul 3).fun_mul
      (hasDerivAt_re_complex ((hasDerivAt_star_complex hψ_x).fun_mul hψ_xxx))
  have hx5 : HasDerivAt (fun y => 2 * ‖ψ y t‖ ^ 6)
      (12 * (‖ψ x t‖ ^ 2) ^ 2 * (star (ψ x t) * ψ_x x t).re) x := by
    have h := ((hasDerivAt_normSq_complex hψ_x).fun_pow 3).const_mul 2
    have heq : (fun y => 2 * ‖ψ y t‖ ^ 6) = (fun y => 2 * (‖ψ y t‖ ^ 2) ^ 3) := by funext y; ring
    rw [heq]; convert h using 1; ring
  have hJx := (((hx1.fun_sub hx2).fun_add hx3).fun_sub hx4).fun_sub hx5
  refine ⟨_, hρt, ?_⟩
  convert hJx using 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hψt_eq : ψ_t = Complex.I * ψ_xx x t + 2 * Complex.I * (ψ x t * star (ψ x t)) * ψ x t := by
    have hres : Complex.I * ψ_t + ψ_xx x t + 2 * (ψ x t * star (ψ x t)) * ψ x t = 0 := hNLS
    linear_combination -Complex.I * hres + ψ_t * hI2
  have hψxt_eq : ψ_xt = Complex.I * ψ_xxx x t +
      2 * Complex.I * (2 * (ψ x t * star (ψ x t)) * ψ_x x t +
        (ψ x t) ^ 2 * star (ψ_x x t)) := by
    linear_combination -Complex.I * hNLS_x + ψ_xt * hI2
  have hψxxt_eq : ψ_xxt = Complex.I * ψ_xxxx +
      2 * Complex.I * (2 * (ψ x t * star (ψ x t)) * ψ_xx x t +
        (ψ x t) ^ 2 * star (ψ_xx x t) +
        2 * star (ψ x t) * (ψ_x x t) ^ 2 +
        4 * ψ x t * (ψ_x x t * star (ψ_x x t))) := by
    linear_combination -Complex.I * hNLS_xx + ψ_xxt * hI2
  rw [hψt_eq, hψxt_eq, hψxxt_eq, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply,
    Complex.normSq_apply]
  simp only [Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.re_ofNat,
    Complex.im_ofNat, sq]
  ring

/-- **Global Conservation from Local Continuity Equation & Spatial Decay:**
If a conserved charge `Q(t) = ∫ ρ(x, t) dx` differentiates under the integral sign to
`∫ ρ_t(x, t) dx`, where `ρ_t(x, t) = ∂_x J(x, t)` and the flux `J(x, t) → 0` as `x → ±∞`,
then `dQ/dt = 0` (and hence `Q(t) = Q(0)` for all `t`). -/
theorem zs_global_conservation_law {ρ J J_x : ℝ → ℝ → ℝ}
    (hLeibniz : ∀ t, HasDerivAt (fun s => ∫ x : ℝ, ρ x s) (∫ x : ℝ, J_x x t) t)
    (hJ : ∀ t x, HasDerivAt (fun y => J y t) (J_x x t) x)
    (hint : ∀ t, Integrable (fun x => J_x x t))
    (hBot : ∀ t, Tendsto (fun x => J x t) atBot (𝓝 0))
    (hTop : ∀ t, Tendsto (fun x => J x t) atTop (𝓝 0)) :
    (∀ t, HasDerivAt (fun s => ∫ x : ℝ, ρ x s) 0 t) ∧
    (∀ t, (∫ x : ℝ, ρ x t) = ∫ x : ℝ, ρ x 0) := by
  have hd : ∀ t, HasDerivAt (fun s => ∫ x : ℝ, ρ x s) 0 t := by
    intro t
    have hzero := integral_deriv_eq_zero_of_tendsto_zero (hJ t) (hint t) (hBot t) (hTop t)
    rw [← hzero]
    exact hLeibniz t
  refine ⟨hd, fun t => ?_⟩
  exact is_const_of_deriv_eq_zero
    (fun s => (hd s).differentiableAt) (fun s => (hd s).deriv) t 0

/-- **Global Conservation of Mass (`∫ ‖ψ‖^2 dx = const`):** -/
theorem zs_global_mass_conserved {ψ ψ_x : ℝ → ℝ → ℂ} {ψ_t ψ_xx : ℝ → ℝ → ℂ}
    {ρ_t : ℝ → ℝ → ℝ}
    (hψ_t : ∀ x t, HasDerivAt (fun s => ψ x s) (ψ_t x t) t)
    (hψ_x : ∀ x t, HasDerivAt (fun y => ψ y t) (ψ_x x t) x)
    (hψ_xx : ∀ x t, HasDerivAt (fun y => ψ_x y t) (ψ_xx x t) x)
    (hNLS : ∀ x t, nlsResidual (ψ x t) (ψ_t x t) (ψ_xx x t) = 0)
    (hρt : ∀ x t, HasDerivAt (fun s => ‖ψ x s‖ ^ 2) (ρ_t x t) t)
    (hLeibniz : ∀ t, HasDerivAt (fun s => ∫ x : ℝ, ‖ψ x s‖ ^ 2) (∫ x : ℝ, ρ_t x t) t)
    (hint : ∀ t, Integrable (fun x => ρ_t x t))
    (hBot : ∀ t, Tendsto (fun x => 2 * (ψ x t * star (ψ_x x t)).im) atBot (𝓝 0))
    (hTop : ∀ t, Tendsto (fun x => 2 * (ψ x t * star (ψ_x x t)).im) atTop (𝓝 0)) :
    (∀ t, HasDerivAt (fun s => ∫ x : ℝ, ‖ψ x s‖ ^ 2) 0 t) ∧
    (∀ t, (∫ x : ℝ, ‖ψ x t‖ ^ 2) = ∫ x : ℝ, ‖ψ x 0‖ ^ 2) := by
  have hJ : ∀ t x, HasDerivAt (fun y => 2 * (ψ y t * star (ψ_x y t)).im) (ρ_t x t) x := by
    intro t x
    rcases zs_conservation_mass (hψ_t x t) (hψ_x x t) (hψ_xx x t) (hNLS x t) with ⟨D, hDt, hDx⟩
    rw [(hρt x t).unique hDt]
    exact hDx
  exact zs_global_conservation_law hLeibniz hJ hint hBot hTop

/-- **Global Conservation of Momentum (`∫ Im(ψ̄ ψ_x) dx = const`):** -/
theorem zs_global_momentum_conserved {ψ ψ_x ψ_xx : ℝ → ℝ → ℂ} {ψ_t ψ_xt ψ_xxx : ℝ → ℝ → ℂ}
    {ρ_t : ℝ → ℝ → ℝ}
    (hψ_t : ∀ x t, HasDerivAt (fun s => ψ x s) (ψ_t x t) t)
    (hψ_xt : ∀ x t, HasDerivAt (fun s => ψ_x x s) (ψ_xt x t) t)
    (hψ_x : ∀ x t, HasDerivAt (fun y => ψ y t) (ψ_x x t) x)
    (hψ_xx : ∀ x t, HasDerivAt (fun y => ψ_x y t) (ψ_xx x t) x)
    (hψ_xxx : ∀ x t, HasDerivAt (fun y => ψ_xx y t) (ψ_xxx x t) x)
    (hNLS : ∀ x t, nlsResidual (ψ x t) (ψ_t x t) (ψ_xx x t) = 0)
    (hNLS_x : ∀ x t, Complex.I * ψ_xt x t + ψ_xxx x t +
      2 * (2 * (ψ x t * star (ψ x t)) * ψ_x x t + (ψ x t) ^ 2 * star (ψ_x x t)) = 0)
    (hρt : ∀ x t, HasDerivAt (fun s => (star (ψ x s) * ψ_x x s).im) (ρ_t x t) t)
    (hLeibniz : ∀ t, HasDerivAt (fun s => ∫ x : ℝ, (star (ψ x s) * ψ_x x s).im)
      (∫ x : ℝ, ρ_t x t) t)
    (hint : ∀ t, Integrable (fun x => ρ_t x t))
    (hBot : ∀ t, Tendsto (fun x =>
      (star (ψ x t) * ψ_xx x t).re - ‖ψ_x x t‖ ^ 2 + ‖ψ x t‖ ^ 4) atBot (𝓝 0))
    (hTop : ∀ t, Tendsto (fun x =>
      (star (ψ x t) * ψ_xx x t).re - ‖ψ_x x t‖ ^ 2 + ‖ψ x t‖ ^ 4) atTop (𝓝 0)) :
    (∀ t, HasDerivAt (fun s => ∫ x : ℝ, (star (ψ x s) * ψ_x x s).im) 0 t) ∧
    (∀ t, (∫ x : ℝ, (star (ψ x t) * ψ_x x t).im) = ∫ x : ℝ, (star (ψ x 0) * ψ_x x 0).im) := by
  have hJ : ∀ t x, HasDerivAt (fun y =>
      (star (ψ y t) * ψ_xx y t).re - ‖ψ_x y t‖ ^ 2 + ‖ψ y t‖ ^ 4) (ρ_t x t) x := by
    intro t x
    rcases zs_conservation_momentum (hψ_t x t) (hψ_xt x t) (hψ_x x t) (hψ_xx x t)
      (hψ_xxx x t) (hNLS x t) (hNLS_x x t) with ⟨D, hDt, hDx⟩
    rw [(hρt x t).unique hDt]
    exact hDx
  exact zs_global_conservation_law hLeibniz hJ hint hBot hTop

/-- **Global Conservation of NLS Hamiltonian Energy (`∫ (‖ψ_x‖^2 - ‖ψ‖^4) dx = const`):** -/
theorem zs_global_energy_conserved {ψ ψ_x ψ_t : ℝ → ℝ → ℂ} {ψ_xt ψ_xx : ℝ → ℝ → ℂ}
    {ρ_t : ℝ → ℝ → ℝ}
    (hψ_t : ∀ x t, HasDerivAt (fun s => ψ x s) (ψ_t x t) t)
    (hψ_xt_t : ∀ x t, HasDerivAt (fun s => ψ_x x s) (ψ_xt x t) t)
    (hψ_xt_x : ∀ x t, HasDerivAt (fun y => ψ_t y t) (ψ_xt x t) x)
    (hψ_xx : ∀ x t, HasDerivAt (fun y => ψ_x y t) (ψ_xx x t) x)
    (hNLS : ∀ x t, nlsResidual (ψ x t) (ψ_t x t) (ψ_xx x t) = 0)
    (hρt : ∀ x t, HasDerivAt (fun s => ‖ψ_x x s‖ ^ 2 - ‖ψ x s‖ ^ 4) (ρ_t x t) t)
    (hLeibniz : ∀ t, HasDerivAt (fun s => ∫ x : ℝ, (‖ψ_x x s‖ ^ 2 - ‖ψ x s‖ ^ 4))
      (∫ x : ℝ, ρ_t x t) t)
    (hint : ∀ t, Integrable (fun x => ρ_t x t))
    (hBot : ∀ t, Tendsto (fun x => 2 * (ψ_t x t * star (ψ_x x t)).re) atBot (𝓝 0))
    (hTop : ∀ t, Tendsto (fun x => 2 * (ψ_t x t * star (ψ_x x t)).re) atTop (𝓝 0)) :
    (∀ t, HasDerivAt (fun s => ∫ x : ℝ, (‖ψ_x x s‖ ^ 2 - ‖ψ x s‖ ^ 4)) 0 t) ∧
    (∀ t, (∫ x : ℝ, (‖ψ_x x t‖ ^ 2 - ‖ψ x t‖ ^ 4)) =
      ∫ x : ℝ, (‖ψ_x x 0‖ ^ 2 - ‖ψ x 0‖ ^ 4)) := by
  have hJ : ∀ t x, HasDerivAt (fun y => 2 * (ψ_t y t * star (ψ_x y t)).re) (ρ_t x t) x := by
    intro t x
    rcases (zs_conservation_energy (hψ_t x t) (hψ_xt_t x t) (hψ_xt_x x t) (hψ_xx x t)
      (hNLS x t)).1 with ⟨D, hDt, hDx⟩
    rw [(hρt x t).unique hDt]
    exact hDx
  exact zs_global_conservation_law hLeibniz hJ hint hBot hTop

/-! ## Section 4: Exact 1-Soliton, Explicit Bound-State Eigenfunction & Trace Formulas (1971, §3) -/

/-- Exact pointwise predicate certifying that `ψ` solves the canonical Zakharov–Shabat focusing
cubic NLS `i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0` at `(x, t) ∈ ℝ^2` via genuine `HasDerivAt` witnesses. -/
def SolvesFocusingNLSAt (ψ : ℝ → ℝ → ℂ) (x t : ℝ) : Prop :=
  ∃ (ψ_t ψ_x ψ_xx : ℂ) (ψ_x_fn : ℝ → ℂ),
    HasDerivAt (fun s => ψ x s) ψ_t t ∧
    (∀ y, HasDerivAt (fun z => ψ z t) (ψ_x_fn y) y) ∧
    ψ_x_fn x = ψ_x ∧
    HasDerivAt ψ_x_fn ψ_xx x ∧
    nlsResidual (ψ x t) ψ_t ψ_xx = 0

/-- **Zakharov–Shabat 1-Soliton (1971, §3):**
For inverse width / amplitude `η > 0`, spectral real part `ξ` (soliton velocity `-4 ξ`), initial
position `x₀`, and initial phase `φ₀`:
`ψ(x, t) = 2 η sech(2 η (x - x₀ + 4 ξ t)) exp(i (-2 ξ x + 4 (η^2 - ξ^2) t + φ₀))`. -/
def zsSoliton (η ξ x₀ φ₀ x t : ℝ) : ℂ :=
  ((2 * η * sech (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) : ℂ) *
    Complex.exp (Complex.I * ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) : ℂ))

/-- Exact first spatial derivative `∂_x zsSoliton` of the Zakharov–Shabat 1-soliton. -/
def zsSolitonDerivX (η ξ x₀ φ₀ x t : ℝ) : ℂ :=
  let θ : ℝ := 2 * η * (x - x₀ + 4 * ξ * t)
  let φ : ℝ := -2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
  ((((-4 * η ^ 2 * sech θ * Real.tanh θ : ℝ) : ℂ) +
      Complex.I * ((-4 * η * ξ * sech θ : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (φ : ℂ)))

/-- Exact second spatial derivative `∂_{xx} zsSoliton` of the Zakharov–Shabat 1-soliton. -/
def zsSolitonDerivXX (η ξ x₀ φ₀ x t : ℝ) : ℂ :=
  let θ : ℝ := 2 * η * (x - x₀ + 4 * ξ * t)
  let φ : ℝ := -2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
  ((((8 * η * (η ^ 2 - ξ ^ 2) * sech θ - 16 * η ^ 3 * (sech θ) ^ 3 : ℝ) : ℂ) +
      Complex.I * ((16 * η ^ 2 * ξ * sech θ * Real.tanh θ : ℝ) : ℂ)) *
    Complex.exp (Complex.I * (φ : ℂ)))

/-- Exact intensity profile `‖zsSoliton η ξ x₀ φ₀ x t‖^2 = 4 η^2 sech^2(2 η (x - x₀ + 4 ξ t))`. -/
theorem zsSoliton_normSq (η ξ x₀ φ₀ x t : ℝ) :
    ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2 =
      4 * η ^ 2 * (sech (2 * η * (x - x₀ + 4 * ξ * t))) ^ 2 := by
  unfold zsSoliton
  rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
    Real.norm_eq_abs, sq_abs]
  ring

/-- `HasDerivAt` certificate for the first spatial derivative `zsSolitonDerivX`. -/
theorem zsSoliton_hasDerivAt_x (η ξ x₀ φ₀ x t : ℝ) :
    HasDerivAt (fun y => zsSoliton η ξ x₀ φ₀ y t) (zsSolitonDerivX η ξ x₀ φ₀ x t) x := by
  let θ : ℝ → ℝ := fun y => 2 * η * (y - x₀ + 4 * ξ * t)
  let φ : ℝ → ℝ := fun y => -2 * ξ * y + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
  have hθ : HasDerivAt θ (2 * η) x := by
    have h := (((hasDerivAt_id' x).sub_const x₀).add_const (4 * ξ * t)).const_mul (2 * η)
    convert h using 1; ring
  have hφ : HasDerivAt φ (-2 * ξ) x := by
    have h := (((hasDerivAt_id' x).const_mul (-2 * ξ)).add_const
      (4 * (η ^ 2 - ξ ^ 2) * t)).add_const φ₀
    convert h using 1; ring
  have hA : HasDerivAt (fun y => 2 * η * sech (θ y))
      (2 * η * (-(sech (θ x) * Real.tanh (θ x)) * (2 * η))) x :=
    (hasDerivAt_comp_fn hθ (hasDerivAt_sech (θ x))).const_mul (2 * η)
  have hE := hasDerivAt_cexp_I_mul_ofReal hφ
  have hprod := (hasDerivAt_ofReal_comp hA).fun_mul hE
  change HasDerivAt (fun y => ((2 * η * sech (θ y) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (φ y : ℂ))) _ x
  convert hprod using 1
  simp only [zsSolitonDerivX, θ, φ]
  let S : ℂ := (sech (2 * η * (x - x₀ + 4 * ξ * t)) : ℂ)
  let T : ℂ := (Real.tanh (2 * η * (x - x₀ + 4 * ξ * t)) : ℂ)
  let E : ℂ := Complex.exp (Complex.I * ((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀ : ℝ) : ℂ))
  change (((-4 * η ^ 2 * sech (2 * η * (x - x₀ + 4 * ξ * t)) *
      Real.tanh (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) : ℂ) +
      Complex.I * ((-4 * η * ξ * sech (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) : ℂ)) * E =
    ((2 * η * (-(sech (2 * η * (x - x₀ + 4 * ξ * t)) *
      Real.tanh (2 * η * (x - x₀ + 4 * ξ * t))) * (2 * η)) : ℝ) : ℂ) * E +
    ((2 * η * sech (2 * η * (x - x₀ + 4 * ξ * t)) : ℝ) : ℂ) *
      (Complex.I * ((-2 * ξ : ℝ) : ℂ) * E)
  simp only [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow, Complex.ofReal_ofNat]
  ring

/-- `HasDerivAt` certificate for the second spatial derivative `zsSolitonDerivXX`. -/
theorem zsSoliton_hasDerivAt_xx (η ξ x₀ φ₀ x t : ℝ) :
    HasDerivAt (fun y => zsSolitonDerivX η ξ x₀ φ₀ y t) (zsSolitonDerivXX η ξ x₀ φ₀ x t) x := by
  let θ : ℝ → ℝ := fun y => 2 * η * (y - x₀ + 4 * ξ * t)
  let φ : ℝ → ℝ := fun y => -2 * ξ * y + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
  have hθ : HasDerivAt θ (2 * η) x := by
    have h := (((hasDerivAt_id' x).sub_const x₀).add_const (4 * ξ * t)).const_mul (2 * η)
    convert h using 1; ring
  have hφ : HasDerivAt φ (-2 * ξ) x := by
    have h := (((hasDerivAt_id' x).const_mul (-2 * ξ)).add_const
      (4 * (η ^ 2 - ξ ^ 2) * t)).add_const φ₀
    convert h using 1; ring
  have hRe : HasDerivAt (fun y => -4 * η ^ 2 * sech (θ y) * Real.tanh (θ y))
      (8 * η ^ 3 * (sech (θ x) * (1 - 2 * (sech (θ x)) ^ 2))) x := by
    have h := (hasDerivAt_comp_fn hθ (hasDerivAt_neg_sech_mul_tanh (θ x))).const_mul (4 * η ^ 2)
    have hfn : (fun y => -4 * η ^ 2 * sech (θ y) * Real.tanh (θ y)) =
        (fun y => 4 * η ^ 2 * -(sech (θ y) * Real.tanh (θ y))) := by funext y; ring
    rw [hfn]; convert h using 1; ring
  have hIm : HasDerivAt (fun y => -4 * η * ξ * sech (θ y))
      (8 * η ^ 2 * ξ * sech (θ x) * Real.tanh (θ x)) x := by
    have h := (hasDerivAt_comp_fn hθ (hasDerivAt_sech (θ x))).const_mul (-4 * η * ξ)
    convert h using 1; ring
  have hC : HasDerivAt (fun y =>
      ((-4 * η ^ 2 * sech (θ y) * Real.tanh (θ y) : ℝ) : ℂ) +
        Complex.I * ((-4 * η * ξ * sech (θ y) : ℝ) : ℂ))
      (((8 * η ^ 3 * (sech (θ x) * (1 - 2 * (sech (θ x)) ^ 2)) : ℝ) : ℂ) +
        Complex.I * ((8 * η ^ 2 * ξ * sech (θ x) * Real.tanh (θ x) : ℝ) : ℂ)) x :=
    (hasDerivAt_ofReal_comp hRe).fun_add ((hasDerivAt_ofReal_comp hIm).const_mul Complex.I)
  have hE := hasDerivAt_cexp_I_mul_ofReal hφ
  have hprod := hC.fun_mul hE
  change HasDerivAt (fun y =>
      (((-4 * η ^ 2 * sech (θ y) * Real.tanh (θ y) : ℝ) : ℂ) +
        Complex.I * ((-4 * η * ξ * sech (θ y) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (φ y : ℂ))) _ x
  convert hprod using 1
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  set E : ℂ := Complex.exp (Complex.I * ((φ x : ℝ) : ℂ))
  have hxx : zsSolitonDerivXX η ξ x₀ φ₀ x t =
      (((8 * η * (η ^ 2 - ξ ^ 2) * sech (θ x) - 16 * η ^ 3 * (sech (θ x)) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((16 * η ^ 2 * ξ * sech (θ x) * Real.tanh (θ x) : ℝ) : ℂ)) * E := rfl
  rw [hxx]
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one]
  linear_combination -(8 * (η : ℂ) * (ξ : ℂ) ^ 2 * (sech (θ x) : ℂ) * E) * hI2

/-- **Zakharov–Shabat (1971, §3) Exact 1-Soliton Solution:**
For all parameters `η, ξ, x₀, φ₀ ∈ ℝ`, `zsSoliton η ξ x₀ φ₀` satisfies the focusing cubic NLS
`i ψ_t + ψ_xx + 2 |ψ|^2 ψ = 0` everywhere in `ℝ^2` via genuine `HasDerivAt` certificates. -/
theorem zsSoliton_solves_nls (η ξ x₀ φ₀ x t : ℝ) :
    SolvesFocusingNLSAt (zsSoliton η ξ x₀ φ₀) x t := by
  let θ : ℝ → ℝ := fun s => 2 * η * (x - x₀ + 4 * ξ * s)
  let φ : ℝ → ℝ := fun s => -2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * s + φ₀
  have hθ_t : HasDerivAt θ (8 * η * ξ) t := by
    have h := ((((hasDerivAt_id' t).const_mul (4 * ξ)).const_add (x - x₀)).const_mul (2 * η))
    convert h using 1; ring
  have hφ_t : HasDerivAt φ (4 * (η ^ 2 - ξ ^ 2)) t := by
    have h := (((hasDerivAt_id' t).const_mul (4 * (η ^ 2 - ξ ^ 2))).const_add (-2 * ξ * x)).add_const φ₀
    convert h using 1; ring
  have hA_t : HasDerivAt (fun s => 2 * η * sech (θ s))
      (-16 * η ^ 2 * ξ * sech (θ t) * Real.tanh (θ t)) t := by
    have h := (hasDerivAt_comp_fn hθ_t (hasDerivAt_sech (θ t))).const_mul (2 * η)
    convert h using 1; ring
  have hE_t := hasDerivAt_cexp_I_mul_ofReal hφ_t
  let ψ_t : ℂ :=
    ((((-16 * η ^ 2 * ξ * sech (θ t) * Real.tanh (θ t) : ℝ) : ℂ) +
        Complex.I * ((8 * η * (η ^ 2 - ξ ^ 2) * sech (θ t) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (φ t : ℂ)))
  have hψ_t : HasDerivAt (fun s => zsSoliton η ξ x₀ φ₀ x s) ψ_t t := by
    have h := (hasDerivAt_ofReal_comp hA_t).fun_mul hE_t
    change HasDerivAt (fun s => ((2 * η * sech (θ s) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (φ s : ℂ))) _ t
    convert h using 1
    simp only [ψ_t, θ, φ, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
      Complex.ofReal_pow, Complex.ofReal_ofNat]
    ring
  refine ⟨ψ_t, zsSolitonDerivX η ξ x₀ φ₀ x t, zsSolitonDerivXX η ξ x₀ φ₀ x t,
    fun y => zsSolitonDerivX η ξ x₀ φ₀ y t, hψ_t,
    fun y => zsSoliton_hasDerivAt_x η ξ x₀ φ₀ y t, rfl,
    zsSoliton_hasDerivAt_xx η ξ x₀ φ₀ x t, ?_⟩
  unfold nlsResidual
  rw [mul_star_self_eq_normSq, zsSoliton_normSq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  let E : ℂ := Complex.exp (Complex.I * ((φ t : ℝ) : ℂ))
  have hsol : zsSoliton η ξ x₀ φ₀ x t = ((2 * η * sech (θ t) : ℝ) : ℂ) * E := rfl
  have hxx : zsSolitonDerivXX η ξ x₀ φ₀ x t =
      (((8 * η * (η ^ 2 - ξ ^ 2) * sech (θ t) - 16 * η ^ 3 * (sech (θ t)) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((16 * η ^ 2 * ξ * sech (θ t) * Real.tanh (θ t) : ℝ) : ℂ)) * E := rfl
  have hpt : ψ_t = (((-16 * η ^ 2 * ξ * sech (θ t) * Real.tanh (θ t) : ℝ) : ℂ) +
      Complex.I * ((8 * η * (η ^ 2 - ξ ^ 2) * sech (θ t) : ℝ) : ℂ)) * E := rfl
  rw [hsol, hxx, hpt]
  change Complex.I * _ + _ + 2 * ((4 * η ^ 2 * (sech (θ t)) ^ 2 : ℝ) : ℂ) * _ = 0
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination (8 * (η : ℂ) * ((η : ℂ) ^ 2 - (ξ : ℂ) ^ 2) * (sech (θ t) : ℂ) * E) * hI2

/-- **Explicit $L^2$ Bound-State Eigenfunction of the 1-Soliton at `λ = ξ + i η` (1971, §3):**
With `θ = 2 η (x - x₀ + 4 ξ t)` and `φ = -2 ξ x + 4 (η^2 - ξ^2) t + φ₀`,
`v(x, t) = (e^{-θ/2} sech(θ) e^{i φ/2}, -e^{θ/2} sech(θ) e^{-i φ/2})`. -/
def zsSolitonBoundState (η ξ x₀ φ₀ x t : ℝ) : Fin 2 → ℂ :=
  let θ := 2 * η * (x - x₀ + 4 * ξ * t)
  let φ := -2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
  ![((Real.exp (-(θ / 2)) * sech θ : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ / 2 : ℝ) : ℂ)),
    -((Real.exp (θ / 2) * sech θ : ℝ) : ℂ) * Complex.exp (-(Complex.I * ((φ / 2 : ℝ) : ℂ)))]

/-- **Zakharov–Shabat (1971, §3) Exact 1-Soliton Bound State & $L^2$ Norm:**
At the discrete eigenvalue `λ = ξ + i η` (`Im(λ) = η > 0`), `v = zsSolitonBoundState η ξ x₀ φ₀`
simultaneously satisfies:
1. the spatial spectral problem `v_x = zsU (ξ + i η) ψ *ᵥ v` everywhere in `ℝ^2`,
2. the temporal Lax evolution `v_t = zsV (ξ + i η) ψ ψ_x *ᵥ v` everywhere in `ℝ^2`,
3. exact finite `L^2` norm `∫ (‖v₀‖^2 + ‖v₁‖^2) dx = π / η` (so the rescaled eigenfunction
   `(1 / √π) • v` has exact `L^2` norm squared `1 / η`), and
4. exact spinor component equipartition `∫ ‖v₀‖^2 dx = ∫ ‖v₁‖^2 dx = π / (2 η)`. -/
theorem zs_1soliton_bound_state {η : ℝ} (hη : 0 < η) (ξ x₀ φ₀ : ℝ) :
    let lam : ℂ := (ξ : ℂ) + Complex.I * (η : ℂ)
    let v := zsSolitonBoundState η ξ x₀ φ₀
    (∀ x t, ∀ i : Fin 2,
      HasDerivAt (fun y => v y t i) ((zsU lam (zsSoliton η ξ x₀ φ₀ x t) *ᵥ v x t) i) x) ∧
    (∀ x t, ∀ i : Fin 2,
      HasDerivAt (fun s => v x s i)
        ((zsV lam (zsSoliton η ξ x₀ φ₀ x t) (zsSolitonDerivX η ξ x₀ φ₀ x t) *ᵥ v x t) i) t) ∧
    (∀ t, ∫ x : ℝ, (‖v x t 0‖ ^ 2 + ‖v x t 1‖ ^ 2) = Real.pi / η) ∧
    (∀ t, ∫ x : ℝ, (‖((Real.sqrt Real.pi)⁻¹ : ℂ) * v x t 0‖ ^ 2 +
        ‖((Real.sqrt Real.pi)⁻¹ : ℂ) * v x t 1‖ ^ 2) = 1 / η) ∧
    (∀ t, (∫ x : ℝ, ‖v x t 0‖ ^ 2) = Real.pi / (2 * η) ∧
      (∫ x : ℝ, ‖v x t 1‖ ^ 2) = Real.pi / (2 * η)) := by
  intro lam v
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  have hstarI : star Complex.I = -Complex.I := by simp
  -- Useful exponential identities for e^{±θ/2} and e^{±i φ/2}
  have hexp_half_add : ∀ a : ℝ, Real.exp (-(a / 2)) * Real.exp a = Real.exp (a / 2) := fun a => by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_half_sub : ∀ a : ℝ, Real.exp (a / 2) * Real.exp (-a) = Real.exp (-(a / 2)) := fun a => by
    rw [← Real.exp_add]; congr 1; ring
  have hcexp_phi_pos : ∀ a : ℝ,
      Complex.exp (Complex.I * (a : ℂ)) * Complex.exp (-(Complex.I * ((a / 2 : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ)) := fun a => by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hcexp_phi_neg : ∀ a : ℝ,
      star (Complex.exp (Complex.I * (a : ℂ))) * Complex.exp (Complex.I * ((a / 2 : ℝ) : ℂ)) =
        Complex.exp (-(Complex.I * ((a / 2 : ℝ) : ℂ))) := fun a => by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcexp_star : ∀ a : ℝ,
      star (Complex.exp (Complex.I * (a : ℂ))) = Complex.exp (-(Complex.I * (a : ℂ))) := fun a => by
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1; ring
  -- Part 1: Spatial spectral equation v_x = zsU lam ψ *ᵥ v
  have hvx : ∀ x t, ∀ i : Fin 2,
      HasDerivAt (fun y => v y t i) ((zsU lam (zsSoliton η ξ x₀ φ₀ x t) *ᵥ v x t) i) x := by
    intro x t i
    let θ : ℝ → ℝ := fun y => 2 * η * (y - x₀ + 4 * ξ * t)
    let φ : ℝ → ℝ := fun y => -2 * ξ * y + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
    have hθ : HasDerivAt θ (2 * η) x := by
      convert (((hasDerivAt_id' x).sub_const x₀).add_const (4 * ξ * t)).const_mul (2 * η) using 1
      ring
    have hφ : HasDerivAt (fun y => φ y / 2) (-ξ) x := by
      have h := ((((hasDerivAt_id' x).const_mul (-2 * ξ)).add_const
        (4 * (η ^ 2 - ξ ^ 2) * t)).add_const φ₀).div_const 2
      convert h using 1; ring
    match i with
    | 0 =>
      have hf : HasDerivAt (fun y => Real.exp (-(θ y / 2)) * sech (θ y))
          (Real.exp (-(θ x / 2)) * sech (θ x) * (-η - 2 * η * Real.tanh (θ x))) x := by
        have h1 : HasDerivAt (fun y => Real.exp (-(θ y / 2)))
            (Real.exp (-(θ x / 2)) * (-η)) x := by
          have h := ((hθ.div_const 2).fun_neg).exp
          convert h using 1; ring
        have h2 : HasDerivAt (fun y => sech (θ y)) (-(sech (θ x) * Real.tanh (θ x)) * (2 * η)) x :=
          hasDerivAt_comp_fn hθ (hasDerivAt_sech (θ x))
        convert h1.fun_mul h2 using 1; ring
      have hprod := (hasDerivAt_ofReal_comp hf).fun_mul (hasDerivAt_cexp_I_mul_ofReal hφ)
      change HasDerivAt (fun y => ((Real.exp (-(θ y / 2)) * sech (θ y) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((φ y / 2 : ℝ) : ℂ))) _ x
      convert hprod using 1
      simp only [zsU, zsSoliton, v, zsSolitonBoundState, lam, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      have hmul : Complex.exp (Complex.I * (φ x : ℂ)) *
          Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ))) =
            Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ)) := hcexp_phi_pos (φ x)
      have ht : Real.tanh (θ x) = Real.exp (θ x) * sech (θ x) - 1 := by
        linarith [exp_mul_sech (θ x)]
      have he : Real.exp (-(θ x / 2)) * Real.exp (θ x) = Real.exp (θ x / 2) :=
        hexp_half_add (θ x)
      symm
      calc
        ((Real.exp (-(θ x / 2)) * sech (θ x) * (-η - 2 * η * Real.tanh (θ x)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ)) +
          ((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ) *
            (Complex.I * ((-ξ : ℝ) : ℂ) * Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ)))
          = (((Real.exp (-(θ x / 2)) * sech (θ x) *
                (η - 2 * η * (Real.exp (θ x) * sech (θ x))) : ℝ) : ℂ) -
              Complex.I * (ξ : ℂ) * ((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ)) := by
            rw [ht]; push_cast; ring
        _ = ((((η : ℂ) - Complex.I * (ξ : ℂ)) * ((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ)) -
              ((2 * η * sech (θ x) : ℝ) : ℂ) * ((Real.exp (θ x / 2) * sech (θ x) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ)) := by
            have hre : Real.exp (-(θ x / 2)) * sech (θ x) *
                (η - 2 * η * (Real.exp (θ x) * sech (θ x))) =
                η * (Real.exp (-(θ x / 2)) * sech (θ x)) -
                (2 * η * sech (θ x)) * (Real.exp (θ x / 2) * sech (θ x)) := by
              rw [← he]; ring
            rw [hre]; push_cast; ring
        _ = (-Complex.I * ((ξ : ℂ) + Complex.I * (η : ℂ))) *
              (((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ))) +
            (((2 * η * sech (θ x) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ x : ℂ))) *
              (-((Real.exp (θ x / 2) * sech (θ x) : ℝ) : ℂ) *
                Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ)))) := by
            linear_combination
              ((2 * η * sech (θ x) : ℝ) : ℂ) * ((Real.exp (θ x / 2) * sech (θ x) : ℝ) : ℂ) *
                hmul +
              (η : ℂ) * ((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ)) * hI2
    | 1 =>
      have hg : HasDerivAt (fun y => -(Real.exp (θ y / 2) * sech (θ y)))
          (Real.exp (θ x / 2) * sech (θ x) * (-η + 2 * η * Real.tanh (θ x))) x := by
        have h1 : HasDerivAt (fun y => Real.exp (θ y / 2))
            (Real.exp (θ x / 2) * η) x := by
          have h := (hθ.div_const 2).exp
          convert h using 1; ring
        have h2 : HasDerivAt (fun y => sech (θ y)) (-(sech (θ x) * Real.tanh (θ x)) * (2 * η)) x :=
          hasDerivAt_comp_fn hθ (hasDerivAt_sech (θ x))
        convert (h1.fun_mul h2).fun_neg using 1; ring
      have hprod := (hasDerivAt_ofReal_comp hg).fun_mul (hasDerivAt_cexp_neg_I_mul_ofReal hφ)
      have hfn : (fun y => v y t 1) = (fun y =>
          ((-(Real.exp (θ y / 2) * sech (θ y)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((φ y / 2 : ℝ) : ℂ)))) := by
        funext y; simp [v, zsSolitonBoundState, θ, φ]
      rw [hfn]
      convert hprod using 1
      simp only [zsU, zsSoliton, v, zsSolitonBoundState, lam, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue, star_mul',
        Complex.star_def, Complex.conj_ofReal]
      have hmul : star (Complex.exp (Complex.I * (φ x : ℂ))) *
          Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ)) =
            Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ))) := hcexp_phi_neg (φ x)
      rw [Complex.star_def] at hmul
      have ht : Real.tanh (θ x) = 1 - Real.exp (-(θ x)) * sech (θ x) := by
        linarith [exp_neg_mul_sech (θ x)]
      have he : Real.exp (θ x / 2) * Real.exp (-(θ x)) = Real.exp (-(θ x / 2)) :=
        hexp_half_sub (θ x)
      symm
      calc
        ((Real.exp (θ x / 2) * sech (θ x) * (-η + 2 * η * Real.tanh (θ x)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ))) +
          ((-(Real.exp (θ x / 2) * sech (θ x)) : ℝ) : ℂ) *
            (-(Complex.I * ((-ξ : ℝ) : ℂ)) * Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ))))
          = (((Real.exp (θ x / 2) * sech (θ x) *
                (η - 2 * η * (Real.exp (-(θ x)) * sech (θ x))) : ℝ) : ℂ) -
              Complex.I * (ξ : ℂ) * ((Real.exp (θ x / 2) * sech (θ x) : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ))) := by
            rw [ht]; push_cast; ring
        _ = (-((2 * η * sech (θ x) : ℝ) : ℂ) * ((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ) +
              ((η : ℂ) - Complex.I * (ξ : ℂ)) * ((Real.exp (θ x / 2) * sech (θ x) : ℝ) : ℂ)) *
              Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ))) := by
            have hre : Real.exp (θ x / 2) * sech (θ x) *
                (η - 2 * η * (Real.exp (-(θ x)) * sech (θ x))) =
                -(2 * η * sech (θ x)) * (Real.exp (-(θ x / 2)) * sech (θ x)) +
                η * (Real.exp (θ x / 2) * sech (θ x)) := by
              rw [← he]; ring
            rw [hre]; push_cast; ring
        _ = -(((2 * η * sech (θ x) : ℝ) : ℂ) *
              (starRingEnd ℂ) (Complex.exp (Complex.I * (φ x : ℂ)))) *
              (((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ) *
                Complex.exp (Complex.I * ((φ x / 2 : ℝ) : ℂ))) +
            (Complex.I * ((ξ : ℂ) + Complex.I * (η : ℂ))) *
              (-((Real.exp (θ x / 2) * sech (θ x) : ℝ) : ℂ) *
                Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ)))) := by
            linear_combination
              ((2 * η * sech (θ x) : ℝ) : ℂ) *
                ((Real.exp (-(θ x / 2)) * sech (θ x) : ℝ) : ℂ) * hmul +
              (η : ℂ) * ((Real.exp (θ x / 2) * sech (θ x) : ℝ) : ℂ) *
                Complex.exp (-(Complex.I * ((φ x / 2 : ℝ) : ℂ))) * hI2
  -- Part 2: Temporal Lax evolution v_t = zsV lam ψ ψ_x *ᵥ v
  have hvt : ∀ x t, ∀ i : Fin 2,
      HasDerivAt (fun s => v x s i)
        ((zsV lam (zsSoliton η ξ x₀ φ₀ x t) (zsSolitonDerivX η ξ x₀ φ₀ x t) *ᵥ v x t) i) t := by
    intro x t i
    let θ : ℝ → ℝ := fun s => 2 * η * (x - x₀ + 4 * ξ * s)
    let φ : ℝ → ℝ := fun s => -2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * s + φ₀
    have hθ : HasDerivAt θ (8 * η * ξ) t := by
      convert ((((hasDerivAt_id' t).const_mul (4 * ξ)).const_add (x - x₀)).const_mul (2 * η)) using 1
      ring
    have hφ : HasDerivAt (fun s => φ s / 2) (2 * (η ^ 2 - ξ ^ 2)) t := by
      have h := ((((hasDerivAt_id' t).const_mul (4 * (η ^ 2 - ξ ^ 2))).const_add
        (-2 * ξ * x)).add_const φ₀).div_const 2
      convert h using 1; ring
    match i with
    | 0 =>
      have hf : HasDerivAt (fun s => Real.exp (-(θ s / 2)) * sech (θ s))
          (Real.exp (-(θ t / 2)) * sech (θ t) * (-4 * η * ξ - 8 * η * ξ * Real.tanh (θ t))) t := by
        have h1 : HasDerivAt (fun s => Real.exp (-(θ s / 2)))
            (Real.exp (-(θ t / 2)) * (-4 * η * ξ)) t := by
          convert ((hθ.div_const 2).fun_neg).exp using 1; ring
        have h2 : HasDerivAt (fun s => sech (θ s))
            (-(sech (θ t) * Real.tanh (θ t)) * (8 * η * ξ)) t :=
          hasDerivAt_comp_fn hθ (hasDerivAt_sech (θ t))
        convert h1.fun_mul h2 using 1; ring
      have hprod := (hasDerivAt_ofReal_comp hf).fun_mul (hasDerivAt_cexp_I_mul_ofReal hφ)
      change HasDerivAt (fun s => ((Real.exp (-(θ s / 2)) * sech (θ s) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((φ s / 2 : ℝ) : ℂ))) _ t
      convert hprod using 1
      simp only [zsV, zsSoliton, zsSolitonDerivX, v, zsSolitonBoundState, lam, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      have hnorm : ((2 * η * sech (θ t) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)) *
          star (((2 * η * sech (θ t) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) =
            ((4 * η ^ 2 * (sech (θ t)) ^ 2 : ℝ) : ℂ) := by
        rw [mul_star_self_eq_normSq]
        have h := zsSoliton_normSq η ξ x₀ φ₀ x t
        unfold zsSoliton at h
        rw [h]
      have hmul : Complex.exp (Complex.I * (φ t : ℂ)) *
          Complex.exp (-(Complex.I * ((φ t / 2 : ℝ) : ℂ))) =
            Complex.exp (Complex.I * ((φ t / 2 : ℝ) : ℂ)) := hcexp_phi_pos (φ t)
      have h1sub : 1 - Real.tanh (θ t) = Real.exp (-(θ t)) * sech (θ t) :=
        (exp_neg_mul_sech (θ t)).symm
      have h1add : 1 + Real.tanh (θ t) = Real.exp (θ t) * sech (θ t) :=
        (exp_mul_sech (θ t)).symm
      have he1 : Real.exp (-(θ t / 2)) * Real.exp (θ t) = Real.exp (θ t / 2) :=
        hexp_half_add (θ t)
      have he2 : Real.exp (θ t / 2) * Real.exp (-(θ t)) = Real.exp (-(θ t / 2)) :=
        hexp_half_sub (θ t)
      have hre_alg :
          Real.exp (-(θ t / 2)) * sech (θ t) * (-4 * η * ξ - 8 * η * ξ * Real.tanh (θ t)) =
            4 * ξ * η * (Real.exp (-(θ t / 2)) * sech (θ t)) -
            8 * ξ * η * sech (θ t) * (Real.exp (θ t / 2) * sech (θ t)) := by
        have hT : Real.tanh (θ t) = Real.exp (θ t) * sech (θ t) - 1 := by linarith [h1add]
        rw [hT, ← he1]; ring
      have him_alg :
          4 * η ^ 2 * (sech (θ t)) ^ 2 * (Real.exp (-(θ t / 2)) * sech (θ t)) -
            4 * η ^ 2 * sech (θ t) * (1 - Real.tanh (θ t)) * (Real.exp (θ t / 2) * sech (θ t)) =
            0 := by
        rw [h1sub, ← he2]; ring
      rw [mul_assoc Complex.I, hnorm]
      have hre_c :
          ((Real.exp (-(θ t / 2)) * sech (θ t) *
              (-4 * η * ξ - 8 * η * ξ * Real.tanh (θ t)) : ℝ) : ℂ) =
            ((4 * ξ * η * (Real.exp (-(θ t / 2)) * sech (θ t)) -
              8 * ξ * η * sech (θ t) * (Real.exp (θ t / 2) * sech (θ t)) : ℝ) : ℂ) := by
        exact_mod_cast hre_alg
      have him_c :
          ((4 * η ^ 2 * (sech (θ t)) ^ 2 * (Real.exp (-(θ t / 2)) * sech (θ t)) -
            4 * η ^ 2 * sech (θ t) * (1 - Real.tanh (θ t)) *
              (Real.exp (θ t / 2) * sech (θ t)) : ℝ) : ℂ) = 0 := by
        exact_mod_cast him_alg
      rw [hre_c]
      set E_phi : ℂ := Complex.exp (Complex.I * ((φ t : ℝ) : ℂ))
      set E : ℂ := Complex.exp (Complex.I * ((φ t / 2 : ℝ) : ℂ))
      set Em : ℂ := Complex.exp (-(Complex.I * ((φ t / 2 : ℝ) : ℂ)))
      have hmul' : E_phi * Em = E := hmul
      change (-2 * Complex.I * ((ξ : ℂ) + Complex.I * (η : ℂ)) ^ 2 +
            Complex.I * ((4 * η ^ 2 * (sech (θ t)) ^ 2 : ℝ) : ℂ)) *
          (((Real.exp (-(θ t / 2)) * sech (θ t) : ℝ) : ℂ) * E) +
          (2 * ((ξ : ℂ) + Complex.I * (η : ℂ)) * (((2 * η * sech (θ t) : ℝ) : ℂ) * E_phi) +
            Complex.I * ((((-4 * η ^ 2 * sech (θ t) * Real.tanh (θ t) : ℝ) : ℂ) +
              Complex.I * ((-4 * η * ξ * sech (θ t) : ℝ) : ℂ)) * E_phi)) *
          (-((Real.exp (θ t / 2) * sech (θ t) : ℝ) : ℂ) * Em) =
        ((4 * ξ * η * (Real.exp (-(θ t / 2)) * sech (θ t)) -
          8 * ξ * η * sech (θ t) * (Real.exp (θ t / 2) * sech (θ t)) : ℝ) : ℂ) * E +
        ((Real.exp (-(θ t / 2)) * sech (θ t) : ℝ) : ℂ) *
          (Complex.I * ((2 * (η ^ 2 - ξ ^ 2) : ℝ) : ℂ) * E)
      simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] at him_c ⊢
      linear_combination
        (Complex.I * E) * him_c +
        (-2 * Complex.I * (η : ℂ) ^ 2 * (Real.exp (-(θ t / 2)) : ℂ) * (sech (θ t) : ℂ) * E -
          4 * (ξ : ℂ) * (η : ℂ) * (Real.exp (-(θ t / 2)) : ℂ) * (sech (θ t) : ℂ) * E +
          4 * (ξ : ℂ) * (η : ℂ) * (sech (θ t) : ℂ) ^ 2 * (Real.exp (θ t / 2) : ℂ) * E) *
          hI2 +
        (-4 * (ξ : ℂ) * (η : ℂ) * (sech (θ t) : ℂ) ^ 2 * (Real.exp (θ t / 2) : ℂ) -
          4 * Complex.I * (η : ℂ) ^ 2 * (sech (θ t) : ℂ) ^ 2 * (Real.exp (θ t / 2) : ℂ) +
          4 * Complex.I * (η : ℂ) ^ 2 * (sech (θ t) : ℂ) ^ 2 * (Real.tanh (θ t) : ℂ) *
            (Real.exp (θ t / 2) : ℂ) +
          4 * (ξ : ℂ) * (η : ℂ) * (sech (θ t) : ℂ) ^ 2 * (Real.exp (θ t / 2) : ℂ) *
            Complex.I ^ 2) * hmul'
    | 1 =>
      have hg : HasDerivAt (fun s => -(Real.exp (θ s / 2) * sech (θ s)))
          (Real.exp (θ t / 2) * sech (θ t) * (-4 * η * ξ + 8 * η * ξ * Real.tanh (θ t))) t := by
        have h1 : HasDerivAt (fun s => Real.exp (θ s / 2))
            (Real.exp (θ t / 2) * (4 * η * ξ)) t := by
          convert (hθ.div_const 2).exp using 1; ring
        have h2 : HasDerivAt (fun s => sech (θ s))
            (-(sech (θ t) * Real.tanh (θ t)) * (8 * η * ξ)) t :=
          hasDerivAt_comp_fn hθ (hasDerivAt_sech (θ t))
        convert (h1.fun_mul h2).fun_neg using 1; ring
      have hprod := (hasDerivAt_ofReal_comp hg).fun_mul (hasDerivAt_cexp_neg_I_mul_ofReal hφ)
      have hfn : (fun s => v x s 1) = (fun s =>
          ((-(Real.exp (θ s / 2) * sech (θ s)) : ℝ) : ℂ) *
            Complex.exp (-(Complex.I * ((φ s / 2 : ℝ) : ℂ)))) := by
        funext s; simp [v, zsSolitonBoundState, θ, φ]
      rw [hfn]
      convert hprod using 1
      simp only [zsV, zsSoliton, zsSolitonDerivX, v, zsSolitonBoundState, lam, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
      have hnorm : ((2 * η * sech (θ t) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ t : ℂ)) *
          star (((2 * η * sech (θ t) : ℝ) : ℂ) * Complex.exp (Complex.I * (φ t : ℂ))) =
            ((4 * η ^ 2 * (sech (θ t)) ^ 2 : ℝ) : ℂ) := by
        rw [mul_star_self_eq_normSq]
        have h := zsSoliton_normSq η ξ x₀ φ₀ x t
        unfold zsSoliton at h
        rw [h]
      have hmul : star (Complex.exp (Complex.I * (φ t : ℂ))) *
          Complex.exp (Complex.I * ((φ t / 2 : ℝ) : ℂ)) =
            Complex.exp (-(Complex.I * ((φ t / 2 : ℝ) : ℂ))) := hcexp_phi_neg (φ t)
      have h1sub : 1 - Real.tanh (θ t) = Real.exp (-(θ t)) * sech (θ t) :=
        (exp_neg_mul_sech (θ t)).symm
      have h1add : 1 + Real.tanh (θ t) = Real.exp (θ t) * sech (θ t) :=
        (exp_mul_sech (θ t)).symm
      have he1 : Real.exp (-(θ t / 2)) * Real.exp (θ t) = Real.exp (θ t / 2) :=
        hexp_half_add (θ t)
      have he2 : Real.exp (θ t / 2) * Real.exp (-(θ t)) = Real.exp (-(θ t / 2)) :=
        hexp_half_sub (θ t)
      have hre_alg :
          Real.exp (θ t / 2) * sech (θ t) * (-4 * η * ξ + 8 * η * ξ * Real.tanh (θ t)) =
            4 * ξ * η * (Real.exp (θ t / 2) * sech (θ t)) -
            8 * ξ * η * sech (θ t) * (Real.exp (-(θ t / 2)) * sech (θ t)) := by
        have hT : Real.tanh (θ t) = 1 - Real.exp (-(θ t)) * sech (θ t) := by linarith [h1sub]
        rw [hT, ← he2]; ring
      have him_alg :
          4 * η ^ 2 * (sech (θ t)) ^ 2 * (Real.exp (θ t / 2) * sech (θ t)) -
            4 * η ^ 2 * sech (θ t) * (1 + Real.tanh (θ t)) *
              (Real.exp (-(θ t / 2)) * sech (θ t)) = 0 := by
        rw [h1add, ← he1]; ring
      rw [mul_assoc Complex.I, hnorm]
      simp only [star_mul', star_add, hstarI, Complex.star_def, Complex.conj_ofReal]
      rw [Complex.star_def] at hmul
      have hre_c :
          ((Real.exp (θ t / 2) * sech (θ t) *
              (-4 * η * ξ + 8 * η * ξ * Real.tanh (θ t)) : ℝ) : ℂ) =
            ((4 * ξ * η * (Real.exp (θ t / 2) * sech (θ t)) -
              8 * ξ * η * sech (θ t) * (Real.exp (-(θ t / 2)) * sech (θ t)) : ℝ) : ℂ) := by
        exact_mod_cast hre_alg
      have him_c :
          ((4 * η ^ 2 * (sech (θ t)) ^ 2 * (Real.exp (θ t / 2) * sech (θ t)) -
            4 * η ^ 2 * sech (θ t) * (1 + Real.tanh (θ t)) *
              (Real.exp (-(θ t / 2)) * sech (θ t)) : ℝ) : ℂ) = 0 := by
        exact_mod_cast him_alg
      rw [hre_c]
      set E_phi_star : ℂ := (starRingEnd ℂ) (Complex.exp (Complex.I * ((φ t : ℝ) : ℂ)))
      set E : ℂ := Complex.exp (Complex.I * ((φ t / 2 : ℝ) : ℂ))
      set Em : ℂ := Complex.exp (-(Complex.I * ((φ t / 2 : ℝ) : ℂ)))
      have hmul' : E_phi_star * E = Em := hmul
      change (-2 * ((ξ : ℂ) + Complex.I * (η : ℂ)) *
              (((2 * η * sech (θ t) : ℝ) : ℂ) * E_phi_star) +
            Complex.I * ((((-4 * η ^ 2 * sech (θ t) * Real.tanh (θ t) : ℝ) : ℂ) +
              (-Complex.I) * ((-4 * η * ξ * sech (θ t) : ℝ) : ℂ)) * E_phi_star)) *
          (((Real.exp (-(θ t / 2)) * sech (θ t) : ℝ) : ℂ) * E) +
          (2 * Complex.I * ((ξ : ℂ) + Complex.I * (η : ℂ)) ^ 2 -
            Complex.I * ((4 * η ^ 2 * (sech (θ t)) ^ 2 : ℝ) : ℂ)) *
          (-((Real.exp (θ t / 2) * sech (θ t) : ℝ) : ℂ) * Em) =
        ((4 * ξ * η * (Real.exp (θ t / 2) * sech (θ t)) -
          8 * ξ * η * sech (θ t) * (Real.exp (-(θ t / 2)) * sech (θ t)) : ℝ) : ℂ) * Em +
        ((-(Real.exp (θ t / 2) * sech (θ t)) : ℝ) : ℂ) *
          (-(Complex.I * ((2 * (η ^ 2 - ξ ^ 2) : ℝ) : ℂ)) * Em)
      simp only [Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow, Complex.ofReal_ofNat, Complex.ofReal_one] at him_c ⊢
      linear_combination
        (Complex.I * Em) * him_c +
        (-2 * Complex.I * (η : ℂ) ^ 2 * (Real.exp (θ t / 2) : ℂ) * (sech (θ t) : ℂ) * Em -
          4 * (ξ : ℂ) * (η : ℂ) * (Real.exp (θ t / 2) : ℂ) * (sech (θ t) : ℂ) * Em +
          4 * (ξ : ℂ) * (η : ℂ) * (sech (θ t) : ℂ) ^ 2 * (Real.exp (-(θ t / 2)) : ℂ) * Em) *
          hI2 +
        (-4 * (ξ : ℂ) * (η : ℂ) * (sech (θ t) : ℂ) ^ 2 * (Real.exp (-(θ t / 2)) : ℂ) -
          4 * Complex.I * (η : ℂ) ^ 2 * (sech (θ t) : ℂ) ^ 2 * (Real.exp (-(θ t / 2)) : ℂ) -
          4 * Complex.I * (η : ℂ) ^ 2 * (sech (θ t) : ℂ) ^ 2 * (Real.tanh (θ t) : ℂ) *
            (Real.exp (-(θ t / 2)) : ℂ) +
          4 * (ξ : ℂ) * (η : ℂ) * (sech (θ t) : ℂ) ^ 2 * (Real.exp (-(θ t / 2)) : ℂ) *
            Complex.I ^ 2) * hmul'
  -- Pointwise norm formulas for v₀, v₁
  have hv0_norm : ∀ x t,
      ‖v x t 0‖ ^ 2 = Real.exp (-(2 * η * (x - x₀ + 4 * ξ * t))) *
        (sech (2 * η * (x - x₀ + 4 * ξ * t))) ^ 2 := by
    intro x t
    simp only [v, zsSolitonBoundState, Matrix.cons_val_zero, Fin.isValue]
    rw [norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one,
      Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hv1_norm : ∀ x t,
      ‖v x t 1‖ ^ 2 = Real.exp (2 * η * (x - x₀ + 4 * ξ * t)) *
        (sech (2 * η * (x - x₀ + 4 * ξ * t))) ^ 2 := by
    intro x t
    simp only [v, zsSolitonBoundState, Matrix.cons_val_one, Matrix.cons_val_fin_one, Fin.isValue]
    have hnormE : ‖Complex.exp (-(Complex.I * (((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀) / 2 : ℝ) : ℂ)))‖ = 1 := by
      have h : -(Complex.I * (((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀) / 2 : ℝ) : ℂ)) =
          Complex.I * (((-((-2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀) / 2) : ℝ) : ℂ)) := by
        push_cast; ring
      rw [h, Complex.norm_exp_I_mul_ofReal]
    rw [norm_mul, norm_neg, Complex.norm_real, hnormE, mul_one,
      Real.norm_eq_abs, sq_abs, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hv_sum_norm : ∀ x t,
      ‖v x t 0‖ ^ 2 + ‖v x t 1‖ ^ 2 = 2 * sech (2 * η * (x - x₀ + 4 * ξ * t)) := by
    intro x t
    rw [hv0_norm, hv1_norm]
    let θ := 2 * η * (x - x₀ + 4 * ξ * t)
    change Real.exp (-θ) * (sech θ) ^ 2 + Real.exp θ * (sech θ) ^ 2 = 2 * sech θ
    have hcosh : Real.exp (-θ) + Real.exp θ = 2 * Real.cosh θ := by
      rw [Real.cosh_eq]; ring
    have hc : Real.cosh θ ≠ 0 := cosh_ne_zero θ
    calc
      Real.exp (-θ) * (sech θ) ^ 2 + Real.exp θ * (sech θ) ^ 2
        = (Real.exp (-θ) + Real.exp θ) * (sech θ) ^ 2 := by ring
      _ = (2 * Real.cosh θ) * (sech θ) ^ 2 := by rw [hcosh]
      _ = 2 * sech θ := by unfold sech; field_simp [hc]
  -- Part 3: Total L² norm ∫ (‖v₀‖² + ‖v₁‖²) dx = π / η
  have hL2 : ∀ t, ∫ x : ℝ, (‖v x t 0‖ ^ 2 + ‖v x t 1‖ ^ 2) = Real.pi / η := by
    intro t
    have hfn : (fun x : ℝ => ‖v x t 0‖ ^ 2 + ‖v x t 1‖ ^ 2) =
        fun x => 2 * sech (2 * η * (x - (x₀ - 4 * ξ * t))) := by
      funext x; rw [hv_sum_norm]; congr 2; ring
    rw [hfn, MeasureTheory.integral_const_mul, integral_sech_scaled (by linarith : 0 < 2 * η)]
    field_simp [hη.ne']
  -- Part 4: Normalized L² norm = 1 / η
  have hL2_norm : ∀ t, ∫ x : ℝ, (‖((Real.sqrt Real.pi)⁻¹ : ℂ) * v x t 0‖ ^ 2 +
      ‖((Real.sqrt Real.pi)⁻¹ : ℂ) * v x t 1‖ ^ 2) = 1 / η := by
    intro t
    have hfn : (fun x : ℝ => ‖((Real.sqrt Real.pi)⁻¹ : ℂ) * v x t 0‖ ^ 2 +
        ‖((Real.sqrt Real.pi)⁻¹ : ℂ) * v x t 1‖ ^ 2) =
        fun x => (Real.pi)⁻¹ * (‖v x t 0‖ ^ 2 + ‖v x t 1‖ ^ 2) := by
      funext x
      have hsq : ‖((Real.sqrt Real.pi)⁻¹ : ℂ)‖ ^ 2 = (Real.pi)⁻¹ := by
        rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, inv_pow, sq_abs,
          Real.sq_sqrt Real.pi_pos.le]
      rw [norm_mul, norm_mul, mul_pow, mul_pow, hsq]; ring
    rw [hfn, MeasureTheory.integral_const_mul, hL2 t]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi, hη.ne']
  -- Part 5: Component equipartition ∫ ‖v₀‖² = ∫ ‖v₁‖² = π / (2 η)
  have hequip : ∀ t, (∫ x : ℝ, ‖v x t 0‖ ^ 2) = Real.pi / (2 * η) ∧
      (∫ x : ℝ, ‖v x t 1‖ ^ 2) = Real.pi / (2 * η) := by
    intro t
    have hint_sum : Integrable (fun x : ℝ => ‖v x t 0‖ ^ 2 + ‖v x t 1‖ ^ 2) := by
      have hfn : (fun x : ℝ => ‖v x t 0‖ ^ 2 + ‖v x t 1‖ ^ 2) =
          fun x => 2 * sech (2 * η * (x - (x₀ - 4 * ξ * t))) := by
        funext x; rw [hv_sum_norm]; congr 2; ring
      rw [hfn]
      have hsech0 : Integrable (fun y : ℝ => sech (2 * η * y)) := by
        let a := 2 * η
        have ha : 0 < a := by linarith
        let F : ℝ → ℝ := fun y => (2 / a) * Real.arctan (Real.exp (a * y))
        have hF : ∀ y, HasDerivAt F (sech (a * y)) y := by
          intro y
          have h1 : HasDerivAt (fun w => Real.exp (a * w)) (Real.exp (a * y) * a) y := by
            convert ((hasDerivAt_id' y).const_mul a).exp using 1; ring
          have h2 := (hasDerivAt_comp_fn h1
            (Real.hasDerivAt_arctan (Real.exp (a * y)))).const_mul (2 / a)
          convert h2 using 1
          unfold sech; rw [Real.cosh_eq, Real.exp_neg]
          have hden : 1 + (Real.exp (a * y)) ^ 2 ≠ 0 := by positivity
          have hsum : Real.exp (a * y) + (Real.exp (a * y))⁻¹ ≠ 0 := by positivity
          field_simp [ha.ne', Real.exp_ne_zero (a * y), hden, hsum]; ring
        have hTop : Tendsto F atTop (𝓝 (Real.pi / a)) := by
          have h1 : Tendsto (fun y => Real.exp (a * y)) atTop atTop :=
            Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
          have h2 : Tendsto (fun y => Real.arctan (Real.exp (a * y))) atTop (𝓝 (Real.pi / 2)) :=
            (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp h1
          have hval : (2 / a) * (Real.pi / 2) = Real.pi / a := by field_simp [ha.ne']
          simpa [F, hval] using h2.const_mul (2 / a)
        exact integrable_of_even_nonneg_hasDerivAt hF
          (fun _ => (sech_pos _).le) (fun y => by rw [mul_neg, sech_neg]) hTop
      exact (hsech0.comp_sub_right (x₀ - 4 * ξ * t)).const_mul 2
    have hcont0 : Continuous (fun x : ℝ => ‖v x t 0‖ ^ 2) := by
      have hfn : (fun x : ℝ => ‖v x t 0‖ ^ 2) = fun x =>
          Real.exp (-(2 * η * (x - x₀ + 4 * ξ * t))) *
            (Real.cosh (2 * η * (x - x₀ + 4 * ξ * t)))⁻¹ ^ 2 := by
        funext x; rw [hv0_norm]; rfl
      rw [hfn]
      fun_prop (disch := intro x; exact cosh_ne_zero _)
    have hcont1 : Continuous (fun x : ℝ => ‖v x t 1‖ ^ 2) := by
      have hfn : (fun x : ℝ => ‖v x t 1‖ ^ 2) = fun x =>
          Real.exp (2 * η * (x - x₀ + 4 * ξ * t)) *
            (Real.cosh (2 * η * (x - x₀ + 4 * ξ * t)))⁻¹ ^ 2 := by
        funext x; rw [hv1_norm]; rfl
      rw [hfn]
      fun_prop (disch := intro x; exact cosh_ne_zero _)
    have hint0 : Integrable (fun x : ℝ => ‖v x t 0‖ ^ 2) :=
      hint_sum.mono' hcont0.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          linarith [sq_nonneg ‖v x t 1‖])
    have hint1 : Integrable (fun x : ℝ => ‖v x t 1‖ ^ 2) :=
      hint_sum.mono' hcont1.aestronglyMeasurable
        (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          linarith [sq_nonneg ‖v x t 0‖])
    -- By shift + reflection y ↦ -y, ∫ ‖v₀‖² = ∫ ‖v₁‖²
    have heq01 : (∫ x : ℝ, ‖v x t 0‖ ^ 2) = ∫ x : ℝ, ‖v x t 1‖ ^ 2 := by
      let c := x₀ - 4 * ξ * t
      have h0 : (∫ x : ℝ, ‖v x t 0‖ ^ 2) =
          ∫ y : ℝ, Real.exp (-(2 * η * y)) * (sech (2 * η * y)) ^ 2 := by
        have hfn : (fun x : ℝ => ‖v x t 0‖ ^ 2) =
            fun x => Real.exp (-(2 * η * (x - c))) * (sech (2 * η * (x - c))) ^ 2 := by
          funext x; rw [hv0_norm]; congr 3 <;> ring
        rw [hfn]
        simpa using MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (fun y : ℝ => Real.exp (-(2 * η * y)) * (sech (2 * η * y)) ^ 2) c
      have h1 : (∫ x : ℝ, ‖v x t 1‖ ^ 2) =
          ∫ y : ℝ, Real.exp (2 * η * y) * (sech (2 * η * y)) ^ 2 := by
        have hfn : (fun x : ℝ => ‖v x t 1‖ ^ 2) =
            fun x => Real.exp (2 * η * (x - c)) * (sech (2 * η * (x - c))) ^ 2 := by
          funext x; rw [hv1_norm]; congr 3 <;> ring
        rw [hfn]
        simpa using MeasureTheory.integral_sub_right_eq_self (μ := (volume : Measure ℝ))
          (fun y : ℝ => Real.exp (2 * η * y) * (sech (2 * η * y)) ^ 2) c
      rw [h0, h1, ← MeasureTheory.integral_neg_eq_self
        (fun y : ℝ => Real.exp (2 * η * y) * (sech (2 * η * y)) ^ 2)]
      congr 1; funext y; rw [mul_neg, sech_neg]
    have hsum := hL2 t
    rw [MeasureTheory.integral_add hint0 hint1, heq01] at hsum
    have h1eq : (∫ x : ℝ, ‖v x t 1‖ ^ 2) = Real.pi / (2 * η) := by
      have hdiv : Real.pi / (2 * η) = (Real.pi / η) / 2 := by ring
      linarith
    exact ⟨heq01.trans h1eq, h1eq⟩
  exact ⟨hvx, hvt, hL2, hL2_norm, hequip⟩

/-- **Exact 1-Soliton Conserved Charges (Zakharov–Shabat 1971, §3):**
For `η > 0`, the first four conserved charges of the 1-soliton `ψ = zsSoliton η ξ x₀ φ₀` are
strictly independent of `t, x₀, φ₀` and equal:
1. Mass `I₁ = ∫ ‖ψ‖^2 dx = 4 η`,
2. Momentum `I₂ = ∫ Im(ψ̄ ψ_x) dx = -8 ξ η`,
3. Energy `I₃ = ∫ (‖ψ_x‖^2 - ‖ψ‖^4) dx = 16 ξ^2 η - (16/3) η^3`,
4. Fourth invariant `I₄ = ∫ (Im(ψ̄_x ψ_xx) - 3 ‖ψ‖^2 Im(ψ̄ ψ_x)) dx = 32 ξ η (η^2 - ξ^2)`. -/
theorem zsSoliton_mass_energy {η : ℝ} (hη : 0 < η) (ξ x₀ φ₀ t : ℝ) :
    (∫ x : ℝ, ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2) = 4 * η ∧
    (∫ x : ℝ, (star (zsSoliton η ξ x₀ φ₀ x t) *
        zsSolitonDerivX η ξ x₀ φ₀ x t).im) = -8 * ξ * η ∧
    (∫ x : ℝ, (‖zsSolitonDerivX η ξ x₀ φ₀ x t‖ ^ 2 -
        ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 4)) = 16 * ξ ^ 2 * η - (16 / 3) * η ^ 3 ∧
    (∫ x : ℝ, ((star (zsSolitonDerivX η ξ x₀ φ₀ x t) *
        zsSolitonDerivXX η ξ x₀ φ₀ x t).im -
        3 * ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2 *
          (star (zsSoliton η ξ x₀ φ₀ x t) * zsSolitonDerivX η ξ x₀ φ₀ x t).im)) =
      32 * ξ * η * (η ^ 2 - ξ ^ 2) := by
  let c := x₀ - 4 * ξ * t
  have ha : 0 < 2 * η := by linarith
  have hθ_eq : ∀ x, 2 * η * (x - x₀ + 4 * ξ * t) = 2 * η * (x - c) := fun x => by
    dsimp only [c]; ring
  have hS2 := integral_sech_sq_scaled ha c
  have hS4 := integral_sech_pow_four_scaled ha c
  have hint2 := integrable_sech_sq_scaled ha c
  have hint4 := integrable_sech_pow_four_scaled ha c
  have hE_mul : ∀ a : ℝ,
      star (Complex.exp (Complex.I * (a : ℂ))) * Complex.exp (Complex.I * (a : ℂ)) = 1 := by
    intro a
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    have : -Complex.I * (a : ℂ) + Complex.I * (a : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  -- Pointwise momentum density
  have hmom_pt : ∀ x, (star (zsSoliton η ξ x₀ φ₀ x t) *
      zsSolitonDerivX η ξ x₀ φ₀ x t).im = -8 * η ^ 2 * ξ * (sech (2 * η * (x - c))) ^ 2 := by
    intro x
    unfold zsSoliton zsSolitonDerivX
    set θ := 2 * η * (x - x₀ + 4 * ξ * t)
    set φ := -2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
    have hmul : star (((2 * η * sech θ : ℝ) : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        ((((-4 * η ^ 2 * sech θ * Real.tanh θ : ℝ) : ℂ) +
          Complex.I * ((-4 * η * ξ * sech θ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) =
        ((2 * η * sech θ : ℝ) : ℂ) * (((-4 * η ^ 2 * sech θ * Real.tanh θ : ℝ) : ℂ) +
          Complex.I * ((-4 * η * ξ * sech θ : ℝ) : ℂ)) := by
      rw [star_mul']
      have hsc : star ((2 * η * sech θ : ℝ) : ℂ) = ((2 * η * sech θ : ℝ) : ℂ) := by simp
      rw [hsc]
      have hrearr :
          ((2 * η * sech θ : ℝ) : ℂ) * star (Complex.exp (Complex.I * (φ : ℂ))) *
            (((((-4 * η ^ 2 * sech θ * Real.tanh θ : ℝ) : ℂ) +
              Complex.I * ((-4 * η * ξ * sech θ : ℝ) : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)))) =
          ((2 * η * sech θ : ℝ) : ℂ) *
            (((-4 * η ^ 2 * sech θ * Real.tanh θ : ℝ) : ℂ) +
              Complex.I * ((-4 * η * ξ * sech θ : ℝ) : ℂ)) *
            (star (Complex.exp (Complex.I * (φ : ℂ))) * Complex.exp (Complex.I * (φ : ℂ))) := by
        ring
      rw [hrearr, hE_mul φ, mul_one]
    rw [hmul, ← hθ_eq x]
    simp only [Complex.mul_im, Complex.add_re, Complex.add_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.ofReal_im]
    ring
  -- Pointwise energy density
  have hen_pt : ∀ x,
      ‖zsSolitonDerivX η ξ x₀ φ₀ x t‖ ^ 2 - ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 4 =
        16 * η ^ 2 * (ξ ^ 2 + η ^ 2) * (sech (2 * η * (x - c))) ^ 2 -
          32 * η ^ 4 * (sech (2 * η * (x - c))) ^ 4 := by
    intro x
    have hψ4 : ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 4 =
        16 * η ^ 4 * (sech (2 * η * (x - c))) ^ 4 := by
      have h := zsSoliton_normSq η ξ x₀ φ₀ x t
      rw [hθ_eq x] at h
      calc
        ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 4 = (‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2) ^ 2 := by ring
        _ = (4 * η ^ 2 * (sech (2 * η * (x - c))) ^ 2) ^ 2 := by rw [h]
        _ = 16 * η ^ 4 * (sech (2 * η * (x - c))) ^ 4 := by ring
    have hψx2 : ‖zsSolitonDerivX η ξ x₀ φ₀ x t‖ ^ 2 =
        16 * η ^ 2 * (ξ ^ 2 + η ^ 2) * (sech (2 * η * (x - c))) ^ 2 -
          16 * η ^ 4 * (sech (2 * η * (x - c))) ^ 4 := by
      unfold zsSolitonDerivX
      rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      rw [hθ_eq x]
      have ht2 : (Real.tanh (2 * η * (x - c))) ^ 2 = 1 - (sech (2 * η * (x - c))) ^ 2 := by
        linarith [sech_sq_add_tanh_sq (2 * η * (x - c))]
      calc
        (-4 * η ^ 2 * sech (2 * η * (x - c)) * Real.tanh (2 * η * (x - c)) +
            (0 * (-4 * η * ξ * sech (2 * η * (x - c))) - 1 * 0)) *
          (-4 * η ^ 2 * sech (2 * η * (x - c)) * Real.tanh (2 * η * (x - c)) +
            (0 * (-4 * η * ξ * sech (2 * η * (x - c))) - 1 * 0)) +
          (0 + (0 * 0 + 1 * (-4 * η * ξ * sech (2 * η * (x - c))))) *
          (0 + (0 * 0 + 1 * (-4 * η * ξ * sech (2 * η * (x - c)))))
          = 16 * η ^ 4 * (sech (2 * η * (x - c))) ^ 2 * (Real.tanh (2 * η * (x - c))) ^ 2 +
              16 * η ^ 2 * ξ ^ 2 * (sech (2 * η * (x - c))) ^ 2 := by ring
        _ = 16 * η ^ 4 * (sech (2 * η * (x - c))) ^ 2 * (1 - (sech (2 * η * (x - c))) ^ 2) +
              16 * η ^ 2 * ξ ^ 2 * (sech (2 * η * (x - c))) ^ 2 := by rw [ht2]
        _ = 16 * η ^ 2 * (ξ ^ 2 + η ^ 2) * (sech (2 * η * (x - c))) ^ 2 -
              16 * η ^ 4 * (sech (2 * η * (x - c))) ^ 4 := by ring
    rw [hψx2, hψ4]; ring
  -- Pointwise fourth invariant density
  have h4_pt : ∀ x,
      (star (zsSolitonDerivX η ξ x₀ φ₀ x t) * zsSolitonDerivXX η ξ x₀ φ₀ x t).im -
          3 * ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2 *
            (star (zsSoliton η ξ x₀ φ₀ x t) * zsSolitonDerivX η ξ x₀ φ₀ x t).im =
        -32 * η ^ 2 * ξ * (η ^ 2 + ξ ^ 2) * (sech (2 * η * (x - c))) ^ 2 +
          96 * η ^ 4 * ξ * (sech (2 * η * (x - c))) ^ 4 := by
    intro x
    have hterm2 : 3 * ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2 *
        (star (zsSoliton η ξ x₀ φ₀ x t) * zsSolitonDerivX η ξ x₀ φ₀ x t).im =
        -96 * η ^ 4 * ξ * (sech (2 * η * (x - c))) ^ 4 := by
      rw [zsSoliton_normSq, hθ_eq x, hmom_pt x]; ring
    have hterm1 : (star (zsSolitonDerivX η ξ x₀ φ₀ x t) *
        zsSolitonDerivXX η ξ x₀ φ₀ x t).im =
        -32 * η ^ 2 * ξ * (η ^ 2 + ξ ^ 2) * (sech (2 * η * (x - c))) ^ 2 := by
      unfold zsSolitonDerivX zsSolitonDerivXX
      set θ := 2 * η * (x - x₀ + 4 * ξ * t)
      set φ := -2 * ξ * x + 4 * (η ^ 2 - ξ ^ 2) * t + φ₀
      let A : ℂ := ((-4 * η ^ 2 * sech θ * Real.tanh θ : ℝ) : ℂ) +
        Complex.I * ((-4 * η * ξ * sech θ : ℝ) : ℂ)
      let B : ℂ := ((8 * η * (η ^ 2 - ξ ^ 2) * sech θ - 16 * η ^ 3 * (sech θ) ^ 3 : ℝ) : ℂ) +
        Complex.I * ((16 * η ^ 2 * ξ * sech θ * Real.tanh θ : ℝ) : ℂ)
      have hmul : star (A * Complex.exp (Complex.I * (φ : ℂ))) *
          (B * Complex.exp (Complex.I * (φ : ℂ))) = star A * B := by
        rw [star_mul']
        have hrearr :
            star A * star (Complex.exp (Complex.I * (φ : ℂ))) *
              (B * Complex.exp (Complex.I * (φ : ℂ))) =
            star A * B * (star (Complex.exp (Complex.I * (φ : ℂ))) *
              Complex.exp (Complex.I * (φ : ℂ))) := by ring
        rw [hrearr, hE_mul φ, mul_one]
      change (star (A * Complex.exp (Complex.I * (φ : ℂ))) *
          (B * Complex.exp (Complex.I * (φ : ℂ)))).im = _
      rw [hmul]
      simp only [A, B, Complex.star_def, Complex.mul_im, Complex.add_re, Complex.add_im,
        Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.mul_re]
      have ht2 : (Real.tanh θ) ^ 2 = 1 - (sech θ) ^ 2 := by linarith [sech_sq_add_tanh_sq θ]
      rw [← hθ_eq x]
      calc
        ((-4 * η ^ 2 * sech θ * Real.tanh θ + (0 * (-4 * η * ξ * sech θ) - 1 * 0)) *
            (0 + (0 * 0 + 1 * (16 * η ^ 2 * ξ * sech θ * Real.tanh θ))) +
          -(0 + (0 * 0 + 1 * (-4 * η * ξ * sech θ))) *
            (8 * η * (η ^ 2 - ξ ^ 2) * sech θ - 16 * η ^ 3 * (sech θ) ^ 3 +
              (0 * (16 * η ^ 2 * ξ * sech θ * Real.tanh θ) - 1 * 0)))
          = -64 * η ^ 4 * ξ * (sech θ) ^ 2 * (Real.tanh θ) ^ 2 +
              32 * η ^ 2 * ξ * (η ^ 2 - ξ ^ 2) * (sech θ) ^ 2 -
              64 * η ^ 4 * ξ * (sech θ) ^ 4 := by ring
        _ = -64 * η ^ 4 * ξ * (sech θ) ^ 2 * (1 - (sech θ) ^ 2) +
              32 * η ^ 2 * ξ * (η ^ 2 - ξ ^ 2) * (sech θ) ^ 2 -
              64 * η ^ 4 * ξ * (sech θ) ^ 4 := by rw [ht2]
        _ = -32 * η ^ 2 * ξ * (η ^ 2 + ξ ^ 2) * (sech θ) ^ 2 := by ring
    rw [hterm1, hterm2]; ring
  -- Integrate all four charges
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hfn : (fun x : ℝ => ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2) =
        fun x => 4 * η ^ 2 * (sech (2 * η * (x - c))) ^ 2 := by
      funext x; rw [zsSoliton_normSq, hθ_eq x]
    rw [hfn, MeasureTheory.integral_const_mul, hS2]
    field_simp [hη.ne']
  · have hfn : (fun x : ℝ => (star (zsSoliton η ξ x₀ φ₀ x t) *
        zsSolitonDerivX η ξ x₀ φ₀ x t).im) =
        fun x => (-8 * η ^ 2 * ξ) * (sech (2 * η * (x - c))) ^ 2 := by
      funext x; rw [hmom_pt x]
    rw [hfn, MeasureTheory.integral_const_mul, hS2]
    field_simp [hη.ne']
  · have hfn : (fun x : ℝ => ‖zsSolitonDerivX η ξ x₀ φ₀ x t‖ ^ 2 -
        ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 4) =
        fun x => (16 * η ^ 2 * (ξ ^ 2 + η ^ 2)) * (sech (2 * η * (x - c))) ^ 2 -
          (32 * η ^ 4) * (sech (2 * η * (x - c))) ^ 4 := by
      funext x; exact hen_pt x
    rw [hfn, MeasureTheory.integral_sub (hint2.const_mul _) (hint4.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hS2, hS4]
    field_simp [hη.ne']; ring
  · have hfn : (fun x : ℝ => (star (zsSolitonDerivX η ξ x₀ φ₀ x t) *
        zsSolitonDerivXX η ξ x₀ φ₀ x t).im -
        3 * ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2 *
          (star (zsSoliton η ξ x₀ φ₀ x t) * zsSolitonDerivX η ξ x₀ φ₀ x t).im) =
        fun x => (-32 * η ^ 2 * ξ * (η ^ 2 + ξ ^ 2)) * (sech (2 * η * (x - c))) ^ 2 +
          (96 * η ^ 4 * ξ) * (sech (2 * η * (x - c))) ^ 4 := by
      funext x; exact h4_pt x
    rw [hfn, MeasureTheory.integral_add (hint2.const_mul _) (hint4.const_mul _),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul, hS2, hS4]
    field_simp [hη.ne']; ring

/-- **Zakharov–Shabat Spectral Trace Formulas for the 1-Soliton (1971, §§2–3):**
At the discrete eigenvalue `λ = ξ + i η` (`η > 0`), all four conserved charges of the 1-soliton
satisfy the universal spectral trace law `I_n = (-1)^(n-1) (2^(n+1) / n) Im(λ^n)` (`n = 1..4`):
- `I₁ = 4 Im(λ) = 4 η`,
- `I₂ = -4 Im(λ^2) = -8 ξ η`,
- `I₃ = (16 / 3) Im(λ^3) = 16 ξ^2 η - (16 / 3) η^3`,
- `I₄ = -8 Im(λ^4) = 32 ξ η (η^2 - ξ^2)`. -/
theorem zsSoliton_trace_formulas {η : ℝ} (hη : 0 < η) (ξ x₀ φ₀ t : ℝ) :
    let lam : ℂ := (ξ : ℂ) + Complex.I * (η : ℂ)
    (∫ x : ℝ, ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2) = 4 * (lam ^ 1).im ∧
    (∫ x : ℝ, (star (zsSoliton η ξ x₀ φ₀ x t) *
        zsSolitonDerivX η ξ x₀ φ₀ x t).im) = -4 * (lam ^ 2).im ∧
    (∫ x : ℝ, (‖zsSolitonDerivX η ξ x₀ φ₀ x t‖ ^ 2 -
        ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 4)) = (16 / 3) * (lam ^ 3).im ∧
    (∫ x : ℝ, ((star (zsSolitonDerivX η ξ x₀ φ₀ x t) *
        zsSolitonDerivXX η ξ x₀ φ₀ x t).im -
        3 * ‖zsSoliton η ξ x₀ φ₀ x t‖ ^ 2 *
          (star (zsSoliton η ξ x₀ φ₀ x t) * zsSolitonDerivX η ξ x₀ φ₀ x t).im)) =
      -8 * (lam ^ 4).im := by
  intro lam
  rcases zsSoliton_mass_energy hη ξ x₀ φ₀ t with ⟨h1, h2, h3, h4⟩
  rw [h1, h2, h3, h4]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [lam, pow_succ, pow_zero, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im] <;>
    ring

end SovietLean.ZakharovShabat1971
