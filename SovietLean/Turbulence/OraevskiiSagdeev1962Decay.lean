module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Oraevskii & Sagdeev (1962), Three-Wave Decay Instability of Longitudinal Plasma Oscillations

Entry: `entries/turbulence/1962-oraevskii-sagdeev-decay-instability/`.

Original paper: V. N. Oraevskii and R. Z. Sagdeev, «Об устойчивости установившихся продольных
колебаний плазмы», *Журнал технической физики* (ЖТФ) **32** (1962), вып. 11, с. 1291–1296;
English translation: *Soviet Physics – Technical Physics* **7** (1963), no. 11, 955–958.

This module formalizes the core mathematical results of Oraevskii & Sagdeev's theory of
three-wave parametric decay instability in nonlinear dispersive media and plasmas:

1. **Resonance matching and decay vs. non-decay dispersion spectra**:
   - Collinear (1D) and general vector ($d$-dimensional) three-wave decay resonance conditions
     `ω₀ = ω₁ + ω₂`, `k₀ = k₁ + k₂`.
   - General **non-decay criterion**: if a dispersion relation `ω : (0, ∞) → ℝ` has strictly
     decreasing phase velocity `k ↦ ω(k) / k` (in particular, if `ω` is strictly concave on
     `[0, ∞)` with `ω(0) ≥ 0`), then `ω(k₁ + k₂) < ω(k₁) + ω(k₂)` for all `k₁, k₂ > 0`, making
     collinear single-branch decay strictly impossible. If in addition `ω` is monotone on `[0, ∞)`,
     then isotropic multi-dimensional decay `ω(‖k₁ + k₂‖) = ω(‖k₁‖) + ω(‖k₂‖)` is strictly
     impossible for all nonzero vectors `k₁, k₂`.
   - **Ion-acoustic wave stability**: for the exact dispersive ion-acoustic relation
     `ω_s(k) = c_s k / √(1 + k² lD²)` (with Debye length `lD = λ_D`), `ω_s(k) / k` is strictly
     decreasing and `ω_s` is strictly increasing on `[0, ∞)`, proving that ion-acoustic waves are
     strictly non-decaying in 1D and in arbitrary normed spaces (including 3D).
   - **Langmuir wave decay into Langmuir + ion-acoustic**:
     - For the Bohm–Gross dispersion `ω_L(k) = ω_pe + (3 v_Te² / (2 ω_pe)) k²` coupled to
       `ω_s(k) = c_s |k|`, we prove the exact threshold wavenumber `k_* = c_s ω_pe / (3 v_Te²)`
       (equivalently group velocity `v_g(k₀) > c_s`), exact unique resonant daughter wavenumbers
       `k₂ = 2(k₀ - k_*)` and `k₁ = 2 k_* - k₀`, existence iff `k₀ > k_*`, and the transition from
       co-propagating (`k_* < k₀ < 2 k_*`, `k₁ > 0`) to backscattered (`k₀ > 2 k_*`, `k₁ < 0`)
       daughter Langmuir waves.
     - For the exact square-root Langmuir dispersion `ω_L^ex(k) = √(ω_pe² + 3 v_Te² k²)`, we
       prove the exact threshold `k_*^ex = c_s ω_pe / √(3 v_Te² (3 v_Te² - c_s²))` (when
       `c_s < √3 v_Te`), existence of resonant decay solutions via the Intermediate Value Theorem
       (for both linear and dispersive ion-acoustic waves), and non-existence below threshold for
       linear ion-acoustic waves.

2. **Linearized parametric coupled-mode equations & exact decay growth rate**:
   - For the decay-coupled linear system `ȧ₁ = V a₀ ā₂ e^{-iΔt}`, `ȧ₂ = V a₀ ā₁ e^{-iΔt}` with
     frequency mismatch `Δ = ω₀ - ω₁ - ω₂` and pump coupling `γ₀ = ‖V a₀‖`:
     - Passing to the rotating frame `b₁ = a₁ e^{i(Δ/2)t}`, `b₂ = ā₂ e^{-i(Δ/2)t}` yields the
       autonomous system `ḃ₁ = i(Δ/2) b₁ + V a₀ b₂`, `ḃ₂ = conj(V a₀) b₁ - i(Δ/2) b₂`.
     - Exact characteristic equation `λ² = γ₀² - (Δ/2)²`.
     - Exact instability criterion: a positive real growth rate `γ = √(γ₀² - (Δ/2)²) > 0` exists
       iff `|Δ| < 2 γ₀`, attaining its maximum `γ = γ₀` at exact resonance `Δ = 0`.
     - Explicit growing eigenmode `(a₁(t), a₂(t))` verifying the exact coupled ODEs and exhibiting
       exponential amplitude growth `‖a₁(t)‖, ‖a₂(t)‖ ∝ e^{γt} → +∞`.
     - Marginal stability and global uniform amplitude bound when `|Δ| > 2 γ₀`, via an exact
       conserved positive-definite quadratic form.
   - For non-decay / up-conversion coupling (`ω₀ + ω₁ ≈ ω₂`), `ȧ₁ = -conj(V a₀) a₂ e^{iΔt}`,
     `ȧ₂ = V a₀ a₁ e^{-iΔt}`:
     - Exact conservation of total perturbation wave action `‖a₁(t)‖² + ‖a₂(t)‖² = const`,
       establishing unconditional Lyapunov stability for all pump amplitudes and mismatches.
     - Characteristic equation `λ² = -(γ₀² + (Δ/2)²) ≤ 0` (purely imaginary eigenvalues).

3. **Full nonlinear three-wave resonant system & Manley–Rowe relations**:
   - For `ȧ₀ = -i V a₁ a₂`, `ȧ₁ = -i conj(V) a₀ ā₂`, `ȧ₂ = -i conj(V) a₀ ā₁` with wave actions
     `N_j = ‖a_j‖²`:
     - Exact Manley–Rowe conservation laws `d/dt(N₀ + N₁) = 0`, `d/dt(N₀ + N₂) = 0`,
       `d/dt(N₁ - N₂) = 0`, and global constancy.
     - Exact wave-energy conservation `d/dt(ω₀ N₀ + ω₁ N₁ + ω₂ N₂) = 0` when `ω₀ = ω₁ + ω₂`.
     - Exact Hamiltonian conservation `dH/dt = 0` for `H = 2 Re(V ā₀ a₁ a₂)`.
     - Exact nonlinear pump-depletion `sech`/`tanh` soliton-in-time solution at `N₁ = N₂`,
       verifying the full nonlinear ODEs, complete pump depletion at `t = 0`, saturation, and
       asymptotic pump transfer as `t → ±∞`.
-/

@[expose] public section

open Real Set Filter Complex
open scoped Topology ComplexConjugate

namespace SovietLean.OraevskiiSagdeev1962

/-! ## Helper Calculus Lemmas for Complex-Valued Functions of a Real Variable -/

private lemma hasDerivAt_conj {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => conj (f s)) (conj f') t :=
  Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_ofReal_mul_exp (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t := by
  have hlin : HasDerivAt (fun z : ℂ => c * z) c (t : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id (t : ℂ)).const_mul c
  have hcexp : HasDerivAt (fun z : ℂ => Complex.exp (c * z))
      (Complex.exp (c * (t : ℂ)) * c) (t : ℂ) :=
    (Complex.hasDerivAt_exp (c * (t : ℂ))).comp (t : ℂ) hlin
  rw [mul_comm]
  exact hcexp.comp_ofReal

private lemma hasDerivAt_re_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).re) f'.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_im_of_hasDerivAt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => (f s).im) f'.im t :=
  Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf

private lemma hasDerivAt_norm_sq {f : ℝ → ℂ} {f' : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => ‖f s‖ ^ 2) (2 * (conj (f t) * f').re) t := by
  have hre : HasDerivAt (fun s => (f s).re) f'.re t := hasDerivAt_re_of_hasDerivAt hf
  have him : HasDerivAt (fun s => (f s).im) f'.im t := hasDerivAt_im_of_hasDerivAt hf
  have hsq : HasDerivAt (fun s => (f s).re ^ 2 + (f s).im ^ 2)
      (2 * (f t).re ^ (2 - 1) * f'.re + 2 * (f t).im ^ (2 - 1) * f'.im) t :=
    (hre.pow 2).add (him.pow 2)
  have heq : (fun s => ‖f s‖ ^ 2) = (fun s => (f s).re ^ 2 + (f s).im ^ 2) := by
    ext s
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [heq]
  convert hsq using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma const_of_hasDerivAt_zero {g : ℝ → ℝ}
    (hg : ∀ t : ℝ, HasDerivAt g 0 t) (t : ℝ) : g t = g 0 :=
  is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0

/-! ## Part 1: Resonance Matching & Decay vs. Non-Decay Dispersion Spectra -/

/-- Collinear (1D) three-wave decay resonance condition: `ω₀(k₀) = ω₁(k₁) + ω₂(k₂)` and
`k₀ = k₁ + k₂`. -/
def IsDecayResonant1D (ω₀ ω₁ ω₂ : ℝ → ℝ) (k₀ k₁ k₂ : ℝ) : Prop :=
  ω₀ k₀ = ω₁ k₁ + ω₂ k₂ ∧ k₀ = k₁ + k₂

/-- General vector ($d$-dimensional) three-wave decay resonance condition on a normed space `E`:
`ω₀(k₀) = ω₁(k₁) + ω₂(k₂)` and `k₀ = k₁ + k₂`. -/
def IsDecayResonantVec {E : Type*} [Add E] (ω₀ ω₁ ω₂ : E → ℝ) (k₀ k₁ k₂ : E) : Prop :=
  ω₀ k₀ = ω₁ k₁ + ω₂ k₂ ∧ k₀ = k₁ + k₂

/-- **Subadditivity from strictly decreasing phase velocity**: if the phase velocity
`k ↦ ω(k) / k` is strictly decreasing on `(0, ∞)`, then `ω(k₁ + k₂) < ω(k₁) + ω(k₂)` for all
`k₁, k₂ > 0`. -/
theorem strict_subadditive_of_strictAnti_phaseVelocity {ω : ℝ → ℝ}
    (hanti : StrictAntiOn (fun k => ω k / k) (Ioi 0))
    {k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ω (k₁ + k₂) < ω k₁ + ω k₂ := by
  have hk12 : 0 < k₁ + k₂ := add_pos hk₁ hk₂
  have h1 : ω (k₁ + k₂) / (k₁ + k₂) < ω k₁ / k₁ :=
    hanti hk₁ hk12 (by linarith)
  have h2 : ω (k₁ + k₂) / (k₁ + k₂) < ω k₂ / k₂ :=
    hanti hk₂ hk12 (by linarith)
  have h1' : k₁ * (ω (k₁ + k₂) / (k₁ + k₂)) < ω k₁ := by
    have := mul_lt_mul_of_pos_left h1 hk₁
    rwa [mul_div_cancel₀ _ hk₁.ne'] at this
  have h2' : k₂ * (ω (k₁ + k₂) / (k₁ + k₂)) < ω k₂ := by
    have := mul_lt_mul_of_pos_left h2 hk₂
    rwa [mul_div_cancel₀ _ hk₂.ne'] at this
  have hsum := add_lt_add h1' h2'
  have hlhs : k₁ * (ω (k₁ + k₂) / (k₁ + k₂)) + k₂ * (ω (k₁ + k₂) / (k₁ + k₂)) = ω (k₁ + k₂) := by
    rw [← add_mul, mul_div_cancel₀ _ hk12.ne']
  linarith

/-- **Non-decay criterion (collinear, decreasing phase velocity)**: if `k ↦ ω(k) / k` is strictly
decreasing on `(0, ∞)`, then collinear single-branch decay `ω(k₀) = ω(k₁) + ω(k₂)` with
`k₀ = k₁ + k₂` and `k₁, k₂ > 0` is impossible. -/
theorem nondecay_collinear_of_strictAnti_phaseVelocity {ω : ℝ → ℝ}
    (hanti : StrictAntiOn (fun k => ω k / k) (Ioi 0))
    {k₀ k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ¬ IsDecayResonant1D ω ω ω k₀ k₁ k₂ := by
  rintro ⟨hω, hk⟩
  have hlt := strict_subadditive_of_strictAnti_phaseVelocity hanti hk₁ hk₂
  rw [hk] at hω
  linarith

/-- **Strictly concave dispersion implies strictly decreasing phase velocity**: if `ω` is strictly
concave on `[0, ∞)` and `ω(0) ≥ 0`, then `k ↦ ω(k) / k` is strictly decreasing on `(0, ∞)`. -/
theorem strictAnti_phaseVelocity_of_strictConcave {ω : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ici 0) ω) (h0 : 0 ≤ ω 0) :
    StrictAntiOn (fun k => ω k / k) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  set a : ℝ := x / y
  set b : ℝ := 1 - x / y
  have ha : 0 < a := div_pos hx hy
  have hb : 0 < b := by
    dsimp [b]
    rw [sub_pos, div_lt_one hy]
    exact hxy
  have hab : a + b = 1 := by ring
  have hne : y ≠ 0 := hy.ne'
  have hcomb : a • y + b • (0 : ℝ) = x := by
    simp [a, smul_eq_mul, div_mul_cancel₀ _ hne]
  have hineq := hconc.2 (le_of_lt hy) (le_refl 0) hne ha hb hab
  rw [hcomb] at hineq
  simp only [smul_eq_mul] at hineq
  have hstep : a * ω y < ω x := by
    have : 0 ≤ b * ω 0 := mul_nonneg hb.le h0
    linarith
  have : ω y / y < ω x / x := by
    rw [div_lt_div_iff₀ hy hx]
    have hmul := mul_lt_mul_of_pos_right hstep hy
    have : a * ω y * y = ω y * x := by
      dsimp [a]; field_simp [hne]
    linarith
  exact this

/-- **Non-decay criterion (strictly concave dispersion)**: if `ω` is strictly concave on `[0, ∞)`
with `ω(0) ≥ 0`, then collinear single-branch decay `ω(k₀) = ω(k₁) + ω(k₂)` with `k₀ = k₁ + k₂`
and `k₁, k₂ > 0` is impossible. -/
theorem nondecay_collinear_of_strictConcave {ω : ℝ → ℝ}
    (hconc : StrictConcaveOn ℝ (Ici 0) ω) (h0 : 0 ≤ ω 0)
    {k₀ k₁ k₂ : ℝ} (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ¬ IsDecayResonant1D ω ω ω k₀ k₁ k₂ :=
  nondecay_collinear_of_strictAnti_phaseVelocity
    (strictAnti_phaseVelocity_of_strictConcave hconc h0) hk₁ hk₂

/-- **Multi-dimensional isotropic non-decay criterion**: if `ω : [0, ∞) → ℝ` is monotone on
`[0, ∞)` and has strictly decreasing phase velocity on `(0, ∞)`, then for any normed vector space
`E` and any nonzero wavevectors `k₁, k₂ : E`, single-branch isotropic decay
`ω(‖k₁ + k₂‖) = ω(‖k₁‖) + ω(‖k₂‖)` is strictly impossible (even for non-collinear wavevectors). -/
theorem nondecay_isotropic_of_monotone_strictAnti_phaseVelocity
    {E : Type*} [NormedAddCommGroup E] {ω : ℝ → ℝ}
    (hmono : MonotoneOn ω (Ici 0))
    (hanti : StrictAntiOn (fun k => ω k / k) (Ioi 0))
    {k₀ k₁ k₂ : E} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    ¬ IsDecayResonantVec (fun k : E => ω ‖k‖) (fun k : E => ω ‖k‖) (fun k : E => ω ‖k‖)
        k₀ k₁ k₂ := by
  rintro ⟨hω, hk⟩
  have h1 : 0 < ‖k₁‖ := norm_pos_iff.mpr hk₁
  have h2 : 0 < ‖k₂‖ := norm_pos_iff.mpr hk₂
  have htri : ‖k₀‖ ≤ ‖k₁‖ + ‖k₂‖ := by
    rw [hk]; exact norm_add_le k₁ k₂
  have hle : ω ‖k₀‖ ≤ ω (‖k₁‖ + ‖k₂‖) :=
    hmono (norm_nonneg k₀) (add_nonneg h1.le h2.le) htri
  have hlt : ω (‖k₁‖ + ‖k₂‖) < ω ‖k₁‖ + ω ‖k₂‖ :=
    strict_subadditive_of_strictAnti_phaseVelocity hanti h1 h2
  linarith

/-! ### Ion-Acoustic Wave Dispersion & Stability (Non-Decay Property) -/

/-- Exact dispersive ion-acoustic dispersion relation (with Debye length `lD = λ_D`):
`ω_s(k) = c_s k / √(1 + k² lD²)`. -/
noncomputable def ionAcousticDisp (c_s lD k : ℝ) : ℝ :=
  c_s * k / Real.sqrt (1 + k ^ 2 * lD ^ 2)

/-- The ion-acoustic phase velocity `ω_s(k) / k = c_s / √(1 + k² lD²)` is strictly decreasing
on `(0, ∞)`. -/
theorem ionAcousticDisp_phaseVelocity_strictAnti {c_s lD : ℝ}
    (hc : 0 < c_s) (hlD : 0 < lD) :
    StrictAntiOn (fun k => ionAcousticDisp c_s lD k / k) (Ioi 0) := by
  intro x hx y hy hxy
  simp only [mem_Ioi] at hx hy
  have hfx : ionAcousticDisp c_s lD x / x = c_s / Real.sqrt (1 + x ^ 2 * lD ^ 2) := by
    unfold ionAcousticDisp; field_simp [hx.ne']
  have hfy : ionAcousticDisp c_s lD y / y = c_s / Real.sqrt (1 + y ^ 2 * lD ^ 2) := by
    unfold ionAcousticDisp; field_simp [hy.ne']
  dsimp only
  rw [hfx, hfy]
  have hsq : x ^ 2 < y ^ 2 := by nlinarith
  have harg : 1 + x ^ 2 * lD ^ 2 < 1 + y ^ 2 * lD ^ 2 := by
    have hlD2 : 0 < lD ^ 2 := sq_pos_of_pos hlD
    nlinarith
  have hsqrt : Real.sqrt (1 + x ^ 2 * lD ^ 2) < Real.sqrt (1 + y ^ 2 * lD ^ 2) :=
    Real.sqrt_lt_sqrt (by positivity) harg
  exact div_lt_div_of_pos_left hc (Real.sqrt_pos.mpr (by positivity)) hsqrt

/-- The ion-acoustic frequency `ω_s(k)` is strictly increasing on `[0, ∞)`. -/
theorem ionAcousticDisp_strictMonoOn {c_s lD : ℝ} (hc : 0 < c_s) (_hlD : 0 < lD) :
    StrictMonoOn (ionAcousticDisp c_s lD) (Ici 0) := by
  intro x hx y hy hxy
  simp only [mem_Ici] at hx hy
  unfold ionAcousticDisp
  have hx0 : 0 ≤ c_s * x / Real.sqrt (1 + x ^ 2 * lD ^ 2) := by positivity
  have hy0 : 0 ≤ c_s * y / Real.sqrt (1 + y ^ 2 * lD ^ 2) := by positivity
  have hdx : 0 < 1 + x ^ 2 * lD ^ 2 := by positivity
  have hdy : 0 < 1 + y ^ 2 * lD ^ 2 := by positivity
  have hsq_lt :
      (c_s * x / Real.sqrt (1 + x ^ 2 * lD ^ 2)) ^ 2 <
        (c_s * y / Real.sqrt (1 + y ^ 2 * lD ^ 2)) ^ 2 := by
    rw [div_pow, div_pow, Real.sq_sqrt hdx.le, Real.sq_sqrt hdy.le]
    rw [div_lt_div_iff₀ hdx hdy]
    have hxy2 : x ^ 2 < y ^ 2 := by nlinarith
    have hc2 : 0 < c_s ^ 2 := sq_pos_of_pos hc
    have hdiff :
        (c_s * y) ^ 2 * (1 + x ^ 2 * lD ^ 2) - (c_s * x) ^ 2 * (1 + y ^ 2 * lD ^ 2) =
          c_s ^ 2 * (y ^ 2 - x ^ 2) := by ring
    linarith [mul_pos hc2 (sub_pos.mpr hxy2)]
  nlinarith

/-- **Strict subadditivity of ion-acoustic waves**: for all `k₁, k₂ > 0`,
`ω_s(k₁ + k₂) < ω_s(k₁) + ω_s(k₂)`. -/
theorem ionAcoustic_strictly_subadditive {c_s lD k₁ k₂ : ℝ}
    (hc : 0 < c_s) (hlD : 0 < lD) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ionAcousticDisp c_s lD (k₁ + k₂) <
      ionAcousticDisp c_s lD k₁ + ionAcousticDisp c_s lD k₂ :=
  strict_subadditive_of_strictAnti_phaseVelocity
    (ionAcousticDisp_phaseVelocity_strictAnti hc hlD) hk₁ hk₂

/-- **Ion-acoustic wave stability (1D collinear non-decay)**: an ion-acoustic wave cannot decay
collinearly into two ion-acoustic waves. -/
theorem ionAcoustic_nondecay_1D {c_s lD k₀ k₁ k₂ : ℝ}
    (hc : 0 < c_s) (hlD : 0 < lD) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) :
    ¬ IsDecayResonant1D (ionAcousticDisp c_s lD) (ionAcousticDisp c_s lD)
        (ionAcousticDisp c_s lD) k₀ k₁ k₂ :=
  nondecay_collinear_of_strictAnti_phaseVelocity
    (ionAcousticDisp_phaseVelocity_strictAnti hc hlD) hk₁ hk₂

/-- **Ion-acoustic wave stability (3D / general isotropic non-decay)**: in any normed vector space
`E` (including `ℝ³`), even non-collinear decay of an ion-acoustic wave into two nonzero
ion-acoustic waves is strictly impossible. -/
theorem ionAcoustic_nondecay_isotropic {E : Type*} [NormedAddCommGroup E]
    {c_s lD : ℝ} (hc : 0 < c_s) (hlD : 0 < lD)
    {k₀ k₁ k₂ : E} (hk₁ : k₁ ≠ 0) (hk₂ : k₂ ≠ 0) :
    ¬ IsDecayResonantVec
        (fun k : E => ionAcousticDisp c_s lD ‖k‖)
        (fun k : E => ionAcousticDisp c_s lD ‖k‖)
        (fun k : E => ionAcousticDisp c_s lD ‖k‖)
        k₀ k₁ k₂ :=
  nondecay_isotropic_of_monotone_strictAnti_phaseVelocity
    (ionAcousticDisp_strictMonoOn hc hlD).monotoneOn
    (ionAcousticDisp_phaseVelocity_strictAnti hc hlD)
    hk₁ hk₂

/-! ### Langmuir Wave Decay into Langmuir + Ion-Acoustic Wave -/

/-- Bohm–Gross Langmuir dispersion relation: `ω_L(k) = ω_pe + (3 v_Te² / (2 ω_pe)) k²`. -/
noncomputable def langmuirBG (ω_pe v_Te k : ℝ) : ℝ :=
  ω_pe + 3 * v_Te ^ 2 / (2 * ω_pe) * k ^ 2

/-- Long-wavelength (nondispersive) ion-acoustic dispersion `ω_s(k) = c_s |k|`. -/
noncomputable def ionAcousticLinear (c_s k : ℝ) : ℝ :=
  c_s * |k|

/-- Exact threshold wavenumber for Bohm–Gross Langmuir decay: `k_* = c_s ω_pe / (3 v_Te²)`. -/
noncomputable def langmuirDecayThreshold (ω_pe v_Te c_s : ℝ) : ℝ :=
  c_s * ω_pe / (3 * v_Te ^ 2)

/-- Bohm–Gross group velocity `dω_L/dk = (3 v_Te² / ω_pe) k` exceeds `c_s` iff `k > k_*`. -/
theorem langmuirBG_groupVelocity_gt_iff {ω_pe v_Te c_s k : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) :
    3 * v_Te ^ 2 / ω_pe * k > c_s ↔ k > langmuirDecayThreshold ω_pe v_Te c_s := by
  unfold langmuirDecayThreshold
  have hv2 : 0 < 3 * v_Te ^ 2 := by positivity
  have hrew : 3 * v_Te ^ 2 / ω_pe * k = 3 * v_Te ^ 2 * k / ω_pe := by ring
  constructor <;> intro h
  · rw [gt_iff_lt, div_lt_iff₀ hv2]
    have hlt : c_s < 3 * v_Te ^ 2 * k / ω_pe := by linarith
    have := (lt_div_iff₀ hω).mp hlt
    linarith
  · rw [gt_iff_lt] at h ⊢
    have h1 := (div_lt_iff₀ hv2).mp h
    rw [hrew]
    exact (lt_div_iff₀ hω).mpr (by linarith)

/-- **Exact resonant wavenumbers for Bohm–Gross Langmuir decay**: for `k₀ > k_*`, setting
`k₂ = 2(k₀ - k_*) > 0` and `k₁ = 2 k_* - k₀` satisfies the exact three-wave resonance
`ω_L(k₀) = ω_L(k₁) + c_s |k₂|` and `k₀ = k₁ + k₂`. -/
theorem langmuirBG_decay_solution {ω_pe v_Te c_s k₀ : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te)
    (hk₀ : langmuirDecayThreshold ω_pe v_Te c_s < k₀) :
    let k_star := langmuirDecayThreshold ω_pe v_Te c_s
    IsDecayResonant1D (langmuirBG ω_pe v_Te) (langmuirBG ω_pe v_Te)
      (ionAcousticLinear c_s) k₀ (2 * k_star - k₀) (2 * (k₀ - k_star)) := by
  intro k_star
  have hk2_pos : 0 < 2 * (k₀ - k_star) := by linarith
  refine ⟨?_, by ring⟩
  unfold langmuirBG ionAcousticLinear
  rw [abs_of_pos hk2_pos]
  dsimp [k_star, langmuirDecayThreshold]
  have hωne : ω_pe ≠ 0 := hω.ne'
  have hvne : v_Te ≠ 0 := hv.ne'
  field_simp [hωne, hvne]
  ring

/-- **Uniqueness and exact characterization of Bohm–Gross Langmuir decay**: for any `k₀ > 0` and
`k₂ ≠ 0`, `(k₀, k₁, k₂)` is a resonant Bohm–Gross decay into a Langmuir wave and a linear
ion-acoustic wave if and only if `k₀ > k_*`, `k₂ = 2(k₀ - k_*)`, and `k₁ = 2 k_* - k₀`. -/
theorem langmuirBG_decay_unique_iff {ω_pe v_Te c_s k₀ k₁ k₂ : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) (hc : 0 < c_s) (hk₀ : 0 < k₀) (hk₂ : k₂ ≠ 0) :
    IsDecayResonant1D (langmuirBG ω_pe v_Te) (langmuirBG ω_pe v_Te)
      (ionAcousticLinear c_s) k₀ k₁ k₂ ↔
      langmuirDecayThreshold ω_pe v_Te c_s < k₀ ∧
      k₂ = 2 * (k₀ - langmuirDecayThreshold ω_pe v_Te c_s) ∧
      k₁ = 2 * langmuirDecayThreshold ω_pe v_Te c_s - k₀ := by
  constructor
  · rintro ⟨hfreq, hk⟩
    unfold langmuirBG ionAcousticLinear at hfreq
    have hk1 : k₁ = k₀ - k₂ := by linarith
    rw [hk1] at hfreq
    have hcoeff_pos : 0 < 3 * v_Te ^ 2 / (2 * ω_pe) := by positivity
    have hdiff : 3 * v_Te ^ 2 / (2 * ω_pe) * (k₂ * (2 * k₀ - k₂)) = c_s * |k₂| := by
      linarith
    have hk2_pos : 0 < k₂ := by
      by_contra hle
      have hneg : k₂ < 0 := lt_of_le_of_ne (not_lt.mp hle) hk₂
      have hlhs_neg : 3 * v_Te ^ 2 / (2 * ω_pe) * (k₂ * (2 * k₀ - k₂)) < 0 := by
        have h2k : 0 < 2 * k₀ - k₂ := by linarith
        have hprod : k₂ * (2 * k₀ - k₂) < 0 := mul_neg_of_neg_of_pos hneg h2k
        exact mul_neg_of_pos_of_neg hcoeff_pos hprod
      have hrhs_pos : 0 < c_s * |k₂| := mul_pos hc (abs_pos.mpr hk₂)
      linarith
    rw [abs_of_pos hk2_pos] at hdiff
    have hlin : 3 * v_Te ^ 2 / (2 * ω_pe) * (2 * k₀ - k₂) = c_s := by
      have : (3 * v_Te ^ 2 / (2 * ω_pe) * (2 * k₀ - k₂)) * k₂ = c_s * k₂ := by linarith
      exact mul_right_cancel₀ hk₂ this
    have hk2_eq : k₂ = 2 * (k₀ - langmuirDecayThreshold ω_pe v_Te c_s) := by
      unfold langmuirDecayThreshold
      have hωne : ω_pe ≠ 0 := hω.ne'
      have hvne : v_Te ≠ 0 := hv.ne'
      field_simp [hωne, hvne] at hlin ⊢
      linarith
    refine ⟨by linarith, hk2_eq, by linarith⟩
  · rintro ⟨hgt, rfl, rfl⟩
    exact langmuirBG_decay_solution hω hv hgt

/-- **Exact threshold existence criterion for Bohm–Gross Langmuir decay**: for `k₀ > 0`, a
nontrivial (`k₂ ≠ 0`) resonant decay `ω_L(k₀) = ω_L(k₁) + c_s |k₂|` exists if and only if
`k₀ > k_* = c_s ω_pe / (3 v_Te²)`. -/
theorem langmuirBG_decay_exists_iff {ω_pe v_Te c_s k₀ : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) (hc : 0 < c_s) (hk₀ : 0 < k₀) :
    (∃ k₁ k₂ : ℝ, k₂ ≠ 0 ∧
      IsDecayResonant1D (langmuirBG ω_pe v_Te) (langmuirBG ω_pe v_Te)
        (ionAcousticLinear c_s) k₀ k₁ k₂) ↔
      langmuirDecayThreshold ω_pe v_Te c_s < k₀ := by
  constructor
  · rintro ⟨k₁, k₂, hk₂, hres⟩
    exact ((langmuirBG_decay_unique_iff hω hv hc hk₀ hk₂).mp hres).1
  · intro hgt
    refine ⟨2 * langmuirDecayThreshold ω_pe v_Te c_s - k₀,
            2 * (k₀ - langmuirDecayThreshold ω_pe v_Te c_s),
            by linarith,
            langmuirBG_decay_solution hω hv hgt⟩

/-- **Co-propagating vs. backscattered daughter Langmuir wave**: for the unique resonant daughter
wavenumber `k₁ = 2 k_* - k₀`:
- if `k_* < k₀ < 2 k_*`, then `k₁ > 0` (co-propagating Langmuir wave);
- if `k₀ > 2 k_*`, then `k₁ < 0` (backscattered Langmuir wave). -/
theorem langmuirBG_decay_direction {ω_pe v_Te c_s k₀ : ℝ} :
    let k_star := langmuirDecayThreshold ω_pe v_Te c_s
    let k₁ := 2 * k_star - k₀
    (k_star < k₀ ∧ k₀ < 2 * k_star → 0 < k₁) ∧
    (2 * k_star < k₀ → k₁ < 0) := by
  dsimp only
  constructor
  · rintro ⟨_, h2⟩; linarith
  · intro h2; linarith

/-! ### Exact Square-Root Langmuir Dispersion Decay via IVT & MVT -/

/-- Exact square-root Langmuir dispersion relation: `ω_L^ex(k) = √(ω_pe² + 3 v_Te² k²)`. -/
noncomputable def langmuirExact (ω_pe v_Te k : ℝ) : ℝ :=
  Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * k ^ 2)

/-- Exact group velocity of the square-root Langmuir dispersion:
`v_g^ex(k) = 3 v_Te² k / √(ω_pe² + 3 v_Te² k²)`. -/
noncomputable def langmuirExactGroupVel (ω_pe v_Te k : ℝ) : ℝ :=
  3 * v_Te ^ 2 * k / Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * k ^ 2)

/-- Exact threshold wavenumber for the square-root Langmuir dispersion (valid when
`c_s < √3 v_Te`): `k_*^ex = c_s ω_pe / √(3 v_Te² (3 v_Te² - c_s²))`. -/
noncomputable def langmuirExactThreshold (ω_pe v_Te c_s : ℝ) : ℝ :=
  c_s * ω_pe / Real.sqrt (3 * v_Te ^ 2 * (3 * v_Te ^ 2 - c_s ^ 2))

private lemma hasDerivAt_langmuirExact {ω_pe v_Te : ℝ} (hω : 0 < ω_pe) (k : ℝ) :
    HasDerivAt (langmuirExact ω_pe v_Te) (langmuirExactGroupVel ω_pe v_Te k) k := by
  unfold langmuirExact langmuirExactGroupVel
  have hpos : 0 < ω_pe ^ 2 + 3 * v_Te ^ 2 * k ^ 2 := by positivity
  have hinner : HasDerivAt (fun x : ℝ => ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2)
      (0 + 3 * v_Te ^ 2 * (2 * k ^ (2 - 1))) k :=
    (hasDerivAt_const k (ω_pe ^ 2)).fun_add ((hasDerivAt_pow 2 k).const_mul (3 * v_Te ^ 2))
  have hrpow := hinner.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hpos.ne')
  have hfun : (fun x : ℝ => Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2)) =
      (fun x : ℝ => (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) ^ (1 / 2 : ℝ)) := by
    ext x; exact Real.sqrt_eq_rpow _
  rw [hfun]
  convert hrpow using 1
  have hsub : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
  rw [hsub, Real.rpow_neg hpos.le, ← Real.sqrt_eq_rpow]
  simp only [Nat.reduceSub, pow_one, zero_add]
  ring

private lemma langmuirExactGroupVel_strictMono {ω_pe v_Te : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) :
    StrictMono (langmuirExactGroupVel ω_pe v_Te) := by
  intro x y hxy
  unfold langmuirExactGroupVel
  have hdx : 0 < Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hdy : 0 < Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [div_lt_div_iff₀ hdx hdy]
  have hcoef : 0 < 3 * v_Te ^ 2 := by positivity
  have hmain : x * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2) <
      y * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) := by
    by_cases hx : x ≤ 0
    · by_cases hy : 0 ≤ y
      · have h1 : x * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hx hdy.le
        have h2 : 0 ≤ y * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) :=
          mul_nonneg hy hdx.le
        rcases eq_or_lt_of_le hx with rfl | hx_lt
        · exact lt_of_le_of_lt h1 (mul_pos (by linarith) hdx)
        · exact lt_of_lt_of_le (mul_neg_of_neg_of_pos hx_lt hdy) h2
      · push Not at hy
        have hsq : y ^ 2 < x ^ 2 := by nlinarith
        have hsq_lt : (y * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2)) ^ 2 <
            (x * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          have : x ^ 2 * (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2) -
              y ^ 2 * (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) = ω_pe ^ 2 * (x ^ 2 - y ^ 2) := by ring
          nlinarith [mul_pos (sq_pos_of_pos hω) (sub_pos.mpr hsq)]
        have hnx : x * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2) < 0 :=
          mul_neg_of_neg_of_pos (by linarith) hdy
        have hny : y * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) < 0 :=
          mul_neg_of_neg_of_pos hy hdx
        nlinarith
    · push Not at hx
      have hy : 0 < y := lt_trans hx hxy
      have hsq : x ^ 2 < y ^ 2 := by nlinarith
      have hsq_lt : (x * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2)) ^ 2 <
          (y * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2)) ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        have : y ^ 2 * (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) -
            x ^ 2 * (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2) = ω_pe ^ 2 * (y ^ 2 - x ^ 2) := by ring
        nlinarith [mul_pos (sq_pos_of_pos hω) (sub_pos.mpr hsq)]
      have hpx : 0 < x * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * y ^ 2) := mul_pos hx hdy
      have hpy : 0 < y * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * x ^ 2) := mul_pos hy hdx
      nlinarith
  nlinarith

/-- The exact Langmuir group velocity exceeds `c_s` if and only if `c_s < √3 v_Te` (i.e.
`c_s² < 3 v_Te²`) and `k₀ > k_*^ex` (for `k₀ > 0`). -/
theorem langmuirExact_groupVel_gt_iff {ω_pe v_Te c_s k₀ : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) (hc : 0 < c_s) (hk₀ : 0 < k₀) :
    langmuirExactGroupVel ω_pe v_Te k₀ > c_s ↔
      c_s ^ 2 < 3 * v_Te ^ 2 ∧ langmuirExactThreshold ω_pe v_Te c_s < k₀ := by
  unfold langmuirExactGroupVel langmuirExactThreshold
  have hden : 0 < Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * k₀ ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hnum : 0 < 3 * v_Te ^ 2 * k₀ := by positivity
  have hstep1 : c_s < 3 * v_Te ^ 2 * k₀ / Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * k₀ ^ 2) ↔
      c_s ^ 2 * ω_pe ^ 2 < 3 * v_Te ^ 2 * (3 * v_Te ^ 2 - c_s ^ 2) * k₀ ^ 2 := by
    rw [lt_div_iff₀ hden]
    constructor
    · intro h
      have hsq : (c_s * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * k₀ ^ 2)) ^ 2 <
          (3 * v_Te ^ 2 * k₀) ^ 2 := by nlinarith [mul_pos hc hden]
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    · intro h
      have hsq : (c_s * Real.sqrt (ω_pe ^ 2 + 3 * v_Te ^ 2 * k₀ ^ 2)) ^ 2 <
          (3 * v_Te ^ 2 * k₀) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        linarith
      nlinarith [mul_pos hc hden]
  rw [gt_iff_lt, hstep1]
  constructor
  · intro h
    have hsub : 0 < 3 * v_Te ^ 2 - c_s ^ 2 := by
      by_contra hle
      have hle' : 3 * v_Te ^ 2 - c_s ^ 2 ≤ 0 := not_lt.mp hle
      have hnp : 3 * v_Te ^ 2 * (3 * v_Te ^ 2 - c_s ^ 2) * k₀ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle') (by positivity)
      have hpos : 0 < c_s ^ 2 * ω_pe ^ 2 := by positivity
      linarith
    refine ⟨by linarith, ?_⟩
    have hrad : 0 < 3 * v_Te ^ 2 * (3 * v_Te ^ 2 - c_s ^ 2) := by positivity
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hrad)]
    have hsq : (c_s * ω_pe) ^ 2 <
        (k₀ * Real.sqrt (3 * v_Te ^ 2 * (3 * v_Te ^ 2 - c_s ^ 2))) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le]
      linarith
    nlinarith [mul_pos hc hω, mul_pos hk₀ (Real.sqrt_pos.mpr hrad)]
  · rintro ⟨hcs, hkgt⟩
    have hrad : 0 < 3 * v_Te ^ 2 * (3 * v_Te ^ 2 - c_s ^ 2) := by
      have : 0 < 3 * v_Te ^ 2 - c_s ^ 2 := by linarith
      positivity
    have hmul := (div_lt_iff₀ (Real.sqrt_pos.mpr hrad)).mp hkgt
    have hsq : (c_s * ω_pe) ^ 2 <
        (k₀ * Real.sqrt (3 * v_Te ^ 2 * (3 * v_Te ^ 2 - c_s ^ 2))) ^ 2 := by
      nlinarith [mul_pos hc hω, mul_pos hk₀ (Real.sqrt_pos.mpr hrad)]
    rw [mul_pow, mul_pow, Real.sq_sqrt hrad.le] at hsq
    linarith

/-- **Existence of exact resonant Langmuir decay via IVT (linear ion-acoustic)**: for the exact
square-root Langmuir dispersion `ω_L^ex(k) = √(ω_pe² + 3 v_Te² k²)` coupled to `ω_s(k) = c_s |k|`,
whenever `c_s² < 3 v_Te²` and `k₀ > k_*^ex`, there exist `k₁` and `k₂ ∈ (0, 2 k₀)` satisfying the
exact decay resonance `ω_L^ex(k₀) = ω_L^ex(k₁) + c_s |k₂|` and `k₀ = k₁ + k₂`. -/
theorem langmuirExact_decay_exists_ivt {ω_pe v_Te c_s k₀ : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) (hc : 0 < c_s) (hk₀ : 0 < k₀)
    (hcs : c_s ^ 2 < 3 * v_Te ^ 2)
    (hgt : langmuirExactThreshold ω_pe v_Te c_s < k₀) :
    ∃ k₁ k₂ : ℝ, 0 < k₂ ∧ k₂ < 2 * k₀ ∧
      IsDecayResonant1D (langmuirExact ω_pe v_Te) (langmuirExact ω_pe v_Te)
        (ionAcousticLinear c_s) k₀ k₁ k₂ := by
  set f : ℝ → ℝ := fun k₂ =>
    langmuirExact ω_pe v_Te k₀ - langmuirExact ω_pe v_Te (k₀ - k₂) - c_s * k₂
  have hf_deriv : ∀ t : ℝ, HasDerivAt f (langmuirExactGroupVel ω_pe v_Te (k₀ - t) - c_s) t := by
    intro t
    have hsub : HasDerivAt (fun s : ℝ => k₀ - s) (-1) t := by
      simpa using (hasDerivAt_const t k₀).fun_sub (hasDerivAt_id t)
    have hcomp : HasDerivAt (fun s : ℝ => langmuirExact ω_pe v_Te (k₀ - s))
        (langmuirExactGroupVel ω_pe v_Te (k₀ - t) * (-1)) t :=
      (hasDerivAt_langmuirExact hω (k₀ - t)).comp t hsub
    have h1 := (hasDerivAt_const t (langmuirExact ω_pe v_Te k₀)).fun_sub hcomp
    have h2 : HasDerivAt (fun s : ℝ => c_s * s) c_s t := by
      simpa [mul_one] using (hasDerivAt_id t).const_mul c_s
    convert h1.fun_sub h2 using 1
    ring
  have hf0 : f 0 = 0 := by simp [f]
  have hf'_pos : 0 < langmuirExactGroupVel ω_pe v_Te k₀ - c_s := by
    have := (langmuirExact_groupVel_gt_iff hω hv hc hk₀).mpr ⟨hcs, hgt⟩
    linarith
  have hf0_deriv : HasDerivAt f (langmuirExactGroupVel ω_pe v_Te k₀ - c_s) 0 := by
    simpa using hf_deriv 0
  have hslope := hf0_deriv.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t⁻¹ • (f (0 + t) - f 0) :=
    hslope.eventually (Ioi_mem_nhds hf'_pos)
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 2 * k₀ :=
    eventually_nhdsWithin_of_eventually_nhds (Iio_mem_nhds (by linarith))
  obtain ⟨δ, ⟨hδ_slope, hδ_lt⟩, hδ_pos⟩ := ((hev.and hev2).and self_mem_nhdsWithin).exists
  have hδ_pos' : 0 < δ := hδ_pos
  have hfδ_pos : 0 < f δ := by
    simp only [smul_eq_mul, zero_add, hf0, sub_zero] at hδ_slope
    have := mul_pos hδ_pos' hδ_slope
    rwa [mul_inv_cancel_left₀ hδ_pos'.ne'] at this
  have hf2k : f (2 * k₀) = -(2 * c_s * k₀) := by
    dsimp [f, langmuirExact]
    have hsq : (k₀ - 2 * k₀) ^ 2 = k₀ ^ 2 := by ring
    rw [hsq]
    ring
  have hf2k_neg : f (2 * k₀) < 0 := by rw [hf2k]; nlinarith
  have hf_cont : ContinuousOn f (Icc δ (2 * k₀)) :=
    fun t _ => (hf_deriv t).continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Icc (f (2 * k₀)) (f δ) := ⟨hf2k_neg.le, hfδ_pos.le⟩
  obtain ⟨k₂, hk₂_mem, hfk₂⟩ := intermediate_value_Icc' hδ_lt.le hf_cont h0_mem
  have hk₂_pos : 0 < k₂ := lt_of_lt_of_le hδ_pos' hk₂_mem.1
  have hk₂_lt : k₂ < 2 * k₀ := by
    refine lt_of_le_of_ne hk₂_mem.2 ?_
    intro heq
    rw [heq] at hfk₂
    linarith
  refine ⟨k₀ - k₂, k₂, hk₂_pos, hk₂_lt, ?_, by ring⟩
  unfold ionAcousticLinear
  rw [abs_of_pos hk₂_pos]
  dsimp [f] at hfk₂
  linarith

/-- **Complete threshold characterization for exact square-root Langmuir decay**: for `k₀ > 0`,
a nontrivial (`k₂ ≠ 0`) decay resonance `ω_L^ex(k₀) = ω_L^ex(k₁) + c_s |k₂|` exists if and only
if `c_s² < 3 v_Te²` and `k₀ > k_*^ex`. -/
theorem langmuirExact_decay_exists_iff {ω_pe v_Te c_s k₀ : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) (hc : 0 < c_s) (hk₀ : 0 < k₀) :
    (∃ k₁ k₂ : ℝ, k₂ ≠ 0 ∧
      IsDecayResonant1D (langmuirExact ω_pe v_Te) (langmuirExact ω_pe v_Te)
        (ionAcousticLinear c_s) k₀ k₁ k₂) ↔
      c_s ^ 2 < 3 * v_Te ^ 2 ∧ langmuirExactThreshold ω_pe v_Te c_s < k₀ := by
  constructor
  · rintro ⟨k₁, k₂, hk₂, hfreq, hk⟩
    rw [← langmuirExact_groupVel_gt_iff hω hv hc hk₀]
    unfold ionAcousticLinear at hfreq
    have hk1 : k₁ = k₀ - k₂ := by linarith
    rw [hk1] at hfreq
    have hk2_pos : 0 < k₂ := by
      by_contra hle
      have hneg : k₂ < 0 := lt_of_le_of_ne (not_lt.mp hle) hk₂
      have hsq : k₀ ^ 2 < (k₀ - k₂) ^ 2 := by nlinarith
      have hlt : langmuirExact ω_pe v_Te k₀ < langmuirExact ω_pe v_Te (k₀ - k₂) := by
        unfold langmuirExact
        exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hv])
      have : 0 < c_s * |k₂| := mul_pos hc (abs_pos.mpr hk₂)
      linarith
    rw [abs_of_pos hk2_pos] at hfreq
    have hcont : ContinuousOn (langmuirExact ω_pe v_Te) (Icc (k₀ - k₂) k₀) :=
      fun x _ => (hasDerivAt_langmuirExact hω x).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (langmuirExact ω_pe v_Te) (Ioo (k₀ - k₂) k₀) :=
      fun x _ => (hasDerivAt_langmuirExact hω x).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc_mem, hmv⟩ :=
      exists_deriv_eq_slope (langmuirExact ω_pe v_Te) (by linarith : k₀ - k₂ < k₀) hcont hdiff
    have hderiv_c : deriv (langmuirExact ω_pe v_Te) c = langmuirExactGroupVel ω_pe v_Te c :=
      (hasDerivAt_langmuirExact hω c).deriv
    rw [hderiv_c] at hmv
    have hvg_eq : langmuirExactGroupVel ω_pe v_Te c = c_s := by
      have hnum : langmuirExact ω_pe v_Te k₀ - langmuirExact ω_pe v_Te (k₀ - k₂) = c_s * k₂ := by
        linarith
      have hden : k₀ - (k₀ - k₂) = k₂ := by ring
      rw [hnum, hden, mul_div_cancel_right₀ _ hk₂] at hmv
      exact hmv
    have hstrict := langmuirExactGroupVel_strictMono hω hv hc_mem.2
    linarith
  · rintro ⟨hcs, hgt⟩
    obtain ⟨k₁, k₂, hk₂_pos, _, hres⟩ := langmuirExact_decay_exists_ivt hω hv hc hk₀ hcs hgt
    exact ⟨k₁, k₂, hk₂_pos.ne', hres⟩

/-- **Existence of exact resonant Langmuir decay into dispersive ion-acoustic waves via IVT**:
coupling the exact square-root Langmuir dispersion `ω_L^ex` to the full dispersive ion-acoustic
relation `ω_s(k) = c_s k / √(1 + k² lD²)`, whenever `c_s² < 3 v_Te²` and `k₀ > k_*^ex`,
there exists a resonant decay solution with `k₂ ∈ (0, 2 k₀)`. -/
theorem langmuirExact_dispersiveIonAcoustic_decay_exists_ivt
    {ω_pe v_Te c_s lD k₀ : ℝ}
    (hω : 0 < ω_pe) (hv : 0 < v_Te) (hc : 0 < c_s) (hk₀ : 0 < k₀)
    (hcs : c_s ^ 2 < 3 * v_Te ^ 2)
    (hgt : langmuirExactThreshold ω_pe v_Te c_s < k₀) :
    ∃ k₁ k₂ : ℝ, 0 < k₂ ∧ k₂ < 2 * k₀ ∧
      IsDecayResonant1D (langmuirExact ω_pe v_Te) (langmuirExact ω_pe v_Te)
        (ionAcousticDisp c_s lD) k₀ k₁ k₂ := by
  set g : ℝ → ℝ := fun k₂ =>
    langmuirExact ω_pe v_Te k₀ - langmuirExact ω_pe v_Te (k₀ - k₂) -
      ionAcousticDisp c_s lD k₂
  have hg_cont : Continuous g := by
    unfold g langmuirExact ionAcousticDisp
    refine Continuous.sub (Continuous.sub continuous_const ?_) ?_
    · exact Continuous.sqrt (by fun_prop)
    · refine Continuous.div (by fun_prop) (Continuous.sqrt (by fun_prop)) ?_
      intro x
      exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hge_lin : ∀ k₂ : ℝ, 0 ≤ k₂ →
      langmuirExact ω_pe v_Te k₀ - langmuirExact ω_pe v_Te (k₀ - k₂) - c_s * k₂ ≤ g k₂ := by
    intro k₂ hk₂
    dsimp [g, ionAcousticDisp]
    have hsqrt_ge : 1 ≤ Real.sqrt (1 + k₂ ^ 2 * lD ^ 2) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + k₂ ^ 2 * lD ^ 2) :=
          Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))
    have hdiv_le : c_s * k₂ / Real.sqrt (1 + k₂ ^ 2 * lD ^ 2) ≤ c_s * k₂ :=
      div_le_self (by positivity) hsqrt_ge
    linarith
  obtain ⟨k₁L, k₂L, hk₂L_pos, hk₂L_lt, hresL⟩ :=
    langmuirExact_decay_exists_ivt hω hv hc hk₀ hcs hgt
  have hgk2L : 0 ≤ g k₂L := by
    have h1 := hge_lin k₂L hk₂L_pos.le
    rcases hresL with ⟨hfreq, hk⟩
    unfold ionAcousticLinear at hfreq
    rw [abs_of_pos hk₂L_pos] at hfreq
    have hk1L : k₁L = k₀ - k₂L := by linarith
    rw [hk1L] at hfreq
    linarith
  have hg2k_neg : g (2 * k₀) < 0 := by
    dsimp [g, langmuirExact, ionAcousticDisp]
    have hsq : (k₀ - 2 * k₀) ^ 2 = k₀ ^ 2 := by ring
    rw [hsq, sub_self, zero_sub, neg_lt_zero]
    positivity
  have h0_mem : (0 : ℝ) ∈ Icc (g (2 * k₀)) (g k₂L) := ⟨hg2k_neg.le, hgk2L⟩
  obtain ⟨k₂, hk₂_mem, hgk₂⟩ := intermediate_value_Icc' hk₂L_lt.le hg_cont.continuousOn h0_mem
  have hk₂_pos : 0 < k₂ := lt_of_lt_of_le hk₂L_pos hk₂_mem.1
  have hk₂_lt : k₂ < 2 * k₀ := by
    refine lt_of_le_of_ne hk₂_mem.2 ?_
    intro heq
    rw [heq] at hgk₂
    linarith
  refine ⟨k₀ - k₂, k₂, hk₂_pos, hk₂_lt, ?_, by ring⟩
  dsimp [g] at hgk₂
  linarith

/-! ## Part 2: Linearized Parametric Coupled-Mode Equations & Exact Decay Growth Rate -/

/-! ### 2A. Decay Coupling (`ω₀ ≈ ω₁ + ω₂`, mismatch `Δ = ω₀ - ω₁ - ω₂`) -/

/-- Linearized parametric decay coupled-mode ODEs:
`ȧ₁(t) = V a₀ ā₂(t) e^{-i Δ t}`, `ȧ₂(t) = V a₀ ā₁(t) e^{-i Δ t}`. -/
def IsDecayLinearSolution (V a₀ : ℂ) (Δ : ℝ) (a₁ a₂ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt a₁ (V * a₀ * conj (a₂ t) * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))) t ∧
    HasDerivAt a₂ (V * a₀ * conj (a₁ t) * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))) t

/-- Rotating-frame amplitude `b₁(t) = a₁(t) e^{i (Δ/2) t}`. -/
noncomputable def decayRotB1 (Δ : ℝ) (a₁ : ℝ → ℂ) (t : ℝ) : ℂ :=
  a₁ t * Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))

/-- Rotating-frame conjugate amplitude `b₂(t) = ā₂(t) e^{-i (Δ/2) t}`. -/
noncomputable def decayRotB2 (Δ : ℝ) (a₂ : ℝ → ℂ) (t : ℝ) : ℂ :=
  conj (a₂ t) * Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))

/-- **Rotating-frame reduction for parametric decay**: `(a₁, a₂)` solves the non-autonomous
decay ODEs implies `(b₁, b₂)` solves the autonomous linear system
`ḃ₁ = i (Δ/2) b₁ + V a₀ b₂`, `ḃ₂ = conj(V a₀) b₁ - i (Δ/2) b₂`. -/
theorem decay_rotating_frame_ode {V a₀ : ℂ} {Δ : ℝ} {a₁ a₂ : ℝ → ℂ}
    (hsol : IsDecayLinearSolution V a₀ Δ a₁ a₂) (t : ℝ) :
    HasDerivAt (decayRotB1 Δ a₁)
      (Complex.I * ((Δ / 2 : ℝ) : ℂ) * decayRotB1 Δ a₁ t + V * a₀ * decayRotB2 Δ a₂ t) t ∧
    HasDerivAt (decayRotB2 Δ a₂)
      (conj (V * a₀) * decayRotB1 Δ a₁ t -
        Complex.I * ((Δ / 2 : ℝ) : ℂ) * decayRotB2 Δ a₂ t) t := by
  obtain ⟨h1, h2⟩ := hsol t
  have hexp_pos : HasDerivAt
      (fun s : ℝ => Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (s : ℂ)))
      (Complex.I * ((Δ / 2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) t :=
    hasDerivAt_ofReal_mul_exp (Complex.I * ((Δ / 2 : ℝ) : ℂ)) t
  have hexp_neg : HasDerivAt
      (fun s : ℝ => Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (s : ℂ)))
      ((-Complex.I * ((Δ / 2 : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) t :=
    hasDerivAt_ofReal_mul_exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ)) t
  constructor
  · unfold decayRotB1
    have hm := h1.fun_mul hexp_pos
    convert hm using 1
    dsimp [decayRotB2]
    have hexp_comb :
        Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ)) *
          Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      Complex.I * ((Δ / 2 : ℝ) : ℂ) *
          (a₁ t * Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) +
        V * a₀ * (conj (a₂ t) * Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)))
      _ = V * a₀ * conj (a₂ t) *
            (Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ)) *
              Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) +
          a₁ t * (Complex.I * ((Δ / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) := by
          rw [hexp_comb]; ring
      _ = V * a₀ * conj (a₂ t) * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ)) *
            Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)) +
          a₁ t * (Complex.I * ((Δ / 2 : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) := by ring
  · unfold decayRotB2
    have h2c := hasDerivAt_conj h2
    have hm := h2c.fun_mul hexp_neg
    convert hm using 1
    dsimp [decayRotB1]
    have hconj_exp :
        conj (Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))) =
        Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_conj]
      congr 1
      simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
      ring
    have hexp_comb :
        Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)) =
        Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hconj_exp]
    calc
      conj V * conj a₀ *
          (a₁ t * Complex.exp (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) -
        Complex.I * ((Δ / 2 : ℝ) : ℂ) *
          (conj (a₂ t) * Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)))
      _ = conj V * conj a₀ * a₁ t *
            (Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ)) *
              Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) +
          conj (a₂ t) * (-Complex.I * ((Δ / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) := by
          rw [hexp_comb]; ring
      _ = conj V * conj a₀ * a₁ t * Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ)) *
            Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ)) +
          conj (a₂ t) * (-Complex.I * ((Δ / 2 : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (t : ℂ))) := by ring

/-- The `2 × 2` rotating-frame matrix for parametric decay:
`M = [[i Δ/2, V a₀], [conj(V a₀), -i Δ/2]]`. -/
noncomputable def decayMatrix (V a₀ : ℂ) (Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * ((Δ / 2 : ℝ) : ℂ), V * a₀;
     conj (V * a₀), -Complex.I * ((Δ / 2 : ℝ) : ℂ)]

/-- **Exact characteristic equation for parametric decay**:
`det(λ I - M) = λ² - (‖V a₀‖² - (Δ/2)²)`, so `λ` is an eigenvalue iff
`λ² = ‖V a₀‖² - (Δ/2)²`. -/
theorem decay_characteristic_eq (V a₀ : ℂ) (Δ : ℝ) (μ : ℂ) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - decayMatrix V a₀ Δ) =
      μ ^ 2 - ((‖V * a₀‖ ^ 2 - (Δ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold decayMatrix
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_sub]
  have hnorm : (V * a₀) * conj (V * a₀) = ((‖V * a₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast at hnorm ⊢
  linear_combination -hnorm - ((Δ : ℂ) / 2) ^ 2 * hI2

/-- **Exact parametric decay instability criterion**: writing `γ₀ = ‖V a₀‖`, a strictly positive
real growth rate `γ > 0` satisfying `γ² = γ₀² - (Δ/2)²` exists if and only if `|Δ| < 2 γ₀`. -/
theorem decay_instability_criterion (V a₀ : ℂ) (Δ : ℝ) :
    (∃ γ : ℝ, 0 < γ ∧ γ ^ 2 = ‖V * a₀‖ ^ 2 - (Δ / 2) ^ 2) ↔ |Δ| < 2 * ‖V * a₀‖ := by
  set γ₀ := ‖V * a₀‖
  have hγ₀ : 0 ≤ γ₀ := norm_nonneg _
  constructor
  · rintro ⟨γ, hγ, hsq⟩
    have hpos : 0 < γ₀ ^ 2 - (Δ / 2) ^ 2 := by nlinarith
    have hlt : (|Δ| / 2) ^ 2 < γ₀ ^ 2 := by
      rw [div_pow, sq_abs]
      linarith
    have habs : |Δ| / 2 < γ₀ := by nlinarith [abs_nonneg Δ]
    linarith
  · intro hlt
    have hpos : 0 < γ₀ ^ 2 - (Δ / 2) ^ 2 := by
      have h1 : (|Δ| / 2) ^ 2 < γ₀ ^ 2 := by nlinarith [abs_nonneg Δ]
      rw [div_pow, sq_abs] at h1
      linarith
    refine ⟨Real.sqrt (γ₀ ^ 2 - (Δ / 2) ^ 2), Real.sqrt_pos.mpr hpos, Real.sq_sqrt hpos.le⟩

/-- Parametric decay growth rate `γ = √(‖V a₀‖² - (Δ/2)²)`. -/
noncomputable def decayGrowthRate (V a₀ : ℂ) (Δ : ℝ) : ℝ :=
  Real.sqrt (‖V * a₀‖ ^ 2 - (Δ / 2) ^ 2)

/-- **Maximum growth rate at exact resonance**: for any mismatch `Δ`,
`γ(Δ) ≤ ‖V a₀‖`, with equality `γ(0) = ‖V a₀‖` at exact resonance `Δ = 0`. -/
theorem decayGrowthRate_le_and_resonance (V a₀ : ℂ) (Δ : ℝ) :
    decayGrowthRate V a₀ Δ ≤ ‖V * a₀‖ ∧ decayGrowthRate V a₀ 0 = ‖V * a₀‖ := by
  unfold decayGrowthRate
  constructor
  · calc Real.sqrt (‖V * a₀‖ ^ 2 - (Δ / 2) ^ 2)
      _ ≤ Real.sqrt (‖V * a₀‖ ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = ‖V * a₀‖ := Real.sqrt_sq (norm_nonneg _)
  · rw [zero_div, zero_pow two_ne_zero, sub_zero, Real.sqrt_sq (norm_nonneg _)]

/-- Explicit growing eigenmode `a₁(t) = c (V a₀) e^{(γ - i Δ/2) t}` for the linearized
parametric decay instability. -/
noncomputable def decayEigenmodeA1 (V a₀ : ℂ) (Δ c t : ℝ) : ℂ :=
  (c : ℂ) * (V * a₀) *
    Complex.exp (((decayGrowthRate V a₀ Δ : ℂ) - Complex.I * ((Δ / 2 : ℝ) : ℂ)) * (t : ℂ))

/-- Explicit growing eigenmode `a₂(t) = c (γ + i Δ/2) e^{(γ - i Δ/2) t}` for the linearized
parametric decay instability. -/
noncomputable def decayEigenmodeA2 (V a₀ : ℂ) (Δ c t : ℝ) : ℂ :=
  (c : ℂ) * ((decayGrowthRate V a₀ Δ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)) *
    Complex.exp (((decayGrowthRate V a₀ Δ : ℂ) - Complex.I * ((Δ / 2 : ℝ) : ℂ)) * (t : ℂ))

/-- **Explicit growing eigenmode solves the linearized parametric decay ODEs** whenever
`|Δ| < 2 ‖V a₀‖`, for any real amplitude factor `c`. -/
theorem decayEigenmode_solves_ode {V a₀ : ℂ} {Δ : ℝ}
    (hinst : |Δ| < 2 * ‖V * a₀‖) (c : ℝ) :
    IsDecayLinearSolution V a₀ Δ (decayEigenmodeA1 V a₀ Δ c) (decayEigenmodeA2 V a₀ Δ c) := by
  set γ := decayGrowthRate V a₀ Δ
  set α : ℂ := (γ : ℂ) - Complex.I * ((Δ / 2 : ℝ) : ℂ)
  have hγsq_real : γ ^ 2 + (Δ / 2) ^ 2 = ‖V * a₀‖ ^ 2 := by
    dsimp [γ, decayGrowthRate]
    have hnn : 0 ≤ ‖V * a₀‖ ^ 2 - (Δ / 2) ^ 2 := by
      have : (|Δ| / 2) ^ 2 < ‖V * a₀‖ ^ 2 := by nlinarith [abs_nonneg Δ, norm_nonneg (V * a₀)]
      rw [div_pow, sq_abs] at this
      linarith
    rw [Real.sq_sqrt hnn]
    ring
  have hγsq : ((γ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)) * α = (V * a₀) * conj (V * a₀) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    dsimp [α]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    have hcast : ((γ ^ 2 + (Δ / 2) ^ 2 : ℝ) : ℂ) = ((‖V * a₀‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hγsq_real
    rw [← hcast]
    push_cast
    linear_combination -((Δ : ℂ) / 2) ^ 2 * hI2
  intro t
  have hexp := hasDerivAt_ofReal_mul_exp α t
  have hconj_exp :
      conj (Complex.exp (α * (t : ℂ))) * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ)) =
        Complex.exp (α * (t : ℂ)) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    dsimp [α]
    simp only [map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
    push_cast
    ring
  constructor
  · unfold decayEigenmodeA1 decayEigenmodeA2
    have h1 := hexp.const_mul ((c : ℂ) * (V * a₀))
    convert h1 using 1
    simp only [map_mul, map_add, Complex.conj_ofReal, Complex.conj_I]
    calc
      V * a₀ * ((c : ℂ) * ((γ : ℂ) + -Complex.I * ((Δ / 2 : ℝ) : ℂ)) *
          conj (Complex.exp (α * (t : ℂ)))) * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))
      _ = (c : ℂ) * (V * a₀) * α *
            (conj (Complex.exp (α * (t : ℂ))) * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))) := by
          dsimp [α]; ring
      _ = (c : ℂ) * (V * a₀) * (α * Complex.exp (α * (t : ℂ))) := by
          rw [hconj_exp]; ring
  · unfold decayEigenmodeA1 decayEigenmodeA2
    have h2 := hexp.const_mul ((c : ℂ) * ((γ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)))
    convert h2 using 1
    simp only [map_mul, Complex.conj_ofReal]
    calc
      V * a₀ * ((c : ℂ) * (conj V * conj a₀) * conj (Complex.exp (α * (t : ℂ)))) *
          Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))
      _ = (c : ℂ) * ((V * a₀) * conj (V * a₀)) *
            (conj (Complex.exp (α * (t : ℂ))) * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))) := by
          simp only [map_mul]; ring
      _ = (c : ℂ) * (((γ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)) * α) *
            Complex.exp (α * (t : ℂ)) := by
          rw [hconj_exp, ← hγsq]
      _ = (c : ℂ) * ((γ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)) *
            (α * Complex.exp (α * (t : ℂ))) := by ring

/-- **Exponential amplitude growth of the parametric decay eigenmode**: when `|Δ| < 2 ‖V a₀‖`
and `c > 0`, both daughter wave amplitudes satisfy `‖a₁(t)‖ = ‖a₂(t)‖ = c ‖V a₀‖ e^{γ t}` and
diverge to `+∞` as `t → +∞`. -/
theorem decayEigenmode_exponential_growth {V a₀ : ℂ} {Δ c : ℝ}
    (hinst : |Δ| < 2 * ‖V * a₀‖) (hc : 0 < c) :
    (∀ t : ℝ, ‖decayEigenmodeA1 V a₀ Δ c t‖ = c * ‖V * a₀‖ * Real.exp (decayGrowthRate V a₀ Δ * t) ∧
      ‖decayEigenmodeA2 V a₀ Δ c t‖ = c * ‖V * a₀‖ * Real.exp (decayGrowthRate V a₀ Δ * t)) ∧
    Tendsto (fun t => ‖decayEigenmodeA1 V a₀ Δ c t‖) atTop atTop ∧
    Tendsto (fun t => ‖decayEigenmodeA2 V a₀ Δ c t‖) atTop atTop := by
  set γ := decayGrowthRate V a₀ Δ
  have hγ_pos : 0 < γ := by
    dsimp [γ, decayGrowthRate]
    apply Real.sqrt_pos.mpr
    have : (|Δ| / 2) ^ 2 < ‖V * a₀‖ ^ 2 := by nlinarith [abs_nonneg Δ, norm_nonneg (V * a₀)]
    rw [div_pow, sq_abs] at this
    linarith
  have hγ₀_pos : 0 < ‖V * a₀‖ := by
    have := abs_nonneg Δ; linarith
  have hnorm_exp : ∀ t : ℝ,
      ‖Complex.exp (((γ : ℂ) - Complex.I * ((Δ / 2 : ℝ) : ℂ)) * (t : ℂ))‖ =
        Real.exp (γ * t) := by
    intro t
    rw [Complex.norm_exp]
    congr 1
    simp [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  have hnorm_c2 : ‖(γ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)‖ = ‖V * a₀‖ := by
    have hnn : 0 ≤ ‖V * a₀‖ ^ 2 - (Δ / 2) ^ 2 := by
      have : (|Δ| / 2) ^ 2 < ‖V * a₀‖ ^ 2 := by nlinarith [abs_nonneg Δ, norm_nonneg (V * a₀)]
      rw [div_pow, sq_abs] at this
      linarith
    have hsq : ‖(γ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)‖ ^ 2 = ‖V * a₀‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im, zero_mul, sub_zero, one_mul, add_zero,
        zero_add]
      have hγsq : γ ^ 2 = ‖V * a₀‖ ^ 2 - (Δ / 2) ^ 2 := Real.sq_sqrt hnn
      nlinarith
    nlinarith [norm_nonneg ((γ : ℂ) + Complex.I * ((Δ / 2 : ℝ) : ℂ)), norm_nonneg (V * a₀)]
  have hnorms : ∀ t : ℝ,
      ‖decayEigenmodeA1 V a₀ Δ c t‖ = c * ‖V * a₀‖ * Real.exp (γ * t) ∧
      ‖decayEigenmodeA2 V a₀ Δ c t‖ = c * ‖V * a₀‖ * Real.exp (γ * t) := by
    intro t
    constructor
    · dsimp [decayEigenmodeA1]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hnorm_exp]
    · dsimp [decayEigenmodeA2]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, hnorm_c2, hnorm_exp]
  have htend : Tendsto (fun t : ℝ => c * ‖V * a₀‖ * Real.exp (γ * t)) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => γ * t) atTop atTop :=
      Tendsto.const_mul_atTop hγ_pos tendsto_id
    have h2 : Tendsto (fun t : ℝ => Real.exp (γ * t)) atTop atTop :=
      Real.tendsto_exp_atTop.comp h1
    exact Tendsto.const_mul_atTop (mul_pos hc hγ₀_pos) h2
  refine ⟨hnorms, ?_, ?_⟩
  · simpa only [fun t => (hnorms t).1] using htend
  · simpa only [fun t => (hnorms t).2] using htend

/-- Conserved quadratic form for the linearized parametric decay system in the rotating frame:
`Q(t) = (Δ/2)(‖b₁(t)‖² + ‖b₂(t)‖²) + 2 Im(V a₀ conj(b₁(t)) b₂(t))`. -/
noncomputable def decayLinearQuadForm (V a₀ : ℂ) (Δ : ℝ) (a₁ a₂ : ℝ → ℂ) (t : ℝ) : ℝ :=
  (Δ / 2) * (‖decayRotB1 Δ a₁ t‖ ^ 2 + ‖decayRotB2 Δ a₂ t‖ ^ 2) +
    2 * (V * a₀ * conj (decayRotB1 Δ a₁ t) * decayRotB2 Δ a₂ t).im

/-- **Conservation of the rotating-frame quadratic form** for any solution of the linearized
parametric decay ODEs. -/
theorem decay_linear_quadForm_conserved {V a₀ : ℂ} {Δ : ℝ} {a₁ a₂ : ℝ → ℂ}
    (hsol : IsDecayLinearSolution V a₀ Δ a₁ a₂) :
    (∀ t : ℝ, HasDerivAt (decayLinearQuadForm V a₀ Δ a₁ a₂) 0 t) ∧
    (∀ t : ℝ, decayLinearQuadForm V a₀ Δ a₁ a₂ t = decayLinearQuadForm V a₀ Δ a₁ a₂ 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (decayLinearQuadForm V a₀ Δ a₁ a₂) 0 t := by
    intro t
    obtain ⟨hb1, hb2⟩ := decay_rotating_frame_ode hsol t
    set b₁ := decayRotB1 Δ a₁
    set b₂ := decayRotB2 Δ a₂
    set K := V * a₀
    set δ : ℂ := ((Δ / 2 : ℝ) : ℂ)
    have hN1 := hasDerivAt_norm_sq hb1
    have hN2 := hasDerivAt_norm_sq hb2
    have hsum : HasDerivAt (fun s => ‖b₁ s‖ ^ 2 + ‖b₂ s‖ ^ 2)
        (4 * (K * conj (b₁ t) * b₂ t).re) t := by
      convert hN1.fun_add hN2 using 1
      have hre1 : (conj (b₁ t) * (Complex.I * δ * b₁ t)).re = 0 := by
        have h : conj (b₁ t) * (Complex.I * δ * b₁ t) =
            Complex.I * ((Δ / 2 * ‖b₁ t‖ ^ 2 : ℝ) : ℂ) := by
          have hc : conj (b₁ t) * b₁ t = ((‖b₁ t‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          dsimp [δ]; push_cast at hc ⊢; linear_combination Complex.I * ((Δ : ℂ) / 2) * hc
        rw [h, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hre2 : (conj (b₂ t) * (Complex.I * δ * b₂ t)).re = 0 := by
        have h : conj (b₂ t) * (Complex.I * δ * b₂ t) =
            Complex.I * ((Δ / 2 * ‖b₂ t‖ ^ 2 : ℝ) : ℂ) := by
          have hc : conj (b₂ t) * b₂ t = ((‖b₂ t‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          dsimp [δ]; push_cast at hc ⊢; linear_combination Complex.I * ((Δ : ℂ) / 2) * hc
        rw [h, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
        ring
      have hre3 : (conj (b₂ t) * (conj K * b₁ t)).re = (K * conj (b₁ t) * b₂ t).re := by
        have hconj : conj (K * conj (b₁ t) * b₂ t) = conj (b₂ t) * (conj K * b₁ t) := by
          simp only [map_mul, Complex.conj_conj]; ring
        rw [← hconj, Complex.conj_re]
      have hre4 : (conj (b₁ t) * (K * b₂ t)).re = (K * conj (b₁ t) * b₂ t).re := by
        congr 1; ring
      have he1 : (conj (b₁ t) * (Complex.I * δ * b₁ t + K * b₂ t)).re =
          (K * conj (b₁ t) * b₂ t).re := by
        rw [mul_add, Complex.add_re, hre1, zero_add, hre4]
      have he2 : (conj (b₂ t) * (conj K * b₁ t - Complex.I * δ * b₂ t)).re =
          (K * conj (b₁ t) * b₂ t).re := by
        rw [mul_sub, Complex.sub_re, hre3, hre2, sub_zero]
      rw [he1, he2]; ring
    have hprod_c : HasDerivAt (fun s => K * conj (b₁ s) * b₂ s)
        (K * conj (Complex.I * δ * b₁ t + K * b₂ t) * b₂ t +
          K * conj (b₁ t) * (conj K * b₁ t - Complex.I * δ * b₂ t)) t :=
      ((hasDerivAt_conj hb1).const_mul K).fun_mul hb2
    have him : HasDerivAt (fun s => (K * conj (b₁ s) * b₂ s).im)
        (-Δ * (K * conj (b₁ t) * b₂ t).re) t := by
      convert hasDerivAt_im_of_hasDerivAt hprod_c using 1
      have hsimp :
          K * conj (Complex.I * δ * b₁ t + K * b₂ t) * b₂ t +
            K * conj (b₁ t) * (conj K * b₁ t - Complex.I * δ * b₂ t) =
          (-Complex.I * (Δ : ℂ)) * (K * conj (b₁ t) * b₂ t) +
            ((‖K‖ ^ 2 * (‖b₁ t‖ ^ 2 + ‖b₂ t‖ ^ 2) : ℝ) : ℂ) := by
        have hK : K * conj K = ((‖K‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hb1n : conj (b₁ t) * b₁ t = ((‖b₁ t‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hb2n : conj (b₂ t) * b₂ t = ((‖b₂ t‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        simp only [map_add, map_mul, Complex.conj_I]
        dsimp [δ]
        rw [Complex.conj_ofReal]
        push_cast at hK hb1n hb2n ⊢
        calc
          K * (-Complex.I * ((Δ : ℂ) / 2) * conj (b₁ t) + conj K * conj (b₂ t)) * b₂ t +
            K * conj (b₁ t) * (conj K * b₁ t - Complex.I * ((Δ : ℂ) / 2) * b₂ t)
          _ = -Complex.I * (Δ : ℂ) * (K * conj (b₁ t) * b₂ t) +
              (K * conj K) * (conj (b₁ t) * b₁ t + conj (b₂ t) * b₂ t) := by ring
          _ = -Complex.I * (Δ : ℂ) * (K * conj (b₁ t) * b₂ t) +
              (‖K‖ : ℂ) ^ 2 * ((‖b₁ t‖ : ℂ) ^ 2 + (‖b₂ t‖ : ℂ) ^ 2) := by
              rw [hK, hb1n, hb2n]
      rw [hsimp, Complex.add_im, Complex.ofReal_im, add_zero, Complex.mul_im]
      simp [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    unfold decayLinearQuadForm
    have hQ := (hsum.const_mul (Δ / 2)).fun_add (him.const_mul 2)
    convert hQ using 1
    ring
  exact ⟨hderiv, const_of_hasDerivAt_zero hderiv⟩

/-- **Marginal stability / global uniform boundedness off resonance (`|Δ| > 2 ‖V a₀‖`)**:
when the frequency mismatch exceeds twice the resonant growth rate (`2 ‖V a₀‖ < |Δ|`), every
solution of the linearized parametric decay ODEs stays uniformly bounded for all `t ∈ ℝ`:
`‖a₁(t)‖² + ‖a₂(t)‖² ≤ ((|Δ| + 2 ‖V a₀‖) / (|Δ| - 2 ‖V a₀‖)) (‖a₁(0)‖² + ‖a₂(0)‖²)`. -/
theorem decay_linear_bounded_off_resonance {V a₀ : ℂ} {Δ : ℝ} {a₁ a₂ : ℝ → ℂ}
    (hsol : IsDecayLinearSolution V a₀ Δ a₁ a₂)
    (hoff : 2 * ‖V * a₀‖ < |Δ|) (t : ℝ) :
    ‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2 ≤
      (|Δ| + 2 * ‖V * a₀‖) / (|Δ| - 2 * ‖V * a₀‖) * (‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2) := by
  have hnorm_b : ∀ s : ℝ,
      ‖decayRotB1 Δ a₁ s‖ = ‖a₁ s‖ ∧ ‖decayRotB2 Δ a₂ s‖ = ‖a₂ s‖ := by
    intro s
    dsimp [decayRotB1, decayRotB2]
    constructor
    · rw [norm_mul, Complex.norm_exp]
      have : (Complex.I * ((Δ / 2 : ℝ) : ℂ) * (s : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [this, Real.exp_zero, mul_one]
    · rw [norm_mul, Complex.norm_conj, Complex.norm_exp]
      have : (-Complex.I * ((Δ / 2 : ℝ) : ℂ) * (s : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.I_re, Complex.I_im]
      rw [this, Real.exp_zero, mul_one]
  have hcross : ∀ s : ℝ,
      |2 * (V * a₀ * conj (decayRotB1 Δ a₁ s) * decayRotB2 Δ a₂ s).im| ≤
        ‖V * a₀‖ * (‖a₁ s‖ ^ 2 + ‖a₂ s‖ ^ 2) := by
    intro s
    have h1 : |(V * a₀ * conj (decayRotB1 Δ a₁ s) * decayRotB2 Δ a₂ s).im| ≤
        ‖V * a₀ * conj (decayRotB1 Δ a₁ s) * decayRotB2 Δ a₂ s‖ := Complex.abs_im_le_norm _
    have h2 : ‖V * a₀ * conj (decayRotB1 Δ a₁ s) * decayRotB2 Δ a₂ s‖ =
        ‖V * a₀‖ * ‖a₁ s‖ * ‖a₂ s‖ := by
      rw [norm_mul, norm_mul, Complex.norm_conj, (hnorm_b s).1, (hnorm_b s).2]
    have h3 : 2 * (‖a₁ s‖ * ‖a₂ s‖) ≤ ‖a₁ s‖ ^ 2 + ‖a₂ s‖ ^ 2 := by
      nlinarith [sq_nonneg (‖a₁ s‖ - ‖a₂ s‖)]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hK : 0 ≤ ‖V * a₀‖ := norm_nonneg _
    nlinarith
  have hQ_eq := (decay_linear_quadForm_conserved hsol).2 t
  have hlow : (|Δ| / 2 - ‖V * a₀‖) * (‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2) ≤
      |decayLinearQuadForm V a₀ Δ a₁ a₂ t| := by
    dsimp [decayLinearQuadForm]
    rw [(hnorm_b t).1, (hnorm_b t).2]
    have htri := abs_sub_abs_le_abs_add
      ((Δ / 2) * (‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2))
      (2 * (V * a₀ * conj (decayRotB1 Δ a₁ t) * decayRotB2 Δ a₂ t).im)
    have habs1 : |(Δ / 2) * (‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2)| =
        (|Δ| / 2) * (‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by positivity : 0 ≤ ‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2)]
    have hc := hcross t
    linarith
  have hhigh : |decayLinearQuadForm V a₀ Δ a₁ a₂ 0| ≤
      (|Δ| / 2 + ‖V * a₀‖) * (‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2) := by
    dsimp [decayLinearQuadForm]
    rw [(hnorm_b 0).1, (hnorm_b 0).2]
    have htri := abs_add_le
      ((Δ / 2) * (‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2))
      (2 * (V * a₀ * conj (decayRotB1 Δ a₁ 0) * decayRotB2 Δ a₂ 0).im)
    have habs1 : |(Δ / 2) * (‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2)| =
        (|Δ| / 2) * (‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2) := by
      rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_nonneg (by positivity : 0 ≤ ‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2)]
    have hc := hcross 0
    linarith
  have hden : 0 < |Δ| - 2 * ‖V * a₀‖ := by linarith
  have hcomb : (|Δ| - 2 * ‖V * a₀‖) * (‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2) ≤
      (|Δ| + 2 * ‖V * a₀‖) * (‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2) := by
    rw [hQ_eq] at hlow
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hden]
  linarith

/-! ### 2B. Non-Decay / Up-Conversion Coupling (`ω₀ + ω₁ ≈ ω₂`, mismatch `Δ = ω₀ + ω₁ - ω₂`) -/

/-- Linearized parametric up-conversion (non-decay) coupled-mode ODEs:
`ȧ₁(t) = -conj(V a₀) a₂(t) e^{i Δ t}`, `ȧ₂(t) = V a₀ a₁(t) e^{-i Δ t}`.
(When `V ∈ ℝ`, `conj(V a₀) = V ā₀`.) -/
def IsUpconversionLinearSolution (V a₀ : ℂ) (Δ : ℝ) (a₁ a₂ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt a₁ (-conj (V * a₀) * a₂ t * Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))) t ∧
    HasDerivAt a₂ (V * a₀ * a₁ t * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))) t

/-- **Unconditional Lyapunov stability for non-decay / up-conversion coupling**:
total perturbation wave action `‖a₁(t)‖² + ‖a₂(t)‖²` is exactly conserved for all `t ∈ ℝ`,
for every pump amplitude `a₀`, coupling `V`, and frequency mismatch `Δ`. -/
theorem upconversion_action_conserved {V a₀ : ℂ} {Δ : ℝ} {a₁ a₂ : ℝ → ℂ}
    (hsol : IsUpconversionLinearSolution V a₀ Δ a₁ a₂) :
    (∀ t : ℝ, HasDerivAt (fun s => ‖a₁ s‖ ^ 2 + ‖a₂ s‖ ^ 2) 0 t) ∧
    (∀ t : ℝ, ‖a₁ t‖ ^ 2 + ‖a₂ t‖ ^ 2 = ‖a₁ 0‖ ^ 2 + ‖a₂ 0‖ ^ 2) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s => ‖a₁ s‖ ^ 2 + ‖a₂ s‖ ^ 2) 0 t := by
    intro t
    obtain ⟨h1, h2⟩ := hsol t
    have hN1 := hasDerivAt_norm_sq h1
    have hN2 := hasDerivAt_norm_sq h2
    convert hN1.fun_add hN2 using 1
    set z : ℂ := conj (a₂ t) * (V * a₀ * a₁ t * Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ)))
    have hconj : conj (a₁ t) *
        (-conj (V * a₀) * a₂ t * Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ))) = -conj z := by
      dsimp [z]
      have hexp : conj (Complex.exp (-Complex.I * (Δ : ℂ) * (t : ℂ))) =
          Complex.exp (Complex.I * (Δ : ℂ) * (t : ℂ)) := by
        rw [← Complex.exp_conj]
        congr 1
        simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
        ring
      simp only [map_mul, Complex.conj_conj, hexp]
      ring
    rw [hconj, Complex.neg_re, Complex.conj_re]
    ring
  exact ⟨hderiv, const_of_hasDerivAt_zero hderiv⟩

/-- The `2 × 2` rotating-frame matrix for non-decay / up-conversion coupling:
`M_up = [[-i Δ/2, -conj(V a₀)], [V a₀, i Δ/2]]`. -/
noncomputable def upconversionMatrix (V a₀ : ℂ) (Δ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![-Complex.I * ((Δ / 2 : ℝ) : ℂ), -conj (V * a₀);
     V * a₀, Complex.I * ((Δ / 2 : ℝ) : ℂ)]

/-- **Exact characteristic equation for up-conversion coupling**:
`det(λ I - M_up) = λ² + (‖V a₀‖² + (Δ/2)²)`, so every eigenvalue satisfies
`λ² = -(‖V a₀‖² + (Δ/2)²) ≤ 0` (purely imaginary, never exponentially growing). -/
theorem upconversion_characteristic_eq (V a₀ : ℂ) (Δ : ℝ) (μ : ℂ) :
    Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - upconversionMatrix V a₀ Δ) =
      μ ^ 2 + ((‖V * a₀‖ ^ 2 + (Δ / 2) ^ 2 : ℝ) : ℂ) := by
  unfold upconversionMatrix
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fin.isValue, ↓reduceIte, Fin.reduceEq, mul_one, mul_zero, zero_sub]
  have hnorm : (V * a₀) * conj (V * a₀) = ((‖V * a₀‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  push_cast at hnorm ⊢
  linear_combination hnorm - ((Δ : ℂ) / 2) ^ 2 * hI2

/-- **Purely imaginary spectrum of up-conversion coupling**: if `det(μ I - M_up) = 0`, then
`μ.re = 0` (no positive or negative real growth rate exists). -/
theorem upconversion_eigenvalue_purely_imaginary {V a₀ : ℂ} {Δ : ℝ} {μ : ℂ}
    (hdet : Matrix.det (μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) - upconversionMatrix V a₀ Δ) = 0) :
    μ.re = 0 := by
  rw [upconversion_characteristic_eq] at hdet
  have hsq : μ ^ 2 = -((‖V * a₀‖ ^ 2 + (Δ / 2) ^ 2 : ℝ) : ℂ) := eq_neg_of_add_eq_zero_left hdet
  have hre : (μ ^ 2).re = -(‖V * a₀‖ ^ 2 + (Δ / 2) ^ 2) := by
    rw [hsq, Complex.neg_re, Complex.ofReal_re]
  have him : (μ ^ 2).im = 0 := by
    rw [hsq, Complex.neg_im, Complex.ofReal_im, neg_zero]
  rw [sq, Complex.mul_im] at him
  rw [sq, Complex.mul_re] at hre
  have hprod : μ.re * μ.im = 0 := by linarith
  rcases mul_eq_zero.mp hprod with h | h
  · exact h
  · rw [h] at hre
    have hnn : 0 ≤ ‖V * a₀‖ ^ 2 + (Δ / 2) ^ 2 := by positivity
    nlinarith [sq_nonneg μ.re]

/-! ## Part 3: Full Nonlinear Three-Wave Resonant System & Manley–Rowe Relations -/

/-- Full nonlinear resonant three-wave ODE system:
`ȧ₀ = -i V a₁ a₂`, `ȧ₁ = -i conj(V) a₀ ā₂`, `ȧ₂ = -i conj(V) a₀ ā₁`. -/
def IsThreeWaveSolution (V : ℂ) (a₀ a₁ a₂ : ℝ → ℂ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt a₀ (-Complex.I * V * a₁ t * a₂ t) t ∧
    HasDerivAt a₁ (-Complex.I * conj V * a₀ t * conj (a₂ t)) t ∧
    HasDerivAt a₂ (-Complex.I * conj V * a₀ t * conj (a₁ t)) t

/-- Wave action `N_j(t) = ‖a_j(t)‖²`. -/
noncomputable def waveAction (a : ℝ → ℂ) (t : ℝ) : ℝ := ‖a t‖ ^ 2

/-- Three-wave interaction Hamiltonian `H(t) = 2 Re(V ā₀(t) a₁(t) a₂(t))`. -/
noncomputable def threeWaveHamiltonian (V : ℂ) (a₀ a₁ a₂ : ℝ → ℂ) (t : ℝ) : ℝ :=
  2 * (V * conj (a₀ t) * a₁ t * a₂ t).re

private lemma threeWave_action_derivs {V : ℂ} {a₀ a₁ a₂ : ℝ → ℂ}
    (hsol : IsThreeWaveSolution V a₀ a₁ a₂) (t : ℝ) :
    HasDerivAt (waveAction a₀) (2 * (V * conj (a₀ t) * a₁ t * a₂ t).im) t ∧
    HasDerivAt (waveAction a₁) (-(2 * (V * conj (a₀ t) * a₁ t * a₂ t).im)) t ∧
    HasDerivAt (waveAction a₂) (-(2 * (V * conj (a₀ t) * a₁ t * a₂ t).im)) t := by
  obtain ⟨h0, h1, h2⟩ := hsol t
  set z : ℂ := V * conj (a₀ t) * a₁ t * a₂ t
  have hz0 : conj (a₀ t) * (-Complex.I * V * a₁ t * a₂ t) = -Complex.I * z := by
    dsimp [z]; ring
  have hz1 : conj (a₁ t) * (-Complex.I * conj V * a₀ t * conj (a₂ t)) = -Complex.I * conj z := by
    dsimp [z]; simp only [map_mul, Complex.conj_conj]; ring
  have hz2 : conj (a₂ t) * (-Complex.I * conj V * a₀ t * conj (a₁ t)) = -Complex.I * conj z := by
    dsimp [z]; simp only [map_mul, Complex.conj_conj]; ring
  refine ⟨?_, ?_, ?_⟩
  · unfold waveAction
    convert hasDerivAt_norm_sq h0 using 1
    rw [hz0]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im]
  · unfold waveAction
    convert hasDerivAt_norm_sq h1 using 1
    rw [hz1]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_im]
  · unfold waveAction
    convert hasDerivAt_norm_sq h2 using 1
    rw [hz2]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, Complex.conj_im]

/-- **Manley–Rowe conservation laws**: for every solution of the nonlinear resonant three-wave
system, `N₀ + N₁`, `N₀ + N₂`, and `N₁ - N₂` have identically zero time derivative and are
globally constant for all `t ∈ ℝ`. -/
theorem manley_rowe_conservation {V : ℂ} {a₀ a₁ a₂ : ℝ → ℂ}
    (hsol : IsThreeWaveSolution V a₀ a₁ a₂) :
    (∀ t : ℝ, HasDerivAt (fun s => waveAction a₀ s + waveAction a₁ s) 0 t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => waveAction a₀ s + waveAction a₂ s) 0 t) ∧
    (∀ t : ℝ, HasDerivAt (fun s => waveAction a₁ s - waveAction a₂ s) 0 t) ∧
    (∀ t : ℝ, waveAction a₀ t + waveAction a₁ t = waveAction a₀ 0 + waveAction a₁ 0) ∧
    (∀ t : ℝ, waveAction a₀ t + waveAction a₂ t = waveAction a₀ 0 + waveAction a₂ 0) ∧
    (∀ t : ℝ, waveAction a₁ t - waveAction a₂ t = waveAction a₁ 0 - waveAction a₂ 0) := by
  have hd01 : ∀ t, HasDerivAt (fun s => waveAction a₀ s + waveAction a₁ s) 0 t := by
    intro t
    obtain ⟨h0, h1, _⟩ := threeWave_action_derivs hsol t
    simpa [add_neg_cancel] using h0.fun_add h1
  have hd02 : ∀ t, HasDerivAt (fun s => waveAction a₀ s + waveAction a₂ s) 0 t := by
    intro t
    obtain ⟨h0, _, h2⟩ := threeWave_action_derivs hsol t
    simpa [add_neg_cancel] using h0.fun_add h2
  have hd12 : ∀ t, HasDerivAt (fun s => waveAction a₁ s - waveAction a₂ s) 0 t := by
    intro t
    obtain ⟨_, h1, h2⟩ := threeWave_action_derivs hsol t
    simpa [sub_self] using h1.fun_sub h2
  exact ⟨hd01, hd02, hd12,
    const_of_hasDerivAt_zero hd01,
    const_of_hasDerivAt_zero hd02,
    const_of_hasDerivAt_zero hd12⟩

/-- **Exact wave-energy conservation**: when the three waves satisfy the frequency resonance
`ω₀ = ω₁ + ω₂`, the total wave energy `E(t) = ω₀ N₀(t) + ω₁ N₁(t) + ω₂ N₂(t)` has zero
derivative and is conserved for all `t ∈ ℝ`. -/
theorem threeWave_energy_conserved {V : ℂ} {ω₀ ω₁ ω₂ : ℝ} {a₀ a₁ a₂ : ℝ → ℂ}
    (hres : ω₀ = ω₁ + ω₂) (hsol : IsThreeWaveSolution V a₀ a₁ a₂) :
    (∀ t : ℝ, HasDerivAt
      (fun s => ω₀ * waveAction a₀ s + ω₁ * waveAction a₁ s + ω₂ * waveAction a₂ s) 0 t) ∧
    (∀ t : ℝ, ω₀ * waveAction a₀ t + ω₁ * waveAction a₁ t + ω₂ * waveAction a₂ t =
      ω₀ * waveAction a₀ 0 + ω₁ * waveAction a₁ 0 + ω₂ * waveAction a₂ 0) := by
  have hderiv : ∀ t, HasDerivAt
      (fun s => ω₀ * waveAction a₀ s + ω₁ * waveAction a₁ s + ω₂ * waveAction a₂ s) 0 t := by
    intro t
    obtain ⟨h0, h1, h2⟩ := threeWave_action_derivs hsol t
    have h := ((h0.const_mul ω₀).fun_add (h1.const_mul ω₁)).fun_add (h2.const_mul ω₂)
    convert h using 1
    rw [hres]; ring
  exact ⟨hderiv, const_of_hasDerivAt_zero hderiv⟩

/-- **Exact Hamiltonian conservation**: the three-wave interaction Hamiltonian
`H(t) = 2 Re(V ā₀(t) a₁(t) a₂(t))` satisfies `dH/dt = 0` and `H(t) = H(0)` for all `t ∈ ℝ`. -/
theorem threeWave_hamiltonian_conserved {V : ℂ} {a₀ a₁ a₂ : ℝ → ℂ}
    (hsol : IsThreeWaveSolution V a₀ a₁ a₂) :
    (∀ t : ℝ, HasDerivAt (threeWaveHamiltonian V a₀ a₁ a₂) 0 t) ∧
    (∀ t : ℝ, threeWaveHamiltonian V a₀ a₁ a₂ t = threeWaveHamiltonian V a₀ a₁ a₂ 0) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (threeWaveHamiltonian V a₀ a₁ a₂) 0 t := by
    intro t
    obtain ⟨h0, h1, h2⟩ := hsol t
    have h0c := hasDerivAt_conj h0
    have hp1 : HasDerivAt (fun s => V * conj (a₀ s)) (V * conj (-Complex.I * V * a₁ t * a₂ t)) t :=
      h0c.const_mul V
    have hp2 := hp1.fun_mul h1
    have hp3 := hp2.fun_mul h2
    have hre := (hasDerivAt_re_of_hasDerivAt hp3).const_mul 2
    unfold threeWaveHamiltonian
    convert hre using 1
    have hbig :
        (V * conj (-Complex.I * V * a₁ t * a₂ t) * a₁ t +
            V * conj (a₀ t) * (-Complex.I * conj V * a₀ t * conj (a₂ t))) * a₂ t +
          V * conj (a₀ t) * a₁ t * (-Complex.I * conj V * a₀ t * conj (a₁ t)) =
        Complex.I * ((‖V‖ ^ 2 * (‖a₁ t‖ ^ 2 * ‖a₂ t‖ ^ 2 - ‖a₀ t‖ ^ 2 * ‖a₂ t‖ ^ 2 -
            ‖a₀ t‖ ^ 2 * ‖a₁ t‖ ^ 2) : ℝ) : ℂ) := by
      have hV : V * conj V = ((‖V‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have ha0 : a₀ t * conj (a₀ t) = ((‖a₀ t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have ha1 : a₁ t * conj (a₁ t) = ((‖a₁ t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have ha2 : a₂ t * conj (a₂ t) = ((‖a₂ t‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp only [map_mul, map_neg, Complex.conj_I, neg_neg]
      push_cast at hV ha0 ha1 ha2 ⊢
      have ht1 : V * (Complex.I * conj V * conj (a₁ t) * conj (a₂ t)) * a₁ t * a₂ t =
          Complex.I * (V * conj V) * (a₁ t * conj (a₁ t)) * (a₂ t * conj (a₂ t)) := by ring
      have ht2 : V * conj (a₀ t) * (-Complex.I * conj V * a₀ t * conj (a₂ t)) * a₂ t =
          -Complex.I * (V * conj V) * (a₀ t * conj (a₀ t)) * (a₂ t * conj (a₂ t)) := by ring
      have ht3 : V * conj (a₀ t) * a₁ t * (-Complex.I * conj V * a₀ t * conj (a₁ t)) =
          -Complex.I * (V * conj V) * (a₀ t * conj (a₀ t)) * (a₁ t * conj (a₁ t)) := by ring
      calc
        (V * (Complex.I * conj V * conj (a₁ t) * conj (a₂ t)) * a₁ t +
            V * conj (a₀ t) * (-Complex.I * conj V * a₀ t * conj (a₂ t))) * a₂ t +
          V * conj (a₀ t) * a₁ t * (-Complex.I * conj V * a₀ t * conj (a₁ t))
        _ = V * (Complex.I * conj V * conj (a₁ t) * conj (a₂ t)) * a₁ t * a₂ t +
            V * conj (a₀ t) * (-Complex.I * conj V * a₀ t * conj (a₂ t)) * a₂ t +
            V * conj (a₀ t) * a₁ t * (-Complex.I * conj V * a₀ t * conj (a₁ t)) := by ring
        _ = Complex.I * (V * conj V) * (a₁ t * conj (a₁ t)) * (a₂ t * conj (a₂ t)) +
            -Complex.I * (V * conj V) * (a₀ t * conj (a₀ t)) * (a₂ t * conj (a₂ t)) +
            -Complex.I * (V * conj V) * (a₀ t * conj (a₀ t)) * (a₁ t * conj (a₁ t)) := by
            rw [ht1, ht2, ht3]
        _ = Complex.I * ((‖V‖ : ℂ) ^ 2) * ((‖a₁ t‖ : ℂ) ^ 2) * ((‖a₂ t‖ : ℂ) ^ 2) +
            -Complex.I * ((‖V‖ : ℂ) ^ 2) * ((‖a₀ t‖ : ℂ) ^ 2) * ((‖a₂ t‖ : ℂ) ^ 2) +
            -Complex.I * ((‖V‖ : ℂ) ^ 2) * ((‖a₀ t‖ : ℂ) ^ 2) * ((‖a₁ t‖ : ℂ) ^ 2) := by
            rw [hV, ha0, ha1, ha2]
        _ = Complex.I * (((‖V‖ : ℂ) ^ 2) *
              (((‖a₁ t‖ : ℂ) ^ 2) * ((‖a₂ t‖ : ℂ) ^ 2) -
               ((‖a₀ t‖ : ℂ) ^ 2) * ((‖a₂ t‖ : ℂ) ^ 2) -
               ((‖a₀ t‖ : ℂ) ^ 2) * ((‖a₁ t‖ : ℂ) ^ 2))) := by ring
    rw [hbig, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  exact ⟨hderiv, const_of_hasDerivAt_zero hderiv⟩

/-! ### Exact Nonlinear Pump-Depletion `sech`/`tanh` Soliton-in-Time Solution -/

/-- Exact nonlinear pump-depletion pump amplitude:
`a₀(t) = -i (V / ‖V‖) A tanh(A ‖V‖ t)`. -/
noncomputable def threeWaveSolitonA0 (V : ℂ) (A t : ℝ) : ℂ :=
  (-Complex.I * (V / (‖V‖ : ℂ))) * ((A * Real.tanh (A * ‖V‖ * t) : ℝ) : ℂ)

/-- Exact nonlinear pump-depletion daughter amplitude (`a₁ = a₂`):
`a₁(t) = a₂(t) = A / cosh(A ‖V‖ t) = A sech(A ‖V‖ t)`. -/
noncomputable def threeWaveSolitonA1 (V : ℂ) (A t : ℝ) : ℂ :=
  ((A / Real.cosh (A * ‖V‖ * t) : ℝ) : ℂ)

private lemma hasDerivAt_tanh_scaled (κ t : ℝ) :
    HasDerivAt (fun s : ℝ => Real.tanh (κ * s)) (κ / Real.cosh (κ * t) ^ 2) t := by
  have hlin : HasDerivAt (fun s : ℝ => κ * s) κ t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul κ
  have hcosh_ne : Real.cosh (κ * t) ≠ 0 := (Real.cosh_pos (κ * t)).ne'
  have hsinh : HasDerivAt (fun s : ℝ => Real.sinh (κ * s)) (Real.cosh (κ * t) * κ) t :=
    (Real.hasDerivAt_sinh (κ * t)).comp t hlin
  have hcosh : HasDerivAt (fun s : ℝ => Real.cosh (κ * s)) (Real.sinh (κ * t) * κ) t :=
    (Real.hasDerivAt_cosh (κ * t)).comp t hlin
  have heq : (fun s : ℝ => Real.tanh (κ * s)) =
      (fun s : ℝ => Real.sinh (κ * s) / Real.cosh (κ * s)) := by
    ext s; exact Real.tanh_eq_sinh_div_cosh (κ * s)
  rw [heq]
  convert hsinh.div hcosh hcosh_ne using 1
  have hid := Real.cosh_sq_sub_sinh_sq (κ * t)
  field_simp [hcosh_ne]
  linear_combination -κ * hid

private lemma hasDerivAt_sech_scaled (κ t : ℝ) :
    HasDerivAt (fun s : ℝ => 1 / Real.cosh (κ * s))
      (-(κ * Real.tanh (κ * t) / Real.cosh (κ * t))) t := by
  have hlin : HasDerivAt (fun s : ℝ => κ * s) κ t := by
    simpa [mul_one] using (hasDerivAt_id t).const_mul κ
  have hcosh_ne : Real.cosh (κ * t) ≠ 0 := (Real.cosh_pos (κ * t)).ne'
  have hcosh : HasDerivAt (fun s : ℝ => Real.cosh (κ * s)) (Real.sinh (κ * t) * κ) t :=
    (Real.hasDerivAt_cosh (κ * t)).comp t hlin
  have hdiv := (hasDerivAt_const t (1 : ℝ)).div hcosh hcosh_ne
  convert hdiv using 1
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh_ne]
  ring

/-- **Exact nonlinear pump-depletion `sech`/`tanh` solution**: for any nonzero coupling `V ≠ 0`
and amplitude `A : ℝ`, `(threeWaveSolitonA0 V A, threeWaveSolitonA1 V A, threeWaveSolitonA1 V A)`
is an exact solution of the full nonlinear resonant three-wave ODE system. -/
theorem threeWaveSoliton_solves_ode {V : ℂ} (hV : V ≠ 0) (A : ℝ) :
    IsThreeWaveSolution V
      (threeWaveSolitonA0 V A) (threeWaveSolitonA1 V A) (threeWaveSolitonA1 V A) := by
  have hVn : ‖V‖ ≠ 0 := norm_ne_zero_iff.mpr hV
  have hVnC : ((‖V‖ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hVn
  set κ : ℝ := A * ‖V‖
  intro t
  have htanh_r : HasDerivAt (fun s : ℝ => A * Real.tanh (κ * s))
      (A * (κ / Real.cosh (κ * t) ^ 2)) t :=
    (hasDerivAt_tanh_scaled κ t).const_mul A
  have htanh_c : HasDerivAt (fun s : ℝ => ((A * Real.tanh (κ * s) : ℝ) : ℂ))
      (((A * (κ / Real.cosh (κ * t) ^ 2) : ℝ) : ℂ)) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t htanh_r
  have hsech_r : HasDerivAt (fun s : ℝ => A / Real.cosh (κ * s))
      (A * (-(κ * Real.tanh (κ * t) / Real.cosh (κ * t)))) t := by
    have heq : (fun s : ℝ => A / Real.cosh (κ * s)) =
        (fun s : ℝ => A * (1 / Real.cosh (κ * s))) := by ext s; ring
    rw [heq]
    exact (hasDerivAt_sech_scaled κ t).const_mul A
  have hsech_c : HasDerivAt (threeWaveSolitonA1 V A)
      (((A * (-(κ * Real.tanh (κ * t) / Real.cosh (κ * t))) : ℝ) : ℂ)) t :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hsech_r
  have h0 : HasDerivAt (threeWaveSolitonA0 V A)
      (-Complex.I * V * threeWaveSolitonA1 V A t * threeWaveSolitonA1 V A t) t := by
    unfold threeWaveSolitonA0
    have hc := htanh_c.const_mul (-Complex.I * (V / ((‖V‖ : ℝ) : ℂ)))
    convert hc using 1
    dsimp [threeWaveSolitonA1, κ]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow]
    have hcosh_ne : ((Real.cosh (A * ‖V‖ * t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    field_simp [hVnC, hcosh_ne]
  have h1 : HasDerivAt (threeWaveSolitonA1 V A)
      (-Complex.I * conj V * threeWaveSolitonA0 V A t * conj (threeWaveSolitonA1 V A t)) t := by
    convert hsech_c using 1
    dsimp [threeWaveSolitonA0, threeWaveSolitonA1, κ]
    rw [Complex.conj_ofReal]
    have hVnorm : conj V * V = ((‖V‖ : ℂ) ^ 2) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_neg]
    have hcosh_ne : ((Real.cosh (A * ‖V‖ * t) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.cosh_pos _).ne'
    field_simp [hVnC, hcosh_ne]
    linear_combination
      ((A : ℂ) ^ 2 * (Real.tanh (A * ‖V‖ * t) : ℂ)) * (conj V * V * hI2 - hVnorm)
  exact ⟨h0, h1, h1⟩

/-- **Pump depletion, saturation, and Manley–Rowe identity along the soliton solution**:
for `V ≠ 0` and `A > 0`:
1. `N₀(t) = A² tanh²(A ‖V‖ t)` and `N₁(t) = N₂(t) = A² / cosh²(A ‖V‖ t)`,
2. `N₀(t) + N₁(t) = A²` (exact Manley–Rowe sum and saturation `N₁(t) ≤ A²`),
3. At `t = 0`, complete pump depletion occurs: `N₀(0) = 0` and `N₁(0) = N₂(0) = A²`. -/
theorem threeWaveSoliton_depletion_and_saturation {V : ℂ} (hV : V ≠ 0) {A : ℝ} (hA : 0 < A) :
    (∀ t : ℝ,
      waveAction (threeWaveSolitonA0 V A) t = A ^ 2 * Real.tanh (A * ‖V‖ * t) ^ 2 ∧
      waveAction (threeWaveSolitonA1 V A) t = A ^ 2 / Real.cosh (A * ‖V‖ * t) ^ 2 ∧
      waveAction (threeWaveSolitonA0 V A) t + waveAction (threeWaveSolitonA1 V A) t = A ^ 2 ∧
      waveAction (threeWaveSolitonA1 V A) t ≤ A ^ 2) ∧
    waveAction (threeWaveSolitonA0 V A) 0 = 0 ∧
    waveAction (threeWaveSolitonA1 V A) 0 = A ^ 2 := by
  have hVn : 0 < ‖V‖ := norm_pos_iff.mpr hV
  have hact : ∀ t : ℝ,
      waveAction (threeWaveSolitonA0 V A) t = A ^ 2 * Real.tanh (A * ‖V‖ * t) ^ 2 ∧
      waveAction (threeWaveSolitonA1 V A) t = A ^ 2 / Real.cosh (A * ‖V‖ * t) ^ 2 := by
    intro t
    constructor
    · dsimp [waveAction, threeWaveSolitonA0]
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
          norm_div, Complex.norm_real, Real.norm_of_nonneg hVn.le, div_self hVn.ne', one_mul,
          Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    · dsimp [waveAction, threeWaveSolitonA1]
      rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow]
  refine ⟨fun t => ?_, ?_, ?_⟩
  · obtain ⟨h0, h1⟩ := hact t
    have hcosh_ne : Real.cosh (A * ‖V‖ * t) ≠ 0 := (Real.cosh_pos _).ne'
    have hsum : A ^ 2 * Real.tanh (A * ‖V‖ * t) ^ 2 +
        A ^ 2 / Real.cosh (A * ‖V‖ * t) ^ 2 = A ^ 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, div_pow]
      have hid := Real.cosh_sq_sub_sinh_sq (A * ‖V‖ * t)
      field_simp [hcosh_ne]
      nlinarith [hid]
    refine ⟨h0, h1, by rw [h0, h1, hsum], ?_⟩
    rw [h1]
    have hnn : 0 ≤ A ^ 2 * Real.tanh (A * ‖V‖ * t) ^ 2 := by positivity
    linarith
  · rw [(hact 0).1]; simp
  · rw [(hact 0).2]; simp

/-- **Asymptotic complete transfer of the nonlinear pump-depletion soliton**: as `t → -∞` and
`t → +∞`, the daughter wave action vanishes (`N₁(t) → 0`) while the pump wave action approaches
`A²` (`N₀(t) → A²`), showing full energy transfer from the pump at `t = -∞` into complete
depletion `N₀(0) = 0, N₁(0) = N₂(0) = A²` at `t = 0`. -/
theorem threeWaveSoliton_asymptotics {V : ℂ} (hV : V ≠ 0) {A : ℝ} (hA : 0 < A) :
    Tendsto (waveAction (threeWaveSolitonA1 V A)) atBot (𝓝 0) ∧
    Tendsto (waveAction (threeWaveSolitonA0 V A)) atBot (𝓝 (A ^ 2)) ∧
    Tendsto (waveAction (threeWaveSolitonA1 V A)) atTop (𝓝 0) ∧
    Tendsto (waveAction (threeWaveSolitonA0 V A)) atTop (𝓝 (A ^ 2)) := by
  have hκ : 0 < A * ‖V‖ := mul_pos hA (norm_pos_iff.mpr hV)
  have hprops := (threeWaveSoliton_depletion_and_saturation hV hA).1
  have hcosh_top : Tendsto (fun t : ℝ => Real.cosh (A * ‖V‖ * t)) atTop atTop := by
    have hexp : Tendsto (fun t : ℝ => Real.exp (A * ‖V‖ * t) / 2) atTop atTop := by
      have h1 := Real.tendsto_exp_atTop.comp (Tendsto.const_mul_atTop hκ tendsto_id)
      simpa [div_eq_mul_inv] using h1.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    refine tendsto_atTop_mono (fun t => ?_) hexp
    rw [Real.cosh_eq]
    have := Real.exp_pos (-(A * ‖V‖ * t))
    linarith
  have hcosh_bot : Tendsto (fun t : ℝ => Real.cosh (A * ‖V‖ * t)) atBot atTop := by
    have hneg : Tendsto (fun t : ℝ => -(A * ‖V‖ * t)) atBot atTop := by
      have h1 : Tendsto (fun t : ℝ => A * ‖V‖ * t) atBot atBot :=
        Tendsto.const_mul_atBot hκ tendsto_id
      exact tendsto_neg_atBot_atTop.comp h1
    have hexp : Tendsto (fun t : ℝ => Real.exp (-(A * ‖V‖ * t)) / 2) atBot atTop := by
      have h1 := Real.tendsto_exp_atTop.comp hneg
      simpa [div_eq_mul_inv] using h1.atTop_mul_const (by norm_num : (0 : ℝ) < 2⁻¹)
    refine tendsto_atTop_mono (fun t => ?_) hexp
    rw [Real.cosh_eq]
    have := Real.exp_pos (A * ‖V‖ * t)
    linarith
  have hN1_of_cosh : ∀ {l : Filter ℝ},
      Tendsto (fun t : ℝ => Real.cosh (A * ‖V‖ * t)) l atTop →
      Tendsto (waveAction (threeWaveSolitonA1 V A)) l (𝓝 0) := by
    intro l hl
    have heq : waveAction (threeWaveSolitonA1 V A) =
        fun t => A ^ 2 / Real.cosh (A * ‖V‖ * t) ^ 2 := by
      ext t; exact (hprops t).2.1
    rw [heq]
    have hsq : Tendsto (fun t : ℝ => Real.cosh (A * ‖V‖ * t) ^ 2) l atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hl
    exact tendsto_const_nhds.div_atTop hsq
  have hN0_of_N1 : ∀ {l : Filter ℝ},
      Tendsto (waveAction (threeWaveSolitonA1 V A)) l (𝓝 0) →
      Tendsto (waveAction (threeWaveSolitonA0 V A)) l (𝓝 (A ^ 2)) := by
    intro l hl
    have heq : waveAction (threeWaveSolitonA0 V A) =
        fun t => A ^ 2 - waveAction (threeWaveSolitonA1 V A) t := by
      ext t; linarith [(hprops t).2.2.1]
    rw [heq]
    simpa using tendsto_const_nhds.sub hl
  have hN1_bot := hN1_of_cosh hcosh_bot
  have hN1_top := hN1_of_cosh hcosh_top
  exact ⟨hN1_bot, hN0_of_N1 hN1_bot, hN1_top, hN0_of_N1 hN1_top⟩

end SovietLean.OraevskiiSagdeev1962
