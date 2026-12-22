module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Sobolev (1938), *On a theorem of functional analysis* («Об одной теореме функционального анализа»)

Entry: `entries/analysis/1938-sobolev-theorem-functional-analysis/`.

In his landmark 1938 paper in *Matematicheskii Sbornik* (N.S.) **4(46)**, no. 3, 471–497,
Sergei Lvovich Sobolev introduced the function spaces $W^{l, p}$ (now called **Sobolev spaces**)
and proved the **Sobolev embedding theorems** relating weak differentiability in $L^p$ to
higher $L^q$ integrability and continuity / Hölder regularity.

## What is formalized

1. **1D Sobolev–Morrey Hölder and $L^\infty$ embeddings** (`sobolev_morrey_1d`,
   `sobolev_linfty_embedding_Icc`, `sobolev_linfty_embedding_L1`):
   for $1 < p$ and $u \in C^1([a, b])$,
   `|u y - u x| ≤ |y - x| ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)`
   and the quantitative $W^{1, p}(a, b) \hookrightarrow L^\infty([a, b])$ embedding (including the
   $p = 1$ endpoint).
2. **1D Poincaré–Friedrichs and Poincaré–Wirtinger inequalities**
   (`poincare_friedrichs_1d_rpow`, `poincare_friedrichs_1d`, `poincare_friedrichs_1d_right`,
   `poincare_friedrichs_1d_L2`, `poincare_wirtinger_1d_Lp`, `poincare_wirtinger_1d`):
   for $u(a) = 0$ (or $u(b) = 0$) and $1 \le p$, the sharp power inequality
   `∫ |u|^p ≤ ((b - a)^p / p) * ∫ |u'|^p` (yielding the sharp $L^2$ constant $(b - a)^2 / 2$
   and the $L^p$ norm bound $(b - a)$), plus the mean-zero Poincaré–Wirtinger inequalities on
   $[a, b]$.
3. **1D Global Sobolev and Gagliardo–Nirenberg–Sobolev inequalities on $\mathbb{R}$**
   (`sobolev_W11_linfty_real`, `sobolev_W11_linfty_real_atTop`, `sobolev_W11_linfty_sharp`,
   `sobolev_W12_tendsto_zero_atTop`, `sobolev_W12_tendsto_zero_atBot`,
   `sobolev_gagliardo_nirenberg_1d`, `sobolev_W12_integrable_rpow`, `sobolev_W12_Lq_real`):
   the $W^{1,1}(\mathbb{R}) \hookrightarrow L^\infty(\mathbb{R})$ embedding (with sharp constant
   $1/2$ when $u(\pm\infty) = 0$), automatic decay $u(x)^2 \to 0$ at $\pm\infty$ for $W^{1,2}$,
   the sharp 1D Gagliardo–Nirenberg / Agmon inequality
   `(u x)^2 ≤ (∫ u^2)^(1/2) * (∫ (u')^2)^(1/2)`, and the embedding
   $W^{1,2}(\mathbb{R}) \hookrightarrow L^q(\mathbb{R})$ for all $2 \le q < \infty$.
4. **Sobolev's critical conjugate exponent and dilation scaling obstruction**
   (`sobolevConjugate`, `sobolevConjugate_pos`, `sobolevConjugate_inv`, `lt_sobolevConjugate`,
   `sobolevConjugate_iter`, `sobolev_scaling_necessity`, `sobolev_scaling_necessity_eq`,
   `integral_dilation_rpow`, `SobolevRegime`, `sobolevRegime`, `sobolev_regime_trichotomy`,
   `sobolev_morrey_exponent_mem_Ioo`, `morrey_scaling_necessity`):
   in general dimension $n$, $p^* = np / (n - kp)$, the dilation scaling identity on $\mathbb{R}^n$,
   necessity of $1/q = 1/p - k/n$ for homogeneous Sobolev inequalities, transitivity of iterated
   conjugate exponents, and the subcritical / borderline / supercritical regime trichotomy.
5. **1D Hardy inequality** (`hardy_inequality_1d_sub`, `hardy_inequality_1d_Icc`,
   `hardy_inequality_1d`):
   for $1 < p$ and continuous $f \ge 0$, Hardy's inequality with sharp constant $(p / (p - 1))^p$
   on subintervals $[\varepsilon, R]$, bounded intervals $[0, R]$, and the full half-line
   $(0, \infty)$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace SovietLean.Sobolev1938

/-! ### Auxiliary lemmas -/

section Aux

private lemma holderConjugate_of_one_lt {p : ℝ} (hp : 1 < p) :
    p.HolderConjugate (p / (p - 1)) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  refine ⟨?_, hp0, div_pos hp0 hp1⟩
  have hpne : p ≠ 0 := hp0.ne'
  have hp1ne : p - 1 ≠ 0 := hp1.ne'
  field_simp [hpne, hp1ne]
  ring

private lemma rpow_sub_one_div {p : ℝ} (hp : 1 < p) :
    1 / (p / (p - 1)) = 1 - 1 / p := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  field_simp

private lemma continuousOn_of_hasDerivAt_Icc {a b : ℝ} {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t) :
    ContinuousOn u (Icc a b) :=
  fun t ht => (hderiv t ht).continuousAt.continuousWithinAt

private lemma intervalIntegrable_abs_rpow {a b p : ℝ} (hab : a ≤ b) (hp : 0 ≤ p)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    IntervalIntegrable (fun t => |g t| ^ p) volume a b := by
  have hcont : ContinuousOn (fun t => |g t| ^ p) (Icc a b) :=
    ContinuousOn.rpow_const hg.abs fun _ _ => Or.inr hp
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
  exact hcont.integrableOn_Icc

private lemma memLp_of_continuousOn_Icc {x y p : ℝ} {g : ℝ → ℝ}
    (hg : ContinuousOn g (Icc x y)) :
    MemLp g (ENNReal.ofReal p) (volume.restrict (Ioc x y)) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  refine MemLp.of_bound
    ((hg.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self) C ?_
  exact ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => hC t (Ioc_subset_Icc_self ht)

private lemma integral_abs_le_rpow_holder {x y p : ℝ} (hxy : x ≤ y) (hp : 1 < p)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc x y)) :
    (∫ t in x..y, |g t|) ≤
      (y - x) ^ (1 - 1 / p) * (∫ t in x..y, |g t| ^ p) ^ (1 / p) := by
  have hpq : p.HolderConjugate (p / (p - 1)) := holderConjugate_of_one_lt hp
  have h1q : 1 / (p / (p - 1)) = 1 - 1 / p := rpow_sub_one_div hp
  have hmem_g : MemLp (fun t => |g t|) (ENNReal.ofReal p) (volume.restrict (Ioc x y)) :=
    memLp_of_continuousOn_Icc hg.abs
  have hmem_one : MemLp (fun _ : ℝ => (1 : ℝ)) (ENNReal.ofReal (p / (p - 1)))
      (volume.restrict (Ioc x y)) :=
    memLp_const 1
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t _ => abs_nonneg (g t))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ => zero_le_one)
    hmem_g hmem_one
  simp only [mul_one, Real.one_rpow] at hhold
  simp only [intervalIntegral.integral_of_le hxy]
  have hone : (∫ _ : ℝ in Ioc x y, (1 : ℝ)) = y - x := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one,
        Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
  rw [hone, h1q, mul_comm] at hhold
  exact hhold

private lemma integral_rpow_mono_subinterval {a b x y p : ℝ}
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) (hp : 0 ≤ p)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc a b)) :
    (∫ t in x..y, |g t| ^ p) ≤ ∫ t in a..b, |g t| ^ p := by
  have hab : a ≤ b := le_trans hx.1 hx.2
  rw [intervalIntegral.integral_of_le hxy, intervalIntegral.integral_of_le hab]
  refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
  · exact (ContinuousOn.rpow_const hg.abs fun _ _ => Or.inr hp).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  · exact ae_of_all _ fun t => Real.rpow_nonneg (abs_nonneg _) p
  · exact Eventually.of_forall fun t ht => ⟨lt_of_le_of_lt hx.1 ht.1, le_trans ht.2 hy.2⟩

private lemma integral_rpow_nonneg {a b p : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} :
    0 ≤ ∫ t in a..b, |g t| ^ p :=
  intervalIntegral.integral_nonneg hab fun t _ => Real.rpow_nonneg (abs_nonneg (g t)) p

end Aux

/-! ### 1. 1D Sobolev–Morrey Hölder and $L^\infty$ Embeddings -/

section Section1

/-- **1D Sobolev–Morrey Hölder Inequality (Sobolev 1938, 1D case `p > 1 = n`).**
For `1 < p` and `u ∈ C¹([a, b])`, `u` satisfies the quantitative `(1 - 1 / p)`-Hölder bound
`|u y - u x| ≤ |y - x| ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)`
for all `x, y ∈ [a, b]`. -/
theorem sobolev_morrey_1d {a b p : ℝ} (hp : 1 < p) {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b))
    {x y : ℝ} (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |u y - u x| ≤ |y - x| ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hstep : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      |u t - u s| ≤ (t - s) ^ (1 - 1 / p) * (∫ r in a..b, |u' r| ^ p) ^ (1 / p) := by
    intro s t hs ht hst
    have hsub : uIcc s t ⊆ Icc a b := by
      rw [uIcc_of_le hst]
      exact Icc_subset_Icc hs.1 ht.2
    have hint : IntervalIntegrable u' volume s t := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
      exact (hcont.mono (Icc_subset_Icc hs.1 ht.2)).integrableOn_Icc
    have hftc : ∫ r in s..t, u' r = u t - u s :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hderiv r (hsub hr)) hint
    calc |u t - u s|
        = |∫ r in s..t, u' r| := by rw [hftc]
      _ ≤ ∫ r in s..t, |u' r| := intervalIntegral.abs_integral_le_integral_abs hst
      _ ≤ (t - s) ^ (1 - 1 / p) * (∫ r in s..t, |u' r| ^ p) ^ (1 / p) :=
          integral_abs_le_rpow_holder hst hp (hcont.mono (Icc_subset_Icc hs.1 ht.2))
      _ ≤ (t - s) ^ (1 - 1 / p) * (∫ r in a..b, |u' r| ^ p) ^ (1 / p) := by
          gcongr
          · exact integral_rpow_nonneg hst
          · exact integral_rpow_mono_subinterval hs ht hst hp0.le hcont
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hstep hx hy hxy
  · rw [abs_sub_comm (u y) (u x), abs_sub_comm y x, abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact hstep hy hx hyx

/-- **1D Sobolev $L^\infty$ Embedding on a Bounded Interval (`1 < p`).**
For `a < b`, `1 < p`, and `u ∈ C¹([a, b])`, every `x ∈ [a, b]` satisfies
`|u x| ≤ (b - a) ^ (-1 / p) * ‖u‖_{L^p} + (b - a) ^ (1 - 1 / p) * ‖u'‖_{L^p}`. -/
theorem sobolev_linfty_embedding_Icc {a b p : ℝ} (hab : a < b) (hp : 1 < p)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤
      (b - a) ^ (-1 / p) * (∫ t in a..b, |u t| ^ p) ^ (1 / p) +
      (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp0 : 0 < p := by linarith
  have hexp : 0 < 1 - 1 / p := by
    rw [sub_pos, div_lt_one hp0]; exact hp
  have hcont_u : ContinuousOn u (Icc a b) := continuousOn_of_hasDerivAt_Icc hderiv
  set D := (b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)
  have hpt : ∀ y ∈ Icc a b, |u x| ≤ |u y| + D := by
    intro y hy
    have hmor := sobolev_morrey_1d hp hderiv hcont hy hx
    have hyx : |x - y| ≤ b - a := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
    have hpow : |x - y| ^ (1 - 1 / p) ≤ (b - a) ^ (1 - 1 / p) :=
      Real.rpow_le_rpow (abs_nonneg _) hyx hexp.le
    have hdiff : |u x - u y| ≤ D :=
      hmor.trans (mul_le_mul_of_nonneg_right hpow
        (Real.rpow_nonneg (integral_rpow_nonneg hab.le) _))
    calc |u x| = |(u x - u y) + u y| := by ring_nf
      _ ≤ |u x - u y| + |u y| := abs_add_le _ _
      _ ≤ D + |u y| := by linarith
      _ = |u y| + D := by ring
  have hint_u : IntervalIntegrable (fun y => |u y|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hcont_u.abs.integrableOn_Icc
  have hmono : (∫ _ in a..b, |u x|) ≤ ∫ y in a..b, (|u y| + D) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hint_u.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add hint_u intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hdiv : |u x| ≤ (b - a)⁻¹ * (∫ y in a..b, |u y|) + D := by
    have hmul : (b - a) * |u x| ≤ (b - a) * ((b - a)⁻¹ * (∫ y in a..b, |u y|) + D) := by
      calc (b - a) * |u x|
          ≤ (∫ y in a..b, |u y|) + (b - a) * D := hmono
        _ = (b - a) * ((b - a)⁻¹ * (∫ y in a..b, |u y|) + D) := by
            field_simp [hba.ne']
    exact le_of_mul_le_mul_left hmul hba
  have hhold := integral_abs_le_rpow_holder hab.le hp hcont_u
  have hpow_id : (b - a)⁻¹ * (b - a) ^ (1 - 1 / p) = (b - a) ^ (-1 / p) := by
    rw [← Real.rpow_neg_one (b - a), ← Real.rpow_add hba]
    congr 1; ring
  calc |u x|
      ≤ (b - a)⁻¹ * (∫ y in a..b, |u y|) + D := hdiv
    _ ≤ (b - a)⁻¹ * ((b - a) ^ (1 - 1 / p) * (∫ t in a..b, |u t| ^ p) ^ (1 / p)) + D := by
        gcongr
    _ = (b - a) ^ (-1 / p) * (∫ t in a..b, |u t| ^ p) ^ (1 / p) + D := by
        rw [← mul_assoc, hpow_id]

/-- **1D Sobolev $L^\infty$ Embedding on a Bounded Interval (`p = 1` endpoint).**
For `a < b` and `u ∈ C¹([a, b])`, every `x ∈ [a, b]` satisfies
`|u x| ≤ (b - a)⁻¹ * ∫ t in a..b, |u t| + ∫ t in a..b, |u' t|`. -/
theorem sobolev_linfty_embedding_L1 {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b))
    {x : ℝ} (hx : x ∈ Icc a b) :
    |u x| ≤ (b - a)⁻¹ * (∫ t in a..b, |u t|) + (∫ t in a..b, |u' t|) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hcont_u : ContinuousOn u (Icc a b) := continuousOn_of_hasDerivAt_Icc hderiv
  set D := ∫ t in a..b, |u' t|
  have hpt : ∀ y ∈ Icc a b, |u x| ≤ |u y| + D := by
    intro y hy
    have hdiff : |u x - u y| ≤ D := by
      have hsub_step : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
          |u t - u s| ≤ ∫ r in a..b, |u' r| := by
        intro s t hs ht hst
        have hsub : uIcc s t ⊆ Icc a b := by
          rw [uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2
        have hint : IntervalIntegrable u' volume s t := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
          exact (hcont.mono (Icc_subset_Icc hs.1 ht.2)).integrableOn_Icc
        have hftc : ∫ r in s..t, u' r = u t - u s :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hderiv r (hsub hr)) hint
        calc |u t - u s|
            = |∫ r in s..t, u' r| := by rw [hftc]
          _ ≤ ∫ r in s..t, |u' r| := intervalIntegral.abs_integral_le_integral_abs hst
          _ ≤ ∫ r in a..b, |u' r| := by
              have hmono := integral_rpow_mono_subinterval hs ht hst zero_le_one hcont
              simpa [Real.rpow_one] using hmono
      rcases le_total y x with hyx | hxy
      · exact hsub_step hy hx hyx
      · rw [abs_sub_comm]; exact hsub_step hx hy hxy
    calc |u x| = |(u x - u y) + u y| := by ring_nf
      _ ≤ |u x - u y| + |u y| := abs_add_le _ _
      _ ≤ D + |u y| := by linarith
      _ = |u y| + D := by ring
  have hint_u : IntervalIntegrable (fun y => |u y|) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hcont_u.abs.integrableOn_Icc
  have hmono : (∫ _ in a..b, |u x|) ≤ ∫ y in a..b, (|u y| + D) :=
    intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
      (hint_u.add intervalIntegrable_const) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul,
      intervalIntegral.integral_add hint_u intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hmul : (b - a) * |u x| ≤ (b - a) * ((b - a)⁻¹ * (∫ y in a..b, |u y|) + D) := by
    calc (b - a) * |u x|
        ≤ (∫ y in a..b, |u y|) + (b - a) * D := hmono
      _ = (b - a) * ((b - a)⁻¹ * (∫ y in a..b, |u y|) + D) := by
          field_simp [hba.ne']
  exact le_of_mul_le_mul_left hmul hba

end Section1

/-! ### 2. 1D Poincaré–Friedrichs and Poincaré–Wirtinger Inequalities -/

section Section2

/-- **Sharp 1D $L^p$ Poincaré–Friedrichs Inequality (power form).**
If `1 ≤ p`, `a ≤ b`, `u ∈ C¹([a, b])`, and `u a = 0`, then
`∫ t in a..b, |u t| ^ p ≤ ((b - a) ^ p / p) * ∫ t in a..b, |u' t| ^ p`. -/
theorem poincare_friedrichs_1d_rpow {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b))
    (hua : u a = 0) :
    (∫ t in a..b, |u t| ^ p) ≤ ((b - a) ^ p / p) * (∫ t in a..b, |u' t| ^ p) := by
  have hp0 : 0 < p := by linarith
  have hcont_u : ContinuousOn u (Icc a b) := continuousOn_of_hasDerivAt_Icc hderiv
  set J := ∫ t in a..b, |u' t| ^ p
  have hJ : 0 ≤ J := integral_rpow_nonneg hab
  have hpt : ∀ x ∈ Icc a b, |u x| ^ p ≤ (x - a) ^ (p - 1) * J := by
    intro x hx
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul]
      have hsub : uIcc a x ⊆ Icc a b := by
        rw [uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2
      have hint : IntervalIntegrable u' volume a x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
        exact (hcont.mono (Icc_subset_Icc le_rfl hx.2)).integrableOn_Icc
      have hftc : ∫ t in a..x, u' t = u x - u a :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hderiv t (hsub ht)) hint
      rw [hua, sub_zero] at hftc
      calc |u x|
          = |∫ t in a..x, u' t| := by rw [hftc]
        _ ≤ ∫ t in a..x, |u' t| := intervalIntegral.abs_integral_le_integral_abs hx.1
        _ ≤ ∫ t in a..b, |u' t| ^ (1 : ℝ) := by
            simpa [Real.rpow_one] using
              integral_rpow_mono_subinterval ⟨le_rfl, hab⟩ hx hx.1 zero_le_one hcont
    · have hmor := sobolev_morrey_1d hp1 hderiv hcont ⟨le_rfl, hab⟩ hx
      rw [hua, sub_zero, abs_of_nonneg (sub_nonneg.mpr hx.1)] at hmor
      have hpow := Real.rpow_le_rpow (abs_nonneg _) hmor hp0.le
      rw [Real.mul_rpow (Real.rpow_nonneg (sub_nonneg.mpr hx.1) _) (Real.rpow_nonneg hJ _),
          ← Real.rpow_mul (sub_nonneg.mpr hx.1), ← Real.rpow_mul hJ] at hpow
      have h1 : (1 - 1 / p) * p = p - 1 := by field_simp [hp0.ne']
      have h2 : 1 / p * p = 1 := by field_simp [hp0.ne']
      rw [h1, h2, Real.rpow_one] at hpow
      exact hpow
  have hint_lhs : IntervalIntegrable (fun x => |u x| ^ p) volume a b :=
    intervalIntegrable_abs_rpow hab hp0.le hcont_u
  have hcont_pow : ContinuousOn (fun x => (x - a) ^ (p - 1)) (Icc a b) :=
    ContinuousOn.rpow_const (continuousOn_id.sub continuousOn_const) fun _ _ => Or.inr (by linarith)
  have hint_rhs : IntervalIntegrable (fun x => (x - a) ^ (p - 1) * J) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (hcont_pow.mul continuousOn_const).integrableOn_Icc
  have hmono : (∫ x in a..b, |u x| ^ p) ≤ ∫ x in a..b, (x - a) ^ (p - 1) * J :=
    intervalIntegral.integral_mono_on hab hint_lhs hint_rhs hpt
  rw [intervalIntegral.integral_mul_const] at hmono
  have hint_xa : (∫ x in a..b, (x - a) ^ (p - 1)) = (b - a) ^ p / p := by
    rw [intervalIntegral.integral_comp_sub_right (fun y => y ^ (p - 1)) a, sub_self]
    rw [integral_rpow (Or.inl (by linarith : -1 < p - 1))]
    simp [Real.zero_rpow hp0.ne']
  rw [hint_xa] at hmono
  exact hmono

/-- **1D Poincaré–Friedrichs Inequality (`u a = 0`).**
If `1 ≤ p`, `a ≤ b`, `u ∈ C¹([a, b])`, and `u a = 0`, then
`(∫ t in a..b, |u t| ^ p) ^ (1 / p) ≤ (b - a) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p)`. -/
theorem poincare_friedrichs_1d {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b))
    (hua : u a = 0) :
    (∫ t in a..b, |u t| ^ p) ^ (1 / p) ≤
      (b - a) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  have hJ : 0 ≤ ∫ t in a..b, |u' t| ^ p := integral_rpow_nonneg hab
  have hraw := poincare_friedrichs_1d_rpow hab hp hderiv hcont hua
  have hle : ((b - a) ^ p / p) * (∫ t in a..b, |u' t| ^ p) ≤
      (b - a) ^ p * (∫ t in a..b, |u' t| ^ p) := by
    gcongr
    exact div_le_self (Real.rpow_nonneg hba p) hp
  have hpow := Real.rpow_le_rpow (integral_rpow_nonneg hab) (hraw.trans hle)
    (div_nonneg zero_le_one hp0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hba p) hJ, ← Real.rpow_mul hba] at hpow
  have hpp : p * (1 / p) = 1 := by field_simp [hp0.ne']
  rw [hpp, Real.rpow_one] at hpow
  exact hpow

/-- **1D Poincaré–Friedrichs Inequality (`u b = 0`).**
Symmetric form when `u` vanishes at the right endpoint `b`. -/
theorem poincare_friedrichs_1d_right {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b))
    (hub : u b = 0) :
    (∫ t in a..b, |u t| ^ p) ^ (1 / p) ≤
      (b - a) * (∫ t in a..b, |u' t| ^ p) ^ (1 / p) := by
  set v : ℝ → ℝ := fun t => u (-t)
  set v' : ℝ → ℝ := fun t => -u' (-t)
  have hba : -b ≤ -a := neg_le_neg hab
  have hv_deriv : ∀ t ∈ Icc (-b) (-a), HasDerivAt v (v' t) t := by
    intro t ht
    have hmem : -t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp := (hderiv (-t) hmem).comp t (hasDerivAt_neg t)
    change HasDerivAt (fun s => u (-s)) (-u' (-t)) t
    convert hcomp using 1
    · rfl
    · ring
  have hv_cont : ContinuousOn v' (Icc (-b) (-a)) := by
    have hmaps : MapsTo Neg.neg (Icc (-b) (-a)) (Icc a b) := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    exact (hcont.comp continuousOn_neg hmaps).neg
  have hvb : v (-b) = 0 := by simp [v, hub]
  have hpf := poincare_friedrichs_1d hba hp hv_deriv hv_cont hvb
  have h1 : (∫ t in (-b)..(-a), |v t| ^ p) = ∫ t in a..b, |u t| ^ p := by
    simpa [v] using intervalIntegral.integral_comp_neg (fun t => |u t| ^ p) (a := -b) (b := -a)
  have h2 : (∫ t in (-b)..(-a), |v' t| ^ p) = ∫ t in a..b, |u' t| ^ p := by
    have heq : (fun t => |v' t| ^ p) = (fun t => |u' (-t)| ^ p) := by
      ext t; simp [v']
    rw [heq]
    simpa using intervalIntegral.integral_comp_neg (fun t => |u' t| ^ p) (a := -b) (b := -a)
  rw [h1, h2] at hpf
  have hsub : -a - -b = b - a := by ring
  rw [hsub] at hpf
  exact hpf

/-- **Sharp 1D $L^2$ Poincaré–Friedrichs Inequality.**
If `a ≤ b`, `u ∈ C¹([a, b])`, and `u a = 0`, then
`∫ t in a..b, (u t) ^ 2 ≤ ((b - a) ^ 2 / 2) * ∫ t in a..b, (u' t) ^ 2`. -/
theorem poincare_friedrichs_1d_L2 {a b : ℝ} (hab : a ≤ b)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b))
    (hua : u a = 0) :
    (∫ t in a..b, (u t) ^ 2) ≤ ((b - a) ^ 2 / 2) * (∫ t in a..b, (u' t) ^ 2) := by
  have h := poincare_friedrichs_1d_rpow hab (by norm_num : (1 : ℝ) ≤ 2) hderiv hcont hua
  have hsq : ∀ z : ℝ, |z| ^ (2 : ℝ) = z ^ 2 := fun z => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp only [hsq] at h
  have hba : (b - a) ^ (2 : ℝ) = (b - a) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hba] at h
  exact h

/-- **1D $L^p$ Poincaré–Wirtinger Inequality (`1 ≤ p`).**
For `a < b`, `1 ≤ p`, and `u ∈ C¹([a, b])`, letting `ū = (b - a)⁻¹ * ∫ s in a..b, u s`
be the mean value of `u` on `[a, b]`,
`∫ t in a..b, |u t - ū| ^ p ≤ (b - a) ^ p * ∫ t in a..b, |u' t| ^ p`. -/
theorem poincare_wirtinger_1d_Lp {a b p : ℝ} (hab : a < b) (hp : 1 ≤ p)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b)) :
    (∫ t in a..b, |u t - (b - a)⁻¹ * ∫ s in a..b, u s| ^ p) ≤
      (b - a) ^ p * (∫ t in a..b, |u' t| ^ p) := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hp0 : 0 < p := by linarith
  have hcont_u : ContinuousOn u (Icc a b) := continuousOn_of_hasDerivAt_Icc hderiv
  set ubar := (b - a)⁻¹ * ∫ s in a..b, u s
  set J := ∫ t in a..b, |u' t| ^ p
  have hJ : 0 ≤ J := integral_rpow_nonneg hab.le
  have hint_u : IntervalIntegrable u volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
    exact hcont_u.integrableOn_Icc
  have hosc : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b,
      |u x - u y| ≤ (b - a) ^ (1 - 1 / p) * J ^ (1 / p) := by
    intro x hx y hy
    rcases eq_or_lt_of_le hp with rfl | hp1
    · simp only [div_one, sub_self, Real.rpow_zero, one_mul, Real.rpow_one]
      have hstep : ∀ ⦃s t : ℝ⦄, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
          |u t - u s| ≤ ∫ r in a..b, |u' r| ^ (1 : ℝ) := by
        intro s t hs ht hst
        have hsub : uIcc s t ⊆ Icc a b := by
          rw [uIcc_of_le hst]; exact Icc_subset_Icc hs.1 ht.2
        have hint : IntervalIntegrable u' volume s t := by
          rw [intervalIntegrable_iff_integrableOn_Icc_of_le hst]
          exact (hcont.mono (Icc_subset_Icc hs.1 ht.2)).integrableOn_Icc
        have hftc : ∫ r in s..t, u' r = u t - u s :=
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r hr => hderiv r (hsub hr)) hint
        calc |u t - u s|
            = |∫ r in s..t, u' r| := by rw [hftc]
          _ ≤ ∫ r in s..t, |u' r| := intervalIntegral.abs_integral_le_integral_abs hst
          _ ≤ ∫ r in a..b, |u' r| ^ (1 : ℝ) := by
              simpa [Real.rpow_one] using
                integral_rpow_mono_subinterval hs ht hst zero_le_one hcont
      rcases le_total y x with hyx | hxy
      · exact hstep hy hx hyx
      · rw [abs_sub_comm]; exact hstep hx hy hxy
    · have hmor := sobolev_morrey_1d hp1 hderiv hcont hy hx
      have hxy : |x - y| ≤ b - a := by
        rw [abs_le]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
      have hexp : 0 < 1 - 1 / p := by rw [sub_pos, div_lt_one hp0]; exact hp1
      exact hmor.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (abs_nonneg _) hxy hexp.le) (Real.rpow_nonneg hJ _))
  have hpt : ∀ x ∈ Icc a b, |u x - ubar| ^ p ≤ (b - a) ^ (p - 1) * J := by
    intro x hx
    have hdiff_eq : u x - ubar = (b - a)⁻¹ * ∫ y in a..b, (u x - u y) := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const hint_u,
          intervalIntegral.integral_const, smul_eq_mul, mul_sub]
      simp [ubar, hba.ne']
    have habs : |u x - ubar| ≤ (b - a) ^ (1 - 1 / p) * J ^ (1 / p) := by
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hba)]
      have hint_diff : IntervalIntegrable (fun y => |u x - u y|) volume a b := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab.le]
        exact (continuousOn_const.sub hcont_u).abs.integrableOn_Icc
      have h1 : |∫ y in a..b, (u x - u y)| ≤ ∫ y in a..b, |u x - u y| :=
        intervalIntegral.abs_integral_le_integral_abs hab.le
      have h2 : (∫ y in a..b, |u x - u y|) ≤
          ∫ _ in a..b, ((b - a) ^ (1 - 1 / p) * J ^ (1 / p)) :=
        intervalIntegral.integral_mono_on hab.le hint_diff intervalIntegrable_const (hosc x hx)
      rw [intervalIntegral.integral_const, smul_eq_mul] at h2
      calc (b - a)⁻¹ * |∫ y in a..b, (u x - u y)|
          ≤ (b - a)⁻¹ * ((b - a) * ((b - a) ^ (1 - 1 / p) * J ^ (1 / p))) := by
            gcongr; exact h1.trans h2
        _ = (b - a) ^ (1 - 1 / p) * J ^ (1 / p) := by
            rw [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul]
    have hpow := Real.rpow_le_rpow (abs_nonneg _) habs hp0.le
    rw [Real.mul_rpow (Real.rpow_nonneg hba.le _) (Real.rpow_nonneg hJ _),
        ← Real.rpow_mul hba.le, ← Real.rpow_mul hJ] at hpow
    have h1 : (1 - 1 / p) * p = p - 1 := by field_simp [hp0.ne']
    have h2 : 1 / p * p = 1 := by field_simp [hp0.ne']
    rw [h1, h2, Real.rpow_one] at hpow
    exact hpow
  have hint_lhs : IntervalIntegrable (fun x => |u x - ubar| ^ p) volume a b :=
    intervalIntegrable_abs_rpow hab.le hp0.le (hcont_u.sub continuousOn_const)
  have hmono : (∫ x in a..b, |u x - ubar| ^ p) ≤
      ∫ _ in a..b, ((b - a) ^ (p - 1) * J) :=
    intervalIntegral.integral_mono_on hab.le hint_lhs intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc (∫ x in a..b, |u x - ubar| ^ p)
      ≤ (b - a) * ((b - a) ^ (p - 1) * J) := hmono
    _ = ((b - a) ^ (1 : ℝ) * (b - a) ^ (p - 1)) * J := by rw [Real.rpow_one, mul_assoc]
    _ = (b - a) ^ p * J := by rw [← Real.rpow_add hba]; ring_nf

/-- **1D $L^2$ Poincaré–Wirtinger Inequality.**
For `a < b` and `u ∈ C¹([a, b])`, letting `ū = (b - a)⁻¹ * ∫ s in a..b, u s`,
`∫ t in a..b, (u t - ū) ^ 2 ≤ (b - a) ^ 2 * ∫ t in a..b, (u' t) ^ 2`. -/
theorem poincare_wirtinger_1d {a b : ℝ} (hab : a < b)
    {u u' : ℝ → ℝ}
    (hderiv : ∀ t ∈ Icc a b, HasDerivAt u (u' t) t)
    (hcont : ContinuousOn u' (Icc a b)) :
    (∫ t in a..b, (u t - (b - a)⁻¹ * ∫ s in a..b, u s) ^ 2) ≤
      (b - a) ^ 2 * (∫ t in a..b, (u' t) ^ 2) := by
  have h := poincare_wirtinger_1d_Lp hab (by norm_num : (1 : ℝ) ≤ 2) hderiv hcont
  have hsq : ∀ z : ℝ, |z| ^ (2 : ℝ) = z ^ 2 := fun z => by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
  simp only [hsq] at h
  have hba : (b - a) ^ (2 : ℝ) = (b - a) ^ 2 := by
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hba] at h
  exact h

end Section2

/-! ### 3. 1D Global Sobolev and Gagliardo–Nirenberg–Sobolev Inequalities on `ℝ` -/

section Section3

/-- **Global 1D Sobolev Embedding $W^{1,1}(\mathbb{R}) \hookrightarrow L^\infty(\mathbb{R})$
(vanishing at $-\infty$).**
If `u` is `C¹` on `ℝ`, `u' ∈ L¹(ℝ)`, and `u(t) → 0` as `t → -∞`, then
`∀ x, |u x| ≤ ∫ t, |u' t|`. -/
theorem sobolev_W11_linfty_real {u u' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hint : Integrable u' volume)
    (hbot : Tendsto u atBot (nhds 0)) :
    ∀ x : ℝ, |u x| ≤ ∫ t, |u' t| := by
  intro x
  have hnorm_int : Integrable (fun t => |u' t|) volume := hint.abs
  have hbound : ∀ n : ℕ, |u x - u (x - n)| ≤ ∫ t, |u' t| := by
    intro n
    have hle : x - (n : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hftc : ∫ t in (x - n)..x, u' t = u x - u (x - n) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont.intervalIntegrable _ _)
    calc |u x - u (x - n)|
        = |∫ t in (x - n)..x, u' t| := by rw [hftc]
      _ ≤ ∫ t in (x - n)..x, |u' t| := intervalIntegral.abs_integral_le_integral_abs hle
      _ = ∫ t in Ioc (x - n) x, |u' t| := intervalIntegral.integral_of_le hle
      _ ≤ ∫ t, |u' t| :=
          MeasureTheory.setIntegral_le_integral hnorm_int (ae_of_all _ fun t => abs_nonneg _)
  have hseq : Tendsto (fun n : ℕ => x - (n : ℝ)) atTop atBot := by
    rw [tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (x - M)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hlim : Tendsto (fun n : ℕ => |u x - u (x - n)|) atTop (nhds |u x|) := by
    have hsub : Tendsto (fun n : ℕ => u x - u (x - (n : ℝ))) atTop (nhds (u x - 0)) :=
      (tendsto_const_nhds (x := u x)).sub (hbot.comp hseq)
    simpa [sub_zero] using hsub.abs
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

/-- **Global 1D Sobolev Embedding $W^{1,1}(\mathbb{R}) \hookrightarrow L^\infty(\mathbb{R})$
(vanishing at $+\infty$).** -/
theorem sobolev_W11_linfty_real_atTop {u u' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hint : Integrable u' volume)
    (htop : Tendsto u atTop (nhds 0)) :
    ∀ x : ℝ, |u x| ≤ ∫ t, |u' t| := by
  intro x
  have hnorm_int : Integrable (fun t => |u' t|) volume := hint.abs
  have hbound : ∀ n : ℕ, |u (x + n) - u x| ≤ ∫ t, |u' t| := by
    intro n
    have hle : x ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hftc : ∫ t in x..(x + n), u' t = u (x + n) - u x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont.intervalIntegrable _ _)
    calc |u (x + n) - u x|
        = |∫ t in x..(x + n), u' t| := by rw [hftc]
      _ ≤ ∫ t in x..(x + n), |u' t| := intervalIntegral.abs_integral_le_integral_abs hle
      _ = ∫ t in Ioc x (x + n), |u' t| := intervalIntegral.integral_of_le hle
      _ ≤ ∫ t, |u' t| :=
          MeasureTheory.setIntegral_le_integral hnorm_int (ae_of_all _ fun t => abs_nonneg _)
  have hseq : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ => |u (x + n) - u x|) atTop (nhds |u x|) := by
    have hsub : Tendsto (fun n : ℕ => u (x + (n : ℝ)) - u x) atTop (nhds (0 - u x)) :=
      (htop.comp hseq).sub (tendsto_const_nhds (x := u x))
    simpa [zero_sub, abs_neg] using hsub.abs
  exact le_of_tendsto hlim (Eventually.of_forall hbound)

/-- **Sharp Global 1D Sobolev Embedding $W^{1,1}(\mathbb{R}) \hookrightarrow L^\infty$.**
When `u(t) → 0` at BOTH `±∞`, the optimal constant improves from `1` to `1 / 2`:
`∀ x, |u x| ≤ (1 / 2) * ∫ t, |u' t|`. -/
theorem sobolev_W11_linfty_sharp {u u' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hint : Integrable u' volume)
    (hbot : Tendsto u atBot (nhds 0))
    (htop : Tendsto u atTop (nhds 0)) :
    ∀ x : ℝ, |u x| ≤ (1 / 2) * ∫ t, |u' t| := by
  intro x
  have hnorm_int : Integrable (fun t => |u' t|) volume := hint.abs
  have hbound : ∀ n : ℕ, |u x - u (x - n)| + |u (x + n) - u x| ≤ ∫ t, |u' t| := by
    intro n
    have hle1 : x - (n : ℝ) ≤ x := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle2 : x ≤ x + (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hftc1 : ∫ t in (x - n)..x, u' t = u x - u (x - n) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont.intervalIntegrable _ _)
    have hftc2 : ∫ t in x..(x + n), u' t = u (x + n) - u x :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        (hcont.intervalIntegrable _ _)
    have habs1 : |u x - u (x - n)| ≤ ∫ t in (x - n)..x, |u' t| := by
      rw [← hftc1]; exact intervalIntegral.abs_integral_le_integral_abs hle1
    have habs2 : |u (x + n) - u x| ≤ ∫ t in x..(x + n), |u' t| := by
      rw [← hftc2]; exact intervalIntegral.abs_integral_le_integral_abs hle2
    calc |u x - u (x - n)| + |u (x + n) - u x|
        ≤ (∫ t in (x - n)..x, |u' t|) + (∫ t in x..(x + n), |u' t|) := add_le_add habs1 habs2
      _ = ∫ t in (x - n)..(x + n), |u' t| :=
          intervalIntegral.integral_add_adjacent_intervals
            (hcont.abs.intervalIntegrable _ _) (hcont.abs.intervalIntegrable _ _)
      _ = ∫ t in Ioc (x - n) (x + n), |u' t| :=
          intervalIntegral.integral_of_le (le_trans hle1 hle2)
      _ ≤ ∫ t, |u' t| :=
          MeasureTheory.setIntegral_le_integral hnorm_int (ae_of_all _ fun t => abs_nonneg _)
  have hseq_bot : Tendsto (fun n : ℕ => x - (n : ℝ)) atTop atBot := by
    rw [tendsto_atBot]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (x - M)
    filter_upwards [Filter.eventually_ge_atTop N] with n hn
    have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  have hseq_top : Tendsto (fun n : ℕ => x + (n : ℝ)) atTop atTop :=
    tendsto_const_nhds.add_atTop tendsto_natCast_atTop_atTop
  have hlim1 : Tendsto (fun n : ℕ => |u x - u (x - n)|) atTop (nhds |u x|) := by
    have hsub : Tendsto (fun n : ℕ => u x - u (x - (n : ℝ))) atTop (nhds (u x - 0)) :=
      (tendsto_const_nhds (x := u x)).sub (hbot.comp hseq_bot)
    simpa [sub_zero] using hsub.abs
  have hlim2 : Tendsto (fun n : ℕ => |u (x + n) - u x|) atTop (nhds |u x|) := by
    have hsub : Tendsto (fun n : ℕ => u (x + (n : ℝ)) - u x) atTop (nhds (0 - u x)) :=
      (htop.comp hseq_top).sub (tendsto_const_nhds (x := u x))
    simpa [zero_sub, abs_neg] using hsub.abs
  have h2 : |u x| + |u x| ≤ ∫ t, |u' t| :=
    le_of_tendsto (hlim1.add hlim2) (Eventually.of_forall hbound)
  linarith

/-- Auxiliary integrability of `2 * u * u'` for `u ∈ W^{1,2}(ℝ)`. -/
private lemma integrable_two_mul_deriv {u u' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hu2 : Integrable (fun t => (u t) ^ 2) volume)
    (hu'2 : Integrable (fun t => (u' t) ^ 2) volume) :
    Integrable (fun t => 2 * u t * u' t) volume := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  refine (hu2.add hu'2).mono' ((continuous_const.mul hcont_u).mul hcont).aestronglyMeasurable ?_
  refine ae_of_all _ fun t => ?_
  change |2 * u t * u' t| ≤ (u t) ^ 2 + (u' t) ^ 2
  have hsq : 0 ≤ (|u t| - |u' t|) ^ 2 := sq_nonneg _
  have hmul : |2 * u t * u' t| = 2 * |u t| * |u' t| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [hmul]
  nlinarith [sq_abs (u t), sq_abs (u' t)]

/-- Elementary $L^2(\mathbb{R})$ Cauchy–Schwarz via the quadratic discriminant. -/
private lemma integral_abs_mul_le_L2 {f g : ℝ → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hf2 : Integrable (fun t => (f t) ^ 2) volume)
    (hg2 : Integrable (fun t => (g t) ^ 2) volume) :
    (∫ t, |f t| * |g t|) ≤
      (∫ t, (f t) ^ 2) ^ (1 / 2 : ℝ) * (∫ t, (g t) ^ 2) ^ (1 / 2 : ℝ) := by
  have hfg : Integrable (fun t => |f t| * |g t|) volume := by
    refine (hf2.add hg2).mono' (hf.abs.mul hg.abs).aestronglyMeasurable ?_
    refine ae_of_all _ fun t => ?_
    change |(|f t| * |g t|)| ≤ (f t) ^ 2 + (g t) ^ 2
    rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (abs_nonneg _))]
    nlinarith [sq_nonneg (|f t| - |g t|), sq_abs (f t), sq_abs (g t)]
  set A := ∫ t, (f t) ^ 2
  set B := ∫ t, (g t) ^ 2
  set C := ∫ t, |f t| * |g t|
  have hA : 0 ≤ A := integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
  have hquad : ∀ c : ℝ, 0 ≤ A - 2 * c * C + c ^ 2 * B := by
    intro c
    have hnn : 0 ≤ ∫ t, (|f t| - c * |g t|) ^ 2 := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun t => (|f t| - c * |g t|) ^ 2) =
        (fun t => (f t) ^ 2 - 2 * c * (|f t| * |g t|) + c ^ 2 * (g t) ^ 2) := by
      ext t
      have h1 : |f t| ^ 2 = (f t) ^ 2 := sq_abs (f t)
      have h2 : |g t| ^ 2 = (g t) ^ 2 := sq_abs (g t)
      nlinarith
    have hsub_int : Integrable (fun t => (f t) ^ 2 - 2 * c * (|f t| * |g t|)) volume :=
      hf2.sub (hfg.const_mul (2 * c))
    rw [hexp, integral_add hsub_int (hg2.const_mul (c ^ 2)),
        integral_sub hf2 (hfg.const_mul (2 * c)), integral_const_mul, integral_const_mul] at hnn
    exact hnn
  have hCsq : C ^ 2 ≤ A * B := by
    rcases eq_or_lt_of_le hB with hB0 | hBpos
    · have hlin : ∀ c : ℝ, 0 ≤ A - 2 * c * C := fun c => by
        have h := hquad c; rw [← hB0, mul_zero, add_zero] at h; exact h
      have hC0 : C = 0 := by
        by_contra hne
        have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hne)
        have h := hlin ((A + 1) / (2 * C))
        have hcancel : 2 * ((A + 1) / (2 * C)) * C = A + 1 := by field_simp [hCpos.ne']
        linarith
      rw [hC0, zero_pow (by norm_num), ← hB0, mul_zero]
    · have h := hquad (C / B)
      have hsimp : A - 2 * (C / B) * C + (C / B) ^ 2 * B = (A * B - C ^ 2) / B := by
        field_simp [hBpos.ne']; ring
      rw [hsimp, div_nonneg_iff] at h
      rcases h with ⟨hnum, _⟩ | ⟨_, hden⟩
      · linarith
      · linarith
  have hsqrt := Real.rpow_le_rpow (sq_nonneg C) hCsq (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hClhs : (C ^ 2) ^ (1 / 2 : ℝ) = C := by
    rw [show C ^ 2 = C ^ (2 : ℝ) by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast],
      ← Real.rpow_mul hC]
    norm_num
  rw [hClhs, Real.mul_rpow hA hB] at hsqrt
  exact hsqrt

/-- **Decay at $+\infty$ for $W^{1,2}(\mathbb{R})$ functions.**
Any `C¹` function `u` with `u, u' ∈ L²(ℝ)` automatically satisfies
`(u t)^2 → 0` as `t → +∞`. -/
theorem sobolev_W12_tendsto_zero_atTop {u u' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hu2 : Integrable (fun t => (u t) ^ 2) volume)
    (hu'2 : Integrable (fun t => (u' t) ^ 2) volume) :
    Tendsto (fun t => (u t) ^ 2) atTop (nhds 0) := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hv_deriv : ∀ t, HasDerivAt (fun s => (u s) ^ 2) (2 * u t * u' t) t := by
    intro t
    have h := (hderiv t).pow 2
    convert h using 1
    ring
  have hv'_cont : Continuous (fun t => 2 * u t * u' t) :=
    (continuous_const.mul hcont_u).mul hcont
  have hv'_int : Integrable (fun t => 2 * u t * u' t) volume :=
    integrable_two_mul_deriv hderiv hcont hu2 hu'2
  have hftc : ∀ x : ℝ, (u x) ^ 2 = (u 0) ^ 2 + ∫ t in (0 : ℝ)..x, (2 * u t * u' t) := by
    intro x
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hv_deriv t)
      (hv'_cont.intervalIntegrable 0 x)
    linarith
  have htend_int : Tendsto (fun x => ∫ t in (0 : ℝ)..x, (2 * u t * u' t)) atTop
      (nhds (∫ t in Ioi (0 : ℝ), (2 * u t * u' t))) :=
    intervalIntegral_tendsto_integral_Ioi 0 hv'_int.integrableOn tendsto_id
  set L := (u 0) ^ 2 + ∫ t in Ioi (0 : ℝ), (2 * u t * u' t)
  have hlim : Tendsto (fun x => (u x) ^ 2) atTop (nhds L) := by
    have h := (tendsto_const_nhds (x := (u 0) ^ 2)).add htend_int
    exact h.congr fun x => (hftc x).symm
  have hL_nonneg : 0 ≤ L := ge_of_tendsto hlim (Eventually.of_forall fun x => sq_nonneg (u x))
  have hL_zero : L = 0 := by
    by_contra hne
    have hL_pos : 0 < L := lt_of_le_of_ne hL_nonneg (Ne.symm hne)
    have hev : ∀ᶠ x in atTop, L / 2 ≤ (u x) ^ 2 :=
      hlim.eventually (Ici_mem_nhds (by linarith))
    rw [Filter.eventually_atTop] at hev
    obtain ⟨R, hR⟩ := hev
    set I := ∫ t, (u t) ^ 2
    have hI_nonneg : 0 ≤ I := integral_nonneg fun t => sq_nonneg _
    set M := (I + 1) / (L / 2)
    have hM_pos : 0 < M := div_pos (by linarith) (by linarith)
    have hle_int : M * (L / 2) ≤ I := by
      have h1 : M * (L / 2) = ∫ _ in R..(R + M), (L / 2) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      rw [h1]
      have h2 : (∫ _ in R..(R + M), (L / 2)) ≤ ∫ t in R..(R + M), (u t) ^ 2 :=
        intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          ((hcont_u.pow 2).intervalIntegrable _ _) (fun t ht => hR t ht.1)
      have h3 : (∫ t in R..(R + M), (u t) ^ 2) ≤ I := by
        rw [intervalIntegral.integral_of_le (by linarith)]
        exact MeasureTheory.setIntegral_le_integral hu2 (ae_of_all _ fun t => sq_nonneg _)
      exact h2.trans h3
    have hML : M * (L / 2) = I + 1 := by
      dsimp [M]; field_simp [hL_pos.ne']
    linarith
  rwa [hL_zero] at hlim

/-- **Decay at $-\infty$ for $W^{1,2}(\mathbb{R})$ functions.**
Any `C¹` function `u` with `u, u' ∈ L²(ℝ)` automatically satisfies
`(u t)^2 → 0` as `t → -∞`. -/
theorem sobolev_W12_tendsto_zero_atBot {u u' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hu2 : Integrable (fun t => (u t) ^ 2) volume)
    (hu'2 : Integrable (fun t => (u' t) ^ 2) volume) :
    Tendsto (fun t => (u t) ^ 2) atBot (nhds 0) := by
  set v : ℝ → ℝ := fun t => u (-t)
  set v' : ℝ → ℝ := fun t => -u' (-t)
  have hv_deriv : ∀ t, HasDerivAt v (v' t) t := by
    intro t
    have hcomp := (hderiv (-t)).comp t (hasDerivAt_neg t)
    change HasDerivAt (fun s => u (-s)) (-u' (-t)) t
    convert hcomp using 1
    · rfl
    · ring
  have hv_cont : Continuous v' := (hcont.comp continuous_neg).neg
  have hv2 : Integrable (fun t => (v t) ^ 2) volume := by
    simpa [v] using hu2.comp_neg
  have hv'2 : Integrable (fun t => (v' t) ^ 2) volume := by
    have heq : (fun t => (v' t) ^ 2) = (fun t => (u' (-t)) ^ 2) := by
      ext t; simp [v']
    rw [heq]
    exact hu'2.comp_neg
  have htop := sobolev_W12_tendsto_zero_atTop hv_deriv hv_cont hv2 hv'2
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun t => ?_
  simp [v]

/-- **1D Gagliardo–Nirenberg / Agmon Inequality (sharp constant `1`).**
For any `C¹` function `u` on `ℝ` with `u, u' ∈ L²(ℝ)`:
`∀ x : ℝ, (u x) ^ 2 ≤ (∫ t, (u t) ^ 2) ^ (1 / 2) * (∫ t, (u' t) ^ 2) ^ (1 / 2)`. -/
theorem sobolev_gagliardo_nirenberg_1d {u u' : ℝ → ℝ}
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hu2 : Integrable (fun t => (u t) ^ 2) volume)
    (hu'2 : Integrable (fun t => (u' t) ^ 2) volume) :
    ∀ x : ℝ, (u x) ^ 2 ≤
      (∫ t, (u t) ^ 2) ^ (1 / 2 : ℝ) * (∫ t, (u' t) ^ 2) ^ (1 / 2 : ℝ) := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hv_deriv : ∀ t, HasDerivAt (fun s => (u s) ^ 2) (2 * u t * u' t) t := by
    intro t
    have h := (hderiv t).pow 2
    convert h using 1
    ring
  have hv'_cont : Continuous (fun t => 2 * u t * u' t) :=
    (continuous_const.mul hcont_u).mul hcont
  have hv'_int : Integrable (fun t => 2 * u t * u' t) volume :=
    integrable_two_mul_deriv hderiv hcont hu2 hu'2
  have hbot := sobolev_W12_tendsto_zero_atBot hderiv hcont hu2 hu'2
  have htop := sobolev_W12_tendsto_zero_atTop hderiv hcont hu2 hu'2
  have hsharp := sobolev_W11_linfty_sharp hv_deriv hv'_cont hv'_int hbot htop
  have hcs := integral_abs_mul_le_L2 hcont_u hcont hu2 hu'2
  intro x
  have hx := hsharp x
  rw [abs_of_nonneg (sq_nonneg (u x))] at hx
  have heq : (1 / 2 : ℝ) * ∫ t, |2 * u t * u' t| = ∫ t, |u t| * |u' t| := by
    have hfun : (fun t => |2 * u t * u' t|) = (fun t => 2 * (|u t| * |u' t|)) := by
      ext t
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc]
    rw [hfun, integral_const_mul]
    ring
  rw [heq] at hx
  exact hx.trans hcs

/-- **Integrability of `|u|^q` for `u ∈ W^{1,2}(ℝ)` and `2 ≤ q`.** -/
theorem sobolev_W12_integrable_rpow {u u' : ℝ → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hu2 : Integrable (fun t => (u t) ^ 2) volume)
    (hu'2 : Integrable (fun t => (u' t) ^ 2) volume) :
    Integrable (fun t => |u t| ^ q) volume := by
  have hcont_u : Continuous u := continuous_iff_continuousAt.mpr fun t => (hderiv t).continuousAt
  have hgn := sobolev_gagliardo_nirenberg_1d hderiv hcont hu2 hu'2
  set A := (∫ t, (u t) ^ 2) ^ (1 / 2 : ℝ) * (∫ t, (u' t) ^ 2) ^ (1 / 2 : ℝ)
  have hcont_q : Continuous (fun t => |u t| ^ q) :=
    Continuous.rpow_const hcont_u.abs fun _ => Or.inr (by linarith)
  refine (hu2.const_mul (A ^ ((q - 2) / 2))).mono' hcont_q.aestronglyMeasurable ?_
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) q)]
  by_cases hut : u t = 0
  · simp only [hut, abs_zero, Real.zero_rpow (by linarith : q ≠ 0),
      zero_pow (by norm_num : 2 ≠ 0), mul_zero, le_refl]
  · have hpos : 0 < |u t| := abs_pos.mpr hut
    have h2 : (u t) ^ 2 = |u t| ^ (2 : ℝ) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
    have hsplit : |u t| ^ q = |u t| ^ (q - 2) * (u t) ^ 2 := by
      rw [h2, ← Real.rpow_add hpos]; congr 1; ring
    have hbound : |u t| ^ (q - 2) ≤ A ^ ((q - 2) / 2) := by
      have hsq : |u t| ^ (q - 2) = ((u t) ^ 2) ^ ((q - 2) / 2) := by
        rw [h2, ← Real.rpow_mul hpos.le]; congr 1; ring
      rw [hsq]
      exact Real.rpow_le_rpow (sq_nonneg _) (hgn t) (by linarith)
    rw [hsplit]
    exact mul_le_mul_of_nonneg_right hbound (sq_nonneg _)

/-- **1D Sobolev Embedding $W^{1,2}(\mathbb{R}) \hookrightarrow L^q(\mathbb{R})$ (`2 ≤ q < ∞`).**
For any `C¹` function `u` on `ℝ` with `u, u' ∈ L²(ℝ)` and any `2 ≤ q`:
`‖u‖_{L^q} ≤ ‖u‖_{L^2} ^ ((q + 2) / (2 * q)) * ‖u'‖_{L^2} ^ ((q - 2) / (2 * q))`. -/
theorem sobolev_W12_Lq_real {u u' : ℝ → ℝ} {q : ℝ} (hq : 2 ≤ q)
    (hderiv : ∀ t, HasDerivAt u (u' t) t)
    (hcont : Continuous u')
    (hu2 : Integrable (fun t => (u t) ^ 2) volume)
    (hu'2 : Integrable (fun t => (u' t) ^ 2) volume) :
    (∫ t, |u t| ^ q) ^ (1 / q) ≤
      ((∫ t, (u t) ^ 2) ^ (1 / 2 : ℝ)) ^ ((q + 2) / (2 * q)) *
      ((∫ t, (u' t) ^ 2) ^ (1 / 2 : ℝ)) ^ ((q - 2) / (2 * q)) := by
  have hq0 : 0 < q := by linarith
  have hgn := sobolev_gagliardo_nirenberg_1d hderiv hcont hu2 hu'2
  set N := (∫ t, (u t) ^ 2) ^ (1 / 2 : ℝ)
  set N' := (∫ t, (u' t) ^ 2) ^ (1 / 2 : ℝ)
  have hI : 0 ≤ ∫ t, (u t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hI' : 0 ≤ ∫ t, (u' t) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hN : 0 ≤ N := Real.rpow_nonneg hI _
  have hN' : 0 ≤ N' := Real.rpow_nonneg hI' _
  have hint_q : Integrable (fun t => |u t| ^ q) volume :=
    sobolev_W12_integrable_rpow hq hderiv hcont hu2 hu'2
  have hpt : ∀ t, |u t| ^ q ≤ (N * N') ^ ((q - 2) / 2) * (u t) ^ 2 := by
    intro t
    by_cases hut : u t = 0
    · simp only [hut, abs_zero, Real.zero_rpow hq0.ne', zero_pow (by norm_num : 2 ≠ 0),
        mul_zero, le_refl]
    · have hpos : 0 < |u t| := abs_pos.mpr hut
      have h2 : (u t) ^ 2 = |u t| ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]
      have hsplit : |u t| ^ q = ((u t) ^ 2) ^ ((q - 2) / 2) * (u t) ^ 2 := by
        rw [h2, ← Real.rpow_mul hpos.le, ← Real.rpow_add hpos]
        congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (sq_nonneg _) (hgn t) (by linarith)) (sq_nonneg _)
  have hint_le : (∫ t, |u t| ^ q) ≤ (N * N') ^ ((q - 2) / 2) * ∫ t, (u t) ^ 2 := by
    rw [← integral_const_mul]
    exact integral_mono hint_q (hu2.const_mul _) hpt
  have hNsq : ∫ t, (u t) ^ 2 = N ^ (2 : ℝ) := by
    dsimp [N]
    rw [← Real.rpow_mul hI]
    norm_num
  have hcombine : (N * N') ^ ((q - 2) / 2) * ∫ t, (u t) ^ 2 =
      N ^ ((q + 2) / 2) * N' ^ ((q - 2) / 2) := by
    rw [hNsq, Real.mul_rpow hN hN']
    by_cases hN0 : N = 0
    · rw [hN0]
      have hq2 : (q + 2) / 2 ≠ 0 := by linarith
      rw [Real.zero_rpow hq2, Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    · have hNpos : 0 < N := lt_of_le_of_ne hN (Ne.symm hN0)
      calc N ^ ((q - 2) / 2) * N' ^ ((q - 2) / 2) * N ^ (2 : ℝ)
          = (N ^ ((q - 2) / 2) * N ^ (2 : ℝ)) * N' ^ ((q - 2) / 2) := by ring
        _ = N ^ ((q + 2) / 2) * N' ^ ((q - 2) / 2) := by
            rw [← Real.rpow_add hNpos]; congr 2; ring
  rw [hcombine] at hint_le
  have hpow := Real.rpow_le_rpow (integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) _)
    hint_le (div_nonneg zero_le_one hq0.le)
  rw [Real.mul_rpow (Real.rpow_nonneg hN _) (Real.rpow_nonneg hN' _),
      ← Real.rpow_mul hN, ← Real.rpow_mul hN'] at hpow
  have he1 : (q + 2) / 2 * (1 / q) = (q + 2) / (2 * q) := by ring
  have he2 : (q - 2) / 2 * (1 / q) = (q - 2) / (2 * q) := by ring
  rw [he1, he2] at hpow
  exact hpow

end Section3

/-! ### 4. Sobolev's Critical Conjugate Exponent and Dilation Scaling Obstruction -/

section Section4

/-- **Sobolev's Critical Conjugate Exponent (Sobolev 1938).**
In dimension `n` with derivative order `k` and integrability exponent `p` satisfying `k * p < n`,
the critical embedding exponent is `p^* = n * p / (n - k * p)`. -/
noncomputable def sobolevConjugate (n k p : ℝ) : ℝ :=
  n * p / (n - k * p)

/-- Positivity of the Sobolev conjugate exponent in the subcritical regime `k * p < n`. -/
theorem sobolevConjugate_pos {n k p : ℝ} (hn : 0 < n) (hp : 0 < p) (hkp : k * p < n) :
    0 < sobolevConjugate n k p :=
  div_pos (mul_pos hn hp) (sub_pos.mpr hkp)

/-- **Sobolev Conjugate Reciprocal Identity:** `1 / p^* = 1 / p - k / n`. -/
theorem sobolevConjugate_inv {n k p : ℝ} (hn : 0 < n) (hp : 0 < p) (hkp : k * p < n) :
    1 / sobolevConjugate n k p = 1 / p - k / n := by
  unfold sobolevConjugate
  have hden : n - k * p ≠ 0 := (sub_pos.mpr hkp).ne'
  field_simp [hn.ne', hp.ne', hden]

/-- **Strict Gain of Integrability:** `p < p^*` whenever `0 < k` and `k * p < n`. -/
theorem lt_sobolevConjugate {n k p : ℝ} (hk : 0 < k) (hp : 0 < p) (hkp : k * p < n) :
    p < sobolevConjugate n k p := by
  unfold sobolevConjugate
  rw [lt_div_iff₀ (sub_pos.mpr hkp)]
  nlinarith [mul_pos hk hp]

/-- **Transitivity of Iterated Sobolev Conjugates:**
Applying a `k₁`-derivative embedding followed by a `k₂`-derivative embedding produces the same
critical exponent as a single `(k₁ + k₂)`-derivative embedding:
`(p^*_{k₁})^*_{k₂} = p^*_{k₁+k₂}`. -/
theorem sobolevConjugate_iter {n k₁ k₂ p : ℝ} (hn : 0 < n) (hp : 0 < p)
    (hk1 : k₁ * p < n) (hk12 : (k₁ + k₂) * p < n) :
    sobolevConjugate n k₂ (sobolevConjugate n k₁ p) = sobolevConjugate n (k₁ + k₂) p := by
  have hp1_pos : 0 < sobolevConjugate n k₁ p := sobolevConjugate_pos hn hp hk1
  have hp1_inv : 1 / sobolevConjugate n k₁ p = 1 / p - k₁ / n :=
    sobolevConjugate_inv hn hp hk1
  have hk2p1 : k₂ * sobolevConjugate n k₁ p < n := by
    have hdiff : 0 < 1 / p - (k₁ + k₂) / n := by
      rw [← sobolevConjugate_inv hn hp hk12]
      exact div_pos zero_lt_one (sobolevConjugate_pos hn hp hk12)
    have h1 : k₂ / n < 1 / sobolevConjugate n k₁ p := by
      rw [hp1_inv]; linarith [show (k₁ + k₂) / n = k₁ / n + k₂ / n by ring]
    rw [div_lt_div_iff₀ hn hp1_pos] at h1
    linarith
  have h12_pos : 0 < sobolevConjugate n (k₁ + k₂) p := sobolevConjugate_pos hn hp hk12
  have hiter_pos : 0 < sobolevConjugate n k₂ (sobolevConjugate n k₁ p) :=
    sobolevConjugate_pos hn hp1_pos hk2p1
  have hinv_eq : 1 / sobolevConjugate n k₂ (sobolevConjugate n k₁ p) =
      1 / sobolevConjugate n (k₁ + k₂) p := by
    rw [sobolevConjugate_inv hn hp1_pos hk2p1, hp1_inv, sobolevConjugate_inv hn hp hk12]
    ring
  field_simp [hiter_pos.ne', h12_pos.ne'] at hinv_eq
  exact hinv_eq.symm

/-- **Dilation Scaling Identity for $L^q(\mathbb{R}^n)$ Norms.**
Under spatial dilation `u_λ(x) = u(λ • x)` on `ℝ^n` (`λ > 0`), the `L^q` norm scales by
`λ ^ (-n / q)`: `(∫ x, |u (λ • x)| ^ q) ^ (1 / q) = λ ^ (-n / q) * (∫ x, |u x| ^ q) ^ (1 / q)`. -/
theorem integral_dilation_rpow {n : ℕ} {q lam : ℝ} (hlam : 0 < lam)
    (u : (Fin n → ℝ) → ℝ) :
    (∫ x : Fin n → ℝ, |u (lam • x)| ^ q) ^ (1 / q) =
      lam ^ (-(n : ℝ) / q) * (∫ x : Fin n → ℝ, |u x| ^ q) ^ (1 / q) := by
  have hcomp := MeasureTheory.Measure.integral_comp_smul_of_nonneg
    (μ := (volume : Measure (Fin n → ℝ)))
    (f := fun x : Fin n → ℝ => |u x| ^ q) lam (hR := hlam.le)
  have hfin : Module.finrank ℝ (Fin n → ℝ) = n := by simp
  rw [hfin, smul_eq_mul] at hcomp
  rw [hcomp]
  have hbase : 0 ≤ (lam ^ n)⁻¹ := inv_nonneg.mpr (pow_nonneg hlam.le n)
  have hint_nn : 0 ≤ ∫ x : Fin n → ℝ, |u x| ^ q :=
    integral_nonneg fun _ => Real.rpow_nonneg (abs_nonneg _) q
  rw [Real.mul_rpow hbase hint_nn]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_neg (by positivity), ← Real.rpow_mul hlam.le]
  congr 1; ring

/-- **Dilation Scaling Necessity Theorem (Sobolev 1938).**
If a homogeneous Sobolev inequality `‖u_λ‖_{L^q} ≤ C ‖D^k u_λ‖_{L^p}` holds for all
dilations `λ > 0` on a single nonzero function with positive norms `A = ‖u‖_q > 0` and
`B = ‖D^k u‖_p > 0` (which scale as `λ^(-n/q) A` and `λ^(k - n/p) B`), then necessarily
`1 / q = 1 / p - k / n`. -/
theorem sobolev_scaling_necessity {n k p q A B C : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hscale : ∀ lam : ℝ, 0 < lam → lam ^ (-n / q) * A ≤ C * (lam ^ (k - n / p) * B)) :
    1 / q = 1 / p - k / n := by
  set α := k - n / p + n / q
  have hkey : ∀ lam : ℝ, 0 < lam → A / (C * B) ≤ lam ^ α := by
    intro lam hlam
    have h := hscale lam hlam
    have hCB : 0 < C * B := mul_pos hC hB
    have hpow : 0 < lam ^ (-n / q) := Real.rpow_pos_of_pos hlam _
    have hmul : A ≤ (C * B) * lam ^ α := by
      have hexp : lam ^ (k - n / p) = lam ^ (-n / q) * lam ^ α := by
        rw [← Real.rpow_add hlam]
        congr 1; dsimp [α]; ring
      rw [hexp] at h
      have h' : lam ^ (-n / q) * A ≤ lam ^ (-n / q) * ((C * B) * lam ^ α) := by linarith
      exact le_of_mul_le_mul_left h' hpow
    exact (div_le_iff₀ hCB).mpr (by linarith)
  have hc_pos : 0 < A / (C * B) := div_pos hA (mul_pos hC hB)
  have hα_zero : α = 0 := by
    by_contra hne
    set c := A / (C * B)
    set lam := (c / 2) ^ (1 / α)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (half_pos hc_pos) _
    have hval : lam ^ α = c / 2 := by
      dsimp [lam]
      rw [← Real.rpow_mul (half_pos hc_pos).le, one_div_mul_cancel hne, Real.rpow_one]
    have hcontra := hkey lam hlam_pos
    rw [hval] at hcontra
    linarith
  have hzero : k - n / p + n / q = 0 := hα_zero
  field_simp [hn.ne', hp.ne', hq.ne'] at hzero ⊢
  linarith

/-- **Dilation Scaling Necessity (Critical Exponent Form).**
Under the scaling hypothesis of `sobolev_scaling_necessity`, necessarily `k * p < n` and
`q = sobolevConjugate n k p`. -/
theorem sobolev_scaling_necessity_eq {n k p q A B C : ℝ}
    (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hscale : ∀ lam : ℝ, 0 < lam → lam ^ (-n / q) * A ≤ C * (lam ^ (k - n / p) * B)) :
    k * p < n ∧ q = sobolevConjugate n k p := by
  have hinv := sobolev_scaling_necessity hn hp hq hA hB hC hscale
  have hqinv : 0 < 1 / p - k / n := by
    rw [← hinv]; exact div_pos zero_lt_one hq
  have hkp : k * p < n := by
    have hdiff : (n - k * p) / (p * n) = 1 / p - k / n := by
      field_simp [hn.ne', hp.ne']
    rw [← hdiff] at hqinv
    have hnum : 0 < n - k * p := (div_pos_iff_of_pos_right (mul_pos hp hn)).mp hqinv
    linarith
  refine ⟨hkp, ?_⟩
  have hconj := sobolevConjugate_inv hn hp hkp
  rw [← hconj] at hinv
  have hpos := sobolevConjugate_pos hn hp hkp
  field_simp [hq.ne', hpos.ne'] at hinv
  exact hinv.symm

/-- The three regimes of the Sobolev embedding theorem for $W^{k, p}(\mathbb{R}^n)$:
- `subcritical`: `k * p < n` (Sobolev embedding into $L^{p^*}$),
- `borderline`: `k * p = n` (critical / Trudinger–Moser / BMO borderline),
- `supercritical`: `k * p > n` (Morrey embedding into continuous / Hölder spaces). -/
inductive SobolevRegime
  | subcritical
  | borderline
  | supercritical
  deriving DecidableEq, Repr

/-- Classification of `(n, k, p)` into the three Sobolev regimes. -/
noncomputable def sobolevRegime (n k p : ℝ) : SobolevRegime :=
  if k * p < n then .subcritical
  else if k * p = n then .borderline
  else .supercritical

/-- **Sobolev Regime Trichotomy:** exact equivalence between `sobolevRegime n k p`
and the three inequalities `k * p < n`, `k * p = n`, `n < k * p`. -/
theorem sobolev_regime_trichotomy (n k p : ℝ) :
    (sobolevRegime n k p = .subcritical ↔ k * p < n) ∧
    (sobolevRegime n k p = .borderline ↔ k * p = n) ∧
    (sobolevRegime n k p = .supercritical ↔ n < k * p) := by
  unfold sobolevRegime
  refine ⟨?_, ?_, ?_⟩
  · split_ifs with h1 h2 <;> simp [h1]
  · split_ifs with h1 h2
    · exact ⟨fun h => by contradiction, fun heq => by linarith⟩
    · simp [h2]
    · simp [h2]
  · split_ifs with h1 h2
    · exact ⟨fun h => by contradiction, fun hgt => by linarith⟩
    · exact ⟨fun h => by contradiction, fun hgt => by linarith⟩
    · have hgt : n < k * p := lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2)
      simp [hgt]

/-- **Morrey–Hölder Exponent in the Supercritical Regime:**
When `n < k * p` and `(k - 1) * p < n`, the supercritical Hölder exponent `α = k - n / p`
lies strictly in `(0, 1)`. -/
theorem sobolev_morrey_exponent_mem_Ioo {n k p : ℝ} (hp : 0 < p)
    (hsuper : n < k * p) (hfirst : (k - 1) * p < n) :
    k - n / p ∈ Ioo (0 : ℝ) 1 := by
  constructor
  · rw [sub_pos, div_lt_iff₀ hp]; linarith
  · rw [sub_lt_iff_lt_add, ← sub_lt_iff_lt_add', lt_div_iff₀ hp]; linarith

/-- **Dilation Scaling Necessity for Homogeneous Morrey–Hölder Embeddings:**
If `[u_λ]_{C^{0, α}} ≤ C ‖D^k u_λ‖_{L^p}` holds for all `λ > 0` with nonzero seminorms
`A > 0`, `B > 0` (scaling as `λ^α A` and `λ^(k - n/p) B`), then necessarily `α = k - n / p`. -/
theorem morrey_scaling_necessity {n k p α A B C : ℝ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hscale : ∀ lam : ℝ, 0 < lam → lam ^ α * A ≤ C * (lam ^ (k - n / p) * B)) :
    α = k - n / p := by
  set β := k - n / p - α
  have hkey : ∀ lam : ℝ, 0 < lam → A / (C * B) ≤ lam ^ β := by
    intro lam hlam
    have h := hscale lam hlam
    have hCB : 0 < C * B := mul_pos hC hB
    have hpow : 0 < lam ^ α := Real.rpow_pos_of_pos hlam _
    have hexp : lam ^ (k - n / p) = lam ^ α * lam ^ β := by
      rw [← Real.rpow_add hlam]; congr 1; dsimp [β]; ring
    rw [hexp] at h
    have h' : lam ^ α * A ≤ lam ^ α * ((C * B) * lam ^ β) := by linarith
    exact (div_le_iff₀ hCB).mpr (by linarith [le_of_mul_le_mul_left h' hpow])
  have hc_pos : 0 < A / (C * B) := div_pos hA (mul_pos hC hB)
  have hβ_zero : β = 0 := by
    by_contra hne
    set c := A / (C * B)
    set lam := (c / 2) ^ (1 / β)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (half_pos hc_pos) _
    have hval : lam ^ β = c / 2 := by
      dsimp [lam]
      rw [← Real.rpow_mul (half_pos hc_pos).le, one_div_mul_cancel hne, Real.rpow_one]
    have hcontra := hkey lam hlam_pos
    rw [hval] at hcontra
    linarith
  linarith

end Section4

/-! ### 5. 1D Hardy Inequality -/

section Section5

/-- Core integration-by-parts estimate for Hardy's inequality on `[ε, R]` (`0 < ε ≤ R`),
proved via `δ`-regularization `F_δ(x) = F(x) + δ` so `F_δ(x) > 0` everywhere on `[ε, R]`. -/
private lemma hardy_ibp_core {ε R p : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (hp : 1 < p)
    {F f : ℝ → ℝ}
    (hcont_F : ContinuousOn F (Icc ε R))
    (hderiv : ∀ x ∈ Ioo ε R, HasDerivAt F (f x) x)
    (hcont_f : ContinuousOn f (Icc ε R))
    (hF_nn : ∀ x ∈ Icc ε R, 0 ≤ F x)
    (hf_nn : ∀ x ∈ Icc ε R, 0 ≤ f x) :
    (p - 1) * (∫ x in ε..R, (F x / x) ^ p) ≤
      ε ^ (1 - p) * (F ε) ^ p +
      p * (∫ x in ε..R, (F x / x) ^ (p - 1) * f x) := by
  have hp0 : 0 < p := by linarith
  -- Step 1: For every `δ > 0`, apply FTC to `G_δ(x) = x^(1 - p) * (F x + δ)^p`.
  have hdelta : ∀ δ : ℝ, 0 < δ →
      (p - 1) * (∫ x in ε..R, ((F x + δ) / x) ^ p) ≤
        ε ^ (1 - p) * (F ε + δ) ^ p +
        p * (∫ x in ε..R, ((F x + δ) / x) ^ (p - 1) * f x) := by
    intro δ hδ
    have hpos_x : ∀ x ∈ Icc ε R, 0 < x := fun x hx => lt_of_lt_of_le hε hx.1
    have hpos_F : ∀ x ∈ Icc ε R, 0 < F x + δ := fun x hx => by linarith [hF_nn x hx]
    have hcont_G : ContinuousOn (fun t => t ^ (1 - p) * (F t + δ) ^ p) (Icc ε R) :=
      (continuousOn_id.rpow_const fun x hx => Or.inl (hpos_x x hx).ne').mul
        ((hcont_F.add continuousOn_const).rpow_const fun x hx => Or.inl (hpos_F x hx).ne')
    have hG_deriv : ∀ x ∈ Ioo ε R,
        HasDerivAt (fun t => t ^ (1 - p) * (F t + δ) ^ p)
          (-(p - 1) * ((F x + δ) / x) ^ p + p * (((F x + δ) / x) ^ (p - 1) * f x)) x := by
      intro x hx
      have hx' : x ∈ Icc ε R := Ioo_subset_Icc_self hx
      have hx0 : 0 < x := hpos_x x hx'
      have hFx0 : 0 < F x + δ := hpos_F x hx'
      have hd1 : HasDerivAt (fun t => t ^ (1 - p)) ((1 - p) * x ^ (1 - p - 1)) x := by
        simpa using (hasDerivAt_id x).rpow_const (p := 1 - p) (Or.inl hx0.ne')
      have hd2 : HasDerivAt (fun t => (F t + δ) ^ p) (p * (F x + δ) ^ (p - 1) * f x) x := by
        have hFadd : HasDerivAt (fun t => F t + δ) (f x) x := (hderiv x hx).add_const δ
        convert hFadd.rpow_const (p := p) (Or.inl hFx0.ne') using 1
        ring
      have hprod := hd1.mul hd2
      convert hprod using 1
      have hdiv1 : ((F x + δ) / x) ^ p = x ^ (1 - p - 1) * (F x + δ) ^ p := by
        rw [Real.div_rpow hFx0.le hx0.le, div_eq_mul_inv, mul_comm, ← Real.rpow_neg hx0.le]
        congr 2; ring
      have hdiv2 : ((F x + δ) / x) ^ (p - 1) = x ^ (1 - p) * (F x + δ) ^ (p - 1) := by
        rw [Real.div_rpow hFx0.le hx0.le, div_eq_mul_inv, mul_comm, ← Real.rpow_neg hx0.le]
        congr 2; ring
      rw [hdiv1, hdiv2]
      ring
    have hcont_div : ContinuousOn (fun x => (F x + δ) / x) (Icc ε R) :=
      (hcont_F.add continuousOn_const).div continuousOn_id fun x hx => (hpos_x x hx).ne'
    have hcont_t1 : ContinuousOn (fun x => ((F x + δ) / x) ^ p) (Icc ε R) :=
      hcont_div.rpow_const fun _ _ => Or.inr hp0.le
    have hcont_t2 : ContinuousOn (fun x => ((F x + δ) / x) ^ (p - 1) * f x) (Icc ε R) :=
      (hcont_div.rpow_const fun _ _ => Or.inr (by linarith)).mul hcont_f
    have hint1 : IntervalIntegrable (fun x => ((F x + δ) / x) ^ p) volume ε R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hεR]; exact hcont_t1.integrableOn_Icc
    have hint2 : IntervalIntegrable (fun x => ((F x + δ) / x) ^ (p - 1) * f x) volume ε R := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hεR]; exact hcont_t2.integrableOn_Icc
    have hint_rhs : IntervalIntegrable
        (fun x => -(p - 1) * ((F x + δ) / x) ^ p + p * (((F x + δ) / x) ^ (p - 1) * f x))
        volume ε R :=
      (hint1.const_mul _).add (hint2.const_mul _)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hεR hcont_G hG_deriv hint_rhs
    rw [intervalIntegral.integral_add (hint1.const_mul _) (hint2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
    have hR_nn : 0 ≤ R ^ (1 - p) * (F R + δ) ^ p :=
      mul_nonneg (Real.rpow_nonneg (lt_of_lt_of_le hε hεR).le _)
        (Real.rpow_nonneg (hpos_F R ⟨hεR, le_rfl⟩).le _)
    linarith
  -- Step 2: Pass `δ = 1 / (n + 1) → 0⁺` via dominated convergence on `Ioc ε R`.
  have hseq : ∀ n : ℕ, 0 < (1 : ℝ) / ((n : ℝ) + 1) := fun n => by positivity
  have hseq_lim : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1)) atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hF_bd : ∃ M : ℝ, ∀ x ∈ Icc ε R, F x ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hcont_F |>.imp fun M hM x hx =>
      (le_abs_self (F x)).trans (by simpa [Real.norm_eq_abs] using hM x hx)
  obtain ⟨MF, hMF⟩ := hF_bd
  have hf_bd : ∃ M : ℝ, ∀ x ∈ Icc ε R, f x ≤ M :=
    isCompact_Icc.exists_bound_of_continuousOn hcont_f |>.imp fun M hM x hx =>
      (le_abs_self (f x)).trans (by simpa [Real.norm_eq_abs] using hM x hx)
  obtain ⟨Mf, hMf⟩ := hf_bd
  have hMF_nn : 0 ≤ MF := le_trans (hF_nn ε ⟨le_rfl, hεR⟩) (hMF ε ⟨le_rfl, hεR⟩)
  have hMf_nn : 0 ≤ Mf := le_trans (hf_nn ε ⟨le_rfl, hεR⟩) (hMf ε ⟨le_rfl, hεR⟩)
  have hlim_lhs : Tendsto
      (fun n : ℕ => ∫ x in ε..R, ((F x + 1 / ((n : ℝ) + 1)) / x) ^ p) atTop
      (nhds (∫ x in ε..R, (F x / x) ^ p)) := by
    simp only [intervalIntegral.integral_of_le hεR]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => ((MF + 1) / ε) ^ p) ?_ (integrableOn_const (by simp)) ?_ ?_
    · intro n
      have hcont_n : ContinuousOn (fun x => ((F x + 1 / ((n : ℝ) + 1)) / x) ^ p) (Icc ε R) :=
        ((hcont_F.add continuousOn_const).div continuousOn_id
          fun x hx => (lt_of_lt_of_le hε hx.1).ne').rpow_const fun _ _ => Or.inr hp0.le
      exact (hcont_n.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
    · intro n
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      have hx' : x ∈ Icc ε R := Ioc_subset_Icc_self hx
      have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnn : 0 ≤ (F x + 1 / ((n : ℝ) + 1)) / x :=
        div_nonneg (by linarith [hF_nn x hx', hseq n]) (lt_of_lt_of_le hε hx'.1).le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
      refine Real.rpow_le_rpow hnn ?_ hp0.le
      exact div_le_div₀ (by linarith) (by linarith [hMF x hx']) hε hx'.1
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      have hdiv_lim :
          Tendsto (fun n : ℕ => (F x + 1 / ((n : ℝ) + 1)) / x) atTop (nhds (F x / x)) := by
        simpa [add_zero] using (tendsto_const_nhds.add hseq_lim).div_const x
      exact (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hdiv_lim
  have hlim_rhs : Tendsto
      (fun n : ℕ => ∫ x in ε..R, ((F x + 1 / ((n : ℝ) + 1)) / x) ^ (p - 1) * f x) atTop
      (nhds (∫ x in ε..R, (F x / x) ^ (p - 1) * f x)) := by
    simp only [intervalIntegral.integral_of_le hεR]
    refine MeasureTheory.tendsto_integral_of_dominated_convergence
      (fun _ => ((MF + 1) / ε) ^ (p - 1) * Mf) ?_ (integrableOn_const (by simp)) ?_ ?_
    · intro n
      have hcont_n : ContinuousOn
          (fun x => ((F x + 1 / ((n : ℝ) + 1)) / x) ^ (p - 1) * f x) (Icc ε R) :=
        (((hcont_F.add continuousOn_const).div continuousOn_id
          fun x hx => (lt_of_lt_of_le hε hx.1).ne').rpow_const
          fun _ _ => Or.inr (by linarith)).mul hcont_f
      exact (hcont_n.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self
    · intro n
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      have hx' : x ∈ Icc ε R := Ioc_subset_Icc_self hx
      have h1n : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have hnn : 0 ≤ (F x + 1 / ((n : ℝ) + 1)) / x :=
        div_nonneg (by linarith [hF_nn x hx', hseq n]) (lt_of_lt_of_le hε hx'.1).le
      rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (Real.rpow_nonneg hnn _) (hf_nn x hx'))]
      refine mul_le_mul ?_ (hMf x hx') (hf_nn x hx') (Real.rpow_nonneg (by positivity) _)
      refine Real.rpow_le_rpow hnn ?_ (by linarith)
      exact div_le_div₀ (by linarith) (by linarith [hMF x hx']) hε hx'.1
    · refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      have hdiv_lim :
          Tendsto (fun n : ℕ => (F x + 1 / ((n : ℝ) + 1)) / x) atTop (nhds (F x / x)) := by
        simpa [add_zero] using (tendsto_const_nhds.add hseq_lim).div_const x
      exact ((Real.continuous_rpow_const (by linarith : 0 ≤ p - 1)).continuousAt.tendsto.comp
        hdiv_lim).mul_const (f x)
  have hlim_bd : Tendsto (fun n : ℕ => ε ^ (1 - p) * (F ε + 1 / ((n : ℝ) + 1)) ^ p) atTop
      (nhds (ε ^ (1 - p) * (F ε) ^ p)) := by
    have hadd : Tendsto (fun n : ℕ => F ε + 1 / ((n : ℝ) + 1)) atTop (nhds (F ε)) := by
      simpa [add_zero] using tendsto_const_nhds.add hseq_lim
    exact tendsto_const_nhds.mul
      ((Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hadd)
  exact le_of_tendsto_of_tendsto (hlim_lhs.const_mul (p - 1))
    (hlim_bd.add (hlim_rhs.const_mul p))
    (Eventually.of_forall fun n => hdelta _ (hseq n))

/-- Hölder estimate for the right-hand side of `hardy_ibp_core`. -/
private lemma hardy_holder_step {ε R p : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (hp : 1 < p)
    {F f : ℝ → ℝ}
    (hcont_F : ContinuousOn F (Icc ε R))
    (hcont_f : ContinuousOn f (Icc ε R))
    (hF_nn : ∀ x ∈ Icc ε R, 0 ≤ F x)
    (hf_nn : ∀ x ∈ Icc ε R, 0 ≤ f x) :
    (∫ x in ε..R, (F x / x) ^ (p - 1) * f x) ≤
      (∫ x in ε..R, (F x / x) ^ p) ^ ((p - 1) / p) *
      (∫ x in ε..R, (f x) ^ p) ^ (1 / p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  have hqp : (p / (p - 1)).HolderConjugate p := (holderConjugate_of_one_lt hp).symm
  have hcont_g1 : ContinuousOn (fun x => (F x / x) ^ (p - 1)) (Icc ε R) :=
    (hcont_F.div continuousOn_id fun x hx => (lt_of_lt_of_le hε hx.1).ne').rpow_const
      fun _ _ => Or.inr hp1.le
  have hhold := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg hqp
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
      Real.rpow_nonneg (div_nonneg (hF_nn x (Ioc_subset_Icc_self hx))
        (lt_of_lt_of_le hε hx.1.le).le) _)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => hf_nn x (Ioc_subset_Icc_self hx))
    (memLp_of_continuousOn_Icc hcont_g1)
    (memLp_of_continuousOn_Icc hcont_f)
  simp only [intervalIntegral.integral_of_le hεR]
  have hcongr : ∫ x in Ioc ε R, ((F x / x) ^ (p - 1)) ^ (p / (p - 1)) =
      ∫ x in Ioc ε R, (F x / x) ^ p := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hnn : 0 ≤ F x / x :=
      div_nonneg (hF_nn x (Ioc_subset_Icc_self hx)) (lt_of_lt_of_le hε hx.1.le).le
    rw [← Real.rpow_mul hnn]
    congr 1
    field_simp [hp1.ne']
  have hexp : 1 / (p / (p - 1)) = (p - 1) / p := by field_simp [hp0.ne', hp1.ne']
  rw [hcongr, hexp] at hhold
  exact hhold

/-- Algebraic reduction from `(p - 1) * I ≤ p * I ^ ((p - 1) / p) * J ^ (1 / p)` to
`I ≤ (p / (p - 1)) ^ p * J`. -/
private lemma hardy_algebraic_step {p I J : ℝ} (hp : 1 < p) (hI : 0 ≤ I) (hJ : 0 ≤ J)
    (h : (p - 1) * I ≤ p * (I ^ ((p - 1) / p) * J ^ (1 / p))) :
    I ≤ (p / (p - 1)) ^ p * J := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases eq_or_lt_of_le hI with rfl | hI_pos
  · exact mul_nonneg (Real.rpow_nonneg (div_nonneg hp0.le hp1.le) p) hJ
  · have hIpow : 0 < I ^ ((p - 1) / p) := Real.rpow_pos_of_pos hI_pos _
    have h1 : I ^ (1 / p) ≤ (p / (p - 1)) * J ^ (1 / p) := by
      have hsplit : I = I ^ ((p - 1) / p) * I ^ (1 / p) := by
        rw [← Real.rpow_add hI_pos]
        have hexp : (p - 1) / p + 1 / p = 1 := by field_simp [hp0.ne']; ring
        rw [hexp, Real.rpow_one]
      have hmul : (p - 1) * I ^ ((p - 1) / p) * I ^ (1 / p) ≤
          (p - 1) * I ^ ((p - 1) / p) * ((p / (p - 1)) * J ^ (1 / p)) := by
        calc (p - 1) * I ^ ((p - 1) / p) * I ^ (1 / p)
            = (p - 1) * (I ^ ((p - 1) / p) * I ^ (1 / p)) := by ring
          _ = (p - 1) * I := by rw [← hsplit]
          _ ≤ p * (I ^ ((p - 1) / p) * J ^ (1 / p)) := h
          _ = (p - 1) * I ^ ((p - 1) / p) * ((p / (p - 1)) * J ^ (1 / p)) := by
              field_simp [hp1.ne']
      exact le_of_mul_le_mul_left hmul (mul_pos hp1 hIpow)
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hI _) h1 hp0.le
    rw [← Real.rpow_mul hI, Real.mul_rpow (div_nonneg hp0.le hp1.le) (Real.rpow_nonneg hJ _),
        ← Real.rpow_mul hJ] at hpow
    have hpp : 1 / p * p = 1 := by field_simp [hp0.ne']
    rw [hpp, Real.rpow_one, Real.rpow_one] at hpow
    exact hpow

/-- **1D Hardy Inequality on a Subinterval `[ε, R]` (`0 < ε ≤ R`, starting average at `ε`).**
For `1 < p` and continuous nonnegative `f` on `[ε, R]`:
`∫ x in ε..R, ((∫ t in ε..x, f t) / x) ^ p ≤ (p / (p - 1)) ^ p * ∫ x in ε..R, (f x) ^ p`. -/
theorem hardy_inequality_1d_sub {ε R p : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) (hp : 1 < p)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc ε R)) (hf_nn : ∀ t ∈ Icc ε R, 0 ≤ f t) :
    (∫ x in ε..R, ((∫ t in ε..x, f t) / x) ^ p) ≤
      (p / (p - 1)) ^ p * (∫ x in ε..R, (f x) ^ p) := by
  have hp0 : 0 < p := by linarith
  set F : ℝ → ℝ := fun x => ∫ t in ε..x, f t
  have hint_f : IntegrableOn f (uIcc ε R) volume := by
    rw [uIcc_of_le hεR]; exact hcont.integrableOn_Icc
  have hcont_F : ContinuousOn F (Icc ε R) := by
    simpa [uIcc_of_le hεR] using
      intervalIntegral.continuousOn_primitive_interval (a := ε) (b := R) hint_f
  have hF_deriv : ∀ x ∈ Ioo ε R, HasDerivAt F (f x) x := by
    intro x hx
    have hint_x : IntervalIntegrable f volume ε x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1.le]
      exact (hcont.mono (Icc_subset_Icc le_rfl hx.2.le)).integrableOn_Icc
    have hmeas : StronglyMeasurableAtFilter f (nhds x) volume :=
      (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
    have hca : ContinuousAt f x := hcont.continuousAt (Icc_mem_nhds hx.1 hx.2)
    exact intervalIntegral.integral_hasDerivAt_right hint_x hmeas hca
  have hF_nn : ∀ x ∈ Icc ε R, 0 ≤ F x := fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun t ht => hf_nn t ⟨ht.1, le_trans ht.2 hx.2⟩
  have hibp := hardy_ibp_core hε hεR hp hcont_F hF_deriv hcont hF_nn hf_nn
  have hhold := hardy_holder_step hε hεR hp hcont_F hcont hF_nn hf_nn
  have hFε : F ε = 0 := intervalIntegral.integral_same
  rw [hFε, Real.zero_rpow hp0.ne', mul_zero, zero_add] at hibp
  have hcomb : (p - 1) * (∫ x in ε..R, (F x / x) ^ p) ≤
      p * ((∫ x in ε..R, (F x / x) ^ p) ^ ((p - 1) / p) *
        (∫ x in ε..R, (f x) ^ p) ^ (1 / p)) :=
    hibp.trans (mul_le_mul_of_nonneg_left hhold hp0.le)
  have hI : 0 ≤ ∫ x in ε..R, (F x / x) ^ p :=
    intervalIntegral.integral_nonneg hεR fun x hx =>
      Real.rpow_nonneg (div_nonneg (hF_nn x hx) (lt_of_lt_of_le hε hx.1).le) p
  have hJ : 0 ≤ ∫ x in ε..R, (f x) ^ p :=
    intervalIntegral.integral_nonneg hεR fun x hx => Real.rpow_nonneg (hf_nn x hx) p
  exact hardy_algebraic_step hp hI hJ hcomb

/-- **1D Hardy Inequality on a Bounded Interval `[0, R]`.**
For `1 < p`, `0 ≤ R`, and continuous nonnegative `f` on `[0, R]`:
`∫ x in 0..R, ((∫ t in 0..x, f t) / x) ^ p ≤ (p / (p - 1)) ^ p * ∫ x in 0..R, (f x) ^ p`. -/
theorem hardy_inequality_1d_Icc {R p : ℝ} (hR : 0 ≤ R) (hp : 1 < p)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Icc 0 R)) (hf_nn : ∀ t ∈ Icc 0 R, 0 ≤ f t) :
    (∫ x in (0 : ℝ)..R, ((∫ t in (0 : ℝ)..x, f t) / x) ^ p) ≤
      (p / (p - 1)) ^ p * (∫ x in (0 : ℝ)..R, (f x) ^ p) := by
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  rcases eq_or_lt_of_le hR with rfl | hR_pos
  · simp
  set F : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, f t
  have hint_f : IntegrableOn f (uIcc 0 R) volume := by
    rw [uIcc_of_le hR]; exact hcont.integrableOn_Icc
  have hcont_F : ContinuousOn F (Icc 0 R) := by
    simpa [uIcc_of_le hR] using
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := R) hint_f
  have hF_nn : ∀ x ∈ Icc 0 R, 0 ≤ F x := fun x hx =>
    intervalIntegral.integral_nonneg hx.1 fun t ht => hf_nn t ⟨ht.1, le_trans ht.2 hx.2⟩
  -- Bound `f ≤ M` on `[0, R]` so `0 ≤ F x / x ≤ M` on `(0, R]`.
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  have hf_le : ∀ t ∈ Icc 0 R, f t ≤ M := fun t ht =>
    (le_abs_self (f t)).trans (by simpa [Real.norm_eq_abs] using hM t ht)
  have hM_nn : 0 ≤ M := le_trans (hf_nn 0 ⟨le_rfl, hR⟩) (hf_le 0 ⟨le_rfl, hR⟩)
  have hF_le : ∀ x ∈ Icc 0 R, F x ≤ M * x := by
    intro x hx
    have hint_x : IntervalIntegrable f volume 0 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
      exact (hcont.mono (Icc_subset_Icc le_rfl hx.2)).integrableOn_Icc
    have hmono := intervalIntegral.integral_mono_on hx.1 hint_x intervalIntegrable_const
      fun t ht => hf_le t ⟨ht.1, le_trans ht.2 hx.2⟩
    simpa [F, intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
  -- Integrability of `g x = (F x / x) ^ p` on `Ioc 0 R` (and hence `IntervalIntegrable` on `0..R`).
  set g : ℝ → ℝ := fun x => (F x / x) ^ p
  have hg_cont_Ioc : ContinuousOn g (Ioc 0 R) :=
    ((hcont_F.mono Ioc_subset_Icc_self).div continuousOn_id fun x hx => hx.1.ne').rpow_const
      fun _ _ => Or.inr hp0.le
  have hg_int_Ioc : IntegrableOn g (Ioc 0 R) volume := by
    refine Integrable.mono' (integrableOn_const (C := M ^ p) (by simp))
      (hg_cont_Ioc.aestronglyMeasurable measurableSet_Ioc) ?_
    refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
    have hnn : 0 ≤ F x / x := div_nonneg (hF_nn x (Ioc_subset_Icc_self hx)) hx.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
    refine Real.rpow_le_rpow hnn ?_ hp0.le
    rw [div_le_iff₀ hx.1]
    exact hF_le x (Ioc_subset_Icc_self hx)
  have hg_int : IntervalIntegrable g volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hg_int_Ioc
  have hf_rpow_int : IntegrableOn (fun x => (f x) ^ p) (Ioc 0 R) volume :=
    ((hcont.rpow_const fun _ _ => Or.inr hp0.le).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  set I := ∫ x in (0 : ℝ)..R, g x
  set J := ∫ x in (0 : ℝ)..R, (f x) ^ p
  have hI_nn : 0 ≤ I :=
    intervalIntegral.integral_nonneg hR fun x hx => by
      by_cases hx0 : x = 0
      · simp [g, hx0, Real.zero_rpow hp0.ne']
      · exact Real.rpow_nonneg (div_nonneg (hF_nn x hx) (lt_of_le_of_ne hx.1 (Ne.symm hx0)).le) p
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg hR fun x hx => Real.rpow_nonneg (hf_nn x hx) p
  -- For every `ε ∈ (0, R]`, apply `hardy_ibp_core` + `hardy_holder_step`.
  have heps : ∀ ε : ℝ, 0 < ε → ε ≤ R →
      (p - 1) * (∫ x in ε..R, g x) ≤
        M ^ p * ε + p * (I ^ ((p - 1) / p) * J ^ (1 / p)) := by
    intro ε hε hεR
    have hsub : Icc ε R ⊆ Icc 0 R := Icc_subset_Icc hε.le le_rfl
    have hF_deriv : ∀ x ∈ Ioo ε R, HasDerivAt F (f x) x := by
      intro x hx
      have hx0 : 0 < x := lt_trans hε hx.1
      have hint_x : IntervalIntegrable f volume 0 x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx0.le]
        exact (hcont.mono (Icc_subset_Icc le_rfl hx.2.le)).integrableOn_Icc
      have hmeas : StronglyMeasurableAtFilter f (nhds x) volume :=
        (hcont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x ⟨hx0, hx.2⟩
      have hca : ContinuousAt f x := hcont.continuousAt (Icc_mem_nhds hx0 hx.2)
      exact intervalIntegral.integral_hasDerivAt_right hint_x hmeas hca
    have hibp := hardy_ibp_core hε hεR hp (hcont_F.mono hsub) hF_deriv (hcont.mono hsub)
      (fun x hx => hF_nn x (hsub hx)) (fun x hx => hf_nn x (hsub hx))
    have hhold := hardy_holder_step hε hεR hp (hcont_F.mono hsub) (hcont.mono hsub)
      (fun x hx => hF_nn x (hsub hx)) (fun x hx => hf_nn x (hsub hx))
    have hbd_eps : ε ^ (1 - p) * (F ε) ^ p ≤ M ^ p * ε := by
      have h1 : (F ε) ^ p ≤ (M * ε) ^ p :=
        Real.rpow_le_rpow (hF_nn ε ⟨hε.le, hεR⟩) (hF_le ε ⟨hε.le, hεR⟩) hp0.le
      calc ε ^ (1 - p) * (F ε) ^ p
          ≤ ε ^ (1 - p) * (M * ε) ^ p :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hε.le _)
        _ = ε ^ (1 - p) * (M ^ p * ε ^ p) := by rw [Real.mul_rpow hM_nn hε.le]
        _ = M ^ p * (ε ^ (1 - p) * ε ^ p) := by ring
        _ = M ^ p * ε := by rw [← Real.rpow_add hε]; ring_nf; rw [Real.rpow_one]
    have hI_le : (∫ x in ε..R, g x) ≤ I := by
      dsimp only [I]
      rw [intervalIntegral.integral_of_le hεR, intervalIntegral.integral_of_le hR]
      refine setIntegral_mono_set hg_int_Ioc ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          Real.rpow_nonneg (div_nonneg (hF_nn x (Ioc_subset_Icc_self hx)) hx.1.le) p
      · exact Eventually.of_forall fun x hx => ⟨lt_trans hε hx.1, hx.2⟩
    have hJ_le : (∫ x in ε..R, (f x) ^ p) ≤ J := by
      dsimp only [J]
      rw [intervalIntegral.integral_of_le hεR, intervalIntegral.integral_of_le hR]
      refine setIntegral_mono_set hf_rpow_int ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          Real.rpow_nonneg (hf_nn x (Ioc_subset_Icc_self hx)) p
      · exact Eventually.of_forall fun x hx => ⟨lt_trans hε hx.1, hx.2⟩
    have hIeps_nn : 0 ≤ ∫ x in ε..R, g x :=
      intervalIntegral.integral_nonneg hεR fun x hx =>
        Real.rpow_nonneg (div_nonneg (hF_nn x (hsub hx)) (lt_of_lt_of_le hε hx.1).le) p
    have hJeps_nn : 0 ≤ ∫ x in ε..R, (f x) ^ p :=
      intervalIntegral.integral_nonneg hεR fun x hx => Real.rpow_nonneg (hf_nn x (hsub hx)) p
    have hhold_IJ : (∫ x in ε..R, (F x / x) ^ (p - 1) * f x) ≤
        I ^ ((p - 1) / p) * J ^ (1 / p) := by
      refine hhold.trans ?_
      exact mul_le_mul
        (Real.rpow_le_rpow hIeps_nn hI_le (div_nonneg hp1.le hp0.le))
        (Real.rpow_le_rpow hJeps_nn hJ_le (div_nonneg zero_le_one hp0.le))
        (Real.rpow_nonneg hJeps_nn _)
        (Real.rpow_nonneg hI_nn _)
    calc (p - 1) * (∫ x in ε..R, g x)
        ≤ ε ^ (1 - p) * (F ε) ^ p + p * (∫ x in ε..R, (F x / x) ^ (p - 1) * f x) := hibp
      _ ≤ M ^ p * ε + p * (I ^ ((p - 1) / p) * J ^ (1 / p)) :=
          add_le_add hbd_eps (mul_le_mul_of_nonneg_left hhold_IJ hp0.le)
  -- Pass `ε_n = R / (n + 1) → 0⁺`.
  set seq : ℕ → ℝ := fun n => R / ((n : ℝ) + 1)
  have hseq_pos : ∀ n : ℕ, 0 < seq n := fun n => div_pos hR_pos (by positivity)
  have hseq_le : ∀ n : ℕ, seq n ≤ R := fun n =>
    div_le_self hR (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hseq_lim : Tendsto seq atTop (nhds 0) := by
    have h := tendsto_one_div_add_atTop_nhds_zero_nat.const_mul R
    simpa [seq, div_eq_mul_inv] using h
  have hg_int_uIcc : IntegrableOn g (uIcc 0 R) volume := by
    rw [uIcc_of_le hR]
    exact (integrableOn_Icc_iff_integrableOn_Ioc).mpr hg_int_Ioc
  have hprim_cont : ContinuousOn (fun t => ∫ x in (0 : ℝ)..t, g x) (Icc 0 R) := by
    simpa [uIcc_of_le hR] using
      intervalIntegral.continuousOn_primitive_interval (a := 0) (b := R) hg_int_uIcc
  have hlim_int : Tendsto (fun n : ℕ => ∫ x in seq n..R, g x) atTop (nhds I) := by
    have hsplit : ∀ n : ℕ, (∫ x in seq n..R, g x) = I - ∫ x in (0 : ℝ)..seq n, g x := by
      intro n
      have h1 : IntervalIntegrable g volume 0 (seq n) :=
        hg_int.mono_set (by rw [uIcc_of_le (hseq_pos n).le, uIcc_of_le hR]
                            exact Icc_subset_Icc le_rfl (hseq_le n))
      have h2 : IntervalIntegrable g volume (seq n) R :=
        hg_int.mono_set (by rw [uIcc_of_le (hseq_le n), uIcc_of_le hR]
                            exact Icc_subset_Icc (hseq_pos n).le le_rfl)
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      linarith
    have hlim0 : Tendsto (fun n : ℕ => ∫ x in (0 : ℝ)..seq n, g x) atTop (nhds 0) := by
      have hmem : ∀ n : ℕ, seq n ∈ Icc 0 R := fun n => ⟨(hseq_pos n).le, hseq_le n⟩
      have hwithin : Tendsto seq atTop (nhdsWithin 0 (Icc 0 R)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
          (Eventually.of_forall hmem)
      have hcomp := (hprim_cont 0 ⟨le_rfl, hR⟩).tendsto.comp hwithin
      rw [intervalIntegral.integral_same] at hcomp
      exact hcomp.congr fun _ => rfl
    have hsub := (tendsto_const_nhds (x := I)).sub hlim0
    rw [sub_zero] at hsub
    exact hsub.congr fun n => (hsplit n).symm
  have hlim_rhs : Tendsto
      (fun n : ℕ => M ^ p * seq n + p * (I ^ ((p - 1) / p) * J ^ (1 / p))) atTop
      (nhds (p * (I ^ ((p - 1) / p) * J ^ (1 / p)))) := by
    simpa [mul_zero, zero_add] using (hseq_lim.const_mul (M ^ p)).add tendsto_const_nhds
  have hfinal : (p - 1) * I ≤ p * (I ^ ((p - 1) / p) * J ^ (1 / p)) :=
    le_of_tendsto_of_tendsto (hlim_int.const_mul (p - 1)) hlim_rhs
      (Eventually.of_forall fun n => heps (seq n) (hseq_pos n) (hseq_le n))
  exact hardy_algebraic_step hp hI_nn hJ_nn hfinal

/-- **1D Hardy Inequality on the Half-Line `(0, ∞)` (Sobolev–Hardy integral estimate).**
For `1 < p` and continuous nonnegative `f` on `[0, ∞)` with `f ∈ L^p(0, ∞)`, letting
`F(x) = ∫ t in 0..x, f t`, the Hardy average `F(x) / x` belongs to `L^p(0, ∞)` and satisfies
`∫ x in Ioi 0, (F x / x) ^ p ≤ (p / (p - 1)) ^ p * ∫ x in Ioi 0, (f x) ^ p`. -/
theorem hardy_inequality_1d {p : ℝ} (hp : 1 < p)
    {f : ℝ → ℝ} (hcont : ContinuousOn f (Ici 0)) (hf_nn : ∀ t ∈ Ici 0, 0 ≤ f t)
    (hint : IntegrableOn (fun x => (f x) ^ p) (Ioi 0) volume) :
    IntegrableOn (fun x => ((∫ t in (0 : ℝ)..x, f t) / x) ^ p) (Ioi 0) volume ∧
      (∫ x in Ioi (0 : ℝ), ((∫ t in (0 : ℝ)..x, f t) / x) ^ p) ≤
        (p / (p - 1)) ^ p * (∫ x in Ioi (0 : ℝ), (f x) ^ p) := by
  have hp0 : 0 < p := by linarith
  set g : ℝ → ℝ := fun x => ((∫ t in (0 : ℝ)..x, f t) / x) ^ p
  set C := (p / (p - 1)) ^ p * (∫ x in Ioi (0 : ℝ), (f x) ^ p)
  have hbound : ∀ R : ℝ, 0 ≤ R →
      IntervalIntegrable g volume 0 R ∧ (∫ x in (0 : ℝ)..R, ‖g x‖) ≤ C := by
    intro R hR
    have hsub : Icc 0 R ⊆ Ici 0 := fun t ht => ht.1
    have hcont_R : ContinuousOn f (Icc 0 R) := hcont.mono hsub
    have hf_nn_R : ∀ t ∈ Icc 0 R, 0 ≤ f t := fun t ht => hf_nn t (hsub ht)
    have hint_fR : IntegrableOn f (uIcc 0 R) volume := by
      rw [uIcc_of_le hR]; exact hcont_R.integrableOn_Icc
    have hcont_F : ContinuousOn (fun x => ∫ t in (0 : ℝ)..x, f t) (Icc 0 R) := by
      simpa [uIcc_of_le hR] using
        intervalIntegral.continuousOn_primitive_interval (a := 0) (b := R) hint_fR
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont_R
    have hf_le : ∀ t ∈ Icc 0 R, f t ≤ M := fun t ht =>
      (le_abs_self (f t)).trans (by simpa [Real.norm_eq_abs] using hM t ht)
    have hM_nn : 0 ≤ M := le_trans (hf_nn_R 0 ⟨le_rfl, hR⟩) (hf_le 0 ⟨le_rfl, hR⟩)
    have hF_nn : ∀ x ∈ Icc 0 R, 0 ≤ ∫ t in (0 : ℝ)..x, f t := fun x hx =>
      intervalIntegral.integral_nonneg hx.1 fun t ht => hf_nn_R t ⟨ht.1, le_trans ht.2 hx.2⟩
    have hF_le : ∀ x ∈ Icc 0 R, (∫ t in (0 : ℝ)..x, f t) ≤ M * x := by
      intro x hx
      have hint_x : IntervalIntegrable f volume 0 x := by
        rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx.1]
        exact (hcont_R.mono (Icc_subset_Icc le_rfl hx.2)).integrableOn_Icc
      have hmono := intervalIntegral.integral_mono_on hx.1 hint_x intervalIntegrable_const
        fun t ht => hf_le t ⟨ht.1, le_trans ht.2 hx.2⟩
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hmono
    have hg_cont : ContinuousOn g (Ioc 0 R) :=
      ((hcont_F.mono Ioc_subset_Icc_self).div continuousOn_id fun x hx => hx.1.ne').rpow_const
        fun _ _ => Or.inr hp0.le
    have hg_int_Ioc : IntegrableOn g (Ioc 0 R) volume := by
      refine Integrable.mono' (integrableOn_const (C := M ^ p) (by simp))
        (hg_cont.aestronglyMeasurable measurableSet_Ioc) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioc fun x hx => ?_
      have hnn : 0 ≤ (∫ t in (0 : ℝ)..x, f t) / x :=
        div_nonneg (hF_nn x (Ioc_subset_Icc_self hx)) hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
      refine Real.rpow_le_rpow hnn ?_ hp0.le
      rw [div_le_iff₀ hx.1]
      exact hF_le x (Ioc_subset_Icc_self hx)
    have hg_int : IntervalIntegrable g volume 0 R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr hg_int_Ioc
    refine ⟨hg_int, ?_⟩
    have hnorm_eq : (∫ x in (0 : ℝ)..R, ‖g x‖) = ∫ x in (0 : ℝ)..R, g x := by
      rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
      refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
      have hnn : 0 ≤ (∫ t in (0 : ℝ)..x, f t) / x :=
        div_nonneg (hF_nn x (Ioc_subset_Icc_self hx)) hx.1.le
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
    rw [hnorm_eq]
    have hIcc := hardy_inequality_1d_Icc hR hp hcont_R hf_nn_R
    have hJ_le : (∫ x in (0 : ℝ)..R, (f x) ^ p) ≤ ∫ x in Ioi (0 : ℝ), (f x) ^ p := by
      rw [intervalIntegral.integral_of_le hR]
      refine setIntegral_mono_set hint ?_ ?_
      · exact ae_restrict_of_forall_mem measurableSet_Ioi fun x hx =>
          Real.rpow_nonneg (hf_nn x hx.le) p
      · exact Eventually.of_forall fun x hx => hx.1
    exact hIcc.trans (mul_le_mul_of_nonneg_left hJ_le
      (Real.rpow_nonneg (div_nonneg hp0.le (by linarith)) p))
  have hg_int_Ioi : IntegrableOn g (Ioi 0) volume := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded C 0
      (fun x => ?_) tendsto_id ?_
    · dsimp only [id]
      by_cases hx : 0 ≤ x
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp (hbound x hx).1
      · rw [Ioc_eq_empty_of_le (le_of_not_ge hx)]
        exact integrableOn_empty
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
      exact (hbound R hR).2
  refine ⟨hg_int_Ioi, ?_⟩
  have htend := intervalIntegral_tendsto_integral_Ioi (0 : ℝ) hg_int_Ioi tendsto_id
  refine le_of_tendsto htend ?_
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with R hR
  dsimp only [id]
  have hnorm_eq : (∫ x in (0 : ℝ)..R, g x) = ∫ x in (0 : ℝ)..R, ‖g x‖ := by
    rw [intervalIntegral.integral_of_le hR, intervalIntegral.integral_of_le hR]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    have hnn : 0 ≤ (∫ t in (0 : ℝ)..x, f t) / x :=
      div_nonneg (intervalIntegral.integral_nonneg hx.1.le fun t ht => hf_nn t ht.1) hx.1.le
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnn p)]
  rw [hnorm_eq]
  exact (hbound R hR).2

end Section5

end SovietLean.Sobolev1938
