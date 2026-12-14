module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.LevyConvergence
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Lyapunov (1901), *A new form of the theorem on the limit of probability*

Entry: `entries/probability/1901-lyapunov-limite-de-probabilite/`.

A. M. Lyapunov (signed "A. Liapounoff"), *Nouvelle forme du théorème sur la limite de probabilité*,
Mémoires de l'Académie Impériale des Sciences de St.-Pétersbourg, VIIIe série, Classe
physico-mathématique, vol. 12, no. 5 (1901), pp. 1–24 (read 25 April 1901).

## The paper

Let $x_1, x_2, \dots$ be independent real random variables with expectations
$\alpha_i = \mathbb{E}[x_i]$, variances $a_i = \mathbb{E}[(x_i - \alpha_i)^2]$, and
$(2+\delta)$-th central absolute moments $d_i = \mathbb{E}[|x_i - \alpha_i|^{2+\delta}]$
for some $\delta > 0$. Write $A_n = a_1 + \cdots + a_n$ and $D_n = d_1 + \cdots + d_n$.

* **§1 (pp. 1–3):** Lyapunov proves his moment inequality (Lemma): for positive $x', x'', \dots$,
  positive weights $f(x)$, and $l > m > n \ge 0$,
  $$\left(\sum f(x) x^m\right)^{l-n} \le \left(\sum f(x) x^n\right)^{l-m}
    \left(\sum f(x) x^l\right)^{m-n},$$
  with the probability-weight special case $(\sum f(x) x^m)^l \le (\sum f(x) x^l)^m$ when
  $\sum f(x) = 1$ and $0 < m < l$.
* **§2 (pp. 3–5):** Main theorem (Lyapunov's Central Limit Theorem): whenever there exists
  $\delta > 0$ such that
  $$\frac{(d_1 + d_2 + \cdots + d_n)^2}{(a_1 + a_2 + \cdots + a_n)^{2+\delta}} \to 0
    \qquad (n \to \infty),$$
  the probability of the inequalities
  $$z_1 < \frac{x_1 - \alpha_1 + \cdots + x_n - \alpha_n}{\sqrt{2(a_1 + \cdots + a_n)}} < z_2$$
  converges to $\frac{1}{\sqrt{\pi}} \int_{z_1}^{z_2} e^{-z^2}\,dz$, uniformly for all
  $z_1 < z_2$. Lyapunov also shows $d_i \le 2^{2+\delta} d'_i$ (where
  $d'_i = \mathbb{E}[|x_i|^{2+\delta}]$), so the uncentered condition implies the centered one.
* **§3 (p. 5):** Monotonicity of Lyapunov's condition in $\delta$: for $0 < \beta < \delta$ and
  $b_i = \mathbb{E}[|x_i - \alpha_i|^{2+\beta}]$,
  $$(b_1 + \cdots + b_n)^\delta \le (a_1 + \cdots + a_n)^{\delta - \beta}
    (d_1 + \cdots + d_n)^\beta,$$
  hence $((b_1 + \cdots + b_n)^2 / (a_1 + \cdots + a_n)^{2+\beta})^{1/\beta}
  \le ((d_1 + \cdots + d_n)^2 / (a_1 + \cdots + a_n)^{2+\delta})^{1/\delta}$.
  Thus one may restrict to $0 < \delta \le 1$.
* **§§4–9 (pp. 6–20):** Characteristic-function proof with explicit error bounds. In §6 (p. 11),
  Lyapunov establishes Eqs. (5)–(6): for $0 < \delta \le 1$ and $z \in \mathbb{R}$,
  $\cos z \le 1 - \frac{1}{2} z^2 + 2^{-\delta} |z|^{2+\delta}$ and
  $|\sin z - z| \le \frac{1}{2} |z|^{2+\delta}$, and uses the lemma in the form
  $a_i^{2+\delta} \le d_i^2$ (p. 12). In §9 (p. 19), he proves $A_n^{2+\delta} \le D_n^2 n^\delta$.
* **§10 (pp. 20–21):** Application to i.i.d. variables with finite $(2+\delta)$-th moment.
* **§11 (pp. 21–23):** Application to Chebyshev–Markov's case of uniformly bounded moments of all
  orders, with the weakened growth condition $n^\beta / A_n \to 0$ for some $\beta > 0$
  (taking $\delta = 2(1-\beta)/\beta$).
* **§12 (pp. 23–24):** Application to Poisson trials ($x_i \in \{0, 1\}$ with probabilities $p_i$):
  divergence of $\sum p_i (1 - p_i)$ alone suffices for the uniform CLT.

## How the formal statements match the source

* **Indexing and probability.** Variables are indexed from `0` (`X : ℕ → Ω → ℝ`) on a probability
  space `(Ω, μ)` with `[IsProbabilityMeasure μ]`. Expectations are Bochner integrals against `μ`,
  and probabilities are `μ.real`.
* **Strict vs. non-strict inequalities.** Following 19th-century convention, Lyapunov writes `<`
  in the moment inequality (§1), Eqs. (5)–(6) (§6), $d_i < 2^{2+\delta} d'_i$ (§2), and
  $A^{2+\delta} < D^2 n^\delta$ (§9), where equality holds in degenerate cases (e.g. constant
  variables or $z = 0$). All inequalities are proved in their sharp non-strict (`≤`) form.
* **Integrability and positivity.** We explicitly assume integrability of
  `|X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)` (or `|X i ω| ^ (2 + δ)`) and `AEMeasurable (X i) μ`,
  together with `∀ᶠ n in atTop, 0 < sumVar μ X n` so that the denominator `√(2 * A_n)` is positive.
* **Proof of the CLT.** We follow Lyapunov's characteristic-function strategy: reducing to
  $0 < \delta \le 1$ via §3, bounding each factor's characteristic function via Eqs. (5)–(6),
  and comparing the product to the Gaussian characteristic function $e^{-t^2/4}$. Instead of
  Lyapunov's quantitative Fourier-inversion / Gaussian-smoothing estimate (§§4–8, which cites
  his 1900 *Bulletin* memoir), we pass from pointwise convergence of characteristic functions to
  weak convergence via Mathlib's Lévy continuity theorem
  (`ProbabilityMeasure.tendsto_of_tendsto_charFun`, by Thomas Zhu, Etienne Marion, and
  Rémy Degenne), obtain pointwise interval convergence via Mathlib's Portmanteau theorem, and
  deduce uniform convergence over all $z_1 < z_2$ via Lipschitz continuity of the Gaussian
  distribution function.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology Real ENNReal NNReal Complex

namespace SovietLean.Lyapunov1901

/-! ## §1: Lyapunov's moment inequality (pp. 2–3) -/

/-- **§1, Lemma (p. 2), finite-sum form (Lyapunov's moment inequality).**
For nonnegative weights `f i ≥ 0`, nonnegative values `x i ≥ 0`, and real exponents `0 ≤ n < m < l`,
`(∑ f i * x i ^ m) ^ (l - n) ≤ (∑ f i * x i ^ n) ^ (l - m) * (∑ f i * x i ^ l) ^ (m - n)`. -/
theorem lyapunov_moment_ineq_finset {ι : Type*} (s : Finset ι) (f x : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hx : ∀ i ∈ s, 0 ≤ x i) {l m n : ℝ}
    (hn : 0 ≤ n) (hnm : n < m) (hml : m < l) :
    (∑ i ∈ s, f i * x i ^ m) ^ (l - n) ≤
      (∑ i ∈ s, f i * x i ^ n) ^ (l - m) * (∑ i ∈ s, f i * x i ^ l) ^ (m - n) := by
  have hln : 0 < l - n := by linarith
  have hlm : 0 < l - m := by linarith
  have hmn : 0 < m - n := by linarith
  set p : ℝ := (l - n) / (l - m)
  set q : ℝ := (l - n) / (m - n)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hlm]; linarith
    · dsimp only [p, q]
      field_simp [hln.ne', hlm.ne', hmn.ne']
      ring
  set a : ι → ℝ := fun i ↦ (f i * x i ^ n) ^ p⁻¹
  set b : ι → ℝ := fun i ↦ (f i * x i ^ l) ^ q⁻¹
  have ha : ∀ i ∈ s, 0 ≤ a i := fun i hi ↦
    Real.rpow_nonneg (mul_nonneg (hf i hi) (Real.rpow_nonneg (hx i hi) _)) _
  have hb : ∀ i ∈ s, 0 ≤ b i := fun i hi ↦
    Real.rpow_nonneg (mul_nonneg (hf i hi) (Real.rpow_nonneg (hx i hi) _)) _
  have hprod : ∀ i ∈ s, f i * x i ^ m = a i * b i := by
    intro i hi
    have hfi := hf i hi
    have hxi := hx i hi
    by_cases hx0 : x i = 0
    · have hm0 : m ≠ 0 := by linarith
      have hl0 : l ≠ 0 := by linarith
      have hq0 : q⁻¹ ≠ 0 := inv_ne_zero hpq.symm.pos.ne'
      simp [a, b, hx0, Real.zero_rpow hm0, Real.zero_rpow hl0, Real.zero_rpow hq0]
    · have hxpos : 0 < x i := lt_of_le_of_ne hxi (Ne.symm hx0)
      dsimp only [a, b]
      rw [Real.mul_rpow hfi (Real.rpow_nonneg hxi _),
        Real.mul_rpow hfi (Real.rpow_nonneg hxi _),
        ← Real.rpow_mul hxi, ← Real.rpow_mul hxi]
      calc f i * x i ^ m
          = f i ^ (p⁻¹ + q⁻¹) * x i ^ (n * p⁻¹ + l * q⁻¹) := by
            congr 1
            · rw [hpq.inv_add_inv_eq_one, Real.rpow_one]
            · congr 1
              dsimp only [p, q]
              field_simp [hln.ne', hlm.ne', hmn.ne']
              ring
        _ = (f i ^ p⁻¹ * f i ^ q⁻¹) * (x i ^ (n * p⁻¹) * x i ^ (l * q⁻¹)) := by
            rw [Real.rpow_add' hfi (by rw [hpq.inv_add_inv_eq_one]; norm_num),
              Real.rpow_add hxpos]
        _ = f i ^ p⁻¹ * x i ^ (n * p⁻¹) * (f i ^ q⁻¹ * x i ^ (l * q⁻¹)) := by ring
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg s hpq ha hb
  have hsum_eq : ∑ i ∈ s, f i * x i ^ m = ∑ i ∈ s, a i * b i :=
    Finset.sum_congr rfl hprod
  have ha_pow : ∀ i ∈ s, a i ^ p = f i * x i ^ n := fun i hi ↦ by
    dsimp only [a]
    rw [← Real.rpow_mul (mul_nonneg (hf i hi) (Real.rpow_nonneg (hx i hi) _)),
      inv_mul_cancel₀ hpq.pos.ne', Real.rpow_one]
  have hb_pow : ∀ i ∈ s, b i ^ q = f i * x i ^ l := fun i hi ↦ by
    dsimp only [b]
    rw [← Real.rpow_mul (mul_nonneg (hf i hi) (Real.rpow_nonneg (hx i hi) _)),
      inv_mul_cancel₀ hpq.symm.pos.ne', Real.rpow_one]
  have hle : ∑ i ∈ s, f i * x i ^ m ≤
      (∑ i ∈ s, f i * x i ^ n) ^ p⁻¹ * (∑ i ∈ s, f i * x i ^ l) ^ q⁻¹ := by
    rw [hsum_eq]
    simpa only [one_div, Finset.sum_congr rfl ha_pow, Finset.sum_congr rfl hb_pow] using hholder
  have hS1 : 0 ≤ ∑ i ∈ s, f i * x i ^ n :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hf i hi) (Real.rpow_nonneg (hx i hi) _)
  have hS2 : 0 ≤ ∑ i ∈ s, f i * x i ^ l :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hf i hi) (Real.rpow_nonneg (hx i hi) _)
  have hSm : 0 ≤ ∑ i ∈ s, f i * x i ^ m :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hf i hi) (Real.rpow_nonneg (hx i hi) _)
  calc (∑ i ∈ s, f i * x i ^ m) ^ (l - n)
      ≤ ((∑ i ∈ s, f i * x i ^ n) ^ p⁻¹ * (∑ i ∈ s, f i * x i ^ l) ^ q⁻¹) ^ (l - n) :=
        Real.rpow_le_rpow hSm hle hln.le
    _ = ((∑ i ∈ s, f i * x i ^ n) ^ p⁻¹) ^ (l - n) *
          ((∑ i ∈ s, f i * x i ^ l) ^ q⁻¹) ^ (l - n) :=
        Real.mul_rpow (Real.rpow_nonneg hS1 _) (Real.rpow_nonneg hS2 _)
    _ = (∑ i ∈ s, f i * x i ^ n) ^ (p⁻¹ * (l - n)) *
          (∑ i ∈ s, f i * x i ^ l) ^ (q⁻¹ * (l - n)) := by
        rw [← Real.rpow_mul hS1, ← Real.rpow_mul hS2]
    _ = (∑ i ∈ s, f i * x i ^ n) ^ (l - m) * (∑ i ∈ s, f i * x i ^ l) ^ (m - n) := by
        congr 2 <;> dsimp only [p, q] <;> field_simp [hln.ne', hlm.ne', hmn.ne']

/-- **§1, Special case of the Lemma (p. 3), finite-sum form.**
If `∑ f i = 1` with `f i ≥ 0`, `x i ≥ 0`, and `0 < m < l`, then
`(∑ f i * x i ^ m) ^ l ≤ (∑ f i * x i ^ l) ^ m`. -/
theorem lyapunov_moment_ineq_finset_prob {ι : Type*} (s : Finset ι) (f x : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∑ i ∈ s, f i = 1) (hx : ∀ i ∈ s, 0 ≤ x i) {l m : ℝ}
    (hm : 0 < m) (hml : m < l) :
    (∑ i ∈ s, f i * x i ^ m) ^ l ≤ (∑ i ∈ s, f i * x i ^ l) ^ m := by
  have h := lyapunov_moment_ineq_finset s f x hf hx (n := 0) le_rfl hm hml
  simpa [hf1] using h

section MeasureMoments

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Auxiliary lemma: if `0 ≤ n ≤ m ≤ l` and `x ≥ 0`, then `x ^ m ≤ x ^ n + x ^ l`. -/
lemma rpow_le_rpow_add_rpow {x n m l : ℝ} (hx : 0 ≤ x) (hn : 0 ≤ n) (hnm : n ≤ m) (hml : m ≤ l) :
    x ^ m ≤ x ^ n + x ^ l := by
  by_cases hx1 : x ≤ 1
  · calc x ^ m ≤ x ^ n := by
          rcases eq_or_lt_of_le hx with rfl | hxpos
          · by_cases hm0 : m = 0
            · have hn0 : n = 0 := le_antisymm (hm0 ▸ hnm) hn
              simp [hm0, hn0]
            · rw [Real.zero_rpow hm0]
              exact Real.rpow_nonneg le_rfl _
          · exact Real.rpow_le_rpow_of_exponent_ge hxpos hx1 hnm
      _ ≤ x ^ n + x ^ l := le_add_of_nonneg_right (Real.rpow_nonneg hx _)
  · push Not at hx1
    calc x ^ m ≤ x ^ l := Real.rpow_le_rpow_of_exponent_le hx1.le hml
      _ ≤ x ^ n + x ^ l := le_add_of_nonneg_left (Real.rpow_nonneg hx _)

/-- **Footnote 1 (p. 5):** For a finite measure, integrability of `|X| ^ l` implies
integrability of `|X| ^ m` for every `0 ≤ m ≤ l`. -/
theorem integrable_rpow_of_le [IsFiniteMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {m l : ℝ} (hm : 0 ≤ m) (hml : m ≤ l) (hl : Integrable (fun ω ↦ |X ω| ^ l) μ) :
    Integrable (fun ω ↦ |X ω| ^ m) μ := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hl) ?_ ?_
  · exact (hX.norm.pow_const m).aestronglyMeasurable
  · refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    have := rpow_le_rpow_add_rpow (abs_nonneg (X ω)) le_rfl hm hml
    simpa [Real.rpow_zero] using this

/-- **§1, Lemma (p. 2), general measure-theoretic form (Lyapunov's moment inequality).**
For any measure `μ`, a.e. measurable `X : Ω → ℝ`, and `0 ≤ n < m < l`, if `|X| ^ n` and `|X| ^ l`
are integrable then
`(∫ |X| ^ m ∂μ) ^ (l - n) ≤ (∫ |X| ^ n ∂μ) ^ (l - m) * (∫ |X| ^ l ∂μ) ^ (m - n)`. -/
theorem lyapunov_moment_ineq {X : Ω → ℝ} (hX : AEMeasurable X μ) {l m n : ℝ}
    (hn : 0 ≤ n) (hnm : n < m) (hml : m < l)
    (hin : Integrable (fun ω ↦ |X ω| ^ n) μ) (hil : Integrable (fun ω ↦ |X ω| ^ l) μ) :
    (∫ ω, |X ω| ^ m ∂μ) ^ (l - n) ≤
      (∫ ω, |X ω| ^ n ∂μ) ^ (l - m) * (∫ ω, |X ω| ^ l ∂μ) ^ (m - n) := by
  have hln : 0 < l - n := by linarith
  have hlm : 0 < l - m := by linarith
  have hmn : 0 < m - n := by linarith
  set p : ℝ := (l - n) / (l - m)
  set q : ℝ := (l - n) / (m - n)
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hlm]; linarith
    · dsimp only [p, q]
      field_simp [hln.ne', hlm.ne', hmn.ne']
      ring
  set f : Ω → ℝ := fun ω ↦ (|X ω| ^ n) ^ p⁻¹
  set g : Ω → ℝ := fun ω ↦ (|X ω| ^ l) ^ q⁻¹
  have hf_nn : 0 ≤ᵐ[μ] f := Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
  have hg_nn : 0 ≤ᵐ[μ] g := Eventually.of_forall fun ω ↦
    Real.rpow_nonneg (Real.rpow_nonneg (abs_nonneg _) _) _
  have hf_aesm : AEStronglyMeasurable f μ :=
    ((hX.norm.pow_const n).pow_const p⁻¹).aestronglyMeasurable
  have hg_aesm : AEStronglyMeasurable g μ :=
    ((hX.norm.pow_const l).pow_const q⁻¹).aestronglyMeasurable
  have hf_mem : MemLp f (ENNReal.ofReal p) μ := by
    rw [← integrable_norm_rpow_iff hf_aesm
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpq.pos) (by simp)]
    convert hin using 1
    ext ω
    rw [ENNReal.toReal_ofReal hpq.pos.le, Real.norm_of_nonneg (Real.rpow_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) _),
      ← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg _) _), inv_mul_cancel₀ hpq.pos.ne',
      Real.rpow_one]
  have hg_mem : MemLp g (ENNReal.ofReal q) μ := by
    rw [← integrable_norm_rpow_iff hg_aesm
      (by simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; exact hpq.symm.pos) (by simp)]
    convert hil using 1
    ext ω
    rw [ENNReal.toReal_ofReal hpq.symm.pos.le, Real.norm_of_nonneg (Real.rpow_nonneg
      (Real.rpow_nonneg (abs_nonneg _) _) _),
      ← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg _) _), inv_mul_cancel₀ hpq.symm.pos.ne',
      Real.rpow_one]
  have hprod : ∀ ω, |X ω| ^ m = f ω * g ω := by
    intro ω
    by_cases hx0 : |X ω| = 0
    · have hm0 : m ≠ 0 := by linarith
      have hl0 : l ≠ 0 := by linarith
      have hq0 : q⁻¹ ≠ 0 := inv_ne_zero hpq.symm.pos.ne'
      simp [f, g, hx0, Real.zero_rpow hm0, Real.zero_rpow hl0, Real.zero_rpow hq0]
    · have hxpos : 0 < |X ω| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hx0)
      dsimp only [f, g]
      rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
        ← Real.rpow_add hxpos]
      congr 1
      dsimp only [p, q]
      field_simp [hln.ne', hlm.ne', hmn.ne']
      ring
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq hf_nn hg_nn hf_mem hg_mem
  have hf_pow : (fun ω ↦ f ω ^ p) = fun ω ↦ |X ω| ^ n := by
    ext ω; dsimp only [f]
    rw [← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg _) _), inv_mul_cancel₀ hpq.pos.ne',
      Real.rpow_one]
  have hg_pow : (fun ω ↦ g ω ^ q) = fun ω ↦ |X ω| ^ l := by
    ext ω; dsimp only [g]
    rw [← Real.rpow_mul (Real.rpow_nonneg (abs_nonneg _) _), inv_mul_cancel₀ hpq.symm.pos.ne',
      Real.rpow_one]
  rw [hf_pow, hg_pow] at hholder
  simp_rw [← hprod] at hholder
  have hIm : 0 ≤ ∫ ω, |X ω| ^ m ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIn : 0 ≤ ∫ ω, |X ω| ^ n ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIl : 0 ≤ ∫ ω, |X ω| ^ l ∂μ := integral_nonneg fun ω ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (∫ ω, |X ω| ^ m ∂μ) ^ (l - n)
      ≤ ((∫ ω, |X ω| ^ n ∂μ) ^ (1 / p) * (∫ ω, |X ω| ^ l ∂μ) ^ (1 / q)) ^ (l - n) :=
        Real.rpow_le_rpow hIm hholder hln.le
    _ = ((∫ ω, |X ω| ^ n ∂μ) ^ (1 / p)) ^ (l - n) *
          ((∫ ω, |X ω| ^ l ∂μ) ^ (1 / q)) ^ (l - n) :=
        Real.mul_rpow (Real.rpow_nonneg hIn _) (Real.rpow_nonneg hIl _)
    _ = (∫ ω, |X ω| ^ n ∂μ) ^ (1 / p * (l - n)) *
          (∫ ω, |X ω| ^ l ∂μ) ^ (1 / q * (l - n)) := by
        rw [← Real.rpow_mul hIn, ← Real.rpow_mul hIl]
    _ = (∫ ω, |X ω| ^ n ∂μ) ^ (l - m) * (∫ ω, |X ω| ^ l ∂μ) ^ (m - n) := by
        congr 2 <;> dsimp only [p, q] <;> field_simp [hln.ne', hlm.ne', hmn.ne']

/-- **§1, Special case of the Lemma (p. 3), probability-measure form.**
For a probability measure `μ` and `0 < m < l`, `(∫ |X| ^ m ∂μ) ^ l ≤ (∫ |X| ^ l ∂μ) ^ m`. -/
theorem moment_pow_le [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {m l : ℝ} (hm : 0 < m) (hml : m < l) (hil : Integrable (fun ω ↦ |X ω| ^ l) μ) :
    (∫ ω, |X ω| ^ m ∂μ) ^ l ≤ (∫ ω, |X ω| ^ l ∂μ) ^ m := by
  have h := lyapunov_moment_ineq hX (n := 0) le_rfl hm hml (by simp) hil
  simpa using h

/-- **§6 (p. 12):** Special case `a_i ^ (2 + δ) ≤ d_i ^ 2` of Lyapunov's lemma. -/
theorem var_pow_le_moment_sq [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {δ : ℝ} (hδ : 0 < δ) (hid : Integrable (fun ω ↦ |X ω - ∫ ω', X ω' ∂μ| ^ (2 + δ)) μ) :
    (∫ ω, (X ω - ∫ ω', X ω' ∂μ) ^ 2 ∂μ) ^ (2 + δ) ≤
      (∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 + δ) ∂μ) ^ (2 : ℝ) := by
  have h := moment_pow_le (X := fun ω ↦ X ω - ∫ ω', X ω' ∂μ) (hX.sub_const _)
    (m := 2) (l := 2 + δ) (by norm_num) (by linarith) hid
  simpa only [Real.rpow_two, sq_abs] using h

/-! ## §2 (p. 4): Centered vs. uncentered absolute moments -/

/-- Elementary inequality from §2 (p. 4): for `p ≥ 1` and real `u, v`,
`|u - v| ^ p ≤ 2 ^ (p - 1) * (|u| ^ p + |v| ^ p)`. -/
lemma abs_sub_rpow_le {p : ℝ} (hp : 1 ≤ p) (u v : ℝ) :
    |u - v| ^ p ≤ 2 ^ (p - 1) * (|u| ^ p + |v| ^ p) := by
  have h0 : 0 ≤ p := by linarith
  have hconv := convexOn_rpow hp
  have h1 := hconv.2 (show (|u| : ℝ) ∈ Set.Ici 0 from abs_nonneg u)
    (show (|v| : ℝ) ∈ Set.Ici 0 from abs_nonneg v)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at h1
  have htri : |u - v| ≤ |u| + |v| := abs_sub u v
  have h2 : |u - v| ^ p ≤ (|u| + |v|) ^ p := Real.rpow_le_rpow (abs_nonneg _) htri h0
  have h3 : (|u| + |v|) ^ p = 2 ^ p * ((1 / 2) * |u| + (1 / 2) * |v|) ^ p := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) (by positivity)]
    congr 1; ring
  calc |u - v| ^ p ≤ 2 ^ p * ((1 / 2) * |u| + (1 / 2) * |v|) ^ p := h3 ▸ h2
    _ ≤ 2 ^ p * ((1 / 2) * |u| ^ p + (1 / 2) * |v| ^ p) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg (by norm_num) _)
    _ = (2 ^ p * (2 : ℝ) ^ (-1 : ℝ)) * (|u| ^ p + |v| ^ p) := by
        rw [Real.rpow_neg_one]; ring
    _ = 2 ^ (p - 1) * (|u| ^ p + |v| ^ p) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]

/-- **§2 (p. 4):** If `d'_i = E|x_i|^(2+δ)` and `d_i = E|x_i - α_i|^(2+δ)`, then
`d_i ≤ 2 ^ (2 + δ) * d'_i`. -/
theorem centered_moment_le_uncentered [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {δ : ℝ} (hδ : 0 < δ) (hi : Integrable (fun ω ↦ |X ω| ^ (2 + δ)) μ) :
    ∫ ω, |X ω - ∫ ω', X ω' ∂μ| ^ (2 + δ) ∂μ ≤ 2 ^ (2 + δ) * ∫ ω, |X ω| ^ (2 + δ) ∂μ := by
  set α := ∫ ω', X ω' ∂μ
  have hα_le : |α| ^ (2 + δ) ≤ ∫ ω, |X ω| ^ (2 + δ) ∂μ := by
    have h1 : |α| ≤ ∫ ω, |X ω| ∂μ := abs_integral_le_integral_abs
    have h2 : |α| ^ (2 + δ) ≤ (∫ ω, |X ω| ^ (1 : ℝ) ∂μ) ^ (2 + δ) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow (abs_nonneg _) h1 (by linarith)
    have h3 := moment_pow_le hX (m := 1) (l := 2 + δ) zero_lt_one (by linarith) hi
    simpa only [Real.rpow_one] using h2.trans h3
  have hpw : ∀ ω, |X ω - α| ^ (2 + δ) ≤ 2 ^ (1 + δ) * (|X ω| ^ (2 + δ) + |α| ^ (2 + δ)) := by
    intro ω
    have := abs_sub_rpow_le (p := 2 + δ) (by linarith) (X ω) α
    simpa [show 2 + δ - 1 = 1 + δ by ring] using this
  have hdom : Integrable (fun ω ↦ 2 ^ (1 + δ) * (|X ω| ^ (2 + δ) + |α| ^ (2 + δ))) μ :=
    (hi.add (integrable_const _)).const_mul _
  have hcent : Integrable (fun ω ↦ |X ω - α| ^ (2 + δ)) μ := by
    refine Integrable.mono' hdom (((hX.sub_const α).norm.pow_const _).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]; exact hpw ω
  calc ∫ ω, |X ω - α| ^ (2 + δ) ∂μ
      ≤ ∫ ω, 2 ^ (1 + δ) * (|X ω| ^ (2 + δ) + |α| ^ (2 + δ)) ∂μ :=
        integral_mono hcent hdom hpw
    _ = 2 ^ (1 + δ) * ((∫ ω, |X ω| ^ (2 + δ) ∂μ) + |α| ^ (2 + δ)) := by
        rw [integral_const_mul, integral_add hi (integrable_const _), integral_const]
        simp
    _ ≤ 2 ^ (1 + δ) * ((∫ ω, |X ω| ^ (2 + δ) ∂μ) + ∫ ω, |X ω| ^ (2 + δ) ∂μ) := by
        gcongr
    _ = (2 ^ (1 + δ) * (2 : ℝ) ^ (1 : ℝ)) * ∫ ω, |X ω| ^ (2 + δ) ∂μ := by
        rw [Real.rpow_one]; ring
    _ = 2 ^ (2 + δ) * ∫ ω, |X ω| ^ (2 + δ) ∂μ := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), show 1 + δ + 1 = 2 + δ by ring]

/-- Integrability of `|X| ^ (2 + δ)` implies integrability of `|X - E[X]| ^ (2 + δ)`. -/
lemma integrable_centered_rpow [IsProbabilityMeasure μ] {X : Ω → ℝ} (hX : AEMeasurable X μ)
    {δ : ℝ} (hδ : 0 < δ) (hi : Integrable (fun ω ↦ |X ω| ^ (2 + δ)) μ) :
    Integrable (fun ω ↦ |X ω - ∫ ω', X ω' ∂μ| ^ (2 + δ)) μ := by
  set α := ∫ ω', X ω' ∂μ
  have hdom : Integrable (fun ω ↦ 2 ^ (1 + δ) * (|X ω| ^ (2 + δ) + |α| ^ (2 + δ))) μ :=
    (hi.add (integrable_const _)).const_mul _
  refine Integrable.mono' hdom (((hX.sub_const α).norm.pow_const _).aestronglyMeasurable) ?_
  refine Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  have := abs_sub_rpow_le (p := 2 + δ) (by linarith) (X ω) α
  simpa [show 2 + δ - 1 = 1 + δ by ring] using this

end MeasureMoments

/-! ## Notation for sums of variances and higher moments (§2–§4) -/

section MomentSums

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

/-- Centered variance `a_i = E[(x_i - α_i)²]` (p. 1). -/
noncomputable def varTerm (X : ℕ → Ω → ℝ) (i : ℕ) : ℝ :=
  ∫ ω, (X i ω - ∫ ω', X i ω' ∂μ) ^ 2 ∂μ

/-- Centered `(2 + δ)`-th absolute moment `d_i = E[|x_i - α_i|^(2+δ)]` (p. 3). -/
noncomputable def momentTerm (X : ℕ → Ω → ℝ) (δ : ℝ) (i : ℕ) : ℝ :=
  ∫ ω, |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ) ∂μ

/-- Sum of variances `A_n = a_0 + ⋯ + a_{n-1}` (p. 6). -/
noncomputable def sumVar (X : ℕ → Ω → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, varTerm μ X i

/-- Sum of `(2 + δ)`-th central moments `D_n = d_0 + ⋯ + d_{n-1}` (p. 12). -/
noncomputable def sumMoment (X : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, momentTerm μ X δ i

/-- Lyapunov's ratio `(d_0 + ⋯ + d_{n-1})² / (a_0 + ⋯ + a_{n-1})^(2 + δ)` (p. 3). -/
noncomputable def lyapunovRatio (X : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  (sumMoment μ X δ n) ^ 2 / (sumVar μ X n) ^ (2 + δ)

/-- Lyapunov's normalized sum `(∑_{i < n} (x_i - α_i)) / √(2 (a_0 + ⋯ + a_{n-1}))` (p. 1, p. 3). -/
noncomputable def normSum (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  (∑ i ∈ range n, (X i ω - ∫ ω', X i ω' ∂μ)) / √(2 * sumVar μ X n)

lemma varTerm_nonneg (X : ℕ → Ω → ℝ) (i : ℕ) : 0 ≤ varTerm μ X i :=
  integral_nonneg fun _ ↦ sq_nonneg _

lemma momentTerm_nonneg (X : ℕ → Ω → ℝ) (δ : ℝ) (i : ℕ) : 0 ≤ momentTerm μ X δ i :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _

lemma sumVar_nonneg (X : ℕ → Ω → ℝ) (n : ℕ) : 0 ≤ sumVar μ X n :=
  Finset.sum_nonneg fun i _ ↦ varTerm_nonneg μ X i

lemma sumMoment_nonneg (X : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ) : 0 ≤ sumMoment μ X δ n :=
  Finset.sum_nonneg fun i _ ↦ momentTerm_nonneg μ X δ i

lemma lyapunovRatio_nonneg (X : ℕ → Ω → ℝ) (δ : ℝ) (n : ℕ) : 0 ≤ lyapunovRatio μ X δ n :=
  div_nonneg (sq_nonneg _) (Real.rpow_nonneg (sumVar_nonneg μ X n) _)

/-! ## §3 (p. 5): Monotonicity of Lyapunov's condition in `δ` -/

/-- **§3 (p. 5):** For `0 < β < δ`,
`(b_0 + ⋯ + b_{n-1}) ^ δ ≤ (a_0 + ⋯ + a_{n-1}) ^ (δ - β) * (d_0 + ⋯ + d_{n-1}) ^ β`. -/
theorem lyapunov_sum_moment_ineq [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ) (n : ℕ) :
    (sumMoment μ X β n) ^ δ ≤
      (sumVar μ X n) ^ (δ - β) * (sumMoment μ X δ n) ^ β := by
  have hδ : 0 < δ := hβ.trans hβδ
  have hδβ : 0 < δ - β := by linarith
  set p : ℝ := δ / (δ - β)
  set q : ℝ := δ / β
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div hδβ]; linarith
    · dsimp only [p, q]; field_simp [hδ.ne', hδβ.ne', hβ.ne']; ring
  have hterm : ∀ i, momentTerm μ X β i ≤
      (varTerm μ X i) ^ p⁻¹ * (momentTerm μ X δ i) ^ q⁻¹ := by
    intro i
    have h2int : Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 : ℝ)) μ :=
      integrable_rpow_of_le ((hX i).sub_const _) (by norm_num) (by linarith) (hd i)
    have hly := lyapunov_moment_ineq ((hX i).sub_const _) (n := 2) (m := 2 + β) (l := 2 + δ)
      (by norm_num) (by linarith) (by linarith) h2int (hd i)
    have h1 : (momentTerm μ X β i) ^ δ ≤
        (varTerm μ X i) ^ (δ - β) * (momentTerm μ X δ i) ^ β := by
      simpa only [momentTerm, varTerm, Real.rpow_two, sq_abs,
        show 2 + δ - 2 = δ by ring, show 2 + δ - (2 + β) = δ - β by ring,
        show 2 + β - 2 = β by ring] using hly
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (momentTerm_nonneg μ X β i) _) h1
      (inv_nonneg.mpr hδ.le)
    rw [← Real.rpow_mul (momentTerm_nonneg μ X β i), mul_inv_cancel₀ hδ.ne', Real.rpow_one,
      Real.mul_rpow (Real.rpow_nonneg (varTerm_nonneg μ X i) _)
        (Real.rpow_nonneg (momentTerm_nonneg μ X δ i) _),
      ← Real.rpow_mul (varTerm_nonneg μ X i),
      ← Real.rpow_mul (momentTerm_nonneg μ X δ i)] at hpow
    convert hpow using 2 <;> dsimp only [p, q] <;> field_simp [hδ.ne', hδβ.ne', hβ.ne']
  have hsum : sumMoment μ X β n ≤
      (sumVar μ X n) ^ p⁻¹ * (sumMoment μ X δ n) ^ q⁻¹ := by
    calc sumMoment μ X β n
        ≤ ∑ i ∈ range n, (varTerm μ X i) ^ p⁻¹ * (momentTerm μ X δ i) ^ q⁻¹ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ ≤ (∑ i ∈ range n, ((varTerm μ X i) ^ p⁻¹) ^ p) ^ (1 / p) *
            (∑ i ∈ range n, ((momentTerm μ X δ i) ^ q⁻¹) ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg (range n) hpq
            (fun i _ ↦ Real.rpow_nonneg (varTerm_nonneg μ X i) _)
            (fun i _ ↦ Real.rpow_nonneg (momentTerm_nonneg μ X δ i) _)
      _ = (sumVar μ X n) ^ p⁻¹ * (sumMoment μ X δ n) ^ q⁻¹ := by
          simp_rw [one_div, ← Real.rpow_mul (varTerm_nonneg μ X _),
            ← Real.rpow_mul (momentTerm_nonneg μ X δ _),
            inv_mul_cancel₀ hpq.pos.ne', inv_mul_cancel₀ hpq.symm.pos.ne', Real.rpow_one]
          rfl
  calc (sumMoment μ X β n) ^ δ
      ≤ ((sumVar μ X n) ^ p⁻¹ * (sumMoment μ X δ n) ^ q⁻¹) ^ δ :=
        Real.rpow_le_rpow (sumMoment_nonneg μ X β n) hsum hδ.le
    _ = ((sumVar μ X n) ^ p⁻¹) ^ δ * ((sumMoment μ X δ n) ^ q⁻¹) ^ δ :=
        Real.mul_rpow (Real.rpow_nonneg (sumVar_nonneg μ X n) _)
          (Real.rpow_nonneg (sumMoment_nonneg μ X δ n) _)
    _ = (sumVar μ X n) ^ (p⁻¹ * δ) * (sumMoment μ X δ n) ^ (q⁻¹ * δ) := by
        rw [← Real.rpow_mul (sumVar_nonneg μ X n), ← Real.rpow_mul (sumMoment_nonneg μ X δ n)]
    _ = (sumVar μ X n) ^ (δ - β) * (sumMoment μ X δ n) ^ β := by
        congr 2 <;> dsimp only [p, q] <;> field_simp [hδ.ne', hδβ.ne', hβ.ne']

/-- **§3 (p. 5):** Monotonicity of the Lyapunov ratio: for `0 < β < δ` and `A_n > 0`,
`(lyapunovRatio μ X β n) ^ (1 / β) ≤ (lyapunovRatio μ X δ n) ^ (1 / δ)`. -/
theorem lyapunov_ratio_mono [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) {β δ : ℝ} (hβ : 0 < β) (hβδ : β < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    {n : ℕ} (hA : 0 < sumVar μ X n) :
    (lyapunovRatio μ X β n) ^ (1 / β) ≤ (lyapunovRatio μ X δ n) ^ (1 / δ) := by
  have hδ : 0 < δ := hβ.trans hβδ
  set A := sumVar μ X n
  set B := sumMoment μ X β n
  set D := sumMoment μ X δ n
  have hB : 0 ≤ B := sumMoment_nonneg μ X β n
  have hD : 0 ≤ D := sumMoment_nonneg μ X δ n
  have hmain := lyapunov_sum_moment_ineq μ hX hβ hβδ hd n
  have hsq : (B ^ δ) ^ (2 : ℝ) ≤ (A ^ (δ - β) * D ^ β) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hB _) hmain (by norm_num)
  rw [← Real.rpow_mul hB, Real.mul_rpow (Real.rpow_nonneg hA.le _) (Real.rpow_nonneg hD _),
    ← Real.rpow_mul hA.le, ← Real.rpow_mul hD] at hsq
  have hApos : 0 < A ^ ((2 + β) * δ) := Real.rpow_pos_of_pos hA _
  have hdiv : B ^ (δ * 2) / A ^ ((2 + β) * δ) ≤ D ^ (β * 2) / A ^ ((2 + δ) * β) := by
    rw [div_le_div_iff₀ hApos (Real.rpow_pos_of_pos hA _)]
    calc B ^ (δ * 2) * A ^ ((2 + δ) * β)
        ≤ (A ^ ((δ - β) * 2) * D ^ (β * 2)) * A ^ ((2 + δ) * β) :=
          mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hA.le _)
      _ = D ^ (β * 2) * (A ^ ((δ - β) * 2) * A ^ ((2 + δ) * β)) := by ring
      _ = D ^ (β * 2) * A ^ ((2 + β) * δ) := by
          rw [← Real.rpow_add hA]; congr 2; ring
  have hpow := Real.rpow_le_rpow (div_nonneg (Real.rpow_nonneg hB _) hApos.le) hdiv
    (inv_nonneg.mpr (mul_pos hβ hδ).le)
  rw [Real.div_rpow (Real.rpow_nonneg hB _) hApos.le,
    Real.div_rpow (Real.rpow_nonneg hD _) (Real.rpow_nonneg hA.le _),
    ← Real.rpow_mul hB, ← Real.rpow_mul hA.le, ← Real.rpow_mul hD, ← Real.rpow_mul hA.le] at hpow
  simp only [lyapunovRatio]
  rw [Real.div_rpow (sq_nonneg B) (Real.rpow_nonneg hA.le _),
    Real.div_rpow (sq_nonneg D) (Real.rpow_nonneg hA.le _),
    ← Real.rpow_two B, ← Real.rpow_two D,
    ← Real.rpow_mul hB, ← Real.rpow_mul hA.le, ← Real.rpow_mul hD, ← Real.rpow_mul hA.le]
  convert hpow using 2 <;> congr 1 <;> field_simp [hβ.ne', hδ.ne']

/-- **§3 (p. 5):** If Lyapunov's condition holds for `δ > 0`,
it also holds for every `0 < β ≤ δ`. -/
theorem lyapunov_condition_mono [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) {β δ : ℝ} (hβ : 0 < β) (hβδ : β ≤ δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0)) :
    Tendsto (lyapunovRatio μ X β) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hβδ with rfl | hlt
  · exact hL
  · have hδ : 0 < δ := hβ.trans hlt
    have hpow : Tendsto (fun n ↦ (lyapunovRatio μ X δ n) ^ (β / δ)) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (β / δ) = 0 := Real.zero_rpow (div_pos hβ hδ).ne'
      rw [← h0]
      exact (Real.continuous_rpow_const (div_pos hβ hδ).le).tendsto 0 |>.comp hL
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun n ↦ lyapunovRatio_nonneg μ X β n) ?_
    filter_upwards [hA] with n hn
    have h1 := lyapunov_ratio_mono μ hX hβ hlt hd hn
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (lyapunovRatio_nonneg μ X β n) _) h1 hβ.le
    rw [← Real.rpow_mul (lyapunovRatio_nonneg μ X β n), one_div_mul_cancel hβ.ne', Real.rpow_one,
      ← Real.rpow_mul (lyapunovRatio_nonneg μ X δ n), one_div_mul_eq_div] at h2
    exact h2

/-- **§2 (p. 4):** The uncentered Lyapunov condition implies the centered Lyapunov condition. -/
theorem lyapunov_condition_of_uncentered [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ i, Integrable (fun ω ↦ |X i ω| ^ (2 + δ)) μ)
    (hL' : Tendsto (fun n ↦ (∑ i ∈ range n, ∫ ω, |X i ω| ^ (2 + δ) ∂μ) ^ 2 /
      (sumVar μ X n) ^ (2 + δ)) atTop (𝓝 0)) :
    Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0) := by
  have hC : Tendsto (fun n ↦ (2 ^ (2 + δ)) ^ 2 *
      ((∑ i ∈ range n, ∫ ω, |X i ω| ^ (2 + δ) ∂μ) ^ 2 / (sumVar μ X n) ^ (2 + δ)))
      atTop (𝓝 0) := by simpa using hL'.const_mul ((2 ^ (2 + δ)) ^ 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hC
    (Eventually.of_forall fun n ↦ lyapunovRatio_nonneg μ X δ n) (Eventually.of_forall fun n ↦ ?_)
  have hD : sumMoment μ X δ n ≤ 2 ^ (2 + δ) * ∑ i ∈ range n, ∫ ω, |X i ω| ^ (2 + δ) ∂μ := by
    rw [sumMoment, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ centered_moment_le_uncentered (hX i) hδ (hi i)
  have hsq : (sumMoment μ X δ n) ^ 2 ≤
      (2 ^ (2 + δ)) ^ 2 * (∑ i ∈ range n, ∫ ω, |X i ω| ^ (2 + δ) ∂μ) ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (sumMoment_nonneg μ X δ n) hD 2
  rw [lyapunovRatio, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hsq (Real.rpow_nonneg (sumVar_nonneg μ X n) _)

/-! ## §9 (p. 19): Lower bound `A_n ^ (2 + δ) ≤ D_n ^ 2 * n ^ δ` -/

/-- **§9 (p. 19):** `A_n ^ (2 + δ) ≤ D_n ^ 2 * n ^ δ` (showing Lyapunov's rate cannot beat
`log n / √n`). -/
theorem sum_var_pow_le [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ) (n : ℕ) :
    (sumVar μ X n) ^ (2 + δ) ≤ (sumMoment μ X δ n) ^ 2 * (n : ℝ) ^ δ := by
  set p : ℝ := (2 + δ) / 2
  set q : ℝ := (2 + δ) / δ
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨?_, ?_⟩
    · rw [one_lt_div (by norm_num)]; linarith
    · dsimp only [p, q]; field_simp [hδ.ne', (show (2 + δ : ℝ) ≠ 0 by linarith)]
  have ha_le : ∀ i, varTerm μ X i ≤ (momentTerm μ X δ i) ^ p⁻¹ := by
    intro i
    have h1 : (varTerm μ X i) ^ (2 + δ) ≤ (momentTerm μ X δ i) ^ (2 : ℝ) :=
      var_pow_le_moment_sq (hX i) hδ (hd i)
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (varTerm_nonneg μ X i) _) h1
      (inv_nonneg.mpr (by linarith : (0 : ℝ) ≤ 2 + δ))
    rw [← Real.rpow_mul (varTerm_nonneg μ X i), mul_inv_cancel₀ (by linarith), Real.rpow_one,
      ← Real.rpow_mul (momentTerm_nonneg μ X δ i)] at h2
    convert h2 using 2
    dsimp only [p]; field_simp
  have hsum : sumVar μ X n ≤ (sumMoment μ X δ n) ^ p⁻¹ * (n : ℝ) ^ q⁻¹ := by
    rw [sumVar]
    calc ∑ i ∈ range n, varTerm μ X i
        ≤ ∑ i ∈ range n, (momentTerm μ X δ i) ^ p⁻¹ * (1 : ℝ) := by
          simpa only [mul_one] using Finset.sum_le_sum fun i _ ↦ ha_le i
      _ ≤ (∑ i ∈ range n, ((momentTerm μ X δ i) ^ p⁻¹) ^ p) ^ (1 / p) *
            (∑ _i ∈ range n, (1 : ℝ) ^ q) ^ (1 / q) :=
          Real.inner_le_Lp_mul_Lq_of_nonneg (range n) hpq
            (fun i _ ↦ Real.rpow_nonneg (momentTerm_nonneg μ X δ i) _)
            (fun _ _ ↦ zero_le_one)
      _ = (sumMoment μ X δ n) ^ p⁻¹ * (n : ℝ) ^ q⁻¹ := by
          simp_rw [one_div, Real.one_rpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
            mul_one, ← Real.rpow_mul (momentTerm_nonneg μ X δ _), inv_mul_cancel₀ hpq.pos.ne',
            Real.rpow_one]
          rfl
  calc (sumVar μ X n) ^ (2 + δ)
      ≤ ((sumMoment μ X δ n) ^ p⁻¹ * (n : ℝ) ^ q⁻¹) ^ (2 + δ) :=
        Real.rpow_le_rpow (sumVar_nonneg μ X n) hsum (by linarith)
    _ = ((sumMoment μ X δ n) ^ p⁻¹) ^ (2 + δ) * ((n : ℝ) ^ q⁻¹) ^ (2 + δ) :=
        Real.mul_rpow (Real.rpow_nonneg (sumMoment_nonneg μ X δ n) _)
          (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    _ = (sumMoment μ X δ n) ^ (p⁻¹ * (2 + δ)) * (n : ℝ) ^ (q⁻¹ * (2 + δ)) := by
        rw [← Real.rpow_mul (sumMoment_nonneg μ X δ n), ← Real.rpow_mul (Nat.cast_nonneg n)]
    _ = (sumMoment μ X δ n) ^ 2 * (n : ℝ) ^ δ := by
        rw [← Real.rpow_two (sumMoment μ X δ n)]
        congr 2 <;> dsimp only [p, q] <;> field_simp [hδ.ne', (show (2 + δ : ℝ) ≠ 0 by linarith)]

/-! ## Uniform asymptotic negligibility from Lyapunov's condition -/

/-- Individual relative variance bound: for `i < n` and `A_n > 0`,
`a_i / A_n ≤ (lyapunovRatio μ X δ n) ^ (1 / (2 + δ))`. -/
lemma var_div_sum_le [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    {n i : ℕ} (hi : i < n) (hA : 0 < sumVar μ X n) :
    varTerm μ X i / sumVar μ X n ≤ (lyapunovRatio μ X δ n) ^ (1 / (2 + δ)) := by
  have h1 : (varTerm μ X i) ^ (2 + δ) ≤ (momentTerm μ X δ i) ^ 2 := by
    have h0 : (varTerm μ X i) ^ (2 + δ) ≤ (momentTerm μ X δ i) ^ (2 : ℝ) :=
      var_pow_le_moment_sq (hX i) hδ (hd i)
    rwa [Real.rpow_two] at h0
  have h2 : momentTerm μ X δ i ≤ sumMoment μ X δ n :=
    Finset.single_le_sum (fun j _ ↦ momentTerm_nonneg μ X δ j) (Finset.mem_range.mpr hi)
  have h3 : (varTerm μ X i) ^ (2 + δ) ≤ (sumMoment μ X δ n) ^ 2 :=
    h1.trans (pow_le_pow_left₀ (momentTerm_nonneg μ X δ i) h2 2)
  have hdiv : (varTerm μ X i / sumVar μ X n) ^ (2 + δ) ≤ lyapunovRatio μ X δ n := by
    rw [Real.div_rpow (varTerm_nonneg μ X i) hA.le, lyapunovRatio]
    exact div_le_div_of_nonneg_right h3 (Real.rpow_nonneg hA.le _)
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (div_nonneg (varTerm_nonneg μ X i) hA.le) _) hdiv
    (by positivity : (0 : ℝ) ≤ 1 / (2 + δ))
  rwa [← Real.rpow_mul (div_nonneg (varTerm_nonneg μ X i) hA.le),
    mul_one_div_cancel (by linarith), Real.rpow_one] at hpow

/-- Under Lyapunov's condition, the individual variances are uniformly asymptotically negligible:
for every `ε > 0`, eventually `a_i / A_n < ε` for all `i < n`. -/
theorem max_var_div_sum_tendsto_zero [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, AEMeasurable (X i) μ) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i < n, varTerm μ X i / sumVar μ X n < ε := by
  have hpow : Tendsto (fun n ↦ (lyapunovRatio μ X δ n) ^ (1 / (2 + δ))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) ^ (1 / (2 + δ)) = 0 := Real.zero_rpow (by positivity)
    rw [← h0]
    exact (Real.continuous_rpow_const (by positivity)).tendsto 0 |>.comp hL
  filter_upwards [hA, hpow.eventually (gt_mem_nhds hε)] with n hn hlt i hi
  exact (var_div_sum_le μ hX hδ hd hi hn).trans_lt hlt

/-! ## §6 (p. 11, Eqs. (5)–(6)): Trigonometric & characteristic-function bounds -/

/-- Elementary lower bound: `1 - z² / 2 ≤ cos z` for all `z ∈ ℝ` (also used on p. 12). -/
lemma one_sub_sq_div_two_le_cos (z : ℝ) : 1 - z ^ 2 / 2 ≤ Real.cos z := by
  suffices ∀ x : ℝ, 0 ≤ x → 1 - x ^ 2 / 2 ≤ Real.cos x by
    rcases le_total 0 z with hz | hz
    · exact this z hz
    · simpa [Real.cos_neg, neg_sq] using this (-z) (neg_nonneg.mpr hz)
  intro x hx
  have hmono : MonotoneOn (fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt (fun t ↦ Real.cos t - (1 - t ^ 2 / 2)) (-Real.sin t + t) t := by
      have h1 := Real.hasDerivAt_cos t
      have h2 : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      convert h1.fun_sub h2 using 1
      ring
    rw [hd.deriv]
    have hsin : Real.sin t ≤ t := Real.sin_le (Set.mem_Ici.mp (interior_subset ht))
    linarith
  have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

/-- Elementary 4th-order upper bound: `cos z ≤ 1 - z² / 2 + z⁴ / 24` for all `z ∈ ℝ`. -/
lemma cos_le_one_sub_sq_add_pow_four (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + z ^ 4 / 24 := by
  suffices ∀ x : ℝ, 0 ≤ x → Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 by
    rcases le_total 0 z with hz | hz
    · exact this z hz
    · have h4 : (-z) ^ 4 = z ^ 4 := by ring
      simpa [Real.cos_neg, neg_sq, h4] using this (-z) (neg_nonneg.mpr hz)
  intro x hx
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ Real.sin t - t + t ^ 3 / 6 := by
    intro t ht
    have hmono : MonotoneOn (fun u ↦ Real.sin u - u + u ^ 3 / 6) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ ↦ ?_
      have hd : HasDerivAt (fun u ↦ Real.sin u - u + u ^ 3 / 6)
          (Real.cos u - 1 + u ^ 2 / 2) u := by
        have ha := (Real.hasDerivAt_sin u).fun_sub (hasDerivAt_id u)
        have hb : HasDerivAt (fun u : ℝ ↦ u ^ 3 / 6) (u ^ 2 / 2) u := by
          convert (hasDerivAt_pow 3 u).div_const 6 using 1; ring
        exact ha.fun_add hb
      rw [hd.deriv]
      linarith [one_sub_sq_div_two_le_cos u]
    have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr ht) ht
    simpa using this
  have hmono2 : MonotoneOn (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    have hd : HasDerivAt (fun t ↦ 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t)
        (Real.sin t - t + t ^ 3 / 6) t := by
      have ha : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2 / 2) (-t) t := by
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub ((hasDerivAt_pow 2 t).div_const 2) using 1
        ring
      have hb : HasDerivAt (fun t : ℝ ↦ t ^ 4 / 24) (t ^ 3 / 6) t := by
        convert (hasDerivAt_pow 4 t).div_const 24 using 1; ring
      convert (ha.fun_add hb).fun_sub (Real.hasDerivAt_cos t) using 1; ring
    rw [hd.deriv]
    exact h1 t (Set.mem_Ici.mp (interior_subset ht))
  have := hmono2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

/-- **§6, Eq. (5) (p. 11):** For `0 < δ ≤ 1` and all `z ∈ ℝ`,
`cos z ≤ 1 - z² / 2 + (1 / 2 ^ δ) * |z| ^ (2 + δ)`. -/
theorem cos_le_one_sub_sq_add_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ) :
    Real.cos z ≤ 1 - z ^ 2 / 2 + (1 / 2 ^ δ) * |z| ^ (2 + δ) := by
  by_cases hz : |z| ≤ 2
  · have h4 := cos_le_one_sub_sq_add_pow_four z
    have hpow : z ^ 4 / 24 ≤ (1 / 2 ^ δ) * |z| ^ (2 + δ) := by
      have h1 : |z| ^ (2 - δ) ≤ 2 ^ (2 - δ) :=
        Real.rpow_le_rpow (abs_nonneg z) hz (by linarith)
      have h2 : |z| ^ (2 + δ) * |z| ^ (2 - δ) = z ^ 4 := by
        by_cases hz0 : z = 0
        · simp [hz0, Real.zero_rpow (by linarith : (2 + δ : ℝ) ≠ 0)]
        · rw [← Real.rpow_add (abs_pos.mpr hz0), show 2 + δ + (2 - δ) = (4 : ℝ) by ring,
            show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
            show |z| ^ 4 = (|z| ^ 2) ^ 2 by ring, sq_abs]
          ring
      have h2eq : (2 : ℝ) ^ (2 - δ) = 4 / 2 ^ δ := by
        rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_two]; norm_num
      calc z ^ 4 / 24 = |z| ^ (2 + δ) * |z| ^ (2 - δ) / 24 := by rw [h2]
        _ ≤ |z| ^ (2 + δ) * 2 ^ (2 - δ) / 24 := by gcongr
        _ = (1 / 6) * ((1 / 2 ^ δ) * |z| ^ (2 + δ)) := by rw [h2eq]; ring
        _ ≤ (1 / 2 ^ δ) * |z| ^ (2 + δ) := by
            have hnn : 0 ≤ (1 / 2 ^ δ) * |z| ^ (2 + δ) := by positivity
            linarith
    linarith
  · push Not at hz
    have h1 : Real.cos z ≤ 1 := Real.cos_le_one z
    have h2 : (1 : ℝ) ≤ (|z| / 2) ^ δ := by
      have : (1 : ℝ) ≤ |z| / 2 := by linarith
      exact Real.one_le_rpow this hδ0.le
    have h3 : z ^ 2 / 2 ≤ (1 / 2 ^ δ) * |z| ^ (2 + δ) := by
      have hpos : 0 < |z| := by linarith
      have hrw : (1 / 2 ^ δ) * |z| ^ (2 + δ) = |z| ^ 2 * (|z| / 2) ^ δ := by
        rw [Real.div_rpow hpos.le (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_add hpos, Real.rpow_two]
        ring
      rw [hrw, ← sq_abs z]
      nlinarith [sq_nonneg |z|]
    linarith

/-- Elementary bounds for `sin z - z`: `|sin z - z| ≤ z² / 2` and `|sin z - z| ≤ |z|³ / 6`. -/
lemma abs_sin_sub_le_sq_and_cube (z : ℝ) :
    |Real.sin z - z| ≤ z ^ 2 / 2 ∧ |Real.sin z - z| ≤ |z| ^ 3 / 6 := by
  suffices ∀ x : ℝ, 0 ≤ x → 0 ≤ x - Real.sin x ∧ x - Real.sin x ≤ x ^ 2 / 2 ∧
      x - Real.sin x ≤ x ^ 3 / 6 by
    rcases le_total 0 z with hz | hz
    · obtain ⟨h0, h2, h3⟩ := this z hz
      rw [abs_sub_comm, abs_of_nonneg h0, abs_of_nonneg hz]
      exact ⟨h2, h3⟩
    · obtain ⟨h0, h2, h3⟩ := this (-z) (neg_nonneg.mpr hz)
      have heq : |Real.sin z - z| = -z - Real.sin (-z) := by
        rw [Real.sin_neg, sub_neg_eq_add, abs_of_nonneg]
        · ring
        · rw [Real.sin_neg] at h0; linarith
      rw [heq, abs_of_nonpos hz]
      exact ⟨by simpa [neg_sq] using h2, h3⟩
  intro x hx
  refine ⟨by linarith [Real.sin_le hx], ?_, ?_⟩
  · have hd1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ t - 1 + Real.cos t := by
      intro t ht
      have hm : MonotoneOn (fun u ↦ u - 1 + Real.cos u) (Set.Ici 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun u _ ↦ ?_
        have hd : HasDerivAt (fun u ↦ u - 1 + Real.cos u) (1 - Real.sin u) u := by
          have hid : HasDerivAt (fun u : ℝ ↦ u) 1 u := hasDerivAt_id u
          convert (hid.fun_sub (hasDerivAt_const u 1)).fun_add (Real.hasDerivAt_cos u) using 1
          ring
        rw [hd.deriv]; linarith [Real.sin_le_one u]
      have := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr ht) ht
      simpa using this
    have hm2 : MonotoneOn (fun t ↦ t ^ 2 / 2 - (t - Real.sin t)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t ht ↦ ?_
      have hd : HasDerivAt (fun t ↦ t ^ 2 / 2 - (t - Real.sin t)) (t - 1 + Real.cos t) t := by
        have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
        have hb : HasDerivAt (fun t : ℝ ↦ t - Real.sin t) (1 - Real.cos t) t :=
          (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t)
        convert ha.fun_sub hb using 1; ring
      rw [hd.deriv]; exact hd1 t (Set.mem_Ici.mp (interior_subset ht))
    have := hm2 (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx) hx
    simp at this; linarith
  · have hm : MonotoneOn (fun t ↦ t ^ 3 / 6 - (t - Real.sin t)) (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ ↦ ?_
      have hd : HasDerivAt (fun t ↦ t ^ 3 / 6 - (t - Real.sin t))
          (t ^ 2 / 2 - 1 + Real.cos t) t := by
        have ha : HasDerivAt (fun t : ℝ ↦ t ^ 3 / 6) (t ^ 2 / 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 6 using 1; ring
        have hb : HasDerivAt (fun t : ℝ ↦ t - Real.sin t) (1 - Real.cos t) t :=
          (hasDerivAt_id t).fun_sub (Real.hasDerivAt_sin t)
        convert ha.fun_sub hb using 1; ring
      rw [hd.deriv]; linarith [one_sub_sq_div_two_le_cos t]
    have := hm (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx) hx
    simp at this; linarith

/-- **§6, Eq. (6) (p. 11):** For `0 < δ ≤ 1` and all `z ∈ ℝ`,
`|sin z - z| ≤ (1 / 2) * |z| ^ (2 + δ)`. -/
theorem abs_sin_sub_le_rpow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ) :
    |Real.sin z - z| ≤ (1 / 2) * |z| ^ (2 + δ) := by
  obtain ⟨hsq, hcube⟩ := abs_sin_sub_le_sq_and_cube z
  by_cases hz : |z| ≤ 1
  · by_cases hz0 : z = 0
    · simp [hz0, Real.zero_rpow (by linarith : (2 + δ : ℝ) ≠ 0)]
    · have hpos : 0 < |z| := abs_pos.mpr hz0
      have h1 : |z| ^ 3 ≤ |z| ^ (2 + δ) := by
        rw [show |z| ^ 3 = |z| ^ (3 : ℝ) by norm_cast]
        exact Real.rpow_le_rpow_of_exponent_ge hpos hz (by linarith)
      have hnn : 0 ≤ |z| ^ (2 + δ) := Real.rpow_nonneg (abs_nonneg z) _
      linarith
  · push Not at hz
    have h1 : z ^ 2 ≤ |z| ^ (2 + δ) := by
      rw [← sq_abs z, ← Real.rpow_two |z|]
      exact Real.rpow_le_rpow_of_exponent_le hz.le (by linarith)
    linarith

/-- **Complex characteristic-function Taylor bound from §6 Eqs. (5)–(6):**
For `0 < δ ≤ 1` and `z ∈ ℝ`,
`‖exp (I * z) - (1 + I * z - z² / 2)‖ ≤ 2 * |z| ^ (2 + δ)`. -/
theorem norm_cexp_I_mul_sub_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ) :
    ‖Complex.exp (Complex.I * z) - (1 + Complex.I * z - (z : ℂ) ^ 2 / 2)‖ ≤
      2 * |z| ^ (2 + δ) := by
  set w : ℂ := Complex.exp (Complex.I * z) - (1 + Complex.I * z - (z : ℂ) ^ 2 / 2)
  have hexp_re : (Complex.exp (Complex.I * z)).re = Real.cos z := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_re]
  have hexp_im : (Complex.exp (Complex.I * z)).im = Real.sin z := by
    rw [mul_comm, Complex.exp_ofReal_mul_I_im]
  have hre : w.re = Real.cos z - (1 - z ^ 2 / 2) := by
    have hzsq : ((z : ℂ) ^ 2 / 2).re = z ^ 2 / 2 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_re]
    simp only [w, Complex.sub_re, Complex.add_re, Complex.one_re, hzsq]
    rw [hexp_re]
    simp only [Complex.I_mul, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : w.im = Real.sin z - z := by
    have hzsq : ((z : ℂ) ^ 2 / 2).im = 0 := by
      rw [← Complex.ofReal_pow, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.ofReal_im]
    simp only [w, Complex.sub_im, Complex.add_im, Complex.one_im, hzsq]
    rw [hexp_im]
    simp only [Complex.I_mul, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hre_abs : |w.re| ≤ (1 / 2 ^ δ) * |z| ^ (2 + δ) := by
    rw [hre, abs_of_nonneg (by linarith [one_sub_sq_div_two_le_cos z])]
    linarith [cos_le_one_sub_sq_add_rpow hδ0 hδ1 z]
  have him_abs : |w.im| ≤ (1 / 2) * |z| ^ (2 + δ) := by
    rw [him]; exact abs_sin_sub_le_rpow hδ0 hδ1 z
  have h2δ : (1 : ℝ) ≤ (2 : ℝ) ^ δ := Real.one_le_rpow (by norm_num) hδ0.le
  have hinv : (1 : ℝ) / (2 : ℝ) ^ δ ≤ 1 := div_le_one_of_le₀ h2δ (by positivity)
  have hnorm : ‖w‖ ≤ |w.re| + |w.im| := Complex.norm_le_abs_re_add_abs_im w
  have hrp : 0 ≤ |z| ^ (2 + δ) := Real.rpow_nonneg (abs_nonneg z) _
  calc ‖w‖ ≤ (1 / (2 : ℝ) ^ δ) * |z| ^ (2 + δ) + (1 / 2) * |z| ^ (2 + δ) :=
        hnorm.trans (add_le_add hre_abs him_abs)
    _ ≤ 1 * |z| ^ (2 + δ) + (1 / 2) * |z| ^ (2 + δ) := by gcongr
    _ ≤ 2 * |z| ^ (2 + δ) := by linarith

/-! ## Characteristic-function convergence under Lyapunov's condition -/

/-- Telescoping bound for finite products in the closed unit disk. -/
lemma norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (u v : ι → ℂ)
    (hu : ∀ i ∈ s, ‖u i‖ ≤ 1) (hv : ∀ i ∈ s, ‖v i‖ ≤ 1) :
    ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ ≤ ∑ i ∈ s, ‖u i - v i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hsplit : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
        (u a - v a) * ∏ i ∈ s, u i + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
    rw [hsplit]
    have hpu : ‖∏ i ∈ s, u i‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun i _ ↦ norm_nonneg _)
        (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
    have hva : ‖v a‖ ≤ 1 := hv a (Finset.mem_insert_self a s)
    calc ‖(u a - v a) * ∏ i ∈ s, u i + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)‖
        ≤ ‖(u a - v a) * ∏ i ∈ s, u i‖ + ‖v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i)‖ :=
          norm_add_le _ _
      _ = ‖u a - v a‖ * ‖∏ i ∈ s, u i‖ + ‖v a‖ * ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ := by
          rw [norm_mul, norm_mul]
      _ ≤ ‖u a - v a‖ * 1 + 1 * ‖∏ i ∈ s, u i - ∏ i ∈ s, v i‖ := by gcongr
      _ ≤ ‖u a - v a‖ + ∑ i ∈ s, ‖u i - v i‖ := by
          have := ih (fun i hi ↦ hu i (Finset.mem_insert_of_mem hi))
            (fun i hi ↦ hv i (Finset.mem_insert_of_mem hi))
          linarith

/-- For `x ≥ 0`, `|exp (-x) - (1 - x)| ≤ x² / 2`. -/
lemma abs_exp_neg_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    |Real.exp (-x) - (1 - x)| ≤ x ^ 2 / 2 := by
  have hlo : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  rw [abs_of_nonneg (by linarith)]
  have hmono : MonotoneOn (fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - (1 - t))) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop) fun t _ ↦ ?_
    have hd : HasDerivAt (fun t ↦ t ^ 2 / 2 - (Real.exp (-t) - (1 - t)))
        (t + Real.exp (-t) - 1) t := by
      have ha : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) t t := by
        convert (hasDerivAt_pow 2 t).div_const 2 using 1; ring
      have hb : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-Real.exp (-t)) t := by
        have h1 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (Real.exp (-t) * (-1)) t :=
          HasDerivAt.comp t (Real.hasDerivAt_exp (-t)) (hasDerivAt_neg t)
        convert h1 using 1; ring
      have hc : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) t := by
        have hid : HasDerivAt (fun t : ℝ ↦ t) 1 t := hasDerivAt_id t
        convert (hasDerivAt_const t (1 : ℝ)).fun_sub hid using 1; ring
      convert ha.fun_sub (hb.fun_sub hc) using 1; ring
    rw [hd.deriv]
    linarith [Real.add_one_le_exp (-t)]
  have := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (Set.mem_Ici.mpr hx) hx
  simp at this
  linarith

/-- Single-factor characteristic-function approximation bound using §6 Eqs. (5)–(6). -/
lemma norm_charFun_sub_quad_le [IsProbabilityMeasure μ] {Z : Ω → ℝ}
    (hZ : AEMeasurable Z μ) (hmean : ∫ ω, Z ω ∂μ = 0) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hi : Integrable (fun ω ↦ |Z ω| ^ (2 + δ)) μ) (s : ℝ) :
    ‖charFun (μ.map Z) s - (1 - (s ^ 2 * (∫ ω, Z ω ^ 2 ∂μ) / 2 : ℝ) : ℂ)‖ ≤
      2 * |s| ^ (2 + δ) * ∫ ω, |Z ω| ^ (2 + δ) ∂μ := by
  have h1int : Integrable Z μ := by
    have h1 := integrable_rpow_of_le hZ zero_le_one (by linarith) hi
    exact ⟨hZ.aestronglyMeasurable, by
      simpa [Real.rpow_one, hasFiniteIntegral_iff_norm] using h1.hasFiniteIntegral⟩
  have h2int : Integrable (fun ω ↦ Z ω ^ 2) μ := by
    have h2 := integrable_rpow_of_le hZ (by norm_num) (by linarith : (2 : ℝ) ≤ 2 + δ) hi
    simpa only [Real.rpow_two, sq_abs] using h2
  have hcf : charFun (μ.map Z) s = ∫ ω, Complex.exp (Complex.I * (s * Z ω : ℝ)) ∂μ := by
    rw [charFun_apply_real, integral_map hZ (by fun_prop)]
    congr 1; ext ω; congr 1; push_cast; ring
  have hb_int : Integrable (fun ω ↦ Complex.I * ((s * Z ω : ℝ) : ℂ)) μ := by
    have : (fun ω ↦ Complex.I * ((s * Z ω : ℝ) : ℂ)) =
        fun ω ↦ (Complex.I * (s : ℂ)) * (Z ω : ℂ) := by ext ω; push_cast; ring
    rw [this]; exact (h1int.ofReal).const_mul _
  have hc_int : Integrable (fun ω ↦ ((s * Z ω : ℝ) : ℂ) ^ 2 / 2) μ := by
    have : (fun ω ↦ ((s * Z ω : ℝ) : ℂ) ^ 2 / 2) =
        fun ω ↦ ((s : ℂ) ^ 2 / 2) * ((Z ω ^ 2 : ℝ) : ℂ) := by ext ω; push_cast; ring
    rw [this]; exact (h2int.ofReal).const_mul _
  have hab_int : Integrable (fun ω ↦ (1 : ℂ) + Complex.I * ((s * Z ω : ℝ) : ℂ)) μ :=
    (integrable_const (1 : ℂ)).add hb_int
  have hpoly_int : Integrable (fun ω ↦ (1 : ℂ) + Complex.I * ((s * Z ω : ℝ) : ℂ) -
      ((s * Z ω : ℝ) : ℂ) ^ 2 / 2) μ :=
    hab_int.sub hc_int
  have hexp_int : Integrable (fun ω ↦ Complex.exp (Complex.I * (s * Z ω : ℝ))) μ := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun ω ↦ ?_)
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hpoly_val : ∫ ω, ((1 : ℂ) + Complex.I * ((s * Z ω : ℝ) : ℂ) -
      ((s * Z ω : ℝ) : ℂ) ^ 2 / 2) ∂μ =
      (1 - (s ^ 2 * (∫ ω, Z ω ^ 2 ∂μ) / 2 : ℝ) : ℂ) := by
    have hzero : ∫ ω, Complex.I * ((s * Z ω : ℝ) : ℂ) ∂μ = 0 := by
      have : (fun ω ↦ Complex.I * ((s * Z ω : ℝ) : ℂ)) =
          fun ω ↦ (Complex.I * (s : ℂ)) * (Z ω : ℂ) := by ext ω; push_cast; ring
      have hof : ∫ ω, (Z ω : ℂ) ∂μ = ((∫ ω, Z ω ∂μ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm h1int
      rw [this, integral_const_mul, hof, hmean, Complex.ofReal_zero, mul_zero]
    have h1 : ∫ ω, ((1 : ℂ) + Complex.I * ((s * Z ω : ℝ) : ℂ)) ∂μ = 1 := by
      rw [integral_add (integrable_const (1 : ℂ)) hb_int, hzero, add_zero, integral_const]
      simp
    have h2 : ∫ ω, ((s * Z ω : ℝ) : ℂ) ^ 2 / 2 ∂μ =
        ((s ^ 2 * (∫ ω, Z ω ^ 2 ∂μ) / 2 : ℝ) : ℂ) := by
      have : (fun ω ↦ ((s * Z ω : ℝ) : ℂ) ^ 2 / 2) =
          fun ω ↦ ((s : ℂ) ^ 2 / 2) * ((Z ω ^ 2 : ℝ) : ℂ) := by ext ω; push_cast; ring
      have hof : ∫ ω, ((Z ω ^ 2 : ℝ) : ℂ) ∂μ = ((∫ ω, Z ω ^ 2 ∂μ : ℝ) : ℂ) :=
        Complex.ofRealCLM.integral_comp_comm h2int
      rw [this, integral_const_mul, hof]
      push_cast; ring
    rw [integral_sub hab_int hc_int, h1, h2]
  rw [hcf, ← hpoly_val, ← integral_sub hexp_int hpoly_int]
  calc ‖∫ ω, (Complex.exp (Complex.I * (s * Z ω : ℝ)) -
        ((1 : ℂ) + Complex.I * (s * Z ω : ℝ) - ((s * Z ω : ℝ) : ℂ) ^ 2 / 2)) ∂μ‖
      ≤ ∫ ω, ‖Complex.exp (Complex.I * (s * Z ω : ℝ)) -
        ((1 : ℂ) + Complex.I * (s * Z ω : ℝ) - ((s * Z ω : ℝ) : ℂ) ^ 2 / 2)‖ ∂μ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ ω, 2 * |s * Z ω| ^ (2 + δ) ∂μ := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          ?_ (Eventually.of_forall fun ω ↦ norm_cexp_I_mul_sub_le hδ0 hδ1 (s * Z ω))
        have : (fun ω ↦ 2 * |s * Z ω| ^ (2 + δ)) =
            fun ω ↦ (2 * |s| ^ (2 + δ)) * |Z ω| ^ (2 + δ) := by
          ext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg s) (abs_nonneg (Z ω))]; ring
        rw [this]
        exact hi.const_mul _
    _ = 2 * |s| ^ (2 + δ) * ∫ ω, |Z ω| ^ (2 + δ) ∂μ := by
        have : (fun ω ↦ 2 * |s * Z ω| ^ (2 + δ)) =
            fun ω ↦ (2 * |s| ^ (2 + δ)) * |Z ω| ^ (2 + δ) := by
          ext ω; rw [abs_mul, Real.mul_rpow (abs_nonneg s) (abs_nonneg (Z ω))]; ring
        rw [this, integral_const_mul]

/-- **Characteristic-function convergence under Lyapunov's condition.**
If `X_0, X_1, …` are independent with finite `(2 + δ)`-th central moments, eventually positive
sum of variances `A_n`, and `D_n² / A_n^(2 + δ) → 0`, then the characteristic function of
`normSum μ X n = (∑_{i < n} (X_i - α_i)) / √(2 A_n)` converges pointwise to the characteristic
function of `gaussianReal 0 (1 / 2)`, namely `exp (-t² / 4)`. -/
theorem lyapunov_charFun_tendsto [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n ↦ charFun (μ.map (normSum μ X n)) t) atTop
      (𝓝 (charFun (gaussianReal 0 (1 / 2 : ℝ≥0)) t)) := by
  set δ' : ℝ := min δ 1
  have hδ'0 : 0 < δ' := lt_min hδ zero_lt_one
  have hδ'1 : δ' ≤ 1 := min_le_right δ 1
  have hδ'le : δ' ≤ δ := min_le_left δ 1
  have hd' : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ')) μ := fun i ↦
    integrable_rpow_of_le ((hX i).sub_const _) (by linarith) (by linarith) (hd i)
  have hL' : Tendsto (lyapunovRatio μ X δ') atTop (𝓝 0) :=
    lyapunov_condition_mono μ hX hδ'0 hδ'le hd hA hL
  set Z : ℕ → Ω → ℝ := fun i ω ↦ X i ω - ∫ ω', X i ω' ∂μ
  have hZmeas : ∀ i, AEMeasurable (Z i) μ := fun i ↦ (hX i).sub_const _
  have hindepZ : iIndepFun Z μ :=
    hindep.comp (fun i x ↦ x - ∫ ω', X i ω' ∂μ) (fun _ ↦ by fun_prop)
  have hZmean : ∀ i, ∫ ω, Z i ω ∂μ = 0 := by
    intro i
    have h1 := integrable_rpow_of_le (hZmeas i) zero_le_one (by linarith : (1 : ℝ) ≤ 2 + δ') (hd' i)
    have hZint : Integrable (Z i) μ := ⟨(hZmeas i).aestronglyMeasurable, by
      simpa [Real.rpow_one, hasFiniteIntegral_iff_norm] using h1.hasFiniteIntegral⟩
    have hXint : Integrable (X i) μ := by
      have : X i = fun ω ↦ Z i ω + ∫ ω', X i ω' ∂μ := by ext ω; simp [Z]
      rw [this]; exact hZint.add (integrable_const _)
    simp [Z, integral_sub hXint (integrable_const _)]
  have htarget : charFun (gaussianReal 0 (1 / 2 : ℝ≥0)) t = Complex.exp (-(t : ℂ) ^ 2 / 4) := by
    rw [charFun_gaussianReal]
    congr 1; push_cast; ring
  rw [htarget, Metric.tendsto_nhds]
  intro ε hε
  have hterm1 : Tendsto (fun n ↦ 2 * |t| ^ (2 + δ') * Real.sqrt (lyapunovRatio μ X δ' n))
      atTop (𝓝 0) := by
    have hsq : Tendsto (fun n ↦ Real.sqrt (lyapunovRatio μ X δ' n)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using Real.continuous_sqrt.tendsto 0 |>.comp hL'
    simpa using hsq.const_mul (2 * |t| ^ (2 + δ'))
  have hterm2 : Tendsto (fun n ↦ (t ^ 4 / 32) * (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ')))
      atTop (𝓝 0) := by
    have hp : Tendsto (fun n ↦ (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ'))) atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (1 / (2 + δ')) = 0 := Real.zero_rpow (by positivity)
      rw [← h0]
      exact (Real.continuous_rpow_const (by positivity)).tendsto 0 |>.comp hL'
    simpa using hp.const_mul (t ^ 4 / 32)
  have hsum_tendsto : Tendsto (fun n ↦ 2 * |t| ^ (2 + δ') * Real.sqrt (lyapunovRatio μ X δ' n) +
      (t ^ 4 / 32) * (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ'))) atTop (𝓝 0) := by
    simpa using hterm1.add hterm2
  filter_upwards [hA, hsum_tendsto.eventually (gt_mem_nhds hε)] with n hn hlt
  rw [dist_eq_norm]
  set A := sumVar μ X n
  set s : ℝ := (√(2 * A))⁻¹ * t
  have hcf_prod : charFun (μ.map (normSum μ X n)) t =
      ∏ i ∈ range n, charFun (μ.map (Z i)) s := by
    have hnormSum : normSum μ X n = fun ω ↦ (√(2 * A))⁻¹ * ∑ i ∈ range n, Z i ω := by
      ext ω; simp [normSum, Z, A, div_eq_inv_mul]
    rw [hnormSum, charFun_map_mul_comp (Finset.aemeasurable_fun_sum _ fun i _ ↦ hZmeas i),
      (hindepZ.restrict _).charFun_map_fun_finsetSum_eq_prod (fun i _ ↦ hZmeas i),
      Finset.prod_apply]
  have hexp_prod : Complex.exp (-(t : ℂ) ^ 2 / 4) =
      ∏ i ∈ range n, Complex.exp (-((s ^ 2 * varTerm μ X i / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_sum]
    congr 1
    have hsum_eq : ∑ i ∈ range n, -((s ^ 2 * varTerm μ X i / 2 : ℝ) : ℂ) =
        -((s ^ 2 * A / 2 : ℝ) : ℂ) := by
      rw [Finset.sum_neg_distrib]
      congr 1
      rw [← Complex.ofReal_sum, ← Finset.sum_div, ← Finset.mul_sum]; rfl
    rw [hsum_eq]
    have hsqA : s ^ 2 * A / 2 = t ^ 2 / 4 := by
      dsimp only [s]
      rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith)]
      field_simp [hn.ne']; ring
    rw [hsqA]; push_cast; ring
  rw [hcf_prod, hexp_prod]
  have hu : ∀ i ∈ range n, ‖charFun (μ.map (Z i)) s‖ ≤ 1 := fun i _ ↦
    norm_charFun_le_one s
  have hv : ∀ i ∈ range n, ‖Complex.exp (-((s ^ 2 * varTerm μ X i / 2 : ℝ) : ℂ))‖ ≤ 1 := by
    intro i _
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
    exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by have := varTerm_nonneg μ X i; positivity))
  have htele := norm_prod_sub_prod_le (range n) (fun i ↦ charFun (μ.map (Z i)) s)
    (fun i ↦ Complex.exp (-((s ^ 2 * varTerm μ X i / 2 : ℝ) : ℂ))) hu hv
  have hpiece : ∀ i ∈ range n,
      ‖charFun (μ.map (Z i)) s - Complex.exp (-((s ^ 2 * varTerm μ X i / 2 : ℝ) : ℂ))‖ ≤
        2 * |s| ^ (2 + δ') * momentTerm μ X δ' i +
          (s ^ 2 * varTerm μ X i / 2) ^ 2 / 2 := by
    intro i _
    set xi : ℝ := s ^ 2 * varTerm μ X i / 2
    have hxi : 0 ≤ xi := by have := varTerm_nonneg μ X i; positivity
    have h1 := norm_charFun_sub_quad_le μ (hZmeas i) (hZmean i) hδ'0 hδ'1 (hd' i) s
    have h2 : ‖((1 - xi : ℝ) : ℂ) - Complex.exp (-(xi : ℂ))‖ ≤ xi ^ 2 / 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_sub_comm]
      exact abs_exp_neg_sub_one_sub_le hxi
    have htri := norm_sub_le_norm_sub_add_norm_sub (charFun (μ.map (Z i)) s)
      ((1 - xi : ℝ) : ℂ) (Complex.exp (-(xi : ℂ)))
    have h1' : ‖charFun (μ.map (Z i)) s - ((1 - xi : ℝ) : ℂ)‖ ≤
        2 * |s| ^ (2 + δ') * momentTerm μ X δ' i := by
      simpa only [xi, Complex.ofReal_sub, Complex.ofReal_one, varTerm, momentTerm, Z] using h1
    exact htri.trans (add_le_add h1' h2)
  have hsum1 : ∑ i ∈ range n, 2 * |s| ^ (2 + δ') * momentTerm μ X δ' i ≤
      2 * |t| ^ (2 + δ') * Real.sqrt (lyapunovRatio μ X δ' n) := by
    rw [← Finset.mul_sum]
    change 2 * |s| ^ (2 + δ') * sumMoment μ X δ' n ≤ _
    have hs_abs : |s| ≤ |t| / Real.sqrt A := by
      dsimp only [s]
      rw [abs_mul, abs_inv, abs_of_pos (Real.sqrt_pos.mpr (by linarith)), div_eq_inv_mul]
      gcongr
      linarith
    have hspow : |s| ^ (2 + δ') ≤ |t| ^ (2 + δ') / Real.sqrt (A ^ (2 + δ')) := by
      have h1 : |s| ^ (2 + δ') ≤ (|t| / Real.sqrt A) ^ (2 + δ') :=
        Real.rpow_le_rpow (abs_nonneg s) hs_abs (by linarith)
      rw [Real.div_rpow (abs_nonneg t) (Real.sqrt_nonneg A), Real.sqrt_eq_rpow,
        ← Real.rpow_mul hn.le] at h1
      rwa [Real.sqrt_eq_rpow (A ^ (2 + δ')), ← Real.rpow_mul hn.le, mul_comm (2 + δ')]
    have hsqrt_L : Real.sqrt (lyapunovRatio μ X δ' n) =
        sumMoment μ X δ' n / Real.sqrt (A ^ (2 + δ')) := by
      rw [lyapunovRatio, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (sumMoment_nonneg μ X δ' n)]
    rw [hsqrt_L]
    calc 2 * |s| ^ (2 + δ') * sumMoment μ X δ' n
        ≤ 2 * (|t| ^ (2 + δ') / Real.sqrt (A ^ (2 + δ'))) * sumMoment μ X δ' n := by
          have := sumMoment_nonneg μ X δ' n; gcongr
      _ = 2 * |t| ^ (2 + δ') * (sumMoment μ X δ' n / Real.sqrt (A ^ (2 + δ'))) := by ring
  have hsum2 : ∑ i ∈ range n, (s ^ 2 * varTerm μ X i / 2) ^ 2 / 2 ≤
      (t ^ 4 / 32) * (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ')) := by
    have hs4 : s ^ 4 = t ^ 4 / (4 * A ^ 2) := by
      dsimp only [s]
      have : s ^ 4 = (s ^ 2) ^ 2 := by ring
      rw [this, mul_pow, inv_pow, Real.sq_sqrt (by linarith)]
      field_simp [hn.ne']; ring
    have hterm_rw : ∀ i ∈ range n, (s ^ 2 * varTerm μ X i / 2) ^ 2 / 2 =
        (t ^ 4 / 32) * ((varTerm μ X i / A) * (varTerm μ X i / A)) := by
      intro i _
      have : (s ^ 2 * varTerm μ X i / 2) ^ 2 / 2 = (s ^ 4 / 8) * (varTerm μ X i) ^ 2 := by ring
      rw [this, hs4]; field_simp [hn.ne']; ring
    rw [Finset.sum_congr rfl hterm_rw, ← Finset.mul_sum]
    have hsum_sq : ∑ i ∈ range n, (varTerm μ X i / A) * (varTerm μ X i / A) ≤
        (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ')) := by
      calc ∑ i ∈ range n, (varTerm μ X i / A) * (varTerm μ X i / A)
          ≤ ∑ i ∈ range n, (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ')) * (varTerm μ X i / A) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            exact mul_le_mul_of_nonneg_right
              (var_div_sum_le μ hX hδ'0 hd' (Finset.mem_range.mp hi) hn)
              (div_nonneg (varTerm_nonneg μ X i) hn.le)
        _ = (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ')) * ((∑ i ∈ range n, varTerm μ X i) / A) := by
            rw [← Finset.mul_sum, ← Finset.sum_div]
        _ = (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ')) := by
            change _ * (A / A) = _; rw [div_self hn.ne', mul_one]
    exact mul_le_mul_of_nonneg_left hsum_sq (by positivity)
  calc ‖∏ i ∈ range n, charFun (μ.map (Z i)) s -
        ∏ i ∈ range n, Complex.exp (-((s ^ 2 * varTerm μ X i / 2 : ℝ) : ℂ))‖
      ≤ ∑ i ∈ range n,
          ‖charFun (μ.map (Z i)) s - Complex.exp (-((s ^ 2 * varTerm μ X i / 2 : ℝ) : ℂ))‖ :=
        htele
    _ ≤ ∑ i ∈ range n, (2 * |s| ^ (2 + δ') * momentTerm μ X δ' i +
          (s ^ 2 * varTerm μ X i / 2) ^ 2 / 2) := Finset.sum_le_sum hpiece
    _ = (∑ i ∈ range n, 2 * |s| ^ (2 + δ') * momentTerm μ X δ' i) +
          (∑ i ∈ range n, (s ^ 2 * varTerm μ X i / 2) ^ 2 / 2) := Finset.sum_add_distrib
    _ ≤ 2 * |t| ^ (2 + δ') * Real.sqrt (lyapunovRatio μ X δ' n) +
          (t ^ 4 / 32) * (lyapunovRatio μ X δ' n) ^ (1 / (2 + δ')) := add_le_add hsum1 hsum2
    _ < ε := hlt

/-! ## §2 (p. 3): Lyapunov's Central Limit Theorem (weak, interval, and uniform forms) -/

/-- Helper: density of `gaussianReal 0 (1 / 2)` is `(√π)⁻¹ * exp (-z²)`. -/
lemma gaussianPDFReal_zero_half (z : ℝ) :
    gaussianPDFReal 0 (1 / 2 : ℝ≥0) z = (√π)⁻¹ * Real.exp (-z ^ 2) := by
  have h12 : ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
  simp only [gaussianPDFReal, sub_zero, h12]
  congr 1
  · congr 2; ring
  · congr 1; ring

/-- Helper: `(gaussianReal 0 (1 / 2)).real (Set.Ioo z₁ z₂) = (√π)⁻¹ * ∫ z in z₁..z₂, exp (-z²)`. -/
lemma gaussianReal_half_Ioo {z₁ z₂ : ℝ} (hz : z₁ ≤ z₂) :
    (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Ioo z₁ z₂) =
      (√π)⁻¹ * ∫ z in z₁..z₂, Real.exp (-z ^ 2) := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [Measure.real, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  simp_rw [gaussianPDFReal_zero_half, integral_const_mul]
  rw [intervalIntegral.integral_of_le hz, MeasureTheory.integral_Ioc_eq_integral_Ioo]

/-- Helper: `z ↦ (gaussianReal 0 (1 / 2)).real (Set.Iic z)` is 1-Lipschitz. -/
lemma gaussianReal_half_Iic_sub_le {x y : ℝ} (hxy : x ≤ y) :
    (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iic y) -
      (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Iic x) ≤ y - x := by
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  set γ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  have hdiff : γ.real (Set.Iic y) - γ.real (Set.Iic x) = γ.real (Set.Ioc x y) := by
    have hU : Set.Iic y = Set.Iic x ∪ Set.Ioc x y := (Set.Iic_union_Ioc_eq_Iic hxy).symm
    have hdisj : Disjoint (Set.Iic x) (Set.Ioc x y) := Set.disjoint_left.mpr fun z h1 h2 ↦
      not_lt_of_ge (Set.mem_Iic.mp h1) h2.1
    rw [hU, measureReal_union hdisj measurableSet_Ioc]; ring
  rw [hdiff, Measure.real, gaussianReal_apply_eq_integral 0 hv,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  simp_rw [gaussianPDFReal_zero_half]
  have hle : ∫ z in Set.Ioc x y, (√π)⁻¹ * Real.exp (-z ^ 2) ≤ ∫ _ in Set.Ioc x y, (1 : ℝ) := by
    refine setIntegral_mono_on ?_ (integrableOn_const (by simp)) measurableSet_Ioc fun z _ ↦ ?_
    · exact ((integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)).congr
        (Eventually.of_forall gaussianPDFReal_zero_half)).integrableOn
    · have hpi : (1 : ℝ) ≤ √π := by
        rw [Real.le_sqrt (by norm_num) Real.pi_pos.le]; linarith [Real.two_le_pi]
      have h1 : (√π)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpi
      have h2 : Real.exp (-z ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.exp_pos (-z ^ 2)]
  calc ∫ z in Set.Ioc x y, (√π)⁻¹ * Real.exp (-z ^ 2)
      ≤ ∫ _ in Set.Ioc x y, (1 : ℝ) := hle
    _ = y - x := by simp [Real.volume_real_Ioc_of_le hxy]

/-- **§2, Weak convergence form of Lyapunov's CLT:**
Under Lyapunov's condition, the pushforward probability measures of `normSum μ X n` converge
weakly to `gaussianReal 0 (1 / 2)`. -/
theorem lyapunov_clt_tendsto_probabilityMeasure [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0)) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨μ.map (normSum μ X n), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 (1 / 2 : ℝ≥0), inferInstance⟩) := by
  refine ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ ?_
  simpa only [ProbabilityMeasure.coe_mk] using lyapunov_charFun_tendsto μ hindep hX hδ hd hA hL t

/-- **§2, `TendstoInDistribution` form of Lyapunov's CLT.** -/
theorem lyapunov_clt_tendstoInDistribution [IsProbabilityMeasure μ]
    {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'} [IsProbabilityMeasure μ']
    {X : ℕ → Ω → ℝ} {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 (1 / 2 : ℝ≥0)) μ')
    (hindep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0)) :
    TendstoInDistribution (normSum μ X) atTop Z (fun _ ↦ μ) μ' where
  forall_aemeasurable n :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).sub_const _).div_const _
  aemeasurable_limit := hZ.aemeasurable
  tendsto := by
    have h := lyapunov_clt_tendsto_probabilityMeasure μ hindep hX hδ hd hA hL
    simpa [hZ.map_eq] using h

/-- **§2 (p. 3), Pointwise interval form of Lyapunov's CLT:**
For any `z₁ < z₂`,
`P(z₁ < (∑_{i < n} (x_i - α_i)) / √(2 A_n) < z₂) → (1 / √π) ∫_{z₁}^{z₂} e^{-z²} dz`. -/
theorem lyapunov_clt_interval [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0))
    {z₁ z₂ : ℝ} (hz : z₁ < z₂) :
    Tendsto (fun n ↦ μ.real {ω | z₁ < normSum μ X n ω ∧ normSum μ X n ω < z₂})
      atTop (𝓝 ((√π)⁻¹ * ∫ z in z₁..z₂, Real.exp (-z ^ 2))) := by
  have hweak := lyapunov_clt_tendsto_probabilityMeasure μ hindep hX hδ hd hA hL
  set P : ℕ → ProbabilityMeasure ℝ := fun n ↦ ⟨μ.map (normSum μ X n), inferInstance⟩
  set Q : ProbabilityMeasure ℝ := ⟨gaussianReal 0 (1 / 2 : ℝ≥0), inferInstance⟩
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have : NullSingletonClass (gaussianReal 0 (1 / 2 : ℝ≥0)) := nullSingletonClass_gaussianReal hv
  have hfront : (gaussianReal 0 (1 / 2 : ℝ≥0)) (frontier (Set.Ioo z₁ z₂)) = 0 := by
    rw [frontier_Ioo hz]
    exact measure_union_null (measure_singleton z₁) (measure_singleton z₂)
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (μs := P) (μ := Q)
    hweak (E := Set.Ioo z₁ z₂) (by simp only [Q, ProbabilityMeasure.mk_apply]; rw [hfront]; simp)
  have hreal : Tendsto (fun n ↦ (P n (Set.Ioo z₁ z₂) : ℝ)) atTop (𝓝 (Q (Set.Ioo z₁ z₂) : ℝ)) :=
    (NNReal.continuous_coe.tendsto _).comp hport
  rw [← gaussianReal_half_Ioo hz.le]
  convert hreal using 1
  · ext n
    rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]
    have hm : AEMeasurable (normSum μ X n) μ :=
      (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).sub_const _).div_const _
    rw [show (P n : Measure ℝ) = μ.map (normSum μ X n) from rfl,
      Measure.real, Measure.real, Measure.map_apply_of_aemeasurable hm measurableSet_Ioo]
    rfl
  · rw [← ProbabilityMeasure.measureReal_eq_coe_coeFn]; rfl

/-- Helper: for an atomless probability measure `γ` on `ℝ`, `γ.real (Iio x) = γ.real (Iic x)`. -/
lemma measureReal_Iio_eq_Iic {γ : Measure ℝ} [IsFiniteMeasure γ] [NullSingletonClass γ] (x : ℝ) :
    γ.real (Set.Iio x) = γ.real (Set.Iic x) := by
  have hU : Set.Iic x = Set.Iio x ∪ {x} := (Set.Iio_union_right (a := x)).symm
  have hdisj : Disjoint (Set.Iio x) {x} := Set.disjoint_singleton_right.mpr (lt_irrefl x)
  rw [hU, measureReal_union hdisj (measurableSet_singleton x)]
  simp only [Measure.real, measure_singleton x, ENNReal.toReal_zero, add_zero]

/-- Helper (Pólya-type uniformity for the Gaussian limit): if `P_n → gaussianReal 0 (1/2)` weakly,
then `P_n(Ioo z₁ z₂) → γ(Ioo z₁ z₂)` uniformly over all `z₁ < z₂`. -/
lemma tendsto_uniform_Ioo_gaussian_half {P : ℕ → ProbabilityMeasure ℝ}
    (hweak : Tendsto P atTop (𝓝 ⟨gaussianReal 0 (1 / 2 : ℝ≥0), inferInstance⟩))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z₁ z₂ : ℝ, z₁ < z₂ →
      |(P n : Measure ℝ).real (Set.Ioo z₁ z₂) -
        (gaussianReal 0 (1 / 2 : ℝ≥0)).real (Set.Ioo z₁ z₂)| < ε := by
  set γ : Measure ℝ := gaussianReal 0 (1 / 2 : ℝ≥0)
  set Q : ProbabilityMeasure ℝ := ⟨γ, inferInstance⟩
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have : NullSingletonClass γ := nullSingletonClass_gaussianReal hv
  have hbot : Tendsto (fun x : ℝ ↦ γ.real (Set.Iic x)) atBot (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (μ := γ) (s := fun k : ℕ ↦ Set.Iic (-(k : ℝ)))
      (fun k ↦ measurableSet_Iic.nullMeasurableSet)
      (fun i j hij ↦ Set.Iic_subset_Iic.mpr (by simp [hij])) ⟨0, measure_ne_top γ _⟩
    have hempty : ⋂ k : ℕ, Set.Iic (-(k : ℝ)) = ∅ := by
      ext x; simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall]
      obtain ⟨k, hk⟩ := exists_nat_gt (-x)
      exact ⟨k, by linarith⟩
    rw [hempty, measure_empty] at h1
    have h1r : Tendsto (fun k : ℕ ↦ γ.real (Set.Iic (-(k : ℝ)))) atTop (𝓝 0) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨k, hk⟩ := (h1r.eventually (gt_mem_nhds hr)).exists
    refine eventually_atBot.mpr ⟨-(k : ℝ), fun x hx ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
    exact (measureReal_mono (Set.Iic_subset_Iic.mpr hx)).trans_lt hk
  have htop : Tendsto (fun x : ℝ ↦ γ.real (Set.Iic x)) atTop (𝓝 1) := by
    have h1 := tendsto_measure_iUnion_atTop (μ := γ) (s := fun k : ℕ ↦ Set.Iic (k : ℝ))
      (fun i j hij ↦ Set.Iic_subset_Iic.mpr (by exact_mod_cast hij))
    have huniv : ⋃ k : ℕ, Set.Iic (k : ℝ) = Set.univ := by
      ext x; simp only [Set.mem_iUnion, Set.mem_Iic, Set.mem_univ, iff_true]
      exact exists_nat_ge x
    rw [huniv, measure_univ] at h1
    have h1r : Tendsto (fun k : ℕ ↦ γ.real (Set.Iic (k : ℝ))) atTop (𝓝 1) := by
      simpa [Measure.real, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
    rw [Metric.tendsto_nhds]
    intro r hr
    obtain ⟨k, hk⟩ := (h1r.eventually (lt_mem_nhds (sub_lt_self 1 hr))).exists
    refine eventually_atTop.mpr ⟨(k : ℝ), fun x hx ↦ ?_⟩
    rw [Real.dist_eq, abs_sub_comm,
      abs_of_nonneg (by linarith [measureReal_le_one (μ := γ) (s := Set.Iic x)])]
    have hmono : γ.real (Set.Iic (k : ℝ)) ≤ γ.real (Set.Iic x) :=
      measureReal_mono (Set.Iic_subset_Iic.mpr hx)
    linarith
  obtain ⟨a, ha⟩ := (hbot.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 8 by linarith))).exists
  obtain ⟨b', hb'⟩ := (htop.eventually (lt_mem_nhds (show 1 - ε / 8 < (1 : ℝ) by linarith))).exists
  set b : ℝ := max b' (a + 1)
  have hab : a < b := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hb : 1 - ε / 8 < γ.real (Set.Iic b) :=
    hb'.trans_le (measureReal_mono (Set.Iic_subset_Iic.mpr (le_max_left _ _)))
  obtain ⟨K, hK⟩ := exists_nat_gt ((b - a) / (ε / 8))
  have hKpos : 0 < K := by
    by_contra h0; push Not at h0
    have hK0 : K = 0 := Nat.le_zero.mp h0
    have : 0 < (b - a) / (ε / 8) := div_pos (by linarith) (by linarith)
    rw [hK0] at hK; norm_num at hK; linarith
  have hstep : (b - a) / (K : ℝ) < ε / 8 := by
    rw [div_lt_iff₀ (Nat.cast_pos.mpr hKpos)]
    have := (div_lt_iff₀ (show (0 : ℝ) < ε / 8 by linarith)).mp hK
    linarith
  set t : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((b - a) / (K : ℝ))
  have ht0 : t 0 = a := by simp [t]
  have htK : t K = b := by
    dsimp only [t]; field_simp [(Nat.cast_pos.mpr hKpos).ne']; ring
  have hconv_Iic : ∀ k, Tendsto (fun n ↦ (P n : Measure ℝ).real (Set.Iic (t k))) atTop
      (𝓝 (γ.real (Set.Iic (t k)))) := by
    intro k
    have hfr : γ (frontier (Set.Iic (t k))) = 0 := by
      rw [frontier_Iic]; exact measure_singleton _
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (μs := P) (μ := Q)
      hweak (E := Set.Iic (t k)) (by simp only [Q, ProbabilityMeasure.mk_apply]; rw [hfr]; simp)
    have hcoe := (NNReal.continuous_coe.tendsto _).comp hp
    have hQ : (Q : Measure ℝ) = γ := rfl
    simpa only [Function.comp_def, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, hQ] using hcoe
  have hconv_Iio : ∀ k, Tendsto (fun n ↦ (P n : Measure ℝ).real (Set.Iio (t k))) atTop
      (𝓝 (γ.real (Set.Iic (t k)))) := by
    intro k
    have hfr : γ (frontier (Set.Iio (t k))) = 0 := by
      rw [frontier_Iio]; exact measure_singleton _
    have hp := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto (μs := P) (μ := Q)
      hweak (E := Set.Iio (t k)) (by simp only [Q, ProbabilityMeasure.mk_apply]; rw [hfr]; simp)
    rw [← measureReal_Iio_eq_Iic (γ := γ)]
    have hcoe := (NNReal.continuous_coe.tendsto _).comp hp
    have hQ : (Q : Measure ℝ) = γ := rfl
    simpa only [Function.comp_def, ← ProbabilityMeasure.measureReal_eq_coe_coeFn, hQ] using hcoe
  have hgrid : ∀ᶠ n in atTop, ∀ k ∈ range (K + 1),
      |(P n : Measure ℝ).real (Set.Iic (t k)) - γ.real (Set.Iic (t k))| < ε / 8 ∧
      |(P n : Measure ℝ).real (Set.Iio (t k)) - γ.real (Set.Iic (t k))| < ε / 8 := by
    rw [Filter.eventually_all_finset]
    intro k _
    have h1 := (Metric.tendsto_nhds.mp (hconv_Iic k)) (ε / 8) (by linarith)
    have h2 := (Metric.tendsto_nhds.mp (hconv_Iio k)) (ε / 8) (by linarith)
    filter_upwards [h1, h2] with n hn1 hn2
    exact ⟨by rwa [Real.dist_eq] at hn1, by rwa [Real.dist_eq] at hn2⟩
  filter_upwards [hgrid] with n hn
  have hunif : ∀ x : ℝ,
      |(P n : Measure ℝ).real (Set.Iic x) - γ.real (Set.Iic x)| < ε / 2 ∧
      |(P n : Measure ℝ).real (Set.Iio x) - γ.real (Set.Iic x)| < ε / 2 := by
    intro x
    have h0 := hn 0 (Finset.mem_range.mpr (Nat.zero_lt_succ K))
    have hK' := hn K (Finset.mem_range.mpr (Nat.lt_succ_self K))
    rw [ht0] at h0
    rw [htK] at hK'
    by_cases hxa : x ≤ a
    · have h1 : (P n : Measure ℝ).real (Set.Iic x) ≤ (P n : Measure ℝ).real (Set.Iic a) :=
        measureReal_mono (Set.Iic_subset_Iic.mpr hxa)
      have h2 : (P n : Measure ℝ).real (Set.Iio x) ≤ (P n : Measure ℝ).real (Set.Iic x) :=
        measureReal_mono Set.Iio_subset_Iic_self
      have h3 : γ.real (Set.Iic x) ≤ γ.real (Set.Iic a) :=
        measureReal_mono (Set.Iic_subset_Iic.mpr hxa)
      have hPa : (P n : Measure ℝ).real (Set.Iic a) < ε / 4 := by
        have := (abs_lt.mp h0.1).2; linarith
      constructor <;> rw [abs_lt] <;>
        constructor <;> linarith [measureReal_nonneg (μ := (P n : Measure ℝ)) (s := Set.Iic x),
          measureReal_nonneg (μ := (P n : Measure ℝ)) (s := Set.Iio x),
          measureReal_nonneg (μ := γ) (s := Set.Iic x)]
    · push Not at hxa
      by_cases hbx : b ≤ x
      · have h1 : (P n : Measure ℝ).real (Set.Iio b) ≤ (P n : Measure ℝ).real (Set.Iio x) :=
          measureReal_mono (Set.Iio_subset_Iio hbx)
        have h2 : (P n : Measure ℝ).real (Set.Iio x) ≤ (P n : Measure ℝ).real (Set.Iic x) :=
          measureReal_mono Set.Iio_subset_Iic_self
        have h3 : γ.real (Set.Iic b) ≤ γ.real (Set.Iic x) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr hbx)
        have hPb : 1 - ε / 4 < (P n : Measure ℝ).real (Set.Iio b) := by
          have := (abs_lt.mp hK'.2).1; linarith
        constructor <;> rw [abs_lt] <;>
          constructor <;> linarith [measureReal_le_one (μ := (P n : Measure ℝ)) (s := Set.Iic x),
            measureReal_le_one (μ := (P n : Measure ℝ)) (s := Set.Iio x),
            measureReal_le_one (μ := γ) (s := Set.Iic x)]
      · push Not at hbx
        set k : ℕ := ⌊(x - a) / ((b - a) / (K : ℝ))⌋₊
        have hstep_pos : 0 < (b - a) / (K : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hKpos)
        have hratio_nn : 0 ≤ (x - a) / ((b - a) / (K : ℝ)) := div_nonneg (by linarith) hstep_pos.le
        have hratio_lt : (x - a) / ((b - a) / (K : ℝ)) < K := by
          rw [div_lt_iff₀ hstep_pos]
          have : (K : ℝ) * ((b - a) / (K : ℝ)) = b - a := by
            field_simp [(Nat.cast_pos.mpr hKpos).ne']
          linarith
        have hk_lt : k < K := by
          exact_mod_cast (Nat.floor_le hratio_nn).trans_lt hratio_lt
        have htk_le : t k ≤ x := by
          dsimp only [t, k]
          have hfl := Nat.floor_le hratio_nn
          have := (le_div_iff₀ hstep_pos).mp hfl
          linarith
        have hx_le : x ≤ t (k + 1) := by
          dsimp only [t, k]
          have hfl := (Nat.lt_floor_add_one ((x - a) / ((b - a) / (K : ℝ)))).le
          have := (div_le_iff₀ hstep_pos).mp hfl
          push_cast; linarith
        have hdiff_F : γ.real (Set.Iic (t (k + 1))) - γ.real (Set.Iic (t k)) < ε / 8 := by
          have hle := gaussianReal_half_Iic_sub_le (x := t k) (y := t (k + 1))
            (by dsimp only [t]; push_cast; linarith)
          have hgap : t (k + 1) - t k = (b - a) / (K : ℝ) := by
            dsimp only [t]; push_cast; ring
          linarith
        have hk_in : k ∈ range (K + 1) := Finset.mem_range.mpr (by omega)
        have hk1_in : k + 1 ∈ range (K + 1) := Finset.mem_range.mpr (by omega)
        have hgk := hn k hk_in
        have hgk1 := hn (k + 1) hk1_in
        have hFk_le : γ.real (Set.Iic (t k)) ≤ γ.real (Set.Iic x) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr htk_le)
        have hFx_le : γ.real (Set.Iic x) ≤ γ.real (Set.Iic (t (k + 1))) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr hx_le)
        have hP_Iic_lo : (P n : Measure ℝ).real (Set.Iic (t k)) ≤
            (P n : Measure ℝ).real (Set.Iic x) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr htk_le)
        have hP_Iic_hi : (P n : Measure ℝ).real (Set.Iic x) ≤
            (P n : Measure ℝ).real (Set.Iic (t (k + 1))) :=
          measureReal_mono (Set.Iic_subset_Iic.mpr hx_le)
        have hP_Iio_lo : (P n : Measure ℝ).real (Set.Iio (t k)) ≤
            (P n : Measure ℝ).real (Set.Iio x) :=
          measureReal_mono (Set.Iio_subset_Iio htk_le)
        have hP_Iio_hi : (P n : Measure ℝ).real (Set.Iio x) ≤
            (P n : Measure ℝ).real (Set.Iic (t (k + 1))) :=
          measureReal_mono (Set.Iio_subset_Iic_self.trans (Set.Iic_subset_Iic.mpr hx_le))
        constructor <;> rw [abs_lt] <;>
          constructor <;> linarith [(abs_lt.mp hgk.1).1, (abs_lt.mp hgk.1).2,
            (abs_lt.mp hgk.2).1, (abs_lt.mp hgk.2).2,
            (abs_lt.mp hgk1.1).1, (abs_lt.mp hgk1.1).2]
  have hIio_split : ∀ z₁ z₂ : ℝ, z₁ < z₂ → Set.Iio z₂ = Set.Iic z₁ ∪ Set.Ioo z₁ z₂ := by
    intro z₁ z₂ hz
    ext y; simp only [Set.mem_Iio, Set.mem_union, Set.mem_Iic, Set.mem_Ioo]
    constructor
    · intro h
      rcases le_or_gt y z₁ with h1 | h1
      · exact Or.inl h1
      · exact Or.inr ⟨h1, h⟩
    · rintro (h1 | ⟨_, h2⟩)
      · linarith
      · exact h2
  intro z₁ z₂ hz
  have hP_Ioo : (P n : Measure ℝ).real (Set.Ioo z₁ z₂) =
      (P n : Measure ℝ).real (Set.Iio z₂) - (P n : Measure ℝ).real (Set.Iic z₁) := by
    have hdisj : Disjoint (Set.Iic z₁) (Set.Ioo z₁ z₂) := Set.disjoint_left.mpr fun y h1 h2 ↦
      not_lt_of_ge (Set.mem_Iic.mp h1) h2.1
    rw [hIio_split z₁ z₂ hz, measureReal_union hdisj measurableSet_Ioo]; ring
  have hQ_Ioo : γ.real (Set.Ioo z₁ z₂) = γ.real (Set.Iic z₂) - γ.real (Set.Iic z₁) := by
    have hdisj : Disjoint (Set.Iic z₁) (Set.Ioo z₁ z₂) := Set.disjoint_left.mpr fun y h1 h2 ↦
      not_lt_of_ge (Set.mem_Iic.mp h1) h2.1
    rw [← measureReal_Iio_eq_Iic (γ := γ), hIio_split z₁ z₂ hz,
      measureReal_union hdisj measurableSet_Ioo]; ring
  rw [hP_Ioo, hQ_Ioo]
  have h1 := (hunif z₁).1
  have h2 := (hunif z₂).2
  have htri : |((P n : Measure ℝ).real (Set.Iio z₂) - (P n : Measure ℝ).real (Set.Iic z₁)) -
      (γ.real (Set.Iic z₂) - γ.real (Set.Iic z₁))| ≤
      |(P n : Measure ℝ).real (Set.Iio z₂) - γ.real (Set.Iic z₂)| +
      |(P n : Measure ℝ).real (Set.Iic z₁) - γ.real (Set.Iic z₁)| := by
    have : ((P n : Measure ℝ).real (Set.Iio z₂) - (P n : Measure ℝ).real (Set.Iic z₁)) -
        (γ.real (Set.Iic z₂) - γ.real (Set.Iic z₁)) =
        ((P n : Measure ℝ).real (Set.Iio z₂) - γ.real (Set.Iic z₂)) -
        ((P n : Measure ℝ).real (Set.Iic z₁) - γ.real (Set.Iic z₁)) := by ring
    rw [this]; exact abs_sub _ _
  linarith

/-- **§2 (p. 3), Main Theorem (Lyapunov's Central Limit Theorem, uniform form).**
For independent random variables `X_0, X_1, …` with means `α_i`, variances `a_i`, and finite
`(2 + δ)`-th central moments `d_i`, if `A_n = ∑_{i < n} a_i > 0` eventually and
`(∑_{i < n} d_i)² / (∑_{i < n} a_i)^(2 + δ) → 0`, then
`P(z₁ < (∑_{i < n} (x_i - α_i)) / √(2 A_n) < z₂) → (1 / √π) ∫_{z₁}^{z₂} e^{-z²} dz`
uniformly for all `z₁ < z₂`. -/
theorem lyapunov_clt_uniform [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z₁ z₂ : ℝ, z₁ < z₂ →
      |μ.real {ω | z₁ < normSum μ X n ω ∧ normSum μ X n ω < z₂} -
        (√π)⁻¹ * ∫ z in z₁..z₂, Real.exp (-z ^ 2)| < ε := by
  have hweak := lyapunov_clt_tendsto_probabilityMeasure μ hindep hX hδ hd hA hL
  filter_upwards [tendsto_uniform_Ioo_gaussian_half hweak hε] with n hn z₁ z₂ hz
  have h1 := hn z₁ z₂ hz
  rw [ProbabilityMeasure.coe_mk, gaussianReal_half_Ioo hz.le] at h1
  have hm : AEMeasurable (normSum μ X n) μ :=
    (Finset.aemeasurable_fun_sum _ fun i _ ↦ (hX i).sub_const _).div_const _
  have hmap : (μ.map (normSum μ X n)).real (Set.Ioo z₁ z₂) =
      μ.real {ω | z₁ < normSum μ X n ω ∧ normSum μ X n ω < z₂} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hm measurableSet_Ioo]; rfl
  rwa [hmap] at h1

/-! ## §10 (pp. 20–21): Application to identically distributed variables -/

/-- **§10 (p. 21):** For independent identically distributed random variables with positive
variance `a > 0` and finite `(2 + δ)`-th central moment for some `δ > 0`, Lyapunov's condition
holds (`lyapunovRatio = (d² / a^(2 + δ)) * n^(-δ) → 0`), and the uniform CLT follows. -/
theorem lyapunov_clt_iid [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hident : ∀ i, IdentDistrib (X i) (X 0) μ μ)
    {δ : ℝ} (hδ : 0 < δ)
    (ha : 0 < varTerm μ X 0)
    (hd0 : Integrable (fun ω ↦ |X 0 ω - ∫ ω', X 0 ω' ∂μ| ^ (2 + δ)) μ)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z₁ z₂ : ℝ, z₁ < z₂ →
      |μ.real {ω | z₁ < normSum μ X n ω ∧ normSum μ X n ω < z₂} -
        (√π)⁻¹ * ∫ z in z₁..z₂, Real.exp (-z ^ 2)| < ε := by
  have hX : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hident i).aemeasurable_fst
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = ∫ ω, X 0 ω ∂μ := fun i ↦ (hident i).integral_eq
  have hcent_id : ∀ i, IdentDistrib (fun ω ↦ X i ω - ∫ ω', X i ω' ∂μ)
      (fun ω ↦ X 0 ω - ∫ ω', X 0 ω' ∂μ) μ μ := fun i ↦ by
    rw [hmean i]
    exact (hident i).comp (measurable_id.sub measurable_const)
  have hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ := fun i ↦ by
    have hcomp := (hcent_id i).comp (u := fun y : ℝ ↦ |y| ^ (2 + δ)) (by fun_prop)
    exact hcomp.integrable_iff.mpr hd0
  have hvar : ∀ i, varTerm μ X i = varTerm μ X 0 := fun i ↦
    ((hcent_id i).comp (u := fun y : ℝ ↦ y ^ 2) (by fun_prop)).integral_eq
  have hmom : ∀ i, momentTerm μ X δ i = momentTerm μ X δ 0 := fun i ↦
    ((hcent_id i).comp (u := fun y : ℝ ↦ |y| ^ (2 + δ)) (by fun_prop)).integral_eq
  have hA : ∀ᶠ n in atTop, 0 < sumVar μ X n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [sumVar, hvar, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    exact mul_pos hn' ha
  have hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ (momentTerm μ X δ 0 ^ 2 / varTerm μ X 0 ^ (2 + δ)) *
        (n : ℝ) ^ (-δ)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-δ)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hδ).comp tendsto_natCast_atTop_atTop
      simpa using h0.const_mul (momentTerm μ X δ 0 ^ 2 / varTerm μ X 0 ^ (2 + δ))
    refine hpow.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [lyapunovRatio, sumVar, sumMoment, hvar, hmom, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    rw [mul_pow, Real.mul_rpow hn'.le ha.le, Real.rpow_add hn', Real.rpow_two, Real.rpow_neg hn'.le]
    field_simp [hn'.ne', (Real.rpow_pos_of_pos hn' δ).ne', (Real.rpow_pos_of_pos ha (2 + δ)).ne']
  exact lyapunov_clt_uniform μ hindep hX hδ hd hA hL hε

/-! ## §11 (pp. 21–23): Chebyshev–Markov bounded-moments case -/

/-- **§11 (p. 22):** If for every `m > 0`, the `m`-th central absolute moments `E|x_i - α_i|^m`
are uniformly bounded in `i`, and there exists `β ∈ (0, 1)` such that `n^β / A_n → 0`, then
choosing `δ = 2 (1 - β) / β` satisfies Lyapunov's condition and gives the uniform CLT. -/
theorem lyapunov_clt_chebyshev_markov [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, AEMeasurable (X i) μ)
    (hmom_int : ∀ m : ℝ, 0 < m → ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ m) μ)
    (hmom_bdd : ∀ m : ℝ, 0 < m → ∃ L : ℝ, ∀ i, ∫ ω, |X i ω - ∫ ω', X i ω' ∂μ| ^ m ∂μ ≤ L)
    {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hA : ∀ᶠ n in atTop, 0 < sumVar μ X n)
    (hgrowth : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β / sumVar μ X n) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z₁ z₂ : ℝ, z₁ < z₂ →
      |μ.real {ω | z₁ < normSum μ X n ω ∧ normSum μ X n ω < z₂} -
        (√π)⁻¹ * ∫ z in z₁..z₂, Real.exp (-z ^ 2)| < ε := by
  set δ : ℝ := 2 * (1 - β) / β
  have hδ : 0 < δ := by positivity
  have h2δ : 2 + δ = 2 / β := by dsimp only [δ]; field_simp [hβ0.ne']; ring
  obtain ⟨L, hL_bdd⟩ := hmom_bdd (2 + δ) (by linarith)
  have hd : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + δ)) μ :=
    hmom_int (2 + δ) (by linarith)
  have hL : Tendsto (lyapunovRatio μ X δ) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ ↦ L ^ 2 * ((n : ℝ) ^ β / sumVar μ X n) ^ (2 / β))
        atTop (𝓝 0) := by
      have h0 : (0 : ℝ) ^ (2 / β) = 0 := Real.zero_rpow (by positivity)
      have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) ^ β / sumVar μ X n) ^ (2 / β)) atTop (𝓝 0) := by
        rw [← h0]
        exact (Real.continuous_rpow_const (by positivity)).tendsto 0 |>.comp hgrowth
      simpa using h1.const_mul (L ^ 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hpow
      (Eventually.of_forall fun n ↦ lyapunovRatio_nonneg μ X δ n) ?_
    filter_upwards [hA] with n hn
    have hD : sumMoment μ X δ n ≤ (n : ℝ) * L := by
      calc sumMoment μ X δ n ≤ ∑ _i ∈ range n, L := Finset.sum_le_sum fun i _ ↦ hL_bdd i
        _ = (n : ℝ) * L := by simp
    have hDsq : (sumMoment μ X δ n) ^ 2 ≤ (n : ℝ) ^ 2 * L ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (sumMoment_nonneg μ X δ n) hD 2
    rw [lyapunovRatio, h2δ, Real.div_rpow (Real.rpow_nonneg (Nat.cast_nonneg n) _) hn.le,
      ← Real.rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ hβ0.ne', Real.rpow_two,
      ← mul_div_assoc]
    have hcomm : L ^ 2 * (n : ℝ) ^ 2 = (n : ℝ) ^ 2 * L ^ 2 := mul_comm _ _
    rw [hcomm]
    exact div_le_div_of_nonneg_right hDsq (Real.rpow_nonneg hn.le _)
  exact lyapunov_clt_uniform μ hindep hX hδ hd hA hL hε

/-! ## §12 (pp. 23–24): Poisson trials (independent Bernoulli variables) -/

/-- **§12 (pp. 23–24):** For independent `{0, 1}`-valued variables `X_i` with probabilities
`p_i = P(X_i = 1)`, we have `a_i = p_i (1 - p_i)` and `d_i ≤ a_i` for every `δ > 0`. Hence
divergence `∑_{i < n} p_i (1 - p_i) → ∞` alone suffices for Lyapunov's uniform CLT. -/
theorem lyapunov_clt_poisson_trials [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ}
    (hindep : iIndepFun X μ) (hX : ∀ i, Measurable (X i))
    (h01 : ∀ i ω, X i ω = 0 ∨ X i ω = 1)
    (hdiv : Tendsto (fun n ↦ ∑ i ∈ range n,
        μ.real {ω | X i ω = 1} * (1 - μ.real {ω | X i ω = 1})) atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ z₁ z₂ : ℝ, z₁ < z₂ →
      |μ.real {ω | z₁ < normSum μ X n ω ∧ normSum μ X n ω < z₂} -
        (√π)⁻¹ * ∫ z in z₁..z₂, Real.exp (-z ^ 2)| < ε := by
  have hXae : ∀ i, AEMeasurable (X i) μ := fun i ↦ (hX i).aemeasurable
  have hmean : ∀ i, ∫ ω, X i ω ∂μ = μ.real {ω | X i ω = 1} := by
    intro i
    have hms : MeasurableSet {ω | X i ω = 1} := hX i (measurableSet_singleton 1)
    have hind : X i = Set.indicator {ω | X i ω = 1} (1 : Ω → ℝ) := by
      ext ω
      rcases h01 i ω with h0 | h1
      · simp [Set.indicator, h0]
      · simp [Set.indicator, h1]
    conv_lhs => rw [hind]
    rw [integral_indicator_one hms]
  have hp_mem : ∀ i, 0 ≤ μ.real {ω | X i ω = 1} ∧ μ.real {ω | X i ω = 1} ≤ 1 := fun i ↦
    ⟨measureReal_nonneg, measureReal_le_one⟩
  have habs_le : ∀ i ω, |X i ω - ∫ ω', X i ω' ∂μ| ≤ 1 := by
    intro i ω
    rw [hmean i]
    obtain ⟨hp0, hp1⟩ := hp_mem i
    rcases h01 i ω with h0 | h1
    · rw [h0, abs_le]; constructor <;> linarith
    · rw [h1, abs_le]; constructor <;> linarith
  have hvar_eq : ∀ i, varTerm μ X i =
      μ.real {ω | X i ω = 1} * (1 - μ.real {ω | X i ω = 1}) := by
    intro i
    set p := μ.real {ω | X i ω = 1}
    have hms : MeasurableSet {ω | X i ω = 1} := hX i (measurableSet_singleton 1)
    have hfun : (fun ω ↦ (X i ω - p) ^ 2) =
        fun ω ↦ (1 - 2 * p) * Set.indicator {ω | X i ω = 1} (1 : Ω → ℝ) ω + p ^ 2 := by
      ext ω
      rcases h01 i ω with h0 | h1
      · simp [Set.indicator, h0]
      · simp [Set.indicator, h1]; ring
    have hind_int : Integrable (fun ω ↦ (1 - 2 * p) *
        Set.indicator {ω | X i ω = 1} (1 : Ω → ℝ) ω) μ :=
      ((integrable_const (1 : ℝ)).indicator hms).const_mul (1 - 2 * p)
    rw [varTerm, hmean i, hfun, integral_add hind_int (integrable_const _),
      integral_const_mul, integral_indicator_one hms, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    ring
  have hd_int : ∀ i, Integrable (fun ω ↦ |X i ω - ∫ ω', X i ω' ∂μ| ^ (2 + (1 : ℝ))) μ := by
    intro i
    refine Integrable.of_bound (((hXae i).sub_const _).norm.pow_const _).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    exact Real.rpow_le_one (abs_nonneg _) (habs_le i ω) (by norm_num)
  have hd_le_a : ∀ i, momentTerm μ X 1 i ≤ varTerm μ X i := by
    intro i
    have hsq_int : Integrable (fun ω ↦ (X i ω - ∫ ω', X i ω' ∂μ) ^ 2) μ := by
      have h2 := integrable_rpow_of_le ((hXae i).sub_const _) (by norm_num)
        (by norm_num : (2 : ℝ) ≤ 2 + 1) (hd_int i)
      simpa only [Real.rpow_two, sq_abs] using h2
    refine integral_mono (hd_int i) hsq_int fun ω ↦ ?_
    have h1 := habs_le i ω
    have hnn := abs_nonneg (X i ω - ∫ ω', X i ω' ∂μ)
    rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, ← sq_abs]
    nlinarith [sq_nonneg |X i ω - ∫ ω', X i ω' ∂μ|]
  have hsum_eq : sumVar μ X = fun n ↦
      ∑ i ∈ range n, μ.real {ω | X i ω = 1} * (1 - μ.real {ω | X i ω = 1}) := by
    ext n; exact Finset.sum_congr rfl fun i _ ↦ hvar_eq i
  have hA_top : Tendsto (sumVar μ X) atTop atTop := by rwa [hsum_eq]
  have hA : ∀ᶠ n in atTop, 0 < sumVar μ X n := hA_top.eventually (eventually_gt_atTop 0)
  have hL : Tendsto (lyapunovRatio μ X 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n ↦ (sumVar μ X n)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hA_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
      (Eventually.of_forall fun n ↦ lyapunovRatio_nonneg μ X 1 n) ?_
    filter_upwards [hA] with n hn
    have hD : sumMoment μ X 1 n ≤ sumVar μ X n :=
      Finset.sum_le_sum fun i _ ↦ hd_le_a i
    rw [lyapunovRatio]
    calc (sumMoment μ X 1 n) ^ 2 / (sumVar μ X n) ^ (2 + (1 : ℝ))
        ≤ (sumVar μ X n) ^ 2 / (sumVar μ X n) ^ (2 + (1 : ℝ)) :=
          div_le_div_of_nonneg_right (pow_le_pow_left₀ (sumMoment_nonneg μ X 1 n) hD 2)
            (Real.rpow_nonneg hn.le _)
      _ = (sumVar μ X n)⁻¹ := by
          rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          field_simp [hn.ne']
  exact lyapunov_clt_uniform μ hindep hXae zero_lt_one hd_int hA hL hε

end MomentSums

end SovietLean.Lyapunov1901
