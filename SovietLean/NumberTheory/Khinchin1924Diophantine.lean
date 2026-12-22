module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Algebra.ContinuedFractions.Computation.TerminatesIffRat
public import Mathlib.Algebra.ContinuedFractions.Computation.Approximations

/-!
# Khinchin (1924), *Einige Sätze über Kettenbrüche, mit Anwendungen auf die Theorie der
Diophantischen Approximationen*

Entry: `entries/number-theory/1924-khinchin-kettenbrueche-diophantische/`.

Aleksandr Yakovlevich Khinchin's foundational 1924 paper (*Mathematische Annalen*, vol. 92,
pp. 115–125) launched **metric Diophantine approximation**, establishing the
convergence–divergence criterion (Khinchin's theorem, *Satz I*) for rational approximation `|x - p / q| < ψ(q) / q`
(equivalently `|q x - p| < ψ(q)`), the sharp almost-everywhere logarithmic Diophantine
approximation bound `1 / (q² (log q)^(1 + ε))`, and metric growth bounds on partial quotients of
simple continued fractions.

## Formal version

This file formalizes the convergence theory of Khinchin (1924) and its principal Diophantine and
continued-fraction consequences, completely proved with zero `sorry`:

1. **Metric Diophantine approximation sets and Khinchin's Convergence Theorem (Satz I)**:
   * `approxSet`, `approxSetIcc`, `WellApprox`, `WellApproxIcc`;
   * `wellApprox_iff_mul`: equivalence between `|x - p / q| < ψ q / q` and `|q * x - p| < ψ q`;
   * `wellApprox_add_int`: `ℤ`-translation invariance of `WellApprox ψ`;
   * `volume_approxSet_le`: sharp per-denominator bound
     `volume (approxSetIcc ψ q) ≤ ENNReal.ofReal (2 * ψ q)` for all `1 ≤ q` and `0 ≤ ψ q`;
   * `khinchin_convergence_Icc`: if `∀ q, 0 ≤ ψ q` and `Summable ψ`, then
     `volume (WellApproxIcc ψ) = 0` (via Borel–Cantelli);
   * `khinchin_convergence`: `volume (WellApprox ψ) = 0` on all of `ℝ`;
   * `khinchin_convergence_mul`: equivalent `∑ q * φ(q) < ∞` form.
2. **Concrete Diophantine corollaries**:
   * `ae_diophantine_power`: for every `ε > 0`, almost every `x` has only finitely many
     approximations `|x - p / q| < 1 / q ^ (2 + ε)`;
   * `summable_one_div_mul_log_rpow` and `ae_diophantine_log`: Khinchin's sharp logarithmic bound
     `|x - p / q| < 1 / (q² * (log q)^(1 + ε))` (via Cauchy condensation);
   * `ae_not_liouville`: the set of Liouville numbers has Lebesgue measure `0`;
   * `dirichlet_approximation` and `dirichlet_infinite_approx`: Dirichlet's theorem and infinitely
     many `1 / q²` approximations for every irrational `x`;
   * `irrationalityExponent` and `ae_irrationality_measure_two`: the irrationality exponent of
     Lebesgue-almost every real number is exactly `2`.
3. **Continued fractions, partial-quotient growth (§2), and badly approximable contrast**:
   * `cfPartQuot`, `cfDen`, and `cf_convergent_approx_bound`: link to Mathlib's simple continued
     fraction `GenContFract.of x` with `|x - p_n / q_n| ≤ 1 / (a_{n+1} * q_n²)`;
   * `ae_partial_quotient_bound_sharp` and `ae_partial_quotient_bound`: if `∑ 1/(q * φ q) < ∞`
     (in particular if `∑ 1/φ q < ∞`), then `a_{n+1} ≤ φ(q_n)` eventually for almost every `x`;
   * `ae_partial_quotient_log_bound` and `ae_partial_quotient_mul_log_bound`: explicit logarithmic
     growth bounds on partial quotients;
   * `sqrt_two_abs_sub_ge`, `sqrt_two_badly_approximable`, and `sqrt_two_not_mem_wellApprox`:
     explicit lower bound `(1 / 4) / q² ≤ |√2 - p / q|` illustrating why `ψ(q) = c / q` is the
     exact borderline.
-/

@[expose] public section

namespace SovietLean.Khinchin1924

open MeasureTheory Filter Set
open scoped ENNReal Topology

/-! ### Section 1: Metric Diophantine Approximation Sets & Khinchin's Convergence Theorem -/

/-- The set of real numbers approximated to order `ψ q / q` by some fraction with denominator `q`.
Note that for `q = 0`, `ψ 0 / 0 = 0` in `ℝ`, so `approxSet ψ 0 = ∅`. -/
def approxSet (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  { x : ℝ | ∃ p : ℤ, |x - (p : ℝ) / q| < ψ q / q }

/-- The intersection of `approxSet ψ q` with the unit interval `[0, 1]`. -/
def approxSetIcc (ψ : ℕ → ℝ) (q : ℕ) : Set ℝ :=
  { x ∈ Set.Icc (0 : ℝ) 1 | ∃ p : ℤ, |x - (p : ℝ) / q| < ψ q / q }

/-- The set of `ψ`-well-approximable real numbers: those `x ∈ ℝ` for which infinitely many
positive denominators `q` admit an integer `p` with `|x - p / q| < ψ q / q`. -/
def WellApprox (ψ : ℕ → ℝ) : Set ℝ :=
  { x : ℝ | Set.Infinite { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < ψ q / q } }

/-- The unit-interval slice of `WellApprox ψ`. -/
def WellApproxIcc (ψ : ℕ → ℝ) : Set ℝ :=
  WellApprox ψ ∩ Set.Icc (0 : ℝ) 1

private lemma abs_sub_div_mul_eq {x : ℝ} {p : ℤ} {q : ℝ} (hq : 0 < q) :
    |x - (p : ℝ) / q| * q = |q * x - (p : ℝ)| := by
  calc
    |x - (p : ℝ) / q| * q = |x - (p : ℝ) / q| * |q| := by rw [abs_of_pos hq]
    _ = |(x - (p : ℝ) / q) * q| := (abs_mul _ _).symm
    _ = |q * x - (p : ℝ)| := by
      congr 1
      field_simp [hq.ne']

theorem approxSet_zero (ψ : ℕ → ℝ) : approxSet ψ 0 = ∅ := by
  ext x
  simp only [approxSet, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_exists]
  intro p
  simp only [Nat.cast_zero, div_zero, not_lt]
  exact abs_nonneg _

theorem approxSetIcc_zero (ψ : ℕ → ℝ) : approxSetIcc ψ 0 = ∅ := by
  ext x
  simp only [approxSetIcc, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
  intro _ p
  simp only [Nat.cast_zero, div_zero, not_lt]
  exact abs_nonneg _

/-- Exact equivalence between the fractional form `|x - p / q| < ψ q / q` and the linear form
`|q * x - p| < ψ q`. -/
theorem wellApprox_iff_mul (ψ : ℕ → ℝ) (x : ℝ) :
    x ∈ WellApprox ψ ↔
      Set.Infinite { q : ℕ | 0 < q ∧ ∃ p : ℤ, |(q : ℝ) * x - p| < ψ q } := by
  suffices h : { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < ψ q / q } =
      { q : ℕ | 0 < q ∧ ∃ p : ℤ, |(q : ℝ) * x - p| < ψ q } by
    simp only [WellApprox, mem_ofPred_eq, h]
  ext q
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  constructor <;> rintro ⟨p, hp⟩ <;> refine ⟨p, ?_⟩
  · rw [lt_div_iff₀ hqR, abs_sub_div_mul_eq hqR] at hp
    exact hp
  · rwa [lt_div_iff₀ hqR, abs_sub_div_mul_eq hqR]

/-- Translation invariance of `WellApprox ψ` under integer shifts. -/
theorem wellApprox_add_int (ψ : ℕ → ℝ) (x : ℝ) (k : ℤ) :
    x + (k : ℝ) ∈ WellApprox ψ ↔ x ∈ WellApprox ψ := by
  suffices h : { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x + (k : ℝ) - (p : ℝ) / q| < ψ q / q } =
      { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < ψ q / q } by
    simp only [WellApprox, mem_ofPred_eq, h]
  ext q
  simp only [mem_ofPred_eq, and_congr_right_iff]
  intro hq
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p - k * (q : ℤ), ?_⟩
    convert hp using 2
    push_cast
    field_simp [hqne]
    ring
  · rintro ⟨p, hp⟩
    refine ⟨p + k * (q : ℤ), ?_⟩
    convert hp using 2
    push_cast
    field_simp [hqne]
    ring

/-- Monotonicity of `WellApprox` in the approximating function `ψ`. -/
theorem wellApprox_mono {ψ₁ ψ₂ : ℕ → ℝ} (h : ∀ q, ψ₁ q ≤ ψ₂ q) :
    WellApprox ψ₁ ⊆ WellApprox ψ₂ := by
  intro x hx
  refine hx.mono ?_
  rintro q ⟨hq, p, hp⟩
  refine ⟨hq, p, lt_of_lt_of_le hp ?_⟩
  exact div_le_div_of_nonneg_right (h q) (Nat.cast_nonneg q)

/-- `WellApproxIcc ψ` equals the `limsup` of the per-denominator sets `approxSetIcc ψ q`. -/
theorem wellApproxIcc_eq_limsup (ψ : ℕ → ℝ) :
    WellApproxIcc ψ = Filter.limsup (approxSetIcc ψ) Filter.atTop := by
  ext x
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  simp only [WellApproxIcc, WellApprox, mem_inter_iff, mem_ofPred_eq,
    Set.iInf_eq_iInter, Set.iSup_eq_iUnion, mem_iInter, mem_iUnion]
  constructor
  · rintro ⟨hinf, hxIcc⟩ n
    obtain ⟨q, ⟨_, hp⟩, hqn⟩ := hinf.exists_gt n
    exact ⟨q, hqn.le, hxIcc, hp⟩
  · intro h
    have hxIcc : x ∈ Set.Icc (0 : ℝ) 1 := by
      obtain ⟨q, _, hx, _⟩ := h 0
      exact hx
    refine ⟨?_, hxIcc⟩
    rw [Set.infinite_iff_exists_gt]
    intro n
    obtain ⟨q, hqn, _, hp⟩ := h (n + 1)
    exact ⟨q, ⟨by omega, hp⟩, by omega⟩

/-- **Sharp per-denominator measure bound:** for every `q ≥ 1` and `ψ q ≥ 0`, the set
`approxSetIcc ψ q` of points in `[0, 1]` within `ψ q / q` of `p / q` has Lebesgue measure at
most `2 * ψ q`. The factor `2` is exact: the two boundary rationals `p = 0` and `p = q` each
contribute a half-interval of length `ψ q / q` inside `[0, 1]`, and the `q - 1` interior
rationals each contribute an interval of length `2 * ψ q / q`. -/
theorem volume_approxSet_le (ψ : ℕ → ℝ) {q : ℕ} (hq : 1 ≤ q) (hψ : 0 ≤ ψ q) :
    volume (approxSetIcc ψ q) ≤ ENNReal.ofReal (2 * ψ q) := by
  by_cases hbig : 1 ≤ 2 * ψ q
  · calc
      volume (approxSetIcc ψ q) ≤ volume (Set.Icc (0 : ℝ) 1) :=
        measure_mono (fun _ hx => hx.1)
      _ = ENNReal.ofReal (1 - 0) := Real.volume_Icc
      _ = ENNReal.ofReal 1 := by norm_num
      _ ≤ ENNReal.ofReal (2 * ψ q) := ENNReal.ofReal_le_ofReal hbig
  · push Not at hbig
    set δ : ℝ := ψ q / (q : ℝ) with hδ_def
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hδ_nonneg : 0 ≤ δ := div_nonneg hψ hqR.le
    have hδ_lt : ψ q / (q : ℝ) < 1 / (q : ℝ) := by
      have hψ_lt : ψ q < 1 := by linarith
      exact div_lt_div_of_pos_right hψ_lt hqR
    have hsub : approxSetIcc ψ q ⊆
        Set.Ico (0 : ℝ) δ ∪ Set.Ioc (1 - δ) 1 ∪
          ⋃ k ∈ Finset.Ico 1 q, Set.Ioo ((k : ℝ) / q - δ) ((k : ℝ) / q + δ) := by
      rintro x ⟨⟨hx0, hx1⟩, p, hp⟩
      rw [abs_lt] at hp
      have hp_ge : (0 : ℤ) ≤ p := by
        by_contra hneg
        push Not at hneg
        have hp_le : (p : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
        have : (p : ℝ) / q ≤ -1 / (q : ℝ) := div_le_div_of_nonneg_right hp_le hqR.le
        have hneg_div : -1 / (q : ℝ) = -(1 / (q : ℝ)) := by ring
        linarith
      have hp_le_q : p ≤ (q : ℤ) := by
        by_contra hgt
        push Not at hgt
        have hp_ge' : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hgt
        have : 1 + 1 / (q : ℝ) ≤ (p : ℝ) / q := by
          rw [add_div_eq_mul_add_div _ _ hqR.ne', one_mul]
          exact div_le_div_of_nonneg_right hp_ge' hqR.le
        linarith
      by_cases hp0 : p = 0
      · subst hp0
        left; left
        simp only [Int.cast_zero, zero_div, sub_zero] at hp
        exact ⟨hx0, by linarith [hδ_def]⟩
      · by_cases hpq : p = (q : ℤ)
        · subst hpq
          left; right
          simp only [Int.cast_natCast, div_self hqR.ne'] at hp
          exact ⟨by linarith [hδ_def], hx1⟩
        · right
          have hk1 : 1 ≤ p.toNat := by omega
          have hkq : p.toNat < q := by omega
          have hpk : (p.toNat : ℝ) = (p : ℝ) := by
            exact_mod_cast Int.toNat_of_nonneg hp_ge
          refine mem_iUnion₂.mpr ⟨p.toNat, Finset.mem_Ico.mpr ⟨hk1, hkq⟩, ?_⟩
          rw [hpk]
          exact ⟨by linarith [hδ_def], by linarith [hδ_def]⟩
    have hvol_union :
        volume (approxSetIcc ψ q) ≤
          volume (Set.Ico (0 : ℝ) δ) + volume (Set.Ioc (1 - δ) 1) +
            ∑ k ∈ Finset.Ico 1 q,
              volume (Set.Ioo ((k : ℝ) / q - δ) ((k : ℝ) / q + δ)) := by
      calc
        volume (approxSetIcc ψ q)
            ≤ volume (Set.Ico (0 : ℝ) δ ∪ Set.Ioc (1 - δ) 1 ∪
                ⋃ k ∈ Finset.Ico 1 q, Set.Ioo ((k : ℝ) / q - δ) ((k : ℝ) / q + δ)) :=
              measure_mono hsub
        _ ≤ volume (Set.Ico (0 : ℝ) δ ∪ Set.Ioc (1 - δ) 1) +
              volume (⋃ k ∈ Finset.Ico 1 q,
                Set.Ioo ((k : ℝ) / q - δ) ((k : ℝ) / q + δ)) :=
            measure_union_le _ _
        _ ≤ (volume (Set.Ico (0 : ℝ) δ) + volume (Set.Ioc (1 - δ) 1)) +
              ∑ k ∈ Finset.Ico 1 q,
                volume (Set.Ioo ((k : ℝ) / q - δ) ((k : ℝ) / q + δ)) :=
            add_le_add (measure_union_le _ _) (measure_biUnion_finset_le _ _)
    refine hvol_union.trans ?_
    rw [Real.volume_Ico, Real.volume_Ioc, sub_zero, sub_sub_cancel]
    have hsum :
        ∑ k ∈ Finset.Ico 1 q, volume (Set.Ioo ((k : ℝ) / q - δ) ((k : ℝ) / q + δ)) =
        ((q - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
      trans ∑ _k ∈ Finset.Ico 1 q, ENNReal.ofReal (2 * δ)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Real.volume_Ioo]
        congr 1
        ring
      · rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    rw [hsum, ← ENNReal.ofReal_add hδ_nonneg hδ_nonneg, ← two_mul]
    have hcomb : ENNReal.ofReal (2 * δ) + ((q - 1 : ℕ) : ℝ≥0∞) * ENNReal.ofReal (2 * δ) =
        (q : ℝ≥0∞) * ENNReal.ofReal (2 * δ) := by
      conv_lhs => arg 1; rw [← one_mul (ENNReal.ofReal (2 * δ))]
      rw [← add_mul]
      congr 1
      have : (1 : ℝ≥0∞) + ((q - 1 : ℕ) : ℝ≥0∞) = ((1 + (q - 1) : ℕ) : ℝ≥0∞) := by
        push_cast; rfl
      rw [this, Nat.add_sub_of_le hq]
    rw [hcomb, ← ENNReal.ofReal_natCast q, ← ENNReal.ofReal_mul (Nat.cast_nonneg q)]
    have hmul : (q : ℝ) * (2 * δ) = 2 * ψ q := by
      simp only [δ]
      field_simp [hqR.ne']
    rw [hmul]

/-- **Khinchin's Convergence Theorem on `[0, 1]` (1924, Satz I — convergence half):**
for every nonnegative summable sequence `ψ : ℕ → ℝ`, the set of `ψ`-well-approximable
numbers in `[0, 1]` has Lebesgue measure `0`. -/
theorem khinchin_convergence_Icc {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q) (hs : Summable ψ) :
    volume (WellApproxIcc ψ) = 0 := by
  rw [wellApproxIcc_eq_limsup]
  refine MeasureTheory.measure_limsup_atTop_eq_zero ?_
  have hle : ∀ q, volume (approxSetIcc ψ q) ≤ ENNReal.ofReal (2 * ψ q) := by
    intro q
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [approxSetIcc_zero, measure_empty]
      exact bot_le
    · exact volume_approxSet_le ψ hq (hψ q)
  have hsum2 : Summable (fun q => 2 * ψ q) := hs.mul_left 2
  have htop : ∑' q, ENNReal.ofReal (2 * ψ q) ≠ ∞ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q => by linarith [hψ q]) hsum2]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top htop (ENNReal.tsum_le_tsum hle)

/-- **Khinchin's Convergence Theorem on `ℝ` (1924, Satz I — convergence half):**
for every nonnegative summable sequence `ψ : ℕ → ℝ`, the set `WellApprox ψ` has Lebesgue
measure `0`. -/
theorem khinchin_convergence {ψ : ℕ → ℝ} (hψ : ∀ q, 0 ≤ ψ q) (hs : Summable ψ) :
    volume (WellApprox ψ) = 0 := by
  have hcov :
      WellApprox ψ ⊆ ⋃ k : ℤ, (fun x : ℝ => x + (k : ℝ)) '' WellApproxIcc ψ := by
    intro x hx
    refine mem_iUnion.mpr ⟨⌊x⌋, x - (⌊x⌋ : ℝ), ?_, by ring⟩
    refine ⟨?_, ?_, ?_⟩
    · have : x - (⌊x⌋ : ℝ) = x + ((-⌊x⌋ : ℤ) : ℝ) := by push_cast; ring
      rw [this, wellApprox_add_int]
      exact hx
    · exact sub_nonneg.mpr (Int.floor_le x)
    · linarith [Int.lt_floor_add_one x]
  refine measure_mono_null hcov (measure_iUnion_null fun k => ?_)
  have himg : volume ((fun x : ℝ => x + (k : ℝ)) '' WellApproxIcc ψ) =
      volume (WellApproxIcc ψ) := by
    simp only [image_add_right, measure_preimage_add_right]
  rw [himg]
  exact khinchin_convergence_Icc hψ hs

/-- **Khinchin's Convergence Theorem (`φ(q) = ψ(q) / q` form):**
if `φ ≥ 0` and `∑ q * φ(q) < ∞`, then `{ x | ∃^∞ q > 0, ∃ p : ℤ, |x - p / q| < φ q }`
has Lebesgue measure `0`. -/
theorem khinchin_convergence_mul {φ : ℕ → ℝ} (hφ : ∀ q, 0 ≤ φ q)
    (hs : Summable (fun q : ℕ => (q : ℝ) * φ q)) :
    volume { x : ℝ |
      Set.Infinite { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < φ q } } = 0 := by
  have heq :
      { x : ℝ | Set.Infinite { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < φ q } } =
      WellApprox (fun q => (q : ℝ) * φ q) := by
    ext x
    simp only [WellApprox, mem_ofPred_eq]
    refine iff_of_eq (congrArg Set.Infinite ?_)
    ext q
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hq
    have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
    simp only [mul_div_cancel_left₀ _ hqne]
  rw [heq]
  exact khinchin_convergence (fun q => mul_nonneg (Nat.cast_nonneg q) (hφ q)) hs

/-! ### Section 2: Concrete Diophantine Corollaries from Khinchin (1924) -/

/-- **Power-law Diophantine bound:** for every `ε > 0`, Lebesgue-almost every real number has
only finitely many rational approximations with `|x - p / q| < 1 / q ^ (2 + ε)`. -/
theorem ae_diophantine_power {ε : ℝ} (hε : 0 < ε) :
    volume { x : ℝ | Set.Infinite { q : ℕ | 0 < q ∧
      ∃ p : ℤ, |x - (p : ℝ) / q| < 1 / (q : ℝ) ^ (2 + ε) } } = 0 := by
  let ψ : ℕ → ℝ := fun q => 1 / (q : ℝ) ^ (1 + ε)
  have hψ_nonneg : ∀ q, 0 ≤ ψ q := fun q => by
    simp only [ψ]
    exact div_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg q) _)
  have hψ_sum : Summable ψ := by
    simpa [ψ] using (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε))
  have heq : { x : ℝ | Set.Infinite { q : ℕ | 0 < q ∧
      ∃ p : ℤ, |x - (p : ℝ) / q| < 1 / (q : ℝ) ^ (2 + ε) } } = WellApprox ψ := by
    ext x
    simp only [WellApprox, mem_ofPred_eq]
    refine iff_of_eq (congrArg Set.Infinite ?_)
    ext q
    simp only [mem_ofPred_eq, and_congr_right_iff]
    intro hq
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
    have hpow : ψ q / (q : ℝ) = 1 / (q : ℝ) ^ (2 + ε) := by
      simp only [ψ, div_div]
      congr 1
      have : (2 : ℝ) + ε = (1 + ε) + 1 := by ring
      rw [this, Real.rpow_add hqR (1 + ε) 1, Real.rpow_one]
    simp only [hpow]
  rw [heq]
  exact khinchin_convergence hψ_nonneg hψ_sum

/-- **Logarithmic series convergence (Cauchy condensation):** for every `ε > 0`, the series
`∑_{q ≥ 2} 1 / (q * (log q) ^ (1 + ε))` converges. -/
lemma summable_one_div_mul_log_rpow {ε : ℝ} (hε : 0 < ε) :
    Summable (fun q : ℕ =>
      if 2 ≤ q then 1 / ((q : ℝ) * (Real.log q) ^ (1 + ε)) else 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := 1 / (Real.log 2) ^ (1 + ε)
  have hc_pos : 0 < c := div_pos zero_lt_one (Real.rpow_pos_of_pos hlog2 _)
  let g : ℕ → ℝ := fun q =>
    if 2 ≤ q then 1 / ((q : ℝ) * (Real.log q) ^ (1 + ε)) else c
  have hg_nonneg : ∀ q, 0 ≤ g q := by
    intro q
    simp only [g]
    split_ifs with hq
    · have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      positivity
    · exact hc_pos.le
  have hg_anti : ∀ ⦃m n : ℕ⦄, 0 < m → m ≤ n → g n ≤ g m := by
    intro m n hm hmn
    simp only [g]
    split_ifs with hn hm2
    · have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
      have hlogm : 0 < Real.log m := Real.log_pos (by exact_mod_cast (by omega : 1 < m))
      have hlog_le : Real.log m ≤ Real.log n :=
        Real.log_le_log hmR (Nat.cast_le.mpr hmn)
      have hrpow_le : (Real.log m) ^ (1 + ε) ≤ (Real.log n) ^ (1 + ε) :=
        Real.rpow_le_rpow hlogm.le hlog_le (by linarith)
      have hden_pos : 0 < (m : ℝ) * (Real.log m) ^ (1 + ε) :=
        mul_pos hmR (Real.rpow_pos_of_pos hlogm _)
      exact one_div_le_one_div_of_le hden_pos
        (mul_le_mul (Nat.cast_le.mpr hmn) hrpow_le
          (Real.rpow_nonneg hlogm.le _) (Nat.cast_nonneg n))
    · have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have hlog_le : Real.log 2 ≤ Real.log n := Real.log_le_log (by norm_num) hn2
      have hrpow_le : (Real.log 2) ^ (1 + ε) ≤ (Real.log n) ^ (1 + ε) :=
        Real.rpow_le_rpow hlog2.le hlog_le (by linarith)
      have h1_le : (1 : ℝ) ≤ n := by linarith
      have hmul : (Real.log 2) ^ (1 + ε) ≤ (n : ℝ) * (Real.log n) ^ (1 + ε) := by
        calc
          (Real.log 2) ^ (1 + ε) = 1 * (Real.log 2) ^ (1 + ε) := (one_mul _).symm
          _ ≤ (n : ℝ) * (Real.log n) ^ (1 + ε) :=
            mul_le_mul h1_le hrpow_le (Real.rpow_nonneg hlog2.le _) (by linarith)
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlog2 _) hmul
    · omega
    · exact le_rfl
  have hg_sum : Summable g := by
    rw [← summable_condensed_iff_of_nonneg hg_nonneg hg_anti]
    have hp : Summable (fun k : ℕ => c * (1 / (k : ℝ) ^ (1 + ε))) :=
      (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 1 + ε)).mul_left c
    refine (summable_nat_add_iff 1).mp ?_
    have hshift : Summable (fun k : ℕ => c * (1 / ((k + 1 : ℕ) : ℝ) ^ (1 + ε))) :=
      (summable_nat_add_iff 1).mpr hp
    refine hshift.congr fun k => ?_
    have hge2 : 2 ≤ 2 ^ (k + 1) := by
      calc
        2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simp only [g, hge2, ↓reduceIte, c]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
    have hkpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hlog : Real.log ((2 ^ (k + 1) : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
      push_cast
      rfl
    rw [hlog, Real.mul_rpow hkpos.le hlog2.le]
    push_cast
    field_simp [h2pos.ne', (Real.rpow_pos_of_pos hkpos _).ne', (Real.rpow_pos_of_pos hlog2 _).ne']
  refine Summable.of_nonneg_of_le (fun q => ?_) (fun q => ?_) hg_sum
  · split_ifs with hq
    · have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      positivity
    · exact le_rfl
  · simp only [g]
    split_ifs
    · exact le_rfl
    · exact hc_pos.le

/-- **Khinchin's Sharp Logarithmic Bound (1924, Theorem II):**
for every `ε > 0`, Lebesgue-almost every real number `x` has only finitely many rational
approximations with `|x - p / q| < 1 / (q² * (log q) ^ (1 + ε))`. -/
theorem ae_diophantine_log {ε : ℝ} (hε : 0 < ε) :
    volume { x : ℝ | Set.Infinite { q : ℕ | 2 ≤ q ∧
      ∃ p : ℤ, |x - (p : ℝ) / q| < 1 / ((q : ℝ) ^ 2 * (Real.log q) ^ (1 + ε)) } } = 0 := by
  let ψ : ℕ → ℝ := fun q => if 2 ≤ q then 1 / ((q : ℝ) * (Real.log q) ^ (1 + ε)) else 0
  have hψ_nonneg : ∀ q, 0 ≤ ψ q := by
    intro q
    simp only [ψ]
    split_ifs with hq
    · have hlog : 0 < Real.log q := Real.log_pos (by exact_mod_cast (by omega : 1 < q))
      positivity
    · exact le_rfl
  have hψ_sum : Summable ψ := summable_one_div_mul_log_rpow hε
  refine measure_mono_null ?_ (khinchin_convergence hψ_nonneg hψ_sum)
  intro x hx
  refine hx.mono ?_
  rintro q ⟨hq2, p, hp⟩
  refine ⟨by omega, p, ?_⟩
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hrew : ψ q / (q : ℝ) = 1 / ((q : ℝ) ^ 2 * (Real.log q) ^ (1 + ε)) := by
    simp only [ψ, hq2, ↓reduceIte]
    field_simp [hqR.ne']
  rwa [hrew]

/-- **Almost every real number is not Liouville:** the set of Liouville numbers has Lebesgue
measure `0` (immediate corollary of `ae_diophantine_power`). -/
theorem ae_not_liouville : volume { x : ℝ | Liouville x } = 0 := by
  refine measure_mono_null ?_ (ae_diophantine_power (ε := 1) zero_lt_one)
  intro x hx
  have hirr : Irrational x := hx.irrational
  rw [mem_ofPred_eq, Set.infinite_iff_exists_gt]
  intro M
  let S : Finset ℕ := Finset.Icc 1 (max M 1)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right M 1⟩⟩
  let f : ℕ → ℝ := fun q => |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)| / (q : ℝ)
  have hf_pos : ∀ q ∈ S, 0 < f q := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    refine div_pos (abs_pos.mpr ?_) hqR
    intro heq
    have hqx : (q : ℝ) * x = (round ((q : ℝ) * x) : ℝ) := sub_eq_zero.mp heq
    have hrat : (((round ((q : ℝ) * x) : ℚ) / (q : ℚ) : ℚ) : ℝ) = x := by
      push_cast
      rw [← hqx, mul_div_cancel_left₀ _ hqR.ne']
    exact hirr ⟨(round ((q : ℝ) * x) : ℚ) / (q : ℚ), hrat⟩
  obtain ⟨q₀, hq₀S, hq₀min⟩ := S.exists_min_image f hS_ne
  have hc_pos : 0 < f q₀ := hf_pos q₀ hq₀S
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / f q₀)
  let n : ℕ := max (m + 1) 3
  obtain ⟨a, b, hb1, _, hab⟩ := hx n
  have hb_pos : (0 : ℤ) < b := by omega
  have hbR : (1 : ℝ) < b := by exact_mod_cast hb1
  have hb2 : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : (2 : ℤ) ≤ b)
  have hn_ge : 3 ≤ n := le_max_right _ _
  have hb_gt_M : M < b.toNat := by
    by_contra hle
    push Not at hle
    have hb_mem : b.toNat ∈ S := Finset.mem_Icc.mpr ⟨by omega, le_trans hle (le_max_left M 1)⟩
    have hbq : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb_pos.le
    have hlb : f b.toNat ≤ |x - (a : ℝ) / b| := by
      simp only [f, hbq]
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < b),
        abs_sub_div_mul_eq (by linarith : (0 : ℝ) < b)]
      exact round_le ((b : ℝ) * x) a
    have hpow_ge : (m : ℝ) < (b : ℝ) ^ n := by
      have hm1 : (m : ℝ) < (n : ℝ) := by
        have : m < n := lt_of_lt_of_le (Nat.lt_succ_self m) (le_max_left _ _)
        exact_mod_cast this
      have hn_le_2n : (n : ℝ) < (2 : ℝ) ^ n := by
        exact_mod_cast Nat.lt_two_pow_self (n := n)
      exact lt_of_lt_of_le (lt_trans hm1 hn_le_2n) (pow_le_pow_left₀ (by norm_num) hb2 n)
    have hlt_c : 1 / (b : ℝ) ^ n < f q₀ := by
      have hm_pos : (0 : ℝ) < m := lt_trans (one_div_pos.mpr hc_pos) hm
      calc
        1 / (b : ℝ) ^ n < 1 / (m : ℝ) := one_div_lt_one_div_of_lt hm_pos hpow_ge
        _ < f q₀ := by
          rw [div_lt_iff₀ hm_pos]
          rwa [div_lt_iff₀ hc_pos, mul_comm] at hm
    linarith [hq₀min b.toNat hb_mem]
  refine ⟨b.toNat, ⟨by omega, a, ?_⟩, hb_gt_M⟩
  have hbq : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hb_pos.le
  rw [hbq]
  refine lt_of_lt_of_le hab ?_
  have hrpow : (b : ℝ) ^ ((2 : ℝ) + 1) ≤ (b : ℝ) ^ n := by
    have h21 : ((2 : ℝ) + 1) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h21, Real.rpow_natCast]
    exact pow_le_pow_right₀ (by linarith) hn_ge
  exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos (by linarith) _) hrpow

/-- **Dirichlet's Approximation Theorem:** for every `x ∈ ℝ` and `N ≥ 1`, there exist
`1 ≤ q ≤ N` and `p ∈ ℤ` such that `|q * x - p| ≤ 1 / (N + 1)` (hence `|x - p/q| < 1/q²`). -/
theorem dirichlet_approximation (x : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ (q : ℕ) (p : ℤ), 1 ≤ q ∧ q ≤ N ∧
      |(q : ℝ) * x - p| ≤ 1 / ((N : ℝ) + 1) := by
  obtain ⟨q, hq0, hqN, hbd⟩ := Real.exists_nat_abs_mul_sub_round_le x (by omega : 0 < N)
  exact ⟨q, round ((q : ℝ) * x), hq0, hqN, hbd⟩

/-- **Dirichlet's theorem for irrationals:** every irrational real number `x` admits infinitely
many positive denominators `q` with `∃ p : ℤ, |x - p / q| < 1 / q²`. -/
theorem dirichlet_infinite_approx {x : ℝ} (hx : Irrational x) :
    Set.Infinite { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < 1 / (q : ℝ) ^ 2 } := by
  rw [Set.infinite_iff_exists_gt]
  intro M
  let S : Finset ℕ := Finset.Icc 1 (max M 1)
  have hS_ne : S.Nonempty := ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, le_max_right M 1⟩⟩
  let f : ℕ → ℝ := fun q => |(q : ℝ) * x - (round ((q : ℝ) * x) : ℝ)|
  have hf_pos : ∀ q ∈ S, 0 < f q := by
    intro q hq
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    refine abs_pos.mpr fun heq => ?_
    have hqx : (q : ℝ) * x = (round ((q : ℝ) * x) : ℝ) := sub_eq_zero.mp heq
    have hrat : (((round ((q : ℝ) * x) : ℚ) / (q : ℚ) : ℚ) : ℝ) = x := by
      push_cast
      rw [← hqx, mul_div_cancel_left₀ _ hqR.ne']
    exact hx ⟨(round ((q : ℝ) * x) : ℚ) / (q : ℚ), hrat⟩
  obtain ⟨q₀, hq₀S, hq₀min⟩ := S.exists_min_image f hS_ne
  have hc_pos : 0 < f q₀ := hf_pos q₀ hq₀S
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / f q₀)
  let N : ℕ := max N₀ 1
  obtain ⟨q, p, hq1, hqN, hbd⟩ := dirichlet_approximation x (le_max_right N₀ 1)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hlt_c : |(q : ℝ) * x - p| < f q₀ := by
    have hN0_le : (N₀ : ℝ) ≤ N := Nat.cast_le.mpr (le_max_left N₀ 1)
    have h1 : 1 / f q₀ < (N : ℝ) + 1 := by linarith
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    calc
      |(q : ℝ) * x - p| ≤ 1 / ((N : ℝ) + 1) := hbd
      _ < f q₀ := by
        rw [div_lt_iff₀ hN1_pos]
        rwa [div_lt_iff₀ hc_pos, mul_comm] at h1
  have hq_gt_M : M < q := by
    by_contra hle
    push Not at hle
    have hq_mem : q ∈ S := Finset.mem_Icc.mpr ⟨hq1, le_trans hle (le_max_left M 1)⟩
    have hround : f q ≤ |(q : ℝ) * x - p| := round_le ((q : ℝ) * x) p
    linarith [hq₀min q hq_mem]
  refine ⟨q, ⟨by omega, p, ?_⟩, hq_gt_M⟩
  have hdiv : |x - (p : ℝ) / q| = |(q : ℝ) * x - p| / (q : ℝ) := by
    rw [eq_div_iff hqR.ne', abs_sub_div_mul_eq hqR]
  rw [hdiv]
  have hq_lt_N1 : (q : ℝ) < (N : ℝ) + 1 := by
    have : (q : ℝ) ≤ N := Nat.cast_le.mpr hqN
    linarith
  calc
    |(q : ℝ) * x - p| / (q : ℝ) ≤ (1 / ((N : ℝ) + 1)) / (q : ℝ) :=
      div_le_div_of_nonneg_right hbd hqR.le
    _ = 1 / (((N : ℝ) + 1) * (q : ℝ)) := by rw [div_div]
    _ < 1 / (q : ℝ) ^ 2 := by
      rw [sq]
      exact one_div_lt_one_div_of_lt (mul_pos hqR hqR) (mul_lt_mul_of_pos_right hq_lt_N1 hqR)

/-- The **irrationality exponent** (irrationality measure) of a real number `x`:
`μ(x) = sup { r ∈ ℝ | ∃^∞ q > 0, ∃ p ∈ ℤ, |x - p/q| < 1/q^r }`, valued in `ℝ≥0∞`. -/
noncomputable def irrationalityExponent (x : ℝ) : ℝ≥0∞ :=
  sSup { μ : ℝ≥0∞ | ∃ r : ℝ, ENNReal.ofReal r = μ ∧
    Set.Infinite { q : ℕ | 0 < q ∧ ∃ p : ℤ, |x - (p : ℝ) / q| < 1 / (q : ℝ) ^ r } }

/-- **Almost every real number has irrationality exponent exactly `2`:**
combining Dirichlet's theorem (`μ(x) ≥ 2` for every irrational `x`) with Khinchin's power-law
convergence bound (`μ(x) ≤ 2 + 1 / (k + 1)` for every `k : ℕ`, a.e.). -/
theorem ae_irrationality_measure_two :
    ∀ᵐ x ∂(volume : Measure ℝ), irrationalityExponent x = 2 := by
  have hrat_null : volume { x : ℝ | ¬ Irrational x } = 0 := by
    have hsub : { x : ℝ | ¬ Irrational x } ⊆ Set.range ((↑) : ℚ → ℝ) := by
      intro x hx
      simpa [Irrational] using hx
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  have hpow_null : volume (⋃ k : ℕ, { x : ℝ | Set.Infinite { q : ℕ | 0 < q ∧
      ∃ p : ℤ, |x - (p : ℝ) / q| < 1 / (q : ℝ) ^ (2 + 1 / ((k : ℝ) + 1)) } }) = 0 :=
    measure_iUnion_null fun k => ae_diophantine_power (by positivity)
  have hunion_null : volume ({ x : ℝ | ¬ Irrational x } ∪
      ⋃ k : ℕ, { x : ℝ | Set.Infinite { q : ℕ | 0 < q ∧
        ∃ p : ℤ, |x - (p : ℝ) / q| < 1 / (q : ℝ) ^ (2 + 1 / ((k : ℝ) + 1)) } }) = 0 :=
    measure_union_null hrat_null hpow_null
  filter_upwards [compl_mem_ae_iff.mpr hunion_null] with x hx
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, mem_iUnion, not_or, not_not,
    not_exists] at hx
  rcases hx with ⟨hirr, hfin⟩
  apply le_antisymm
  · refine sSup_le ?_
    rintro μ ⟨r, rfl, hinf⟩
    have hr_le : r ≤ 2 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨k, hk⟩ := exists_nat_gt (1 / (r - 2))
      have hsub : 2 + 1 / ((k : ℝ) + 1) ≤ r := by
        have hr2 : 0 < r - 2 := sub_pos.mpr hgt
        have hk1 : 1 / (r - 2) < (k : ℝ) + 1 := by linarith
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        have hinv : 1 / ((k : ℝ) + 1) < r - 2 := by
          rw [div_lt_iff₀ hk1_pos]
          rwa [div_lt_iff₀ hr2, mul_comm] at hk1
        linarith
      apply hfin k
      refine hinf.mono ?_
      rintro q ⟨hq, p, hp⟩
      refine ⟨hq, p, lt_of_lt_of_le hp ?_⟩
      have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      exact one_div_le_one_div_of_le (Real.rpow_pos_of_pos hqR _)
        (Real.rpow_le_rpow_of_exponent_le hq1 hsub)
    calc
      ENNReal.ofReal r ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hr_le
      _ = 2 := by norm_num
  · have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
    rw [h2]
    refine le_sSup ⟨2, rfl, ?_⟩
    simpa [Real.rpow_two] using dirichlet_infinite_approx hirr

/-- Measure-zero formulation of `ae_irrationality_measure_two`. -/
theorem volume_irrationalityExponent_ne_two :
    volume { x : ℝ | irrationalityExponent x ≠ 2 } = 0 := by
  simpa [ae_iff] using ae_irrationality_measure_two

/-! ### Section 3: Continued Fractions, Partial-Quotient Growth (§2), & Quadratic Contrast -/

/-- The `(n + 1)`-th partial quotient `a_{n+1}` of the simple continued fraction of `x`,
defined as `0` if the expansion terminates at or before step `n`. -/
noncomputable def cfPartQuot (x : ℝ) (n : ℕ) : ℝ :=
  ((GenContFract.of x).partDens.get? n).getD 0

/-- The `n`-th convergent denominator `q_n ∈ ℕ` of the simple continued fraction of `x`. -/
noncomputable def cfDen (x : ℝ) (n : ℕ) : ℕ :=
  Int.toNat ⌊(GenContFract.of x).dens n⌋

/-- Every auxiliary continuant of `GenContFract.of x` has an integer numerator and a nonnegative
integer denominator. -/
private lemma exists_int_nat_of_contsAux (x : ℝ) :
    ∀ n : ℕ, (∃ a : ℤ, ((GenContFract.of x).contsAux n).a = a) ∧
      (∃ b : ℕ, ((GenContFract.of x).contsAux n).b = b) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      rw [GenContFract.zeroth_contAux_eq_one_zero]
      exact ⟨⟨1, by simp⟩, ⟨0, by simp⟩⟩
    | 1 =>
      rw [GenContFract.first_contAux_eq_h_one, GenContFract.of_h_eq_floor]
      exact ⟨⟨⌊x⌋, rfl⟩, ⟨1, by simp⟩⟩
    | k + 2 =>
      rcases Option.eq_none_or_eq_some ((GenContFract.of x).s.get? k) with hnone | ⟨gp, hsome⟩
      · have hterm : (GenContFract.of x).contsAux (k + 2) =
            (GenContFract.of x).contsAux (k + 1) := by
          simp [GenContFract.contsAux, hnone]
        rw [hterm]
        exact ih (k + 1) (by omega)
      · have hrec := GenContFract.contsAux_recurrence hsome
          (rfl : (GenContFract.of x).contsAux k = _)
          (rfl : (GenContFract.of x).contsAux (k + 1) = _)
        obtain ⟨⟨a0, ha0⟩, ⟨b0, hb0⟩⟩ := ih k (by omega)
        obtain ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩ := ih (k + 1) (by omega)
        have hpa : gp.a = 1 :=
          GenContFract.of_partNum_eq_one (GenContFract.partNum_eq_s_a hsome)
        obtain ⟨z, hz⟩ :=
          GenContFract.exists_int_eq_of_partDen (GenContFract.partDen_eq_s_b hsome)
        have hgp_b_ge : 1 ≤ gp.b :=
          GenContFract.of_one_le_get?_partDen (GenContFract.partDen_eq_s_b hsome)
        have hz_nonneg : 0 ≤ z := by
          have : (0 : ℝ) ≤ z := by linarith
          exact_mod_cast this
        rw [hrec]
        simp only [ha0, hb0, ha1, hb1, hpa, hz, one_mul]
        refine ⟨⟨z * a1 + a0, by push_cast; ring⟩, ⟨z.toNat * b1 + b0, ?_⟩⟩
        have hz_eq : (z.toNat : ℝ) = (z : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hz_nonneg
        push_cast
        rw [hz_eq]

/-- Every convergent numerator of `GenContFract.of x` is an integer and every convergent
denominator equals `(cfDen x n : ℝ)`. -/
lemma exists_int_num_nat_den_of_gcf (x : ℝ) (n : ℕ) :
    (∃ p : ℤ, (GenContFract.of x).nums n = p) ∧
      (GenContFract.of x).dens n = (cfDen x n : ℝ) := by
  have h := exists_int_nat_of_contsAux x (n + 1)
  rw [GenContFract.num_eq_conts_a, GenContFract.den_eq_conts_b,
    GenContFract.nth_cont_eq_succ_nth_contAux]
  refine ⟨h.1, ?_⟩
  obtain ⟨q, hq⟩ := h.2
  simp only [cfDen, GenContFract.den_eq_conts_b, GenContFract.nth_cont_eq_succ_nth_contAux, hq,
    Int.floor_natCast, Int.toNat_natCast]

/-- Fundamental continued-fraction approximation bound for irrational `x`:
for every `n`, `cfDen x n ≥ Fib(n + 1) ≥ 1`, `cfPartQuot x n ≥ 1`, and there exists `p : ℤ`
with `|x - p / cfDen x n| ≤ 1 / (cfPartQuot x n * (cfDen x n)²)`. -/
lemma cf_convergent_approx_bound {x : ℝ} (hx : Irrational x) (n : ℕ) :
    Nat.fib (n + 1) ≤ cfDen x n ∧ 1 ≤ cfPartQuot x n ∧
      ∃ p : ℤ,
        |x - (p : ℝ) / cfDen x n| ≤ 1 / (cfPartQuot x n * (cfDen x n : ℝ) ^ 2) := by
  have hnt : ¬ (GenContFract.of x).Terminates := by
    rw [GenContFract.terminates_iff_rat]
    rintro ⟨q, rfl⟩
    exact hx ⟨q, rfl⟩
  have hnt_at : ∀ m, ¬ (GenContFract.of x).TerminatedAt m := fun m hm => hnt ⟨m, hm⟩
  have hne : (GenContFract.of x).partDens.get? n ≠ none := fun h =>
    hnt_at n (GenContFract.terminatedAt_iff_partDen_none.mpr h)
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hne
  have hpart : cfPartQuot x n = b := by simp [cfPartQuot, hb]
  have hb1 : 1 ≤ b := GenContFract.of_one_le_get?_partDen hb
  obtain ⟨⟨p, hp⟩, hq⟩ := exists_int_num_nat_den_of_gcf x n
  have hfib : (Nat.fib (n + 1) : ℝ) ≤ (GenContFract.of x).dens n :=
    GenContFract.succ_nth_fib_le_of_nth_den (Or.inr (hnt_at (n - 1)))
  rw [hq] at hfib
  refine ⟨by exact_mod_cast hfib, by rwa [hpart], p, ?_⟩
  have hbd := GenContFract.abs_sub_convergents_le' hb
  rw [GenContFract.conv_eq_num_div_den, hp, hq] at hbd
  rw [hpart]
  convert hbd using 2
  ring

private lemma tendsto_fib_succ_atTop : Tendsto (fun n => Nat.fib (n + 1)) atTop atTop := by
  have hle : ∀ n, n ≤ Nat.fib (n + 1) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      match n with
      | 0 => simp
      | 1 => simp
      | 2 => simp [Nat.fib_add_two]
      | k + 3 =>
        have h1 : k + 2 ≤ Nat.fib (k + 3) := ih (k + 2) (by omega)
        have h2 : k + 1 ≤ Nat.fib (k + 2) := ih (k + 1) (by omega)
        have hrec : Nat.fib (k + 4) = Nat.fib (k + 2) + Nat.fib (k + 3) := Nat.fib_add_two
        show k + 3 ≤ Nat.fib (k + 4)
        omega
  exact tendsto_atTop_mono hle tendsto_id

/-- **Khinchin's Partial-Quotient Growth Theorem (sharp form, 1924 §2):**
for every positive `φ : ℕ → ℝ` with `∑ 1 / (q * φ q) < ∞`, Lebesgue-almost every real
number `x` satisfies `a_{n+1}(x) ≤ φ(q_n(x))` for all sufficiently large `n`. -/
theorem ae_partial_quotient_bound_sharp {φ : ℕ → ℝ} (hφ : ∀ q, 0 < φ q)
    (hs : Summable (fun q : ℕ => 1 / ((q : ℝ) * φ q))) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ∀ᶠ n in Filter.atTop, cfPartQuot x n ≤ φ (cfDen x n) := by
  have hrat_null : volume { x : ℝ | ¬ Irrational x } = 0 := by
    have hsub : { x : ℝ | ¬ Irrational x } ⊆ Set.range ((↑) : ℚ → ℝ) := by
      intro x hx
      simpa [Irrational] using hx
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  let ψ : ℕ → ℝ := fun q => 1 / ((q : ℝ) * φ q)
  have hψ_nonneg : ∀ q, 0 ≤ ψ q := fun q => by
    simp only [ψ]
    exact div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg q) (hφ q).le)
  have hwa_null : volume (WellApprox ψ) = 0 := khinchin_convergence hψ_nonneg hs
  filter_upwards [compl_mem_ae_iff.mpr (measure_union_null hrat_null hwa_null)] with x hx
  simp only [mem_compl_iff, mem_union, mem_ofPred_eq, not_or, not_not] at hx
  rcases hx with ⟨hirr, hnotwa⟩
  by_contra hnot_ev
  rw [Filter.not_eventually] at hnot_ev
  have hinf_n : { n : ℕ | φ (cfDen x n) < cfPartQuot x n }.Infinite := by
    rw [Set.infinite_iff_exists_gt]
    intro N
    obtain ⟨n, hn, hlt⟩ := (Filter.frequently_atTop.mp hnot_ev) (N + 1)
    exact ⟨n, not_le.mp hlt, by omega⟩
  have hden_tendsto : Tendsto (cfDen x) atTop atTop :=
    tendsto_atTop_mono (fun n => (cf_convergent_approx_bound hirr n).1) tendsto_fib_succ_atTop
  apply hnotwa
  rw [WellApprox, mem_ofPred_eq, Set.infinite_iff_exists_gt]
  intro M
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hden_tendsto.eventually_ge_atTop (M + 1))
  obtain ⟨n, hn_lt, hn_gt⟩ := hinf_n.exists_gt N
  have hq_gt : M < cfDen x n := by
    have := hN n hn_gt.le
    omega
  obtain ⟨_, _, p, hbd⟩ := cf_convergent_approx_bound hirr n
  have hq_pos : 0 < cfDen x n := by omega
  have hqR : (0 : ℝ) < cfDen x n := Nat.cast_pos.mpr hq_pos
  have hlt_approx : |x - (p : ℝ) / cfDen x n| < ψ (cfDen x n) / (cfDen x n : ℝ) := by
    have hmul_lt : φ (cfDen x n) * (cfDen x n : ℝ) ^ 2 <
        cfPartQuot x n * (cfDen x n : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hn_lt (sq_pos_of_pos hqR)
    have hden_pos : 0 < φ (cfDen x n) * (cfDen x n : ℝ) ^ 2 :=
      mul_pos (hφ _) (sq_pos_of_pos hqR)
    calc
      |x - (p : ℝ) / cfDen x n|
          ≤ 1 / (cfPartQuot x n * (cfDen x n : ℝ) ^ 2) := hbd
      _ < 1 / (φ (cfDen x n) * (cfDen x n : ℝ) ^ 2) :=
          one_div_lt_one_div_of_lt hden_pos hmul_lt
      _ = ψ (cfDen x n) / (cfDen x n : ℝ) := by
          simp only [ψ]
          field_simp [hqR.ne', (hφ _).ne']
  exact ⟨cfDen x n, ⟨hq_pos, p, hlt_approx⟩, hq_gt⟩

/-- **Khinchin's Partial-Quotient Growth Theorem (1924, §2):**
for every positive function `φ : ℕ → ℝ` with `∑ 1 / φ q < ∞`, Lebesgue-almost every real
number `x` satisfies `a_{n+1}(x) ≤ φ(q_n(x))` for all sufficiently large `n`. -/
theorem ae_partial_quotient_bound {φ : ℕ → ℝ} (hφ : ∀ q, 0 < φ q)
    (hs : Summable (fun q : ℕ => 1 / φ q)) :
    ∀ᵐ x ∂(volume : Measure ℝ),
      ∀ᶠ n in Filter.atTop, cfPartQuot x n ≤ φ (cfDen x n) := by
  refine ae_partial_quotient_bound_sharp hφ ?_
  refine Summable.of_nonneg_of_le
    (fun q => div_nonneg zero_le_one (mul_nonneg (Nat.cast_nonneg q) (hφ q).le))
    (fun q => ?_) hs
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp only [Nat.cast_zero, zero_mul, div_zero]
    exact div_nonneg zero_le_one (hφ 0).le
  · have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
    exact one_div_le_one_div_of_le (hφ q) (le_mul_of_one_le_left (hφ q).le hq1)

/-- **Logarithmic partial-quotient growth bound:** for every `ε > 0`, Lebesgue-almost every real
number `x` satisfies `a_{n+1}(x) ≤ (log q_n(x)) ^ (1 + ε)` eventually. -/
theorem ae_partial_quotient_log_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ᶠ n in Filter.atTop,
      cfPartQuot x n ≤ (Real.log (cfDen x n)) ^ (1 + ε) := by
  let φ : ℕ → ℝ := fun q => if 2 ≤ q then (Real.log q) ^ (1 + ε) else 1
  have hφ_pos : ∀ q, 0 < φ q := by
    intro q
    simp only [φ]
    split_ifs with hq
    · exact Real.rpow_pos_of_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < q))) _
    · exact zero_lt_one
  have hs : Summable (fun q : ℕ => 1 / ((q : ℝ) * φ q)) := by
    have hs_log := summable_one_div_mul_log_rpow hε
    have hdiff : Summable (fun q : ℕ =>
        (1 / ((q : ℝ) * φ q)) -
          (if 2 ≤ q then 1 / ((q : ℝ) * (Real.log q) ^ (1 + ε)) else 0)) := by
      refine summable_of_ne_finset_zero (s := Finset.range 2) fun q hq => ?_
      have hq2 : 2 ≤ q := by
        simp only [Finset.mem_range, not_lt] at hq
        exact hq
      simp only [φ, hq2, ↓reduceIte, sub_self]
    simpa using hdiff.add hs_log
  have hrat_null : volume { x : ℝ | ¬ Irrational x } = 0 := by
    have hsub : { x : ℝ | ¬ Irrational x } ⊆ Set.range ((↑) : ℚ → ℝ) := by
      intro x hx
      simpa [Irrational] using hx
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  filter_upwards [ae_partial_quotient_bound_sharp hφ_pos hs,
    compl_mem_ae_iff.mpr hrat_null] with x hx hxr
  have hirr : Irrational x := by simpa using hxr
  have hden_tendsto : Tendsto (cfDen x) atTop atTop :=
    tendsto_atTop_mono (fun n => (cf_convergent_approx_bound hirr n).1) tendsto_fib_succ_atTop
  filter_upwards [hx, hden_tendsto.eventually_ge_atTop 2] with n hn hge2
  simpa [φ, hge2] using hn

/-- **Khinchin's `q_n * (log q_n)^(1 + ε)` partial-quotient bound:** for every `ε > 0`,
Lebesgue-almost every `x` satisfies `a_{n+1}(x) ≤ q_n(x) * (log q_n(x)) ^ (1 + ε)` eventually. -/
theorem ae_partial_quotient_mul_log_bound {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ x ∂(volume : Measure ℝ), ∀ᶠ n in Filter.atTop,
      cfPartQuot x n ≤ (cfDen x n : ℝ) * (Real.log (cfDen x n)) ^ (1 + ε) := by
  have hrat_null : volume { x : ℝ | ¬ Irrational x } = 0 := by
    have hsub : { x : ℝ | ¬ Irrational x } ⊆ Set.range ((↑) : ℚ → ℝ) := by
      intro x hx
      simpa [Irrational] using hx
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  filter_upwards [ae_partial_quotient_log_bound hε,
    compl_mem_ae_iff.mpr hrat_null] with x hx hxr
  have hirr : Irrational x := by simpa using hxr
  have hden_tendsto : Tendsto (cfDen x) atTop atTop :=
    tendsto_atTop_mono (fun n => (cf_convergent_approx_bound hirr n).1) tendsto_fib_succ_atTop
  filter_upwards [hx, hden_tendsto.eventually_ge_atTop 2] with n hn hge2
  have hq1 : (1 : ℝ) ≤ cfDen x n := by exact_mod_cast (by omega : 1 ≤ cfDen x n)
  have hlog_nn : 0 ≤ (Real.log (cfDen x n)) ^ (1 + ε) :=
    Real.rpow_nonneg (Real.log_nonneg hq1) _
  exact hn.trans (le_mul_of_one_le_left hlog_nn hq1)

/-- Explicit quadratic-irrational lower bound for `√2`:
for all `p : ℤ` and `q : ℕ` with `0 < q`, `(1 / 4) / q² ≤ |√2 - p / q|`. -/
lemma sqrt_two_abs_sub_ge (p : ℤ) {q : ℕ} (hq : 0 < q) :
    (1 / 4 : ℝ) / (q : ℝ) ^ 2 ≤ |Real.sqrt 2 - (p : ℝ) / q| := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  by_cases hbig : 1 ≤ |Real.sqrt 2 - (p : ℝ) / q|
  · have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ q := by exact_mod_cast hq
      nlinarith
    calc
      (1 / 4 : ℝ) / (q : ℝ) ^ 2 ≤ (1 / 4 : ℝ) / 1 :=
        div_le_div_of_nonneg_left (by norm_num) zero_lt_one hq1
      _ ≤ 1 := by norm_num
      _ ≤ |Real.sqrt 2 - (p : ℝ) / q| := hbig
  · push Not at hbig
    have hsqrt2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have hsum_le : |Real.sqrt 2 + (p : ℝ) / q| ≤ 4 := by
      have hrewrite : Real.sqrt 2 + (p : ℝ) / q =
          2 * Real.sqrt 2 - (Real.sqrt 2 - (p : ℝ) / q) := by ring
      rw [hrewrite]
      calc
        |2 * Real.sqrt 2 - (Real.sqrt 2 - (p : ℝ) / q)|
            ≤ |2 * Real.sqrt 2| + |Real.sqrt 2 - (p : ℝ) / q| := abs_sub _ _
        _ = 2 * Real.sqrt 2 + |Real.sqrt 2 - (p : ℝ) / q| := by
            rw [abs_of_nonneg (by positivity)]
        _ ≤ 4 := by linarith
    have hne : (2 : ℤ) * (q : ℤ) ^ 2 - p ^ 2 ≠ 0 := by
      intro heq
      have hsq : (p : ℝ) ^ 2 = 2 * (q : ℝ) ^ 2 := by
        have : p ^ 2 = 2 * (q : ℤ) ^ 2 := by linarith
        exact_mod_cast this
      have hdiv_sq : ((p : ℝ) / q) ^ 2 = 2 := by
        rw [div_pow, hsq]
        field_simp [hqR.ne']
      have hrat_eq : Real.sqrt 2 = |(p : ℝ) / q| := by
        rw [← hdiv_sq, Real.sqrt_sq_eq_abs]
      exact irrational_sqrt_two ⟨|(p : ℚ) / (q : ℚ)|, by push_cast; exact hrat_eq.symm⟩
    have hint_ge : (1 : ℝ) ≤ |(2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| := by
      have h1 : (1 : ℤ) ≤ |(2 : ℤ) * (q : ℤ) ^ 2 - p ^ 2| := Int.one_le_abs hne
      exact_mod_cast h1
    have hprod : |Real.sqrt 2 - (p : ℝ) / q| * |Real.sqrt 2 + (p : ℝ) / q| =
        |(2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2 := by
      rw [← abs_mul, mul_comm, ← sq_sub_sq,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), div_pow]
      have hsub : (2 : ℝ) - (p : ℝ) ^ 2 / (q : ℝ) ^ 2 =
          ((2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2) / (q : ℝ) ^ 2 := by
        field_simp [hqR.ne']
      rw [hsub, abs_div, abs_of_pos (sq_pos_of_pos hqR)]
    have h1 : 1 / (q : ℝ) ^ 2 ≤ |Real.sqrt 2 - (p : ℝ) / q| * 4 := by
      calc
        1 / (q : ℝ) ^ 2 ≤ |(2 : ℝ) * (q : ℝ) ^ 2 - (p : ℝ) ^ 2| / (q : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hint_ge (sq_nonneg _)
        _ = |Real.sqrt 2 - (p : ℝ) / q| * |Real.sqrt 2 + (p : ℝ) / q| := hprod.symm
        _ ≤ |Real.sqrt 2 - (p : ℝ) / q| * 4 :=
          mul_le_mul_of_nonneg_left hsum_le (abs_nonneg _)
    have h2 : (1 / 4 : ℝ) / (q : ℝ) ^ 2 = (1 / (q : ℝ) ^ 2) / 4 := by ring
    rw [h2]
    linarith

/-- **Badly approximable contrast (quadratic irrational `√2`):**
there exists `c > 0` such that `c / q² ≤ |√2 - p / q|` for all integers `p` and positive
integers `q`, showing why `ψ(q) = c / q` is the exact borderline of Diophantine approximation. -/
theorem sqrt_two_badly_approximable :
    ∃ c : ℝ, 0 < c ∧ ∀ (p : ℤ) (q : ℕ), 0 < q →
      c / (q : ℝ) ^ 2 ≤ |Real.sqrt 2 - (p : ℝ) / q| :=
  ⟨1 / 4, by norm_num, fun p _ hq => sqrt_two_abs_sub_ge p hq⟩

/-- As a corollary of `sqrt_two_abs_sub_ge`, `√2` is not `(1 / (4 q))`-well-approximable. -/
theorem sqrt_two_not_mem_wellApprox :
    Real.sqrt 2 ∉ WellApprox (fun q : ℕ => 1 / (4 * (q : ℝ))) := by
  intro hmem
  obtain ⟨q, hq, p, hp⟩ := hmem.nonempty
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hle := sqrt_two_abs_sub_ge p hq
  have heq : (1 / (4 * (q : ℝ))) / (q : ℝ) = (1 / 4 : ℝ) / (q : ℝ) ^ 2 := by
    field_simp [hqR.ne']
  linarith

end SovietLean.Khinchin1924
