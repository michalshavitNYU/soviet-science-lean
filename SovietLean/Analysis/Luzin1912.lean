module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.Perfect
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Luzin (1912), *Sur les propriétés des fonctions mesurables*

Entry: `entries/analysis/1912-luzin-proprietes-fonctions-mesurables/`.

Luzin's three-page note in the *Comptes Rendus* (t. 154, 1912, pp. 1688–1690) announces what is
now called **Luzin's theorem**. For a function `f` on the interval `0 ≤ x ≤ 1` he calls the
following the **"C-property"** (property (C) of the note):

> for every `ε > 0` there is a perfect, nowhere dense set `P` in the interval such that
> 1° `f` is continuous on `P` (relatively to `P`), and 2° the measure of `P` exceeds `1 - ε`.

He proves that a limit almost everywhere of functions with the C-property has the C-property
(via Egorov's theorem), and states the **general theorem**: *every measurable function on
`0 ≤ x ≤ 1` has the C-property; conversely, every function with the C-property is measurable.*
As consequences, he states:
* *every measurable function on `[0, 1]` is the sum of a series of polynomials converging
  absolutely to it at every point outside a set of measure zero;*
* **Theorem I**: *there exists no continuous function `F(x)` having `dF/dx = +∞` or
  `dF/dx = -∞` on a set of positive measure;*
* **Theorem II (General theorem)**: *if `f(x)` is a measurable function on `0 ≤ x ≤ 1` and
  finite everywhere except perhaps on a set of measure zero, there exists a continuous function
  `F(x)` on `0 ≤ x ≤ 1` whose ordinary derivative equals `f(x)` almost everywhere.*

## Formal version

* The interval `0 ≤ x ≤ 1` is `Set.Icc (0 : ℝ) 1`; "measure" is Lebesgue measure `volume`.
* A function "defined on the interval" is a function `f : ℝ → ℝ`; only its values on
  `[0, 1]` matter in every statement below. For Theorem II, we also provide the extended-real
  form for `f : ℝ → EReal` finite almost everywhere on `[0, 1]`.
* "Measurable" (in the sense of Lebesgue) is `AEMeasurable f (volume.restrict (Icc 0 1))`:
  `f` agrees a.e. on `[0, 1]` with a Borel function, which for real-valued (and `EReal`-valued)
  functions is exactly Lebesgue measurability on `[0, 1]`.
* "Perfect" is Mathlib's `Perfect` (closed, no isolated points). "Non dense" (*non dense*,
  in the usage of Baire and Borel) is "nowhere dense", Mathlib's `IsNowhereDense`.
* "Continuous on `P` relatively to `P`" is `ContinuousOn f P`.
* "The measure of `P` exceeds `1 - ε`" is `ENNReal.ofReal (1 - ε) < volume P`.
* For Theorem I, `dF/dx = +∞` (resp. `-∞`) is formalized via the difference quotient
  `(F y - F x) / (y - x)` tending to `atTop` (resp. `atBot`) along `𝓝[≠] x`
  (`HasInfiniteDerivAt` and `HasNegInfiniteDerivAt`). We also prove the stronger one-sided
  statement (`HasRightInfiniteDerivAt`, along `𝓝[>] x`), and without assuming continuity of `F`.
* For Theorem II, the primitive `F : ℝ → ℝ` is globally `Continuous` on `ℝ` (hence continuous
  on `[0, 1]`), and "ordinary derivative" is `HasDerivAt F (f x) x` (in the `EReal` version,
  `DifferentiableAt ℝ F x ∧ ((deriv F x : ℝ) : EReal) = f x`).

| Note | Lean | |
|---|---|---|
| definition of the C-property | `CProperty` | definition |
| general theorem: measurable ⇒ C-property | `cProperty_of_aemeasurable` | proved |
| converse: C-property ⇒ measurable | `aemeasurable_of_cProperty` | proved |
| both together | `aemeasurable_iff_cProperty` | proved |
| a.e. limit of C-functions is a C-function | `cProperty_of_tendsto` | proved |
| `f = g` off measure `< ε`, `g` continuous (modern) | `exists_continuous_eq_off` | proved |
| series of polynomials converging absolutely a.e. to `f` | `exists_polynomial_series` | proved |
| Theorem I (one-sided `+∞` strengthening) | `measure_hasRightInfiniteDerivAt_eq_zero` | proved |
| Theorem I (two-sided `+∞` / `-∞`, general `f`) | `measure_infinite_deriv_eq_zero` | proved |
| Theorem I (no continuous `F` with derivative `±∞` on pos. measure) | `not_exists_continuous_infinite_deriv` | proved |
| Theorem II (every measurable `f : ℝ → ℝ` is an a.e. derivative) | `exists_continuous_ae_hasDerivAt` | proved |
| Theorem II (a.e. finite `f : ℝ → EReal` is an a.e. derivative) | `exists_continuous_ae_hasDerivAt_ereal` | proved |

Mathlib (v4.35) has no Luzin theorem, so the proofs are written here. The C-property proofs use
the regularity of Lebesgue measure: for each set `U` in a countable basis of `ℝ`, squeeze
`f⁻¹(U)` and its complement between closed sets up to a small error; on the intersection `K` of
all these closed sets, `f⁻¹(U) ∩ K` is relatively open. Removing small balls around the
rationals makes the set nowhere dense, and the Cantor–Bendixson theorem
(`exists_countable_union_perfect_of_isClosed`) removes a countable, hence null, part to make it
perfect. The polynomial series uses Weierstrass's theorem (`exists_polynomial_near_continuousMap`),
Tietze's extension theorem and the Borel–Cantelli lemma (`ae_eventually_notMem`).

Theorem I decomposes `{x | HasRightInfiniteDerivAt f x}` into countably many subsets on each of
which `f` is monotone, and applies Mathlib's Lebesgue differentiation theorem for monotone
functions (`MonotoneOn.ae_differentiableWithinAt_of_mem`, by the Mathlib authors): outside the
countable set of right-isolated points, a finite derivative within the set contradicts the
`+∞` right-hand limit of slopes.

Theorem II constructs `F = ∑' n, Φₙ` inductively: at step `n`, Luzin's C-property produces a
compact nowhere dense set `Kₙ ⊆ (0, 1)` disjoint from the previously handled compact set
`Eₙ = {0, 1} ∪ ⋃_{j < n} Kⱼ` capturing at least half the remaining measure, on which the
residual `f - ∑_{j < n} Φ'ⱼ` agrees with a continuous function `hₙ` (via Tietze). Integrating
`Kₙ.indicator hₙ` (differentiable a.e. to `Kₙ.indicator hₙ` by Mathlib's Lebesgue
differentiation theorem `LocallyIntegrable.ae_hasDerivAt_integral`, by Yizheng Zhu) and
subtracting a `C¹` piecewise-cubic ramp function supported inside finitely many small gaps in
`Kₙᶜ` keeps `|Φₙ| ≤ 2⁻ⁿ` and `|Φₙ(x)| ≤ 2⁻ⁿ |x - e|²` for all `e ∈ Eₙ` without altering the
derivative on `Kₙ`. The uniform bound makes `F` continuous, and the quadratic bound makes the
tail `∑_{k > N} Φₖ` have derivative `0` at every point of `K_N`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology Metric
open scoped ENNReal NNReal

namespace SovietLean.Luzin1912

/-- Luzin's **C-property** of a function `f` on `0 ≤ x ≤ 1`: for every `ε > 0` there is a
perfect, nowhere dense set `P ⊆ [0, 1]` on which `f` is continuous (relatively to `P`) and whose
measure exceeds `1 - ε`. -/
def CProperty (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P ⊆ Icc (0 : ℝ) 1, Perfect P ∧ IsNowhereDense P ∧ ContinuousOn f P ∧
    ENNReal.ofReal (1 - ε) < volume P

/-- Core of Luzin's theorem for a Borel function: a closed set `K` of almost full measure in
`[0, 1]` on which `g` is continuous. -/
lemma exists_isClosed_continuousOn_of_measurable {g : ℝ → ℝ} (hg : Measurable g)
    {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K, IsClosed K ∧ volume (Icc (0 : ℝ) 1 \ K) < ε ∧ ContinuousOn g K := by
  set I := Icc (0 : ℝ) 1
  set B := TopologicalSpace.countableBasis ℝ
  have : Countable B := (TopologicalSpace.countable_countableBasis ℝ).to_subtype
  obtain ⟨δ, δpos, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε B
  have hIfin : volume I ≠ ∞ := measure_Icc_lt_top.ne
  have key : ∀ b : B, ∃ F G : Set ℝ, F ⊆ g ⁻¹' b ∧ G ⊆ (g ⁻¹' b)ᶜ ∧ IsClosed F ∧ IsClosed G ∧
      volume (I \ (F ∪ G)) < δ b := by
    intro b
    have hbm : MeasurableSet (g ⁻¹' (b : Set ℝ)) :=
      hg ((TopologicalSpace.isOpen_of_mem_countableBasis b.2).measurableSet)
    have h2 : δ b / 2 ≠ 0 := (ENNReal.half_pos (δpos b).ne').ne'
    obtain ⟨F, hFA, hFc, hF⟩ := (hbm.inter measurableSet_Icc).exists_isClosed_sdiff_lt
      (μ := volume) (measure_mono inter_subset_right |>.trans_lt measure_Icc_lt_top).ne h2
    obtain ⟨G, hGA, hGc, hG⟩ := (hbm.compl.inter measurableSet_Icc).exists_isClosed_sdiff_lt
      (μ := volume) (measure_mono inter_subset_right |>.trans_lt measure_Icc_lt_top).ne h2
    refine ⟨F, G, hFA.trans inter_subset_left, hGA.trans inter_subset_left, hFc, hGc, ?_⟩
    calc volume (I \ (F ∪ G))
        ≤ volume ((g ⁻¹' b ∩ I) \ F ∪ ((g ⁻¹' b)ᶜ ∩ I) \ G) := by
          refine measure_mono fun x hx => ?_
          by_cases h : x ∈ g ⁻¹' b
          · exact Or.inl ⟨⟨h, hx.1⟩, fun hF => hx.2 (Or.inl hF)⟩
          · exact Or.inr ⟨⟨h, hx.1⟩, fun hG => hx.2 (Or.inr hG)⟩
      _ ≤ volume ((g ⁻¹' b ∩ I) \ F) + volume (((g ⁻¹' b)ᶜ ∩ I) \ G) := measure_union_le _ _
      _ < δ b / 2 + δ b / 2 := ENNReal.add_lt_add hF hG
      _ = δ b := ENNReal.add_halves _
  choose F G hFA hGA hFc hGc hFG using key
  refine ⟨⋂ b, (F b ∪ G b), isClosed_iInter fun b => (hFc b).union (hGc b), ?_, ?_⟩
  · rw [sdiff_iInter]
    calc volume (⋃ b, I \ (F b ∪ G b)) ≤ ∑' b, volume (I \ (F b ∪ G b)) := measure_iUnion_le _
      _ ≤ ∑' b, δ b := ENNReal.tsum_le_tsum fun b => (hFG b).le
      _ < ε := hδ
  · rw [continuousOn_iff_continuous_domRestrict,
      (TopologicalSpace.isBasis_countableBasis ℝ).continuous_iff]
    intro s hs
    have : (⋂ b, (F b ∪ G b)).domRestrict g ⁻¹' s = Subtype.val ⁻¹' (G ⟨s, hs⟩)ᶜ := by
      ext ⟨x, hx⟩
      have hx' := mem_iInter.1 hx ⟨s, hs⟩
      simp only [mem_preimage, Set.domRestrict_apply, mem_compl_iff]
      constructor
      · intro hgx hG
        exact hGA ⟨s, hs⟩ hG hgx
      · intro hG
        rcases hx' with hF | hG'
        · exact hFA ⟨s, hs⟩ hF
        · exact absurd hG' hG
    rw [this]
    exact (hGc _).isOpen_compl.preimage continuous_subtype_val

/-- Luzin's theorem for an a.e.-measurable function, closed-set form. -/
lemma exists_isClosed_continuousOn {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ K ⊆ Icc (0 : ℝ) 1, IsClosed K ∧ volume (Icc (0 : ℝ) 1 \ K) < ε ∧ ContinuousOn f K := by
  set I := Icc (0 : ℝ) 1
  have h2 : ε / 2 ≠ 0 := (ENNReal.half_pos hε).ne'
  obtain ⟨K, hKc, hK, hKf⟩ := exists_isClosed_continuousOn_of_measurable hf.measurable_mk h2
  have hN : volume ({x | f x ≠ hf.mk f x} ∩ I) = 0 := by
    have := ae_iff.1 hf.ae_eq_mk
    rwa [Measure.restrict_apply' measurableSet_Icc] at this
  obtain ⟨U, hNU, hUo, hU⟩ :=
    Set.exists_isOpen_lt_of_lt _ (ε / 2) (by rw [hN]; exact pos_iff_ne_zero.2 h2)
  refine ⟨K ∩ Uᶜ ∩ I, inter_subset_right, (hKc.inter hUo.isClosed_compl).inter isClosed_Icc,
    ?_, ?_⟩
  · calc volume (I \ (K ∩ Uᶜ ∩ I)) ≤ volume ((I \ K) ∪ U) := by
          refine measure_mono fun x hx => ?_
          by_cases hxK : x ∈ K
          · by_cases hxU : x ∈ U
            · exact Or.inr hxU
            · exact absurd ⟨⟨hxK, hxU⟩, hx.1⟩ hx.2
          · exact Or.inl ⟨hx.1, hxK⟩
      _ ≤ volume (I \ K) + volume U := measure_union_le _ _
      _ < ε / 2 + ε / 2 := ENNReal.add_lt_add hK hU
      _ = ε := ENNReal.add_halves _
  · refine (hKf.mono (inter_subset_left.trans inter_subset_left)).congr fun x hx => ?_
    by_contra h
    exact hx.1.2 (hNU ⟨h, hx.2⟩)

/-- Passing from "the complement has small measure" to Luzin's "the measure exceeds `1 - ε`". -/
lemma ofReal_one_sub_lt {P : Set ℝ} (hPI : P ⊆ Icc (0 : ℝ) 1) (hPm : MeasurableSet P) {ε : ℝ}
    (h : volume (Icc (0 : ℝ) 1 \ P) < ENNReal.ofReal (min ε 1)) :
    ENNReal.ofReal (1 - ε) < volume P := by
  have hfin : volume P ≠ ∞ := (measure_mono hPI |>.trans_lt measure_Icc_lt_top).ne
  rw [measure_sdiff hPI hPm.nullMeasurableSet hfin, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one] at h
  have hmin : 0 ≤ min ε 1 := (ENNReal.ofReal_pos.1 (lt_of_le_of_lt zero_le h)).le
  calc ENNReal.ofReal (1 - ε) ≤ ENNReal.ofReal (1 - min ε 1) :=
        ENNReal.ofReal_le_ofReal (by linarith [min_le_left ε 1])
    _ = 1 - ENNReal.ofReal (min ε 1) := by rw [ENNReal.ofReal_sub _ hmin, ENNReal.ofReal_one]
    _ < volume P := ENNReal.sub_lt_of_sub_lt (ENNReal.ofReal_le_one.2 (min_le_right _ _))
        (Or.inl ENNReal.one_ne_top) h

/-- Conversely, Luzin's "the measure exceeds `1 - ε`" bounds the measure of the complement. -/
lemma measure_sdiff_le_of_lt {P : Set ℝ} (hPI : P ⊆ Icc (0 : ℝ) 1) (hPm : MeasurableSet P)
    {ε : ℝ} (h : ENNReal.ofReal (1 - ε) < volume P) :
    volume (Icc (0 : ℝ) 1 \ P) ≤ ENNReal.ofReal ε := by
  have hfin : volume P ≠ ∞ := (measure_mono hPI |>.trans_lt measure_Icc_lt_top).ne
  rw [measure_sdiff hPI hPm.nullMeasurableSet hfin, Real.volume_Icc, sub_zero,
    ENNReal.ofReal_one, tsub_le_iff_right]
  calc (1 : ℝ≥0∞) = ENNReal.ofReal (ε + (1 - ε)) := by rw [add_sub_cancel, ENNReal.ofReal_one]
    _ ≤ ENNReal.ofReal ε + ENNReal.ofReal (1 - ε) := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ε + volume P := add_le_add le_rfl h.le

/-- **Luzin's general theorem.** If `f` is a measurable function on `0 ≤ x ≤ 1`, then for every
`ε > 0` there is a perfect, nowhere dense set `P ⊆ [0, 1]` such that 1° `f` is continuous on `P`
(relatively to `P`) and 2° the measure of `P` exceeds `1 - ε`. -/
theorem cProperty_of_aemeasurable {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) : CProperty f := by
  intro ε hε
  set I := Icc (0 : ℝ) 1
  set η := ENNReal.ofReal (min ε 1)
  have hη : η ≠ 0 := (ENNReal.ofReal_pos.2 (lt_min hε one_pos)).ne'
  have h2 : η / 2 ≠ 0 := (ENNReal.half_pos hη).ne'
  obtain ⟨K, hKI, hKc, hK, hKf⟩ := exists_isClosed_continuousOn hf h2
  -- small balls around the rationals
  obtain ⟨r, rpos, hr⟩ := ENNReal.exists_pos_sum_of_countable h2 ℚ
  set U := ⋃ q : ℚ, ball (q : ℝ) ((r q : ℝ) / 2)
  have hUo : IsOpen U := isOpen_iUnion fun q => isOpen_ball
  have hU : volume U < η / 2 := by
    calc volume U ≤ ∑' q : ℚ, volume (ball (q : ℝ) ((r q : ℝ) / 2)) := measure_iUnion_le _
      _ = ∑' q : ℚ, (r q : ℝ≥0∞) := by
          congr 1; ext q
          rw [Real.volume_ball, mul_div_cancel₀ _ two_ne_zero, ENNReal.ofReal_coe_nnreal]
      _ < η / 2 := hr
  set L := K ∩ Uᶜ
  have hLc : IsClosed L := hKc.inter hUo.isClosed_compl
  have hLint : interior L = ∅ := by
    by_contra hne
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open isOpen_interior
      (nonempty_iff_ne_empty.2 hne)
    have hqU : (q : ℝ) ∈ U := mem_iUnion.2 ⟨q, mem_ball_self (half_pos (rpos q))⟩
    exact (interior_subset hq).2 hqU
  obtain ⟨V, D, hV, hD, hLVD⟩ := exists_countable_union_perfect_of_isClosed hLc
  have hDL : D ⊆ L := hLVD ▸ subset_union_right
  refine ⟨D, hDL.trans (inter_subset_left.trans hKI), hD,
    hD.closed.isNowhereDense_iff.2 (subset_empty_iff.1 (hLint ▸ interior_mono hDL)),
    hKf.mono (hDL.trans inter_subset_left), ofReal_one_sub_lt
      (hDL.trans (inter_subset_left.trans hKI)) hD.closed.measurableSet ?_⟩
  calc volume (I \ D) ≤ volume ((I \ K) ∪ U ∪ V) := by
        refine measure_mono fun x hx => ?_
        by_cases hxK : x ∈ K
        · by_cases hxU : x ∈ U
          · exact Or.inl (Or.inr hxU)
          · have hxL : x ∈ V ∪ D := hLVD ▸ ⟨hxK, hxU⟩
            rcases hxL with hxV | hxD
            · exact Or.inr hxV
            · exact absurd hxD hx.2
        · exact Or.inl (Or.inl ⟨hx.1, hxK⟩)
    _ ≤ volume (I \ K) + volume U + volume V :=
        (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
    _ < η / 2 + η / 2 + 0 := by
        rw [hV.measure_zero, add_zero, add_zero]; exact ENNReal.add_lt_add hK hU
    _ = η := by rw [add_zero, ENNReal.add_halves]

/-- **Converse of Luzin's general theorem.** A function with the C-property is measurable on
`0 ≤ x ≤ 1`. -/
theorem aemeasurable_of_cProperty {f : ℝ → ℝ} (h : CProperty f) :
    AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) := by
  set I := Icc (0 : ℝ) 1
  choose P hPI hPp _ hPf hPm using fun n : ℕ => h (1 / ((n : ℝ) + 1)) (by positivity)
  have hb : ∀ n : ℕ, volume (I \ ⋃ k, P k) ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n =>
    (measure_mono (sdiff_subset_sdiff_right (subset_iUnion P n))).trans
      (measure_sdiff_le_of_lt (hPI n) (hPp n).closed.measurableSet (hPm n))
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    rwa [ENNReal.ofReal_zero] at this
  have h0 : volume (I \ ⋃ k, P k) = 0 := le_antisymm (ge_of_tendsto' ht hb) zero_le
  have hIS : volume.restrict I = volume.restrict (⋃ k, P k) := by
    refine Measure.restrict_congr_set (ae_eq_set.2 ⟨h0, ?_⟩)
    rw [sdiff_eq_empty.2 (iUnion_subset hPI), measure_empty]
  rw [hIS, aemeasurable_iUnion_iff]
  exact fun n => ContinuousOn.aemeasurable (hPf n) (hPp n).closed.measurableSet

/-- Luzin's theorem and its converse: on `0 ≤ x ≤ 1`, a function is measurable if and only if it
has the C-property. -/
theorem aemeasurable_iff_cProperty {f : ℝ → ℝ} :
    AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1)) ↔ CProperty f :=
  ⟨cProperty_of_aemeasurable, aemeasurable_of_cProperty⟩

/-- **Luzin's theorem on limits.** If every function of the sequence `f₁, f₂, …` has the
C-property and the sequence converges to `f(x)` at every point of `0 ≤ x ≤ 1` outside a set of
measure zero, then the limit function `f` has the C-property. -/
theorem cProperty_of_tendsto {fs : ℕ → ℝ → ℝ} {f : ℝ → ℝ} (hfs : ∀ n, CProperty (fs n))
    (hlim : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Tendsto (fun n => fs n x) atTop (𝓝 (f x))) : CProperty f :=
  cProperty_of_aemeasurable
    (aemeasurable_of_tendsto_metrizable_ae' (fun n => aemeasurable_of_cProperty (hfs n)) hlim)

/-- **Luzin's theorem, modern form** (not stated in the note in this form). A measurable function
on `[0, 1]` agrees with a continuous function on `ℝ` outside a subset of `[0, 1]` of measure
less than `ε`. -/
theorem exists_continuous_eq_off {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ g : C(ℝ, ℝ), volume {x ∈ Icc (0 : ℝ) 1 | f x ≠ g x} < ε := by
  obtain ⟨K, -, hKc, hK, hKf⟩ := exists_isClosed_continuousOn hf hε
  obtain ⟨g, hg⟩ := ContinuousMap.exists_restrict_eq hKc
    (⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.1 hKf⟩ : C(K, ℝ))
  have hsub : {x ∈ Icc (0 : ℝ) 1 | f x ≠ g x} ⊆ Icc (0 : ℝ) 1 \ K := by
    intro x hx
    refine ⟨hx.1, fun hxK => hx.2 ?_⟩
    have := congrArg (fun φ : C(K, ℝ) => φ ⟨x, hxK⟩) hg
    simpa using this.symm
  exact ⟨g, (measure_mono hsub).trans_lt hK⟩

/-- **Consequence in the note.** If `f` is a measurable function on `0 ≤ x ≤ 1`, there is a series
of polynomials `∑ pₙ(x)` converging absolutely to `f(x)` at every point of `0 ≤ x ≤ 1` outside
a set of measure zero. ("Absolutely convergent" is `Summable fun n ↦ |pₙ(x)|`; the sum is `f(x)`
by `HasSum`.) -/
theorem exists_polynomial_series {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) :
    ∃ p : ℕ → Polynomial ℝ, ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
      Summable (fun n => |(p n).eval x|) ∧ HasSum (fun n => (p n).eval x) (f x) := by
  set I := Icc (0 : ℝ) 1
  -- continuous `gₙ` agreeing with `f` off a set of measure `< 2⁻ⁿ`
  choose g hg using fun n : ℕ =>
    exists_continuous_eq_off hf (ε := (2⁻¹ : ℝ≥0∞) ^ n) (by simp)
  -- polynomials `qₙ` within `(1/2)ⁿ` of `gₙ` on `[0, 1]` (Weierstrass)
  have hw : ∀ n : ℕ, ∃ q : Polynomial ℝ, ∀ x ∈ I, |q.eval x - g n x| < (1 / 2 : ℝ) ^ n := by
    intro n
    obtain ⟨q, hq⟩ :=
      exists_polynomial_near_continuousMap 0 1 ((g n).restrict I) ((1 / 2 : ℝ) ^ n) (by positivity)
    refine ⟨q, fun x hx => ?_⟩
    have := (ContinuousMap.norm_coe_le_norm
      (q.toContinuousMapOn I - (g n).restrict I) ⟨x, hx⟩).trans_lt hq
    simpa [Real.norm_eq_abs] using this
  choose q hq using hw
  -- telescoping series `p₀ = q₀`, `pₙ = qₙ - qₙ₋₁`
  set p : ℕ → Polynomial ℝ := fun n => q n - if n = 0 then 0 else q (n - 1) with hp
  have htele : ∀ x n, ∑ k ∈ Finset.range (n + 1), (p k).eval x = (q n).eval x := by
    intro x n
    induction n with
    | zero => simp [hp]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp [hp]
  refine ⟨p, ?_⟩
  -- Borel–Cantelli: a.e. `x` lies in only finitely many of the sets `{f ≠ gₙ}`
  have hsum : ∑' n, volume.restrict I {x | f x ≠ g n x} ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) ?_
      (ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv]
      exact ENNReal.ofNat_ne_top
    · rw [Measure.restrict_apply' measurableSet_Icc]
      have hsub : {x | f x ≠ g n x} ∩ I ⊆ {x ∈ I | f x ≠ g n x} := fun x hx => ⟨hx.2, hx.1⟩
      exact (measure_mono hsub).trans (hg n).le
  filter_upwards [ae_eventually_notMem hsum, ae_restrict_mem measurableSet_Icc] with x hx hxI
  have hQf : ∀ᶠ n in atTop, |(q n).eval x - f x| < (1 / 2 : ℝ) ^ n := by
    filter_upwards [hx] with n hn
    have : f x = g n x := by simpa using hn
    rw [this]; exact hq n x hxI
  have hQ : Tendsto (fun n => (q n).eval x) atTop (𝓝 (f x)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    filter_upwards [hQf] with n hn
    rw [Real.norm_eq_abs]; exact hn.le
  obtain ⟨N, hN⟩ := eventually_atTop.1 hQf
  have habs : Summable (fun n => |(p n).eval x|) := by
    refine Summable.of_norm_bounded_eventually (summable_geometric_two.mul_left 4) ?_
    rw [Nat.cofinite_eq_atTop]
    refine eventually_atTop.2 ⟨N + 1, fun n hn => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h1 := hN (m + 1) (by omega)
    have h2 := hN m (by omega)
    have hpm : (p (m + 1)).eval x = (q (m + 1)).eval x - (q m).eval x := by simp [hp]
    rw [Real.norm_eq_abs, abs_abs, hpm]
    calc |(q (m + 1)).eval x - (q m).eval x|
        ≤ |(q (m + 1)).eval x - f x| + |f x - (q m).eval x| := abs_sub_le _ _ _
      _ = |(q (m + 1)).eval x - f x| + |(q m).eval x - f x| := by rw [abs_sub_comm (f x)]
      _ ≤ (1 / 2 : ℝ) ^ (m + 1) + (1 / 2 : ℝ) ^ m := add_le_add h1.le h2.le
      _ ≤ 4 * (1 / 2 : ℝ) ^ (m + 1) := by
          rw [pow_succ]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) m]
  have hs : Summable (fun n => (p n).eval x) :=
    Summable.of_norm (by simpa [Real.norm_eq_abs] using habs)
  refine ⟨habs, ?_⟩
  have h1 : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), (p k).eval x) atTop
      (𝓝 (∑' n, (p n).eval x)) :=
    hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), (p k).eval x) atTop (𝓝 (f x)) := by
    simpa only [htele] using hQ
  rw [← tendsto_nhds_unique h1 h2]
  exact hs.hasSum

/-! ## Theorem I: No infinite derivative on a set of positive measure -/

/-- `f` has right-hand derivative `+∞` at `x`: `(f y - f x) / (y - x) → +∞` as `y → x⁺`. -/
def HasRightInfiniteDerivAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[>] x) atTop

/-- `f` has two-sided derivative `+∞` at `x`: `(f y - f x) / (y - x) → +∞` as `y → x`, `y ≠ x`. -/
def HasInfiniteDerivAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) atTop

/-- `f` has two-sided derivative `-∞` at `x`: `(f y - f x) / (y - x) → -∞` as `y → x`, `y ≠ x`. -/
def HasNegInfiniteDerivAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[≠] x) atBot

/-- The set of right-isolated points of any subset `F ⊆ ℝ` is countable. -/
private lemma countable_right_isolated (F : Set ℝ) :
    {x ∈ F | ∃ r > 0, F ∩ Ioo x (x + r) = ∅}.Countable := by
  set A := {x ∈ F | ∃ r > 0, F ∩ Ioo x (x + r) = ∅}
  have hrat : ∀ x : A, ∃ q : ℚ, (x : ℝ) < (q : ℝ) ∧ ∀ y ∈ F, (x : ℝ) < y → (q : ℝ) < y := by
    rintro ⟨x, -, r, hr, hempty⟩
    obtain ⟨q, hxq, hqr⟩ := exists_rat_btwn (lt_add_of_pos_right x hr)
    refine ⟨q, hxq, fun y hyF hxy => ?_⟩
    by_contra hle
    push Not at hle
    have hy : y ∈ F ∩ Ioo x (x + r) := ⟨hyF, hxy, lt_of_le_of_lt hle hqr⟩
    rw [hempty] at hy
    exact hy
  choose q hxq hqlt using hrat
  have hinj : Function.Injective q := by
    intro a b hab
    by_contra hne
    have hne' : (a : ℝ) ≠ (b : ℝ) := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have h1 : (q a : ℝ) < (b : ℝ) := hqlt a (b : ℝ) b.2.1 hlt
      have h2 : (b : ℝ) < (q b : ℝ) := hxq b
      rw [hab] at h1
      linarith
    · have h1 : (q b : ℝ) < (a : ℝ) := hqlt b (a : ℝ) a.2.1 hlt
      have h2 : (a : ℝ) < (q a : ℝ) := hxq a
      rw [← hab] at h1
      linarith
  exact Set.countable_coe_iff.1 hinj.countable

/-- A set `F` on which `f` is monotone and has right-hand derivative `+∞` has measure zero. -/
private lemma measure_zero_of_monotoneOn_rightInfiniteDeriv {f : ℝ → ℝ} {F : Set ℝ}
    (hmon : MonotoneOn f F) (hinf : ∀ x ∈ F, HasRightInfiniteDerivAt f x) :
    volume F = 0 := by
  set Iso := {x ∈ F | ∃ r > 0, F ∩ Ioo x (x + r) = ∅}
  have hIso0 : ∀ᵐ x ∂volume, x ∉ Iso := by
    rw [ae_iff]
    simpa using (countable_right_isolated F).measure_zero volume
  rw [← compl_compl F]
  change volume {x | ¬ (x ∉ F)} = 0
  rw [← ae_iff]
  filter_upwards [hmon.ae_differentiableWithinAt_of_mem, hIso0] with x hdiff hxIso hxF
  have hd : DifferentiableWithinAt ℝ f F x := hdiff hxF
  have hclos : x ∈ closure (F ∩ Ioi x) := by
    rw [Metric.mem_closure_iff]
    intro r hr
    have hne : (F ∩ Ioo x (x + r)).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact hxIso ⟨hxF, r, hr, h⟩
    obtain ⟨y, hyF, hxy, hyr⟩ := hne
    refine ⟨y, ⟨hyF, hxy⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    linarith
  have hnb : (𝓝[F ∩ Ioi x] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hclos
  have htop : Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[F ∩ Ioi x] x) atTop :=
    (hinf x hxF).mono_left (nhdsWithin_mono x inter_subset_right)
  have hfin : Tendsto (fun y => (f y - f x) / (y - x)) (𝓝[F ∩ Ioi x] x)
      (𝓝 (derivWithin f F x)) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.1 hd.hasDerivWithinAt
    have hsub : F ∩ Ioi x ⊆ F \ {x} := fun y hy => ⟨hy.1, ne_of_gt hy.2⟩
    simpa [slope_fun_def_field] using h1.mono_left (nhdsWithin_mono x hsub)
  have hev1 : ∀ᶠ y in 𝓝[F ∩ Ioi x] x, derivWithin f F x + 1 < (f y - f x) / (y - x) :=
    htop.eventually (eventually_gt_atTop _)
  have hev2 : ∀ᶠ y in 𝓝[F ∩ Ioi x] x, (f y - f x) / (y - x) < derivWithin f F x + 1 :=
    hfin.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨y, hy1, hy2⟩ := (hev1.and hev2).exists
  linarith

/-- **One-sided strengthening of Theorem I.** No function `f : ℝ → ℝ` (continuous or not) can have
right-hand derivative `+∞` on a set of positive Lebesgue measure. -/
theorem measure_hasRightInfiniteDerivAt_eq_zero (f : ℝ → ℝ) :
    volume {x | HasRightInfiniteDerivAt f x} = 0 := by
  let S : ℕ → ℤ → Set ℝ := fun n m =>
    {x | HasRightInfiniteDerivAt f x ∧
      (m : ℝ) / (2 * ((n : ℝ) + 1)) ≤ x ∧
      x < ((m : ℝ) + 1) / (2 * ((n : ℝ) + 1)) ∧
      ∀ y ∈ Ioo x (x + 1 / ((n : ℝ) + 1)), f x < f y}
  have hS0 : ∀ n m, volume (S n m) = 0 := by
    intro n m
    refine measure_zero_of_monotoneOn_rightInfiniteDeriv ?_ (fun x hx => hx.1)
    intro x hx y hy hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hy_lt : y < x + 1 / ((n : ℝ) + 1) := by
        have h1 := hx.2.1
        have h2 := hy.2.2.1
        have hdiff : ((m : ℝ) + 1) / (2 * ((n : ℝ) + 1)) - (m : ℝ) / (2 * ((n : ℝ) + 1)) =
            1 / (2 * ((n : ℝ) + 1)) := by ring
        have hhalf : 1 / (2 * ((n : ℝ) + 1)) < 1 / ((n : ℝ) + 1) := by
          rw [one_div_lt_one_div (by positivity) hpos]
          linarith
        linarith
      exact (hx.2.2.2 y ⟨hlt, hy_lt⟩).le
  have hsub : {x | HasRightInfiniteDerivAt f x} ⊆ ⋃ n : ℕ, ⋃ m : ℤ, S n m := by
    intro x hx
    have hev : ∀ᶠ y in 𝓝[>] x, 0 < (f y - f x) / (y - x) :=
      hx.eventually (eventually_gt_atTop 0)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
    let m : ℤ := ⌊x * (2 * ((n : ℝ) + 1))⌋
    refine mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨m, hx, ?_, ?_, ?_⟩⟩
    · rw [div_le_iff₀ (by positivity)]
      exact Int.floor_le _
    · rw [lt_div_iff₀ (by positivity)]
      exact Int.lt_floor_add_one _
    · intro y ⟨hxy, hyx⟩
      have hyball : dist y x < δ := by
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        linarith
      have hq : 0 < (f y - f x) / (y - x) := hball hyball hxy
      have hpos : 0 < y - x := by linarith
      have := mul_pos hq hpos
      rw [div_mul_cancel₀ _ hpos.ne'] at this
      linarith
  exact measure_mono_null hsub (measure_iUnion_null fun n => measure_iUnion_null fun m => hS0 n m)

/-- No function `f : ℝ → ℝ` has two-sided derivative `+∞` on a set of positive Lebesgue measure. -/
theorem measure_hasInfiniteDerivAt_eq_zero (f : ℝ → ℝ) :
    volume {x | HasInfiniteDerivAt f x} = 0 := by
  have hsub : {x | HasInfiniteDerivAt f x} ⊆ {x | HasRightInfiniteDerivAt f x} := fun x hx =>
    hx.mono_left (nhdsWithin_mono x fun _ hy => ne_of_gt hy)
  exact measure_mono_null hsub (measure_hasRightInfiniteDerivAt_eq_zero f)

/-- No function `f : ℝ → ℝ` has two-sided derivative `-∞` on a set of positive Lebesgue measure. -/
theorem measure_hasNegInfiniteDerivAt_eq_zero (f : ℝ → ℝ) :
    volume {x | HasNegInfiniteDerivAt f x} = 0 := by
  have hsub : {x | HasNegInfiniteDerivAt f x} ⊆ {x | HasInfiniteDerivAt (fun y => -f y) x} := by
    intro x hx
    have hneg : Tendsto (fun y => -((f y - f x) / (y - x))) (𝓝[≠] x) atTop :=
      tendsto_neg_atBot_atTop.comp hx
    refine hneg.congr fun y => ?_
    ring
  exact measure_mono_null hsub (measure_hasInfiniteDerivAt_eq_zero (fun y => -f y))

/-- **Luzin (1912), Theorem I (general form).** No function `f : ℝ → ℝ` has derivative `+∞` or `-∞`
on a set of positive Lebesgue measure. -/
theorem measure_infinite_deriv_eq_zero (f : ℝ → ℝ) :
    volume {x | HasInfiniteDerivAt f x ∨ HasNegInfiniteDerivAt f x} = 0 := by
  have hunion : {x | HasInfiniteDerivAt f x ∨ HasNegInfiniteDerivAt f x} =
      {x | HasInfiniteDerivAt f x} ∪ {x | HasNegInfiniteDerivAt f x} := rfl
  rw [hunion]
  exact measure_union_null (measure_hasInfiniteDerivAt_eq_zero f)
    (measure_hasNegInfiniteDerivAt_eq_zero f)

/-- **Luzin (1912), Theorem I.** There exists no continuous function `F : ℝ → ℝ` having
`dF/dx = +∞` or `dF/dx = -∞` on a set of positive Lebesgue measure. -/
theorem not_exists_continuous_infinite_deriv :
    ¬ ∃ F : ℝ → ℝ, Continuous F ∧
      0 < volume {x | HasInfiniteDerivAt F x ∨ HasNegInfiniteDerivAt F x} := by
  rintro ⟨F, -, hpos⟩
  rw [measure_infinite_deriv_eq_zero F] at hpos
  exact lt_irrefl 0 hpos

/-! ## Theorem II: Every a.e. finite measurable function on `[0, 1]` is an a.e. derivative -/

/-- If `|g y - g x| ≤ C * |y - x| ^ 2` for all `y`, then `g` has derivative `0` at `x`. -/
private lemma hasDerivAt_zero_of_abs_sub_le_sq {g : ℝ → ℝ} {x C : ℝ}
    (h : ∀ y, |g y - g x| ≤ C * |y - x| ^ 2) :
    HasDerivAt g 0 x := by
  rw [hasDerivAt_iff_tendsto_slope, tendsto_zero_iff_norm_tendsto_zero]
  have hlim : Tendsto (fun y : ℝ => C * |y - x|) (𝓝[≠] x) (𝓝 0) := by
    have hc : Continuous (fun y : ℝ => C * |y - x|) := by fun_prop
    have h0 : C * |x - x| = 0 := by simp
    exact (hc.tendsto' x 0 h0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hne : y - x ≠ 0 := sub_ne_zero.2 hy
  have habs_pos : 0 < |y - x| := abs_pos.2 hne
  rw [slope_def_field, Real.norm_eq_abs, abs_div]
  calc |g y - g x| / |y - x|
      ≤ (C * |y - x| ^ 2) / |y - x| := div_le_div_of_nonneg_right (h y) habs_pos.le
    _ = C * |y - x| := by field_simp [habs_pos.ne']

/-- A `C¹` cubic ramp from `0` (for `u ≤ 0`) to `1` (for `u ≥ 1`). -/
private def smoothRamp (u : ℝ) : ℝ :=
  3 * (max 0 (min u 1)) ^ 2 - 2 * (max 0 (min u 1)) ^ 3

/-- The continuous derivative of `smoothRamp`. -/
private def smoothRampDeriv (u : ℝ) : ℝ :=
  6 * (max 0 (min u 1)) * (1 - max 0 (min u 1))

private lemma smoothRamp_of_le_zero {u : ℝ} (hu : u ≤ 0) : smoothRamp u = 0 := by
  have hmin : min u 1 = u := min_eq_left (hu.trans zero_le_one)
  have hmax : max 0 (min u 1) = 0 := by rw [hmin, max_eq_left hu]
  simp [smoothRamp, hmax]

private lemma smoothRamp_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothRamp u = 1 := by
  have hmin : min u 1 = 1 := min_eq_right hu
  have hmax : max 0 (min u 1) = 1 := by rw [hmin, max_eq_right zero_le_one]
  simp [smoothRamp, hmax]; norm_num

private lemma smoothRamp_nonneg (u : ℝ) : 0 ≤ smoothRamp u := by
  set t := max (0 : ℝ) (min u 1)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_right _ _)
  show 0 ≤ 3 * t ^ 2 - 2 * t ^ 3
  nlinarith [sq_nonneg t]

private lemma smoothRamp_le_one (u : ℝ) : smoothRamp u ≤ 1 := by
  set t := max (0 : ℝ) (min u 1)
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : t ≤ 1 := max_le zero_le_one (min_le_right _ _)
  show 3 * t ^ 2 - 2 * t ^ 3 ≤ 1
  nlinarith [sq_nonneg (1 - t)]

private lemma smoothRampDeriv_of_le_zero {u : ℝ} (hu : u ≤ 0) : smoothRampDeriv u = 0 := by
  have hmin : min u 1 = u := min_eq_left (hu.trans zero_le_one)
  have hmax : max 0 (min u 1) = 0 := by rw [hmin, max_eq_left hu]
  simp [smoothRampDeriv, hmax]

private lemma smoothRampDeriv_of_one_le {u : ℝ} (hu : 1 ≤ u) : smoothRampDeriv u = 0 := by
  have hmin : min u 1 = 1 := min_eq_right hu
  have hmax : max 0 (min u 1) = 1 := by rw [hmin, max_eq_right zero_le_one]
  simp [smoothRampDeriv, hmax]

private lemma continuous_smoothRampDeriv : Continuous smoothRampDeriv := by
  unfold smoothRampDeriv
  fun_prop

private lemma hasDerivAt_smoothRamp (u : ℝ) :
    HasDerivAt smoothRamp (smoothRampDeriv u) u := by
  rcases lt_trichotomy u 0 with hu0 | rfl | hu0
  · rw [smoothRampDeriv_of_le_zero hu0.le]
    have hev : smoothRamp =ᶠ[𝓝 u] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu0] with x hx
      exact smoothRamp_of_le_zero (le_of_lt hx)
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [smoothRampDeriv_of_le_zero le_rfl]
    refine hasDerivAt_zero_of_abs_sub_le_sq (C := 3) fun y => ?_
    rw [smoothRamp_of_le_zero le_rfl, sub_zero, sub_zero, abs_of_nonneg (smoothRamp_nonneg y)]
    set t := max (0 : ℝ) (min y 1)
    have ht0 : 0 ≤ t := le_max_left _ _
    have ht1 : t ≤ 1 := max_le zero_le_one (min_le_right _ _)
    have hty : t ≤ |y| := by
      rcases le_total y 0 with hy | hy
      · have : t = 0 := by
          simp only [t, min_eq_left (hy.trans zero_le_one), max_eq_left hy]
        rw [this]; exact abs_nonneg y
      · exact max_le (abs_nonneg y) ((min_le_left y 1).trans (le_abs_self y))
    show 3 * t ^ 2 - 2 * t ^ 3 ≤ 3 * |y| ^ 2
    have hsq : t ^ 2 ≤ |y| ^ 2 := by nlinarith
    nlinarith [sq_nonneg t]
  · rcases lt_trichotomy u 1 with hu1 | rfl | hu1
    · have hpoly : HasDerivAt (fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3)
          (6 * u * (1 - u)) u := by
        have h1 : HasDerivAt (fun x : ℝ => 3 * x ^ 2) (3 * ((2 : ℕ) * u ^ (2 - 1))) u :=
          (hasDerivAt_pow 2 u).const_mul 3
        have h2 : HasDerivAt (fun x : ℝ => 2 * x ^ 3) (2 * ((3 : ℕ) * u ^ (3 - 1))) u :=
          (hasDerivAt_pow 3 u).const_mul 2
        convert h1.sub h2 using 1
        norm_num; ring
      have hmin : min u 1 = u := min_eq_left hu1.le
      have hmax : max 0 (min u 1) = u := by rw [hmin, max_eq_right hu0.le]
      rw [show smoothRampDeriv u = 6 * u * (1 - u) by simp [smoothRampDeriv, hmax]]
      have hev : smoothRamp =ᶠ[𝓝 u] fun x : ℝ => 3 * x ^ 2 - 2 * x ^ 3 := by
        filter_upwards [Ioo_mem_nhds hu0 hu1] with x hx
        have hmx : max 0 (min x 1) = x := by
          rw [min_eq_left hx.2.le, max_eq_right hx.1.le]
        simp [smoothRamp, hmx]
      exact hpoly.congr_of_eventuallyEq hev
    · rw [smoothRampDeriv_of_one_le le_rfl]
      refine hasDerivAt_zero_of_abs_sub_le_sq (C := 3) fun y => ?_
      rw [smoothRamp_of_one_le le_rfl, abs_sub_comm,
        abs_of_nonneg (sub_nonneg.2 (smoothRamp_le_one y))]
      set t := max (0 : ℝ) (min y 1)
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : t ≤ 1 := max_le zero_le_one (min_le_right _ _)
      have hty : 1 - t ≤ |y - 1| := by
        rcases le_total y 1 with hy | hy
        · have hle : y ≤ t := (min_eq_left hy).symm ▸ le_max_right 0 (min y 1)
          rw [abs_of_nonpos (sub_nonpos.2 hy)]
          linarith
        · have : t = 1 := by
            simp only [t, min_eq_right hy, max_eq_right zero_le_one]
          rw [this, sub_self]
          exact abs_nonneg _
      have hfac : 1 - (3 * t ^ 2 - 2 * t ^ 3) = (1 - t) ^ 2 * (1 + 2 * t) := by ring
      show 1 - (3 * t ^ 2 - 2 * t ^ 3) ≤ 3 * |y - 1| ^ 2
      rw [hfac]
      have hsq : (1 - t) ^ 2 ≤ |y - 1| ^ 2 := by nlinarith
      nlinarith
    · rw [smoothRampDeriv_of_one_le hu1.le]
      have hev : smoothRamp =ᶠ[𝓝 u] fun _ => (1 : ℝ) := by
        filter_upwards [Ioi_mem_nhds hu1] with x hx
        exact smoothRamp_of_one_le (le_of_lt hx)
      exact (hasDerivAt_const u (1 : ℝ)).congr_of_eventuallyEq hev

/-- **Single-step primitive lemma for Luzin's Theorem II.**
Given a compact nowhere dense set `K ⊆ (0, 1)`, a closed set `E` disjoint from `K` with
`0, 1 ∈ E`, a continuous function `h : ℝ → ℝ`, and `ε > 0`, there exist a continuous function
`Φ : ℝ → ℝ` and a Borel measurable function `Φ' : ℝ → ℝ` such that:
1. `|Φ x| ≤ ε` everywhere,
2. `|Φ x| ≤ ε * |x - e| ^ 2` for all `e ∈ E` and all `x ∈ ℝ`,
3. `HasDerivAt Φ (Φ' x) x` for a.e. `x ∈ ℝ`,
4. `HasDerivAt Φ (h x) x` for a.e. `x ∈ K`. -/
private lemma exists_step_primitive {K E : Set ℝ} {h : ℝ → ℝ} {ε : ℝ}
    (hKc : IsCompact K) (hKnd : IsNowhereDense K) (hKsub : K ⊆ Ioo (0 : ℝ) 1)
    (hEc : IsClosed E) (h0E : (0 : ℝ) ∈ E) (h1E : (1 : ℝ) ∈ E) (hKE : Disjoint K E)
    (hh : Continuous h) (hε : 0 < ε) :
    ∃ (Φ Φ' : ℝ → ℝ),
      Continuous Φ ∧
      (∀ x, |Φ x| ≤ ε) ∧
      (∀ e ∈ E, ∀ x, |Φ x| ≤ ε * |x - e| ^ 2) ∧
      Measurable Φ' ∧
      (∀ᵐ x ∂volume, HasDerivAt Φ (Φ' x) x) ∧
      (∀ᵐ x ∂volume, x ∈ K → HasDerivAt Φ (h x) x) := by
  by_cases hKne : K.Nonempty
  · -- Positive distance `δ` between `K` and `E`
    have hEne : E.Nonempty := ⟨0, h0E⟩
    obtain ⟨x₀, hx₀K, hx₀min⟩ := hKc.exists_isMinOn hKne
      (Metric.continuous_infDist_pt E).continuousOn
    set δ := Metric.infDist x₀ E
    have hδ : 0 < δ := by
      show 0 < Metric.infDist x₀ E
      rw [← Metric.infDist_pos_iff_notMem_closure hEne, hEc.closure_eq]
      exact Set.disjoint_left.1 hKE hx₀K
    have hdist : ∀ x ∈ K, ∀ e ∈ E, δ ≤ |x - e| := fun x hx e he => by
      calc δ ≤ Metric.infDist x E := hx₀min hx
        _ ≤ dist x e := Metric.infDist_le_dist_of_mem he
        _ = |x - e| := Real.dist_eq x e
    -- Bound `B > 0` for `|h|` on `[0, 1]`
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh.continuousOn
    set B := max C 1
    have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    have hhB : ∀ x ∈ Icc (0 : ℝ) 1, |h x| ≤ B := fun x hx =>
      (Real.norm_eq_abs (h x) ▸ hC x hx).trans (le_max_left C 1)
    -- Mesh size `M`
    set η := min ε (ε * (δ / 2) ^ 2)
    have hη : 0 < η := lt_min hε (by positivity)
    obtain ⟨M, hM⟩ := exists_nat_gt (max (2 : ℝ) (max (4 / δ) (2 * B / η)))
    have hM2 : (2 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
    have hMpos : (0 : ℝ) < M := by linarith
    have hMnat : 2 ≤ M := by exact_mod_cast hM2.le
    have hMδ : 2 / (M : ℝ) < δ / 2 := by
      have h1 : 4 / δ < M := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hM
      rw [div_lt_iff₀ hδ] at h1
      rw [div_lt_div_iff₀ hMpos two_pos]
      linarith
    have hMη : 2 * B / (M : ℝ) ≤ η := by
      have h1 : 2 * B / η < M := lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hM
      rw [div_lt_iff₀ hη] at h1
      rw [div_le_iff₀ hMpos]
      linarith
    -- Inside each grid interval `(i / M, (i + 1) / M)`, pick a closed gap `[a i, b i]` disjoint from `K`
    have hgap : ∀ i : Fin M, ∃ a b : ℝ,
        (i.1 : ℝ) / M < a ∧ a < b ∧ b < ((i.1 : ℝ) + 1) / M ∧ Disjoint (Icc a b) K := by
      intro i
      have hlt : (i.1 : ℝ) / M < ((i.1 : ℝ) + 1) / M := by
        rw [div_lt_div_iff_of_pos_right hMpos]; linarith
      have hnotSub : ¬ Ioo ((i.1 : ℝ) / M) (((i.1 : ℝ) + 1) / M) ⊆ K := by
        intro hsub
        have hint : interior K = ∅ := hKc.isClosed.isNowhereDense_iff.1 hKnd
        have hmid : (((i.1 : ℝ) / M + ((i.1 : ℝ) + 1) / M) / 2) ∈
            Ioo ((i.1 : ℝ) / M) (((i.1 : ℝ) + 1) / M) := ⟨by linarith, by linarith⟩
        have : (((i.1 : ℝ) / M + ((i.1 : ℝ) + 1) / M) / 2) ∈ interior K :=
          interior_maximal hsub isOpen_Ioo hmid
        rw [hint] at this
        exact this
      obtain ⟨c, hcI, hcK⟩ := Set.not_subset.1 hnotSub
      have hopen : IsOpen (Ioo ((i.1 : ℝ) / M) (((i.1 : ℝ) + 1) / M) ∩ Kᶜ) :=
        isOpen_Ioo.inter hKc.isClosed.isOpen_compl
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hopen c ⟨hcI, hcK⟩
      refine ⟨c - r / 2, c + r / 2, ?_, by linarith, ?_, ?_⟩
      · exact (hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [show c - r / 2 - c = -(r / 2) by ring, abs_neg, abs_of_pos (half_pos hr)]; linarith)).1.1
      · exact (hball (by rw [Metric.mem_ball, Real.dist_eq]; rw [show c + r / 2 - c = r / 2 by ring, abs_of_pos (half_pos hr)]; linarith)).1.2
      · rw [Set.disjoint_left]
        intro x hx hxK
        have hxb : x ∈ ball c r := by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
        exact (hball hxb).2 hxK
    choose a b ha_gt hab hb_lt hgap_disj using hgap
    -- Set up the integrable function `g = K.indicator h` and its integral `H`
    let g : ℝ → ℝ := K.indicator h
    have hg_meas : Measurable g := hh.measurable.indicator hKc.measurableSet
    have hg_bound : ∀ t, ‖g t‖ ≤ B := fun t => by
      by_cases ht : t ∈ K
      · simp only [g, Set.indicator_of_mem ht, Real.norm_eq_abs]
        exact hhB t ⟨(hKsub ht).1.le, (hKsub ht).2.le⟩
      · simp only [g, Set.indicator_of_notMem ht, norm_zero]
        exact hB.le
    have hg_int : Integrable g volume := by
      have hdom : Integrable ((Icc (0 : ℝ) 1).indicator fun _ => B) volume :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
      refine hdom.mono' hg_meas.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
      by_cases ht : t ∈ K
      · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨(hKsub ht).1.le, (hKsub ht).2.le⟩
        rw [Set.indicator_of_mem htI]
        exact hg_bound t
      · simp only [g, Set.indicator_of_notMem ht, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => hB.le) t
    have hg_iint : ∀ x y : ℝ, IntervalIntegrable g volume x y :=
      fun _ _ => hg_int.intervalIntegrable
    let H : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..x, g t
    have hH0 : H 0 = 0 := intervalIntegral.integral_same
    have hH_sub : ∀ x y : ℝ, H y - H x = ∫ t in x..y, g t := fun x y => by
      dsimp only [H]
      exact intervalIntegral.integral_interval_sub_left (hg_iint 0 y) (hg_iint 0 x)
    have hH_lip : ∀ x y : ℝ, |H y - H x| ≤ B * |y - x| := fun x y => by
      rw [hH_sub x y, ← Real.norm_eq_abs]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (fun t _ => hg_bound t)
    have hH_cont : Continuous H := by
      rw [Metric.continuous_iff]
      intro x r hr
      refine ⟨r / B, div_pos hr hB, fun y hy => ?_⟩
      rw [Real.dist_eq] at hy ⊢
      calc |H y - H x| ≤ B * |y - x| := hH_lip x y
        _ < B * (r / B) := mul_lt_mul_of_pos_left hy hB
        _ = r := mul_div_cancel₀ r hB.ne'
    have hH_eq_of_disj : ∀ {x y : ℝ}, x ≤ y → Disjoint (Icc x y) K → H y = H x := by
      intro x y hxy hdisj
      have h0 : ∫ t in x..y, g t = 0 := by
        rw [intervalIntegral.integral_of_le hxy]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
        exact Set.indicator_of_notMem (Set.disjoint_left.1 hdisj ⟨ht.1.le, ht.2⟩) h
      linarith [hH_sub x y]
    -- Helper: previous right-endpoint `bPrev i`
    let bPrev : Fin M → ℝ := fun i => if h : 0 < i.1 then b ⟨i.1 - 1, by omega⟩ else 0
    have hbPrev_lt_a : ∀ i : Fin M, bPrev i < a i := by
      intro i
      by_cases hi : 0 < i.1
      · simp only [bPrev, dite_eq_left hi]
        have h1 : b ⟨i.1 - 1, by omega⟩ < ((((i.1 - 1 : ℕ) : ℝ) + 1) / M) := hb_lt ⟨i.1 - 1, by omega⟩
        have h2 : (((i.1 - 1 : ℕ) : ℝ) + 1) = (i.1 : ℝ) := by
          have : (i.1 - 1) + 1 = i.1 := by omega
          exact_mod_cast this
        rw [h2] at h1
        exact h1.trans (ha_gt i)
      · simp only [bPrev, dite_eq_right hi]
        have hi0 : i.1 = 0 := by omega
        have := ha_gt i
        rw [hi0, Nat.cast_zero, zero_div] at this
        exact this
    have hb_sub_bPrev : ∀ i : Fin M, b i - bPrev i ≤ 2 / (M : ℝ) := by
      intro i
      by_cases hi : 0 < i.1
      · simp only [bPrev, dite_eq_left hi]
        have h1 : (((i.1 - 1 : ℕ) : ℝ) / M) < b ⟨i.1 - 1, by omega⟩ :=
          (ha_gt ⟨i.1 - 1, by omega⟩).trans (hab ⟨i.1 - 1, by omega⟩)
        have h2 : b i < ((i.1 : ℝ) + 1) / M := hb_lt i
        have h3 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ i.1), Nat.cast_one]
        rw [h3] at h1
        have : ((i.1 : ℝ) + 1) / M - ((i.1 : ℝ) - 1) / M = 2 / M := by ring
        linarith
      · simp only [bPrev, dite_eq_right hi, sub_zero]
        have hi0 : i.1 = 0 := by omega
        have h2 : b i < (1 : ℝ) / M := by
          have := hb_lt i; rwa [hi0, Nat.cast_zero, zero_add] at this
        have : (1 : ℝ) / M ≤ 2 / M := by
          rw [div_le_div_iff_of_pos_right hMpos]; norm_num
        linarith
    have hb_mono : ∀ i j : Fin M, i.1 < j.1 → b i < a j := by
      intro i j hij
      have h1 : b i < ((i.1 : ℝ) + 1) / M := hb_lt i
      have h2 : ((i.1 : ℝ) + 1) / M ≤ (j.1 : ℝ) / M := by
        rw [div_le_div_iff_of_pos_right hMpos]
        exact_mod_cast (by omega : i.1 + 1 ≤ j.1)
      exact lt_of_lt_of_le h1 h2 |>.trans (ha_gt j)
    -- Define the `C¹` reset function `S` and its derivative `S'`
    let S : ℝ → ℝ := fun x =>
      ∑ i : Fin M, (H (b i) - H (bPrev i)) * smoothRamp ((x - a i) / (b i - a i))
    let S' : ℝ → ℝ := fun x =>
      ∑ i : Fin M, (H (b i) - H (bPrev i)) * (smoothRampDeriv ((x - a i) / (b i - a i)) / (b i - a i))
    let Φ : ℝ → ℝ := fun x => H x - S x
    let Φ' : ℝ → ℝ := fun x => g x - S' x
    -- Telescoping sum lemma for `H (b i) - H (bPrev i)`
    have htele : ∀ k : ℕ, (hk : k ≤ M) →
        ∑ i ∈ Finset.univ.filter (fun i : Fin M => i.1 < k), (H (b i) - H (bPrev i)) =
        if h : 0 < k then H (b ⟨k - 1, by omega⟩) else 0 := by
      intro k
      induction k with
      | zero =>
        intro _
        simp
      | succ k ih =>
        intro hk
        have hsplit : Finset.univ.filter (fun i : Fin M => i.1 < k + 1) =
            insert ⟨k, by omega⟩ (Finset.univ.filter (fun i : Fin M => i.1 < k)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨k, by omega⟩ : Fin M) ∉ Finset.univ.filter (fun i : Fin M => i.1 < k) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
        by_cases hk0 : 0 < k
        · simp only [dite_eq_left hk0, bPrev]
          ring
        · have hkz : k = 0 := by omega
          simp only [dite_eq_right hk0, bPrev, hH0]
          ring
    -- Derivative of `S` everywhere
    have hS_deriv : ∀ x : ℝ, HasDerivAt S (S' x) x := by
      intro x
      change HasDerivAt (fun y => ∑ i : Fin M,
        (H (b i) - H (bPrev i)) * smoothRamp ((y - a i) / (b i - a i))) _ x
      refine HasDerivAt.fun_sum fun i _ => ?_
      have hlin : HasDerivAt (fun y : ℝ => (y - a i) / (b i - a i)) (1 / (b i - a i)) x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const (a i)).mul_const (b i - a i)⁻¹
      have hcomp := (hasDerivAt_smoothRamp ((x - a i) / (b i - a i))).comp x hlin
      have hcomp' : HasDerivAt (fun y => smoothRamp ((y - a i) / (b i - a i)))
          (smoothRampDeriv ((x - a i) / (b i - a i)) / (b i - a i)) x := by
        simpa only [Function.comp_def, mul_one_div] using hcomp
      exact hcomp'.const_mul (H (b i) - H (bPrev i))
    have hS_cont : Continuous S := continuous_iff_continuousAt.2 fun x => (hS_deriv x).continuousAt
    have hS'_cont : Continuous S' := by
      refine continuous_finsetSum _ fun i _ => ?_
      refine continuous_const.mul ((continuous_smoothRampDeriv.comp ?_).div_const _)
      fun_prop
    -- `S' x = 0` on `K`
    have hS'_zero_on_K : ∀ x ∈ K, S' x = 0 := by
      intro x hx
      refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : x ∉ Icc (a i) (b i) := Set.disjoint_right.1 (hgap_disj i) hx
      have hba : 0 < b i - a i := sub_pos.2 (hab i)
      have hzero : smoothRampDeriv ((x - a i) / (b i - a i)) = 0 := by
        by_cases hxa : x ≤ a i
        · exact smoothRampDeriv_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le)
        · push Not at hxa
          have hbx : b i < x := by
            by_contra hle; push Not at hle
            exact hnot ⟨hxa.le, hle⟩
          exact smoothRampDeriv_of_one_le (by rw [one_le_div hba]; linarith)
      simp [hzero]
    -- Pointwise bound and support condition for `Φ`
    have hΦ_props : ∀ x : ℝ, |Φ x| ≤ η ∧ (Φ x ≠ 0 → ∃ z ∈ K, |x - z| < δ / 2) := by
      intro x
      -- Case 1: `x ≤ a 0`
      by_cases hx1 : x ≤ a ⟨0, by omega⟩
      · have hSx : S x = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          have hxa : x ≤ a i := by
            by_cases hi : i.1 = 0
            · have : i = ⟨0, by omega⟩ := Fin.ext hi
              rwa [this]
            · exact hx1.trans ((hab ⟨0, by omega⟩).trans
                (hb_mono ⟨0, by omega⟩ i (show (0 : ℕ) < i.1 by omega))).le
          have hba : 0 < b i - a i := sub_pos.2 (hab i)
          rw [smoothRamp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le), mul_zero]
        have hHx : H x = 0 := by
          have ha0_lt : a ⟨0, by omega⟩ < δ := by
            have h1 : a ⟨0, by omega⟩ < 1 / (M : ℝ) := by
              have := (hab ⟨0, by omega⟩).trans (hb_lt ⟨0, by omega⟩)
              simpa using this
            have h2 : 1 / (M : ℝ) < 2 / (M : ℝ) := by
              rw [div_lt_div_iff_of_pos_right hMpos]; norm_num
            linarith
          rcases le_total 0 x with h0x | hx0
          · rw [← hH0]
            refine hH_eq_of_disj h0x (Set.disjoint_left.2 fun t ht htK => ?_)
            have := hdist t htK 0 h0E
            rw [sub_zero, abs_of_pos (hKsub htK).1] at this
            linarith [ht.2]
          · have : H 0 = H x := hH_eq_of_disj hx0 (Set.disjoint_left.2 fun t ht htK => by
              linarith [ht.2, (hKsub htK).1])
            linarith
        have hΦ0 : Φ x = 0 := by simp [Φ, hHx, hSx]
        exact ⟨by simp [hΦ0, hη.le], fun h => absurd hΦ0 h⟩
      push Not at hx1
      -- Case 2: `b (M - 1) ≤ x`
      by_cases hx2 : b ⟨M - 1, by omega⟩ ≤ x
      · have hSx : S x = H (b ⟨M - 1, by omega⟩) := by
          have h1 : ∀ i : Fin M, smoothRamp ((x - a i) / (b i - a i)) = 1 := fun i => by
            have hbi : b i ≤ x := by
              by_cases hi : i.1 = M - 1
              · have : i = ⟨M - 1, by omega⟩ := Fin.ext hi
                rwa [this]
              · exact ((hb_mono i ⟨M - 1, by omega⟩ (show i.1 < M - 1 by omega)).trans
                  (hab ⟨M - 1, by omega⟩)).le.trans hx2
            have hba : 0 < b i - a i := sub_pos.2 (hab i)
            exact smoothRamp_of_one_le (by rw [one_le_div hba]; linarith)
          simp only [S, h1, mul_one]
          have hall : (Finset.univ : Finset (Fin M)) = Finset.univ.filter (fun i : Fin M => i.1 < M) := by
            ext i; simp
          rw [hall, htele M le_rfl, dite_eq_left (by omega)]
        have hHx : H x = H (b ⟨M - 1, by omega⟩) := by
          refine hH_eq_of_disj hx2 (Set.disjoint_left.2 fun t ht htK => ?_)
          have hb_gt : 1 - δ < b ⟨M - 1, by omega⟩ := by
            have h1 : ((M - 1 : ℕ) : ℝ) / M < b ⟨M - 1, by omega⟩ :=
              (ha_gt ⟨M - 1, by omega⟩).trans (hab ⟨M - 1, by omega⟩)
            have h2 : ((M - 1 : ℕ) : ℝ) / M = 1 - 1 / (M : ℝ) := by
              rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
              field_simp [hMpos.ne']
            have h3 : 1 / (M : ℝ) < 2 / (M : ℝ) := by
              rw [div_lt_div_iff_of_pos_right hMpos]; norm_num
            linarith
          have := hdist t htK 1 h1E
          rw [abs_of_neg (sub_neg.2 (hKsub htK).2)] at this
          linarith [ht.1]
        have hΦ0 : Φ x = 0 := by simp [Φ, hHx, hSx]
        exact ⟨by simp [hΦ0, hη.le], fun h => absurd hΦ0 h⟩
      push Not at hx2
      -- Case 3: `a 0 < x < b (M - 1)`
      have hex : ∃ k : ℕ, ∃ hk : k < M, x ≤ b ⟨k, hk⟩ := ⟨M - 1, by omega, hx2.le⟩
      classical
      let k := Nat.find hex
      have hk_spec : ∃ hk : k < M, x ≤ b ⟨k, hk⟩ := Nat.find_spec hex
      obtain ⟨hkM, hxb⟩ := hk_spec
      let j : Fin M := ⟨k, hkM⟩
      have hlt_j : ∀ i : Fin M, i.1 < j.1 → b i < x := by
        intro i hi
        by_contra hle; push Not at hle
        exact Nat.find_min hex hi ⟨i.2, hle⟩
      have hgt_j : ∀ i : Fin M, j.1 < i.1 → x < a i := fun i hi =>
        lt_of_le_of_lt hxb (hb_mono j i hi)
      have hbPrev_lt_x : bPrev j < x := by
        by_cases hj0 : 0 < j.1
        · simp only [bPrev, dite_eq_left hj0]
          exact hlt_j ⟨j.1 - 1, by omega⟩ (show j.1 - 1 < j.1 by omega)
        · simp only [bPrev, dite_eq_right hj0]
          have ha0_pos : 0 < a ⟨0, by omega⟩ := by
            have := ha_gt ⟨0, by omega⟩; simpa using this
          linarith
      -- Evaluate `S x` by splitting into `i < j`, `i = j`, `i > j`
      have hSx_eq : S x = H (bPrev j) +
          (H (b j) - H (bPrev j)) * smoothRamp ((x - a j) / (b j - a j)) := by
        set slt := Finset.univ.filter (fun i : Fin M => i.1 < j.1)
        set sgt := Finset.univ.filter (fun i : Fin M => j.1 < i.1)
        have hsum_split : S x =
            (∑ i ∈ slt, (H (b i) - H (bPrev i)) * smoothRamp ((x - a i) / (b i - a i))) +
            (H (b j) - H (bPrev j)) * smoothRamp ((x - a j) / (b j - a j)) +
            (∑ i ∈ sgt, (H (b i) - H (bPrev i)) * smoothRamp ((x - a i) / (b i - a i))) := by
          have huniv : (Finset.univ : Finset (Fin M)) = insert j (slt ∪ sgt) := by
            ext i
            simp only [slt, sgt, Finset.mem_univ, Finset.mem_insert, Finset.mem_union,
              Finset.mem_filter, true_and, Fin.ext_iff, true_iff]
            omega
          have hdisj1 : Disjoint slt sgt := by
            rw [Finset.disjoint_left]
            intro i hi1 hi2
            simp only [slt, sgt, Finset.mem_filter] at hi1 hi2
            omega
          have hnotmem : j ∉ slt ∪ sgt := by
            simp [slt, sgt]
          dsimp only [S]
          rw [huniv, Finset.sum_insert hnotmem, Finset.sum_union hdisj1]
          ring
        have hlt_sum : ∑ i ∈ slt,
            (H (b i) - H (bPrev i)) * smoothRamp ((x - a i) / (b i - a i)) = H (bPrev j) := by
          have hcongr : ∑ i ∈ slt,
              (H (b i) - H (bPrev i)) * smoothRamp ((x - a i) / (b i - a i)) =
              ∑ i ∈ slt, (H (b i) - H (bPrev i)) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hbi : b i < x := hlt_j i (Finset.mem_filter.1 hi).2
            have hba : 0 < b i - a i := sub_pos.2 (hab i)
            rw [smoothRamp_of_one_le (by rw [one_le_div hba]; linarith), mul_one]
          rw [hcongr, show slt = Finset.univ.filter (fun i : Fin M => i.1 < j.1) from rfl,
            htele j.1 j.2.le]
          by_cases hj0 : 0 < j.1
          · simp [bPrev, hj0]
          · simp [bPrev, hj0, hH0]
        have hgt_sum : ∑ i ∈ sgt,
            (H (b i) - H (bPrev i)) * smoothRamp ((x - a i) / (b i - a i)) = 0 := by
          refine Finset.sum_eq_zero fun i hi => ?_
          have hxa : x < a i := hgt_j i (Finset.mem_filter.1 hi).2
          have hba : 0 < b i - a i := sub_pos.2 (hab i)
          rw [smoothRamp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (by linarith) hba.le), mul_zero]
        rw [hsum_split, hlt_sum, hgt_sum, add_zero]
      -- Now split Case 3 into `x ≤ a j` vs `a j < x`
      by_cases hxa : x ≤ a j
      · have hba : 0 < b j - a j := sub_pos.2 (hab j)
        have hr0 : smoothRamp ((x - a j) / (b j - a j)) = 0 :=
          smoothRamp_of_le_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hxa) hba.le)
        have hΦx : Φ x = H x - H (bPrev j) := by
          simp only [Φ, hSx_eq, hr0, mul_zero, add_zero]
        refine ⟨?_, ?_⟩
        · rw [hΦx]
          calc |H x - H (bPrev j)| ≤ B * |x - bPrev j| := hH_lip (bPrev j) x
            _ = B * (x - bPrev j) := by rw [abs_of_pos (by linarith)]
            _ ≤ B * (b j - bPrev j) := mul_le_mul_of_nonneg_left (by linarith) hB.le
            _ ≤ B * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left (hb_sub_bPrev j) hB.le
            _ = 2 * B / (M : ℝ) := by ring
            _ ≤ η := hMη
        · intro hne
          rw [hΦx] at hne
          have hnotDisj : ¬ Disjoint (Icc (bPrev j) x) K := fun hd =>
            hne (sub_eq_zero.2 (hH_eq_of_disj hbPrev_lt_x.le hd))
          obtain ⟨z, hzI, hzK⟩ := Set.not_disjoint_iff.1 hnotDisj
          refine ⟨z, hzK, ?_⟩
          have hxz : |x - z| ≤ b j - bPrev j := by
            rw [abs_of_nonneg (by linarith [hzI.2])]
            linarith [hzI.1]
          linarith [hb_sub_bPrev j]
      · push Not at hxa
        have hHx_eq : H x = H (b j) := by
          have hsub : Icc x (b j) ⊆ Icc (a j) (b j) := fun t ht => ⟨hxa.le.trans ht.1, ht.2⟩
          exact (hH_eq_of_disj hxb ((hgap_disj j).mono_left hsub)).symm
        have hΦx : Φ x = (H (b j) - H (bPrev j)) *
            (1 - smoothRamp ((x - a j) / (b j - a j))) := by
          simp only [Φ, hSx_eq, hHx_eq]; ring
        refine ⟨?_, ?_⟩
        · rw [hΦx, abs_mul]
          have hr1 : |1 - smoothRamp ((x - a j) / (b j - a j))| ≤ 1 := by
            rw [abs_of_nonneg (sub_nonneg.2 (smoothRamp_le_one _))]
            linarith [smoothRamp_nonneg ((x - a j) / (b j - a j))]
          calc |H (b j) - H (bPrev j)| * |1 - smoothRamp ((x - a j) / (b j - a j))|
              ≤ |H (b j) - H (bPrev j)| * 1 := mul_le_mul_of_nonneg_left hr1 (abs_nonneg _)
            _ = |H (b j) - H (bPrev j)| := mul_one _
            _ ≤ B * |b j - bPrev j| := hH_lip (bPrev j) (b j)
            _ = B * (b j - bPrev j) := by rw [abs_of_pos (by linarith [hbPrev_lt_a j, hab j])]
            _ ≤ B * (2 / (M : ℝ)) := mul_le_mul_of_nonneg_left (hb_sub_bPrev j) hB.le
            _ = 2 * B / (M : ℝ) := by ring
            _ ≤ η := hMη
        · intro hne
          rw [hΦx] at hne
          have hHne : H (b j) - H (bPrev j) ≠ 0 := left_ne_zero_of_mul hne
          have hnotDisj : ¬ Disjoint (Icc (bPrev j) (b j)) K := fun hd =>
            hHne (sub_eq_zero.2 (hH_eq_of_disj (by linarith [hbPrev_lt_a j, hab j]) hd))
          obtain ⟨z, hzI, hzK⟩ := Set.not_disjoint_iff.1 hnotDisj
          refine ⟨z, hzK, ?_⟩
          have hxz : |x - z| ≤ b j - bPrev j := by
            rw [abs_le]
            exact ⟨by linarith [hzI.2, hbPrev_lt_x], by linarith [hzI.1, hxb]⟩
          linarith [hb_sub_bPrev j]
    -- Assemble all 6 required properties
    have hH_ae : ∀ᵐ x ∂volume, ∀ c : ℝ, HasDerivAt (fun y => ∫ t in c..y, g t) (g x) x :=
      LocallyIntegrable.ae_hasDerivAt_integral hg_int.locallyIntegrable
    refine ⟨Φ, Φ', hH_cont.sub hS_cont, ?_, ?_, hg_meas.sub hS'_cont.measurable, ?_, ?_⟩
    · exact fun x => (hΦ_props x).1.trans (min_le_left _ _)
    · intro e he x
      by_cases h0 : Φ x = 0
      · rw [h0, abs_zero]; positivity
      · obtain ⟨z, hzK, hxz⟩ := (hΦ_props x).2 h0
        have hze : δ ≤ |z - e| := hdist z hzK e he
        have hxe : δ / 2 ≤ |x - e| := by
          have htri : |z - e| ≤ |z - x| + |x - e| := by
            simpa [sub_add_sub_cancel] using abs_add_le (z - x) (x - e)
          rw [abs_sub_comm z x] at htri
          linarith
        calc |Φ x| ≤ η := (hΦ_props x).1
          _ ≤ ε * (δ / 2) ^ 2 := min_le_right _ _
          _ ≤ ε * |x - e| ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith) hε.le
    · filter_upwards [hH_ae] with x hx
      exact HasDerivAt.fun_sub (hx 0) (hS_deriv x)
    · filter_upwards [hH_ae] with x hx hxK
      have h1 : HasDerivAt Φ (g x - S' x) x := HasDerivAt.fun_sub (hx 0) (hS_deriv x)
      simpa [g, Set.indicator_of_mem hxK, hS'_zero_on_K x hxK] using h1
  · -- Empty `K`: trivial zero primitive
    rw [Set.not_nonempty_iff_eq_empty] at hKne
    refine ⟨fun _ => 0, fun _ => 0, continuous_const, fun _ => by simp [hε.le],
      fun _ _ _ => by simp; positivity, measurable_const,
      Eventually.of_forall fun x => hasDerivAt_const x (0 : ℝ),
      Eventually.of_forall fun _ hx => by simp [hKne] at hx⟩

/-- Partial inductive state for Luzin's Theorem II after `n` steps. -/
private structure PartialSol (f : ℝ → ℝ) (n : ℕ) where
  K : ℕ → Set ℝ
  Φ : ℕ → ℝ → ℝ
  Φ' : ℕ → ℝ → ℝ
  hK_compact : ∀ i < n, IsCompact (K i)
  hK_sub : ∀ i < n, K i ⊆ Ioo (0 : ℝ) 1
  hK_meas : volume (Icc (0 : ℝ) 1 \ ({0, 1} ∪ ⋃ i ∈ Finset.range n, K i)) ≤ (2⁻¹ : ℝ≥0∞) ^ n
  hΦ_cont : ∀ i < n, Continuous (Φ i)
  hΦ_bound : ∀ i < n, ∀ x, |Φ i x| ≤ (2⁻¹ : ℝ) ^ i
  hΦ_quad : ∀ i < n, ∀ j < i, ∀ e ∈ K j, ∀ x, |Φ i x| ≤ (2⁻¹ : ℝ) ^ i * |x - e| ^ 2
  hΦ'_meas : ∀ i < n, Measurable (Φ' i)
  hΦ_deriv : ∀ i < n, ∀ᵐ x ∂volume, HasDerivAt (Φ i) (Φ' i x) x
  hΦ_target : ∀ i < n, ∀ᵐ x ∂volume, x ∈ K i →
    HasDerivAt (Φ i) (f x - ∑ j ∈ Finset.range i, Φ' j x) x

/-- Initial (empty) inductive state at `n = 0`. -/
private def emptyPartialSol (f : ℝ → ℝ) : PartialSol f 0 where
  K := fun _ => ∅
  Φ := fun _ _ => 0
  Φ' := fun _ _ => 0
  hK_compact := fun _ h => absurd h (Nat.not_lt_zero _)
  hK_sub := fun _ h => absurd h (Nat.not_lt_zero _)
  hK_meas := by
    simp only [Finset.range_zero, Finset.notMem_empty, iUnion_empty, union_empty, pow_zero]
    calc volume (Icc (0 : ℝ) 1 \ {0, 1}) ≤ volume (Icc (0 : ℝ) 1) := measure_mono sdiff_subset
      _ = 1 := by rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
  hΦ_cont := fun _ h => absurd h (Nat.not_lt_zero _)
  hΦ_bound := fun _ h => absurd h (Nat.not_lt_zero _)
  hΦ_quad := fun _ h => absurd h (Nat.not_lt_zero _)
  hΦ'_meas := fun _ h => absurd h (Nat.not_lt_zero _)
  hΦ_deriv := fun _ h => absurd h (Nat.not_lt_zero _)
  hΦ_target := fun _ h => absurd h (Nat.not_lt_zero _)

/-- One inductive step extending a `PartialSol f n` to `PartialSol f (n + 1)`. -/
private noncomputable def nextPartialSol {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) (n : ℕ) (S : PartialSol f n) :
    { S' : PartialSol f (n + 1) //
      ∀ i < n, S'.K i = S.K i ∧ S'.Φ i = S.Φ i ∧ S'.Φ' i = S.Φ' i } := by
  classical
  set E : Set ℝ := {0, 1} ∪ ⋃ i ∈ Finset.range n, S.K i
  have hEc : IsClosed E := by
    refine ((isClosed_singleton.union isClosed_singleton).union ?_)
    exact isClosed_biUnion_finset fun i hi => (S.hK_compact i (Finset.mem_range.1 hi)).isClosed
  have h0E : (0 : ℝ) ∈ E := Or.inl (Or.inl rfl)
  have h1E : (1 : ℝ) ∈ E := Or.inl (Or.inr rfl)
  set R : Set ℝ := Icc (0 : ℝ) 1 \ E
  have hRm : MeasurableSet R := measurableSet_Icc.diff hEc.measurableSet
  have hRsub : R ⊆ Ioo (0 : ℝ) 1 := fun x hx =>
    ⟨lt_of_le_of_ne hx.1.1 (fun h => hx.2 (h ▸ h0E)),
     lt_of_le_of_ne hx.1.2 (fun h => hx.2 (h ▸ h1E))⟩
  have hRfin : volume R ≠ ∞ := (measure_mono sdiff_subset |>.trans_lt measure_Icc_lt_top).ne
  -- Residual function `r x = f x - ∑ j < n, S.Φ' j x`
  let r : ℝ → ℝ := fun x => f x - ∑ j ∈ Finset.range n, S.Φ' j x
  have hr_meas : AEMeasurable r (volume.restrict (Icc (0 : ℝ) 1)) := by
    refine hf.sub (Measurable.aemeasurable ?_)
    exact Finset.measurable_sum _ fun j hj => S.hΦ'_meas j (Finset.mem_range.1 hj)
  -- Construct `K_new, Φ_new, Φ'_new`
  have hstep : ∃ (Kn : Set ℝ) (Φn Φn' : ℝ → ℝ),
      IsCompact Kn ∧ Kn ⊆ Ioo (0 : ℝ) 1 ∧
      volume (Icc (0 : ℝ) 1 \ (E ∪ Kn)) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) ∧
      Continuous Φn ∧
      (∀ x, |Φn x| ≤ (2⁻¹ : ℝ) ^ n) ∧
      (∀ e ∈ E, ∀ x, |Φn x| ≤ (2⁻¹ : ℝ) ^ n * |x - e| ^ 2) ∧
      Measurable Φn' ∧
      (∀ᵐ x ∂volume, HasDerivAt Φn (Φn' x) x) ∧
      (∀ᵐ x ∂volume, x ∈ Kn → HasDerivAt Φn (r x) x) := by
    by_cases hR0 : volume R = 0
    · refine ⟨∅, fun _ => 0, fun _ => 0, isCompact_empty, empty_subset _, ?_,
        continuous_const, fun _ => by simp, fun _ _ _ => by simp; positivity,
        measurable_const, Eventually.of_forall fun x => hasDerivAt_const x (0 : ℝ),
        Eventually.of_forall fun _ hx => hx.elim⟩
      simp [R, hR0]
    · have hR4 : volume R / 4 ≠ 0 := (ENNReal.div_pos hR0 (by norm_num)).ne'
      -- Closed (hence compact) subset `C ⊆ R` with `volume (R \ C) < volume R / 4`
      obtain ⟨C, hCR, hCc, hCmeas⟩ := hRm.exists_isClosed_sdiff_lt hRfin hR4
      -- Luzin's C-property applied to `r` with `ε = (volume R).toReal / 4`
      set ε : ℝ := (volume R).toReal / 4
      have hε : 0 < ε := div_pos (ENNReal.toReal_pos hR0 hRfin) (by norm_num)
      obtain ⟨P, hPI, hPp, hPnd, hPr, hPmeas⟩ := cProperty_of_aemeasurable hr_meas ε hε
      have hPcomp : volume (Icc (0 : ℝ) 1 \ P) ≤ volume R / 4 := by
        calc volume (Icc (0 : ℝ) 1 \ P) ≤ ENNReal.ofReal ε :=
              measure_sdiff_le_of_lt hPI hPp.closed.measurableSet hPmeas
          _ = ENNReal.ofReal ((volume R).toReal / 4) := rfl
          _ = ENNReal.ofReal (volume R).toReal / ENNReal.ofReal 4 :=
              ENNReal.ofReal_div_of_pos (by norm_num)
          _ = volume R / 4 := by rw [ENNReal.ofReal_toReal hRfin, ENNReal.ofReal_ofNat]
      set Kn := C ∩ P
      have hKn_sub_R : Kn ⊆ R := inter_subset_left.trans hCR
      have hKn_sub_Ioo : Kn ⊆ Ioo (0 : ℝ) 1 := hKn_sub_R.trans hRsub
      have hKn_closed : IsClosed Kn := hCc.inter hPp.closed
      have hKn_compact : IsCompact Kn :=
        isCompact_Icc.of_isClosed_subset hKn_closed (hKn_sub_Ioo.trans Ioo_subset_Icc_self)
      have hKn_nd : IsNowhereDense Kn :=
        hKn_closed.isNowhereDense_iff.2
          (subset_empty_iff.1 (hPnd ▸ interior_mono (inter_subset_right.trans subset_closure)))
      have hKn_disj : Disjoint Kn E := Set.disjoint_left.2 fun x hx => (hKn_sub_R hx).2
      have hKn_meas : volume (Icc (0 : ℝ) 1 \ (E ∪ Kn)) ≤ (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
        have hsub : Icc (0 : ℝ) 1 \ (E ∪ Kn) ⊆ (R \ C) ∪ (Icc (0 : ℝ) 1 \ P) := by
          intro x hx
          have hxR : x ∈ R := ⟨hx.1, fun hxE => hx.2 (Or.inl hxE)⟩
          by_cases hxC : x ∈ C
          · exact Or.inr ⟨hx.1, fun hxP => hx.2 (Or.inr ⟨hxC, hxP⟩)⟩
          · exact Or.inl ⟨hxR, hxC⟩
        have h4 : volume R / 4 + volume R / 4 = volume R / 2 := by
          rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, div_eq_mul_inv,
            ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
            ← div_eq_mul_inv, ← div_eq_mul_inv, ENNReal.add_halves]
        calc volume (Icc (0 : ℝ) 1 \ (E ∪ Kn))
            ≤ volume ((R \ C) ∪ (Icc (0 : ℝ) 1 \ P)) := measure_mono hsub
          _ ≤ volume (R \ C) + volume (Icc (0 : ℝ) 1 \ P) := measure_union_le _ _
          _ ≤ volume R / 4 + volume R / 4 := add_le_add hCmeas.le hPcomp
          _ = volume R / 2 := h4
          _ ≤ (2⁻¹ : ℝ≥0∞) ^ n / 2 := ENNReal.div_le_div_right S.hK_meas 2
          _ = (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by rw [pow_succ, ENNReal.div_eq_inv_mul, mul_comm]
      -- Tietze extension of `r` from `Kn` to `ℝ`
      obtain ⟨h, hh⟩ := ContinuousMap.exists_restrict_eq hKn_closed
        (⟨Kn.domRestrict r, continuousOn_iff_continuous_domRestrict.1
          (hPr.mono inter_subset_right)⟩ : C(Kn, ℝ))
      have hh_eq : ∀ x ∈ Kn, h x = r x := fun x hx => by
        have := congrArg (fun φ : C(Kn, ℝ) => φ ⟨x, hx⟩) hh
        simpa using this
      obtain ⟨Φn, Φn', hΦnc, hΦnb, hΦnq, hΦn'm, hΦnd, hΦnt⟩ :=
        exists_step_primitive hKn_compact hKn_nd hKn_sub_Ioo hEc h0E h1E hKn_disj
          h.continuous (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ n)
      refine ⟨Kn, Φn, Φn', hKn_compact, hKn_sub_Ioo, hKn_meas, hΦnc, hΦnb, hΦnq, hΦn'm, hΦnd, ?_⟩
      filter_upwards [hΦnt] with x hx hxKn
      rw [← hh_eq x hxKn]
      exact hx hxKn
  let ⟨Kn, hstep1⟩ := Classical.indefiniteDescription _ hstep
  let ⟨Φn, hstep2⟩ := Classical.indefiniteDescription _ hstep1
  let ⟨Φn', hKn_comp, hKn_sub, hKn_meas, hΦn_cont, hΦn_bound, hΦn_quad, hΦn'_meas, hΦn_deriv,
    hΦn_target⟩ := Classical.indefiniteDescription _ hstep2
  let K' : ℕ → Set ℝ := fun k => if k = n then Kn else S.K k
  let Φ' : ℕ → ℝ → ℝ := fun k => if k = n then Φn else S.Φ k
  let Φ'' : ℕ → ℝ → ℝ := fun k => if k = n then Φn' else S.Φ' k
  let S' : PartialSol f (n + 1) :=
    { K := K'
      Φ := Φ'
      Φ' := Φ''
      hK_compact := fun i hi => by
        by_cases h : i = n
        · subst h; simpa [K'] using hKn_comp
        · simpa [K', h] using S.hK_compact i (by omega)
      hK_sub := fun i hi => by
        by_cases h : i = n
        · subst h; simpa [K'] using hKn_sub
        · simpa [K', h] using S.hK_sub i (by omega)
      hK_meas := by
        have hunion : ({0, 1} ∪ ⋃ i ∈ Finset.range (n + 1), K' i) = E ∪ Kn := by
          ext x
          simp only [E, K', Finset.mem_range, mem_union, mem_iUnion]
          constructor
          · rintro (h01 | ⟨i, hi, hx⟩)
            · exact Or.inl (Or.inl h01)
            · by_cases h : i = n
              · subst h; simp only [↓reduceIte] at hx; exact Or.inr hx
              · simp only [h, ↓reduceIte] at hx
                exact Or.inl (Or.inr ⟨i, by omega, hx⟩)
          · rintro ((h01 | ⟨i, hi, hx⟩) | hx)
            · exact Or.inl h01
            · exact Or.inr ⟨i, by omega, by simp [Nat.ne_of_lt hi, hx]⟩
            · exact Or.inr ⟨n, by omega, by simp [hx]⟩
        rw [hunion]
        exact hKn_meas
      hΦ_cont := fun i hi => by
        by_cases h : i = n
        · subst h; simpa [Φ'] using hΦn_cont
        · simpa [Φ', h] using S.hΦ_cont i (by omega)
      hΦ_bound := fun i hi x => by
        by_cases h : i = n
        · subst h; simpa [Φ'] using hΦn_bound x
        · simpa [Φ', h] using S.hΦ_bound i (by omega) x
      hΦ_quad := fun i hi j hj e he x => by
        have hjne : j ≠ n := by omega
        have heS : e ∈ S.K j := by simpa [K', hjne] using he
        by_cases h : i = n
        · subst h
          have heE : e ∈ E := Or.inr (mem_biUnion (Finset.mem_range.2 hj) heS)
          simpa [Φ'] using hΦn_quad e heE x
        · simpa [Φ', h] using S.hΦ_quad i (by omega) j hj e heS x
      hΦ'_meas := fun i hi => by
        by_cases h : i = n
        · subst h; simpa [Φ''] using hΦn'_meas
        · simpa [Φ'', h] using S.hΦ'_meas i (by omega)
      hΦ_deriv := fun i hi => by
        by_cases h : i = n
        · subst h; simpa [Φ', Φ''] using hΦn_deriv
        · simpa [Φ', Φ'', h] using S.hΦ_deriv i (by omega)
      hΦ_target := fun i hi => by
        by_cases h : i = n
        · subst h
          filter_upwards [hΦn_target] with x hx hxK
          have hsum : ∑ j ∈ Finset.range i, Φ'' j x = ∑ j ∈ Finset.range i, S.Φ' j x :=
            Finset.sum_congr rfl fun j hj => by
              simp [Φ'', Nat.ne_of_lt (Finset.mem_range.1 hj)]
          rw [hsum]
          simpa [K', Φ', r] using hx (by simpa [K'] using hxK)
        · filter_upwards [S.hΦ_target i (by omega)] with x hx hxK
          have hsum : ∑ j ∈ Finset.range i, Φ'' j x = ∑ j ∈ Finset.range i, S.Φ' j x :=
            Finset.sum_congr rfl fun j hj => by
              have hji : j < i := Finset.mem_range.1 hj
              have hjn : j ≠ n := by omega
              simp [Φ'', hjn]
          rw [hsum]
          simpa [K', Φ', h] using hx (by simpa [K', h] using hxK) }
  exact ⟨S', fun i hi => ⟨ite_eq_right (Nat.ne_of_lt hi), ite_eq_right (Nat.ne_of_lt hi),
    ite_eq_right (Nat.ne_of_lt hi)⟩⟩

/-- Inductive sequence of partial solutions for Luzin's Theorem II. -/
private noncomputable def buildSol {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) : ∀ n, PartialSol f n
  | 0 => emptyPartialSol f
  | n + 1 => (nextPartialSol hf n (buildSol hf n)).1

private lemma buildSol_coh {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) :
    ∀ m n, n ≤ m → ∀ i < n,
      (buildSol hf m).K i = (buildSol hf n).K i ∧
      (buildSol hf m).Φ i = (buildSol hf n).Φ i ∧
      (buildSol hf m).Φ' i = (buildSol hf n).Φ' i := by
  intro m
  induction m with
  | zero =>
    intro n hnm i hi
    omega
  | succ m ih =>
    intro n hnm i hi
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact ⟨rfl, rfl, rfl⟩
    · have hstep := (nextPartialSol hf m (buildSol hf m)).2 i (by omega)
      have hprev := ih n (by omega) i hi
      exact ⟨hstep.1.trans hprev.1, hstep.2.1.trans hprev.2.1, hstep.2.2.trans hprev.2.2⟩

/-- **Luzin (1912), Theorem II (real-valued form).** Every Lebesgue measurable function
`f : ℝ → ℝ` on `[0, 1]` is almost everywhere on `[0, 1]` the ordinary derivative of a continuous
function `F : ℝ → ℝ`. -/
theorem exists_continuous_ae_hasDerivAt {f : ℝ → ℝ}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1))) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), HasDerivAt F (f x) x := by
  let K : ℕ → Set ℝ := fun i => (buildSol hf (i + 1)).K i
  let Φ : ℕ → ℝ → ℝ := fun i => (buildSol hf (i + 1)).Φ i
  let Φ' : ℕ → ℝ → ℝ := fun i => (buildSol hf (i + 1)).Φ' i
  have hK_eq : ∀ n i, i < n → (buildSol hf n).K i = K i :=
    fun n i hi => (buildSol_coh hf n (i + 1) hi i (by omega)).1
  have hΦ'_eq : ∀ n i, i < n → (buildSol hf n).Φ' i = Φ' i :=
    fun n i hi => (buildSol_coh hf n (i + 1) hi i (by omega)).2.2
  have hΦ_cont : ∀ i, Continuous (Φ i) := fun i => (buildSol hf (i + 1)).hΦ_cont i (by omega)
  have hΦ_bound : ∀ i x, |Φ i x| ≤ (2⁻¹ : ℝ) ^ i :=
    fun i x => (buildSol hf (i + 1)).hΦ_bound i (by omega) x
  have hΦ_quad : ∀ i j, j < i → ∀ e ∈ K j, ∀ x, |Φ i x| ≤ (2⁻¹ : ℝ) ^ i * |x - e| ^ 2 := by
    intro i j hj e he x
    have he' : e ∈ (buildSol hf (i + 1)).K j := by rwa [hK_eq (i + 1) j (by omega)]
    exact (buildSol hf (i + 1)).hΦ_quad i (by omega) j hj e he' x
  have hΦ_deriv : ∀ i, ∀ᵐ x ∂volume, HasDerivAt (Φ i) (Φ' i x) x :=
    fun i => (buildSol hf (i + 1)).hΦ_deriv i (by omega)
  have hΦ_target : ∀ i, ∀ᵐ x ∂volume, x ∈ K i →
      HasDerivAt (Φ i) (f x - ∑ j ∈ Finset.range i, Φ' j x) x := by
    intro i
    filter_upwards [(buildSol hf (i + 1)).hΦ_target i (by omega)] with x hx hxK
    have hsum : ∑ j ∈ Finset.range i, (buildSol hf (i + 1)).Φ' j x =
        ∑ j ∈ Finset.range i, Φ' j x :=
      Finset.sum_congr rfl fun j hj => by
        rw [hΦ'_eq (i + 1) j (by have := Finset.mem_range.1 hj; omega)]
    rw [← hsum]
    exact hx hxK
  -- Define `F x := ∑' i, Φ i x`
  let F : ℝ → ℝ := fun x => ∑' i, Φ i x
  have hgeom : Summable (fun i : ℕ => (2⁻¹ : ℝ) ^ i) := by
    simpa [one_div] using summable_geometric_two
  have hF_summable : ∀ x, Summable (fun i => Φ i x) := fun x =>
    Summable.of_norm_bounded hgeom (fun i => by
      simpa [Real.norm_eq_abs] using hΦ_bound i x)
  have hF_cont : Continuous F :=
    continuous_tsum hΦ_cont hgeom (fun i x => by
      simpa [Real.norm_eq_abs] using hΦ_bound i x)
  -- The union `⋃ i, K i` covers `[0, 1]` up to a null set
  have hcover : volume (Icc (0 : ℝ) 1 \ ⋃ i, K i) = 0 := by
    have hle : ∀ n : ℕ, volume (Icc (0 : ℝ) 1 \ ⋃ i, K i) ≤ (2⁻¹ : ℝ≥0∞) ^ n := by
      intro n
      have hsub : Icc (0 : ℝ) 1 \ ⋃ i, K i ⊆
          (Icc (0 : ℝ) 1 \ ({0, 1} ∪ ⋃ i ∈ Finset.range n, (buildSol hf n).K i)) ∪ {0, 1} := by
        intro x hx
        by_cases h01 : x ∈ ({0, 1} : Set ℝ)
        · exact Or.inr h01
        · refine Or.inl ⟨hx.1, ?_⟩
          rintro (h | hxU)
          · exact h01 h
          · simp only [mem_iUnion] at hxU
            obtain ⟨i, hi, hxi⟩ := hxU
            rw [hK_eq n i (Finset.mem_range.1 hi)] at hxi
            exact hx.2 (mem_iUnion.2 ⟨i, hxi⟩)
      have h01_null : volume ({0, 1} : Set ℝ) = 0 := by
        rw [show ({0, 1} : Set ℝ) = {0} ∪ {1} by rfl]
        exact measure_union_null (measure_singleton 0) (measure_singleton 1)
      calc volume (Icc (0 : ℝ) 1 \ ⋃ i, K i)
          ≤ volume ((Icc (0 : ℝ) 1 \ ({0, 1} ∪ ⋃ i ∈ Finset.range n, (buildSol hf n).K i)) ∪
              {0, 1}) := measure_mono hsub
        _ ≤ volume (Icc (0 : ℝ) 1 \ ({0, 1} ∪ ⋃ i ∈ Finset.range n, (buildSol hf n).K i)) +
            volume ({0, 1} : Set ℝ) := measure_union_le _ _
        _ ≤ (2⁻¹ : ℝ≥0∞) ^ n + 0 := add_le_add (buildSol hf n).hK_meas h01_null.le
        _ = (2⁻¹ : ℝ≥0∞) ^ n := add_zero _
    have htend : Tendsto (fun n : ℕ => (2⁻¹ : ℝ≥0∞) ^ n) atTop (𝓝 0) :=
      ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    exact le_antisymm (ge_of_tendsto' htend hle) zero_le
  -- Tail derivative is `0` at every `x ∈ K N`
  have htail_deriv : ∀ N, ∀ x ∈ K N,
      HasDerivAt (fun y => ∑' k, Φ (N + 1 + k) y) 0 x := by
    intro N x hxK
    have hsum_geom : Summable (fun k : ℕ => (2⁻¹ : ℝ) ^ (N + 1 + k)) :=
      hgeom.comp_injective (add_right_injective (N + 1))
    have hTx : ∑' k, Φ (N + 1 + k) x = 0 := by
      have hz : (fun k => Φ (N + 1 + k) x) = fun _ => 0 := funext fun k => by
        have h0 := hΦ_quad (N + 1 + k) N (by omega) x hxK x
        simp only [sub_self, abs_zero, sq, mul_zero] at h0
        exact abs_nonpos_iff.1 h0
      simp [hz]
    refine hasDerivAt_zero_of_abs_sub_le_sq
      (C := ∑' k : ℕ, (2⁻¹ : ℝ) ^ (N + 1 + k)) fun y => ?_
    rw [hTx, sub_zero, ← Real.norm_eq_abs]
    have hnorm_sum : Summable (fun k => ‖Φ (N + 1 + k) y‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => by simpa [Real.norm_eq_abs] using hΦ_quad (N + 1 + k) N (by omega) x hxK y)
        (hsum_geom.mul_right (|y - x| ^ 2))
    calc ‖∑' k, Φ (N + 1 + k) y‖
        ≤ ∑' k, ‖Φ (N + 1 + k) y‖ := norm_tsum_le_tsum_norm hnorm_sum
      _ ≤ ∑' k, (2⁻¹ : ℝ) ^ (N + 1 + k) * |y - x| ^ 2 :=
          hnorm_sum.tsum_le_tsum
            (fun k => by simpa [Real.norm_eq_abs] using hΦ_quad (N + 1 + k) N (by omega) x hxK y)
            (hsum_geom.mul_right (|y - x| ^ 2))
      _ = (∑' k, (2⁻¹ : ℝ) ^ (N + 1 + k)) * |y - x| ^ 2 := tsum_mul_right
  -- At a.e. `x ∈ K N`, `HasDerivAt F (f x) x`
  have hF_deriv_on_K : ∀ N, ∀ᵐ x ∂volume, x ∈ K N → HasDerivAt F (f x) x := by
    intro N
    have hprev : ∀ᵐ x ∂volume, ∀ j ∈ Finset.range N, HasDerivAt (Φ j) (Φ' j x) x :=
      (ae_ball_iff (Finset.countable_toSet (Finset.range N))).2 fun j _ => hΦ_deriv j
    filter_upwards [hprev, hΦ_target N] with x hxprev hxN hxK
    have hhead : HasDerivAt (fun y => ∑ j ∈ Finset.range N, Φ j y)
        (∑ j ∈ Finset.range N, Φ' j x) x :=
      HasDerivAt.fun_sum fun j hj => hxprev j hj
    have hcomb : HasDerivAt (fun y =>
        (∑ j ∈ Finset.range N, Φ j y) + Φ N y + ∑' k, Φ (N + 1 + k) y)
        ((∑ j ∈ Finset.range N, Φ' j x) + (f x - ∑ j ∈ Finset.range N, Φ' j x) + 0) x :=
      (hhead.fun_add (hxN hxK)).fun_add (htail_deriv N x hxK)
    have hEq : (fun y => (∑ j ∈ Finset.range N, Φ j y) + Φ N y + ∑' k, Φ (N + 1 + k) y) = F := by
      funext y
      have h1 := (hF_summable y).sum_add_tsum_nat_add (N + 1)
      rw [Finset.sum_range_succ] at h1
      simpa [F, add_comm (N + 1)] using h1
    rw [hEq] at hcomb
    simpa using hcomb
  -- Combine over all `N` and restrict to `[0, 1]`
  refine ⟨F, hF_cont, ?_⟩
  have hae_all : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), ∀ N, x ∈ K N → HasDerivAt F (f x) x :=
    ae_restrict_of_ae (ae_all_iff.2 hF_deriv_on_K)
  have hae_mem : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), x ∈ ⋃ i, K i := by
    rw [ae_restrict_iff' measurableSet_Icc, ae_iff]
    have hset : {x | ¬ (x ∈ Icc (0 : ℝ) 1 → x ∈ ⋃ i, K i)} = Icc (0 : ℝ) 1 \ ⋃ i, K i := by
      ext x; simp [and_assoc]
    rw [hset]
    exact hcover
  filter_upwards [hae_all, hae_mem] with x hxall hxmem
  obtain ⟨N, hN⟩ := mem_iUnion.1 hxmem
  exact hxall N hN

/-- **Luzin (1912), Theorem II (extended-real form).** If `f : ℝ → EReal` is Lebesgue measurable
on `[0, 1]` and finite almost everywhere on `[0, 1]`, there exists a continuous function
`F : ℝ → ℝ` that is differentiable almost everywhere on `[0, 1]` with ordinary derivative equal
to `f` almost everywhere. -/
theorem exists_continuous_ae_hasDerivAt_ereal {f : ℝ → EReal}
    (hf : AEMeasurable f (volume.restrict (Icc (0 : ℝ) 1)))
    (hfin : ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)), f x ≠ ⊥ ∧ f x ≠ ⊤) :
    ∃ F : ℝ → ℝ, Continuous F ∧
      ∀ᵐ x ∂(volume.restrict (Icc (0 : ℝ) 1)),
        DifferentiableAt ℝ F x ∧ ((deriv F x : ℝ) : EReal) = f x := by
  have hf' : AEMeasurable (fun x => (f x).toReal) (volume.restrict (Icc (0 : ℝ) 1)) :=
    measurable_ereal_toReal.comp_aemeasurable hf
  obtain ⟨F, hFc, hFd⟩ := exists_continuous_ae_hasDerivAt hf'
  refine ⟨F, hFc, ?_⟩
  filter_upwards [hFd, hfin] with x hdx hfx
  exact ⟨hdx.differentiableAt, by rw [hdx.deriv, EReal.coe_toReal hfx.2 hfx.1]⟩

end SovietLean.Luzin1912
