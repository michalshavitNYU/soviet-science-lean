module

public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Kolmogorov (1954), *On conservation of conditionally periodic motions...*

Entry: `entries/analysis/1954-kolmogorov-kam-small-divisors/`.

In his four-page 1954 *Doklady* note («О сохранении условно-периодических движений при малом
изменении функции Гамильтона», vol. 98, no. 4, pp. 527–530), A. N. Kolmogorov inaugurated
KAM (Kolmogorov–Arnold–Moser) theory by announcing that most quasi-periodic invariant tori of a
non-degenerate analytic integrable Hamiltonian system with `s` degrees of freedom survive small
analytic perturbations.

Two foundational pillars of Kolmogorov's note are formalized here:

1. **The small-divisor / Diophantine full-measure lemma.** A frequency vector `ω : Fin s → ℝ` is
   `(c, τ)`-Diophantine (`IsDiophantine c τ ω`) if
   `c / |k|₁^τ ≤ |⟨k, ω⟩|` for every nonzero integer vector `k : Fin s → ℤ`.
   For every exponent `τ > s - 1` (in particular any fixed `τ = s` or `τ = s + 1`), the set
   `DiophantineVectors s τ = ⋃ c > 0, {ω | IsDiophantine c τ ω}` has full Lebesgue measure in `ℝˢ`
   (`volume (DiophantineVectors s τ)ᶜ = 0`, equivalently `∀ᵐ ω, ∃ c > 0, IsDiophantine c τ ω`).
   Quantitatively, on any box `[-R, R]ˢ`, the measure of frequencies failing `IsDiophantine c τ`
   is bounded by `O(c)` (`volume_nonDiophantine_in_box_le`).

2. **Non-resonance and the KAM homological equation on the `s`-torus.** Every Diophantine frequency
   vector is rationally independent (`dot_ne_zero_of_isDiophantine`). Given an analytic periodic
   function `f(θ) = ∑_{k ∈ ℤˢ} f̂_k e^{i ⟨k, θ⟩}` whose Fourier coefficients satisfy the complex
   strip decay bound `‖f̂_k‖ ≤ M e^{-ρ |k|₁}` (`ρ > 0`), the linear homological equation
   `D_ω u = f - f̂_0` along the quasi-periodic flow `t ↦ θ + t ω` is solved in Fourier modes by
   `û_0 = 0`, `û_k = f̂_k / (i ⟨k, ω⟩)` (`k ≠ 0`). Because `ω` is `(c, τ)`-Diophantine, the small
   divisors are absorbed by an arbitrarily small loss of analyticity strip `0 < σ < ρ`:
   `‖û_k‖ ≤ (M / c) (τ / (e σ))^τ e^{-(ρ - σ) |k|₁}` (`norm_homologicalCoeff_le`),
   the resulting Fourier series converges absolutely and uniformly on `ℝˢ` to a `2π`-periodic
   function `u`, and `d/dt|_{t=0} u(θ + t ω) = f(θ) - f̂_0` everywhere
   (`hasDerivAt_homological_solution`).

## Formal version

* A frequency vector with `s` degrees of freedom is `ω : Fin s → ℝ`; integer wavevectors are
  `k : Fin s → ℤ`, with inner product `dot k ω = ∑ i, (k i : ℝ) * ω i` and norms
  `l1Norm k = ∑ i, |(k i : ℝ)|` and `linfNorm k = sup_i |k i|`.
* "Almost all frequency vectors" is Lebesgue measure `volume` on `Fin s → ℝ` (product Lebesgue
  measure `Measure.pi (fun _ => volume)`).
* The Diophantine condition is stated with the `ℓ¹` norm `l1Norm k`; since
  `linfNorm k ≤ l1Norm k ≤ s * linfNorm k`, the `ℓ¹` and `ℓ∞` Diophantine sets coincide up to
  rescaling the constant `c`.
* The directional derivative along the linear torus flow `D_ω u(θ)` is stated directly as
  `HasDerivAt (fun t : ℝ => u (fun i => θ i + t * ω i)) (f θ - fhat 0) 0`.

All proofs in this file are self-contained over Mathlib (using product Lebesgue measure
`volume_preserving_piFinSuccAbove`, Tonelli's theorem `Measure.prod_apply_symm`, `p`-series
convergence `Real.summable_nat_rpow_inv`, and termwise differentiation of series
`hasDerivAt_tsum`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

namespace SovietLean.Kolmogorov1954KAM

/-! ### Frequency vectors, lattice norms, and Kolmogorov's Diophantine condition -/

/-- Euclidean inner product `⟨k, ω⟩ = ∑ i, k_i ω_i` of an integer vector `k` and a frequency
vector `ω`. -/
def dot {s : ℕ} (k : Fin s → ℤ) (ω : Fin s → ℝ) : ℝ :=
  ∑ i : Fin s, (k i : ℝ) * ω i

/-- The `ℓ¹` norm `|k|₁ = ∑ i, |k_i|` of an integer vector `k : Fin s → ℤ`. -/
def l1Norm {s : ℕ} (k : Fin s → ℤ) : ℝ :=
  ∑ i : Fin s, |(k i : ℝ)|

/-- The `ℓ∞` norm `‖k‖_∞ = max_i |k_i|` of an integer vector `k : Fin s → ℤ`, as a natural
number. -/
def linfNorm {s : ℕ} (k : Fin s → ℤ) : ℕ :=
  Finset.univ.sup fun i => (k i).natAbs

/-- Kolmogorov's `(c, τ)`-Diophantine (strong non-resonance) condition on a frequency vector
`ω : Fin s → ℝ`: `|⟨k, ω⟩| ≥ c / |k|₁^τ` for every nonzero `k : Fin s → ℤ`. -/
def IsDiophantine {s : ℕ} (c τ : ℝ) (ω : Fin s → ℝ) : Prop :=
  ∀ k : Fin s → ℤ, k ≠ 0 → c / (l1Norm k) ^ τ ≤ |dot k ω|

/-- The set of frequency vectors in `ℝˢ` that are `(c, τ)`-Diophantine for some `c > 0`. -/
def DiophantineVectors (s : ℕ) (τ : ℝ) : Set (Fin s → ℝ) :=
  ⋃ c > (0 : ℝ), {ω : Fin s → ℝ | IsDiophantine c τ ω}

/-- The closed cube `[-R, R]ˢ` in `ℝˢ`. -/
def box (s : ℕ) (R : ℝ) : Set (Fin s → ℝ) :=
  Set.univ.pi fun _ : Fin s => Set.Icc (-R) R

/-- The resonant slab `{ω ∈ [-R, R]ˢ | |⟨k, ω⟩| < δ}` of width `2δ` around the hyperplane
`⟨k, ω⟩ = 0`. -/
def resonantSlab {s : ℕ} (R : ℝ) (k : Fin s → ℤ) (δ : ℝ) : Set (Fin s → ℝ) :=
  {ω ∈ box s R | |dot k ω| < δ}

lemma l1Norm_nonneg {s : ℕ} (k : Fin s → ℤ) : 0 ≤ l1Norm k :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma natAbs_le_linfNorm {s : ℕ} (k : Fin s → ℤ) (i : Fin s) :
    (k i).natAbs ≤ linfNorm k :=
  Finset.le_sup (f := fun j => (k j).natAbs) (Finset.mem_univ i)

lemma linfNorm_eq_zero_iff {s : ℕ} (k : Fin s → ℤ) : linfNorm k = 0 ↔ k = 0 := by
  constructor
  · intro h
    funext i
    have hle : (k i).natAbs ≤ 0 := h ▸ natAbs_le_linfNorm k i
    exact Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero hle)
  · rintro rfl
    simp [linfNorm]

lemma linfNorm_pos_of_ne_zero {s : ℕ} {k : Fin s → ℤ} (hk : k ≠ 0) : 0 < linfNorm k :=
  Nat.pos_of_ne_zero (mt (linfNorm_eq_zero_iff k).mp hk)

lemma exists_natAbs_eq_linfNorm {s : ℕ} {k : Fin s → ℤ} (hk : k ≠ 0) :
    ∃ i : Fin s, (k i).natAbs = linfNorm k := by
  have hne : (Finset.univ : Finset (Fin s)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    apply hk
    funext i
    exact (Finset.notMem_empty i (h ▸ Finset.mem_univ i)).elim
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun j => (k j).natAbs)
  exact ⟨i, hi.symm⟩

lemma linfNorm_le_l1Norm {s : ℕ} (k : Fin s → ℤ) : (linfNorm k : ℝ) ≤ l1Norm k := by
  by_cases hk : k = 0
  · subst hk; simp [linfNorm, l1Norm]
  · obtain ⟨i, hi⟩ := exists_natAbs_eq_linfNorm hk
    calc (linfNorm k : ℝ) = ((k i).natAbs : ℝ) := by rw [hi]
      _ = |(k i : ℝ)| := by rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      _ ≤ ∑ j : Fin s, |(k j : ℝ)| :=
        Finset.single_le_sum (fun j _ => abs_nonneg (k j : ℝ)) (Finset.mem_univ i)

lemma l1Norm_le_mul_linfNorm {s : ℕ} (k : Fin s → ℤ) :
    l1Norm k ≤ (s : ℝ) * (linfNorm k : ℝ) := by
  calc l1Norm k = ∑ i : Fin s, ((k i).natAbs : ℝ) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
    _ ≤ ∑ _i : Fin s, (linfNorm k : ℝ) :=
        Finset.sum_le_sum fun i _ => Nat.cast_le.mpr (natAbs_le_linfNorm k i)
    _ = (s : ℝ) * (linfNorm k : ℝ) := by simp

lemma one_le_l1Norm_of_ne_zero {s : ℕ} {k : Fin s → ℤ} (hk : k ≠ 0) : 1 ≤ l1Norm k := by
  have h1 : (1 : ℝ) ≤ (linfNorm k : ℝ) := by exact_mod_cast linfNorm_pos_of_ne_zero hk
  exact h1.trans (linfNorm_le_l1Norm k)

lemma l1Norm_pos_of_ne_zero {s : ℕ} {k : Fin s → ℤ} (hk : k ≠ 0) : 0 < l1Norm k :=
  lt_of_lt_of_le zero_lt_one (one_le_l1Norm_of_ne_zero hk)

lemma isDiophantine_mono_const {s : ℕ} {c₁ c₂ τ : ℝ} {ω : Fin s → ℝ}
    (hc : c₁ ≤ c₂) (hω : IsDiophantine c₂ τ ω) : IsDiophantine c₁ τ ω := by
  intro k hk
  have hpos : 0 < (l1Norm k) ^ τ := Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hk) τ
  exact (div_le_div_of_nonneg_right hc hpos.le).trans (hω k hk)

/-! ### Resonant slab measure bound -/

/-- One-dimensional slice estimate: for `a ≠ 0`, the interval `{x : ℝ | |a x + b| < δ}` has
Lebesgue measure `ENNReal.ofReal (2 δ / |a|)`. -/
lemma volume_abs_linear_lt {a b δ : ℝ} (ha : a ≠ 0) :
    volume {x : ℝ | |a * x + b| < δ} = ENNReal.ofReal (2 * δ / |a|) := by
  have hpos : 0 < |a| := abs_pos.mpr ha
  have hset : {x : ℝ | |a * x + b| < δ} = Ioo (-b / a - δ / |a|) (-b / a + δ / |a|) := by
    ext x
    simp only [mem_ofPred_eq, mem_Ioo]
    have hmul : |a * x + b| = |a| * |x - (-b / a)| := by
      rw [← abs_mul]
      congr 1
      field_simp [ha]
      ring
    rw [hmul, ← lt_div_iff₀' hpos, abs_sub_lt_iff]
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [hset, Real.volume_Ioo]
  congr 1
  ring

/-- Volume of the cube `[-R, R]ⁿ`. -/
lemma volume_box {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    volume (box n R) = ENNReal.ofReal ((2 * R) ^ n) := by
  change Measure.pi (fun _ : Fin n => (volume : Measure ℝ))
    (Set.univ.pi fun _ => Set.Icc (-R) R) = _
  rw [Measure.pi_pi]
  simp only [Real.volume_Icc, sub_neg_eq_add, ← two_mul, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  rw [← ENNReal.ofReal_pow (by linarith)]

/-- **Resonant slab measure bound.** For any nonzero integer vector `k : Fin s → ℤ`, `R ≥ 0`, and
`δ ≥ 0`, the resonant slab `{ω ∈ [-R, R]ˢ | |⟨k, ω⟩| < δ}` has Lebesgue measure at most
`(2δ / ‖k‖_∞) (2R)^{s-1}`. -/
theorem volume_resonantSlab_le {s : ℕ} {R δ : ℝ} (hR : 0 ≤ R) (hδ : 0 ≤ δ)
    {k : Fin s → ℤ} (hk : k ≠ 0) :
    volume (resonantSlab R k δ) ≤
      ENNReal.ofReal (2 * δ / (linfNorm k : ℝ) * (2 * R) ^ (s - 1)) := by
  cases s with
  | zero =>
    exfalso
    exact hk (Subsingleton.elim k 0)
  | succ n =>
    simp only [Nat.add_sub_cancel]
    obtain ⟨i₀, hi₀⟩ := exists_natAbs_eq_linfNorm hk
    have hki₀_pos : 0 < (k i₀).natAbs := hi₀.symm ▸ linfNorm_pos_of_ne_zero hk
    have hki₀_ne : (k i₀ : ℝ) ≠ 0 := by
      exact_mod_cast Int.natAbs_ne_zero.mp hki₀_pos.ne'
    have hki₀_abs : |(k i₀ : ℝ)| = (linfNorm k : ℝ) := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast, hi₀]
    set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i₀).symm
    let T : Set (ℝ × (Fin n → ℝ)) :=
      {p | p.2 ∈ box n R ∧
        |(k i₀ : ℝ) * p.1 + ∑ j : Fin n, (k (i₀.succAbove j) : ℝ) * p.2 j| < δ}
    have hsub : e ⁻¹' resonantSlab R k δ ⊆ T := by
      rintro ⟨x, y⟩ ⟨hybox, hdot⟩
      refine ⟨?_, ?_⟩
      · intro j _
        have hmem := hybox (i₀.succAbove j) (mem_univ _)
        simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hmem
      · have hsplit : dot k (e (x, y)) =
            (k i₀ : ℝ) * x + ∑ j : Fin n, (k (i₀.succAbove j) : ℝ) * y j := by
          unfold dot
          rw [Fin.sum_univ_succAbove _ i₀]
          simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
        rwa [← hsplit]
    have hTm : MeasurableSet T := by
      have h1 : MeasurableSet {p : ℝ × (Fin n → ℝ) | p.2 ∈ box n R} :=
        (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage measurable_snd
      have hcont : Continuous (fun p : ℝ × (Fin n → ℝ) =>
          |(k i₀ : ℝ) * p.1 + ∑ j : Fin n, (k (i₀.succAbove j) : ℝ) * p.2 j|) :=
        Continuous.abs <|
          (continuous_const.mul continuous_fst).add
            (continuous_finsetSum _ fun j _ =>
              continuous_const.mul ((continuous_apply j).comp continuous_snd))
      have h2 : MeasurableSet {p : ℝ × (Fin n → ℝ) |
          |(k i₀ : ℝ) * p.1 + ∑ j : Fin n, (k (i₀.succAbove j) : ℝ) * p.2 j| < δ} :=
        (isOpen_lt hcont continuous_const).measurableSet
      exact h1.inter h2
    have hboxm : MeasurableSet (box n R) :=
      MeasurableSet.univ_pi fun _ => measurableSet_Icc
    calc volume (resonantSlab R k δ)
        = (volume.prod volume) (e ⁻¹' resonantSlab R k δ) :=
          (hmp.measure_preimage_equiv (resonantSlab R k δ)).symm
      _ ≤ (volume.prod volume) T := measure_mono hsub
      _ = ∫⁻ y : Fin n → ℝ, volume ((fun x : ℝ => (x, y)) ⁻¹' T) ∂volume :=
          Measure.prod_apply_symm hTm
      _ ≤ ∫⁻ y : Fin n → ℝ,
            (box n R).indicator (fun _ => ENNReal.ofReal (2 * δ / (linfNorm k : ℝ))) y ∂volume := by
          refine lintegral_mono fun y => ?_
          by_cases hy : y ∈ box n R
          · rw [indicator_of_mem hy]
            have hslice : (fun x : ℝ => (x, y)) ⁻¹' T =
                {x : ℝ | |(k i₀ : ℝ) * x + ∑ j : Fin n, (k (i₀.succAbove j) : ℝ) * y j| < δ} := by
              ext x
              simp [T, hy]
            rw [hslice, volume_abs_linear_lt hki₀_ne, hki₀_abs]
          · rw [indicator_of_notMem hy]
            have hslice : (fun x : ℝ => (x, y)) ⁻¹' T = ∅ := by
              ext x
              simp [T, hy]
            rw [hslice, measure_empty]
      _ = ENNReal.ofReal (2 * δ / (linfNorm k : ℝ)) * volume (box n R) := by
          rw [lintegral_indicator_const hboxm]
      _ = ENNReal.ofReal (2 * δ / (linfNorm k : ℝ)) * ENNReal.ofReal ((2 * R) ^ n) := by
          rw [volume_box hR]
      _ = ENNReal.ofReal (2 * δ / (linfNorm k : ℝ) * (2 * R) ^ n) := by
          rw [← ENNReal.ofReal_mul (by positivity)]

/-! ### Convergence of the integer lattice sum -/

/-- The finite integer cube `{k : Fin s → ℤ | ‖k‖_∞ ≤ m}`. -/
def intCube (s m : ℕ) : Finset (Fin s → ℤ) :=
  Fintype.piFinset fun _ : Fin s => Finset.Icc (-(m : ℤ)) (m : ℤ)

/-- The finite integer shell `{k : Fin s → ℤ | ‖k‖_∞ = m}`. -/
def intShell (s m : ℕ) : Finset (Fin s → ℤ) :=
  (intCube s m).filter fun k => linfNorm k = m

lemma mem_intCube_iff {s m : ℕ} {k : Fin s → ℤ} : k ∈ intCube s m ↔ linfNorm k ≤ m := by
  simp only [intCube, Fintype.mem_piFinset, Finset.mem_Icc, linfNorm, Finset.sup_le_iff,
    Finset.mem_univ, forall_true_left]
  refine forall_congr' fun i => ?_
  omega

lemma mem_intShell_iff {s m : ℕ} {k : Fin s → ℤ} : k ∈ intShell s m ↔ linfNorm k = m := by
  simp only [intShell, Finset.mem_filter, mem_intCube_iff]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

lemma card_intCube (s m : ℕ) : (intCube s m).card = (2 * m + 1) ^ s := by
  rw [intCube, Fintype.card_piFinset]
  simp only [Int.card_Icc, sub_neg_eq_add, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  omega

lemma pow_sub_pow_le {a b s : ℕ} (h : b ≤ a) : a ^ s - b ^ s ≤ (a - b) * s * a ^ (s - 1) := by
  induction s with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      have hpow : b ^ (m + 1) ≤ a ^ (m + 1) := Nat.pow_le_pow_left h _
      have h1 : a ^ (m + 2) - b ^ (m + 2) =
          (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1)) := by
        zify [h, hpow, Nat.pow_le_pow_left h (m + 2)]
        ring
      rw [h1]
      have h2 : b * (a ^ (m + 1) - b ^ (m + 1)) ≤ a * ((a - b) * (m + 1) * a ^ m) :=
        Nat.mul_le_mul h ih
      calc (a - b) * a ^ (m + 1) + b * (a ^ (m + 1) - b ^ (m + 1))
          ≤ (a - b) * a ^ (m + 1) + a * ((a - b) * (m + 1) * a ^ m) := Nat.add_le_add_left h2 _
        _ = (a - b) * (m + 2) * a ^ (m + 1) := by ring

lemma card_intShell_le {s m : ℕ} (hm : 1 ≤ m) :
    (intShell s m).card ≤ 2 * s * (3 * m) ^ (s - 1) := by
  have hsub : intCube s (m - 1) ⊆ intCube s m := fun k hk =>
    mem_intCube_iff.mpr ((mem_intCube_iff.mp hk).trans (Nat.sub_le m 1))
  have hshell : intShell s m = intCube s m \ intCube s (m - 1) := by
    ext k
    simp only [mem_intShell_iff, Finset.mem_sdiff, mem_intCube_iff]
    omega
  rw [hshell, Finset.card_sdiff_of_subset hsub, card_intCube, card_intCube]
  have h2m : 2 * (m - 1) + 1 = 2 * m - 1 := by omega
  rw [h2m]
  have hle : 2 * m - 1 ≤ 2 * m + 1 := by omega
  have hdiff : (2 * m + 1) - (2 * m - 1) = 2 := by omega
  have h3m : 2 * m + 1 ≤ 3 * m := by omega
  calc (2 * m + 1) ^ s - (2 * m - 1) ^ s
      ≤ ((2 * m + 1) - (2 * m - 1)) * s * (2 * m + 1) ^ (s - 1) := pow_sub_pow_le hle
    _ = 2 * s * (2 * m + 1) ^ (s - 1) := by rw [hdiff]
    _ ≤ 2 * s * (3 * m) ^ (s - 1) :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3m _)

/-- **Convergence of the integer lattice sum.** For every dimension `s` and exponent `τ > s - 1`,
the series `∑_{k ∈ ℤˢ \ {0}} ‖k‖_∞^{-(τ + 1)}` converges. -/
theorem summable_inv_linfNorm_rpow {s : ℕ} {τ : ℝ} (hτ : (s : ℝ) - 1 < τ) :
    Summable fun k : {k : Fin s → ℤ // k ≠ 0} => ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹ := by
  cases s with
  | zero =>
    have : IsEmpty {k : Fin 0 → ℤ // k ≠ 0} :=
      ⟨fun k => k.2 (Subsingleton.elim k.1 0)⟩
    exact summable_empty
  | succ n =>
    have hτ' : 1 < τ + 1 - (n : ℝ) := by
      push_cast at hτ
      linarith
    have hp : Summable fun m : ℕ => ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹ :=
      Real.summable_nat_rpow_inv.mpr hτ'
    set C : ℝ :=
      2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n * ∑' m : ℕ, ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹
    refine summable_of_sum_le (c := C) (fun k => by positivity) fun F => ?_
    set M : ℕ := F.sup fun k => linfNorm k.1
    have hmaps : ∀ k ∈ F, linfNorm k.1 ∈ Finset.Icc 1 M := fun k hk =>
      Finset.mem_Icc.mpr
        ⟨linfNorm_pos_of_ne_zero k.2, Finset.le_sup (f := fun x => linfNorm x.1) hk⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have hterm : ∀ m ∈ Finset.Icc 1 M,
        ∑ k ∈ F.filter (fun x => linfNorm x.1 = m), ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹ ≤
          (2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n) * ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹ := by
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
      have hcard : (F.filter fun x => linfNorm x.1 = m).card ≤ (intShell (n + 1) m).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ ?_
        · intro k hk
          exact mem_intShell_iff.mpr (Finset.mem_filter.mp hk).2
        · intro a _ b _ h; exact Subtype.ext h
      have hcard' : ((F.filter fun x => linfNorm x.1 = m).card : ℝ) ≤
          2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n * (m : ℝ) ^ n := by
        have hnat := hcard.trans (card_intShell_le hm1)
        simp only [Nat.add_sub_cancel] at hnat
        have hcast : ((F.filter fun x => linfNorm x.1 = m).card : ℝ) ≤
            ((2 * (n + 1) * (3 * m) ^ n : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        calc ((F.filter fun x => linfNorm x.1 = m).card : ℝ)
            ≤ ((2 * (n + 1) * (3 * m) ^ n : ℕ) : ℝ) := hcast
          _ = 2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n * (m : ℝ) ^ n := by
              push_cast [mul_pow]; ring
      calc ∑ k ∈ F.filter (fun x => linfNorm x.1 = m), ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹
          = ∑ _k ∈ F.filter (fun x => linfNorm x.1 = m), ((m : ℝ) ^ (τ + 1))⁻¹ :=
            Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
        _ = ((F.filter fun x => linfNorm x.1 = m).card : ℝ) * ((m : ℝ) ^ (τ + 1))⁻¹ := by
            simp
        _ ≤ (2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n * (m : ℝ) ^ n) * ((m : ℝ) ^ (τ + 1))⁻¹ :=
            mul_le_mul_of_nonneg_right hcard' (by positivity)
        _ = (2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n) * ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹ := by
            have hpow : (m : ℝ) ^ n * ((m : ℝ) ^ (τ + 1))⁻¹ = ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹ := by
              rw [← Real.rpow_natCast (m : ℝ) n, Real.rpow_sub hm_pos, div_eq_mul_inv,
                mul_inv, inv_inv, mul_comm]
            rw [mul_assoc, hpow]
    calc ∑ m ∈ Finset.Icc 1 M,
            ∑ k ∈ F.filter (fun x => linfNorm x.1 = m), ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹
        ≤ ∑ m ∈ Finset.Icc 1 M,
            (2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n) * ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹ :=
          Finset.sum_le_sum hterm
      _ = (2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n) *
            ∑ m ∈ Finset.Icc 1 M, ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * ((n + 1 : ℕ) : ℝ) * (3 : ℝ) ^ n) *
            ∑' m : ℕ, ((m : ℝ) ^ (τ + 1 - (n : ℝ)))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (hp.sum_le_tsum (Finset.Icc 1 M) fun _ _ => by positivity) (by positivity)

/-! ### Kolmogorov's Small-Divisor Lemma (1954) -/

/-- **Quantitative measure bound on boxes.** For every `R ≥ 0`, `τ > s - 1`, and `c ≥ 0`, the set
of frequencies in `[-R, R]ˢ` failing Kolmogorov's `(c, τ)`-Diophantine condition has Lebesgue
measure `O(c)`: explicitly, at most
`c · 2 (2R)^{s-1} ∑_{k ≠ 0} ‖k‖_∞^{-(τ+1)}`. -/
theorem volume_nonDiophantine_in_box_le {s : ℕ} {R τ c : ℝ}
    (hR : 0 ≤ R) (hτ : (s : ℝ) - 1 < τ) (hc : 0 ≤ c) :
    volume {ω ∈ box s R | ¬ IsDiophantine c τ ω} ≤
      ENNReal.ofReal (c * (2 * (2 * R) ^ (s - 1) *
        ∑' k : {k : Fin s → ℤ // k ≠ 0}, ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹)) := by
  cases s with
  | zero =>
    have hempty : {ω ∈ box 0 R | ¬ IsDiophantine c τ ω} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
      intro _ k hk
      exact (hk (Subsingleton.elim k 0)).elim
    rw [hempty, measure_empty]
    exact bot_le
  | succ n =>
    have hτ0 : 0 ≤ τ := by
      push_cast at hτ
      linarith
    have hsub : {ω ∈ box (n + 1) R | ¬ IsDiophantine c τ ω} ⊆
        ⋃ k : {k : Fin (n + 1) → ℤ // k ≠ 0},
          resonantSlab R k.1 (c / (l1Norm k.1) ^ τ) := by
      intro ω ⟨hωbox, hnot⟩
      unfold IsDiophantine at hnot
      push Not at hnot
      obtain ⟨k, hk, hlt⟩ := hnot
      exact mem_iUnion.mpr ⟨⟨k, hk⟩, hωbox, hlt⟩
    have hsum := summable_inv_linfNorm_rpow (s := n + 1) hτ
    have hsum_mul : Summable fun k : {k : Fin (n + 1) → ℤ // k ≠ 0} =>
        c * (2 * (2 * R) ^ n) * ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹ :=
      hsum.mul_left _
    have hbound : ∀ k : {k : Fin (n + 1) → ℤ // k ≠ 0},
        2 * (c / (l1Norm k.1) ^ τ) / (linfNorm k.1 : ℝ) * (2 * R) ^ n ≤
          c * (2 * (2 * R) ^ n) * ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹ := by
      intro k
      have hinf_pos : (0 : ℝ) < (linfNorm k.1 : ℝ) := by
        exact_mod_cast linfNorm_pos_of_ne_zero k.2
      have hpow_le : (linfNorm k.1 : ℝ) ^ τ ≤ (l1Norm k.1) ^ τ :=
        Real.rpow_le_rpow hinf_pos.le (linfNorm_le_l1Norm k.1) hτ0
      have hdiv_le : c / (l1Norm k.1) ^ τ ≤ c / (linfNorm k.1 : ℝ) ^ τ :=
        div_le_div_of_nonneg_left hc (Real.rpow_pos_of_pos hinf_pos τ) hpow_le
      have hpow_add :
          (linfNorm k.1 : ℝ) ^ (τ + 1) = (linfNorm k.1 : ℝ) ^ τ * (linfNorm k.1 : ℝ) := by
        rw [Real.rpow_add hinf_pos, Real.rpow_one]
      calc 2 * (c / (l1Norm k.1) ^ τ) / (linfNorm k.1 : ℝ) * (2 * R) ^ n
          ≤ 2 * (c / (linfNorm k.1 : ℝ) ^ τ) / (linfNorm k.1 : ℝ) * (2 * R) ^ n := by
            gcongr
        _ = c * (2 * (2 * R) ^ n) * ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹ := by
            rw [hpow_add]
            field_simp [hinf_pos.ne', (Real.rpow_pos_of_pos hinf_pos τ).ne']
    calc volume {ω ∈ box (n + 1) R | ¬ IsDiophantine c τ ω}
        ≤ volume (⋃ k : {k : Fin (n + 1) → ℤ // k ≠ 0},
            resonantSlab R k.1 (c / (l1Norm k.1) ^ τ)) := measure_mono hsub
      _ ≤ ∑' k : {k : Fin (n + 1) → ℤ // k ≠ 0},
            volume (resonantSlab R k.1 (c / (l1Norm k.1) ^ τ)) := measure_iUnion_le _
      _ ≤ ∑' k : {k : Fin (n + 1) → ℤ // k ≠ 0},
            ENNReal.ofReal (2 * (c / (l1Norm k.1) ^ τ) / (linfNorm k.1 : ℝ) * (2 * R) ^ n) := by
          refine ENNReal.tsum_le_tsum fun k => ?_
          have hδ : 0 ≤ c / (l1Norm k.1) ^ τ :=
            div_nonneg hc (Real.rpow_nonneg (l1Norm_nonneg k.1) τ)
          simpa only [Nat.add_sub_cancel] using volume_resonantSlab_le hR hδ k.2
      _ ≤ ∑' k : {k : Fin (n + 1) → ℤ // k ≠ 0},
            ENNReal.ofReal (c * (2 * (2 * R) ^ n) * ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹) :=
          ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal (hbound k)
      _ = ENNReal.ofReal (∑' k : {k : Fin (n + 1) → ℤ // k ≠ 0},
            c * (2 * (2 * R) ^ n) * ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum_mul).symm
      _ = ENNReal.ofReal (c * (2 * (2 * R) ^ (n + 1 - 1) *
            ∑' k : {k : Fin (n + 1) → ℤ // k ≠ 0}, ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹)) := by
          rw [tsum_mul_left, Nat.add_sub_cancel, mul_assoc]

/-- On every cube `[-R, R]ˢ`, the non-Diophantine frequencies have Lebesgue measure zero. -/
lemma volume_box_sdiff_diophantineVectors {s : ℕ} {R τ : ℝ}
    (hR : 0 ≤ R) (hτ : (s : ℝ) - 1 < τ) :
    volume (box s R \ DiophantineVectors s τ) = 0 := by
  set K : ℝ := 2 * (2 * R) ^ (s - 1) *
    ∑' k : {k : Fin s → ℤ // k ≠ 0}, ((linfNorm k.1 : ℝ) ^ (τ + 1))⁻¹
  have hle : ∀ m : ℕ,
      volume (box s R \ DiophantineVectors s τ) ≤
        ENNReal.ofReal ((1 / ((m : ℝ) + 1)) * K) := by
    intro m
    have hsub : box s R \ DiophantineVectors s τ ⊆
        {ω ∈ box s R | ¬ IsDiophantine (1 / ((m : ℝ) + 1)) τ ω} := by
      intro ω ⟨hωbox, hnot⟩
      refine ⟨hωbox, fun hD => hnot ?_⟩
      exact mem_iUnion₂.mpr ⟨1 / ((m : ℝ) + 1), by positivity, hD⟩
    exact (measure_mono hsub).trans (volume_nonDiophantine_in_box_le hR hτ (by positivity))
  have htend : Tendsto (fun m : ℕ => ENNReal.ofReal ((1 / ((m : ℝ) + 1)) * K)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun m : ℕ => (1 / ((m : ℝ) + 1)) * K) atTop (𝓝 (0 * K)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.mul_const K
    rw [zero_mul] at h0
    simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal h0
  exact le_antisymm (ge_of_tendsto' htend hle) bot_le

/-- **Kolmogorov's Small-Divisor Lemma (1954).** For every dimension `s` and Diophantine exponent
`τ > s - 1`, the complement of the set of Diophantine frequency vectors in `ℝˢ` has Lebesgue
measure zero. -/
theorem volume_compl_diophantineVectors {s : ℕ} {τ : ℝ} (hτ : (s : ℝ) - 1 < τ) :
    volume (DiophantineVectors s τ)ᶜ = 0 := by
  have hcover : (DiophantineVectors s τ)ᶜ ⊆
      ⋃ N : ℕ, (box s (N : ℝ) \ DiophantineVectors s τ) := by
    intro ω hω
    let S : Finset ℝ := Finset.image (fun i : Fin s => |ω i|) Finset.univ ∪ {0}
    let M : ℝ := S.sup' (by simp [S]) id
    refine mem_iUnion.mpr ⟨Nat.ceil M, ?_, hω⟩
    intro i _
    have hi : |ω i| ≤ M := by
      refine Finset.le_sup' (f := id) ?_
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    exact abs_le.mp (hi.trans (Nat.le_ceil M))
  exact measure_mono_null hcover
    (measure_iUnion_null fun N => volume_box_sdiff_diophantineVectors (Nat.cast_nonneg N) hτ)

/-- **Almost-everywhere formulation of Kolmogorov's Small-Divisor Lemma.** For every `τ > s - 1`,
Lebesgue-almost every frequency vector `ω : Fin s → ℝ` satisfies Kolmogorov's `(c, τ)`-Diophantine
condition for some `c > 0`. -/
theorem ae_diophantine {s : ℕ} {τ : ℝ} (hτ : (s : ℝ) - 1 < τ) :
    ∀ᵐ ω : Fin s → ℝ ∂volume, ∃ c > (0 : ℝ), IsDiophantine c τ ω := by
  rw [ae_iff]
  have hset : {ω : Fin s → ℝ | ¬ ∃ c > (0 : ℝ), IsDiophantine c τ ω} =
      (DiophantineVectors s τ)ᶜ := by
    ext ω
    simp [DiophantineVectors]
  rw [hset]
  exact volume_compl_diophantineVectors hτ

/-! ### Non-resonance and the KAM homological equation on the `s`-torus -/

/-- **Non-resonance (rational independence).** Every `(c, τ)`-Diophantine frequency vector (`c > 0`)
has `⟨k, ω⟩ ≠ 0` for all nonzero integer vectors `k : Fin s → ℤ`. -/
theorem dot_ne_zero_of_isDiophantine {s : ℕ} {c τ : ℝ} {ω : Fin s → ℝ}
    (hc : 0 < c) (hω : IsDiophantine c τ ω) {k : Fin s → ℤ} (hk : k ≠ 0) :
    dot k ω ≠ 0 := by
  have hpos : 0 < c / (l1Norm k) ^ τ :=
    div_pos hc (Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hk) τ)
  exact abs_pos.mp (lt_of_lt_of_le hpos (hω k hk))

/-- Elementary strip-loss inequality: for `τ > 0`, `σ > 0`, and `x ≥ 0`,
`x^τ e^{-σ x} ≤ (τ / (e σ))^τ`. -/
lemma rpow_mul_exp_neg_le {τ σ x : ℝ} (hτ : 0 < τ) (hσ : 0 < σ) (hx : 0 ≤ x) :
    x ^ τ * Real.exp (-σ * x) ≤ (τ / (Real.exp 1 * σ)) ^ τ := by
  rcases eq_or_lt_of_le hx with rfl | hxpos
  · rw [Real.zero_rpow hτ.ne', zero_mul]
    positivity
  · have hy : 0 < σ * x / τ := by positivity
    have hlog := Real.log_le_sub_one_of_pos hy
    have hmul : τ * Real.log (σ * x / τ) ≤ σ * x - τ := by
      have := mul_le_mul_of_nonneg_left hlog hτ.le
      rwa [mul_sub, mul_div_cancel₀ _ hτ.ne', mul_one] at this
    have hexp_le : Real.log x * τ - σ * x ≤ Real.log (τ / (Real.exp 1 * σ)) * τ := by
      have h1 : Real.log (σ * x / τ) = Real.log σ + Real.log x - Real.log τ := by
        rw [Real.log_div (mul_pos hσ hxpos).ne' hτ.ne', Real.log_mul hσ.ne' hxpos.ne']
      have h2 : Real.log (τ / (Real.exp 1 * σ)) = Real.log τ - 1 - Real.log σ := by
        rw [Real.log_div hτ.ne' (mul_pos (Real.exp_pos 1) hσ).ne',
          Real.log_mul (Real.exp_pos 1).ne' hσ.ne', Real.log_exp]
        ring
      rw [h1] at hmul
      rw [h2]
      linarith
    have hexp := Real.exp_le_exp.mpr hexp_le
    rw [Real.exp_sub] at hexp
    have hlhs : x ^ τ * Real.exp (-σ * x) = Real.exp (Real.log x * τ) / Real.exp (σ * x) := by
      rw [Real.rpow_def_of_pos hxpos, neg_mul, Real.exp_neg, div_eq_mul_inv]
    have hrhs : (τ / (Real.exp 1 * σ)) ^ τ = Real.exp (Real.log (τ / (Real.exp 1 * σ)) * τ) := by
      rw [Real.rpow_def_of_pos (by positivity)]
    rw [hlhs, hrhs]
    exact hexp

/-- Fourier coefficients of the formal solution to Kolmogorov's linear homological equation
`D_ω u = f - f̂_0`: `û_0 = 0` and `û_k = f̂_k / (i ⟨k, ω⟩)` for `k ≠ 0`. -/
noncomputable def homologicalCoeff {s : ℕ} (ω : Fin s → ℝ) (fhat : (Fin s → ℤ) → ℂ)
    (k : Fin s → ℤ) : ℂ :=
  if k = 0 then 0 else fhat k / (Complex.I * (dot k ω : ℂ))

/-- **KAM analytic loss-of-strip small-divisor bound.** If `ω` is `(c, τ)`-Diophantine (`c, τ > 0`)
and `‖f̂_k‖ ≤ M e^{-ρ |k|₁}`, then for any strip loss `σ > 0`, the homological Fourier coefficients
satisfy `‖û_k‖ ≤ (M / c) (τ / (e σ))^τ e^{-(ρ - σ) |k|₁}`. -/
theorem norm_homologicalCoeff_le {s : ℕ} {c τ M ρ σ : ℝ} {ω : Fin s → ℝ}
    {fhat : (Fin s → ℤ) → ℂ}
    (hc : 0 < c) (hτ : 0 < τ) (hM : 0 ≤ M) (hσ : 0 < σ)
    (hω : IsDiophantine c τ ω)
    (hf : ∀ k : Fin s → ℤ, ‖fhat k‖ ≤ M * Real.exp (-ρ * l1Norm k))
    (k : Fin s → ℤ) :
    ‖homologicalCoeff ω fhat k‖ ≤
      (M / c) * (τ / (Real.exp 1 * σ)) ^ τ * Real.exp (-(ρ - σ) * l1Norm k) := by
  by_cases hk : k = 0
  · simp only [homologicalCoeff, hk, ↓reduceIte, norm_zero]
    positivity
  · simp only [homologicalCoeff, hk, ↓reduceIte, norm_div, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_eq_abs]
    have hdot_ge : c / (l1Norm k) ^ τ ≤ |dot k ω| := hω k hk
    have hpow_pos : 0 < (l1Norm k) ^ τ := Real.rpow_pos_of_pos (l1Norm_pos_of_ne_zero hk) τ
    have hdiv_pos : 0 < c / (l1Norm k) ^ τ := div_pos hc hpow_pos
    have h1 : ‖fhat k‖ / |dot k ω| ≤ M * Real.exp (-ρ * l1Norm k) / (c / (l1Norm k) ^ τ) :=
      div_le_div₀ (by positivity) (hf k) hdiv_pos hdot_ge
    have h2 : M * Real.exp (-ρ * l1Norm k) / (c / (l1Norm k) ^ τ) =
        (M / c) * ((l1Norm k) ^ τ * Real.exp (-σ * l1Norm k)) *
          Real.exp (-(ρ - σ) * l1Norm k) := by
      have hexp : Real.exp (-ρ * l1Norm k) =
          Real.exp (-σ * l1Norm k) * Real.exp (-(ρ - σ) * l1Norm k) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [hexp]
      field_simp [hc.ne', hpow_pos.ne']
    rw [h2] at h1
    refine h1.trans ?_
    have habs := rpow_mul_exp_neg_le hτ hσ (l1Norm_nonneg k)
    have hmul : (M / c) * ((l1Norm k) ^ τ * Real.exp (-σ * l1Norm k)) ≤
        (M / c) * (τ / (Real.exp 1 * σ)) ^ τ :=
      mul_le_mul_of_nonneg_left habs (by positivity)
    exact mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le

/-- Exponential decay weights `e^{-α |k|₁}` are summable over `ℤˢ` for every `α > 0`. -/
lemma summable_exp_neg_l1Norm {s : ℕ} {α : ℝ} (hα : 0 < α) :
    Summable fun k : Fin s → ℤ => Real.exp (-α * l1Norm k) := by
  induction s with
  | zero =>
    exact (hasSum_fintype _).summable
  | succ n ih =>
    have h1d : Summable fun m : ℤ => Real.exp (-α * |(m : ℝ)|) := by
      have hnat : Summable fun m : ℕ => Real.exp (-α * (m : ℝ)) := by
        have hgeom : Summable fun m : ℕ => (Real.exp (-α)) ^ m :=
          summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
        refine hgeom.congr fun m => ?_
        rw [← Real.exp_nat_mul]
        congr 1
        ring
      rw [summable_int_iff_summable_nat_and_neg]
      exact ⟨hnat.congr fun m => by simp, hnat.congr fun m => by simp⟩
    have hprod : Summable fun p : ℤ × (Fin n → ℤ) =>
        Real.exp (-α * |(p.1 : ℝ)|) * Real.exp (-α * l1Norm p.2) :=
      Summable.mul_of_nonneg h1d ih (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    let e : ℤ × (Fin n → ℤ) ≃ (Fin (n + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (n + 1) => ℤ)
    refine (e.summable_iff).mp ?_
    refine hprod.congr fun ⟨a, b⟩ => ?_
    rw [← Real.exp_add]
    congr 1
    have hl1 : l1Norm (e (a, b)) = |(a : ℝ)| + l1Norm b := by
      unfold l1Norm
      rw [Fin.sum_univ_succ]
      simp [e]
    rw [hl1]
    ring

/-- The Fourier series `∑_{k ∈ ℤˢ} û_k e^{i ⟨k, θ⟩}` evaluated at `θ : Fin s → ℝ`. -/
noncomputable def fourierSeries {s : ℕ} (uhat : (Fin s → ℤ) → ℂ) (θ : Fin s → ℝ) : ℂ :=
  ∑' k : Fin s → ℤ, uhat k * Complex.exp (Complex.I * (dot k θ : ℂ))

/-- Every Fourier series on `ℝˢ` is `2π`-periodic in each coordinate `θ_j`. -/
theorem fourierSeries_periodic {s : ℕ} (uhat : (Fin s → ℤ) → ℂ) (θ : Fin s → ℝ) (j : Fin s) :
    fourierSeries uhat (Function.update θ j (θ j + 2 * Real.pi)) = fourierSeries uhat θ := by
  unfold fourierSeries
  refine tsum_congr fun k => ?_
  congr 1
  have hdot : dot k (Function.update θ j (θ j + 2 * Real.pi)) =
      dot k θ + (k j : ℝ) * (2 * Real.pi) := by
    unfold dot
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hrest : ∑ i ∈ Finset.univ.erase j, (k i : ℝ) * Function.update θ j (θ j + 2 * Real.pi) i =
        ∑ i ∈ Finset.univ.erase j, (k i : ℝ) * θ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [Function.update_self, hrest]
    ring
  rw [hdot]
  push_cast
  rw [mul_add, Complex.exp_add]
  have hper : Complex.exp (Complex.I * ((k j : ℂ) * (2 * (Real.pi : ℂ)))) = 1 := by
    have heq : Complex.I * ((k j : ℂ) * (2 * (Real.pi : ℂ))) =
        (k j : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I (k j)
  rw [hper, mul_one]

/-- **Absolute convergence of the homological Fourier series.** Under Kolmogorov's Diophantine
condition and exponential Fourier decay `‖f̂_k‖ ≤ M e^{-ρ |k|₁}` (`ρ > 0`), the homological
Fourier series `∑_k û_k e^{i ⟨k, θ⟩}` converges absolutely at every `θ : Fin s → ℝ`. -/
theorem summable_homological_fourier {s : ℕ} {c τ M ρ : ℝ} {ω : Fin s → ℝ}
    {fhat : (Fin s → ℤ) → ℂ}
    (hc : 0 < c) (hτ : 0 < τ) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hω : IsDiophantine c τ ω)
    (hf : ∀ k : Fin s → ℤ, ‖fhat k‖ ≤ M * Real.exp (-ρ * l1Norm k))
    (θ : Fin s → ℝ) :
    Summable fun k : Fin s → ℤ =>
      ‖homologicalCoeff ω fhat k * Complex.exp (Complex.I * (dot k θ : ℂ))‖ := by
  have hσ : 0 < ρ / 2 := half_pos hρ
  have hdom : Summable fun k : Fin s → ℤ =>
      (M / c) * (τ / (Real.exp 1 * (ρ / 2))) ^ τ * Real.exp (-(ρ / 2) * l1Norm k) :=
    (summable_exp_neg_l1Norm hσ).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
  rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  simpa only [show ρ - ρ / 2 = ρ / 2 by ring] using
    norm_homologicalCoeff_le hc hτ hM hσ hω hf k

/-- **Solution of Kolmogorov's homological equation on the `s`-torus.** If `ω` is
`(c, τ)`-Diophantine (`c, τ > 0`) and `f(θ) = ∑_k f̂_k e^{i ⟨k, θ⟩}` has exponentially decaying
Fourier coefficients `‖f̂_k‖ ≤ M e^{-ρ |k|₁}` (`ρ > 0`), then the `2π`-periodic function
`u(θ) = fourierSeries (homologicalCoeff ω fhat) θ` satisfies the directional derivative equation
`(d/dt)|_{t=0} u(θ + t ω) = f(θ) - f̂_0` at every point `θ : Fin s → ℝ`. -/
theorem hasDerivAt_homological_solution {s : ℕ} {c τ M ρ : ℝ} {ω : Fin s → ℝ}
    {fhat : (Fin s → ℤ) → ℂ}
    (hc : 0 < c) (hτ : 0 < τ) (hM : 0 ≤ M) (hρ : 0 < ρ)
    (hω : IsDiophantine c τ ω)
    (hf : ∀ k : Fin s → ℤ, ‖fhat k‖ ≤ M * Real.exp (-ρ * l1Norm k))
    (θ : Fin s → ℝ) :
    HasDerivAt
      (fun t : ℝ => fourierSeries (homologicalCoeff ω fhat) (fun i => θ i + t * ω i))
      (fourierSeries fhat θ - fhat 0) 0 := by
  let g : (Fin s → ℤ) → ℝ → ℂ := fun k t =>
    homologicalCoeff ω fhat k * Complex.exp (Complex.I * (dot k (fun i => θ i + t * ω i) : ℂ))
  let g' : (Fin s → ℤ) → ℝ → ℂ := fun k t =>
    (if k = 0 then 0 else fhat k) * Complex.exp (Complex.I * (dot k (fun i => θ i + t * ω i) : ℂ))
  let u : (Fin s → ℤ) → ℝ := fun k => M * Real.exp (-ρ * l1Norm k)
  have hu : Summable u := (summable_exp_neg_l1Norm hρ).mul_left M
  have hdot_lin : ∀ k t, dot k (fun i => θ i + t * ω i) = dot k θ + t * dot k ω := by
    intro k t
    unfold dot
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hg : ∀ k t, HasDerivAt (g k) (g' k t) t := by
    intro k t
    by_cases hk : k = 0
    · simp only [g, g', homologicalCoeff, hk, ↓reduceIte, zero_mul]
      exact hasDerivAt_const t (0 : ℂ)
    · have hinner : HasDerivAt
          (fun z : ℝ => Complex.I * ((dot k θ : ℂ) + (z : ℂ) * (dot k ω : ℂ)))
          (Complex.I * (dot k ω : ℂ)) t := by
        have h1 : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) t := by
          simpa using (hasDerivAt_id t).ofReal_comp
        have h2 : HasDerivAt (fun z : ℝ => (dot k θ : ℂ) + (z : ℂ) * (dot k ω : ℂ))
            (dot k ω : ℂ) t := by
          simpa using (h1.mul_const (dot k ω : ℂ)).const_add (dot k θ : ℂ)
        exact h2.const_mul Complex.I
      have hexp : HasDerivAt
          (fun z : ℝ => Complex.exp (Complex.I * ((dot k θ : ℂ) + (z : ℂ) * (dot k ω : ℂ))))
          (Complex.exp (Complex.I * ((dot k θ : ℂ) + (t : ℂ) * (dot k ω : ℂ))) *
            (Complex.I * (dot k ω : ℂ))) t :=
        hinner.cexp
      have hmul := hexp.const_mul (homologicalCoeff ω fhat k)
      have hfun : (fun z : ℝ => homologicalCoeff ω fhat k *
          Complex.exp (Complex.I * ((dot k θ : ℂ) + (z : ℂ) * (dot k ω : ℂ)))) = g k := by
        ext z
        simp only [g, hdot_lin]
        push_cast
        rfl
      have hval : homologicalCoeff ω fhat k *
          (Complex.exp (Complex.I * ((dot k θ : ℂ) + (t : ℂ) * (dot k ω : ℂ))) *
            (Complex.I * (dot k ω : ℂ))) = g' k t := by
        have hdot_ne : (dot k ω : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (dot_ne_zero_of_isDiophantine hc hω hk)
        simp only [g', homologicalCoeff, hk, ↓reduceIte, hdot_lin]
        push_cast
        field_simp [Complex.I_ne_zero, hdot_ne]
      rwa [hfun, hval] at hmul
  have hg' : ∀ k t, ‖g' k t‖ ≤ u k := by
    intro k t
    by_cases hk : k = 0
    · simp only [g', hk, ↓reduceIte, zero_mul, norm_zero, u]
      positivity
    · simp only [g', hk, ↓reduceIte, norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, u]
      exact hf k
  have hg0 : Summable fun k => g k 0 := by
    refine Summable.of_norm ?_
    simpa [g] using summable_homological_fourier hc hτ hM hρ hω hf θ
  have hderiv := hasDerivAt_tsum hu hg hg' hg0 0
  have hsum_f : Summable fun k : Fin s → ℤ =>
      fhat k * Complex.exp (Complex.I * (dot k θ : ℂ)) := by
    refine Summable.of_norm_bounded hu fun k => ?_
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hf k
  have hval0 : ∑' k : Fin s → ℤ, g' k 0 = fourierSeries fhat θ - fhat 0 := by
    have hg'0 : ∀ k : Fin s → ℤ,
        g' k 0 = if k = 0 then 0 else fhat k * Complex.exp (Complex.I * (dot k θ : ℂ)) := by
      intro k
      by_cases hk : k = 0
      · simp [g', hk]
      · simp [g', hk]
    simp_rw [hg'0]
    have hsplit := hsum_f.tsum_eq_add_tsum_ite (0 : Fin s → ℤ)
    have hzero_term : fhat 0 * Complex.exp (Complex.I * (dot 0 θ : ℂ)) = fhat 0 := by
      simp [dot]
    rw [hzero_term] at hsplit
    unfold fourierSeries
    rw [hsplit, add_sub_cancel_left]
  simpa only [fourierSeries, g, hval0] using hderiv

end SovietLean.Kolmogorov1954KAM
