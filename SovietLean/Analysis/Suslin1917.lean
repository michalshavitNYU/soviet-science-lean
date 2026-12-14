module

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Suslin (1917), *Sur une définition des ensembles mesurables B sans nombres transfinis*

Entry: `entries/analysis/1917-suslin-ensembles-mesurables-b/`.

Suslin's four-page note in the *Comptes rendus* (t. 164, séance du 8 janvier 1917, pp. 88–91,
presented by J. Hadamard and signed "M. Souslin") introduces **ensembles (A)** — now called
*analytic* or *Suslin* sets — via **determining systems** (*systèmes déterminants*) of closed
intervals `S = {δ_{n₁ n₂ … nₖ}}`, indexed by finite nonempty tuples of positive integers. A point
`x` belongs to `S` if there exists an infinite sequence of positive integers `α₁, α₂, …` such that
`x ∈ δ_{α₁ … αₖ}` for every `k ≥ 1`.

The note states and outlines:
* **§1.** Definition of determining systems `S = {δ_{n₁ … nₖ}}` and *ensembles (A)*.
* **§2.** Closure properties (**Lemmes 1–3**: every interval is (A); countable unions and
  countable intersections of ensembles (A) are (A)) and **Théorème I**: *every Borel
  (B-measurable) set is an ensemble (A).*
* **§3.** **Théorème II**: *there exists a well-defined ensemble (A) in `(0, 1)` whose relative
  complement in `(0, 1)` is not an ensemble (A), and which is therefore not Borel*; and
  **Théorème III** (**Suslin's theorem**): *if `E` and its complement `Eᶜ` are both ensembles (A),
  then they are Borel.*
* **§4.** Geometric applications using the explicit ternary intervals
  `d_{n₁ … nₖ} = [∑_{i=1}^k 3^{-(n₁+…+nᵢ)}, 3^{-(n₁+…+nₖ)} + ∑_{i=1}^k 3^{-(n₁+…+nᵢ)}]`,
  rectangles `D_{n₁ … nₖ} = δ_{n₁ … nₖ} × d_{n₁ … nₖ}`, `Qₖ = ⋃ D_{n₁ … nₖ}`, and
  `Q = ⋂ Qₖ`: **Théorème IV** (*every ensemble (A) is the orthogonal projection of a planar
  B-measurable set of class ≤ 1*), **Théorème IV'** (*every linear Borel set is the orthogonal
  projection of a planar B-measurable set of class ≤ 1*), **Théorème V** (*there exists a planar
  B-measurable set of class 1 whose orthogonal projection on the x-axis is not Borel*, refuting
  Lebesgue's 1905 claim), and the **final unnumbered Théorème** (*in `n`-dimensional space, the
  projection of an ensemble (A) is an ensemble (A)*).

## Formal version

| Note | Lean | Status |
|---|---|---|
| §1: ensembles (A) = analytic sets in `ℝ` | `isSetA_iff_analyticSet` | proved |
| §2, Lemme 1: every interval `(a, b)` is (A) | `lemme1_Ioo`, `lemme1_Icc` | proved |
| §2, Lemme 2: countable union of ensembles (A) | `lemme2` | proved |
| §2, Lemme 3: countable intersection of (A) | `lemme3` | proved |
| §2, Théorème I: every Borel set is (A) | `theorem1` | proved |
| §3, Théorème II: non-Borel (A) in `(0, 1)` | `theorem2` | proved |
| §3, Théorème III: `E` and `Eᶜ` (A) ⇒ Borel | `theorem3` | proved |
| §2–§3: `E` Borel ↔ `E` and `Eᶜ` both (A) | `measurableSet_iff_isSetA_and_compl` | proved |
| §4: disjointness & nesting of `d_{n₁…nₖ}` | `ternaryInterval_disjoint` | proved |
| §4: `E = proj_x(Q)` & `IsGδ Q` (nested `S`) | `fst_image_planeSet`, `isGδ_planeSet` | proved |
| §4, Théorème IV: (A) = proj of planar `G_δ` | `theorem4` | proved |
| §4, Théorème IV': Borel = proj of `G_δ` | `theorem4_prime` | proved |
| §4, Théorème V: `G_δ` w/ non-Borel proj | `theorem5` | proved |
| §4, Final Théorème: proj of (A) in `ℝⁿ` | `theorem_projection` | proved |

How the formal statements match the note:

* **Determining systems.** A closed interval `δ_{n₁ … nₖ}` is represented by `ClosedInterval`
  (a pair `lo, hi : ℝ` with `toSet := Set.Icc lo hi`), allowing empty intervals (`hi < lo`) so
  that `∅` is an ensemble (A) and Lemme 1, Lemme 3, Théorème I, and the equivalence with
  `MeasureTheory.AnalyticSet` hold without nonemptiness side-conditions. Tuples of positive
  integers `(n₁, …, nₖ)` are indexed as `Fin (k + 1) → ℕ` via `n ↦ n + 1`.
* **Equivalence with Mathlib's `AnalyticSet`.** We prove directly that Suslin's `IsSetA E` is
  equivalent to Mathlib's `MeasureTheory.AnalyticSet E` (by Sébastien Gouëzel and Felix Weilacher
  in `Mathlib.MeasureTheory.Constructions.Polish.Basic`). Lemmes 2–3 and Théorèmes I and III then
  cite Mathlib's `AnalyticSet.iUnion`, `AnalyticSet.iInter`, `MeasurableSet.analyticSet`, and
  `AnalyticSet.measurableSet_of_compl`.
* **Théorème II.** Suslin announces the existence of an ensemble (A) in `(0, 1)` whose complement
  in `(0, 1)` is not (A) without giving the construction in this note. We construct one explicitly
  by diagonalizing a universal analytic set in Baire space `ℕ → ℕ` (obtained as the projection of
  a universal closed set in `(ℕ → ℕ) × (ℕ → ℕ)`) and pushing the diagonal into `(0, 1)` via
  Suslin's own continuous injective ternary map `ternaryMap` from §4.
* **§4 and "classe ≤ 1" / "classe 1".** Suslin states `D_{n₁…nₖnₖ₊₁} ⊆ D_{n₁…nₖ}` and
  `Q_{k+1} ⊆ Qₖ` as if `δ_{n₁…nₖnₖ₊₁} ⊆ δ_{n₁…nₖ}`; this holds after passing to the nested
  determining system `nest S` (`δ'_{n₁…nₖ} = ⋂_{j≤k} δ_{n₁…nⱼ}`), which determines the same set
  `E`. Moreover, `Prod.fst '' planeSet S = determinedSet S` holds even without nesting. When `S`
  is nested, `planeSet S` is both manifestly `F_{σδ}` and actually a `G_δ` set (`IsGδ`, Borel
  class ≤ 1). In Théorème V we also verify that `Q` is not `F_σ` (hence neither closed nor open),
  so it is strictly of Borel class 1.
* **Final unnumbered Théorème.** We generalize determining systems to `Fin (n + 1) → ℝ` using
  closed boxes (`ClosedBox`), prove `IsSetARn E ↔ AnalyticSet E`, and prove that any coordinate
  projection of an ensemble (A) is an ensemble (A).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology

namespace SovietLean.Suslin1917

/-! ### §1. Determining systems and ensembles (A) -/

/-- A closed interval `[lo, hi]` in `ℝ` (empty when `hi < lo`). -/
structure ClosedInterval where
  lo : ℝ
  hi : ℝ

/-- The underlying subset `[lo, hi]` of `ℝ`. -/
def ClosedInterval.toSet (I : ClosedInterval) : Set ℝ := Set.Icc I.lo I.hi

lemma ClosedInterval.isClosed (I : ClosedInterval) : IsClosed I.toSet := isClosed_Icc

/-- A Suslin determining system `S = {δ_{n₁ n₂ … nₖ}}` of closed intervals in `ℝ`, indexed by
nonempty finite tuples of natural numbers (corresponding to Suslin's positive integers via
`n ↦ n + 1`). -/
abbrev DeterminingSystem := ∀ k : ℕ, (Fin (k + 1) → ℕ) → ClosedInterval

/-- The finite prefix `(α 0, α 1, …, α k)` of an infinite sequence `α : ℕ → ℕ`. -/
def prefixFin (α : ℕ → ℕ) (k : ℕ) : Fin (k + 1) → ℕ := fun i => α i.val

/-- The set `E ⊆ ℝ` determined by a Suslin determining system `S`: the points `x ∈ ℝ` for which
there exists a sequence `α : ℕ → ℕ` such that `x ∈ δ_{α₀ … αₖ}` for every `k`. -/
def determinedSet (S : DeterminingSystem) : Set ℝ :=
  {x : ℝ | ∃ α : ℕ → ℕ, ∀ k : ℕ, x ∈ (S k (prefixFin α k)).toSet}

/-- Suslin's **ensemble (A)**: a subset of `ℝ` that admits a determining system of closed
intervals. -/
def IsSetA (E : Set ℝ) : Prop :=
  ∃ S : DeterminingSystem, determinedSet S = E

lemma continuous_prefixFin (k : ℕ) : Continuous (fun α : ℕ → ℕ => prefixFin α k) :=
  continuous_pi fun i => continuous_apply i.val

/-- Every ensemble (A) in `ℝ` is analytic in the sense of Mathlib. -/
theorem IsSetA.analyticSet {E : Set ℝ} (hE : IsSetA E) : AnalyticSet E := by
  rcases hE with ⟨S, rfl⟩
  let A : Set (ℝ × (ℕ → ℕ)) := ⋂ k : ℕ, {p | p.1 ∈ (S k (prefixFin p.2 k)).toSet}
  have hA_closed : IsClosed A := by
    refine isClosed_iInter fun k => ?_
    have hlo : Continuous (fun p : ℝ × (ℕ → ℕ) => (S k (prefixFin p.2 k)).lo) :=
      (continuous_of_discreteTopology (f := fun s : Fin (k + 1) → ℕ => (S k s).lo)).comp
        ((continuous_prefixFin k).comp continuous_snd)
    have hhi : Continuous (fun p : ℝ × (ℕ → ℕ) => (S k (prefixFin p.2 k)).hi) :=
      (continuous_of_discreteTopology (f := fun s : Fin (k + 1) → ℕ => (S k s).hi)).comp
        ((continuous_prefixFin k).comp continuous_snd)
    exact (isClosed_le hlo continuous_fst).inter (isClosed_le continuous_fst hhi)
  have hEq : determinedSet S = Prod.fst '' A := by
    ext x
    simp [determinedSet, A, mem_iInter]
  rw [hEq]
  exact hA_closed.analyticSet.image_of_continuous continuous_fst

/-- Every analytic set in `ℝ` is an ensemble (A) in Suslin's sense. -/
theorem isSetA_of_analyticSet {E : Set ℝ} (hE : AnalyticSet E) : IsSetA E := by
  rw [AnalyticSet] at hE
  rcases hE with rfl | ⟨f, hf, rfl⟩
  · refine ⟨fun _ _ => ⟨1, 0⟩, ?_⟩
    ext x
    simp only [determinedSet, ClosedInterval.toSet, mem_ofPred_eq, mem_Icc, mem_empty_iff_false,
      iff_false, not_exists, not_forall]
    intro α
    exact ⟨0, fun h => by linarith⟩
  · classical
    -- Encode a bound `m = s 0` in the first coordinate and the Baire-space prefix in the rest.
    let B : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set ℝ := fun k s =>
      (f '' {γ : ℕ → ℕ | ∀ i : Fin k, γ i.val = s i.succ}) ∩
        Icc (-(s 0 : ℝ)) (s 0 : ℝ)
    have hB_bddBelow : ∀ k s, BddBelow (B k s) := fun k s =>
      ⟨-(s 0 : ℝ), fun y hy => hy.2.1⟩
    have hB_bddAbove : ∀ k s, BddAbove (B k s) := fun k s =>
      ⟨(s 0 : ℝ), fun y hy => hy.2.2⟩
    let S : DeterminingSystem := fun k s =>
      if (B k s).Nonempty then ⟨sInf (B k s), sSup (B k s)⟩ else ⟨1, 0⟩
    refine ⟨S, Subset.antisymm ?_ ?_⟩
    · rintro x ⟨α, hα⟩
      let β : ℕ → ℕ := fun i => α (i + 1)
      have hx_eq : x = f β := by
        refine eq_of_forall_dist_le fun ε hε => ?_
        have hnhds : f ⁻¹' Metric.ball (f β) ε ∈ 𝓝 β :=
          hf.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f β) hε)
        rw [nhds_pi, Filter.mem_pi'] at hnhds
        rcases hnhds with ⟨I, t, ht, hsub⟩
        let k : ℕ := I.sup id + 1
        have hcyl : ∀ γ : ℕ → ℕ, (∀ i : Fin k, γ i.val = β i.val) → dist (f γ) (f β) < ε := by
          intro γ hγ
          apply hsub
          intro i hi
          have hik : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
          have hgi : γ i = β i := hγ ⟨i, hik⟩
          rw [hgi]
          exact mem_of_mem_nhds (ht i)
        have hxk := hα k
        have hne : (B k (prefixFin α k)).Nonempty := by
          by_contra hne
          simp only [S, hne, ↓reduceIte, ClosedInterval.toSet, mem_Icc] at hxk
          linarith
        simp only [S, hne, ↓reduceIte, ClosedInterval.toSet, mem_Icc] at hxk
        have hlow : f β - ε ≤ sInf (B k (prefixFin α k)) := by
          refine le_csInf hne ?_
          rintro y ⟨⟨γ, hγ, rfl⟩, -⟩
          have hd := hcyl γ fun i => by
            simpa [prefixFin, β] using hγ i
          rw [Real.dist_eq, abs_lt] at hd
          linarith
        have hhigh : sSup (B k (prefixFin α k)) ≤ f β + ε := by
          refine csSup_le hne ?_
          rintro y ⟨⟨γ, hγ, rfl⟩, -⟩
          have hd := hcyl γ fun i => by
            simpa [prefixFin, β] using hγ i
          rw [Real.dist_eq, abs_lt] at hd
          linarith
        rw [Real.dist_eq, abs_le]
        exact ⟨by linarith, by linarith⟩
      exact ⟨β, hx_eq.symm⟩
    · rintro x ⟨β, rfl⟩
      let m : ℕ := ⌈|f β|⌉₊
      let α : ℕ → ℕ := fun i => match i with | 0 => m | i + 1 => β i
      refine ⟨α, fun k => ?_⟩
      have hmem : f β ∈ B k (prefixFin α k) := by
        refine ⟨⟨β, fun i => rfl, rfl⟩, ?_⟩
        have hm : |f β| ≤ (m : ℝ) := Nat.le_ceil _
        rw [abs_le] at hm
        simpa [prefixFin, α] using hm
      have hne : (B k (prefixFin α k)).Nonempty := ⟨f β, hmem⟩
      simp only [S, hne, ↓reduceIte, ClosedInterval.toSet, mem_Icc]
      exact ⟨csInf_le (hB_bddBelow k _) hmem, le_csSup (hB_bddAbove k _) hmem⟩

/-- **Equivalence (§1):** Suslin's ensembles (A) in `ℝ` coincide exactly with Mathlib's
`MeasureTheory.AnalyticSet`. -/
theorem isSetA_iff_analyticSet {E : Set ℝ} : IsSetA E ↔ AnalyticSet E :=
  ⟨IsSetA.analyticSet, isSetA_of_analyticSet⟩

/-! ### §2. Lemmes 1–3 and Théorème I -/

/-- **Lemme 1 (open intervals):** Every open interval `(a, b)` is an ensemble (A). -/
theorem lemme1_Ioo (a b : ℝ) : IsSetA (Ioo a b) :=
  isSetA_iff_analyticSet.2 measurableSet_Ioo.analyticSet

/-- **Lemme 1 (closed intervals):** Every closed interval `[a, b]` is an ensemble (A). -/
theorem lemme1_Icc (a b : ℝ) : IsSetA (Icc a b) :=
  ⟨fun _ _ => ⟨a, b⟩, by
    ext x
    simp [determinedSet, ClosedInterval.toSet]⟩

/-- **Lemme 2:** The countable union of ensembles (A) is an ensemble (A). -/
theorem lemme2 {E : ℕ → Set ℝ} (hE : ∀ n, IsSetA (E n)) : IsSetA (⋃ n, E n) :=
  isSetA_iff_analyticSet.2 <| AnalyticSet.iUnion fun n => (hE n).analyticSet

/-- **Lemme 3:** The countable intersection of ensembles (A) is an ensemble (A). -/
theorem lemme3 {E : ℕ → Set ℝ} (hE : ∀ n, IsSetA (E n)) : IsSetA (⋂ n, E n) :=
  isSetA_iff_analyticSet.2 <| AnalyticSet.iInter fun n => (hE n).analyticSet

/-- **Théorème I:** Every Borel (*mesurable B*) subset of `ℝ` is an ensemble (A). -/
theorem theorem1 {E : Set ℝ} (hE : MeasurableSet E) : IsSetA E :=
  isSetA_iff_analyticSet.2 hE.analyticSet

/-! ### §3. Théorème III (Suslin's theorem) -/

/-- **Théorème III (Suslin's theorem):** If `E` and its complement `Eᶜ` are both ensembles (A),
then `E` is Borel (*mesurable B*). -/
theorem theorem3 {E : Set ℝ} (hE : IsSetA E) (hEc : IsSetA Eᶜ) : MeasurableSet E :=
  hE.analyticSet.measurableSet_of_compl hEc.analyticSet

/-- **Characterization of Borel sets (Théorèmes I and III combined):** A set `E ⊆ ℝ` is Borel
if and only if both `E` and `Eᶜ` are ensembles (A). -/
theorem measurableSet_iff_isSetA_and_compl {E : Set ℝ} :
    MeasurableSet E ↔ IsSetA E ∧ IsSetA Eᶜ :=
  ⟨fun h => ⟨theorem1 h, theorem1 h.compl⟩, fun ⟨h1, h2⟩ => theorem3 h1 h2⟩

/-! ### §4. Suslin's ternary intervals `d_{n₁ … nₖ}`, rectangles `D_{n₁ … nₖ}`, and `Q` -/

/-- The partial sum `n₁ + n₂ + ⋯ + nᵢ` of Suslin's positive integer indices (where `n j + 1`
represents Suslin's positive integer `n_{j+1} ≥ 1`). -/
def partialExp {k : ℕ} (n : Fin (k + 1) → ℕ) (i : Fin (k + 1)) : ℕ :=
  ∑ j ∈ Finset.Iic i, (n j + 1)

lemma partialExp_init {k : ℕ} (n : Fin (k + 2) → ℕ) (i : Fin (k + 1)) :
    partialExp n i.castSucc = partialExp (Fin.init n) i := by
  unfold partialExp
  refine (Finset.sum_bij (fun j _ => j.castSucc) ?_ ?_ ?_ ?_).symm
  · intro j hj
    exact Finset.mem_Iic.2 (Fin.castSucc_le_castSucc_iff.2 (Finset.mem_Iic.1 hj))
  · intro _ _ _ _ h
    exact Fin.castSucc_injective _ h
  · intro j hj
    have hjle : j.val ≤ i.val := Fin.le_def.1 (Finset.mem_Iic.1 hj)
    have hlt : j.val < k + 1 := Nat.lt_of_le_of_lt hjle i.isLt
    exact ⟨⟨j.val, hlt⟩, Finset.mem_Iic.2 (Fin.le_def.2 hjle), rfl⟩
  · intro j _
    rfl

lemma partialExp_last_succ {k : ℕ} (n : Fin (k + 2) → ℕ) :
    partialExp n (Fin.last (k + 1)) =
      partialExp (Fin.init n) (Fin.last k) + (n (Fin.last (k + 1)) + 1) := by
  have hIic : (Finset.Iic (Fin.last (k + 1)) : Finset (Fin (k + 2))) = Finset.univ := by
    ext j; simp [Fin.le_last]
  have hIic' : (Finset.Iic (Fin.last k) : Finset (Fin (k + 1))) = Finset.univ := by
    ext j; simp [Fin.le_last]
  unfold partialExp
  rw [hIic, hIic', Fin.sum_univ_castSucc]
  rfl

lemma partialExp_ge_succ {k : ℕ} (n : Fin (k + 1) → ℕ) (i : Fin (k + 1)) :
    i.val + 1 ≤ partialExp n i := by
  unfold partialExp
  calc i.val + 1 = (Finset.Iic i).card := by simp [Fin.card_Iic]
    _ = ∑ _j ∈ Finset.Iic i, 1 := by simp
    _ ≤ ∑ j ∈ Finset.Iic i, (n j + 1) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _

/-- The lower endpoint `∑_{i=1}^k 3^{-(n₁ + ⋯ + nᵢ)}` of Suslin's interval `d_{n₁ … nₖ}`. -/
noncomputable def ternaryLo {k : ℕ} (n : Fin (k + 1) → ℕ) : ℝ :=
  ∑ i : Fin (k + 1), (3 : ℝ)⁻¹ ^ partialExp n i

/-- The upper endpoint `3^{-(n₁ + ⋯ + nₖ)} + ∑_{i=1}^k 3^{-(n₁ + ⋯ + nᵢ)}` of `d_{n₁ … nₖ}`. -/
noncomputable def ternaryHi {k : ℕ} (n : Fin (k + 1) → ℕ) : ℝ :=
  (3 : ℝ)⁻¹ ^ partialExp n (Fin.last k) + ternaryLo n

/-- Suslin's closed ternary interval `d_{n₁ … nₖ}` on the `y`-axis (§4, p. 90). -/
noncomputable def ternaryInterval {k : ℕ} (n : Fin (k + 1) → ℕ) : Set ℝ :=
  Set.Icc (ternaryLo n) (ternaryHi n)

lemma ternaryLo_succ {k : ℕ} (n : Fin (k + 2) → ℕ) :
    ternaryLo n = ternaryLo (Fin.init n) + (3 : ℝ)⁻¹ ^ partialExp n (Fin.last (k + 1)) := by
  unfold ternaryLo
  rw [Fin.sum_univ_castSucc]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [partialExp_init]

lemma inv_three_pow_le_of_le {p q : ℕ} (h : p ≤ q) :
    ((3 : ℝ)⁻¹) ^ q ≤ ((3 : ℝ)⁻¹) ^ p :=
  pow_le_pow_of_le_one (by positivity) (by norm_num) h

lemma inv_three_pow_succ_le {p q : ℕ} (h : p + 1 ≤ q) :
    ((3 : ℝ)⁻¹) ^ q ≤ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ p := by
  calc ((3 : ℝ)⁻¹) ^ q ≤ ((3 : ℝ)⁻¹) ^ (p + 1) := inv_three_pow_le_of_le h
    _ = (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ p := by rw [pow_succ']

/-- Open enlargement `U_{n₁ … nₖ}` of `d_{n₁ … nₖ}` used to show `Q` is `G_δ`. -/
noncomputable def ternaryOpen {k : ℕ} (n : Fin (k + 1) → ℕ) : Set ℝ :=
  let p := partialExp n (Fin.last k)
  Set.Ioo (ternaryLo n - (1 / 6 : ℝ) * (3 : ℝ)⁻¹ ^ p)
          (ternaryHi n + (1 / 3 : ℝ) * (3 : ℝ)⁻¹ ^ p)

lemma isOpen_ternaryOpen {k : ℕ} (n : Fin (k + 1) → ℕ) : IsOpen (ternaryOpen n) := isOpen_Ioo

lemma ternaryInterval_subset_ternaryOpen {k : ℕ} (n : Fin (k + 1) → ℕ) :
    ternaryInterval n ⊆ ternaryOpen n := by
  intro y hy
  have hp : (0 : ℝ) < (3 : ℝ)⁻¹ ^ partialExp n (Fin.last k) := by positivity
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

lemma ternaryOpen_subset_ternaryInterval_init {k : ℕ} (n : Fin (k + 2) → ℕ) :
    ternaryOpen n ⊆ ternaryInterval (Fin.init n) := by
  intro y hy
  have hlo := ternaryLo_succ n
  have hexp := partialExp_last_succ n
  set p := partialExp (Fin.init n) (Fin.last k)
  set q := partialExp n (Fin.last (k + 1))
  have hpq : p + 1 ≤ q := by omega
  have hpow : ((3 : ℝ)⁻¹) ^ q ≤ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ p := inv_three_pow_succ_le hpq
  have hqpos : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ q := by positivity
  have hppos : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ p := by positivity
  simp only [ternaryOpen, ternaryHi, mem_Ioo] at hy
  simp only [ternaryInterval, ternaryHi, mem_Icc]
  constructor
  · linarith [hy.1]
  · linarith [hy.2]

/-- **Nesting of `d_{n₁ … nₖ}` (§4):** `d_{n₁ … nₖ nₖ₊₁} ⊆ d_{n₁ … nₖ}`. -/
theorem ternaryInterval_subset_init {k : ℕ} (n : Fin (k + 2) → ℕ) :
    ternaryInterval n ⊆ ternaryInterval (Fin.init n) :=
  (ternaryInterval_subset_ternaryOpen n).trans (ternaryOpen_subset_ternaryInterval_init n)

lemma ternaryOpen_subset_init {k : ℕ} (n : Fin (k + 2) → ℕ) :
    ternaryOpen n ⊆ ternaryOpen (Fin.init n) :=
  (ternaryOpen_subset_ternaryInterval_init n).trans (ternaryInterval_subset_ternaryOpen _)

lemma ternaryOpen_disjoint_of_last_lt {k : ℕ} {n m : Fin (k + 1) → ℕ}
    (hinit : ∀ i : Fin k, n i.castSucc = m i.castSucc)
    (hlt : n (Fin.last k) < m (Fin.last k)) :
    Disjoint (ternaryOpen n) (ternaryOpen m) := by
  rw [Set.disjoint_left]
  intro y hyn hym
  have hlo_n : ternaryLo n = (∑ i : Fin k, (3 : ℝ)⁻¹ ^ partialExp n i.castSucc) +
      (3 : ℝ)⁻¹ ^ partialExp n (Fin.last k) := by
    unfold ternaryLo; rw [Fin.sum_univ_castSucc]
  have hlo_m : ternaryLo m = (∑ i : Fin k, (3 : ℝ)⁻¹ ^ partialExp m i.castSucc) +
      (3 : ℝ)⁻¹ ^ partialExp m (Fin.last k) := by
    unfold ternaryLo; rw [Fin.sum_univ_castSucc]
  have hpe_eq : ∀ i : Fin k, partialExp n i.castSucc = partialExp m i.castSucc := by
    intro i
    unfold partialExp
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j.val < k := Nat.lt_of_le_of_lt (Fin.le_def.1 (Finset.mem_Iic.1 hj)) i.isLt
    have hjeq : (⟨j.val, hjlt⟩ : Fin k).castSucc = j := Fin.ext rfl
    rw [← hjeq, hinit ⟨j.val, hjlt⟩]
  have hA : ∑ i : Fin k, (3 : ℝ)⁻¹ ^ partialExp n i.castSucc =
      ∑ i : Fin k, (3 : ℝ)⁻¹ ^ partialExp m i.castSucc :=
    Finset.sum_congr rfl fun i _ => by rw [hpe_eq i]
  have hlast_lt : partialExp n (Fin.last k) + 1 ≤ partialExp m (Fin.last k) := by
    have hIic : (Finset.Iic (Fin.last k) : Finset (Fin (k + 1))) = Finset.univ := by
      ext j; simp [Fin.le_last]
    unfold partialExp
    rw [hIic, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum : ∑ i : Fin k, (n i.castSucc + 1) = ∑ i : Fin k, (m i.castSucc + 1) :=
      Finset.sum_congr rfl fun i _ => by rw [hinit i]
    omega
  set p := partialExp n (Fin.last k)
  set q := partialExp m (Fin.last k)
  have hpow : ((3 : ℝ)⁻¹) ^ q ≤ (3 : ℝ)⁻¹ * ((3 : ℝ)⁻¹) ^ p := inv_three_pow_succ_le hlast_lt
  have hppos : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ p := by positivity
  simp only [ternaryOpen, ternaryHi, mem_Ioo] at hyn hym
  linarith [hyn.1, hym.2]

lemma ternaryOpen_disjoint {k : ℕ} {n m : Fin (k + 1) → ℕ} (h : n ≠ m) :
    Disjoint (ternaryOpen n) (ternaryOpen m) := by
  induction k with
  | zero =>
    have hne : n 0 ≠ m 0 := fun heq => h (funext fun i => by fin_cases i; exact heq)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ternaryOpen_disjoint_of_last_lt (fun i => i.elim0) hlt
    · exact (ternaryOpen_disjoint_of_last_lt (fun i => i.elim0) hgt).symm
  | succ k ih =>
    by_cases hinit : Fin.init n = Fin.init m
    · have hne : n (Fin.last (k + 1)) ≠ m (Fin.last (k + 1)) := by
        intro heq
        apply h
        ext i
        refine Fin.lastCases ?_ ?_ i
        · exact heq
        · intro j
          exact congrFun hinit j
      have hinit' : ∀ i : Fin (k + 1), n i.castSucc = m i.castSucc := fun i => congrFun hinit i
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact ternaryOpen_disjoint_of_last_lt hinit' hlt
      · exact (ternaryOpen_disjoint_of_last_lt (fun i => (hinit' i).symm) hgt).symm
    · exact (ih hinit).mono (ternaryOpen_subset_init n) (ternaryOpen_subset_init m)

/-- **Pairwise disjointness of `d_{n₁ … nₖ}` (§4):** Distinct intervals of rank `k` are
disjoint. -/
theorem ternaryInterval_disjoint {k : ℕ} {n m : Fin (k + 1) → ℕ} (h : n ≠ m) :
    Disjoint (ternaryInterval n) (ternaryInterval m) :=
  (ternaryOpen_disjoint h).mono (ternaryInterval_subset_ternaryOpen n)
    (ternaryInterval_subset_ternaryOpen m)

/-- Suslin's ternary embedding of Baire space `ℕ → ℕ` into `(0, 1) ⊆ ℝ`:
`α ↦ ∑_{i=0}^∞ 3^{-(α₀+1 + ⋯ + αᵢ+1)}`. -/
noncomputable def ternaryMap (α : ℕ → ℕ) : ℝ :=
  ∑' i : ℕ, (3 : ℝ)⁻¹ ^ (∑ j ∈ Finset.range (i + 1), (α j + 1))

lemma ternaryMap_summable (α : ℕ → ℕ) :
    Summable (fun i : ℕ => (3 : ℝ)⁻¹ ^ (∑ j ∈ Finset.range (i + 1), (α j + 1))) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_)
    ((summable_geometric_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)).mul_left
      (3 : ℝ)⁻¹)
  rw [← pow_succ']
  refine inv_three_pow_le_of_le ?_
  calc i + 1 = ∑ _j ∈ Finset.range (i + 1), 1 := by simp
    _ ≤ ∑ j ∈ Finset.range (i + 1), (α j + 1) := Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _

lemma partialExp_prefixFin (α : ℕ → ℕ) (k : ℕ) (i : Fin (k + 1)) :
    partialExp (prefixFin α k) i = ∑ j ∈ Finset.range (i.val + 1), (α j + 1) := by
  unfold partialExp prefixFin
  refine Finset.sum_bij (fun j _ => j.val) ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.2 (Nat.lt_succ_of_le (Fin.le_def.1 (Finset.mem_Iic.1 hj)))
  · intro _ _ _ _ h
    exact Fin.ext h
  · intro j hj
    have hjle : j ≤ i.val := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hlt : j < k + 1 := Nat.lt_of_le_of_lt hjle i.isLt
    exact ⟨⟨j, hlt⟩, Finset.mem_Iic.2 (Fin.le_def.2 hjle), rfl⟩
  · intro j _
    rfl

/-- For every `α : ℕ → ℕ` and every rank `k`, `ternaryMap α ∈ d_{α₀ … αₖ}`. -/
theorem ternaryMap_mem_ternaryInterval (α : ℕ → ℕ) (k : ℕ) :
    ternaryMap α ∈ ternaryInterval (prefixFin α k) := by
  set f : ℕ → ℝ := fun i => (3 : ℝ)⁻¹ ^ (∑ j ∈ Finset.range (i + 1), (α j + 1))
  have hsum : Summable f := ternaryMap_summable α
  have hsplit : ternaryMap α =
      (∑ i ∈ Finset.range (k + 1), f i) + ∑' m : ℕ, f (m + (k + 1)) := by
    unfold ternaryMap
    exact (hsum.sum_add_tsum_nat_add (k + 1)).symm
  have hlo : ∑ i ∈ Finset.range (k + 1), f i = ternaryLo (prefixFin α k) := by
    unfold ternaryLo
    rw [← Fin.sum_univ_eq_sum_range f (k + 1)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [partialExp_prefixFin]
  set p := partialExp (prefixFin α k) (Fin.last k)
  have hp_eq : p = ∑ j ∈ Finset.range (k + 1), (α j + 1) := partialExp_prefixFin α k (Fin.last k)
  have htail_nonneg : 0 ≤ ∑' m : ℕ, f (m + (k + 1)) :=
    tsum_nonneg fun _ => by positivity
  have htail_le : ∑' m : ℕ, f (m + (k + 1)) ≤ (3 : ℝ)⁻¹ ^ p := by
    have hgeom : Summable (fun m : ℕ => (3 : ℝ)⁻¹ ^ p * ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ m)) :=
      ((summable_geometric_of_lt_one (by positivity) (by norm_num : (3 : ℝ)⁻¹ < 1)).mul_left
        (3 : ℝ)⁻¹).mul_left _
    have hle : ∀ m : ℕ, f (m + (k + 1)) ≤ (3 : ℝ)⁻¹ ^ p * ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ m) := by
      intro m
      have hexp : p + (m + 1) ≤ ∑ j ∈ Finset.range (m + (k + 1) + 1), (α j + 1) := by
        have h1 : m + (k + 1) + 1 = (k + 1) + (m + 1) := by omega
        rw [h1, Finset.sum_range_add, ← hp_eq]
        refine Nat.add_le_add_left ?_ p
        calc m + 1 = ∑ _j ∈ Finset.range (m + 1), 1 := by simp
          _ ≤ ∑ j ∈ Finset.range (m + 1), (α (k + 1 + j) + 1) :=
              Finset.sum_le_sum fun _ _ => Nat.le_add_left 1 _
      calc f (m + (k + 1)) ≤ (3 : ℝ)⁻¹ ^ (p + (m + 1)) := inv_three_pow_le_of_le hexp
        _ = (3 : ℝ)⁻¹ ^ p * ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ m) := by rw [pow_add, pow_succ']
    calc ∑' m : ℕ, f (m + (k + 1))
        ≤ ∑' m : ℕ, (3 : ℝ)⁻¹ ^ p * ((3 : ℝ)⁻¹ * (3 : ℝ)⁻¹ ^ m) :=
          (hsum.comp_injective (add_left_injective (k + 1))).tsum_le_tsum hle hgeom
      _ = (3 : ℝ)⁻¹ ^ p * ((3 : ℝ)⁻¹ * ∑' m : ℕ, (3 : ℝ)⁻¹ ^ m) := by
          rw [tsum_mul_left, tsum_mul_left]
      _ = (3 : ℝ)⁻¹ ^ p * ((3 : ℝ)⁻¹ * (1 - (3 : ℝ)⁻¹)⁻¹) := by
          rw [tsum_geometric_of_lt_one (by positivity) (by norm_num)]
      _ ≤ (3 : ℝ)⁻¹ ^ p := by
          have hppos : (0 : ℝ) < (3 : ℝ)⁻¹ ^ p := by positivity
          nlinarith
  simp only [ternaryInterval, ternaryHi, mem_Icc]
  rw [hsplit, hlo]
  exact ⟨by linarith, by linarith⟩

lemma ternaryMap_injective : Function.Injective ternaryMap := by
  intro α β h
  by_contra hne
  have hex : ∃ k, α k ≠ β k := by
    by_contra hall
    push Not at hall
    exact hne (funext hall)
  rcases hex with ⟨k, hk⟩
  have hpre : prefixFin α k ≠ prefixFin β k := fun heq =>
    hk (congrFun heq (Fin.last k))
  have hdisj := ternaryInterval_disjoint hpre
  exact Set.disjoint_left.1 hdisj (ternaryMap_mem_ternaryInterval α k)
    (h ▸ ternaryMap_mem_ternaryInterval β k)

lemma ternaryMap_mem_Ioo (α : ℕ → ℕ) : ternaryMap α ∈ Set.Ioo (0 : ℝ) 1 := by
  have h0 := ternaryMap_mem_ternaryInterval α 0
  simp only [ternaryInterval, ternaryLo, ternaryHi, partialExp, prefixFin, mem_Icc] at h0
  have hp : 1 ≤ α 0 + 1 := Nat.le_add_left 1 _
  have hpow_le : ((3 : ℝ)⁻¹) ^ (α 0 + 1) ≤ (3 : ℝ)⁻¹ := by
    simpa using inv_three_pow_le_of_le hp
  have hpow_pos : (0 : ℝ) < ((3 : ℝ)⁻¹) ^ (α 0 + 1) := by positivity
  have hlo_eq : (∑ i : Fin 1, (3 : ℝ)⁻¹ ^ ∑ j ∈ Finset.Iic i, (α j.val + 1)) =
      (3 : ℝ)⁻¹ ^ (α 0 + 1) := by
    simp
  have hlast_eq : (∑ j ∈ Finset.Iic (Fin.last 0), (α j.val + 1)) = α 0 + 1 := by
    simp
  rw [hlo_eq, hlast_eq] at h0
  exact ⟨by linarith [h0.1], by linarith [h0.2]⟩

lemma ternaryMap_continuous : Continuous ternaryMap := by
  rw [continuous_iff_continuousAt]
  intro α
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨k, hk⟩ : ∃ k : ℕ, ((3 : ℝ)⁻¹) ^ (k + 1) < ε := by
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (3 : ℝ)⁻¹ < 1)
    exact ⟨k, (inv_three_pow_le_of_le (Nat.le_succ k)).trans_lt hk⟩
  let U : Set (ℕ → ℕ) := (fun β : ℕ → ℕ => prefixFin β k) ⁻¹' {prefixFin α k}
  have hU_open : IsOpen U := (isOpen_discrete _).preimage (continuous_prefixFin k)
  have hU_mem : U ∈ 𝓝 α := hU_open.mem_nhds rfl
  refine Filter.mem_of_superset hU_mem fun β hβ => ?_
  have hβ' : prefixFin β k = prefixFin α k := hβ
  have hα_mem := ternaryMap_mem_ternaryInterval α k
  have hβ_mem : ternaryMap β ∈ ternaryInterval (prefixFin α k) :=
    hβ' ▸ ternaryMap_mem_ternaryInterval β k
  simp only [ternaryInterval, ternaryHi, mem_Icc] at hα_mem hβ_mem
  have hpe : k + 1 ≤ partialExp (prefixFin α k) (Fin.last k) :=
    partialExp_ge_succ (prefixFin α k) (Fin.last k)
  have hlen : ((3 : ℝ)⁻¹) ^ partialExp (prefixFin α k) (Fin.last k) < ε :=
    (inv_three_pow_le_of_le hpe).trans_lt hk
  change dist (ternaryMap β) (ternaryMap α) < ε
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith [hα_mem.1, hα_mem.2, hβ_mem.1, hβ_mem.2],
         by linarith [hα_mem.1, hα_mem.2, hβ_mem.1, hβ_mem.2]⟩

/-! ### §3. Théorème II (non-Borel ensemble (A) in `(0, 1)`) -/

section NonBorelAnalytic

/-- Basic clopen cylinder pairs in `(ℕ → ℕ) × (ℕ → ℕ)`. -/
private abbrev BasicCylPair := Σ k : ℕ, (Fin k → ℕ) × (Fin k → ℕ)

private def cylPair (b : BasicCylPair) : Set ((ℕ → ℕ) × (ℕ → ℕ)) :=
  {p | (∀ i : Fin b.1, p.1 i.val = b.2.1 i) ∧ (∀ i : Fin b.1, p.2 i.val = b.2.2 i)}

private lemma isOpen_cylPair (b : BasicCylPair) : IsOpen (cylPair b) := by
  have h1 : IsOpen {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ i : Fin b.1, p.1 i.val = b.2.1 i} := by
    have : {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ i : Fin b.1, p.1 i.val = b.2.1 i} =
        ⋂ i : Fin b.1, (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 i.val) ⁻¹' {b.2.1 i} := by
      ext p; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_discrete {b.2.1 i}).preimage ((continuous_apply i.val).comp continuous_fst)
  have h2 : IsOpen {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ i : Fin b.1, p.2 i.val = b.2.2 i} := by
    have : {p : (ℕ → ℕ) × (ℕ → ℕ) | ∀ i : Fin b.1, p.2 i.val = b.2.2 i} =
        ⋂ i : Fin b.1, (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.2 i.val) ⁻¹' {b.2.2 i} := by
      ext p; simp
    rw [this]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_discrete {b.2.2 i}).preimage ((continuous_apply i.val).comp continuous_snd)
  exact h1.inter h2

private lemma exists_cylPair_subset {O : Set ((ℕ → ℕ) × (ℕ → ℕ))} (hO : IsOpen O)
    {p : (ℕ → ℕ) × (ℕ → ℕ)} (hp : p ∈ O) :
    ∃ b : BasicCylPair, p ∈ cylPair b ∧ cylPair b ⊆ O := by
  rw [isOpen_prod_iff] at hO
  rcases hO p.1 p.2 hp with ⟨u, v, hu, hv, hpu, hpv, huv⟩
  have hu' : u ∈ 𝓝 p.1 := hu.mem_nhds hpu
  have hv' : v ∈ 𝓝 p.2 := hv.mem_nhds hpv
  rw [nhds_pi, Filter.mem_pi'] at hu' hv'
  rcases hu' with ⟨I, t₁, ht₁, hsub₁⟩
  rcases hv' with ⟨J, t₂, ht₂, hsub₂⟩
  let k : ℕ := max (I.sup id) (J.sup id) + 1
  refine ⟨⟨k, (fun i => p.1 i.val, fun i => p.2 i.val)⟩, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  rintro ⟨q₁, q₂⟩ ⟨hq₁, hq₂⟩
  refine huv ⟨hsub₁ ?_, hsub₂ ?_⟩
  · intro i hi
    have hik : i < k := Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_left _ _))
    rw [hq₁ ⟨i, hik⟩]
    exact mem_of_mem_nhds (ht₁ i)
  · intro i hi
    have hik : i < k := Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans (le_max_right _ _))
    rw [hq₂ ⟨i, hik⟩]
    exact mem_of_mem_nhds (ht₂ i)

/-- Every analytic subset of Baire space `ℕ → ℕ` is the projection of a closed subset of
`(ℕ → ℕ) × (ℕ → ℕ)`. -/
private lemma exists_isClosed_fst_image_of_analyticSet {A : Set (ℕ → ℕ)} (hA : AnalyticSet A) :
    ∃ F : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed F ∧ Prod.fst '' F = A := by
  rw [AnalyticSet] at hA
  rcases hA with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, image_empty _⟩
  · refine ⟨{p | p.1 = f p.2}, isClosed_eq continuous_fst (hf.comp continuous_snd), ?_⟩
    ext x
    simp [eq_comm]

/-- Existence of an analytic set `D ⊆ ℕ → ℕ` whose complement `Dᶜ` is not analytic, obtained by
diagonalizing a universal analytic set in `(ℕ → ℕ) × (ℕ → ℕ)`. -/
private theorem exists_analyticSet_compl_not_analyticSet :
    ∃ D : Set (ℕ → ℕ), AnalyticSet D ∧ ¬ AnalyticSet Dᶜ := by
  have : Nonempty BasicCylPair := ⟨⟨0, (Fin.elim0, Fin.elim0)⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat BasicCylPair
  -- Universal open set `V` in `(ℕ → ℕ) × ((ℕ → ℕ) × (ℕ → ℕ))`
  let V : Set ((ℕ → ℕ) × ((ℕ → ℕ) × (ℕ → ℕ))) :=
    ⋃ n : ℕ, ((fun α : ℕ → ℕ => α n) ⁻¹' {m : ℕ | m ≠ 0}) ×ˢ cylPair (e n)
  have hV_open : IsOpen V := isOpen_iUnion fun n =>
    ((isOpen_discrete {m : ℕ | m ≠ 0}).preimage (continuous_apply n)).prod (isOpen_cylPair (e n))
  -- Universal closed set `W = Vᶜ`
  let W : Set ((ℕ → ℕ) × ((ℕ → ℕ) × (ℕ → ℕ))) := Vᶜ
  have hW_closed : IsClosed W := hV_open.isClosed_compl
  -- Universal analytic set `U ⊆ (ℕ → ℕ) × (ℕ → ℕ)`
  let proj : (ℕ → ℕ) × ((ℕ → ℕ) × (ℕ → ℕ)) → (ℕ → ℕ) × (ℕ → ℕ) := fun x => (x.1, x.2.1)
  let U : Set ((ℕ → ℕ) × (ℕ → ℕ)) := proj '' W
  have hU_analytic : AnalyticSet U :=
    hW_closed.analyticSet.image_of_continuous
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  -- Universality of `U` for all analytic sets in `ℕ → ℕ`
  have hU_univ : ∀ A : Set (ℕ → ℕ), AnalyticSet A → ∃ α₀ : ℕ → ℕ, ∀ β, β ∈ A ↔ (α₀, β) ∈ U := by
    intro A hA
    obtain ⟨F, hF_closed, rfl⟩ := exists_isClosed_fst_image_of_analyticSet hA
    classical
    let α₀ : ℕ → ℕ := fun n => if cylPair (e n) ⊆ Fᶜ then 1 else 0
    have hW_sec : ∀ p : (ℕ → ℕ) × (ℕ → ℕ), p ∈ F ↔ (α₀, p) ∈ W := by
      intro p
      rw [← not_iff_not]
      simp only [W, mem_compl_iff, not_not]
      constructor
      · intro hp
        obtain ⟨b, hpb, hbsub⟩ := exists_cylPair_subset hF_closed.isOpen_compl hp
        obtain ⟨n, rfl⟩ := he b
        refine mem_iUnion.2 ⟨n, ?_, hpb⟩
        simp [α₀, hbsub]
      · intro hp
        rcases mem_iUnion.1 hp with ⟨n, hαn, hpn⟩
        have hsub : cylPair (e n) ⊆ Fᶜ := by
          by_contra hnot
          simp [α₀, hnot] at hαn
        exact hsub hpn
    refine ⟨α₀, fun β => ?_⟩
    constructor
    · rintro ⟨⟨β', γ⟩, hF, rfl⟩
      exact ⟨(α₀, (β', γ)), (hW_sec (β', γ)).1 hF, rfl⟩
    · rintro ⟨⟨α₁, ⟨β₁, γ⟩⟩, hW, hproj⟩
      have h1 : α₁ = α₀ := congrArg Prod.fst hproj
      have h2 : β₁ = β := congrArg Prod.snd hproj
      subst h1; subst h2
      exact ⟨(β₁, γ), (hW_sec (β₁, γ)).2 hW, rfl⟩
  -- Diagonal set `D = {α | (α, α) ∈ U}`
  let D : Set (ℕ → ℕ) := (fun α : ℕ → ℕ => (α, α)) ⁻¹' U
  refine ⟨D, hU_analytic.preimage (continuous_id.prodMk continuous_id), ?_⟩
  intro hDc
  obtain ⟨α₀, hα₀⟩ := hU_univ Dᶜ hDc
  have h := hα₀ α₀
  exact iff_not_self h.symm

end NonBorelAnalytic

/-- **Théorème II (§3, p. 90):** There exists an ensemble (A) `E ⊆ (0, 1)` whose relative
complement `(0, 1) \ E` is not an ensemble (A), and which is therefore not Borel (*mesurable B*).
-/
theorem theorem2 :
    ∃ E : Set ℝ, E ⊆ Ioo (0 : ℝ) 1 ∧ IsSetA E ∧ ¬ IsSetA (Ioo (0 : ℝ) 1 \ E) ∧
      ¬ MeasurableSet E := by
  obtain ⟨D, hD, hDc⟩ := exists_analyticSet_compl_not_analyticSet
  let E : Set ℝ := ternaryMap '' D
  have hE_sub : E ⊆ Ioo (0 : ℝ) 1 := by
    rintro x ⟨α, -, rfl⟩
    exact ternaryMap_mem_Ioo α
  have hE_A : IsSetA E :=
    isSetA_iff_analyticSet.2 (hD.image_of_continuous ternaryMap_continuous)
  have hEc_notA : ¬ IsSetA (Ioo (0 : ℝ) 1 \ E) := by
    intro h
    have hpre : AnalyticSet (ternaryMap ⁻¹' (Ioo (0 : ℝ) 1 \ E)) :=
      h.analyticSet.preimage ternaryMap_continuous
    have heq : ternaryMap ⁻¹' (Ioo (0 : ℝ) 1 \ E) = Dᶜ := by
      ext α
      simp only [mem_preimage, Set.mem_sdiff, ternaryMap_mem_Ioo, true_and, mem_compl_iff, E]
      exact not_congr ternaryMap_injective.mem_set_image
    rw [heq] at hpre
    exact hDc hpre
  have hE_notBorel : ¬ MeasurableSet E := by
    intro hB
    exact hEc_notA (theorem1 (measurableSet_Ioo.diff hB))
  exact ⟨E, hE_sub, hE_A, hEc_notA, hE_notBorel⟩

/-! ### §4. Rectangles `D_{n₁ … nₖ}`, sets `Qₖ` and `Q`, Théorèmes IV, IV', and V -/

/-- Suslin's closed rectangle `D_{n₁ … nₖ} = δ_{n₁ … nₖ} × d_{n₁ … nₖ}` of rank `k` (§4, p. 90). -/
noncomputable def rect (S : DeterminingSystem) (k : ℕ) (n : Fin (k + 1) → ℕ) : Set (ℝ × ℝ) :=
  (S k n).toSet ×ˢ ternaryInterval n

/-- Suslin's `Qₖ`: the union of all rectangles of rank `k`. -/
noncomputable def rankUnion (S : DeterminingSystem) (k : ℕ) : Set (ℝ × ℝ) :=
  ⋃ n : Fin (k + 1) → ℕ, rect S k n

/-- Suslin's `Q = Q₁ ∩ Q₂ ∩ ⋯ = ⋂ k, Qₖ` in the plane `ℝ × ℝ`. -/
noncomputable def planeSet (S : DeterminingSystem) : Set (ℝ × ℝ) :=
  ⋂ k : ℕ, rankUnion S k

/-- A determining system `S` is **nested** if `δ_{n₁ … nₖ nₖ₊₁} ⊆ δ_{n₁ … nₖ}` for all `k` and
all tuples `n`. (Suslin tacitly assumes this in §4; Luzin's companion note p. 91 lists it as
condition `2°` of a regular system.) -/
def IsNested (S : DeterminingSystem) : Prop :=
  ∀ (k : ℕ) (n : Fin (k + 2) → ℕ), (S (k + 1) n).toSet ⊆ (S k (Fin.init n)).toSet

/-- Replace a determining system `S` by the nested system `δ'_{n₁ … nₖ} = ⋂_{j ≤ k} δ_{n₁ … nⱼ}`,
formed inductively by taking interval intersections. -/
def nest (S : DeterminingSystem) : DeterminingSystem
  | 0, n => S 0 n
  | k + 1, n =>
      let prev := nest S k (Fin.init n)
      let cur := S (k + 1) n
      ⟨max prev.lo cur.lo, min prev.hi cur.hi⟩

lemma nest_toSet_succ (S : DeterminingSystem) (k : ℕ) (n : Fin (k + 2) → ℕ) :
    (nest S (k + 1) n).toSet = (nest S k (Fin.init n)).toSet ∩ (S (k + 1) n).toSet := by
  simp only [nest, ClosedInterval.toSet, Set.Icc_inter_Icc]

lemma nest_isNested (S : DeterminingSystem) : IsNested (nest S) := by
  intro k n
  rw [nest_toSet_succ]
  exact inter_subset_left

lemma nest_toSet_eq_iInter (S : DeterminingSystem) (α : ℕ → ℕ) (k : ℕ) :
    (nest S k (prefixFin α k)).toSet = ⋂ j : Fin (k + 1), (S j.val (prefixFin α j.val)).toSet := by
  induction k with
  | zero =>
    ext x
    simp [nest, Fin.forall_fin_one]
  | succ k ih =>
    have hinit : Fin.init (prefixFin α (k + 1)) = prefixFin α k := by
      ext i; rfl
    rw [nest_toSet_succ, hinit, ih]
    ext x
    simp only [mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨h1, h2⟩ j
      refine Fin.lastCases ?_ ?_ j
      · exact h2
      · intro i; exact h1 i
    · intro h
      exact ⟨fun i => h i.castSucc, h (Fin.last (k + 1))⟩

/-- Passing to `nest S` preserves the determined set `E`. -/
theorem determinedSet_nest (S : DeterminingSystem) : determinedSet (nest S) = determinedSet S := by
  ext x
  simp only [determinedSet, mem_ofPred_eq]
  refine exists_congr fun α => ?_
  constructor
  · intro h k
    have hk := h k
    rw [nest_toSet_eq_iInter] at hk
    exact mem_iInter.1 hk (Fin.last k)
  · intro h k
    rw [nest_toSet_eq_iInter]
    exact mem_iInter.2 fun j => h j.val

/-- **§4, p. 90:** Distinct rectangles of rank `k` are pairwise disjoint. -/
theorem rect_disjoint (S : DeterminingSystem) (k : ℕ) {n m : Fin (k + 1) → ℕ} (h : n ≠ m) :
    Disjoint (rect S k n) (rect S k m) := by
  rw [Set.disjoint_left]
  rintro ⟨x, y⟩ h1 h2
  exact Set.disjoint_left.1 (ternaryInterval_disjoint h) h1.2 h2.2

/-- **§4, p. 90:** For a nested determining system, `D_{n₁ … nₖ nₖ₊₁} ⊆ D_{n₁ … nₖ}`. -/
theorem rect_subset_init {S : DeterminingSystem} (hS : IsNested S) (k : ℕ)
    (n : Fin (k + 2) → ℕ) :
    rect S (k + 1) n ⊆ rect S k (Fin.init n) :=
  Set.prod_mono (hS k n) (ternaryInterval_subset_init n)

/-- **§4, p. 90:** For a nested determining system, `Q₁ ⊇ Q₂ ⊇ ⋯ ⊇ Qₖ ⊇ ⋯`. -/
theorem rankUnion_antitone {S : DeterminingSystem} (hS : IsNested S) :
    Antitone (rankUnion S) :=
  antitone_nat_of_succ_le fun k => iUnion_subset fun n =>
    (rect_subset_init hS k n).trans (subset_iUnion _ (Fin.init n))

/-- **§4, p. 90–91:** For every determining system `S`, the orthogonal projection of `Q` onto the
`x`-axis is `E = determinedSet S`. -/
theorem fst_image_planeSet (S : DeterminingSystem) :
    Prod.fst '' planeSet S = determinedSet S := by
  ext x
  constructor
  · rintro ⟨⟨x', y⟩, hQ, rfl⟩
    have hchoose : ∀ k : ℕ, ∃ n : Fin (k + 1) → ℕ, (x', y) ∈ rect S k n := fun k =>
      mem_iUnion.1 (mem_iInter.1 hQ k)
    choose n hn using hchoose
    have hcoh : ∀ k : ℕ, Fin.init (n (k + 1)) = n k := by
      intro k
      by_contra hne
      have hy1 : y ∈ ternaryInterval (Fin.init (n (k + 1))) :=
        ternaryInterval_subset_init (n (k + 1)) (hn (k + 1)).2
      have hy2 : y ∈ ternaryInterval (n k) := (hn k).2
      exact Set.disjoint_left.1 (ternaryInterval_disjoint hne) hy1 hy2
    let α : ℕ → ℕ := fun k => n k (Fin.last k)
    have hn_eq : ∀ k : ℕ, n k = prefixFin α k := by
      intro k
      induction k with
      | zero =>
        ext i; fin_cases i; rfl
      | succ k ih =>
        ext i
        refine Fin.lastCases ?_ ?_ i
        · rfl
        · intro j
          have := congrFun (hcoh k) j
          simpa [Fin.init, prefixFin, ih] using this
    refine ⟨α, fun k => ?_⟩
    simpa [hn_eq k] using (hn k).1
  · rintro ⟨α, hα⟩
    refine ⟨(x, ternaryMap α), ?_, rfl⟩
    refine mem_iInter.2 fun k => mem_iUnion.2 ⟨prefixFin α k, ?_⟩
    exact ⟨hα k, ternaryMap_mem_ternaryInterval α k⟩

/-- `Q` is manifestly a countable intersection of countable unions of closed rectangles (`F_{σδ}`),
hence Borel (`MeasurableSet`). -/
theorem measurableSet_planeSet (S : DeterminingSystem) : MeasurableSet (planeSet S) :=
  MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
    ((S k n).isClosed.prod isClosed_Icc).measurableSet

/-- Open enlargement of a closed interval `I` by `1 / (k + 1)` (or `∅` if `I` is empty). -/
private noncomputable def openEnlarge (I : ClosedInterval) (k : ℕ) : Set ℝ :=
  if I.lo ≤ I.hi then Set.Ioo (I.lo - 1 / (k + 1 : ℝ)) (I.hi + 1 / (k + 1 : ℝ)) else ∅

private lemma isOpen_openEnlarge (I : ClosedInterval) (k : ℕ) : IsOpen (openEnlarge I k) := by
  unfold openEnlarge
  split_ifs
  · exact isOpen_Ioo
  · exact isOpen_empty

private lemma toSet_subset_openEnlarge (I : ClosedInterval) (k : ℕ) :
    I.toSet ⊆ openEnlarge I k := by
  intro x hx
  have hle : I.lo ≤ I.hi := hx.1.trans hx.2
  have hpos : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
  simp only [openEnlarge, hle, ↓reduceIte, mem_Ioo]
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- **§4, p. 90 ("mesurable B de classe ≤ 1"):** When the determining system `S` is nested,
Suslin's planar set `Q = planeSet S` is a `G_δ` set (Borel class ≤ 1). -/
theorem isGδ_planeSet {S : DeterminingSystem} (hS : IsNested S) : IsGδ (planeSet S) := by
  let V : ℕ → Set (ℝ × ℝ) := fun k =>
    ⋃ n : Fin (k + 1) → ℕ, openEnlarge (S k n) k ×ˢ ternaryOpen n
  have hV_open : ∀ k, IsOpen (V k) := fun k =>
    isOpen_iUnion fun n => (isOpen_openEnlarge (S k n) k).prod (isOpen_ternaryOpen n)
  suffices planeSet S = ⋂ k : ℕ, V k by
    rw [this]
    exact IsGδ.iInter_of_isOpen hV_open
  apply Subset.antisymm
  · intro p hp
    refine mem_iInter.2 fun k => ?_
    rcases mem_iUnion.1 (mem_iInter.1 hp k) with ⟨n, hx, hy⟩
    exact mem_iUnion.2 ⟨n, toSet_subset_openEnlarge _ _ hx,
      ternaryInterval_subset_ternaryOpen _ hy⟩
  · rintro ⟨x, y⟩ hp
    have hchoose : ∀ k : ℕ, ∃ n : Fin (k + 1) → ℕ,
        x ∈ openEnlarge (S k n) k ∧ y ∈ ternaryOpen n := fun k =>
      mem_iUnion.1 (mem_iInter.1 hp k)
    choose n hxn hyn using hchoose
    have hcoh : ∀ k : ℕ, Fin.init (n (k + 1)) = n k := by
      intro k
      by_contra hne
      have hy1 : y ∈ ternaryOpen (Fin.init (n (k + 1))) :=
        ternaryOpen_subset_init (n (k + 1)) (hyn (k + 1))
      exact Set.disjoint_left.1 (ternaryOpen_disjoint hne) hy1 (hyn k)
    have hy_int : ∀ k : ℕ, y ∈ ternaryInterval (n k) := fun k =>
      hcoh k ▸ ternaryOpen_subset_ternaryInterval_init (n (k + 1)) (hyn (k + 1))
    have hsub_chain : ∀ k d : ℕ, (S (k + d) (n (k + d))).toSet ⊆ (S k (n k)).toSet := by
      intro k d
      induction d with
      | zero => exact Subset.rfl
      | succ d ih =>
        have hstep : (S (k + d + 1) (n (k + d + 1))).toSet ⊆ (S (k + d) (n (k + d))).toSet := by
          have := hS (k + d) (n (k + d + 1))
          rwa [hcoh (k + d)] at this
        exact hstep.trans ih
    refine mem_iInter.2 fun k => mem_iUnion.2 ⟨n k, ?_, hy_int k⟩
    -- For every `m ≥ k`, `S m (n m)` is nonempty and inside `S k (n k)`, so `x ∈ S k (n k)`.
    have hbounds : ∀ d : ℕ,
        (S k (n k)).lo - 1 / (k + d + 1 : ℝ) < x ∧ x < (S k (n k)).hi + 1 / (k + d + 1 : ℝ) := by
      intro d
      have hxm := hxn (k + d)
      unfold openEnlarge at hxm
      by_cases hle : (S (k + d) (n (k + d))).lo ≤ (S (k + d) (n (k + d))).hi
      · simp only [hle, ↓reduceIte, mem_Ioo] at hxm
        have hlo_mem : (S (k + d) (n (k + d))).lo ∈ (S k (n k)).toSet :=
          hsub_chain k d ⟨le_rfl, hle⟩
        have hhi_mem : (S (k + d) (n (k + d))).hi ∈ (S k (n k)).toSet :=
          hsub_chain k d ⟨hle, le_rfl⟩
        push_cast at hxm ⊢
        exact ⟨by linarith [hlo_mem.1, hxm.1], by linarith [hhi_mem.2, hxm.2]⟩
      · simp [hle] at hxm
    constructor
    · by_contra hlt
      push Not at hlt
      obtain ⟨d, hd⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have hbd := (hbounds d).1
      have hmono : 1 / ((k + d + 1 : ℕ) : ℝ) ≤ 1 / ((d + 1 : ℕ) : ℝ) := by
        gcongr; omega
      push_cast at hmono
      linarith
    · by_contra hlt
      push Not at hlt
      obtain ⟨d, hd⟩ := exists_nat_one_div_lt (sub_pos.2 hlt)
      have hbd := (hbounds d).2
      have hmono : 1 / ((k + d + 1 : ℕ) : ℝ) ≤ 1 / ((d + 1 : ℕ) : ℝ) := by
        gcongr; omega
      push_cast at hmono
      linarith

/-- **Théorème IV (§4, p. 91):** Every ensemble (A) `E ⊆ ℝ` is the orthogonal projection of a
planar `G_δ` (hence Borel, class ≤ 1) set `Q ⊆ ℝ × ℝ`. -/
theorem theorem4 {E : Set ℝ} (hE : IsSetA E) :
    ∃ Q : Set (ℝ × ℝ), IsGδ Q ∧ MeasurableSet Q ∧ Prod.fst '' Q = E := by
  rcases hE with ⟨S, rfl⟩
  refine ⟨planeSet (nest S), isGδ_planeSet (nest_isNested S),
    measurableSet_planeSet (nest S), ?_⟩
  rw [fst_image_planeSet, determinedSet_nest]

/-- **Théorème IV' (§4, p. 91):** Every Borel (*mesurable B*) set `E ⊆ ℝ` is the orthogonal
projection of a planar `G_δ` (hence Borel, class ≤ 1) set `Q ⊆ ℝ × ℝ`. -/
theorem theorem4_prime {E : Set ℝ} (hE : MeasurableSet E) :
    ∃ Q : Set (ℝ × ℝ), IsGδ Q ∧ MeasurableSet Q ∧ Prod.fst '' Q = E :=
  theorem4 (theorem1 hE)

/-- The orthogonal projection of any closed set in `ℝ × ℝ` is Borel (`F_σ`). -/
lemma measurableSet_fst_image_of_isClosed {F : Set (ℝ × ℝ)} (hF : IsClosed F) :
    MeasurableSet (Prod.fst '' F) := by
  have hcover : F = ⋃ n : ℕ, F ∩ (Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (-(n : ℝ)) (n : ℝ)) := by
    ext ⟨x, y⟩
    simp only [mem_iUnion, mem_inter_iff, mem_prod, mem_Icc]
    constructor
    · intro h
      let n : ℕ := max ⌈|x|⌉₊ ⌈|y|⌉₊
      have hx : |x| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_left _ _)
      have hy : |y| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
      rw [abs_le] at hx hy
      exact ⟨n, h, hx, hy⟩
    · rintro ⟨_, h, -⟩; exact h
  rw [hcover, image_iUnion]
  refine MeasurableSet.iUnion fun n => ?_
  have hcomp : IsCompact (F ∩ (Icc (-(n : ℝ)) (n : ℝ) ×ˢ Icc (-(n : ℝ)) (n : ℝ))) :=
    (isCompact_Icc.prod isCompact_Icc).inter_left hF
  exact (hcomp.image continuous_fst).isClosed.measurableSet

/-- **Théorème V (§4, p. 91):** There exists in the plane `ℝ × ℝ` a `G_δ` (Borel of exact
class 1: neither closed, nor open, nor `F_σ`) set `Q` whose orthogonal projection onto the
`x`-axis is not Borel (*non mesurable B*). -/
theorem theorem5 :
    ∃ Q : Set (ℝ × ℝ), IsGδ Q ∧ MeasurableSet Q ∧ ¬ IsClosed Q ∧ ¬ IsOpen Q ∧
      (¬ ∃ F : ℕ → Set (ℝ × ℝ), (∀ n, IsClosed (F n)) ∧ Q = ⋃ n, F n) ∧
      ¬ MeasurableSet (Prod.fst '' Q) := by
  obtain ⟨E, -, hE_A, -, hE_notBorel⟩ := theorem2
  obtain ⟨Q, hQ_Gδ, hQ_meas, hQ_proj⟩ := theorem4 hE_A
  have hnot_Fσ : ¬ ∃ F : ℕ → Set (ℝ × ℝ), (∀ n, IsClosed (F n)) ∧ Q = ⋃ n, F n := by
    rintro ⟨F, hFc, rfl⟩
    rw [image_iUnion] at hQ_proj
    have hm : MeasurableSet E :=
      hQ_proj ▸ MeasurableSet.iUnion fun n => measurableSet_fst_image_of_isClosed (hFc n)
    exact hE_notBorel hm
  have hnot_closed : ¬ IsClosed Q := fun hQc =>
    hnot_Fσ ⟨fun _ => Q, fun _ => hQc, (iUnion_const Q).symm⟩
  have hnot_open : ¬ IsOpen Q := fun hQo =>
    hE_notBorel (hQ_proj ▸ (isOpenMap_fst Q hQo).measurableSet)
  exact ⟨Q, hQ_Gδ, hQ_meas, hnot_closed, hnot_open, hnot_Fσ, hQ_proj.symm ▸ hE_notBorel⟩

/-! ### Final unnumbered Théorème (p. 91): ensembles (A) in `ℝⁿ` and their projections -/

/-- A closed box (product of closed intervals) in `ℝ^{n+1} = (Fin (n + 1) → ℝ)`. -/
abbrev ClosedBox (n : ℕ) := Fin (n + 1) → ClosedInterval

/-- The underlying closed box subset of `Fin (n + 1) → ℝ`. -/
def ClosedBox.toSet {n : ℕ} (B : ClosedBox n) : Set (Fin (n + 1) → ℝ) :=
  {x | ∀ j : Fin (n + 1), x j ∈ (B j).toSet}

/-- A determining system of closed boxes in `ℝ^{n+1}`. -/
abbrev DeterminingSystemRn (n : ℕ) := ∀ k : ℕ, (Fin (k + 1) → ℕ) → ClosedBox n

/-- The set in `ℝ^{n+1}` determined by a determining system of closed boxes. -/
def determinedSetRn {n : ℕ} (S : DeterminingSystemRn n) : Set (Fin (n + 1) → ℝ) :=
  {x | ∃ α : ℕ → ℕ, ∀ k : ℕ, x ∈ (S k (prefixFin α k)).toSet}

/-- An **ensemble (A)** in `(n + 1)`-dimensional Euclidean space `ℝ^{n+1}` (p. 91). -/
def IsSetARn {n : ℕ} (E : Set (Fin (n + 1) → ℝ)) : Prop :=
  ∃ S : DeterminingSystemRn n, determinedSetRn S = E

/-- In `ℝ^{n+1}`, Suslin's ensembles (A) coincide with Mathlib's `AnalyticSet`. -/
theorem isSetARn_iff_analyticSet {n : ℕ} {E : Set (Fin (n + 1) → ℝ)} :
    IsSetARn E ↔ AnalyticSet E := by
  constructor
  · rintro ⟨S, rfl⟩
    let A : Set ((Fin (n + 1) → ℝ) × (ℕ → ℕ)) :=
      ⋂ k : ℕ, ⋂ j : Fin (n + 1), {p | p.1 j ∈ (S k (prefixFin p.2 k) j).toSet}
    have hA_closed : IsClosed A := by
      refine isClosed_iInter fun k => isClosed_iInter fun j => ?_
      have hlo : Continuous (fun p : (Fin (n + 1) → ℝ) × (ℕ → ℕ) =>
          (S k (prefixFin p.2 k) j).lo) :=
        (continuous_of_discreteTopology (f := fun s : Fin (k + 1) → ℕ => (S k s j).lo)).comp
          ((continuous_prefixFin k).comp continuous_snd)
      have hhi : Continuous (fun p : (Fin (n + 1) → ℝ) × (ℕ → ℕ) =>
          (S k (prefixFin p.2 k) j).hi) :=
        (continuous_of_discreteTopology (f := fun s : Fin (k + 1) → ℕ => (S k s j).hi)).comp
          ((continuous_prefixFin k).comp continuous_snd)
      have hcoord : Continuous (fun p : (Fin (n + 1) → ℝ) × (ℕ → ℕ) => p.1 j) :=
        (continuous_apply j).comp continuous_fst
      exact (isClosed_le hlo hcoord).inter (isClosed_le hcoord hhi)
    have hEq : determinedSetRn S = Prod.fst '' A := by
      ext x
      simp [determinedSetRn, ClosedBox.toSet, A, mem_iInter]
    rw [hEq]
    exact hA_closed.analyticSet.image_of_continuous continuous_fst
  · intro hE
    rw [AnalyticSet] at hE
    rcases hE with rfl | ⟨f, hf, rfl⟩
    · refine ⟨fun _ _ _ => ⟨1, 0⟩, ?_⟩
      ext x
      simp only [determinedSetRn, ClosedBox.toSet, ClosedInterval.toSet, mem_ofPred_eq, mem_Icc,
        mem_empty_iff_false, iff_false, not_exists, not_forall]
      intro α
      exact ⟨0, 0, fun h => by linarith⟩
    · classical
      let B : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Set (Fin (n + 1) → ℝ) := fun k s =>
        (f '' {γ : ℕ → ℕ | ∀ i : Fin k, γ i.val = s i.succ}) ∩
          {x | ∀ j : Fin (n + 1), x j ∈ Icc (-(s 0 : ℝ)) (s 0 : ℝ)}
      let Bj : ∀ k : ℕ, (Fin (k + 1) → ℕ) → Fin (n + 1) → Set ℝ := fun k s j =>
        (fun x : Fin (n + 1) → ℝ => x j) '' B k s
      have hBj_bddBelow : ∀ k s j, BddBelow (Bj k s j) := fun k s j =>
        ⟨-(s 0 : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact (hx.2 j).1⟩
      have hBj_bddAbove : ∀ k s j, BddAbove (Bj k s j) := fun k s j =>
        ⟨(s 0 : ℝ), by rintro _ ⟨x, hx, rfl⟩; exact (hx.2 j).2⟩
      let S : DeterminingSystemRn n := fun k s j =>
        if (B k s).Nonempty then ⟨sInf (Bj k s j), sSup (Bj k s j)⟩ else ⟨1, 0⟩
      refine ⟨S, Subset.antisymm ?_ ?_⟩
      · rintro x ⟨α, hα⟩
        let β : ℕ → ℕ := fun i => α (i + 1)
        have hx_eq : x = f β := by
          ext j
          refine eq_of_forall_dist_le fun ε hε => ?_
          have hfj : Continuous (fun γ : ℕ → ℕ => f γ j) := (continuous_apply j).comp hf
          have hnhds : (fun γ => f γ j) ⁻¹' Metric.ball (f β j) ε ∈ 𝓝 β :=
            hfj.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds (f β j) hε)
          rw [nhds_pi, Filter.mem_pi'] at hnhds
          rcases hnhds with ⟨I, t, ht, hsub⟩
          let k : ℕ := I.sup id + 1
          have hcyl : ∀ γ : ℕ → ℕ, (∀ i : Fin k, γ i.val = β i.val) →
              dist (f γ j) (f β j) < ε := by
            intro γ hγ
            apply hsub
            intro i hi
            have hik : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
            rw [hγ ⟨i, hik⟩]
            exact mem_of_mem_nhds (ht i)
          have hxk := hα k j
          have hne : (B k (prefixFin α k)).Nonempty := by
            by_contra hne
            simp only [S, hne, ↓reduceIte, ClosedInterval.toSet, mem_Icc] at hxk
            linarith
          have hne_j : (Bj k (prefixFin α k) j).Nonempty := hne.image _
          simp only [S, hne, ↓reduceIte, ClosedInterval.toSet, mem_Icc] at hxk
          have hlow : f β j - ε ≤ sInf (Bj k (prefixFin α k) j) := by
            refine le_csInf hne_j ?_
            rintro _ ⟨_, ⟨⟨γ, hγ, rfl⟩, -⟩, rfl⟩
            have hd := hcyl γ fun i => by simpa [prefixFin, β] using hγ i
            rw [Real.dist_eq, abs_lt] at hd
            linarith
          have hhigh : sSup (Bj k (prefixFin α k) j) ≤ f β j + ε := by
            refine csSup_le hne_j ?_
            rintro _ ⟨_, ⟨⟨γ, hγ, rfl⟩, -⟩, rfl⟩
            have hd := hcyl γ fun i => by simpa [prefixFin, β] using hγ i
            rw [Real.dist_eq, abs_lt] at hd
            linarith
          rw [Real.dist_eq, abs_le]
          exact ⟨by linarith, by linarith⟩
        exact ⟨β, hx_eq.symm⟩
      · rintro x ⟨β, rfl⟩
        let m : ℕ := Finset.univ.sup fun j : Fin (n + 1) => ⌈|f β j|⌉₊
        let α : ℕ → ℕ := fun i => match i with | 0 => m | i + 1 => β i
        refine ⟨α, fun k j => ?_⟩
        have hmem : f β ∈ B k (prefixFin α k) := by
          refine ⟨⟨β, fun i => rfl, rfl⟩, fun j' => ?_⟩
          have hle_m : ⌈|f β j'|⌉₊ ≤ m :=
            Finset.le_sup (f := fun j => ⌈|f β j|⌉₊) (Finset.mem_univ j')
          have hm : |f β j'| ≤ (m : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hle_m)
          rw [abs_le] at hm
          simpa [prefixFin, α] using hm
        have hne : (B k (prefixFin α k)).Nonempty := ⟨f β, hmem⟩
        have hmem_j : f β j ∈ Bj k (prefixFin α k) j := ⟨f β, hmem, rfl⟩
        simp only [S, hne, ↓reduceIte, ClosedInterval.toSet, mem_Icc]
        exact ⟨csInf_le (hBj_bddBelow k _ j) hmem_j, le_csSup (hBj_bddAbove k _ j) hmem_j⟩

/-- **Final unnumbered Théorème (p. 91):** If `E ⊆ ℝ^{n+1}` is an ensemble (A), then any
coordinate projection `(fun x i => x (φ i)) '' E ⊆ ℝ^{m+1}` is also an ensemble (A). -/
theorem theorem_projection {n m : ℕ} (φ : Fin (m + 1) → Fin (n + 1))
    {E : Set (Fin (n + 1) → ℝ)} (hE : IsSetARn E) :
    IsSetARn ((fun x : Fin (n + 1) → ℝ => fun i : Fin (m + 1) => x (φ i)) '' E) := by
  rw [isSetARn_iff_analyticSet] at hE ⊢
  exact hE.image_of_continuous (continuous_pi fun i => continuous_apply (φ i))

/-- Specialization of the final unnumbered Théorème to the orthogonal projection
`ℝ^{n+2} → ℝ^{n+1}` dropping the last coordinate. -/
theorem theorem_projection_init {n : ℕ} {E : Set (Fin (n + 2) → ℝ)} (hE : IsSetARn E) :
    IsSetARn (Fin.init '' E) :=
  theorem_projection Fin.castSucc hE

end SovietLean.Suslin1917
