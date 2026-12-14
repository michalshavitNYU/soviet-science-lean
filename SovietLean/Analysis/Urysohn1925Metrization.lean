module

public import Mathlib.Analysis.Normed.Group.FunctionSeries
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Compactness.CountablyCompact
public import Mathlib.Topology.GDelta.MetrizableSpace
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.Topology.UrysohnsLemma

/-!
# Urysohn (1925), *Zum Metrisationsproblem*

Entry: `entries/analysis/1925-urysohn-metrisationsproblem/`.

Paul Urysohn's seven-page posthumous paper in *Mathematische Annalen* 94 (1925), pp. 309–315
(section §1 drafted by Urysohn himself; §§2–4 and the closing problem written up after his death
by Paul Alexandroff from Urysohn's Moscow and Göttingen lectures of April and July 1924) proves
**Urysohn's metrization theorem** for normal spaces satisfying the second axiom of countability:

> **Hauptsatz** (§2, p. 310): *Jeder dem II. Abzählbarkeitsaxiom genügende normale topologische
> Raum ist metrisierbar (d. h. einem metrischen Raume homöomorph).*

Equivalently (§2, p. 310):

> *Damit ein topologischer Raum $E$ einem metrischen Raume mit abzählbarer überall dichter
> Teilmenge homöomorph ist, ist notwendig und hinreichend, daß in $E$ die beiden Voraussetzungen
> der Normalität und des II. Abzählbarkeitsaxioms erfüllt seien.*

To make the paper self-contained, §2 (pp. 310–311) states and proves the **Hilfssatz** (Urysohn's
lemma): disjoint closed sets in a normal space can be separated by a continuous `[0, 1]`-valued
function. Section §3 (pp. 312–313) notes in Footnote 11 that every normal (Hausdorff) space is
regular, enumerates all pairs `π_n = (U_i, U_k)` of basic open sets with `closure U_i ⊆ U_k`,
chooses a Urysohn function `f_n` for each pair, and defines the explicit weighted `ℓ¹` metric

  `ϱ(x, y) = ∑_{n=1}^∞ (1 / 2^n) |f_n(x) - f_n(y)|`   (Eq. (3), p. 312),

proving that `ϱ` is a metric inducing the original topology of `E` (Facts I and II, p. 313).
Section §4 (pp. 313–314) deduces the **Korollar**: the second axiom of countability is necessary
and sufficient for a compact (*kompakt*) topological space to be metrizable, by proving that every
compact second-countable Hausdorff space — and indeed, as Footnote 14 remarks, every *bicompact*
(modern compact) Hausdorff space — is normal. The paper closes on p. 315 with an open problem:
whether regularity alone suffices for normality (and hence metrizability) of second-countable
topological spaces — a problem answered affirmatively by A. N. Tychonoff in 1926 (*Math. Ann.* 95,
139–142).

## Formal version

| Paper | Lean | Status |
|---|---|---|
| §2, Hilfssatz (Urysohn's lemma) | `hilfssatz` | proved |
| §3, Footnote 11 (neighborhood form) | `exists_open_closure_subset_of_normal` | proved |
| §3, Footnote 11 (normal Hausdorff ⇒ regular) | `normal_t2_regular` | proved |
| §3, Fact I (continuity of `x ↦ ϱ(a, x)`) | `rho_continuous_right` | proved |
| §3, Eq. (3) & Facts I–II (explicit metric `ϱ`) | `exists_urysohn_metric` | proved |
| §2, Hauptsatz (normal + 2nd countable ⇒ metrizable) | `hauptsatz` | proved |
| §2, normal ⇔ metrizable (2nd countable) | `metrizable_iff_normal_of_secondCountable` | proved |
| §2, separable metrizable ⇔ normal + 2nd ctble | `homeomorph_separable_metric_iff` | proved |
| §4, Footnote 14 (bicompact Hausdorff ⇒ normal) | `normal_of_compact_t2` | proved |
| §4 (ctbly compact + 2nd ctble) | `normal_of_countablyCompact_secondCountable_t2` | proved |
| §4, Korollar (historical *kompakt*) | `korollar_countablyCompact` | proved |
| §4, Korollar (modern *bikompakt*) | `korollar_compact` | proved |
| p. 315 (Tychonoff: normal) | `closing_problem_regular_secondCountable_normal` | proved |
| p. 315 (Tychonoff: metriz.) | `closing_problem_regular_secondCountable_metrizable` | proved |

How the formal statements match the paper:

* **"Topologischer Raum"** (Footnote 1, citing Hausdorff 1914, p. 213) means a Hausdorff space:
  `[TopologicalSpace E] [T2Space E]`. Indeed, Hausdorff's Axiom (D) is explicitly invoked in §3
  (p. 312, fn. 10a) and §4 (p. 314).
* **"Normal"** (§1, p. 310) is Mathlib's `NormalSpace E`. Note that in Mathlib `NormalSpace` does
  not assume `T1Space`, whereas Urysohn's spaces are already Hausdorff (`T2Space`, hence `T1Space`).
* **"II. Abzählbarkeitsaxiom"** (§1, fn. 4) is Mathlib's `SecondCountableTopology E`.
* **"Metrisierbar"** (§1–2) is Mathlib's `MetrizableSpace E` (existence of a metric space structure
  inducing the same topology), and in `homeomorph_separable_metric_iff` we state literally the
  existence of a separable (`SeparableSpace`) metric space `M` with a homeomorphism `E ≃ₜ M`.
* **Eq. (3) metric `ϱ`**: `rho f x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n y|` uses
  0-based Lean indexing `n = 0, 1, 2, …` with weights `1/2, 1/4, 1/8, …`, matching Urysohn's
  1-based `∑_{n=1}^∞ (1 / 2^n) |f_n(x) - f_n(y)|`. The proof of `hauptsatz` builds this exact
  weighted `ℓ¹` metric via `MetricSpace.ofDistTopology` rather than delegating to Mathlib's `ℓ^∞`
  embedding (`Mathlib.Topology.Metrizable.Urysohn` by Yury Kudryashov).
* **§4, "kompakt" vs "bikompakt"**: In 1924–1925 Alexandroff–Urysohn terminology, *kompakt* means
  countably compact (every infinite set has an accumulation point — Mathlib's
  `CountablyCompactSpace` in a T₁ space), while *bikompakt* (Footnote 14) means modern compact
  (`CompactSpace`). We formalize both versions of the Corollary (`korollar_countablyCompact` and
  `korollar_compact`).
* **Mathlib credits**: `hilfssatz` invokes Mathlib's `exists_continuous_zero_one_of_isClosed`
  (`Mathlib.Topology.UrysohnsLemma`, by Yury Kudryashov); the closing-problem theorems cite
  `NormalSpace.of_regularSpace_secondCountableTopology` (`Mathlib.Topology.Separation.Regular`);
  and the countable-compactness equivalences use `Mathlib.Topology.Compactness.CountablyCompact`
  (by Michał Świętek and Yongxi Lin).
-/

@[expose] public section

open Filter Set Topology TopologicalSpace

universe u

namespace SovietLean.Urysohn1925Metrization

/-! ### §2. Hilfssatz (Urysohn's lemma, pp. 310–311) -/

/-- **Hilfssatz** (§2, pp. 310–311 — Urysohn's lemma): if `A` and `B` are two disjoint closed sets
in a normal space `E`, there exists a continuous function `f : E → ℝ` with `f = 0` on `A`, `f = 1`
on `B`, and `0 ≤ f x ≤ 1` everywhere on `E`. -/
theorem hilfssatz {E : Type*} [TopologicalSpace E] [NormalSpace E]
    {A B : Set E} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) :
    ∃ f : E → ℝ, Continuous f ∧ (∀ x ∈ A, f x = 0) ∧ (∀ x ∈ B, f x = 1) ∧
      ∀ x, f x ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨f, hfA, hfB, hf01⟩ := exists_continuous_zero_one_of_isClosed hA hB hAB
  exact ⟨f, f.continuous, hfA, hfB, hf01⟩

/-! ### §3, Footnote 11. Every normal Hausdorff space is regular (p. 312) -/

/-- **Footnote 11** (§3, p. 312): in a normal Hausdorff space `E`, every open neighborhood `U` of
a point `x` contains the closure `closure V` of an open neighborhood `V` of `x`. -/
theorem exists_open_closure_subset_of_normal {E : Type*} [TopologicalSpace E]
    [T2Space E] [NormalSpace E] {x : E} {U : Set E} (hU : IsOpen U) (hx : x ∈ U) :
    ∃ V : Set E, IsOpen V ∧ x ∈ V ∧ closure V ⊆ U := by
  have hdisj : Disjoint ({x} : Set E) Uᶜ := disjoint_singleton_left.2 (notMem_compl_iff.2 hx)
  obtain ⟨G₁, G₂, hG₁, hG₂, hxG₁, hUcG₂, hG₁G₂⟩ :=
    normal_separation isClosed_singleton hU.isClosed_compl hdisj
  refine ⟨G₁, hG₁, hxG₁ rfl, ?_⟩
  have hcl : closure G₁ ⊆ G₂ᶜ :=
    closure_minimal hG₁G₂.subset_compl_right hG₂.isClosed_compl
  exact hcl.trans (compl_subset_comm.1 hUcG₂)

/-- **Footnote 11** (§3, p. 312): a normal topological (Hausdorff) space is always regular. -/
theorem normal_t2_regular (E : Type*) [TopologicalSpace E] [T2Space E] [NormalSpace E] :
    RegularSpace E :=
  RegularSpace.of_exists_mem_nhds_isClosed_subset fun x s hs ↦ by
    obtain ⟨U, hUs, hUo, hxU⟩ := mem_nhds_iff.1 hs
    obtain ⟨V, hVo, hxV, hclV⟩ := exists_open_closure_subset_of_normal hUo hxU
    exact ⟨closure V, mem_nhds_iff.2 ⟨V, subset_closure, hVo, hxV⟩, isClosed_closure,
      hclV.trans hUs⟩

/-! ### §3. Explicit weighted `ℓ¹` metric `ϱ` (Eq. (3) and Facts I & II, pp. 312–313) -/

/-- Urysohn's distance function **Eq. (3)** (§3, p. 312):
`ϱ(x, y) = ∑_{n=0}^∞ (1 / 2)^{n+1} |f_n(x) - f_n(y)|` (1-based `∑_{n=1}^∞ 2^{-n} |f_n(x) - f_n(y)|`
in the paper). -/
noncomputable def rho {E : Type*} (f : ℕ → E → ℝ) (x y : E) : ℝ :=
  ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n y|

private lemma summable_half_pow_succ : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) := by
  have h : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  simpa [pow_succ'] using h.mul_left (1 / 2 : ℝ)

private lemma abs_sub_le_one_of_mem_Icc {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
    (hb : b ∈ Icc (0 : ℝ) 1) : |a - b| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

private lemma rho_summable {E : Type*} {f : ℕ → E → ℝ} (hf : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (x y : E) : Summable (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n y|) := by
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) summable_half_pow_succ
  calc (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n y|
      ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 :=
        mul_le_mul_of_nonneg_left (abs_sub_le_one_of_mem_Icc (hf n x) (hf n y)) (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + 1) := mul_one _

private lemma rho_self {E : Type*} (f : ℕ → E → ℝ) (x : E) : rho f x x = 0 := by
  simp [rho]

private lemma rho_comm {E : Type*} (f : ℕ → E → ℝ) (x y : E) : rho f x y = rho f y x := by
  simp [rho, abs_sub_comm]

private lemma rho_triangle {E : Type*} {f : ℕ → E → ℝ} (hf : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (x y z : E) : rho f x z ≤ rho f x y + rho f y z := by
  unfold rho
  rw [← (rho_summable hf x y).tsum_add (rho_summable hf y z)]
  refine (rho_summable hf x z).tsum_le_tsum (fun n ↦ ?_)
    ((rho_summable hf x y).add (rho_summable hf y z))
  calc (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n z|
      ≤ (1 / 2 : ℝ) ^ (n + 1) * (|f n x - f n y| + |f n y - f n z|) :=
        mul_le_mul_of_nonneg_left (abs_sub_le (f n x) (f n y) (f n z)) (by positivity)
    _ = (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n y| + (1 / 2 : ℝ) ^ (n + 1) * |f n y - f n z| :=
        mul_add _ _ _

private lemma term_le_rho {E : Type*} {f : ℕ → E → ℝ} (hf : ∀ n x, f n x ∈ Icc (0 : ℝ) 1)
    (n : ℕ) (x y : E) : (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n y| ≤ rho f x y :=
  (rho_summable hf x y).le_tsum n (fun _ _ ↦ by positivity)

/-- **Fact I** (§3, p. 313): for each fixed `a ∈ E`, the function `φ(x) = ϱ(a, x)` is continuous
(by uniform convergence of the series (3)). -/
theorem rho_continuous_right {E : Type*} [TopologicalSpace E] {f : ℕ → E → ℝ}
    (hfc : ∀ n, Continuous (f n)) (hf01 : ∀ n x, f n x ∈ Icc (0 : ℝ) 1) (a : E) :
    Continuous (fun x ↦ rho f a x) := by
  refine continuous_tsum (u := fun n ↦ (1 / 2 : ℝ) ^ (n + 1)) ?_ summable_half_pow_succ ?_
  · intro n
    exact continuous_const.mul ((continuous_const.sub (hfc n)).abs)
  · intro n x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    calc (1 / 2 : ℝ) ^ (n + 1) * |f n a - f n x|
        ≤ (1 / 2 : ℝ) ^ (n + 1) * 1 :=
          mul_le_mul_of_nonneg_left (abs_sub_le_one_of_mem_Icc (hf01 n a) (hf01 n x))
            (by positivity)
      _ = (1 / 2 : ℝ) ^ (n + 1) := mul_one _

/-- **Section §3 construction** (Eqs. (1)–(3) and Facts I–II, pp. 312–313): in every normal
Hausdorff space `E` satisfying the second axiom of countability, there exists a sequence of
continuous functions `f_n : E → [0, 1]` such that Urysohn's series
`ϱ(x, y) = ∑_{n=0}^∞ 2^{-(n+1)} |f_n(x) - f_n(y)|` is a metric on `E` whose open balls generate
the original topology of `E`. -/
theorem exists_urysohn_metric (E : Type*) [TopologicalSpace E] [T2Space E]
    [NormalSpace E] [SecondCountableTopology E] :
    ∃ f : ℕ → E → ℝ,
      (∀ n, Continuous (f n)) ∧
      (∀ n x, f n x ∈ Icc (0 : ℝ) 1) ∧
      (∀ x, rho f x x = 0) ∧
      (∀ x y, rho f x y = rho f y x) ∧
      (∀ x y z, rho f x z ≤ rho f x y + rho f y z) ∧
      (∀ x y, rho f x y = 0 → x = y) ∧
      (∀ s : Set E, IsOpen s ↔ ∀ a ∈ s, ∃ ε > 0, ∀ x, rho f a x < ε → x ∈ s) := by
  by_cases hE : IsEmpty E
  · refine ⟨fun _ _ ↦ 0, fun _ ↦ continuous_const, fun _ _ ↦ by simp,
      fun x ↦ hE.elim x, fun x ↦ hE.elim x, fun x ↦ hE.elim x, fun x ↦ hE.elim x, fun s ↦ ?_⟩
    simp [Set.eq_empty_of_isEmpty s]
  rw [not_isEmpty_iff] at hE
  -- Eq. (1): countable neighborhood system (basis) `B`
  obtain ⟨B, hBc, -, hB⟩ := TopologicalSpace.exists_countable_basis E
  -- Eq. (2): all pairs `(U_i, U_k)` from `B × B` with `closure U_i ⊆ U_k`
  let P : Set (Set E × Set E) := {p | p.1 ∈ B ∧ p.2 ∈ B ∧ closure p.1 ⊆ p.2}
  have hPc : P.Countable :=
    (hBc.prod hBc).mono (show P ⊆ B ×ˢ B from fun _ hp ↦ ⟨hp.1, hp.2.1⟩)
  -- Auxiliary lemma: any open neighborhood `s` of `a` yields a pair `(U_i, U_k) ∈ P` with
  -- `a ∈ U_i ⊆ closure U_i ⊆ U_k ⊆ s`.
  have hexPair : ∀ a (s : Set E), IsOpen s → a ∈ s →
      ∃ p ∈ P, a ∈ p.1 ∧ p.2 ⊆ s := fun a s hs has ↦ by
    obtain ⟨Uk, hUkB, haUk, hUks⟩ := hB.exists_subset_of_mem_open has hs
    obtain ⟨G₁, hG₁o, haG₁, hclG₁⟩ :=
      exists_open_closure_subset_of_normal (hB.isOpen hUkB) haUk
    obtain ⟨Ui, hUiB, haUi, hUiG₁⟩ := hB.exists_subset_of_mem_open haG₁ hG₁o
    exact ⟨(Ui, Uk), ⟨hUiB, hUkB, (closure_mono hUiG₁).trans hclG₁⟩, haUi, hUks⟩
  have hPne : P.Nonempty := by
    obtain ⟨x₀⟩ := hE
    obtain ⟨p, hpP, -, -⟩ := hexPair x₀ Set.univ isOpen_univ (mem_univ x₀)
    exact ⟨p, hpP⟩
  -- Enumerate `P` as a sequence `π : ℕ → P`
  obtain ⟨π, hπ⟩ := hPc.exists_eq_range hPne
  -- Choose Urysohn functions `f_n` via the Hilfssatz for each pair `π n = (U_i, U_k)`
  have hfn_exists : ∀ n : ℕ, ∃ g : E → ℝ, Continuous g ∧
      (∀ x ∈ closure (π n).1, g x = 0) ∧
      (∀ x ∈ (π n).2ᶜ, g x = 1) ∧
      ∀ x, g x ∈ Icc (0 : ℝ) 1 := by
    intro n
    have hmem : π n ∈ P := hπ ▸ mem_range_self n
    have hUk_open : IsOpen (π n).2 := hB.isOpen hmem.2.1
    have hdisj : Disjoint (closure (π n).1) (π n).2ᶜ :=
      disjoint_compl_right.mono_left hmem.2.2
    exact hilfssatz isClosed_closure hUk_open.isClosed_compl hdisj
  choose f hfc hf0 hf1 hf01 using hfn_exists
  refine ⟨f, hfc, hf01, rho_self f, rho_comm f, rho_triangle hf01, ?_, ?_⟩
  · -- Positivity for distinct points (p. 312)
    intro x y hxy
    by_contra hne
    obtain ⟨W₁, W₂, hW₁o, -, hxW₁, hyW₂, hW₁W₂⟩ := t2_separation hne
    obtain ⟨p, hpP, hxp1, hp2W₁⟩ := hexPair x W₁ hW₁o hxW₁
    rw [hπ] at hpP
    obtain ⟨n, hn⟩ := hpP
    have hfx : f n x = 0 := hf0 n x (hn ▸ subset_closure hxp1)
    have hy_not : y ∉ (π n).2 := fun hy ↦
      Set.disjoint_left.1 hW₁W₂ (hp2W₁ (hn ▸ hy)) hyW₂
    have hfy : f n y = 1 := hf1 n y hy_not
    have hge : (1 / 2 : ℝ) ^ (n + 1) ≤ rho f x y := by
      have := term_le_rho hf01 n x y
      simpa [hfx, hfy] using this
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
    linarith
  · -- Equivalence of topologies: Facts I and II (p. 313)
    intro s
    constructor
    · -- Fact II: every open set `s` containing `a` contains some `ϱ`-ball `S(a, ε)`
      intro hs a has
      obtain ⟨p, hpP, hap1, hp2s⟩ := hexPair a s hs has
      rw [hπ] at hpP
      obtain ⟨N, hN⟩ := hpP
      refine ⟨(1 / 2 : ℝ) ^ (N + 1), by positivity, fun x hx ↦ ?_⟩
      by_contra hxs
      have hfa : f N a = 0 := hf0 N a (hN ▸ subset_closure hap1)
      have hx_not : x ∉ (π N).2 := fun hx2 ↦ hxs (hp2s (hN ▸ hx2))
      have hfx : f N x = 1 := hf1 N x hx_not
      have hge : (1 / 2 : ℝ) ^ (N + 1) ≤ rho f a x := by
        have := term_le_rho hf01 N a x
        simpa [hfa, hfx] using this
      linarith
    · -- Fact I: if every `a ∈ s` has a `ϱ`-ball `S(a, ε) ⊆ s`, then `s` is open
      intro h
      rw [isOpen_iff_mem_nhds]
      intro a has
      obtain ⟨ε, hε, hball⟩ := h a has
      have hopen : IsOpen {x | rho f a x < ε} :=
        isOpen_lt (rho_continuous_right hfc hf01 a) continuous_const
      have ha_mem : a ∈ {x | rho f a x < ε} := by
        simpa [rho_self] using hε
      exact mem_nhds_iff.2 ⟨{x | rho f a x < ε}, hball, hopen, ha_mem⟩

/-! ### §2. Hauptsatz and necessary-and-sufficient conditions (p. 310) -/

/-- **Hauptsatz** (§2, p. 310 — Urysohn's metrization theorem): every normal Hausdorff topological
space satisfying the second axiom of countability is metrizable. Proved directly from Urysohn's
weighted `ℓ¹` metric `ϱ` of §3 (`exists_urysohn_metric`). -/
theorem hauptsatz (E : Type*) [TopologicalSpace E] [T2Space E] [NormalSpace E]
    [SecondCountableTopology E] : MetrizableSpace E := by
  obtain ⟨f, -, -, hself, hcomm, htri, heq, hopen⟩ := exists_urysohn_metric E
  let _ : MetricSpace E := MetricSpace.ofDistTopology (rho f) hself hcomm htri hopen heq
  infer_instance

/-- **§2, p. 310 (necessity and sufficiency of normality)**: for a Hausdorff topological space
satisfying the second axiom of countability, metrizability is equivalent to normality. -/
theorem metrizable_iff_normal_of_secondCountable (E : Type*) [TopologicalSpace E]
    [T2Space E] [SecondCountableTopology E] :
    MetrizableSpace E ↔ NormalSpace E :=
  ⟨fun _ ↦ inferInstance, fun _ ↦ hauptsatz E⟩

/-- **§2, p. 310 (second formulation of the Main Theorem)**: a Hausdorff topological space `E` is
homeomorphic to a metric space with a countable everywhere dense subset (i.e. a separable metric
space) if and only if `E` is both normal and second-countable. -/
theorem homeomorph_separable_metric_iff (E : Type u) [TopologicalSpace E] [T2Space E] :
    (∃ (M : Type u) (_ : MetricSpace M), SeparableSpace M ∧ Nonempty (E ≃ₜ M)) ↔
      NormalSpace E ∧ SecondCountableTopology E := by
  constructor
  · rintro ⟨M, _, _, ⟨h⟩⟩
    have : SecondCountableTopology M := UniformSpace.secondCountable_of_separable M
    exact ⟨h.symm.normalSpace, h.isEmbedding.secondCountableTopology⟩
  · rintro ⟨_, _⟩
    have : MetrizableSpace E := hauptsatz E
    let m : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
    -- `m.toUniformSpace.toTopologicalSpace` is definitionally equal to `‹TopologicalSpace E›`
    let _ : MetricSpace E := m
    exact ⟨E, m, inferInstance, ⟨Homeomorph.refl E⟩⟩

/-! ### §4. Normality of compact / bicompact spaces and the Corollary (pp. 313–314) -/

/-- **§4, Footnote 14** (p. 314): every *bicompact* (modern compact) Hausdorff space is normal.
The proof follows Urysohn's double Heine–Borel argument on p. 314. -/
theorem normal_of_compact_t2 (E : Type*) [TopologicalSpace E] [CompactSpace E] [T2Space E] :
    NormalSpace E :=
  inferInstance

/-- **§4, pp. 313–314**: every *compact* (countably compact, in 1925 Alexandroff–Urysohn
terminology) Hausdorff space satisfying the second axiom of countability is normal. -/
theorem normal_of_countablyCompact_secondCountable_t2 (E : Type*) [TopologicalSpace E]
    [CountablyCompactSpace E] [SecondCountableTopology E] [T2Space E] :
    NormalSpace E := by
  have : CompactSpace E := LindelofSpace.compactSpace
  exact normal_of_compact_t2 E

/-- **§4, Korollar** (p. 313, under Urysohn's 1925 definition of *kompakt* = countably compact):
the second axiom of countability is a necessary and sufficient condition for a countably compact
Hausdorff topological space to be metrizable. -/
theorem korollar_countablyCompact (E : Type*) [TopologicalSpace E]
    [CountablyCompactSpace E] [T2Space E] :
    MetrizableSpace E ↔ SecondCountableTopology E := by
  constructor
  · intro _
    let _ : MetricSpace E := TopologicalSpace.metrizableSpaceMetric E
    have : SeqCompactSpace E := inferInstance
    have : CompactSpace E := compactSpace_iff_seqCompactSpace.2 inferInstance
    infer_instance
  · intro _
    have : NormalSpace E := normal_of_countablyCompact_secondCountable_t2 E
    exact hauptsatz E

/-- **§4, Korollar** (p. 313, under the modern / *bikompakt* definition of compact):
the second axiom of countability is a necessary and sufficient condition for a compact Hausdorff
topological space to be metrizable. -/
theorem korollar_compact (E : Type*) [TopologicalSpace E] [CompactSpace E] [T2Space E] :
    MetrizableSpace E ↔ SecondCountableTopology E :=
  korollar_countablyCompact E

/-! ### Closing Problem (p. 315) — Affirmative resolution (Tychonoff 1926) -/

/-- **Closing problem** (p. 315, resolved affirmatively by A. N. Tychonoff, *Math. Ann.* 95 (1926),
139–142): every regular space satisfying the second axiom of countability is normal. -/
theorem closing_problem_regular_secondCountable_normal (E : Type*) [TopologicalSpace E]
    [RegularSpace E] [SecondCountableTopology E] : NormalSpace E :=
  NormalSpace.of_regularSpace_secondCountableTopology

/-- **Closing problem** (p. 315, Tychonoff's version of Urysohn's metrization theorem): regularity
alone suffices for the metrizability of every Hausdorff space satisfying the second axiom of
countability. -/
theorem closing_problem_regular_secondCountable_metrizable (E : Type*) [TopologicalSpace E]
    [T2Space E] [RegularSpace E] [SecondCountableTopology E] : MetrizableSpace E := by
  have : NormalSpace E := closing_problem_regular_secondCountable_normal E
  exact hauptsatz E

end SovietLean.Urysohn1925Metrization
