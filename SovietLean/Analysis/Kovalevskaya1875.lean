module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Choose.Vandermonde
public import Mathlib.Topology.Algebra.InfiniteSum.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Kovalevskaya (1875), *Zur Theorie der partiellen Differentialgleichungen*

Entry: `entries/analysis/1875-kovalevskaya-partielle-differentialgleichungen/`.

Sophie Kovalevskaya's 1874 Göttingen doctoral dissertation (published in *Journal für die reine
und angewandte Mathematik* [Crelle's Journal], Bd. 80 (1875), pp. 1–32) gives the general proof
of what is now called the **Cauchy–Kovalevskaya theorem** for systems of analytic partial
differential equations in normal form (§§ I–II, IV), together with her famous **heat-equation
counterexample** (§ III, pp. 21–24) demonstrating that the normality hypothesis (that the
distinguished variable appears with a derivative of order equal to the full order of the PDE) is
essential for convergence of the formal power-series solution.

## What this file formalizes

| Paper | Lean | Status |
|---|---|---|
| § I, p. 8 — geometric majorant expansion | `majorant_homogeneous_expansion` | proved |
| § I, p. 8 — geometric majorant sum | `majorant_hasSum` | proved |
| § I, p. 8 — **Kovalevskaya's Majorant Lemma** | `cauchy_kovalevskaya_majorant` | proved |
| § I, p. 8 — initial-datum geometric majorant | `cauchy_kovalevskaya_initial_majorant` | proved |
| § I, p. 7 — majorization ($+, \cdot, \partial_i$) | `majorizes_{add,mul,partialDeriv}` | proved |
| § I, p. 9, Eq. (6.) — majorant PDE | `majorantSol_initial`, `_implicit`, `_pde` | proved |
| § I, pp. 5–7, Thm. A — recursive formal solution | `ckSol_isFormalSolution`, `ckSol_unique` | proved |
| § I, pp. 7–8, Thm. B — bivariate majorization | `bivMajorizes_{add,mul,pow,derivY,comp}`, `ckSol_majorized` | proved |
| § I, pp. 8–10 — algebraic Catalan majorant | `majorantV_{pde_exact,supersolution_scalar,summable,eq_algebraic}` | proved |
| § I, pp. 7–10, Thms. A–B — **Cauchy–Kovalevskaya theorem** | `cauchy_kovalevskaya_{converges,analytic_solution}` | proved |
| § I, pp. 7–11 — arbitrary analytic initial data | `ckSol_with_initial_unique`, `cauchy_kovalevskaya_with_initial_data` | proved |
| § I, Eqs. (1.), ($1^a.$) — $r$-component normal system | `ckSysSol_{isFormalSolution,unique,majorized}`, `cauchy_kovalevskaya_system_analytic_solution` | proved |
| § III, p. 22 — formal heat uniqueness | `formal_heat_solution_unique`, `_geometric` | proved |
| § III, p. 22 — $(1-y)^{-1}$ derivatives & terms | `iteratedDeriv_inv_one_sub` | proved |
| § III, p. 22 — **Heat-equation counterexample** | `heat_series_geometric_not_summable` | proved |
| § III, pp. 23–24 — necessary bounds & entireness | `heat_necessary_coeff_bound` | proved |
| § III, p. 24 — entireness of $\varphi_0$ | `heat_initial_data_entire` | proved |
| § III, p. 24 — $\sum y^\nu/(\nu!)^{1/3}$ entire | `entire_counterexample_summable` | proved |
| § III, p. 24 — fails necessary bound | `entire_counterexample_violates_bound` | proved |
| § III, p. 24 — heat series diverges | `entire_counterexample_heat_not_summable` | proved |

## How the formal statements match the paper

* **Notation.** In § III (pp. 22–24), Kovalevskaya writes the heat equation as
  $\frac{\partial \varphi}{\partial x} = \frac{\partial^2 \varphi}{\partial y^2}$ with $x$ as the
  first-order (time-like) variable and $y$ as the second-order (space-like) variable, and expands
  around $(a, b) = (0, 0)$. We keep her variable names `x` and `y`.
* **Complex analytic setting.** Following Weierstrass and Kovalevskaya, power series have complex
  coefficients and arguments (`ℂ`). For the real algebraic majorant solution `majorantSol` on p. 9,
  we work over `ℝ` on the open neighborhood of `(0, 0)` where `y < 1` and the discriminant
  `(1 - (1 + b) * y - a * x)^2 - 4 * a * b * x` is strictly positive, matching her choice of the
  branch whose square root equals `1` at `(0, 0)`.
* **Formal power series.** A multivariate formal power series in $n$ variables is represented by
  its coefficient map `c : (Fin n → ℕ) → ℂ`, and a bivariate formal power series in $(x, y)$ by
  `a : ℕ → ℕ → ℂ` representing $\sum_{m, k} a_{m, k} x^m y^k$. The PDE
  $\partial_x \varphi = \partial_y^2 \varphi$ becomes the exact coefficient recurrence
  `(m + 1) * a (m + 1) k = (k + 2) * (k + 1) * a m (k + 2)` (`IsFormalHeatSolution`).
* **Majorant lemma (§ I, p. 8).** Convergence of $\sum_\alpha c_\alpha \varphi_1^{\alpha_1}
  \cdots \varphi_n^{\alpha_n}$ at $\varphi_1 = \cdots = \varphi_n = g > 0$ is stated as
  `Summable (fun α ↦ c α * (g : ℂ) ^ (∑ i, α i))`. This implies that the terms are bounded,
  yielding $G > 0$ such that the coefficient `majorantCoeff n G g α = G * multinomial α / g^|α|`
  of $G / (1 - (\psi_1 + \cdots + \psi_n)/g)$ is strictly positive and strictly greater than
  `‖c α‖` for every multi-index `α`.
* **Divergence.** "Divergent, however small $x, y$ are taken" (p. 22) is stated as
  `¬ Summable ...` for every $x \ne 0$ and $y \ne 1$ (proved by showing the norms of the terms
  tend to $+\infty$). On p. 24, Kovalevskaya notes that the $(2\nu+1)$-th coefficient bound is
  $\frac{\nu!}{(2\nu)!} g \rho^{-\nu}$ (a slight loosening/misprint for $\frac{\nu!}{(2\nu+1)!}
  g \rho^{-\nu}$ from p. 23); we prove the sharper bound with $(2\nu+1)!$.
-/

@[expose] public section

open Filter Finset Topology BigOperators

namespace SovietLean.Kovalevskaya1875

/-!
## Part 1: Kovalevskaya's Majorant Lemma and Explicit Majorant Solution (§ I, pp. 7–9)
-/

/-- The coefficient of $\psi_1^{\alpha_1} \cdots \psi_n^{\alpha_n}$ in the power-series expansion
of Kovalevskaya's geometric majorant (§ I, p. 8)
$$\overline{G}(\psi_1, \ldots, \psi_n) = \frac{G}{1 - \frac{\psi_1 + \cdots + \psi_n}{g}}
  = \sum_{k=0}^\infty \frac{G}{g^k} (\psi_1 + \cdots + \psi_n)^k.$$ -/
noncomputable def majorantCoeff (n : ℕ) (G g : ℝ) (α : Fin n → ℕ) : ℝ :=
  G * (Nat.multinomial Finset.univ α : ℝ) / g ^ (∑ i, α i)

lemma majorantCoeff_pos {n : ℕ} {G g : ℝ} (hG : 0 < G) (hg : 0 < g) (α : Fin n → ℕ) :
    0 < majorantCoeff n G g α := by
  unfold majorantCoeff
  have hm : (0 : ℝ) < (Nat.multinomial Finset.univ α : ℝ) :=
    Nat.cast_pos.mpr (Nat.multinomial_pos _ _)
  positivity

lemma div_pow_le_majorantCoeff {n : ℕ} {G g : ℝ} (hG : 0 ≤ G) (hg : 0 < g)
    (α : Fin n → ℕ) : G / g ^ (∑ i, α i) ≤ majorantCoeff n G g α := by
  unfold majorantCoeff
  have hm : (1 : ℝ) ≤ (Nat.multinomial Finset.univ α : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.multinomial_pos Finset.univ α)
  have hgp : (0 : ℝ) < g ^ (∑ i, α i) := pow_pos hg _
  rw [div_le_div_iff_of_pos_right hgp]
  nlinarith

/-- Homogeneous degree-$k$ expansion of Kovalevskaya's geometric majorant (§ I, p. 8):
$$\frac{G}{g^k}\left(\sum_{i=1}^n \psi_i\right)^k
  = \sum_{|\alpha| = k} \mathrm{majorantCoeff}(n, G, g, \alpha)
    \prod_{i=1}^n \psi_i^{\alpha_i}.$$ -/
theorem majorant_homogeneous_expansion {n : ℕ} (G g : ℝ) (ψ : Fin n → ℂ) (k : ℕ) :
    (G : ℂ) / (g : ℂ) ^ k * (∑ i : Fin n, ψ i) ^ k =
      ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (majorantCoeff n G g α : ℂ) * ∏ i : Fin n, ψ i ^ α i := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ i : Fin n, α i = k := (Finset.mem_piAntidiag.mp hα).1
  unfold majorantCoeff
  rw [hsum]
  push_cast
  ring

/-- Same homogeneous degree-$k$ expansion over `ℝ` (used for norm bounds). -/
lemma majorant_homogeneous_expansion_real {n : ℕ} (G g : ℝ) (r : Fin n → ℝ) (k : ℕ) :
    G / g ^ k * (∑ i : Fin n, r i) ^ k =
      ∑ α ∈ Finset.piAntidiag Finset.univ k,
        majorantCoeff n G g α * ∏ i : Fin n, r i ^ α i := by
  rw [Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum : ∑ i : Fin n, α i = k := (Finset.mem_piAntidiag.mp hα).1
  unfold majorantCoeff
  rw [hsum]
  ring

/-- Convergence of the geometric majorant series (§ I, p. 8) on the $\ell^1$ ball
$\sum_{i=1}^n \|\psi_i\| < g$:
$$\sum_{k=0}^\infty \sum_{|\alpha| = k} \mathrm{majorantCoeff}(n, G, g, \alpha)
  \prod_{i=1}^n \psi_i^{\alpha_i} = \frac{G}{1 - \frac{\psi_1 + \cdots + \psi_n}{g}}.$$ -/
theorem majorant_hasSum {n : ℕ} {G g : ℝ} (hg : 0 < g) (ψ : Fin n → ℂ)
    (hψ : ∑ i : Fin n, ‖ψ i‖ < g) :
    HasSum
      (fun k : ℕ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ k,
        (majorantCoeff n G g α : ℂ) * ∏ i : Fin n, ψ i ^ α i)
      ((G : ℂ) / (1 - (∑ i : Fin n, ψ i) / (g : ℂ))) := by
  have hnorm : ‖(∑ i : Fin n, ψ i) / (g : ℂ)‖ < 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hg.le, div_lt_one hg]
    exact (norm_sum_le Finset.univ ψ).trans_lt hψ
  have hgeom : HasSum (fun k : ℕ ↦ ((∑ i : Fin n, ψ i) / (g : ℂ)) ^ k)
      (1 - (∑ i : Fin n, ψ i) / (g : ℂ))⁻¹ :=
    hasSum_geometric_of_norm_lt_one hnorm
  have hmul := hgeom.mul_left (G : ℂ)
  rw [div_eq_mul_inv]
  refine hmul.congr_fun fun k ↦ ?_
  rw [← majorant_homogeneous_expansion, div_pow]
  ring

/-- Helper: summability over all multi-indices `Fin n → ℕ` from summability of homogeneous blocks
of nonnegative reals. -/
lemma summable_multiindex_of_homogeneous {n : ℕ} {f : (Fin n → ℕ) → ℝ}
    (hf : ∀ α, 0 ≤ f α)
    (hs : Summable (fun k : ℕ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ k, f α)) :
    Summable f ∧ ∑' α, f α = ∑' k : ℕ, ∑ α ∈ Finset.piAntidiag Finset.univ k, f α := by
  have hsum : ∀ s : Finset (Fin n → ℕ),
      ∑ α ∈ s, f α ≤ ∑' k : ℕ, ∑ α ∈ Finset.piAntidiag Finset.univ k, f α := by
    intro s
    let N := s.sup (fun α ↦ ∑ i, α i) + 1
    have hsub : s ⊆ (Finset.range N).biUnion (fun k ↦ Finset.piAntidiag Finset.univ k) := by
      intro α hα
      rw [Finset.mem_biUnion]
      refine ⟨∑ i, α i, Finset.mem_range.mpr ?_,
        Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun α ↦ ∑ i, α i) hα)
    calc ∑ α ∈ s, f α
        ≤ ∑ α ∈ (Finset.range N).biUnion (fun k ↦ Finset.piAntidiag Finset.univ k), f α :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
      _ = ∑ k ∈ Finset.range N, ∑ α ∈ Finset.piAntidiag Finset.univ k, f α := by
          rw [Finset.sum_biUnion]
          intro k₁ _ k₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro α h₁ h₂
          exact hne ((Finset.mem_piAntidiag.mp h₁).1.symm.trans (Finset.mem_piAntidiag.mp h₂).1)
      _ ≤ ∑' k : ℕ, ∑ α ∈ Finset.piAntidiag Finset.univ k, f α :=
          hs.sum_le_tsum (Finset.range N) fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ hf _
  have hfs : Summable f := summable_of_sum_le (fun α ↦ hf α) hsum
  refine ⟨hfs, ?_⟩
  apply le_antisymm
  · exact hfs.tsum_le_of_sum_le hsum
  · apply hs.tsum_le_of_sum_le
    intro t
    have hdisj : Set.PairwiseDisjoint (t : Set ℕ)
        (fun k ↦ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro α h₁ h₂
      exact hne ((Finset.mem_piAntidiag.mp h₁).1.symm.trans (Finset.mem_piAntidiag.mp h₂).1)
    rw [← Finset.sum_biUnion hdisj]
    exact hfs.sum_le_tsum (t.biUnion fun k ↦ Finset.piAntidiag (Finset.univ : Finset (Fin n)) k)
      fun _ _ ↦ hf _

/-- **Kovalevskaya's Majorant Lemma (§ I, p. 8).**
Suppose a power series $\sum_\alpha c_\alpha \varphi_1^{\alpha_1} \cdots \varphi_n^{\alpha_n}$
converges at $\varphi_1 = \cdots = \varphi_n = g > 0$. Then there exists $G > 0$ such that:
1. Every coefficient `majorantCoeff n G g α` of the geometric majorant
   $\overline{G}(\psi_1, \ldots, \psi_n) = G / (1 - (\psi_1 + \cdots + \psi_n)/g)$ is strictly
   positive and strictly greater than `‖c α‖`.
2. For every $\psi \in \mathbb{C}^n$ with $\sum_{i=1}^n \|\psi_i\| < g$, the series
   $\sum_\alpha c_\alpha \prod_i \psi_i^{\alpha_i}$ converges absolutely, with
   $$\left\|\sum_\alpha c_\alpha \prod_{i=1}^n \psi_i^{\alpha_i}\right\|
     \le \frac{G}{1 - \frac{\|\psi_1\| + \cdots + \|\psi_n\|}{g}}.$$ -/
theorem cauchy_kovalevskaya_majorant {n : ℕ} (c : (Fin n → ℕ) → ℂ) {g : ℝ} (hg : 0 < g)
    (hconv : Summable (fun α ↦ c α * (g : ℂ) ^ (∑ i, α i))) :
    ∃ G > 0,
      (∀ α, 0 < majorantCoeff n G g α ∧ ‖c α‖ < majorantCoeff n G g α) ∧
      (∀ ψ : Fin n → ℂ, ∑ i : Fin n, ‖ψ i‖ < g →
        Summable (fun α ↦ ‖c α * ∏ i, ψ i ^ α i‖) ∧
        Summable (fun α ↦ c α * ∏ i, ψ i ^ α i) ∧
        ‖∑' α, c α * ∏ i, ψ i ^ α i‖ ≤ G / (1 - (∑ i, ‖ψ i‖) / g)) := by
  have htend : Tendsto (fun α ↦ ‖c α * (g : ℂ) ^ (∑ i, α i)‖) cofinite (𝓝 0) := by
    simpa using hconv.tendsto_cofinite_zero.norm
  have hfin : {α : Fin n → ℕ | 1 ≤ ‖c α * (g : ℂ) ^ (∑ i, α i)‖}.Finite := by
    have hev : ∀ᶠ α in cofinite, ‖c α * (g : ℂ) ^ (∑ i, α i)‖ < 1 :=
      htend.eventually (gt_mem_nhds one_pos)
    simpa [Filter.eventually_cofinite, not_lt] using hev
  let S : Finset (Fin n → ℕ) := hfin.toFinset
  let G : ℝ := 2 + ∑ α ∈ S, ‖c α * (g : ℂ) ^ (∑ i, α i)‖
  have hGpos : 0 < G := by
    have : 0 ≤ ∑ α ∈ S, ‖c α * (g : ℂ) ^ (∑ i, α i)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    linarith
  have hbound : ∀ α, ‖c α‖ * g ^ (∑ i, α i) < G := by
    intro α
    have heq : ‖c α * (g : ℂ) ^ (∑ i, α i)‖ = ‖c α‖ * g ^ (∑ i, α i) := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hg.le]
    rw [← heq]
    by_cases hα : α ∈ S
    · have hle : ‖c α * (g : ℂ) ^ (∑ i, α i)‖ ≤ ∑ β ∈ S, ‖c β * (g : ℂ) ^ (∑ i, β i)‖ :=
        Finset.single_le_sum (f := fun β ↦ ‖c β * (g : ℂ) ^ (∑ i, β i)‖)
          (fun _ _ ↦ norm_nonneg _) hα
      linarith
    · have hlt : ‖c α * (g : ℂ) ^ (∑ i, α i)‖ < 1 := by
        by_contra h
        push Not at h
        exact hα (hfin.mem_toFinset.mpr h)
      have hnn : 0 ≤ ∑ β ∈ S, ‖c β * (g : ℂ) ^ (∑ i, β i)‖ :=
        Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      linarith
  have hcoeff : ∀ α, 0 < majorantCoeff n G g α ∧ ‖c α‖ < majorantCoeff n G g α := by
    intro α
    refine ⟨majorantCoeff_pos hGpos hg α, ?_⟩
    have hgp : (0 : ℝ) < g ^ (∑ i, α i) := pow_pos hg _
    have h1 : ‖c α‖ < G / g ^ (∑ i, α i) := (lt_div_iff₀ hgp).mpr (hbound α)
    exact h1.trans_le (div_pow_le_majorantCoeff hGpos.le hg α)
  refine ⟨G, hGpos, hcoeff, ?_⟩
  intro ψ hψ
  let r : Fin n → ℝ := fun i ↦ ‖ψ i‖
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i ↦ norm_nonneg _
  have hratio_lt : (∑ i, r i) / g < 1 := (div_lt_one hg).mpr hψ
  have hratio_nonneg : 0 ≤ (∑ i, r i) / g :=
    div_nonneg (Finset.sum_nonneg fun i _ ↦ hr_nonneg i) hg.le
  have hgeom : HasSum (fun k : ℕ ↦ G * ((∑ i, r i) / g) ^ k) (G / (1 - (∑ i, r i) / g)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hratio_nonneg hratio_lt).mul_left G
  have hhom : HasSum
      (fun k : ℕ ↦ ∑ α ∈ Finset.piAntidiag Finset.univ k,
        majorantCoeff n G g α * ∏ i : Fin n, r i ^ α i)
      (G / (1 - (∑ i, r i) / g)) := by
    refine hgeom.congr_fun fun k ↦ ?_
    rw [← majorant_homogeneous_expansion_real, div_pow]
    ring
  have hmaj_sum := summable_multiindex_of_homogeneous
    (f := fun α ↦ majorantCoeff n G g α * ∏ i : Fin n, r i ^ α i)
    (fun α ↦ mul_nonneg (majorantCoeff_pos hGpos hg α).le
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr_nonneg i) _))
    hhom.summable
  have hdom : ∀ α, ‖c α * ∏ i, ψ i ^ α i‖ ≤ majorantCoeff n G g α * ∏ i, r i ^ α i := by
    intro α
    rw [norm_mul, norm_prod]
    simp_rw [norm_pow]
    exact mul_le_mul_of_nonneg_right (hcoeff α).2.le
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hr_nonneg i) _)
  have habs : Summable (fun α ↦ ‖c α * ∏ i, ψ i ^ α i‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hdom hmaj_sum.1
  have hsum : Summable (fun α ↦ c α * ∏ i, ψ i ^ α i) := habs.of_norm
  refine ⟨habs, hsum, ?_⟩
  calc ‖∑' α, c α * ∏ i, ψ i ^ α i‖
      ≤ ∑' α, ‖c α * ∏ i, ψ i ^ α i‖ := norm_tsum_le_tsum_norm habs
    _ ≤ ∑' α, majorantCoeff n G g α * ∏ i, r i ^ α i :=
        habs.tsum_le_tsum hdom hmaj_sum.1
    _ = ∑' k : ℕ, ∑ α ∈ Finset.piAntidiag Finset.univ k,
        majorantCoeff n G g α * ∏ i, r i ^ α i := hmaj_sum.2
    _ = G / (1 - (∑ i, r i) / g) := hhom.tsum_eq

/-- **Second geometric majorant on § I, p. 8 (for initial data vanishing at $0$).**
If a power series $\sum_\alpha c_\alpha x_1^{\alpha_1} \cdots x_r^{\alpha_r}$ vanishes at
$x_1 = \cdots = x_r = 0$ (i.e. $c_0 = 0$) and converges at $x_1 = \cdots = x_r = \rho > 0$,
then there exists $g' > 0$ such that the expansion of
$$\psi(x_1, \ldots, x_r)_0 = \frac{g'(x_1 + \cdots + x_r)}{1 - \frac{x_1 + \cdots + x_r}{\rho}}
  = \sum_{k=1}^\infty \frac{g'}{\rho^{k-1}}(x_1 + \cdots + x_r)^k$$
has constant term $0 = c_0$ and every non-constant coefficient strictly positive and strictly
greater than `‖c α‖`. -/
theorem cauchy_kovalevskaya_initial_majorant {r : ℕ} (c : (Fin r → ℕ) → ℂ) {ρ : ℝ} (hρ : 0 < ρ)
    (hc0 : c 0 = 0) (hconv : Summable (fun α ↦ c α * (ρ : ℂ) ^ (∑ i, α i))) :
    ∃ g' > 0, c 0 = 0 ∧ ∀ α, α ≠ 0 →
      ‖c α‖ < g' * (Nat.multinomial Finset.univ α : ℝ) / ρ ^ (∑ i, α i - 1) := by
  obtain ⟨G, hGpos, hcoeff, -⟩ := cauchy_kovalevskaya_majorant c hρ hconv
  refine ⟨G / ρ, div_pos hGpos hρ, hc0, fun α hα ↦ ?_⟩
  have hsum_pos : 1 ≤ ∑ i : Fin r, α i := by
    by_contra h
    push Not at h
    have h0 : ∑ i : Fin r, α i = 0 := Nat.lt_one_iff.mp h
    have hall : ∀ i : Fin r, α i = 0 := fun i ↦
      (Finset.sum_eq_zero_iff.mp h0) i (Finset.mem_univ i)
    exact hα (funext hall)
  have hlt := (hcoeff α).2
  unfold majorantCoeff at hlt
  have hpow : ρ ^ (∑ i, α i) = ρ * ρ ^ (∑ i, α i - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hsum_pos, pow_succ']
  rw [hpow] at hlt
  calc ‖c α‖ < G * (Nat.multinomial Finset.univ α : ℝ) / (ρ * ρ ^ (∑ i, α i - 1)) := hlt
    _ = G / ρ * (Nat.multinomial Finset.univ α : ℝ) / ρ ^ (∑ i, α i - 1) := by ring

/-- Coefficientwise majorization of formal power series (§ I, p. 7): every coefficient of `B` is
nonnegative and at least the norm of the corresponding coefficient of `A`. -/
def Majorizes {n : ℕ} (A : (Fin n → ℕ) → ℂ) (B : (Fin n → ℕ) → ℝ) : Prop :=
  ∀ α, 0 ≤ B α ∧ ‖A α‖ ≤ B α

/-- Cauchy product of multivariate formal power series. -/
def formalMul {n : ℕ} {R : Type*} [Semiring R] (A B : (Fin n → ℕ) → R) (α : Fin n → ℕ) : R :=
  ∑ β ∈ Fintype.piFinset (fun i ↦ Finset.range (α i + 1)), A β * B (α - β)

/-- Formal partial derivative with respect to the `i`-th variable. -/
def formalPartialDeriv {n : ℕ} {R : Type*} [Semiring R] (i : Fin n)
    (A : (Fin n → ℕ) → R) (α : Fin n → ℕ) : R :=
  ((α i + 1 : ℕ) : R) * A (Function.update α i (α i + 1))

/-- Preservation of majorization under addition (§ I, p. 7). -/
theorem majorizes_add {n : ℕ} {A₁ A₂ : (Fin n → ℕ) → ℂ} {B₁ B₂ : (Fin n → ℕ) → ℝ}
    (h₁ : Majorizes A₁ B₁) (h₂ : Majorizes A₂ B₂) :
    Majorizes (fun α ↦ A₁ α + A₂ α) (fun α ↦ B₁ α + B₂ α) := fun α ↦
  ⟨add_nonneg (h₁ α).1 (h₂ α).1, (norm_add_le _ _).trans (add_le_add (h₁ α).2 (h₂ α).2)⟩

/-- Preservation of majorization under Cauchy multiplication (§ I, p. 7). -/
theorem majorizes_mul {n : ℕ} {A₁ A₂ : (Fin n → ℕ) → ℂ} {B₁ B₂ : (Fin n → ℕ) → ℝ}
    (h₁ : Majorizes A₁ B₁) (h₂ : Majorizes A₂ B₂) :
    Majorizes (formalMul A₁ A₂) (formalMul B₁ B₂) := by
  intro α
  unfold formalMul
  refine ⟨Finset.sum_nonneg fun β _ ↦ mul_nonneg (h₁ β).1 (h₂ _).1, ?_⟩
  calc ‖∑ β ∈ Fintype.piFinset (fun i ↦ Finset.range (α i + 1)), A₁ β * A₂ (α - β)‖
      ≤ ∑ β ∈ Fintype.piFinset (fun i ↦ Finset.range (α i + 1)), ‖A₁ β * A₂ (α - β)‖ :=
        norm_sum_le _ _
    _ = ∑ β ∈ Fintype.piFinset (fun i ↦ Finset.range (α i + 1)), ‖A₁ β‖ * ‖A₂ (α - β)‖ := by
        simp_rw [norm_mul]
    _ ≤ ∑ β ∈ Fintype.piFinset (fun i ↦ Finset.range (α i + 1)), B₁ β * B₂ (α - β) :=
        Finset.sum_le_sum fun β _ ↦
          mul_le_mul (h₁ β).2 (h₂ _).2 (norm_nonneg _) (h₁ β).1

/-- Preservation of majorization under partial differentiation (§ I, p. 7). -/
theorem majorizes_partialDeriv {n : ℕ} {A : (Fin n → ℕ) → ℂ} {B : (Fin n → ℕ) → ℝ}
    (i : Fin n) (h : Majorizes A B) :
    Majorizes (formalPartialDeriv i A) (formalPartialDeriv i B) := by
  intro α
  unfold formalPartialDeriv
  have hc : (0 : ℝ) ≤ (α i + 1 : ℕ) := Nat.cast_nonneg _
  refine ⟨mul_nonneg hc (h _).1, ?_⟩
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h _).2 hc

/-- Kovalevskaya's explicit algebraic solution (§ I, p. 9) to the reduced majorant PDE (6.):
$$\psi(x, y) = \frac{1 - (1 - b) y - a x - \sqrt{(1 - (1 + b) y - a x)^2 - 4 a b x}}{2(1 - y)}.$$ -/
noncomputable def majorantSol (a b x y : ℝ) : ℝ :=
  (1 - (1 - b) * y - a * x - Real.sqrt ((1 - (1 + b) * y - a * x) ^ 2 - 4 * a * b * x)) /
    (2 * (1 - y))

/-- Initial condition at $x = 0$ (§ I, p. 9): $\psi(0, y) = \frac{by}{1 - y}$ for
$y < 1$ and $(1 + b) y \le 1$. -/
theorem majorantSol_initial {a b y : ℝ} (hy : y < 1) (hby : (1 + b) * y ≤ 1) :
    majorantSol a b 0 y = b * y / (1 - y) := by
  unfold majorantSol
  have h2 : (1 - (1 + b) * y - a * 0) ^ 2 - 4 * a * b * 0 = (1 - (1 + b) * y) ^ 2 := by ring
  rw [h2, Real.sqrt_sq (by linarith)]
  have hne : 1 - y ≠ 0 := by linarith
  field_simp
  ring

/-- Kovalevskaya's implicit relation (§ I, p. 9):
$$(b + \psi)((1 - \psi) y + a x) = (1 - \psi) \psi,$$
i.e. $(1 - \psi) y + a x = \frac{1 - \psi}{b + \psi} \psi$ whenever $b + \psi \ne 0$. -/
theorem majorantSol_implicit {a b x y : ℝ} (hy : y ≠ 1)
    (hD : 0 ≤ (1 - (1 + b) * y - a * x) ^ 2 - 4 * a * b * x) :
    (b + majorantSol a b x y) * ((1 - majorantSol a b x y) * y + a * x) =
      (1 - majorantSol a b x y) * majorantSol a b x y := by
  unfold majorantSol
  set D := (1 - (1 + b) * y - a * x) ^ 2 - 4 * a * b * x
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  field_simp [h1y]
  linear_combination (1 - y) * hsq

/-- **Kovalevskaya's Majorant PDE (Eq. (6.), § I, p. 9).**
On the open region where $y \ne 1$, the discriminant $D = (1 - (1 + b) y - a x)^2 - 4 a b x > 0$,
and $1 - \psi(x, y) \ne 0$, the explicit branch $\psi(x, y) = \mathrm{majorantSol}(a, b, x, y)$
satisfies
$$\frac{\partial \psi}{\partial x} = \frac{a}{1 - \psi} \frac{\partial \psi}{\partial y}.$$ -/
theorem majorantSol_pde {a b x y : ℝ} (hy : y ≠ 1)
    (hD : 0 < (1 - (1 + b) * y - a * x) ^ 2 - 4 * a * b * x)
    (h1ψ : 1 - majorantSol a b x y ≠ 0) :
    deriv (fun t ↦ majorantSol a b t y) x =
      a / (1 - majorantSol a b x y) * deriv (fun s ↦ majorantSol a b x s) y := by
  set D := (1 - (1 + b) * y - a * x) ^ 2 - 4 * a * b * x
  set A := 1 - (1 + b) * y - a * x
  set ψ := majorantSol a b x y
  have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have hDne : D ≠ 0 := hD.ne'
  have hsD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD.le
  -- Compute ∂ψ/∂x via HasDerivAt
  have hAx : HasDerivAt (fun t : ℝ ↦ 1 - (1 + b) * y - a * t) (-a) x := by
    have := ((hasDerivAt_id x).const_mul a).const_sub (1 - (1 + b) * y)
    simpa [mul_one] using this
  have hDx : HasDerivAt (fun t : ℝ ↦ (1 - (1 + b) * y - a * t) ^ 2 - 4 * a * b * t)
      (2 * A * (-a) - 4 * a * b) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 - (1 + b) * y - a * t) ^ 2) (2 * A * (-a)) x := by
      have hp := HasDerivAt.fun_pow hAx 2
      simpa [A, pow_one, mul_assoc] using hp
    have h2 : HasDerivAt (fun t : ℝ ↦ 4 * a * b * t) (4 * a * b) x := by
      simpa [mul_one] using (hasDerivAt_id x).const_mul (4 * a * b)
    exact h1.sub h2
  have hψx : HasDerivAt (fun t : ℝ ↦ majorantSol a b t y)
      ((-a - (2 * A * (-a) - 4 * a * b) / (2 * Real.sqrt D)) / (2 * (1 - y))) x := by
    unfold majorantSol
    have hnum1 : HasDerivAt (fun t : ℝ ↦ 1 - (1 - b) * y - a * t) (-a) x := by
      simpa [mul_one] using ((hasDerivAt_id x).const_mul a).const_sub (1 - (1 - b) * y)
    exact (hnum1.sub (HasDerivAt.sqrt hDx hDne)).div_const (2 * (1 - y))
  -- Compute ∂ψ/∂y via HasDerivAt
  have hAy : HasDerivAt (fun s : ℝ ↦ 1 - (1 + b) * s - a * x) (-(1 + b)) y := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (1 + b) * s) (-(1 + b)) y := by
      simpa [mul_one] using ((hasDerivAt_id y).const_mul (1 + b)).const_sub 1
    simpa using h1.sub_const (a * x)
  have hDy : HasDerivAt (fun s : ℝ ↦ (1 - (1 + b) * s - a * x) ^ 2 - 4 * a * b * x)
      (2 * A * (-(1 + b))) y := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 - (1 + b) * s - a * x) ^ 2) (2 * A * (-(1 + b))) y := by
      have hp := HasDerivAt.fun_pow hAy 2
      simpa [A, pow_one, mul_assoc] using hp
    simpa using h1.sub_const (4 * a * b * x)
  have hψy : HasDerivAt (fun s : ℝ ↦ majorantSol a b x s)
      (((-(1 - b) - (2 * A * (-(1 + b))) / (2 * Real.sqrt D)) * (2 * (1 - y)) -
        (1 - (1 - b) * y - a * x - Real.sqrt D) * (-2)) / (2 * (1 - y)) ^ 2) y := by
    unfold majorantSol
    have hnum1 : HasDerivAt (fun s : ℝ ↦ 1 - (1 - b) * s - a * x) (-(1 - b)) y := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - (1 - b) * s) (-(1 - b)) y := by
        simpa [mul_one] using ((hasDerivAt_id y).const_mul (1 - b)).const_sub 1
      simpa using h1.sub_const (a * x)
    have hden : HasDerivAt (fun s : ℝ ↦ 2 * (1 - s)) (-2) y := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) y := by
        simpa using (hasDerivAt_id y).const_sub 1
      simpa using h1.const_mul 2
    exact (hnum1.sub (HasDerivAt.sqrt hDy hDne)).div hden (mul_ne_zero two_ne_zero h1y)
  have hψeq : ψ = (1 - (1 - b) * y - a * x - Real.sqrt D) / (2 * (1 - y)) := rfl
  have hAeq : A = 1 - (1 + b) * y - a * x := rfl
  -- Establish Kovalevskaya's clean derivative identities:
  --   √D * ψ_x = a * (b + ψ)  and  √D * ψ_y = (1 - ψ) * (b + ψ).
  have hrel_x : Real.sqrt D * deriv (fun t ↦ majorantSol a b t y) x = a * (b + ψ) := by
    rw [hψx.deriv, hψeq, hAeq]
    field_simp [h1y, hsD]
    ring
  have hrel_y : Real.sqrt D * deriv (fun s ↦ majorantSol a b x s) y = (1 - ψ) * (b + ψ) := by
    rw [hψy.deriv, hψeq, hAeq]
    field_simp [h1y, hsD]
    linear_combination -hsq
  have h1ψ' : 1 - ψ ≠ 0 := h1ψ
  apply mul_left_cancel₀ hsD
  calc Real.sqrt D * deriv (fun t ↦ majorantSol a b t y) x
      = a * (b + ψ) := hrel_x
    _ = a / (1 - ψ) * ((1 - ψ) * (b + ψ)) := by field_simp [h1ψ']
    _ = a / (1 - ψ) * (Real.sqrt D * deriv (fun s ↦ majorantSol a b x s) y) := by rw [hrel_y]
    _ = Real.sqrt D * (a / (1 - ψ) * deriv (fun s ↦ majorantSol a b x s) y) := by ring


/-!
## Part 2: Kovalevskaya's Heat Equation Counterexample (§ III, pp. 22–24)
-/

/-- A bivariate formal power series $\varphi(x, y) = \sum_{m, k} a_{m, k} x^m y^k$ satisfies the
heat equation $\frac{\partial \varphi}{\partial x} = \frac{\partial^2 \varphi}{\partial y^2}$
(§ III, p. 22) formally iff its coefficients satisfy the recurrence
$$(m + 1) a_{m+1, k} = (k + 2)(k + 1) a_{m, k+2} \quad (\forall m, k \in \mathbb{N}).$$ -/
def IsFormalHeatSolution (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ m k : ℕ, ((m + 1 : ℕ) : ℂ) * a (m + 1) k =
    ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * a m (k + 2)

/-- **Uniqueness and closed form of formal heat-equation solutions (§ III, p. 22).**
Every formal power-series solution $\sum_{m,k} a_{m,k} x^m y^k$ of
$\partial_x \varphi = \partial_y^2 \varphi$ is uniquely determined by its initial datum
$a_{0, k}$ at $x = 0$:
$$a_{m, k} = \frac{(k + 2m)!}{k! \, m!} \, a_{0, k + 2m}.$$ -/
theorem formal_heat_solution_unique {a : ℕ → ℕ → ℂ} (ha : IsFormalHeatSolution a) :
    ∀ m k : ℕ, a m k = (((k + 2 * m).factorial : ℂ) /
      ((k.factorial : ℂ) * (m.factorial : ℂ))) * a 0 (k + 2 * m) := by
  intro m
  induction m with
  | zero =>
    intro k
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    simp [div_self hkf]
  | succ m ih =>
    intro k
    have hrec := ha m k
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    have h1 : a (m + 1) k = (((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) / ((m + 1 : ℕ) : ℂ)) *
        a m (k + 2) := by
      field_simp [hm1]
      linear_combination hrec
    rw [h1, ih (k + 2)]
    have hidx : k + 2 + 2 * m = k + 2 * (m + 1) := by omega
    rw [hidx]
    have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmf : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hk1 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hk2ne : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero (k + 1))
    have hk2 : ((k + 2).factorial : ℂ) =
        ((k + 2 : ℕ) : ℂ) * ((k + 1 : ℕ) : ℂ) * (k.factorial : ℂ) := by
      have : (k + 2).factorial = (k + 2) * (k + 1) * k.factorial := by
        simp [Nat.factorial_succ, mul_assoc]
      exact_mod_cast this
    have hm1f : ((m + 1).factorial : ℂ) = ((m + 1 : ℕ) : ℂ) * (m.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ m
    rw [hk2, hm1f]
    field_simp [hkf, hmf, hm1, hk1, hk2ne]

/-- Specialization of `formal_heat_solution_unique` to Kovalevskaya's initial datum
$\varphi_0(y) = \frac{1}{1 - y} = \sum_{k=0}^\infty y^k$ (i.e. $a_{0, k} = 1$ for all $k$).
In particular, at $y = 0$, the coefficient of $x^m$ is $\frac{(2m)!}{m!}$ (§ III, p. 22). -/
theorem formal_heat_solution_geometric {a : ℕ → ℕ → ℂ} (ha : IsFormalHeatSolution a)
    (h0 : ∀ k, a 0 k = 1) :
    (∀ m k, a m k = ((k + 2 * m).factorial : ℂ) / ((k.factorial : ℂ) * (m.factorial : ℂ))) ∧
    (∀ m, a m 0 = ((2 * m).factorial : ℂ) / (m.factorial : ℂ)) := by
  have h := fun m k ↦ by simpa [h0] using formal_heat_solution_unique ha m k
  refine ⟨h, fun m ↦ ?_⟩
  simpa using h m 0

/-- **Derivative formula on § III, p. 22:** for every $n \in \mathbb{N}$ and $y \ne 1$,
$$\frac{d^n}{dy^n}\left(\frac{1}{1 - y}\right) = \frac{n!}{(1 - y)^{n+1}}.$$ -/
theorem iteratedDeriv_inv_one_sub (n : ℕ) {y : ℂ} (hy : y ≠ 1) :
    iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹) y = (n.factorial : ℂ) / (1 - y) ^ (n + 1) := by
  induction n generalizing y with
  | zero =>
    simp [div_eq_mul_inv]
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hEq : iteratedDeriv n (fun z : ℂ ↦ (1 - z)⁻¹) =ᶠ[𝓝 y]
        fun z : ℂ ↦ (n.factorial : ℂ) / (1 - z) ^ (n + 1) := by
      have hopen : IsOpen {z : ℂ | z ≠ 1} := isOpen_ne
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact ih hz
    rw [hEq.deriv_eq]
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy.symm
    have hsub : HasDerivAt (fun z : ℂ ↦ 1 - z) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub (1 : ℂ)
    have hpow : HasDerivAt (fun z : ℂ ↦ (1 - z) ^ (n + 1))
        (((n + 1 : ℕ) : ℂ) * (1 - y) ^ n * (-1)) y :=
      HasDerivAt.fun_pow hsub (n + 1)
    have hdiv : HasDerivAt (fun z : ℂ ↦ (n.factorial : ℂ) / (1 - z) ^ (n + 1))
        ((0 * (1 - y) ^ (n + 1) - (n.factorial : ℂ) * (((n + 1 : ℕ) : ℂ) * (1 - y) ^ n * (-1))) /
          ((1 - y) ^ (n + 1)) ^ 2) y :=
      (hasDerivAt_const y (n.factorial : ℂ)).div hpow (pow_ne_zero _ h1y)
    rw [hdiv.deriv]
    have hfact : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
      exact_mod_cast Nat.factorial_succ n
    rw [hfact]
    field_simp [h1y]
    ring

/-- **Kovalevskaya's explicit heat-series term (§ III, p. 22):**
substituting $\varphi_0(y) = \frac{1}{1 - y}$ into
$\sum_{\nu=0}^\infty \frac{d^{2\nu} \varphi_0(y)}{dy^{2\nu}} \frac{x^\nu}{\nu!}$ gives
$$\frac{(2\nu)!}{\nu!} \frac{x^\nu}{(1 - y)^{2\nu + 1}}.$$ -/
theorem heat_series_geometric_term (ν : ℕ) (x : ℂ) {y : ℂ} (hy : y ≠ 1) :
    iteratedDeriv (2 * ν) (fun z : ℂ ↦ (1 - z)⁻¹) y * (x ^ ν / (ν.factorial : ℂ)) =
      (((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) * (x ^ ν / (1 - y) ^ (2 * ν + 1)) := by
  rw [iteratedDeriv_inv_one_sub (2 * ν) hy]
  ring

/-- Elementary factorial growth bound: for every $\nu \in \mathbb{N}$,
$(\nu!)^2 \le (2\nu)!$, and in fact $\nu! \le (2\nu)! / \nu!$. -/
lemma factorial_sq_le_two_mul_factorial (ν : ℕ) :
    ν.factorial * ν.factorial ≤ (2 * ν).factorial := by
  induction ν with
  | zero => simp
  | succ ν ih =>
    have h1 : (2 * (ν + 1)).factorial = (2 * ν + 2) * (2 * ν + 1) * (2 * ν).factorial := by
      have : 2 * (ν + 1) = (2 * ν + 1) + 1 := by omega
      rw [this, Nat.factorial_succ, Nat.factorial_succ]
      ring
    rw [h1, Nat.factorial_succ]
    calc (ν + 1) * ν.factorial * ((ν + 1) * ν.factorial)
        = (ν + 1) * (ν + 1) * (ν.factorial * ν.factorial) := by ring
      _ ≤ (2 * ν + 2) * (2 * ν + 1) * (2 * ν).factorial := by
          gcongr <;> omega

/-- For every $C > 0$, $\nu! \cdot C^\nu \to +\infty$. -/
lemma tendsto_factorial_mul_pow_atTop {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ν : ℕ ↦ (ν.factorial : ℝ) * C ^ ν) atTop atTop := by
  have hzero : Tendsto (fun ν : ℕ ↦ (C⁻¹) ^ ν / (ν.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial C⁻¹).tendsto_atTop_zero
  have hpos : ∀ ν : ℕ, 0 < (C⁻¹) ^ ν / (ν.factorial : ℝ) := fun ν ↦
    div_pos (pow_pos (inv_pos.mpr hC) ν) (Nat.cast_pos.mpr (Nat.factorial_pos ν))
  have hinv := (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzero
    (Eventually.of_forall fun ν ↦ hpos ν)).inv_tendsto_nhdsGT_zero
  refine hinv.congr fun ν ↦ ?_
  simp [inv_div, inv_pow, div_inv_eq_mul]

/-- For every $C > 0$, the sequence $\frac{(2\nu)!}{\nu!} C^\nu$ tends to $+\infty$. -/
lemma tendsto_two_mul_factorial_div_factorial_mul_pow {C : ℝ} (hC : 0 < C) :
    Tendsto (fun ν : ℕ ↦ ((2 * ν).factorial : ℝ) / (ν.factorial : ℝ) * C ^ ν)
      atTop atTop := by
  have hge : ∀ ν : ℕ, (ν.factorial : ℝ) * C ^ ν ≤
      ((2 * ν).factorial : ℝ) / (ν.factorial : ℝ) * C ^ ν := by
    intro ν
    have hnf : (0 : ℝ) < (ν.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ν)
    have hle : (ν.factorial : ℝ) ≤ ((2 * ν).factorial : ℝ) / (ν.factorial : ℝ) := by
      rw [le_div_iff₀ hnf]
      exact_mod_cast factorial_sq_le_two_mul_factorial ν
    exact mul_le_mul_of_nonneg_right hle (pow_nonneg hC.le ν)
  exact tendsto_atTop_mono hge (tendsto_factorial_mul_pow_atTop hC)

/-- **Kovalevskaya's Heat-Equation Counterexample (§ III, p. 22).**
For every $x \ne 0$ and every $y \ne 1$, the formal power-series solution
$$\sum_{\nu=0}^\infty \frac{(2\nu)!}{\nu!} \frac{x^\nu}{(1 - y)^{2\nu + 1}}$$
to $\frac{\partial \varphi}{\partial x} = \frac{\partial^2 \varphi}{\partial y^2}$ with analytic
initial datum $\varphi_0(y) = \frac{1}{1 - y}$ has general term tending to $\infty$ in modulus,
and therefore **diverges** (`¬ Summable`), no matter how small $x$ and $y$ are taken. -/
theorem heat_series_geometric_not_summable {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 1) :
    ¬ Summable (fun ν : ℕ ↦
      (((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) * (x ^ ν / (1 - y) ^ (2 * ν + 1))) := by
  intro hsum
  have hzero : Tendsto (fun ν : ℕ ↦
      ‖(((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) * (x ^ ν / (1 - y) ^ (2 * ν + 1))‖)
      atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have h1y : 0 < ‖1 - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
  have hC : 0 < ‖x‖ / ‖1 - y‖ ^ 2 := div_pos (norm_pos_iff.mpr hx) (pow_pos h1y 2)
  have hinf : Tendsto (fun ν : ℕ ↦
      ((2 * ν).factorial : ℝ) / (ν.factorial : ℝ) * (‖x‖ / ‖1 - y‖ ^ 2) ^ ν * ‖1 - y‖⁻¹)
      atTop atTop :=
    (tendsto_two_mul_factorial_div_factorial_mul_pow hC).atTop_mul_const (inv_pos.mpr h1y)
  have heq : (fun ν : ℕ ↦
      ‖(((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) * (x ^ ν / (1 - y) ^ (2 * ν + 1))‖) =
      (fun ν : ℕ ↦
      ((2 * ν).factorial : ℝ) / (ν.factorial : ℝ) * (‖x‖ / ‖1 - y‖ ^ 2) ^ ν * ‖1 - y‖⁻¹) := by
    ext ν
    rw [norm_mul, norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      norm_pow, norm_pow, div_pow, ← pow_mul, pow_succ]
    ring
  rw [heq] at hzero
  have hlt : ∀ᶠ ν in atTop,
      ((2 * ν).factorial : ℝ) / (ν.factorial : ℝ) * (‖x‖ / ‖1 - y‖ ^ 2) ^ ν * ‖1 - y‖⁻¹ < 1 :=
    hzero.eventually (gt_mem_nhds one_pos)
  have hgt : ∀ᶠ ν in atTop,
      1 ≤ ((2 * ν).factorial : ℝ) / (ν.factorial : ℝ) * (‖x‖ / ‖1 - y‖ ^ 2) ^ ν * ‖1 - y‖⁻¹ :=
    hinf.eventually (eventually_ge_atTop 1)
  obtain ⟨ν, h1, h2⟩ := (hlt.and hgt).exists
  linarith

/-- **Kovalevskaya's necessary coefficient bounds for analytic heat-equation solutions
(§ III, pp. 23–24).**
If $a_{m, k}$ is a formal heat-equation solution whose Cauchy data on $y = 0$,
$\varphi^{(0)}(x) = \sum_\nu c_\nu x^\nu$ ($c_\nu = a_{\nu, 0}$) and
$\varphi^{(1)}(x) = \sum_\nu c'_\nu x^\nu$ ($c'_\nu = a_{\nu, 1}$), satisfy the Cauchy bounds
$\|c_\nu\| \rho^\nu \le g$ and $\|c'_\nu\| \rho^\nu \le g$ ($g > 0, \rho > 0$), then the initial
datum $\varphi_0(y) = \sum_k a_{0, k} y^k$ at $x = 0$ satisfies:
1. $a_{0, 2\nu} = \frac{\nu!}{(2\nu)!} a_{\nu, 0}$ and
   $a_{0, 2\nu+1} = \frac{\nu!}{(2\nu+1)!} a_{\nu, 1}$ (p. 23);
2. $\|a_{0, 2\nu}\| \le \frac{\nu!}{(2\nu)!} g \rho^{-\nu}$ and
   $\|a_{0, 2\nu+1}\| \le \frac{\nu!}{(2\nu+1)!} g \rho^{-\nu}$ (pp. 23–24). -/
theorem heat_necessary_coeff_bound {a : ℕ → ℕ → ℂ} (ha : IsFormalHeatSolution a)
    {g ρ : ℝ} (hρ : 0 < ρ)
    (hc0 : ∀ ν, ‖a ν 0‖ * ρ ^ ν ≤ g) (hc1 : ∀ ν, ‖a ν 1‖ * ρ ^ ν ≤ g) :
    (∀ ν, a 0 (2 * ν) = ((ν.factorial : ℂ) / ((2 * ν).factorial : ℂ)) * a ν 0) ∧
    (∀ ν, a 0 (2 * ν + 1) = ((ν.factorial : ℂ) / ((2 * ν + 1).factorial : ℂ)) * a ν 1) ∧
    (∀ ν, ‖a 0 (2 * ν)‖ ≤ (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * g / ρ ^ ν) ∧
    (∀ ν, ‖a 0 (2 * ν + 1)‖ ≤ (ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) * g / ρ ^ ν) := by
  have heven : ∀ ν, a 0 (2 * ν) = ((ν.factorial : ℂ) / ((2 * ν).factorial : ℂ)) * a ν 0 := by
    intro ν
    have h := formal_heat_solution_unique ha ν 0
    simp only [zero_add, Nat.factorial_zero, Nat.cast_one, one_mul] at h
    have h2ν : ((2 * ν).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hν : (ν.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [h]
    field_simp [h2ν, hν]
  have hodd : ∀ ν, a 0 (2 * ν + 1) =
      ((ν.factorial : ℂ) / ((2 * ν + 1).factorial : ℂ)) * a ν 1 := by
    intro ν
    have h := formal_heat_solution_unique ha ν 1
    have hidx : 1 + 2 * ν = 2 * ν + 1 := by omega
    rw [hidx] at h
    simp only [Nat.factorial_one, Nat.cast_one, one_mul] at h
    have h2ν1 : ((2 * ν + 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hν : (ν.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [h]
    field_simp [h2ν1, hν]
  refine ⟨heven, hodd, fun ν ↦ ?_, fun ν ↦ ?_⟩
  · rw [heven ν, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hle : ‖a ν 0‖ ≤ g / ρ ^ ν := (le_div_iff₀ (pow_pos hρ ν)).mpr (hc0 ν)
    have hnn : 0 ≤ (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) := by positivity
    calc (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * ‖a ν 0‖
        ≤ (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * (g / ρ ^ ν) :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * g / ρ ^ ν := by ring
  · rw [hodd ν, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast]
    have hle : ‖a ν 1‖ ≤ g / ρ ^ ν := (le_div_iff₀ (pow_pos hρ ν)).mpr (hc1 ν)
    have hnn : 0 ≤ (ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) := by positivity
    calc (ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) * ‖a ν 1‖
        ≤ (ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) * (g / ρ ^ ν) :=
          mul_le_mul_of_nonneg_left hle hnn
      _ = (ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) * g / ρ ^ ν := by ring

/-- **Consequence on § III, p. 24: $\varphi_0(y)$ must be an entire function.**
If a formal heat-equation solution has convergent Cauchy data on $y = 0$ (i.e. satisfies the
bounds of `heat_necessary_coeff_bound`), then the initial datum $\sum_{k=0}^\infty a_{0, k} y^k$
converges for *every* $y \in \mathbb{C}$ (infinite radius of convergence). In particular, no
initial datum with a bounded domain of convergence (such as $\frac{1}{1-y}$) can yield a
convergent solution. -/
theorem heat_initial_data_entire {a : ℕ → ℕ → ℂ} (ha : IsFormalHeatSolution a)
    {g ρ : ℝ} (hg : 0 < g) (hρ : 0 < ρ)
    (hc0 : ∀ ν, ‖a ν 0‖ * ρ ^ ν ≤ g) (hc1 : ∀ ν, ‖a ν 1‖ * ρ ^ ν ≤ g) :
    ∀ y : ℂ, Summable (fun k : ℕ ↦ a 0 k * y ^ k) := by
  classical
  intro y
  obtain ⟨-, -, hbe, hbo⟩ := heat_necessary_coeff_bound ha hρ hc0 hc1
  have heven : Summable (fun ν : ℕ ↦ a 0 (2 * ν) * y ^ (2 * ν)) := by
    apply Summable.of_norm_bounded (g := fun ν : ℕ ↦ g * ((‖y‖ ^ 2 / ρ) ^ ν / (ν.factorial : ℝ)))
    · exact (Real.summable_pow_div_factorial (‖y‖ ^ 2 / ρ)).mul_left g
    · intro ν
      rw [norm_mul, norm_pow]
      have hfac : (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) ≤ (ν.factorial : ℝ)⁻¹ := by
        have hnf : (0 : ℝ) < (ν.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ν)
        have h2f : (0 : ℝ) < ((2 * ν).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_le_iff₀ h2f, inv_mul_eq_div, le_div_iff₀ hnf]
        exact_mod_cast factorial_sq_le_two_mul_factorial ν
      calc ‖a 0 (2 * ν)‖ * ‖y‖ ^ (2 * ν)
          ≤ ((ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * g / ρ ^ ν) * ‖y‖ ^ (2 * ν) :=
            mul_le_mul_of_nonneg_right (hbe ν) (pow_nonneg (norm_nonneg y) _)
        _ ≤ ((ν.factorial : ℝ)⁻¹ * g / ρ ^ ν) * ‖y‖ ^ (2 * ν) := by
            have h1 : (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * g / ρ ^ ν ≤
                (ν.factorial : ℝ)⁻¹ * g / ρ ^ ν := by
              gcongr
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg y) _)
        _ = g * ((‖y‖ ^ 2 / ρ) ^ ν / (ν.factorial : ℝ)) := by
            rw [div_pow, ← pow_mul, mul_comm 2 ν]
            ring
  have hodd : Summable (fun ν : ℕ ↦ a 0 (2 * ν + 1) * y ^ (2 * ν + 1)) := by
    apply Summable.of_norm_bounded
      (g := fun ν : ℕ ↦ (g * ‖y‖) * ((‖y‖ ^ 2 / ρ) ^ ν / (ν.factorial : ℝ)))
    · exact (Real.summable_pow_div_factorial (‖y‖ ^ 2 / ρ)).mul_left (g * ‖y‖)
    · intro ν
      rw [norm_mul, norm_pow]
      have hfac : (ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) ≤ (ν.factorial : ℝ)⁻¹ := by
        have hnf : (0 : ℝ) < (ν.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ν)
        have h21f : (0 : ℝ) < ((2 * ν + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
        rw [div_le_iff₀ h21f, inv_mul_eq_div, le_div_iff₀ hnf]
        have hle : ν.factorial * ν.factorial ≤ (2 * ν + 1).factorial :=
          (factorial_sq_le_two_mul_factorial ν).trans (Nat.factorial_le (by omega))
        exact_mod_cast hle
      calc ‖a 0 (2 * ν + 1)‖ * ‖y‖ ^ (2 * ν + 1)
          ≤ ((ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) * g / ρ ^ ν) * ‖y‖ ^ (2 * ν + 1) :=
            mul_le_mul_of_nonneg_right (hbo ν) (pow_nonneg (norm_nonneg y) _)
        _ ≤ ((ν.factorial : ℝ)⁻¹ * g / ρ ^ ν) * ‖y‖ ^ (2 * ν + 1) := by
            have h1 : (ν.factorial : ℝ) / ((2 * ν + 1).factorial : ℝ) * g / ρ ^ ν ≤
                (ν.factorial : ℝ)⁻¹ * g / ρ ^ ν := by
              gcongr
            exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg y) _)
        _ = (g * ‖y‖) * ((‖y‖ ^ 2 / ρ) ^ ν / (ν.factorial : ℝ)) := by
            rw [pow_succ, div_pow, ← pow_mul, mul_comm 2 ν]
            ring
  have hdecomp : ∀ k : ℕ, a 0 k * y ^ k =
      (if Even k then a 0 k * y ^ k else 0) + (if Odd k then a 0 k * y ^ k else 0) := by
    intro k
    rcases Nat.even_or_odd k with hk | hk
    · simp [hk, Nat.not_odd_iff_even.mpr hk]
    · simp [hk, Nat.not_even_iff_odd.mpr hk]
  rw [show (fun k : ℕ ↦ a 0 k * y ^ k) =
      (fun k ↦ (if Even k then a 0 k * y ^ k else 0) + (if Odd k then a 0 k * y ^ k else 0)) from
    funext hdecomp]
  refine Summable.add ?_ ?_
  · have hinj : Function.Injective (fun ν : ℕ ↦ 2 * ν) := fun ν₁ ν₂ h ↦ by
      dsimp at h; omega
    have hcomp : Summable (fun k : ℕ ↦
        if k ∈ Set.range (fun ν : ℕ ↦ 2 * ν) then a 0 k * y ^ k else 0) :=
      (Function.Injective.summable_iff hinj (f := fun k ↦
        if k ∈ Set.range (fun ν : ℕ ↦ 2 * ν) then a 0 k * y ^ k else 0)
        (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)).mp (by
          refine heven.congr fun ν ↦ ?_
          simp)
    refine hcomp.congr fun k ↦ ?_
    have hiff : k ∈ Set.range (fun ν : ℕ ↦ 2 * ν) ↔ Even k := by
      simp [Even, two_mul, eq_comm]
    rw [if_congr hiff rfl rfl]
  · have hinj : Function.Injective (fun ν : ℕ ↦ 2 * ν + 1) := fun ν₁ ν₂ h ↦ by
      dsimp at h; omega
    have hcomp : Summable (fun k : ℕ ↦
        if k ∈ Set.range (fun ν : ℕ ↦ 2 * ν + 1) then a 0 k * y ^ k else 0) :=
      (Function.Injective.summable_iff hinj (f := fun k ↦
        if k ∈ Set.range (fun ν : ℕ ↦ 2 * ν + 1) then a 0 k * y ^ k else 0)
        (fun k hk ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hk)).mp (by
          refine hodd.congr fun ν ↦ ?_
          simp)
    refine hcomp.congr fun k ↦ ?_
    have hiff : k ∈ Set.range (fun ν : ℕ ↦ 2 * ν + 1) ↔ Odd k := by
      simp [Odd]
    rw [if_congr hiff rfl rfl]

/-- **Kovalevskaya's second counterexample (§ III, p. 24), Part 1:**
the series $\varphi_0(y) = \sum_{k=0}^\infty \frac{y^k}{(k!)^{1/3}}$ is an **entire function**
(converges for every $y \in \mathbb{C}$). -/
theorem entire_counterexample_summable (y : ℂ) :
    Summable (fun k : ℕ ↦ ((((k.factorial : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * y ^ k) := by
  have hzero : Tendsto (fun k : ℕ ↦ ((2 * ‖y‖) ^ 3) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial ((2 * ‖y‖) ^ 3)).tendsto_atTop_zero
  have hev : ∀ᶠ k : ℕ in atTop,
      ‖((((k.factorial : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * y ^ k‖ ≤ (1 / 2 : ℝ) ^ k := by
    filter_upwards [hzero.eventually (gt_mem_nhds one_pos)] with k hk
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hkf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hkr : (0 : ℝ) < (k.factorial : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hkf _
    rw [inv_mul_eq_div, div_le_iff₀ hkr]
    have hcube : (‖y‖ ^ k) ^ 3 ≤ ((1 / 2 : ℝ) ^ k * (k.factorial : ℝ) ^ (1 / 3 : ℝ)) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((k.factorial : ℝ) ^ (1 / 3 : ℝ)) 3,
        ← Real.rpow_mul hkf.le]
      norm_num
      have h1 : ((2 * ‖y‖) ^ 3) ^ k < (k.factorial : ℝ) := (div_lt_one hkf).mp hk
      have h2 : (‖y‖ ^ k) ^ 3 = (2⁻¹ : ℝ) ^ (3 * k) * ((2 * ‖y‖) ^ 3) ^ k := by
        rw [← pow_mul, ← pow_mul, mul_comm k 3, ← mul_pow]
        ring
      have h3 : (((1 / 2 : ℝ) ^ k) ^ 3) * (k.factorial : ℝ) =
          (2⁻¹ : ℝ) ^ (3 * k) * (k.factorial : ℝ) := by
        rw [one_div, ← pow_mul, mul_comm k 3]
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_left h1.le (by positivity)
    have hnn2 : 0 ≤ (1 / 2 : ℝ) ^ k * (k.factorial : ℝ) ^ (1 / 3 : ℝ) := by positivity
    by_contra hlt
    push Not at hlt
    have hpowlt : ((1 / 2 : ℝ) ^ k * (k.factorial : ℝ) ^ (1 / 3 : ℝ)) ^ 3 < (‖y‖ ^ k) ^ 3 :=
      pow_lt_pow_left₀ hlt hnn2 (by norm_num)
    linarith
  have hgeom : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact Summable.of_norm_bounded_eventually hgeom (Nat.cofinite_eq_atTop.symm ▸ hev)

/-- Helper factorial growth for the $1/3$-power counterexample (§ III, p. 24):
$\nu! \cdot (\nu!)^3 \le ((2\nu)!)^2$, i.e. $\frac{((2\nu)!)^2}{(\nu!)^3} \ge \nu!$. -/
lemma factorial_pow_four_le_two_mul_factorial_sq (ν : ℕ) :
    ν.factorial * ν.factorial ^ 3 ≤ (2 * ν).factorial ^ 2 := by
  have h := factorial_sq_le_two_mul_factorial ν
  calc ν.factorial * ν.factorial ^ 3
      = (ν.factorial * ν.factorial) ^ 2 := by ring
    _ ≤ (2 * ν).factorial ^ 2 := Nat.pow_le_pow_left h 2

/-- **Kovalevskaya's second counterexample (§ III, p. 24), Part 2:**
the coefficients $d_k = (k!)^{-1/3}$ of $\varphi_0(y) = \sum_{k=0}^\infty \frac{y^k}{(k!)^{1/3}}$
violate Kovalevskaya's necessary bound $|d_{2\nu}| \le \frac{\nu!}{(2\nu)!} g \rho^{-\nu}$ for
every $g > 0$ and $\rho > 0$. -/
theorem entire_counterexample_violates_bound {g ρ : ℝ} (hg : 0 < g) (_hρ : 0 < ρ) :
    ∃ ν : ℕ, (ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * g / ρ ^ ν <
      ((2 * ν).factorial : ℝ) ^ (-(1 / 3 : ℝ)) := by
  have hzero : Tendsto (fun ν : ℕ ↦ (ρ⁻¹ ^ 3) ^ ν / (ν.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (ρ⁻¹ ^ 3)).tendsto_atTop_zero
  have hpos : 0 < g⁻¹ ^ 3 := by positivity
  obtain ⟨ν, hν⟩ := (hzero.eventually (gt_mem_nhds hpos)).exists
  refine ⟨ν, ?_⟩
  have hnf : (0 : ℝ) < (ν.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ν)
  have h2f : (0 : ℝ) < ((2 * ν).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hRpos : 0 < ((2 * ν).factorial : ℝ) ^ (-(1 / 3 : ℝ)) := Real.rpow_pos_of_pos h2f _
  suffices hcube : ((ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * g / ρ ^ ν) ^ 3 <
      (((2 * ν).factorial : ℝ) ^ (-(1 / 3 : ℝ))) ^ 3 by
    by_contra h
    push Not at h
    exact not_lt_of_ge (pow_le_pow_left₀ hRpos.le h 3) hcube
  rw [← Real.rpow_natCast (((2 * ν).factorial : ℝ) ^ (-(1 / 3 : ℝ))) 3,
    ← Real.rpow_mul h2f.le]
  norm_num
  rw [Real.rpow_neg_one]
  have h1 : (ρ⁻¹ ^ 3) ^ ν * g ^ 3 < (ν.factorial : ℝ) := by
    have hdiv := (div_lt_iff₀ hnf).mp hν
    have hmul := mul_lt_mul_of_pos_right hdiv (pow_pos hg 3)
    have hcancel : g⁻¹ ^ 3 * (ν.factorial : ℝ) * g ^ 3 = (ν.factorial : ℝ) := by
      rw [inv_pow]
      field_simp [hg.ne']
    linarith
  have hfac : (ν.factorial : ℝ) * (ν.factorial : ℝ) ^ 3 ≤ ((2 * ν).factorial : ℝ) ^ 2 := by
    exact_mod_cast factorial_pow_four_le_two_mul_factorial_sq ν
  have hstrict : (ρ⁻¹ ^ 3) ^ ν * g ^ 3 * (ν.factorial : ℝ) ^ 3 < ((2 * ν).factorial : ℝ) ^ 2 :=
    (mul_lt_mul_of_pos_right h1 (pow_pos hnf 3)).trans_le hfac
  have hLHS : ((ν.factorial : ℝ) / ((2 * ν).factorial : ℝ) * g / ρ ^ ν) ^ 3 =
      ((ρ⁻¹ ^ 3) ^ ν * g ^ 3 * (ν.factorial : ℝ) ^ 3) / ((2 * ν).factorial : ℝ) ^ 3 := by
    have hρpow : ((ρ ^ ν) ^ 3)⁻¹ = (ρ⁻¹ ^ 3) ^ ν := by
      rw [← pow_mul, mul_comm ν 3, pow_mul, inv_pow, inv_pow]
    rw [div_pow, mul_pow, div_pow, div_eq_mul_inv, hρpow]
    ring
  rw [hLHS, div_lt_iff₀ (pow_pos h2f 3)]
  have hcancel : ((2 * ν).factorial : ℝ)⁻¹ * ((2 * ν).factorial : ℝ) ^ 3 =
      ((2 * ν).factorial : ℝ) ^ 2 := by
    field_simp [h2f.ne']
  rw [hcancel]
  exact hstrict

/-- **Kovalevskaya's second counterexample (§ III, p. 24), Part 3:**
at $y = 0$, the formal heat-equation series for the entire initial datum
$\varphi_0(y) = \sum_{k=0}^\infty \frac{y^k}{(k!)^{1/3}}$, namely
$$\sum_{\nu=0}^\infty \frac{(2\nu)!}{\nu!} \frac{1}{((2\nu)!)^{1/3}} x^\nu,$$
diverges (`¬ Summable`) for every $x \ne 0$. -/
theorem entire_counterexample_heat_not_summable {x : ℂ} (hx : x ≠ 0) :
    ¬ Summable (fun ν : ℕ ↦
      (((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) *
        (((((2 * ν).factorial : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * x ^ ν) := by
  intro hsum
  have hzero : Tendsto (fun ν : ℕ ↦
      ‖(((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) *
        (((((2 * ν).factorial : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * x ^ ν‖)
      atTop (𝓝 0) := by
    simpa using hsum.tendsto_atTop_zero.norm
  have hcube_zero : Tendsto (fun ν : ℕ ↦
      ‖(((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) *
        (((((2 * ν).factorial : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * x ^ ν‖ ^ 3)
      atTop (𝓝 0) := by
    simpa using hzero.pow 3
  have hxpos : 0 < ‖x‖ ^ 3 := pow_pos (norm_pos_iff.mpr hx) 3
  have hge : ∀ ν : ℕ, (ν.factorial : ℝ) * (‖x‖ ^ 3) ^ ν ≤
      ‖(((2 * ν).factorial : ℂ) / (ν.factorial : ℂ)) *
        (((((2 * ν).factorial : ℝ) ^ (1 / 3 : ℝ))⁻¹ : ℝ) : ℂ) * x ^ ν‖ ^ 3 := by
    intro ν
    rw [norm_mul, norm_mul, norm_div, Complex.norm_natCast, Complex.norm_natCast,
      Complex.norm_real, Real.norm_of_nonneg (by positivity), norm_pow]
    have hnf : (0 : ℝ) < (ν.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos ν)
    have h2f : (0 : ℝ) < ((2 * ν).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rw [mul_pow, mul_pow, div_pow, inv_pow,
      ← Real.rpow_natCast (((2 * ν).factorial : ℝ) ^ (1 / 3 : ℝ)) 3,
      ← Real.rpow_mul h2f.le]
    norm_num
    have hsimp : ((2 * ν).factorial : ℝ) ^ 3 / (ν.factorial : ℝ) ^ 3 *
        ((2 * ν).factorial : ℝ)⁻¹ * (‖x‖ ^ ν) ^ 3 =
        (((2 * ν).factorial : ℝ) ^ 2 / (ν.factorial : ℝ) ^ 3) * (‖x‖ ^ 3) ^ ν := by
      rw [← pow_mul, ← pow_mul, mul_comm ν 3]
      field_simp [h2f.ne', hnf.ne']
    rw [hsimp]
    have hfac : (ν.factorial : ℝ) ≤ ((2 * ν).factorial : ℝ) ^ 2 / (ν.factorial : ℝ) ^ 3 := by
      rw [le_div_iff₀ (pow_pos hnf 3)]
      exact_mod_cast factorial_pow_four_le_two_mul_factorial_sq ν
    exact mul_le_mul_of_nonneg_right hfac (pow_nonneg hxpos.le ν)
  have hinf : Tendsto (fun ν : ℕ ↦ (ν.factorial : ℝ) * (‖x‖ ^ 3) ^ ν) atTop atTop :=
    tendsto_factorial_mul_pow_atTop hxpos
  have hgt := (tendsto_atTop_mono hge hinf).eventually (eventually_ge_atTop 1)
  have hlt := hcube_zero.eventually (gt_mem_nhds one_pos)
  obtain ⟨ν, h1, h2⟩ := (hlt.and hgt).exists
  linarith

/-!
## Part 3: Bivariate Formal Power Series and Recursive Formal Solution (§ I, Theorem A)

We formalize Kovalevskaya's § I construction of the unique formal power-series solution to a
first-order analytic quasilinear PDE in normal form
$$\frac{\partial u}{\partial x} = F(y, u) \frac{\partial u}{\partial y} + G(y, u),
  \qquad u(0, y) = 0,$$
where $u(x, y) = \sum_{m, k} u_{m, k} x^m y^k$ and $F, G$ are bivariate power series in $(y, u)$.
-/

/-- Coefficientwise addition of bivariate formal power series. -/
def fpsAdd {R : Type*} [Add R] (u v : ℕ → ℕ → R) (m k : ℕ) : R :=
  u m k + v m k

/-- Scalar multiplication of a bivariate formal power series. -/
def fpsSmul {R : Type*} [Mul R] (c : R) (u : ℕ → ℕ → R) (m k : ℕ) : R :=
  c * u m k

/-- Multiplicative identity $1$ as a bivariate formal power series. -/
def fpsOne {R : Type*} [Zero R] [One R] (m k : ℕ) : R :=
  if m = 0 ∧ k = 0 then 1 else 0

/-- The coordinate power series $x$ (coefficient $1$ at $(1, 0)$). -/
def fpsX {R : Type*} [Zero R] [One R] (m k : ℕ) : R :=
  if m = 1 ∧ k = 0 then 1 else 0

/-- The coordinate power series $y$ (coefficient $1$ at $(0, 1)$). -/
def fpsY {R : Type*} [Zero R] [One R] (m k : ℕ) : R :=
  if m = 0 ∧ k = 1 then 1 else 0

/-- Cauchy product of bivariate formal power series. -/
def fpsMul {R : Type*} [CommSemiring R] (u v : ℕ → ℕ → R) (m k : ℕ) : R :=
  ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), u i j * v (m - i) (k - j)

/-- Formal powers $u^n$ of a bivariate formal power series. -/
def fpsPow {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R) : ℕ → ℕ → ℕ → R
  | 0 => fpsOne
  | n + 1 => fpsMul (fpsPow u n) u

/-- Formal partial derivative $\partial_x u$ of a bivariate formal power series. -/
def fpsDerivX {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R) (m k : ℕ) : R :=
  ((m + 1 : ℕ) : R) * u (m + 1) k

/-- Formal partial derivative $\partial_y u$ of a bivariate formal power series. -/
def fpsDerivY {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R) (m k : ℕ) : R :=
  ((k + 1 : ℕ) : R) * u m (k + 1)

/-- Formal composition $A(y, u(x, y)) = \sum_{p, q} A_{p, q} y^p u(x, y)^q$ of a bivariate power
series $A(y, u)$ with a bivariate series $u(x, y)$ vanishing at $(0, 0)$. Since $u_{0, 0} = 0$
forces `(fpsPow u q) m (k - p) = 0` for all $q > m + k$, the sum is finite and depends only on
coefficients `u m' k'` with $m' \le m$ and $k' \le k$. -/
def fpsComp {R : Type*} [CommSemiring R] (A u : ℕ → ℕ → R) (m k : ℕ) : R :=
  ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (m + k + 1),
    A p q * fpsPow u q m (k - p)

lemma fpsOne_fpsMul {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R) (m k : ℕ) :
    fpsMul fpsOne u m k = u m k := by
  unfold fpsMul fpsOne
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; simp [hj]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h

lemma fpsMul_comm {R : Type*} [CommSemiring R] (u v : ℕ → ℕ → R) (m k : ℕ) :
    fpsMul u v m k = fpsMul v u m k := by
  unfold fpsMul
  have h1 : ∀ i, i ∈ Finset.range (m + 1) →
      ∑ j ∈ Finset.range (k + 1), u i j * v (m - i) (k - j) =
      ∑ j ∈ Finset.range (k + 1), v (m - i) j * u i (k - j) := by
    intro i _
    rw [← Finset.sum_range_reflect (fun j ↦ v (m - i) j * u i (k - j)) (k + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsub1 : k + 1 - 1 - j = k - j := by omega
    have hsub2 : k - (k - j) = j := by omega
    rw [hsub1, hsub2, mul_comm]
  rw [Finset.sum_congr rfl h1]
  rw [← Finset.sum_range_reflect (fun i ↦ ∑ j ∈ Finset.range (k + 1), v i j * u (m - i) (k - j))
    (m + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hsub1 : m + 1 - 1 - i = m - i := by omega
  have hsub2 : m - (m - i) = i := by omega
  rw [hsub1, hsub2]

lemma fpsMul_fpsOne {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R) (m k : ℕ) :
    fpsMul u fpsOne m k = u m k := by
  rw [fpsMul_comm, fpsOne_fpsMul]

/-- Helper reindexing for Cauchy-product associativity in one variable. -/
lemma sum_range_cauchy_assoc {R : Type*} [AddCommMonoid R] (n : ℕ) (f : ℕ → ℕ → ℕ → R) :
    ∑ i ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (i + 1), f a (i - a) (n - i) =
      ∑ a ∈ Finset.range (n + 1), ∑ c ∈ Finset.range (n - a + 1), f a c (n - a - c) := by
  rw [← Finset.sum_sigma (Finset.range (n + 1)) (fun i ↦ Finset.range (i + 1))
      (fun p ↦ f p.2 (p.1 - p.2) (n - p.1)),
    ← Finset.sum_sigma (Finset.range (n + 1)) (fun a ↦ Finset.range (n - a + 1))
      (fun p ↦ f p.1 p.2 (n - p.1 - p.2))]
  refine Finset.sum_bij (fun p _ ↦ ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢; omega
  · intro ⟨i₁, a₁⟩ h₁ ⟨i₂, a₂⟩ h₂ heq
    simp only [Finset.mem_sigma, Finset.mem_range] at h₁ h₂
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
    omega
  · intro ⟨a, c⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨a + c, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - p.2 - (p.1 - p.2) = n - p.1 := by omega
    rw [hsub]

lemma fpsMul_assoc {R : Type*} [CommSemiring R] (u v w : ℕ → ℕ → R) (m k : ℕ) :
    fpsMul (fpsMul u v) w m k = fpsMul u (fpsMul v w) m k := by
  unfold fpsMul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        ∑ a ∈ Finset.range (i + 1), ∑ b ∈ Finset.range (j + 1),
          u a b * v (i - a) (j - b) * w (m - i) (k - j)
      = ∑ i ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (i + 1),
          ∑ j ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (j + 1),
            u a b * v (i - a) (j - b) * w (m - i) (k - j) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ a ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m - a + 1),
          ∑ j ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (j + 1),
            u a b * v c (j - b) * w (m - a - c) (k - j) :=
        sum_range_cauchy_assoc m (fun a c e ↦
          ∑ j ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (j + 1),
            u a b * v c (j - b) * w e (k - j))
    _ = ∑ a ∈ Finset.range (m + 1), ∑ c ∈ Finset.range (m - a + 1),
          ∑ b ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (k - b + 1),
            u a b * (v c d * w (m - a - c) (k - b - d)) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        simpa only [mul_assoc] using sum_range_cauchy_assoc k (fun b d f ↦
          u a b * v c d * w (m - a - c) f)
    _ = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (k + 1),
          ∑ c ∈ Finset.range (m - a + 1), ∑ d ∈ Finset.range (k - b + 1),
            u a b * (v c d * w (m - a - c) (k - b - d)) :=
        Finset.sum_congr rfl fun a _ ↦ Finset.sum_comm

lemma fpsMul_eq_of_eq_le {R : Type*} [CommSemiring R] {u₁ u₂ v₁ v₂ : ℕ → ℕ → R} {m : ℕ}
    (hu : ∀ i ≤ m, ∀ k, u₁ i k = u₂ i k) (hv : ∀ i ≤ m, ∀ k, v₁ i k = v₂ i k)
    (k : ℕ) : fpsMul u₁ v₁ m k = fpsMul u₂ v₂ m k := by
  unfold fpsMul
  refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [hu i him j, hv (m - i) (Nat.sub_le m i) (k - j)]

lemma fpsPow_eq_of_eq_le {R : Type*} [CommSemiring R] {u₁ u₂ : ℕ → ℕ → R} {m : ℕ}
    (hu : ∀ i ≤ m, ∀ k, u₁ i k = u₂ i k) (q : ℕ) :
    ∀ i ≤ m, ∀ k, fpsPow u₁ q i k = fpsPow u₂ q i k := by
  induction q with
  | zero => intro i _ k; rfl
  | succ q ih =>
    intro i hi k
    exact fpsMul_eq_of_eq_le (fun a ha b ↦ ih a (ha.trans hi) b)
      (fun a ha b ↦ hu a (ha.trans hi) b) k

lemma fpsDerivY_eq_of_eq_le {R : Type*} [CommSemiring R] {u₁ u₂ : ℕ → ℕ → R} {m : ℕ}
    (hu : ∀ i ≤ m, ∀ k, u₁ i k = u₂ i k) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    fpsDerivY u₁ i k = fpsDerivY u₂ i k := by
  unfold fpsDerivY
  rw [hu i hi (k + 1)]

lemma fpsComp_eq_of_eq_le {R : Type*} [CommSemiring R] (A : ℕ → ℕ → R) {u₁ u₂ : ℕ → ℕ → R}
    {m : ℕ} (hu : ∀ i ≤ m, ∀ k, u₁ i k = u₂ i k) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    fpsComp A u₁ i k = fpsComp A u₂ i k := by
  unfold fpsComp
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [fpsPow_eq_of_eq_le hu q i hi (k - p)]

/-- If $u_{0, 0} = 0$, then $(u^q)_{m, k} = 0$ whenever $m + k < q$. -/
lemma fpsPow_eq_zero_of_lt {R : Type*} [CommSemiring R] {u : ℕ → ℕ → R} (hu0 : u 0 0 = 0) :
    ∀ q m k, m + k < q → fpsPow u q m k = 0 := by
  intro q
  induction q with
  | zero => intro m k h; omega
  | succ q ih =>
    intro m k hmk
    unfold fpsPow fpsMul
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases heq : i = m ∧ j = k
    · rcases heq with ⟨rfl, rfl⟩
      simp [hu0]
    · have hlt : i + j < q := by omega
      rw [ih i j hlt, zero_mul]

/-- A bivariate formal power series $u(x, y) = \sum_{m, k} u_{m, k} x^m y^k$ is a formal solution
of the first-order quasilinear PDE $\partial_x u = F(y, u) \partial_y u + G(y, u)$ with
$u(0, y) = 0$ (§ I, Theorem A) iff $u_{0, k} = 0$ and the exact coefficient recurrence holds. -/
def IsFormalCKSolution (F G u : ℕ → ℕ → ℂ) : Prop :=
  (∀ k : ℕ, u 0 k = 0) ∧
  (∀ m k : ℕ, fpsDerivX u m k = fpsMul (fpsComp F u) (fpsDerivY u) m k + fpsComp G u m k)

/-- Truncated recursive construction of the formal Cauchy–Kovalevskaya solution up to $x$-degree
`m`, built by structural recursion on `m`. -/
noncomputable def ckSolTrunc (F G : ℕ → ℕ → ℂ) : ℕ → ℕ → ℕ → ℂ
  | 0, _, _ => 0
  | m + 1, i, k =>
    if i ≤ m then ckSolTrunc F G m i k
    else if i = m + 1 then
      ((m + 1 : ℕ) : ℂ)⁻¹ *
        (fpsMul (fpsComp F (ckSolTrunc F G m)) (fpsDerivY (ckSolTrunc F G m)) m k +
          fpsComp G (ckSolTrunc F G m) m k)
    else 0

/-- **Kovalevskaya's unique formal power-series solution (§ I, Theorem A)** to
$\partial_x u = F(y, u) \partial_y u + G(y, u)$ with $u(0, y) = 0$. -/
noncomputable def ckSol (F G : ℕ → ℕ → ℂ) (m k : ℕ) : ℂ :=
  ckSolTrunc F G m m k

lemma ckSolTrunc_eq_of_le (F G : ℕ → ℕ → ℂ) {m₁ m₂ i : ℕ} (hi : i ≤ m₁) (hm : m₁ ≤ m₂)
    (k : ℕ) : ckSolTrunc F G m₂ i k = ckSolTrunc F G m₁ i k := by
  induction hm with
  | refl => rfl
  | @step m₂ hle ih =>
    have him2 : i ≤ m₂ := hi.trans hle
    simp only [ckSolTrunc, him2, ↓reduceIte]
    exact ih

lemma ckSolTrunc_eq_ckSol (F G : ℕ → ℕ → ℂ) {m i : ℕ} (hi : i ≤ m) (k : ℕ) :
    ckSolTrunc F G m i k = ckSol F G i k :=
  ckSolTrunc_eq_of_le F G le_rfl hi k

/-- **Existence of the formal Cauchy–Kovalevskaya solution (§ I, Theorem A):** `ckSol F G`
satisfies $u(0, y) = 0$ and the full PDE coefficient recurrence for all $m, k \in \mathbb{N}$. -/
theorem ckSol_isFormalSolution (F G : ℕ → ℕ → ℂ) :
    IsFormalCKSolution F G (ckSol F G) := by
  refine ⟨fun k ↦ rfl, fun m k ↦ ?_⟩
  have hL : fpsDerivX (ckSol F G) m k =
      fpsMul (fpsComp F (ckSolTrunc F G m)) (fpsDerivY (ckSolTrunc F G m)) m k +
        fpsComp G (ckSolTrunc F G m) m k := by
    unfold fpsDerivX ckSol
    simp only [ckSolTrunc, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [mul_inv_cancel_left₀ hm1]
  rw [hL]
  have htrunc : ∀ i ≤ m, ∀ j, ckSolTrunc F G m i j = ckSol F G i j :=
    fun i hi j ↦ ckSolTrunc_eq_ckSol F G hi j
  rw [fpsMul_eq_of_eq_le (fun i hi j ↦ fpsComp_eq_of_eq_le F htrunc i hi j)
    (fun i hi j ↦ fpsDerivY_eq_of_eq_le htrunc i hi j) k,
    fpsComp_eq_of_eq_le G htrunc m le_rfl k]

/-- **Uniqueness of the formal Cauchy–Kovalevskaya solution (§ I, Theorem A):** any bivariate
formal power series satisfying $\partial_x u = F(y, u) \partial_y u + G(y, u)$ and $u(0, y) = 0$
equals `ckSol F G`. -/
theorem ckSol_unique (F G u : ℕ → ℕ → ℂ) (hu : IsFormalCKSolution F G u) :
    u = ckSol F G := by
  funext m k
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    cases m with
    | zero => exact hu.1 k
    | succ m =>
      have hsol := (ckSol_isFormalSolution F G).2 m k
      have hrec := hu.2 m k
      have hle : ∀ i ≤ m, ∀ j, u i j = ckSol F G i j :=
        fun i hi j ↦ ih i (Nat.lt_succ_of_le hi) j
      rw [fpsMul_eq_of_eq_le (fun i hi j ↦ fpsComp_eq_of_eq_le F hle i hi j)
        (fun i hi j ↦ fpsDerivY_eq_of_eq_le hle i hi j) k,
        fpsComp_eq_of_eq_le G hle m le_rfl k] at hrec
      have heq : fpsDerivX u m k = fpsDerivX (ckSol F G) m k := hrec.trans hsol.symm
      unfold fpsDerivX at heq
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact mul_left_cancel₀ hm1 heq

/-!
## Part 4: Bivariate Majorization and Kovalevskaya's Comparison Principle (§ I, Theorem B)
-/

/-- Coefficientwise majorization of a complex bivariate power series `u` by a nonnegative real
bivariate power series `U` (§ I, p. 7). -/
def BivMajorizes (u : ℕ → ℕ → ℂ) (U : ℕ → ℕ → ℝ) : Prop :=
  ∀ m k : ℕ, 0 ≤ U m k ∧ ‖u m k‖ ≤ U m k

/-- Preservation of bivariate majorization under addition (§ I, p. 7). -/
theorem bivMajorizes_add {u₁ u₂ : ℕ → ℕ → ℂ} {U₁ U₂ : ℕ → ℕ → ℝ}
    (h₁ : BivMajorizes u₁ U₁) (h₂ : BivMajorizes u₂ U₂) :
    BivMajorizes (fpsAdd u₁ u₂) (fpsAdd U₁ U₂) := fun m k ↦
  ⟨add_nonneg (h₁ m k).1 (h₂ m k).1,
    (norm_add_le _ _).trans (add_le_add (h₁ m k).2 (h₂ m k).2)⟩

/-- Preservation of bivariate majorization under Cauchy multiplication (§ I, p. 7). -/
theorem bivMajorizes_mul {u₁ u₂ : ℕ → ℕ → ℂ} {U₁ U₂ : ℕ → ℕ → ℝ}
    (h₁ : BivMajorizes u₁ U₁) (h₂ : BivMajorizes u₂ U₂) :
    BivMajorizes (fpsMul u₁ u₂) (fpsMul U₁ U₂) := by
  intro m k
  unfold fpsMul
  refine ⟨Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (h₁ i j).1 (h₂ _ _).1, ?_⟩
  calc ‖∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), u₁ i j * u₂ (m - i) (k - j)‖
      ≤ ∑ i ∈ Finset.range (m + 1),
          ‖∑ j ∈ Finset.range (k + 1), u₁ i j * u₂ (m - i) (k - j)‖ := norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          ‖u₁ i j * u₂ (m - i) (k - j)‖ :=
        Finset.sum_le_sum fun i _ ↦ norm_sum_le _ _
    _ ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          U₁ i j * U₂ (m - i) (k - j) := by
        refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (h₁ i j).2 (h₂ _ _).2 (norm_nonneg _) (h₁ i j).1

/-- Preservation of bivariate majorization under formal powers. -/
theorem bivMajorizes_pow {u : ℕ → ℕ → ℂ} {U : ℕ → ℕ → ℝ} (h : BivMajorizes u U) (q : ℕ) :
    BivMajorizes (fpsPow u q) (fpsPow U q) := by
  induction q with
  | zero =>
    intro m k
    unfold fpsPow fpsOne
    split_ifs <;> simp
  | succ q ih =>
    exact bivMajorizes_mul ih h

/-- Preservation of bivariate majorization under $\partial_y$ (§ I, p. 7). -/
theorem bivMajorizes_derivY {u : ℕ → ℕ → ℂ} {U : ℕ → ℕ → ℝ} (h : BivMajorizes u U) :
    BivMajorizes (fpsDerivY u) (fpsDerivY U) := by
  intro m k
  unfold fpsDerivY
  have hc : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
  refine ⟨mul_nonneg hc (h m (k + 1)).1, ?_⟩
  rw [norm_mul, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_left (h m (k + 1)).2 hc

/-- Preservation of bivariate majorization under formal composition $A(y, u(x, y))$ (§ I, p. 7). -/
theorem bivMajorizes_comp {A u : ℕ → ℕ → ℂ} {A_maj U : ℕ → ℕ → ℝ}
    (hA : BivMajorizes A A_maj) (hu : BivMajorizes u U) :
    BivMajorizes (fpsComp A u) (fpsComp A_maj U) := by
  intro m k
  unfold fpsComp
  have hpow := fun q ↦ bivMajorizes_pow hu q
  refine ⟨Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    mul_nonneg (hA p q).1 (hpow q m (k - p)).1, ?_⟩
  calc ‖∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (m + k + 1),
          A p q * fpsPow u q m (k - p)‖
      ≤ ∑ p ∈ Finset.range (k + 1),
          ‖∑ q ∈ Finset.range (m + k + 1), A p q * fpsPow u q m (k - p)‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (m + k + 1),
          ‖A p q * fpsPow u q m (k - p)‖ :=
        Finset.sum_le_sum fun p _ ↦ norm_sum_le _ _
    _ ≤ ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (m + k + 1),
          A_maj p q * fpsPow U q m (k - p) := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hA p q).2 (hpow q m (k - p)).2 (norm_nonneg _) (hA p q).1

/-- Local (up to $x$-degree $m$) majorization lemmas used inside the induction on $m$. -/
lemma bivMajorizes_mul_le {u₁ u₂ : ℕ → ℕ → ℂ} {U₁ U₂ : ℕ → ℕ → ℝ} {m : ℕ}
    (h₁ : ∀ i ≤ m, ∀ k, 0 ≤ U₁ i k ∧ ‖u₁ i k‖ ≤ U₁ i k)
    (h₂ : ∀ i ≤ m, ∀ k, 0 ≤ U₂ i k ∧ ‖u₂ i k‖ ≤ U₂ i k) (k : ℕ) :
    0 ≤ fpsMul U₁ U₂ m k ∧ ‖fpsMul u₁ u₂ m k‖ ≤ fpsMul U₁ U₂ m k := by
  unfold fpsMul
  refine ⟨Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j _ ↦
    mul_nonneg (h₁ i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) j).1
      (h₂ (m - i) (Nat.sub_le m i) (k - j)).1, ?_⟩
  calc ‖∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1), u₁ i j * u₂ (m - i) (k - j)‖
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          ‖u₁ i j * u₂ (m - i) (k - j)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          U₁ i j * U₂ (m - i) (k - j) := by
        refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [norm_mul]
        exact mul_le_mul (h₁ i him j).2 (h₂ (m - i) (Nat.sub_le m i) (k - j)).2
          (norm_nonneg _) (h₁ i him j).1

lemma bivMajorizes_pow_le {u : ℕ → ℕ → ℂ} {U : ℕ → ℕ → ℝ} {m : ℕ}
    (h : ∀ i ≤ m, ∀ k, 0 ≤ U i k ∧ ‖u i k‖ ≤ U i k) (q : ℕ) :
    ∀ i ≤ m, ∀ k, 0 ≤ fpsPow U q i k ∧ ‖fpsPow u q i k‖ ≤ fpsPow U q i k := by
  induction q with
  | zero =>
    intro i _ k; unfold fpsPow fpsOne; split_ifs <;> simp
  | succ q ih =>
    intro i hi k
    exact bivMajorizes_mul_le (fun a ha b ↦ ih a (ha.trans hi) b)
      (fun a ha b ↦ h a (ha.trans hi) b) k

lemma bivMajorizes_comp_le {A u : ℕ → ℕ → ℂ} {A_maj U : ℕ → ℕ → ℝ} {m : ℕ}
    (hA : BivMajorizes A A_maj)
    (hu : ∀ i ≤ m, ∀ k, 0 ≤ U i k ∧ ‖u i k‖ ≤ U i k) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    0 ≤ fpsComp A_maj U i k ∧ ‖fpsComp A u i k‖ ≤ fpsComp A_maj U i k := by
  unfold fpsComp
  have hpow := fun q ↦ bivMajorizes_pow_le hu q i hi
  refine ⟨Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    mul_nonneg (hA p q).1 (hpow q (k - p)).1, ?_⟩
  calc ‖∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (i + k + 1),
          A p q * fpsPow u q i (k - p)‖
      ≤ ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (i + k + 1),
          ‖A p q * fpsPow u q i (k - p)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
    _ ≤ ∑ p ∈ Finset.range (k + 1), ∑ q ∈ Finset.range (i + k + 1),
          A_maj p q * fpsPow U q i (k - p) := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hA p q).2 (hpow q (k - p)).2 (norm_nonneg _) (hA p q).1

/-- Real truncated recursive majorant solution up to $x$-degree `m`. -/
noncomputable def ckSolRealTrunc (F G : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0, _, _ => 0
  | m + 1, i, k =>
    if i ≤ m then ckSolRealTrunc F G m i k
    else if i = m + 1 then
      ((m + 1 : ℕ) : ℝ)⁻¹ *
        (fpsMul (fpsComp F (ckSolRealTrunc F G m)) (fpsDerivY (ckSolRealTrunc F G m)) m k +
          fpsComp G (ckSolRealTrunc F G m) m k)
    else 0

/-- Unique real formal power-series solution to the majorant PDE
$\partial_x U = F_{\mathrm{maj}}(y, U) \partial_y U + G_{\mathrm{maj}}(y, U)$ with $U(0, y) = 0$.
-/
noncomputable def ckSolReal (F G : ℕ → ℕ → ℝ) (m k : ℕ) : ℝ :=
  ckSolRealTrunc F G m m k

lemma ckSolRealTrunc_eq_of_le (F G : ℕ → ℕ → ℝ) {m₁ m₂ i : ℕ} (hi : i ≤ m₁) (hm : m₁ ≤ m₂)
    (k : ℕ) : ckSolRealTrunc F G m₂ i k = ckSolRealTrunc F G m₁ i k := by
  induction hm with
  | refl => rfl
  | @step m₂ hle ih =>
    have him2 : i ≤ m₂ := hi.trans hle
    simp only [ckSolRealTrunc, him2, ↓reduceIte]
    exact ih

lemma ckSolRealTrunc_eq_ckSolReal (F G : ℕ → ℕ → ℝ) {m i : ℕ} (hi : i ≤ m) (k : ℕ) :
    ckSolRealTrunc F G m i k = ckSolReal F G i k :=
  ckSolRealTrunc_eq_of_le F G le_rfl hi k

lemma ckSolReal_isFormalSolution (F G : ℕ → ℕ → ℝ) :
    (∀ k, ckSolReal F G 0 k = 0) ∧
    (∀ m k, fpsDerivX (ckSolReal F G) m k =
      fpsMul (fpsComp F (ckSolReal F G)) (fpsDerivY (ckSolReal F G)) m k +
        fpsComp G (ckSolReal F G) m k) := by
  refine ⟨fun _ ↦ rfl, fun m k ↦ ?_⟩
  have hL : fpsDerivX (ckSolReal F G) m k =
      fpsMul (fpsComp F (ckSolRealTrunc F G m)) (fpsDerivY (ckSolRealTrunc F G m)) m k +
        fpsComp G (ckSolRealTrunc F G m) m k := by
    unfold fpsDerivX ckSolReal
    simp only [ckSolRealTrunc, show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [mul_inv_cancel_left₀ hm1]
  rw [hL]
  have htrunc : ∀ i ≤ m, ∀ j, ckSolRealTrunc F G m i j = ckSolReal F G i j :=
    fun i hi j ↦ ckSolRealTrunc_eq_ckSolReal F G hi j
  rw [fpsMul_eq_of_eq_le (fun i hi j ↦ fpsComp_eq_of_eq_le F htrunc i hi j)
    (fun i hi j ↦ fpsDerivY_eq_of_eq_le htrunc i hi j) k,
    fpsComp_eq_of_eq_le G htrunc m le_rfl k]

/-- **Kovalevskaya's Majorization Comparison Theorem (§ I, Theorem B, pp. 7–8):**
If the complex series $F, G$ are coefficientwise majorized by nonnegative real series
$F_{\mathrm{maj}}, G_{\mathrm{maj}}$, then the formal solution `ckSol F G` is coefficientwise
majorized by the real majorant solution `ckSolReal F_maj G_maj`. -/
theorem ckSol_majorized {F G : ℕ → ℕ → ℂ} {F_maj G_maj : ℕ → ℕ → ℝ}
    (hF : BivMajorizes F F_maj) (hG : BivMajorizes G G_maj) :
    BivMajorizes (ckSol F G) (ckSolReal F_maj G_maj) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k
    cases m with
    | zero =>
      simp [(ckSol_isFormalSolution F G).1 k, (ckSolReal_isFormalSolution F_maj G_maj).1 k]
    | succ m =>
      have hle : ∀ i ≤ m, ∀ j,
          0 ≤ ckSolReal F_maj G_maj i j ∧ ‖ckSol F G i j‖ ≤ ckSolReal F_maj G_maj i j :=
        fun i hi j ↦ ih i (Nat.lt_succ_of_le hi) j
      have hderivY : ∀ i ≤ m, ∀ j,
          0 ≤ fpsDerivY (ckSolReal F_maj G_maj) i j ∧
          ‖fpsDerivY (ckSol F G) i j‖ ≤ fpsDerivY (ckSolReal F_maj G_maj) i j := by
        intro i hi j
        unfold fpsDerivY
        have hc : (0 : ℝ) ≤ (j + 1 : ℕ) := Nat.cast_nonneg _
        refine ⟨mul_nonneg hc (hle i hi (j + 1)).1, ?_⟩
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hle i hi (j + 1)).2 hc
      have hcompF : ∀ i ≤ m, ∀ j,
          0 ≤ fpsComp F_maj (ckSolReal F_maj G_maj) i j ∧
          ‖fpsComp F (ckSol F G) i j‖ ≤ fpsComp F_maj (ckSolReal F_maj G_maj) i j :=
        fun i hi j ↦ bivMajorizes_comp_le hF hle i hi j
      have hmul := bivMajorizes_mul_le hcompF hderivY k
      have hcompG := bivMajorizes_comp_le hG hle m le_rfl k
      have hsolC := (ckSol_isFormalSolution F G).2 m k
      have hsolR := (ckSolReal_isFormalSolution F_maj G_maj).2 m k
      unfold fpsDerivX at hsolC hsolR
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hnnR : 0 ≤ ((m + 1 : ℕ) : ℝ) * ckSolReal F_maj G_maj (m + 1) k := by
        rw [hsolR]; exact add_nonneg hmul.1 hcompG.1
      have hleR : ((m + 1 : ℕ) : ℝ) * ‖ckSol F G (m + 1) k‖ ≤
          ((m + 1 : ℕ) : ℝ) * ckSolReal F_maj G_maj (m + 1) k := by
        calc ((m + 1 : ℕ) : ℝ) * ‖ckSol F G (m + 1) k‖
            = ‖((m + 1 : ℕ) : ℂ) * ckSol F G (m + 1) k‖ := by
                rw [norm_mul, Complex.norm_natCast]
          _ = ‖fpsMul (fpsComp F (ckSol F G)) (fpsDerivY (ckSol F G)) m k +
                fpsComp G (ckSol F G) m k‖ := by rw [hsolC]
          _ ≤ ‖fpsMul (fpsComp F (ckSol F G)) (fpsDerivY (ckSol F G)) m k‖ +
                ‖fpsComp G (ckSol F G) m k‖ := norm_add_le _ _
          _ ≤ fpsMul (fpsComp F_maj (ckSolReal F_maj G_maj))
                (fpsDerivY (ckSolReal F_maj G_maj)) m k +
                fpsComp G_maj (ckSolReal F_maj G_maj) m k := add_le_add hmul.2 hcompG.2
          _ = ((m + 1 : ℕ) : ℝ) * ckSolReal F_maj G_maj (m + 1) k := hsolR.symm
      exact ⟨nonneg_of_mul_nonneg_right hnnR hm1pos, le_of_mul_le_mul_left hleR hm1pos⟩

/-- Monotonicity of real `fpsMul` up to $x$-degree $m$ for nonnegative series. -/
lemma fpsMul_mono_le {u₁ u₂ v₁ v₂ : ℕ → ℕ → ℝ} {m : ℕ}
    (hu0 : ∀ i ≤ m, ∀ k, 0 ≤ u₁ i k) (hv0 : ∀ i ≤ m, ∀ k, 0 ≤ v₁ i k)
    (hu : ∀ i ≤ m, ∀ k, u₁ i k ≤ u₂ i k) (hv : ∀ i ≤ m, ∀ k, v₁ i k ≤ v₂ i k) (k : ℕ) :
    fpsMul u₁ v₁ m k ≤ fpsMul u₂ v₂ m k := by
  unfold fpsMul
  refine Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j _ ↦ ?_
  have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  exact mul_le_mul (hu i him j) (hv (m - i) (Nat.sub_le m i) (k - j))
    (hv0 (m - i) (Nat.sub_le m i) (k - j)) ((hu0 i him j).trans (hu i him j))

lemma fpsPow_nonneg_le {u : ℕ → ℕ → ℝ} {m : ℕ} (hu0 : ∀ i ≤ m, ∀ k, 0 ≤ u i k) (q : ℕ) :
    ∀ i ≤ m, ∀ k, 0 ≤ fpsPow u q i k := by
  induction q with
  | zero => intro i _ k; unfold fpsPow fpsOne; split_ifs <;> norm_num
  | succ q ih =>
    intro i hi k
    unfold fpsPow fpsMul
    exact Finset.sum_nonneg fun a ha ↦ Finset.sum_nonneg fun b _ ↦
      mul_nonneg (ih a ((Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)).trans hi) b)
        (hu0 (i - a) ((Nat.sub_le i a).trans hi) (k - b))

lemma fpsPow_mono_le {u₁ u₂ : ℕ → ℕ → ℝ} {m : ℕ}
    (hu0 : ∀ i ≤ m, ∀ k, 0 ≤ u₁ i k) (hu : ∀ i ≤ m, ∀ k, u₁ i k ≤ u₂ i k) (q : ℕ) :
    ∀ i ≤ m, ∀ k, fpsPow u₁ q i k ≤ fpsPow u₂ q i k := by
  induction q with
  | zero => intro i _ k; exact le_rfl
  | succ q ih =>
    intro i hi k
    exact fpsMul_mono_le
      (fun a ha b ↦ fpsPow_nonneg_le hu0 q a (ha.trans hi) b)
      (fun a ha b ↦ hu0 a (ha.trans hi) b)
      (fun a ha b ↦ ih a (ha.trans hi) b)
      (fun a ha b ↦ hu a (ha.trans hi) b) k

lemma fpsComp_nonneg_le {A u : ℕ → ℕ → ℝ} {m : ℕ}
    (hA0 : ∀ p q, 0 ≤ A p q) (hu0 : ∀ i ≤ m, ∀ k, 0 ≤ u i k) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    0 ≤ fpsComp A u i k := by
  unfold fpsComp
  exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    mul_nonneg (hA0 p q) (fpsPow_nonneg_le hu0 q i hi (k - p))

lemma fpsComp_mono_le {A u₁ u₂ : ℕ → ℕ → ℝ} {m : ℕ}
    (hA0 : ∀ p q, 0 ≤ A p q) (hu0 : ∀ i ≤ m, ∀ k, 0 ≤ u₁ i k)
    (hu : ∀ i ≤ m, ∀ k, u₁ i k ≤ u₂ i k) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    fpsComp A u₁ i k ≤ fpsComp A u₂ i k := by
  unfold fpsComp
  exact Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦
    mul_le_mul_of_nonneg_left (fpsPow_mono_le hu0 hu q i hi (k - p)) (hA0 p q)

lemma ckSolReal_nonneg {F G : ℕ → ℕ → ℝ} (hF : ∀ p q, 0 ≤ F p q) (hG : ∀ p q, 0 ≤ G p q) :
    ∀ m k, 0 ≤ ckSolReal F G m k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k
    cases m with
    | zero => simp [(ckSolReal_isFormalSolution F G).1 k]
    | succ m =>
      have hle : ∀ i ≤ m, ∀ j, 0 ≤ ckSolReal F G i j :=
        fun i hi j ↦ ih i (Nat.lt_succ_of_le hi) j
      have hrec := (ckSolReal_isFormalSolution F G).2 m k
      unfold fpsDerivX at hrec
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hrhs : 0 ≤ fpsMul (fpsComp F (ckSolReal F G)) (fpsDerivY (ckSolReal F G)) m k +
          fpsComp G (ckSolReal F G) m k := by
        refine add_nonneg ?_ (fpsComp_nonneg_le hG hle m le_rfl k)
        unfold fpsMul
        refine Finset.sum_nonneg fun i hi ↦ Finset.sum_nonneg fun j _ ↦ ?_
        have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        refine mul_nonneg (fpsComp_nonneg_le hF hle i him j) ?_
        unfold fpsDerivY
        exact mul_nonneg (Nat.cast_nonneg _) (hle (m - i) (Nat.sub_le m i) (k - j + 1))
      exact nonneg_of_mul_nonneg_right (hrec.symm ▸ hrhs) hm1pos

/-- **Supersolution Comparison Principle:** any nonnegative bivariate formal power series $V$
satisfying $F_{\mathrm{maj}}(y, V) \partial_y V + G_{\mathrm{maj}}(y, V) \preceq \partial_x V$
coefficientwise majorizes `ckSolReal F_maj G_maj`. -/
theorem ckSolReal_le_of_supersolution {F_maj G_maj V : ℕ → ℕ → ℝ}
    (hF : ∀ p q, 0 ≤ F_maj p q) (hG : ∀ p q, 0 ≤ G_maj p q) (hV0 : ∀ m k, 0 ≤ V m k)
    (hsuper : ∀ m k, fpsMul (fpsComp F_maj V) (fpsDerivY V) m k + fpsComp G_maj V m k ≤
      fpsDerivX V m k) :
    ∀ m k, ckSolReal F_maj G_maj m k ≤ V m k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k
    cases m with
    | zero =>
      rw [(ckSolReal_isFormalSolution F_maj G_maj).1 k]
      exact hV0 0 k
    | succ m =>
      have hnn := ckSolReal_nonneg hF hG
      have hle : ∀ i ≤ m, ∀ j, ckSolReal F_maj G_maj i j ≤ V i j :=
        fun i hi j ↦ ih i (Nat.lt_succ_of_le hi) j
      have hrec := (ckSolReal_isFormalSolution F_maj G_maj).2 m k
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hstep : fpsDerivX (ckSolReal F_maj G_maj) m k ≤ fpsDerivX V m k := by
        rw [hrec]
        refine le_trans (add_le_add ?_ (fpsComp_mono_le hG (fun i _ j ↦ hnn i j) hle m le_rfl k))
          (hsuper m k)
        refine fpsMul_mono_le
          (fun i hi j ↦ fpsComp_nonneg_le hF (fun a _ b ↦ hnn a b) i hi j)
          (fun i _ j ↦ mul_nonneg (Nat.cast_nonneg _) (hnn i (j + 1)))
          (fun i hi j ↦ fpsComp_mono_le hF (fun a _ b ↦ hnn a b) hle i hi j)
          (fun i hi j ↦ mul_le_mul_of_nonneg_left (hle i hi (j + 1)) (Nat.cast_nonneg _)) k
      unfold fpsDerivX at hstep
      exact le_of_mul_le_mul_left hstep hm1pos

/-- Kovalevskaya's bivariate geometric majorant series (§ I, p. 8)
$\frac{M}{1 - \frac{y + u}{\rho}} = \sum_{p, q} M \binom{p + q}{p} \rho^{-(p + q)} y^p u^q$. -/
noncomputable def majorantBiv (M ρ : ℝ) (p q : ℕ) : ℝ :=
  M * (Nat.choose (p + q) p : ℝ) / ρ ^ (p + q)

lemma majorantBiv_nonneg {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (p q : ℕ) :
    0 ≤ majorantBiv M ρ p q := by
  unfold majorantBiv; positivity

/-- Every bivariate complex power series converging at `(r, r)` ($r > 0$) is majorized by
`majorantBiv M r` for some $M > 0$ (direct consequence of Part 1's `cauchy_kovalevskaya_majorant`).
-/
theorem biv_exists_majorant {A : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hconv : Summable (fun p : ℕ × ℕ ↦ A p.1 p.2 * (r : ℂ) ^ p.1 * (r : ℂ) ^ p.2)) :
    ∃ M > 0, BivMajorizes A (majorantBiv M r) := by
  let c : (Fin 2 → ℕ) → ℂ := fun α ↦ A (α 0) (α 1)
  let hequiv : (Fin 2 → ℕ) ≃ ℕ × ℕ :=
    { toFun := fun α ↦ (α 0, α 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun α ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun p ↦ rfl }
  have hconv' : Summable (fun α : Fin 2 → ℕ ↦ c α * (r : ℂ) ^ (∑ i : Fin 2, α i)) := by
    have h1 : Summable (fun α : Fin 2 → ℕ ↦
        A (hequiv α).1 (hequiv α).2 * (r : ℂ) ^ (hequiv α).1 * (r : ℂ) ^ (hequiv α).2) :=
      hequiv.summable_iff.mpr hconv
    refine h1.congr fun α ↦ ?_
    dsimp [c, hequiv]
    rw [Fin.sum_univ_two, pow_add, mul_assoc]
    rfl
  obtain ⟨M, hMpos, hcoeff, -⟩ := cauchy_kovalevskaya_majorant c hr hconv'
  refine ⟨M, hMpos, fun p q ↦ ⟨majorantBiv_nonneg hMpos.le hr p q, ?_⟩⟩
  have hlt := (hcoeff ![p, q]).2.le
  have hmult : Nat.multinomial Finset.univ (![p, q] : Fin 2 → ℕ) = Nat.choose (p + q) p := by
    have hspec := Nat.multinomial_spec (Finset.univ : Finset (Fin 2)) (![p, q] : Fin 2 → ℕ)
    simp only [Fin.prod_univ_two, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hspec
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p q)
    rw [Nat.add_sub_cancel_left] at hch
    have hpos : 0 < p.factorial * q.factorial :=
      Nat.mul_pos (Nat.factorial_pos p) (Nat.factorial_pos q)
    exact Nat.eq_of_mul_eq_mul_left hpos (by linarith)
  simpa [c, majorantCoeff, majorantBiv, Fin.sum_univ_two, hmult] using hlt

/-!
## Part 5: Explicit Algebraic Majorant Series and Convergence (§ I, pp. 8–10)

To transfer convergence from the majorant PDE to the formal solution `ckSol F G` (and to $r$-component
normal systems), we construct the explicit algebraic majorant
$$V(x, y) = W(y + c x) = \frac{1 - \sqrt{1 - 2 A (y + c x)}}{A},
  \qquad c = (r + 1) M, \quad A = \frac{(r + 1)^2}{\rho},$$
whose power series has explicit nonnegative Catalan coefficients
$V_{m, k} = (A/2)^{m+k-1} C_{m+k-1} \binom{m+k}{m} c^m$ for $m + k \ge 1$ ($V_{0, 0} = 0$).
Since $W(z) = z + \frac{A}{2} W(z)^2$ satisfies $(1 - A W) W' = 1$ and $V \succeq y$, we obtain
the exact formal PDE identity $\partial_x V = \frac{M}{1 - (r + 1) V / \rho}(r \partial_y V + 1)$,
so $V$ is a convergent algebraic supersolution dominating the geometric majorant PDE
$\partial_x U = \frac{M}{1 - (y + r U) / \rho}(r \partial_y U + 1)$.
-/

/-- Multiplicative identity $1$ in univariate real formal power series. -/
def fps1One (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

/-- The indeterminate $z$ in univariate real formal power series. -/
def fps1Z (n : ℕ) : ℝ :=
  if n = 1 then 1 else 0

/-- Cauchy product of univariate real formal power series. -/
def fps1Mul (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), f i * g (n - i)

/-- Formal powers of a univariate real formal power series. -/
def fps1Pow (f : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => fps1One
  | d + 1 => fps1Mul (fps1Pow f d) f

/-- Formal derivative of a univariate real formal power series. -/
def fps1Deriv (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ((n + 1 : ℕ) : ℝ) * f (n + 1)

/-- Formal geometric composition $\sum_{d=0}^\infty q^d f^d$ for a univariate series $f$ with
$f(0) = 0$. -/
def fps1Geom (q : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (n + 1), q ^ d * fps1Pow f d n

lemma fps1One_mul (f : ℕ → ℝ) (n : ℕ) : fps1Mul fps1One f n = f n := by
  unfold fps1Mul fps1One
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ n)) h

lemma fps1Mul_comm (f g : ℕ → ℝ) (n : ℕ) : fps1Mul f g n = fps1Mul g f n := by
  unfold fps1Mul
  rw [← Finset.sum_range_reflect (fun i ↦ g i * f (n - i)) (n + 1)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have h1 : n + 1 - 1 - i = n - i := by omega
  have h2 : n - (n - i) = i := by omega
  rw [h1, h2, mul_comm]

lemma fps1Mul_assoc (f g h : ℕ → ℝ) (n : ℕ) :
    fps1Mul (fps1Mul f g) h n = fps1Mul f (fps1Mul g h) n := by
  unfold fps1Mul
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  simpa only [mul_assoc] using sum_range_cauchy_assoc n (fun a c e ↦ f a * g c * h e)

lemma fps1Mul_add_left (f₁ f₂ g : ℕ → ℝ) (n : ℕ) :
    fps1Mul (fun k ↦ f₁ k + f₂ k) g n = fps1Mul f₁ g n + fps1Mul f₂ g n := by
  unfold fps1Mul
  simp_rw [add_mul, Finset.sum_add_distrib]

lemma fps1Mul_add_right (f g₁ g₂ : ℕ → ℝ) (n : ℕ) :
    fps1Mul f (fun k ↦ g₁ k + g₂ k) n = fps1Mul f g₁ n + fps1Mul f g₂ n := by
  unfold fps1Mul
  simp_rw [mul_add, Finset.sum_add_distrib]

lemma fps1Mul_sub_left (f₁ f₂ g : ℕ → ℝ) (n : ℕ) :
    fps1Mul (fun k ↦ f₁ k - f₂ k) g n = fps1Mul f₁ g n - fps1Mul f₂ g n := by
  unfold fps1Mul
  simp_rw [sub_mul, Finset.sum_sub_distrib]

lemma fps1Mul_smul_left (a : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    fps1Mul (fun k ↦ a * f k) g n = a * fps1Mul f g n := by
  unfold fps1Mul
  simp_rw [mul_assoc, Finset.mul_sum]

lemma fps1Mul_smul_right (a : ℝ) (f g : ℕ → ℝ) (n : ℕ) :
    fps1Mul f (fun k ↦ a * g k) n = a * fps1Mul f g n := by
  rw [fps1Mul_comm, fps1Mul_smul_left, fps1Mul_comm]

lemma fps1Deriv_mul (f g : ℕ → ℝ) (n : ℕ) :
    fps1Deriv (fps1Mul f g) n = fps1Mul (fps1Deriv f) g n + fps1Mul f (fps1Deriv g) n := by
  unfold fps1Deriv fps1Mul
  rw [Finset.mul_sum]
  have hsplit : ∀ i ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : ℝ) * (f i * g (n + 1 - i)) =
        (i : ℝ) * f i * g (n + 1 - i) + f i * (((n + 1 - i : ℕ) : ℝ) * g (n + 1 - i)) := by
    intro i hi
    have hin : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hnat : (i : ℝ) + ((n + 1 - i : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.add_sub_of_le hin
    calc ((n + 1 : ℕ) : ℝ) * (f i * g (n + 1 - i))
        = ((i : ℝ) + ((n + 1 - i : ℕ) : ℝ)) * (f i * g (n + 1 - i)) := by rw [hnat]
      _ = (i : ℝ) * f i * g (n + 1 - i) + f i * (((n + 1 - i : ℕ) : ℝ) * g (n + 1 - i)) := by
          ring
  rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub]

lemma fps1Pow_eq_zero_of_lt {f : ℕ → ℝ} (hf0 : f 0 = 0) :
    ∀ d n, n < d → fps1Pow f d n = 0 := by
  intro d
  induction d with
  | zero => intro n h; omega
  | succ d ih =>
    intro n hn
    unfold fps1Pow fps1Mul
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases heq : i = n
    · subst heq; simp [hf0]
    · rw [ih i (by omega), zero_mul]

/-- Formal geometric inverse: $(1 - q f) \cdot \sum_{d \ge 0} q^d f^d = 1$ whenever $f(0) = 0$. -/
lemma fps1Geom_mul_one_sub (q : ℝ) {f : ℕ → ℝ} (hf0 : f 0 = 0) (n : ℕ) :
    fps1Mul (fun k ↦ fps1One k - q * f k) (fps1Geom q f) n = fps1One n := by
  rw [fps1Mul_sub_left, fps1One_mul, fps1Mul_smul_left]
  have hshift : fps1Mul f (fps1Geom q f) n =
      ∑ d ∈ Finset.range (n + 1), q ^ d * fps1Pow f (d + 1) n := by
    unfold fps1Mul fps1Geom
    have hext : ∀ i ∈ Finset.range (n + 1),
        f i * ∑ d ∈ Finset.range (n - i + 1), q ^ d * fps1Pow f d (n - i) =
        ∑ d ∈ Finset.range (n + 1), f i * (q ^ d * fps1Pow f d (n - i)) := by
      intro i hi
      rw [Finset.mul_sum]
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun d hd hnot ↦ ?_
      have hgt : n - i < d := by
        simp only [Finset.mem_range] at hd hnot; omega
      rw [fps1Pow_eq_zero_of_lt hf0 d (n - i) hgt, mul_zero, mul_zero]
    rw [Finset.sum_congr rfl hext, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hmul : ∑ i ∈ Finset.range (n + 1), f i * (q ^ d * fps1Pow f d (n - i)) =
        q ^ d * fps1Mul f (fps1Pow f d) n := by
      unfold fps1Mul
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hmul, fps1Mul_comm]
    rfl
  rw [hshift, Finset.mul_sum]
  unfold fps1Geom
  have hpow : ∀ d, q * (q ^ d * fps1Pow f (d + 1) n) = q ^ (d + 1) * fps1Pow f (d + 1) n := by
    intro d; rw [pow_succ']; ring
  simp_rw [hpow]
  have htel := Finset.sum_range_sub' (fun d ↦ q ^ d * fps1Pow f d n) (n + 1)
  have hdiff : ∑ d ∈ Finset.range (n + 1), q ^ d * fps1Pow f d n -
      ∑ d ∈ Finset.range (n + 1), q ^ (d + 1) * fps1Pow f (d + 1) n =
      q ^ 0 * fps1Pow f 0 n - q ^ (n + 1) * fps1Pow f (n + 1) n := by
    rw [← Finset.sum_sub_distrib, htel]
  rw [hdiff, pow_zero, one_mul, fps1Pow_eq_zero_of_lt hf0 (n + 1) n (Nat.lt_succ_self n),
    mul_zero, sub_zero]
  rfl

/-- Catalan generating series coefficients $w_0 = 0$, $w_{n+1} = (A / 2)^n C_n$, representing
$W(z) = \frac{1 - \sqrt{1 - 2 A z}}{A}$. -/
noncomputable def catalanSeriesCoeff (A : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (A / 2) ^ n * (catalan n : ℝ)

lemma catalanSeriesCoeff_nonneg {A : ℝ} (hA : 0 ≤ A) : ∀ n, 0 ≤ catalanSeriesCoeff A n
  | 0 => le_rfl
  | n + 1 => by unfold catalanSeriesCoeff; positivity

lemma catalan_le_four_pow (n : ℕ) : catalan n ≤ 4 ^ n := by
  rw [catalan_eq_centralBinom_div]
  have h1 : n.centralBinom / (n + 1) ≤ n.centralBinom := Nat.div_le_self _ _
  have h2 : n.centralBinom ≤ 2 ^ (2 * n) := by
    rw [Nat.centralBinom_eq_two_mul_choose]
    have hsum := Nat.sum_range_choose (2 * n)
    have hmem : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (f := fun k ↦ Nat.choose (2 * n) k) (fun _ _ ↦ Nat.zero_le _) hmem).trans
      hsum.le
  have h3 : 2 ^ (2 * n) = 4 ^ n := by
    rw [pow_mul]
    norm_num
  omega

lemma catalanSeriesCoeff_le {A : ℝ} (hA : 0 ≤ A) (n : ℕ) :
    catalanSeriesCoeff A (n + 1) ≤ (2 * A) ^ n := by
  unfold catalanSeriesCoeff
  have hcat : (catalan n : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast catalan_le_four_pow n
  calc (A / 2) ^ n * (catalan n : ℝ)
      ≤ (A / 2) ^ n * (4 : ℝ) ^ n := mul_le_mul_of_nonneg_left hcat (by positivity)
    _ = ((A / 2) * 4) ^ n := (mul_pow _ _ _).symm
    _ = (2 * A) ^ n := by ring

/-- Exact quadratic identity $W(z) = z + \frac{A}{2} W(z)^2$ for the Catalan generating series. -/
lemma catalanSeriesCoeff_quad (A : ℝ) (n : ℕ) :
    catalanSeriesCoeff A n =
      fps1Z n + (A / 2) * fps1Mul (catalanSeriesCoeff A) (catalanSeriesCoeff A) n := by
  match n with
  | 0 =>
    simp [catalanSeriesCoeff, fps1Z, fps1Mul]
  | 1 =>
    simp [catalanSeriesCoeff, fps1Z, fps1Mul, Finset.sum_range_succ]
  | n + 2 =>
    have hZ : fps1Z (n + 2) = 0 := by simp [fps1Z]
    rw [hZ, zero_add]
    unfold fps1Mul
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have h0 : catalanSeriesCoeff A 0 = 0 := rfl
    rw [Nat.sub_self, h0, zero_mul, mul_zero, add_zero, add_zero]
    have hsum : ∑ x ∈ Finset.range (n + 1),
        catalanSeriesCoeff A (x + 1) * catalanSeriesCoeff A (n + 2 - (x + 1)) =
        (A / 2) ^ n * ∑ x ∈ Finset.range (n + 1), (catalan x : ℝ) * (catalan (n - x) : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hxn : x ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hx)
      have hidx : n + 2 - (x + 1) = (n - x) + 1 := by omega
      rw [hidx]
      simp only [catalanSeriesCoeff]
      have hpow : (A / 2) ^ x * (A / 2) ^ (n - x) = (A / 2) ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hxn]
      calc (A / 2) ^ x * (catalan x : ℝ) * ((A / 2) ^ (n - x) * (catalan (n - x) : ℝ))
          = ((A / 2) ^ x * (A / 2) ^ (n - x)) * ((catalan x : ℝ) * (catalan (n - x) : ℝ)) := by
              ring
        _ = (A / 2) ^ n * ((catalan x : ℝ) * (catalan (n - x) : ℝ)) := by rw [hpow]
    rw [hsum]
    have hcat : (catalan (n + 1) : ℝ) =
        ∑ x ∈ Finset.range (n + 1), (catalan x : ℝ) * (catalan (n - x) : ℝ) := by
      rw [catalan_succ, Fin.sum_univ_eq_sum_range (fun x ↦ catalan x * catalan (n - x))]
      push_cast
      rfl
    rw [← hcat, ← mul_assoc, ← pow_succ']
    rfl

/-- Exact formal ODE $(1 - A W) W' = 1$ for the Catalan generating series. -/
lemma catalanSeriesCoeff_ode (A : ℝ) (n : ℕ) :
    fps1Deriv (catalanSeriesCoeff A) n =
      fps1One n + A * fps1Mul (catalanSeriesCoeff A) (fps1Deriv (catalanSeriesCoeff A)) n := by
  have hq : catalanSeriesCoeff A (n + 1) =
      fps1Z (n + 1) + (A / 2) * fps1Mul (catalanSeriesCoeff A) (catalanSeriesCoeff A) (n + 1) :=
    catalanSeriesCoeff_quad A (n + 1)
  have hD : fps1Deriv (catalanSeriesCoeff A) n =
      fps1Deriv fps1Z n + (A / 2) * fps1Deriv (fps1Mul (catalanSeriesCoeff A)
        (catalanSeriesCoeff A)) n := by
    unfold fps1Deriv
    rw [hq]
    ring
  have hDZ : fps1Deriv fps1Z n = fps1One n := by
    unfold fps1Deriv fps1Z fps1One
    cases n <;> simp
  rw [hD, hDZ, fps1Deriv_mul, fps1Mul_comm (fps1Deriv (catalanSeriesCoeff A))]
  ring

/-- Exact formal majorant ODE for $W(z)$:
$c W' = \frac{M}{1 - \frac{(r + 1) W}{\rho}} (r W' + 1)$
with $c = (r + 1) M$ and $A = (r + 1)^2 / \rho$. -/
lemma catalanSeriesCoeff_majorant_ode {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (r n : ℕ) :
    let c := ((r : ℝ) + 1) * M
    let A := ((r : ℝ) + 1) ^ 2 / ρ
    let q := ((r : ℝ) + 1) / ρ
    let w := catalanSeriesCoeff A
    c * fps1Deriv w n =
      M * fps1Mul (fps1Geom q w) (fun k ↦ (r : ℝ) * fps1Deriv w k + fps1One k) n := by
  intro c A q w
  have hrel : ∀ k, fps1Mul (fun j ↦ fps1One j - q * w j) (fun j ↦ c * fps1Deriv w j) k =
      M * ((r : ℝ) * fps1Deriv w k + fps1One k) := by
    intro k
    rw [fps1Mul_sub_left, fps1One_mul, fps1Mul_smul_left, fps1Mul_smul_right]
    have hode := catalanSeriesCoeff_ode A k
    have hqA : q * c = M * A := by
      dsimp only [c, A, q]
      field_simp [hρ.ne']
    have hcM : c = M * (r : ℝ) + M := by dsimp only [c]; ring
    calc c * fps1Deriv w k - q * (c * fps1Mul w (fps1Deriv w) k)
        = (M * (r : ℝ) + M) * fps1Deriv w k - (M * A) * fps1Mul w (fps1Deriv w) k := by
            rw [← hqA, ← hcM]; ring
      _ = M * ((r : ℝ) * fps1Deriv w k + (fps1Deriv w k - A * fps1Mul w (fps1Deriv w) k)) := by
            ring
      _ = M * ((r : ℝ) * fps1Deriv w k + fps1One k) := by rw [hode]; ring
  have hinv : fps1Mul (fps1Geom q w) (fun j ↦ fps1One j - q * w j) = fps1One := by
    funext k
    rw [fps1Mul_comm, fps1Geom_mul_one_sub q rfl]
  have hLHS : fps1Mul (fps1Geom q w)
      (fps1Mul (fun j ↦ fps1One j - q * w j) (fun j ↦ c * fps1Deriv w j)) n =
      c * fps1Deriv w n := by
    rw [← fps1Mul_assoc, hinv, fps1One_mul]
  have hRHS : fps1Mul (fps1Geom q w)
      (fps1Mul (fun j ↦ fps1One j - q * w j) (fun j ↦ c * fps1Deriv w j)) n =
      M * fps1Mul (fps1Geom q w) (fun k ↦ (r : ℝ) * fps1Deriv w k + fps1One k) n := by
    have heq : fps1Mul (fun j ↦ fps1One j - q * w j) (fun j ↦ c * fps1Deriv w j) =
        fun k ↦ M * ((r : ℝ) * fps1Deriv w k + fps1One k) := funext hrel
    rw [heq, fps1Mul_smul_right]
  exact hLHS.symm.trans hRHS

/-- Linear substitution $f(z) \mapsto f(y + c x)$ turning a univariate formal power series into a
bivariate formal power series in $(x, y)$. -/
def substLinear (c : ℝ) (f : ℕ → ℝ) (m k : ℕ) : ℝ :=
  f (m + k) * (Nat.choose (m + k) m : ℝ) * c ^ m

lemma substLinear_add (c : ℝ) (f g : ℕ → ℝ) (m k : ℕ) :
    substLinear c (fun n ↦ f n + g n) m k =
      fpsAdd (substLinear c f) (substLinear c g) m k := by
  unfold substLinear fpsAdd; ring

lemma substLinear_smul (c a : ℝ) (f : ℕ → ℝ) (m k : ℕ) :
    substLinear c (fun n ↦ a * f n) m k = fpsSmul a (substLinear c f) m k := by
  unfold substLinear fpsSmul; ring

lemma substLinear_one (c : ℝ) (m k : ℕ) :
    substLinear c fps1One m k = fpsOne m k := by
  unfold substLinear fps1One fpsOne
  by_cases hm : m = 0 ∧ k = 0
  · rcases hm with ⟨rfl, rfl⟩; simp
  · have hne : m + k ≠ 0 := by omega
    simp [hm]

/-- Vandermonde convolution for `substLinear`: $f(y + c x) g(y + c x) = (f g)(y + c x)$. -/
lemma substLinear_mul (c : ℝ) (f g : ℕ → ℝ) (m k : ℕ) :
    substLinear c (fps1Mul f g) m k = fpsMul (substLinear c f) (substLinear c g) m k := by
  unfold substLinear fps1Mul fpsMul
  rw [Finset.sum_mul, Finset.sum_mul]
  -- Group the RHS product sum by total degree `t = i + j ∈ range (m + k + 1)`.
  have hbij :
      ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
        f (i + j) * (Nat.choose (i + j) i : ℝ) * c ^ i *
          (g (m - i + (k - j)) * (Nat.choose (m - i + (k - j)) (m - i) : ℝ) * c ^ (m - i)) =
      ∑ t ∈ Finset.range (m + k + 1),
        f t * g (m + k - t) *
          (∑ i ∈ Finset.range (m + 1),
            (Nat.choose t i : ℝ) * (Nat.choose (m + k - t) (m - i) : ℝ)) * c ^ m := by
    have hinner : ∀ t ∈ Finset.range (m + k + 1),
        ∑ i ∈ Finset.range (m + 1),
          (Nat.choose t i : ℝ) * (Nat.choose (m + k - t) (m - i) : ℝ) =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          if i + j = t then (Nat.choose (i + j) i : ℝ) *
            (Nat.choose (m - i + (k - j)) (m - i) : ℝ) else 0 := by
      intro t ht
      have htm : t ≤ m + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      by_cases hcond : i ≤ t ∧ t - i ≤ k
      · rw [Finset.sum_eq_single (t - i)]
        · have h1 : i + (t - i) = t := by omega
          have h2 : m - i + (k - (t - i)) = m + k - t := by omega
          simp [h1, h2]
        · intro j _ hj; simp only [show ¬ (i + j = t) by omega, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · have hzero : (Nat.choose t i : ℝ) * (Nat.choose (m + k - t) (m - i) : ℝ) = 0 := by
          by_cases hit : i ≤ t
          · have hlt : m + k - t < m - i := by omega
            simp [Nat.choose_eq_zero_of_lt hlt]
          · simp [Nat.choose_eq_zero_of_lt (by omega : t < i)]
        rw [hzero]
        exact (Finset.sum_eq_zero fun j hj ↦ by
          have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          simp only [show ¬ (i + j = t) by omega, ↓reduceIte]).symm
    have hRHS :
        ∑ t ∈ Finset.range (m + k + 1),
          f t * g (m + k - t) *
            (∑ i ∈ Finset.range (m + 1),
              (Nat.choose t i : ℝ) * (Nat.choose (m + k - t) (m - i) : ℝ)) * c ^ m =
        ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
          ∑ t ∈ Finset.range (m + k + 1),
            if i + j = t then
              f (i + j) * (Nat.choose (i + j) i : ℝ) * c ^ i *
                (g (m - i + (k - j)) * (Nat.choose (m - i + (k - j)) (m - i) : ℝ) *
                  c ^ (m - i))
            else 0 := by
      calc ∑ t ∈ Finset.range (m + k + 1),
              f t * g (m + k - t) *
                (∑ i ∈ Finset.range (m + 1),
                  (Nat.choose t i : ℝ) * (Nat.choose (m + k - t) (m - i) : ℝ)) * c ^ m
          = ∑ t ∈ Finset.range (m + k + 1),
              ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
                if i + j = t then
                  f (i + j) * (Nat.choose (i + j) i : ℝ) * c ^ i *
                    (g (m - i + (k - j)) * (Nat.choose (m - i + (k - j)) (m - i) : ℝ) *
                      c ^ (m - i))
                else 0 := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              rw [hinner t ht, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              split_ifs with heq
              · have hsub : m + k - (i + j) = m - i + (k - j) := by omega
                have hpow : c ^ i * c ^ (m - i) = c ^ m := by
                  rw [← pow_add, Nat.add_sub_of_le him]
                rw [← heq, hsub, ← hpow]
                ring
              · simp
        _ = ∑ i ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (m + k + 1),
              ∑ j ∈ Finset.range (k + 1),
                if i + j = t then
                  f (i + j) * (Nat.choose (i + j) i : ℝ) * c ^ i *
                    (g (m - i + (k - j)) * (Nat.choose (m - i + (k - j)) (m - i) : ℝ) *
                      c ^ (m - i))
                else 0 := Finset.sum_comm
        _ = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
              ∑ t ∈ Finset.range (m + k + 1),
                if i + j = t then
                  f (i + j) * (Nat.choose (i + j) i : ℝ) * c ^ i *
                    (g (m - i + (k - j)) * (Nat.choose (m - i + (k - j)) (m - i) : ℝ) *
                      c ^ (m - i))
                else 0 := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hRHS]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [Finset.sum_eq_single (i + j)]
    · simp
    · intro t _ hne; simp only [Ne.symm hne, ↓reduceIte]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hbij]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htm : t ≤ m + k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hvand : ∑ i ∈ Finset.range (m + 1),
      (Nat.choose t i : ℝ) * (Nat.choose (m + k - t) (m - i) : ℝ) =
      (Nat.choose (m + k) m : ℝ) := by
    have hnat : ∑ i ∈ Finset.range (m + 1), Nat.choose t i * Nat.choose (m + k - t) (m - i) =
        Nat.choose (m + k) m := by
      have hv := Nat.add_choose_eq t (m + k - t) m
      rw [Nat.add_sub_of_le htm,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ Nat.choose t a *
          Nat.choose (m + k - t) b) m] at hv
      exact hv.symm
    exact_mod_cast hnat
  rw [hvand]

lemma substLinear_pow (c : ℝ) (f : ℕ → ℝ) (d m k : ℕ) :
    substLinear c (fps1Pow f d) m k = fpsPow (substLinear c f) d m k := by
  induction d generalizing m k with
  | zero => exact substLinear_one c m k
  | succ d ih =>
    unfold fps1Pow fpsPow
    rw [substLinear_mul]
    exact fpsMul_eq_of_eq_le (fun i _ j ↦ ih i j) (fun _ _ _ ↦ rfl) k

lemma choose_succ_mul_eq (n k : ℕ) :
    (k + 1) * Nat.choose (n + 1) (k + 1) = (n + 1) * Nat.choose n k := by
  by_cases h : k ≤ n
  · have h1 := Nat.choose_mul_factorial_mul_factorial h
    have h2 := Nat.choose_mul_factorial_mul_factorial (Nat.succ_le_succ h)
    rw [Nat.succ_sub_succ] at h2
    have hfac1 : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    have hfac2 : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    rw [hfac1, hfac2] at h2
    have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc (k + 1) * Nat.choose (n + 1) (k + 1) * (k.factorial * (n - k).factorial)
        = Nat.choose (n + 1) (k + 1) * ((k + 1) * k.factorial) * (n - k).factorial := by ring
      _ = (n + 1) * n.factorial := h2
      _ = (n + 1) * (Nat.choose n k * k.factorial * (n - k).factorial) := by rw [h1]
      _ = (n + 1) * Nat.choose n k * (k.factorial * (n - k).factorial) := by ring
  · have hlt1 : n < k := by omega
    have hlt2 : n + 1 < k + 1 := by omega
    simp [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]

lemma substLinear_derivX (c : ℝ) (f : ℕ → ℝ) (m k : ℕ) :
    fpsDerivX (substLinear c f) m k = fpsSmul c (substLinear c (fps1Deriv f)) m k := by
  unfold fpsDerivX substLinear fpsSmul fps1Deriv
  have hidx : m + 1 + k = m + k + 1 := by omega
  rw [hidx]
  have hchR : ((m + 1 : ℕ) : ℝ) * (Nat.choose (m + k + 1) (m + 1) : ℝ) =
      ((m + k + 1 : ℕ) : ℝ) * (Nat.choose (m + k) m : ℝ) := by
    exact_mod_cast choose_succ_mul_eq (m + k) m
  rw [pow_succ']
  calc ((m + 1 : ℕ) : ℝ) * (f (m + k + 1) * (Nat.choose (m + k + 1) (m + 1) : ℝ) * (c * c ^ m))
      = (((m + 1 : ℕ) : ℝ) * (Nat.choose (m + k + 1) (m + 1) : ℝ)) * (f (m + k + 1) * c * c ^ m) :=
          by ring
    _ = (((m + k + 1 : ℕ) : ℝ) * (Nat.choose (m + k) m : ℝ)) * (f (m + k + 1) * c * c ^ m) := by
          rw [hchR]
    _ = c * (((m + k + 1 : ℕ) : ℝ) * f (m + k + 1) * (Nat.choose (m + k) m : ℝ) * c ^ m) := by
          ring

lemma substLinear_derivY (c : ℝ) (f : ℕ → ℝ) (m k : ℕ) :
    fpsDerivY (substLinear c f) m k = substLinear c (fps1Deriv f) m k := by
  unfold fpsDerivY substLinear fps1Deriv
  have hch : (k + 1) * Nat.choose (m + (k + 1)) m = (m + k + 1) * Nat.choose (m + k) m := by
    have hsym1 : Nat.choose (m + (k + 1)) m = Nat.choose (m + k + 1) (k + 1) := by
      have : m + (k + 1) = m + k + 1 := by omega
      rw [this, ← Nat.choose_symm (by omega : m ≤ m + k + 1)]
      congr 1; omega
    have hsym2 : Nat.choose (m + k) m = Nat.choose (m + k) k := by
      rw [← Nat.choose_symm (by omega : m ≤ m + k)]
      congr 1; omega
    rw [hsym1, hsym2]
    exact choose_succ_mul_eq (m + k) k
  have hchR : ((k + 1 : ℕ) : ℝ) * (Nat.choose (m + (k + 1)) m : ℝ) =
      ((m + k + 1 : ℕ) : ℝ) * (Nat.choose (m + k) m : ℝ) := by
    exact_mod_cast hch
  have hidx : m + (k + 1) = m + k + 1 := by omega
  calc ((k + 1 : ℕ) : ℝ) * (f (m + (k + 1)) * (Nat.choose (m + (k + 1)) m : ℝ) * c ^ m)
      = (((k + 1 : ℕ) : ℝ) * (Nat.choose (m + (k + 1)) m : ℝ)) * (f (m + k + 1) * c ^ m) := by
          rw [hidx]; ring
    _ = (((m + k + 1 : ℕ) : ℝ) * (Nat.choose (m + k) m : ℝ)) * (f (m + k + 1) * c ^ m) := by
          rw [hchR]
    _ = ((m + k + 1 : ℕ) : ℝ) * f (m + k + 1) * (Nat.choose (m + k) m : ℝ) * c ^ m := by ring

lemma substLinear_geom (c q : ℝ) (f : ℕ → ℝ) (m k : ℕ) :
    substLinear c (fps1Geom q f) m k =
      ∑ d ∈ Finset.range (m + k + 1), q ^ d * fpsPow (substLinear c f) d m k := by
  conv_lhs => unfold substLinear fps1Geom
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [← substLinear_pow]
  unfold substLinear
  ring

lemma fpsMul_fpsY {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R) (m k : ℕ) :
    fpsMul u fpsY m k = if 1 ≤ k then u m (k - 1) else 0 := by
  unfold fpsMul fpsY
  rw [Finset.sum_eq_single m]
  · by_cases hk : 1 ≤ k
    · simp only [hk, ↓reduceIte]
      rw [Finset.sum_eq_single (k - 1)]
      · have hsub : k - (k - 1) = 1 := by omega
        simp [hsub]
      · intro j hj hne
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hne1 : k - j ≠ 1 := by omega
        simp [hne1]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne1 : k - j ≠ 1 := by omega
      simp [hne1]
  · intro i hi hne
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hmne : m - i ≠ 0 := by omega
    simp [hmne]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) hnot

/-- Binomial expansion $(y + u)^d = \sum_{p=0}^d \binom{d}{p} y^p u^{d - p}$ in bivariate FPS. -/
lemma fpsPow_add_y (u : ℕ → ℕ → ℝ) (d : ℕ) :
    ∀ m k, fpsPow (fpsAdd fpsY u) d m k =
      ∑ p ∈ Finset.range (d + 1),
        (Nat.choose d p : ℝ) * (if p ≤ k then fpsPow u (d - p) m (k - p) else 0) := by
  induction d with
  | zero =>
    intro m k
    simp [fpsPow]
  | succ d ih =>
    intro m k
    have hsplit : fpsPow (fpsAdd fpsY u) (d + 1) m k =
        fpsMul (fpsPow (fpsAdd fpsY u) d) fpsY m k +
          fpsMul (fpsPow (fpsAdd fpsY u) d) u m k := by
      change fpsMul (fpsPow (fpsAdd fpsY u) d) (fpsAdd fpsY u) m k = _
      unfold fpsMul fpsAdd
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hsplit, fpsMul_fpsY]
    have hterm1 : (if 1 ≤ k then fpsPow (fpsAdd fpsY u) d m (k - 1) else 0) =
        ∑ p ∈ Finset.range (d + 1),
          (Nat.choose d p : ℝ) * (if p + 1 ≤ k then fpsPow u (d - p) m (k - (p + 1)) else 0) := by
      by_cases hk : 1 ≤ k
      · simp only [hk, ↓reduceIte]
        rw [ih m (k - 1)]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        have hiff : p ≤ k - 1 ↔ p + 1 ≤ k := by omega
        have hsub : k - 1 - p = k - (p + 1) := by omega
        simp only [hiff, hsub]
      · simp only [hk, ↓reduceIte]
        exact (Finset.sum_eq_zero fun p _ ↦ by
          simp only [show ¬ (p + 1 ≤ k) by omega, ↓reduceIte, mul_zero]).symm
    have hterm2 : fpsMul (fpsPow (fpsAdd fpsY u) d) u m k =
        ∑ p ∈ Finset.range (d + 1),
          (Nat.choose d p : ℝ) * (if p ≤ k then fpsPow u (d + 1 - p) m (k - p) else 0) := by
      unfold fpsMul
      have hsub : ∀ i ∈ Finset.range (m + 1), ∀ j ∈ Finset.range (k + 1),
          fpsPow (fpsAdd fpsY u) d i j * u (m - i) (k - j) =
          ∑ p ∈ Finset.range (d + 1),
            (Nat.choose d p : ℝ) *
              ((if p ≤ j then fpsPow u (d - p) i (j - p) else 0) * u (m - i) (k - j)) := by
        intro i _ j _
        rw [ih i j, Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ by ring
      calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
              fpsPow (fpsAdd fpsY u) d i j * u (m - i) (k - j)
          = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
              ∑ p ∈ Finset.range (d + 1),
                (Nat.choose d p : ℝ) *
                  ((if p ≤ j then fpsPow u (d - p) i (j - p) else 0) * u (m - i) (k - j)) :=
            Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ hsub i hi j hj
        _ = ∑ p ∈ Finset.range (d + 1),
              (Nat.choose d p : ℝ) *
                (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
                  (if p ≤ j then fpsPow u (d - p) i (j - p) else 0) * u (m - i) (k - j)) := by
            rw [Finset.sum_comm]
            have : ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (m + 1),
                ∑ p ∈ Finset.range (d + 1),
                  (Nat.choose d p : ℝ) *
                    ((if p ≤ j then fpsPow u (d - p) i (j - p) else 0) * u (m - i) (k - j)) =
                ∑ p ∈ Finset.range (d + 1),
                  (Nat.choose d p : ℝ) *
                    (∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (k + 1),
                      (if p ≤ j then fpsPow u (d - p) i (j - p) else 0) *
                        u (m - i) (k - j)) := by
              trans ∑ j ∈ Finset.range (k + 1), ∑ p ∈ Finset.range (d + 1),
                  ∑ i ∈ Finset.range (m + 1),
                    (Nat.choose d p : ℝ) *
                      ((if p ≤ j then fpsPow u (d - p) i (j - p) else 0) * u (m - i) (k - j))
              · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
              · rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun p _ ↦ ?_
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [Finset.mul_sum]
            exact this
        _ = ∑ p ∈ Finset.range (d + 1),
              (Nat.choose d p : ℝ) *
                (if p ≤ k then fpsPow u (d + 1 - p) m (k - p) else 0) := by
            refine Finset.sum_congr rfl fun p hp ↦ ?_
            have hpd : p ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
            congr 1
            by_cases hpk : p ≤ k
            · simp only [hpk, ↓reduceIte]
              have hdsub : d + 1 - p = (d - p) + 1 := by omega
              rw [hdsub]
              change _ = fpsMul (fpsPow u (d - p)) u m (k - p)
              unfold fpsMul
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              have hite : ∑ x ∈ Finset.range (k + 1),
                  (if p ≤ x then fpsPow u (d - p) i (x - p) else 0) * u (m - i) (k - x) =
                  ∑ x ∈ (Finset.range (k + 1)).filter (fun x ↦ p ≤ x),
                    fpsPow u (d - p) i (x - p) * u (m - i) (k - x) := by
                rw [Finset.sum_filter]
                refine Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
              rw [hite]
              refine Finset.sum_bij (fun j _ ↦ j - p) ?_ ?_ ?_ ?_
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega
              · intro j₁ h₁ j₂ h₂ heq
                simp only [Finset.mem_filter] at h₁ h₂; omega
              · intro b hb
                simp only [Finset.mem_range] at hb
                exact ⟨b + p, Finset.mem_filter.mpr
                  ⟨Finset.mem_range.mpr (by omega), by omega⟩, by omega⟩
              · intro j hj
                simp only [Finset.mem_filter, Finset.mem_range] at hj
                have hsubk : k - p - (j - p) = k - j := by omega
                rw [hsubk]
            · simp only [hpk, ↓reduceIte]
              refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j hj ↦ ?_
              have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              simp only [show ¬ (p ≤ j) by omega, ↓reduceIte, zero_mul]
    rw [hterm1, hterm2]
    -- Combine via Pascal's identity `choose (d + 1) (p + 1) = choose d p + choose d (p + 1)`.
    rw [Finset.sum_range_succ' (fun p ↦ (Nat.choose (d + 1) p : ℝ) *
      (if p ≤ k then fpsPow u (d + 1 - p) m (k - p) else 0)) (d + 1)]
    rw [Finset.sum_range_succ' (fun p ↦ (Nat.choose d p : ℝ) *
      (if p ≤ k then fpsPow u (d + 1 - p) m (k - p) else 0)) d]
    rw [Finset.sum_range_succ (fun p ↦ (Nat.choose d p : ℝ) *
      (if p + 1 ≤ k then fpsPow u (d - p) m (k - (p + 1)) else 0)) d]
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      Nat.sub_zero, Nat.zero_le, ↓reduceIte]
    have hsplit_sum :
        ∑ p ∈ Finset.range (d + 1),
          (Nat.choose (d + 1) (p + 1) : ℝ) *
            (if p + 1 ≤ k then fpsPow u (d + 1 - (p + 1)) m (k - (p + 1)) else 0) =
        ∑ p ∈ Finset.range d,
          (Nat.choose (d + 1) (p + 1) : ℝ) *
            (if p + 1 ≤ k then fpsPow u (d - p) m (k - (p + 1)) else 0) +
          (if d + 1 ≤ k then fpsPow u 0 m (k - (d + 1)) else 0) := by
      rw [Finset.sum_range_succ]
      simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, Nat.add_sub_add_right]
    rw [hsplit_sum]
    have hmid :
        ∑ p ∈ Finset.range d,
          (Nat.choose d p : ℝ) *
            (if p + 1 ≤ k then fpsPow u (d - p) m (k - (p + 1)) else 0) +
        ∑ p ∈ Finset.range d,
          (Nat.choose d (p + 1) : ℝ) *
            (if p + 1 ≤ k then fpsPow u (d + 1 - (p + 1)) m (k - (p + 1)) else 0) =
        ∑ p ∈ Finset.range d,
          (Nat.choose (d + 1) (p + 1) : ℝ) *
            (if p + 1 ≤ k then fpsPow u (d - p) m (k - (p + 1)) else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hpas : (Nat.choose (d + 1) (p + 1) : ℝ) =
          (Nat.choose d p : ℝ) + (Nat.choose d (p + 1) : ℝ) := by
        exact_mod_cast Nat.choose_succ_succ d p
      rw [hpas, Nat.add_sub_add_right]
      ring
    linarith

lemma fpsPow_smul (a : ℝ) (u : ℕ → ℕ → ℝ) (d m k : ℕ) :
    fpsPow (fpsSmul a u) d m k = a ^ d * fpsPow u d m k := by
  induction d generalizing m k with
  | zero =>
    change (fpsOne : ℕ → ℕ → ℝ) m k = a ^ 0 * (fpsOne : ℕ → ℕ → ℝ) m k
    rw [pow_zero, one_mul]
  | succ d ih =>
    change fpsMul (fpsPow (fpsSmul a u) d) (fpsSmul a u) m k =
      a ^ (d + 1) * fpsMul (fpsPow u d) u m k
    unfold fpsMul
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ih i j, pow_succ]
    unfold fpsSmul
    ring

/-- **Kovalevskaya's explicit algebraic majorant series** for an $r$-component system (with $r = 1$
for a single scalar PDE):
$$V_{M, \rho, r}(x, y) = W(y + c x) = \frac{1 - \sqrt{1 - 2 A (y + c x)}}{A},
  \qquad c = (r + 1) M, \quad A = \frac{(r + 1)^2}{\rho}.$$ -/
noncomputable def majorantV (M ρ : ℝ) (r : ℕ) : ℕ → ℕ → ℝ :=
  substLinear (((r : ℝ) + 1) * M) (catalanSeriesCoeff (((r : ℝ) + 1) ^ 2 / ρ))

lemma majorantV_nonneg {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (r m k : ℕ) :
    0 ≤ majorantV M ρ r m k := by
  unfold majorantV substLinear
  have hA : 0 ≤ ((r : ℝ) + 1) ^ 2 / ρ := by positivity
  have hc : 0 ≤ ((r : ℝ) + 1) * M := by positivity
  exact mul_nonneg (mul_nonneg (catalanSeriesCoeff_nonneg hA _) (Nat.cast_nonneg _))
    (pow_nonneg hc _)

lemma majorantV_zero_zero (M ρ : ℝ) (r : ℕ) : majorantV M ρ r 0 0 = 0 := by
  simp [majorantV, substLinear, catalanSeriesCoeff]

lemma majorantV_ge_y {M ρ : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (r m k : ℕ) :
    fpsY m k ≤ majorantV M ρ r m k := by
  unfold fpsY
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    simp [majorantV, substLinear, catalanSeriesCoeff]
  · exact majorantV_nonneg hM hρ r m k

/-- **Key majorant inequality:** for any $M > 0, \rho > 0, r \in \mathbb{N}$, the explicit
algebraic series $V = \mathrm{majorantV}(M, \rho, r)$ satisfies the formal PDE identity
$$\partial_x V = \left(\sum_{d \ge 0} M \left(\frac{r + 1}{\rho}\right)^d V^d\right)
  (r \partial_y V + 1),$$
and therefore dominates the geometric majorant with $(y + r V)$ in place of $(r + 1) V$. -/
theorem majorantV_pde_exact {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (r m k : ℕ) :
    fpsDerivX (majorantV M ρ r) m k =
      fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow (majorantV M ρ r) d i j)
        (fun i j ↦ (r : ℝ) * fpsDerivY (majorantV M ρ r) i j + fpsOne i j) m k := by
  set c : ℝ := ((r : ℝ) + 1) * M
  set A : ℝ := ((r : ℝ) + 1) ^ 2 / ρ
  set q : ℝ := ((r : ℝ) + 1) / ρ
  set w : ℕ → ℝ := catalanSeriesCoeff A
  have h1 : fpsDerivX (majorantV M ρ r) m k =
      substLinear c (fun n ↦ c * fps1Deriv w n) m k := by
    unfold majorantV
    rw [substLinear_derivX, substLinear_smul]
  have h2 : (fun n ↦ c * fps1Deriv w n) =
      fun n ↦ M * fps1Mul (fps1Geom q w) (fun j ↦ (r : ℝ) * fps1Deriv w j + fps1One j) n :=
    funext fun n ↦ catalanSeriesCoeff_majorant_ode hM hρ r n
  rw [h1, h2, substLinear_smul]
  have hmul_sub : substLinear c
      (fps1Mul (fps1Geom q w) (fun j ↦ (r : ℝ) * fps1Deriv w j + fps1One j)) m k =
      fpsMul (substLinear c (fps1Geom q w))
        (substLinear c (fun j ↦ (r : ℝ) * fps1Deriv w j + fps1One j)) m k :=
    substLinear_mul c _ _ m k
  have hsmul : fpsSmul M (substLinear c
      (fps1Mul (fps1Geom q w) (fun j ↦ (r : ℝ) * fps1Deriv w j + fps1One j))) m k =
      fpsMul (fun i j ↦ M * substLinear c (fps1Geom q w) i j)
        (substLinear c (fun n ↦ (r : ℝ) * fps1Deriv w n + fps1One n)) m k := by
    unfold fpsSmul
    rw [hmul_sub]
    unfold fpsMul
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hL : ∀ i ≤ m, ∀ j,
      M * substLinear c (fps1Geom q w) i j =
        ∑ d ∈ Finset.range (i + j + 1),
          M * q ^ d * fpsPow (majorantV M ρ r) d i j := by
    intro i _ j
    rw [substLinear_geom, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ by unfold majorantV; ring
  have hR : ∀ i ≤ m, ∀ j,
      substLinear c (fun n ↦ (r : ℝ) * fps1Deriv w n + fps1One n) i j =
        (r : ℝ) * fpsDerivY (majorantV M ρ r) i j + fpsOne i j := by
    intro i _ j
    rw [substLinear_add]
    unfold fpsAdd
    rw [substLinear_smul, substLinear_one]
    unfold fpsSmul majorantV
    rw [substLinear_derivY]
  rw [hsmul]
  exact fpsMul_eq_of_eq_le hL hR k

/-- **Scalar supersolution theorem:** for $M > 0, \rho > 0$, $V = \mathrm{majorantV}(M, \rho, 1)$
is a supersolution of Kovalevskaya's scalar majorant PDE with $F_{\mathrm{maj}} = G_{\mathrm{maj}}
= \mathrm{majorantBiv}(M, \rho)$. -/
theorem majorantV_supersolution_scalar {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (m k : ℕ) :
    fpsMul (fpsComp (majorantBiv M ρ) (majorantV M ρ 1)) (fpsDerivY (majorantV M ρ 1)) m k +
      fpsComp (majorantBiv M ρ) (majorantV M ρ 1) m k ≤
      fpsDerivX (majorantV M ρ 1) m k := by
  set V := majorantV M ρ 1
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j ↦ majorantV_nonneg hM.le hρ 1 i j
  have hV00 : V 0 0 = 0 := majorantV_zero_zero M ρ 1
  have hcomp_le : ∀ i j, fpsComp (majorantBiv M ρ) V i j ≤
      ∑ d ∈ Finset.range (i + j + 1), M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j := by
    intro i j
    -- Rewrite `fpsComp (majorantBiv M ρ) V i j` by grouping `d = p + q ≤ i + j`.
    have hcomp_eq : fpsComp (majorantBiv M ρ) V i j =
        ∑ d ∈ Finset.range (i + j + 1), M / ρ ^ d * fpsPow (fpsAdd fpsY V) d i j := by
      unfold fpsComp majorantBiv
      simp_rw [fpsPow_add_y, Finset.mul_sum]
      -- Both sides equal the sum over `(p, q)` with `p ≤ j` and `p + q ≤ i + j`.
      trans ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (i + j - p + 1),
          M * (Nat.choose (p + q) p : ℝ) / ρ ^ (p + q) * fpsPow V q i (j - p)
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpj : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hnot ↦ ?_).symm
        have hgt : i + (j - p) < q := by
          simp only [Finset.mem_range] at hq hnot; omega
        rw [fpsPow_eq_zero_of_lt hV00 q i (j - p) hgt, mul_zero]
      · rw [← Finset.sum_sigma (Finset.range (j + 1)) (fun p ↦ Finset.range (i + j - p + 1))
            (fun a ↦ M * (Nat.choose (a.1 + a.2) a.1 : ℝ) / ρ ^ (a.1 + a.2) *
              fpsPow V a.2 i (j - a.1))]
        have hR : ∑ d ∈ Finset.range (i + j + 1),
            ∑ p ∈ Finset.range (d + 1),
              M / ρ ^ d * ((Nat.choose d p : ℝ) *
                (if p ≤ j then fpsPow V (d - p) i (j - p) else 0)) =
            ∑ a ∈ ((Finset.range (i + j + 1)).sigma (fun d ↦ Finset.range (d + 1))).filter
              (fun a ↦ a.2 ≤ j),
              M / ρ ^ a.1 * ((Nat.choose a.1 a.2 : ℝ) * fpsPow V (a.1 - a.2) i (j - a.2)) := by
          rw [← Finset.sum_sigma (Finset.range (i + j + 1)) (fun d ↦ Finset.range (d + 1))
            (fun a ↦ M / ρ ^ a.1 * ((Nat.choose a.1 a.2 : ℝ) *
              (if a.2 ≤ j then fpsPow V (a.1 - a.2) i (j - a.2) else 0)))]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          split_ifs <;> ring
        rw [hR]
        refine Finset.sum_bij (fun a _ ↦ ⟨a.1 + a.2, a.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨p, q⟩ ha
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at ha ⊢
          omega
        · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢
          omega
        · intro ⟨d, p⟩ ha
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at ha
          refine ⟨⟨p, d - p⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simp [Nat.add_sub_of_le (by omega : p ≤ d)]
        · intro ⟨p, q⟩ _
          simp only [Nat.add_sub_cancel_left]
          ring
    rw [hcomp_eq]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hadd_le : ∀ a b, fpsAdd fpsY V a b ≤ fpsSmul (((1 : ℕ) : ℝ) + 1) V a b := by
      intro a b
      unfold fpsAdd fpsSmul
      have hy : fpsY a b ≤ V a b := majorantV_ge_y hM.le hρ 1 a b
      norm_num
      linarith
    have hpow_le : fpsPow (fpsAdd fpsY V) d i j ≤
        (((1 : ℕ) : ℝ) + 1) ^ d * fpsPow V d i j := by
      rw [← fpsPow_smul]
      exact fpsPow_mono_le
        (fun a _ b ↦ add_nonneg (by unfold fpsY; split_ifs <;> norm_num) (hV0 a b))
        (fun a _ b ↦ hadd_le a b) d i le_rfl j
    calc M / ρ ^ d * fpsPow (fpsAdd fpsY V) d i j
        ≤ M / ρ ^ d * ((((1 : ℕ) : ℝ) + 1) ^ d * fpsPow V d i j) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j := by ring
  have hRHS_eq : fpsDerivX V m k =
      fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j)
        (fun i j ↦ fpsDerivY V i j + fpsOne i j) m k := by
    have h := majorantV_pde_exact hM hρ 1 m k
    rw [h]
    refine fpsMul_eq_of_eq_le (fun i _ j ↦ Finset.sum_congr rfl fun d _ ↦ ?_)
      (fun i _ j ↦ by simp [V]) k
    change M * ((((1 : ℕ) : ℝ) + 1) / ρ) ^ d * fpsPow V d i j = _
    rw [div_pow]; ring
  rw [hRHS_eq]
  have hsplit_rhs :
      fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j)
        (fun i j ↦ fpsDerivY V i j + fpsOne i j) m k =
      fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j)
        (fpsDerivY V) m k +
      (∑ d ∈ Finset.range (m + k + 1),
        M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d m k) := by
    have hadd : fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j)
        (fun i j ↦ fpsDerivY V i j + fpsOne i j) m k =
      fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j)
        (fpsDerivY V) m k +
      fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((1 : ℕ) : ℝ) + 1) ^ d / ρ ^ d * fpsPow V d i j)
        fpsOne m k := by
      unfold fpsMul
      simp_rw [mul_add, Finset.sum_add_distrib]
    rw [hadd, fpsMul_fpsOne]
  rw [hsplit_rhs]
  refine add_le_add ?_ (hcomp_le m k)
  exact fpsMul_mono_le
    (fun i hi j ↦ fpsComp_nonneg_le (majorantBiv_nonneg hM.le hρ) (fun a _ b ↦ hV0 a b) i hi j)
    (fun i _ j ↦ mul_nonneg (Nat.cast_nonneg _) (hV0 i (j + 1)))
    (fun i _ j ↦ hcomp_le i j)
    (fun _ _ _ ↦ le_rfl) k

/-- **Summability and explicit upper bound for `majorantV`:** whenever $R_x, R_y \ge 0$ satisfy
$2 A (c R_x + R_y) < 1$ (where $c = (r + 1) M$ and $A = (r + 1)^2 / \rho$), the bivariate series
$\sum_{m, k} V_{m, k} R_x^m R_y^k$ converges with sum bounded by
$\frac{c R_x + R_y}{1 - 2 A (c R_x + R_y)}$. -/
theorem majorantV_summable {M ρ R_x R_y : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) (r : ℕ)
    (hradius : 2 * (((r : ℝ) + 1) ^ 2 / ρ) * ((((r : ℝ) + 1) * M) * R_x + R_y) < 1) :
    Summable (fun p : ℕ × ℕ ↦ majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2) ∧
    ∑' p : ℕ × ℕ, majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2 ≤
      ((((r : ℝ) + 1) * M) * R_x + R_y) /
        (1 - 2 * (((r : ℝ) + 1) ^ 2 / ρ) * ((((r : ℝ) + 1) * M) * R_x + R_y)) := by
  set c : ℝ := ((r : ℝ) + 1) * M
  set A : ℝ := ((r : ℝ) + 1) ^ 2 / ρ
  set z : ℝ := c * R_x + R_y
  have hc : 0 < c := by positivity
  have hA : 0 < A := by positivity
  have hz : 0 ≤ z := by positivity
  have hterm_nn : ∀ p : ℕ × ℕ, 0 ≤ majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2 := fun p ↦
    mul_nonneg (mul_nonneg (majorantV_nonneg hM.le hρ r p.1 p.2) (pow_nonneg hRx _))
      (pow_nonneg hRy _)
  have hgeom : HasSum (fun n : ℕ ↦ z * (2 * A * z) ^ n) (z / (1 - 2 * A * z)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (by positivity) hradius).mul_left z
  have hhom : ∀ n : ℕ,
      ∑ p ∈ Finset.antidiagonal n, majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2 =
        catalanSeriesCoeff A n * z ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ majorantV M ρ r a b * R_x ^ a * R_y ^ b) n]
    have hbin : z ^ n = ∑ i ∈ Finset.range (n + 1),
        (c * R_x) ^ i * R_y ^ (n - i) * (Nat.choose n i : ℝ) := by
      simpa [z] using add_pow (c * R_x) R_y n
    rw [hbin, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hterm_eq : majorantV M ρ r i (n - i) =
        catalanSeriesCoeff A n * (Nat.choose n i : ℝ) * c ^ i := by
      change catalanSeriesCoeff A (i + (n - i)) * (Nat.choose (i + (n - i)) i : ℝ) * c ^ i = _
      rw [Nat.add_sub_of_le hin]
    rw [hterm_eq, mul_pow c R_x i]
    ring
  have hle_bound : ∀ s : Finset (ℕ × ℕ),
      ∑ p ∈ s, majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2 ≤ z / (1 - 2 * A * z) := by
    intro s
    let N := s.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) + 1
    have hsub : s ⊆ (Finset.range N).biUnion Finset.antidiagonal := by
      intro p hp
      rw [Finset.mem_biUnion]
      refine ⟨p.1 + p.2, Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
      exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hp)
    have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) Finset.antidiagonal := by
      intro n₁ _ n₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
    calc ∑ p ∈ s, majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2
        ≤ ∑ p ∈ (Finset.range N).biUnion Finset.antidiagonal,
            majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hterm_nn _
      _ = ∑ n ∈ Finset.range N,
            ∑ p ∈ Finset.antidiagonal n, majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2 :=
          Finset.sum_biUnion hdisj
      _ = ∑ n ∈ Finset.range N, catalanSeriesCoeff A n * z ^ n :=
          Finset.sum_congr rfl fun n _ ↦ hhom n
      _ ≤ ∑ n ∈ Finset.range N, z * (2 * A * z) ^ n := by
          cases N with
          | zero => simp
          | succ N' =>
            rw [Finset.sum_range_succ' (fun n ↦ catalanSeriesCoeff A n * z ^ n) N']
            simp only [catalanSeriesCoeff, zero_mul, add_zero]
            have hle1 : ∑ k ∈ Finset.range N', catalanSeriesCoeff A (k + 1) * z ^ (k + 1) ≤
                ∑ k ∈ Finset.range N', z * (2 * A * z) ^ k := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              have hcat := catalanSeriesCoeff_le hA.le k
              calc catalanSeriesCoeff A (k + 1) * z ^ (k + 1)
                  ≤ (2 * A) ^ k * z ^ (k + 1) :=
                    mul_le_mul_of_nonneg_right hcat (pow_nonneg hz _)
                _ = z * (2 * A * z) ^ k := by rw [pow_succ', mul_pow (2 * A) z k]; ring
            exact hle1.trans (Finset.sum_le_sum_of_subset_of_nonneg
              (Finset.range_mono (Nat.le_succ N')) fun _ _ _ ↦ by positivity)
      _ ≤ ∑' n : ℕ, z * (2 * A * z) ^ n :=
          hgeom.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
      _ = z / (1 - 2 * A * z) := hgeom.tsum_eq
  have hsum : Summable (fun p : ℕ × ℕ ↦ majorantV M ρ r p.1 p.2 * R_x ^ p.1 * R_y ^ p.2) :=
    summable_of_sum_le hterm_nn hle_bound
  exact ⟨hsum, hsum.tsum_le_of_sum_le hle_bound⟩

/-!
## Part 6: Analytic Evaluation, Termwise Differentiation, and the Cauchy–Kovalevskaya Theorem
-/

/-- Evaluation of a bivariate complex power series $\sum_{m, k} u_{m, k} x^m y^k$. -/
noncomputable def bivEval (u : ℕ → ℕ → ℂ) (x y : ℂ) : ℂ :=
  ∑' p : ℕ × ℕ, u p.1 p.2 * x ^ p.1 * y ^ p.2

/-- Absolute summability of a bivariate complex power series at nonnegative radii `(R_x, R_y)`. -/
def BivAbsSummable (u : ℕ → ℕ → ℂ) (R_x R_y : ℝ) : Prop :=
  Summable (fun p : ℕ × ℕ ↦ ‖u p.1 p.2‖ * R_x ^ p.1 * R_y ^ p.2)

/-- Absolute sum $\sum_{m, k} \|u_{m, k}\| R_x^m R_y^k$. -/
noncomputable def bivAbsSum (u : ℕ → ℕ → ℂ) (R_x R_y : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ, ‖u p.1 p.2‖ * R_x ^ p.1 * R_y ^ p.2

lemma bivAbsSummable_mono {u : ℕ → ℕ → ℂ} {r_x R_x r_y R_y : ℝ}
    (hrx : 0 ≤ r_x) (hry : 0 ≤ r_y) (hx : r_x ≤ R_x) (hy : r_y ≤ R_y)
    (hu : BivAbsSummable u R_x R_y) : BivAbsSummable u r_x r_y := by
  refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_) hu
  have h1 : r_x ^ p.1 ≤ R_x ^ p.1 := pow_le_pow_left₀ hrx hx p.1
  have h2 : r_y ^ p.2 ≤ R_y ^ p.2 := pow_le_pow_left₀ hry hy p.2
  have h3 : r_x ^ p.1 * r_y ^ p.2 ≤ R_x ^ p.1 * R_y ^ p.2 :=
    mul_le_mul h1 h2 (pow_nonneg hry _) (pow_nonneg (hrx.trans hx) _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h3 (norm_nonneg (u p.1 p.2))

lemma bivAbsSum_mono {u : ℕ → ℕ → ℂ} {r_x R_x r_y R_y : ℝ}
    (hrx : 0 ≤ r_x) (hry : 0 ≤ r_y) (hx : r_x ≤ R_x) (hy : r_y ≤ R_y)
    (hu : BivAbsSummable u R_x R_y) : bivAbsSum u r_x r_y ≤ bivAbsSum u R_x R_y := by
  refine (bivAbsSummable_mono hrx hry hx hy hu).tsum_le_tsum (fun p ↦ ?_) hu
  have h1 : r_x ^ p.1 ≤ R_x ^ p.1 := pow_le_pow_left₀ hrx hx p.1
  have h2 : r_y ^ p.2 ≤ R_y ^ p.2 := pow_le_pow_left₀ hry hy p.2
  have h3 : r_x ^ p.1 * r_y ^ p.2 ≤ R_x ^ p.1 * R_y ^ p.2 :=
    mul_le_mul h1 h2 (pow_nonneg hry _) (pow_nonneg (hrx.trans hx) _)
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_left h3 (norm_nonneg (u p.1 p.2))

lemma bivEval_summable {u : ℕ → ℕ → ℂ} {x y : ℂ} (hu : BivAbsSummable u ‖x‖ ‖y‖) :
    Summable (fun p : ℕ × ℕ ↦ u p.1 p.2 * x ^ p.1 * y ^ p.2) := by
  refine Summable.of_norm_bounded hu fun p ↦ ?_
  simp [norm_pow]

lemma norm_bivEval_le {u : ℕ → ℕ → ℂ} {x y : ℂ} (hu : BivAbsSummable u ‖x‖ ‖y‖) :
    ‖bivEval u x y‖ ≤ bivAbsSum u ‖x‖ ‖y‖ := by
  unfold bivEval bivAbsSum
  have hnorm : Summable (fun p : ℕ × ℕ ↦ ‖u p.1 p.2 * x ^ p.1 * y ^ p.2‖) := by
    refine hu.congr fun p ↦ ?_; simp [norm_pow]
  calc ‖∑' p : ℕ × ℕ, u p.1 p.2 * x ^ p.1 * y ^ p.2‖
      ≤ ∑' p : ℕ × ℕ, ‖u p.1 p.2 * x ^ p.1 * y ^ p.2‖ := norm_tsum_le_tsum_norm hnorm
    _ = ∑' p : ℕ × ℕ, ‖u p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by
        refine tsum_congr fun p ↦ ?_; simp [norm_pow]

lemma bivAbsSum_nonneg (u : ℕ → ℕ → ℂ) {R_x R_y : ℝ} (hRx : 0 ≤ R_x) (hRy : 0 ≤ R_y) :
    0 ≤ bivAbsSum u R_x R_y :=
  tsum_nonneg fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hRx _))
    (pow_nonneg hRy _)

lemma bivEval_add {u v : ℕ → ℕ → ℂ} {x y : ℂ}
    (hu : BivAbsSummable u ‖x‖ ‖y‖) (hv : BivAbsSummable v ‖x‖ ‖y‖) :
    BivAbsSummable (fpsAdd u v) ‖x‖ ‖y‖ ∧
    bivEval (fpsAdd u v) x y = bivEval u x y + bivEval v x y := by
  refine ⟨?_, ?_⟩
  · refine Summable.of_nonneg_of_le (fun p ↦ by positivity) (fun p ↦ ?_) (hu.add hv)
    unfold fpsAdd
    calc ‖u p.1 p.2 + v p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2
        ≤ (‖u p.1 p.2‖ + ‖v p.1 p.2‖) * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by
          gcongr; exact norm_add_le _ _
      _ = ‖u p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 + ‖v p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by ring
  · unfold bivEval fpsAdd
    rw [← (bivEval_summable hu).tsum_add (bivEval_summable hv)]
    refine tsum_congr fun p ↦ by ring

/-- Helper: Cauchy product of two absolutely summable bivariate real series. -/
lemma fpsMul_tsum_real {u v : ℕ → ℕ → ℝ} {x y : ℝ}
    (hu : Summable (fun p : ℕ × ℕ ↦ ‖u p.1 p.2 * x ^ p.1 * y ^ p.2‖))
    (hv : Summable (fun p : ℕ × ℕ ↦ ‖v p.1 p.2 * x ^ p.1 * y ^ p.2‖)) :
    HasSum (fun p : ℕ × ℕ ↦ fpsMul u v p.1 p.2 * x ^ p.1 * y ^ p.2)
      ((∑' p : ℕ × ℕ, u p.1 p.2 * x ^ p.1 * y ^ p.2) *
        (∑' q : ℕ × ℕ, v q.1 q.2 * x ^ q.1 * y ^ q.2)) := by
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℝ := fun pq ↦
    (u pq.1.1 pq.1.2 * x ^ pq.1.1 * y ^ pq.1.2) * (v pq.2.1 pq.2.2 * x ^ pq.2.1 * y ^ pq.2.2)
  have hfnorm : Summable (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ ‖f pq‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun p ↦ ?_, ?_⟩
    · refine (hv.mul_left ‖u p.1 p.2 * x ^ p.1 * y ^ p.2‖).congr fun q ↦ ?_
      simp [f, norm_mul]
    · have hts : (fun p : ℕ × ℕ ↦ ∑' q : ℕ × ℕ, ‖f (p, q)‖) =
          fun p ↦ ‖u p.1 p.2 * x ^ p.1 * y ^ p.2‖ *
            ∑' q : ℕ × ℕ, ‖v q.1 q.2 * x ^ q.1 * y ^ q.2‖ := by
        ext p
        rw [← tsum_mul_left]
        refine tsum_congr fun q ↦ by simp [f, norm_mul]
      rw [hts]
      exact hu.mul_right _
  have hf : Summable f := hfnorm.of_norm
  have htot : ∑' pq : (ℕ × ℕ) × (ℕ × ℕ), f pq =
      (∑' p : ℕ × ℕ, u p.1 p.2 * x ^ p.1 * y ^ p.2) *
        (∑' q : ℕ × ℕ, v q.1 q.2 * x ^ q.1 * y ^ q.2) := by
    rw [hf.tsum_prod]
    simp_rw [f, tsum_mul_left, tsum_mul_right]
  have hfib := (htot ▸ hf.hasSum).tsum_fiberwise
    (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  refine hfib.congr_fun fun mn ↦ ?_
  let π : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun pq ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
  let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.range (mn.1 + 1) ×ˢ Finset.range (mn.2 + 1)).image
      (fun ij ↦ ((ij.1, ij.2), (mn.1 - ij.1, mn.2 - ij.2)))
  have hmem : ∀ pq : (ℕ × ℕ) × (ℕ × ℕ), pq ∈ π ⁻¹' {mn} ↔ pq ∈ S := by
    intro ⟨⟨i, j⟩, ⟨i', j'⟩⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, π, S, Finset.mem_image,
      Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hi, hj⟩
      exact ⟨(i, j), ⟨by omega, by omega⟩, ⟨rfl, rfl⟩, ⟨by omega, by omega⟩⟩
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      exact Prod.ext (by omega) (by omega)
  have htsum_eq : ∑' b : π ⁻¹' {mn}, f b = ∑ pq ∈ S, f pq := by
    rw [tsum_subtype (π ⁻¹' {mn}) f]
    rw [tsum_eq_sum (s := S) (fun pq hpq ↦ by
      rw [Set.indicator_of_notMem (by rwa [hmem])])]
    refine Finset.sum_congr rfl fun pq hpq ↦ by
      rw [Set.indicator_of_mem ((hmem pq).mpr hpq)]
  rw [htsum_eq]
  rw [Finset.sum_image (by
    intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    simp only [Prod.mk.injEq] at heq
    exact Prod.ext heq.1.1 heq.1.2)]
  rw [Finset.sum_product]
  unfold fpsMul
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i ≤ mn.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjk : j ≤ mn.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hpx : x ^ i * x ^ (mn.1 - i) = x ^ mn.1 := by rw [← pow_add, Nat.add_sub_of_le him]
  have hpy : y ^ j * y ^ (mn.2 - j) = y ^ mn.2 := by rw [← pow_add, Nat.add_sub_of_le hjk]
  calc u i j * v (mn.1 - i) (mn.2 - j) * x ^ mn.1 * y ^ mn.2
      = u i j * v (mn.1 - i) (mn.2 - j) * (x ^ i * x ^ (mn.1 - i)) *
          (y ^ j * y ^ (mn.2 - j)) := by rw [hpx, hpy]
    _ = f ((i, j), (mn.1 - i, mn.2 - j)) := by dsimp only [f]; ring

/-- **Exact algebraic value of `majorantV`:** on the convergence region
$2 A (c |x| + |y|) < 1/2$, the Catalan bivariate series `majorantV M ρ r` sums to the explicit
algebraic branch $\frac{1 - \sqrt{1 - 2 A (y + c x)}}{A}$. -/
theorem majorantV_eq_algebraic {M ρ x y : ℝ} (hM : 0 < M) (hρ : 0 < ρ) (r : ℕ)
    (hradius : 2 * (((r : ℝ) + 1) ^ 2 / ρ) * ((((r : ℝ) + 1) * M) * |x| + |y|) < 1 / 2) :
    ∑' p : ℕ × ℕ, majorantV M ρ r p.1 p.2 * x ^ p.1 * y ^ p.2 =
      (1 - Real.sqrt (1 - 2 * (((r : ℝ) + 1) ^ 2 / ρ) * (y + (((r : ℝ) + 1) * M) * x))) /
        (((r : ℝ) + 1) ^ 2 / ρ) := by
  set c : ℝ := ((r : ℝ) + 1) * M
  set A : ℝ := ((r : ℝ) + 1) ^ 2 / ρ
  set V := majorantV M ρ r
  have hc : 0 < c := by positivity
  have hA : 0 < A := by positivity
  have hrad1 : 2 * A * (c * |x| + |y|) < 1 := by linarith
  have hVsum := majorantV_summable hM hρ (abs_nonneg x) (abs_nonneg y) r hrad1
  have hVnorm : Summable (fun p : ℕ × ℕ ↦ ‖V p.1 p.2 * x ^ p.1 * y ^ p.2‖) := by
    refine hVsum.1.congr fun p ↦ ?_
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (majorantV_nonneg hM.le hρ r p.1 p.2),
      norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
  have hV : Summable (fun p : ℕ × ℕ ↦ V p.1 p.2 * x ^ p.1 * y ^ p.2) := hVnorm.of_norm
  set S : ℝ := ∑' p : ℕ × ℕ, V p.1 p.2 * x ^ p.1 * y ^ p.2
  have hsq : HasSum (fun p : ℕ × ℕ ↦ fpsMul V V p.1 p.2 * x ^ p.1 * y ^ p.2) (S * S) :=
    fpsMul_tsum_real hVnorm hVnorm
  -- Formal quadratic identity `V = (y + c x) + (A / 2) * (V * V)`.
  have hquad_coeff : ∀ m k,
      V m k = (if m = 0 ∧ k = 1 then 1 else if m = 1 ∧ k = 0 then c else 0) +
        (A / 2) * fpsMul V V m k := by
    intro m k
    have h1 : V m k = substLinear c (fun n ↦ fps1Z n + (A / 2) *
        fps1Mul (catalanSeriesCoeff A) (catalanSeriesCoeff A) n) m k := by
      unfold V majorantV substLinear
      rw [catalanSeriesCoeff_quad A (m + k)]
    rw [h1, substLinear_add]
    unfold fpsAdd
    rw [substLinear_smul]
    unfold fpsSmul
    rw [substLinear_mul]
    congr 1
    unfold substLinear fps1Z
    by_cases h01 : m = 0 ∧ k = 1
    · rcases h01 with ⟨rfl, rfl⟩; simp
    · by_cases h10 : m = 1 ∧ k = 0
      · rcases h10 with ⟨rfl, rfl⟩; simp
      · have hne : m + k ≠ 1 := by omega
        simp [h01, h10, hne]
  have hlin : HasSum (fun p : ℕ × ℕ ↦
      (if p.1 = 0 ∧ p.2 = 1 then (1 : ℝ) else if p.1 = 1 ∧ p.2 = 0 then c else 0) *
        x ^ p.1 * y ^ p.2) (y + c * x) := by
    have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional _)
      (s := ({(0, 1), (1, 0)} : Finset (ℕ × ℕ)))
      (f := fun p : ℕ × ℕ ↦
        (if p.1 = 0 ∧ p.2 = 1 then (1 : ℝ) else if p.1 = 1 ∧ p.2 = 0 then c else 0) *
          x ^ p.1 * y ^ p.2) (by
        intro ⟨m, k⟩ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
        simp [hnot.1, hnot.2])
    simpa [Finset.sum_pair (by decide : ((0, 1) : ℕ × ℕ) ≠ (1, 0))] using hs
  have hS_eq : S = (y + c * x) + (A / 2) * (S * S) := by
    have hsum_rhs : HasSum (fun p : ℕ × ℕ ↦ V p.1 p.2 * x ^ p.1 * y ^ p.2)
        ((y + c * x) + (A / 2) * (S * S)) := by
      refine (hlin.add (hsq.mul_left (A / 2))).congr_fun fun p ↦ ?_
      rw [hquad_coeff p.1 p.2]; ring
    exact hV.hasSum.unique hsum_rhs
  have hS_abs : |S| ≤ (c * |x| + |y|) / (1 - 2 * A * (c * |x| + |y|)) := by
    calc |S| = ‖∑' p : ℕ × ℕ, V p.1 p.2 * x ^ p.1 * y ^ p.2‖ := rfl
      _ ≤ ∑' p : ℕ × ℕ, ‖V p.1 p.2 * x ^ p.1 * y ^ p.2‖ := norm_tsum_le_tsum_norm hVnorm
      _ = ∑' p : ℕ × ℕ, V p.1 p.2 * |x| ^ p.1 * |y| ^ p.2 := by
          refine tsum_congr fun p ↦ ?_
          rw [norm_mul, norm_mul, Real.norm_of_nonneg (majorantV_nonneg hM.le hρ r p.1 p.2),
            norm_pow, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ (c * |x| + |y|) / (1 - 2 * A * (c * |x| + |y|)) := hVsum.2
  have h1AS : 0 ≤ 1 - A * S := by
    have hden : (1 / 2 : ℝ) < 1 - 2 * A * (c * |x| + |y|) := by linarith
    have hS_le : A * S ≤ A * |S| := mul_le_mul_of_nonneg_left (le_abs_self S) hA.le
    have hbound : A * |S| ≤ 1 / 2 := by
      have h1 : |S| ≤ 2 * (c * |x| + |y|) := by
        calc |S| ≤ (c * |x| + |y|) / (1 - 2 * A * (c * |x| + |y|)) := hS_abs
          _ ≤ (c * |x| + |y|) / (1 / 2) := by
              exact div_le_div_of_nonneg_left
                (add_nonneg (mul_nonneg hc.le (abs_nonneg x)) (abs_nonneg y)) (by norm_num) hden.le
          _ = 2 * (c * |x| + |y|) := by ring
      nlinarith
    linarith
  have hsq_id : (1 - A * S) ^ 2 = 1 - 2 * A * (y + c * x) := by
    linear_combination -2 * A * hS_eq
  have hsqrt : Real.sqrt (1 - 2 * A * (y + c * x)) = 1 - A * S := by
    rw [← hsq_id, Real.sqrt_sq h1AS]
  rw [hsqrt]
  field_simp [hA.ne']
  ring

/-- Cauchy product for complex bivariate power series. -/
lemma fpsMul_bivEval {u v : ℕ → ℕ → ℂ} {x y : ℂ}
    (hu : BivAbsSummable u ‖x‖ ‖y‖) (hv : BivAbsSummable v ‖x‖ ‖y‖) :
    BivAbsSummable (fpsMul u v) ‖x‖ ‖y‖ ∧
    bivAbsSum (fpsMul u v) ‖x‖ ‖y‖ ≤ bivAbsSum u ‖x‖ ‖y‖ * bivAbsSum v ‖x‖ ‖y‖ ∧
    bivEval (fpsMul u v) x y = bivEval u x y * bivEval v x y := by
  have huR : Summable (fun p : ℕ × ℕ ↦ ‖‖u p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2‖) := by
    refine hu.congr fun p ↦ ?_
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
      (pow_nonneg (norm_nonneg x) _)) (pow_nonneg (norm_nonneg y) _))).symm
  have hvR : Summable (fun p : ℕ × ℕ ↦ ‖‖v p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2‖) := by
    refine hv.congr fun p ↦ ?_
    exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
      (pow_nonneg (norm_nonneg x) _)) (pow_nonneg (norm_nonneg y) _))).symm
  have hmulR : HasSum
      (fun p : ℕ × ℕ ↦ fpsMul (fun i j ↦ ‖u i j‖) (fun i j ↦ ‖v i j‖) p.1 p.2 *
        ‖x‖ ^ p.1 * ‖y‖ ^ p.2)
      (bivAbsSum u ‖x‖ ‖y‖ * bivAbsSum v ‖x‖ ‖y‖) :=
    fpsMul_tsum_real huR hvR
  have hdom : ∀ p : ℕ × ℕ, ‖fpsMul u v p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 ≤
      fpsMul (fun i j ↦ ‖u i j‖) (fun i j ↦ ‖v i j‖) p.1 p.2 * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by
    intro p
    have hcoeff : ‖fpsMul u v p.1 p.2‖ ≤
        fpsMul (fun i j ↦ ‖u i j‖) (fun i j ↦ ‖v i j‖) p.1 p.2 := by
      unfold fpsMul
      calc ‖∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
              u i j * v (p.1 - i) (p.2 - j)‖
          ≤ ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
              ‖u i j * v (p.1 - i) (p.2 - j)‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
        _ = ∑ i ∈ Finset.range (p.1 + 1), ∑ j ∈ Finset.range (p.2 + 1),
              ‖u i j‖ * ‖v (p.1 - i) (p.2 - j)‖ := by simp_rw [norm_mul]
    gcongr
  have habs : BivAbsSummable (fpsMul u v) ‖x‖ ‖y‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom hmulR.summable
  have hle : bivAbsSum (fpsMul u v) ‖x‖ ‖y‖ ≤ bivAbsSum u ‖x‖ ‖y‖ * bivAbsSum v ‖x‖ ‖y‖ :=
    (habs.tsum_le_tsum hdom hmulR.summable).trans hmulR.tsum_eq.le
  refine ⟨habs, hle, ?_⟩
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun pq ↦
    (u pq.1.1 pq.1.2 * x ^ pq.1.1 * y ^ pq.1.2) * (v pq.2.1 pq.2.2 * x ^ pq.2.1 * y ^ pq.2.2)
  have hfnorm : Summable (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ ‖f pq‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun p ↦ ?_, ?_⟩
    · refine (hv.mul_left (‖u p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2)).congr fun q ↦ ?_
      simp [f, norm_pow]
    · have hts : (fun p : ℕ × ℕ ↦ ∑' q : ℕ × ℕ, ‖f (p, q)‖) =
          fun p ↦ (‖u p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2) * bivAbsSum v ‖x‖ ‖y‖ := by
        ext p
        unfold bivAbsSum
        rw [← tsum_mul_left]
        refine tsum_congr fun q ↦ by simp [f, norm_pow]
      rw [hts]
      exact hu.mul_right _
  have hf : Summable f := hfnorm.of_norm
  have htot : ∑' pq : (ℕ × ℕ) × (ℕ × ℕ), f pq = bivEval u x y * bivEval v x y := by
    rw [hf.tsum_prod]
    unfold bivEval
    simp_rw [f, tsum_mul_left, tsum_mul_right]
  have hfib := (htot ▸ hf.hasSum).tsum_fiberwise
    (fun pq : (ℕ × ℕ) × (ℕ × ℕ) ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2))
  have hfib' : HasSum (fun mn : ℕ × ℕ ↦ fpsMul u v mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)
      (bivEval u x y * bivEval v x y) := by
    refine hfib.congr_fun fun mn ↦ ?_
    let π : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun pq ↦ (pq.1.1 + pq.2.1, pq.1.2 + pq.2.2)
    let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (Finset.range (mn.1 + 1) ×ˢ Finset.range (mn.2 + 1)).image
        (fun ij ↦ ((ij.1, ij.2), (mn.1 - ij.1, mn.2 - ij.2)))
    have hmem : ∀ pq : (ℕ × ℕ) × (ℕ × ℕ), pq ∈ π ⁻¹' {mn} ↔ pq ∈ S := by
      intro ⟨⟨i, j⟩, ⟨i', j'⟩⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, π, S, Finset.mem_image,
        Finset.mem_product, Finset.mem_range, Prod.mk.injEq]
      constructor
      · rintro ⟨hi, hj⟩
        exact ⟨(i, j), ⟨by omega, by omega⟩, ⟨rfl, rfl⟩, ⟨by omega, by omega⟩⟩
      · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        exact Prod.ext (by omega) (by omega)
    have htsum_eq : ∑' b : π ⁻¹' {mn}, f b = ∑ pq ∈ S, f pq := by
      rw [tsum_subtype (π ⁻¹' {mn}) f]
      rw [tsum_eq_sum (s := S) (fun pq hpq ↦ by
        rw [Set.indicator_of_notMem (by rwa [hmem])])]
      refine Finset.sum_congr rfl fun pq hpq ↦ by
        rw [Set.indicator_of_mem ((hmem pq).mpr hpq)]
    rw [htsum_eq]
    rw [Finset.sum_image (by
      intro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1.1 heq.1.2)]
    rw [Finset.sum_product]
    unfold fpsMul
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ mn.1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ mn.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpx : x ^ i * x ^ (mn.1 - i) = x ^ mn.1 := by rw [← pow_add, Nat.add_sub_of_le him]
    have hpy : y ^ j * y ^ (mn.2 - j) = y ^ mn.2 := by rw [← pow_add, Nat.add_sub_of_le hjk]
    calc u i j * v (mn.1 - i) (mn.2 - j) * x ^ mn.1 * y ^ mn.2
        = u i j * v (mn.1 - i) (mn.2 - j) * (x ^ i * x ^ (mn.1 - i)) *
            (y ^ j * y ^ (mn.2 - j)) := by rw [hpx, hpy]
      _ = f ((i, j), (mn.1 - i, mn.2 - j)) := by dsimp only [f]; ring
  exact hfib'.tsum_eq

lemma fpsPow_bivEval {u : ℕ → ℕ → ℂ} {x y : ℂ} (hu : BivAbsSummable u ‖x‖ ‖y‖) (q : ℕ) :
    BivAbsSummable (fpsPow u q) ‖x‖ ‖y‖ ∧
    bivAbsSum (fpsPow u q) ‖x‖ ‖y‖ ≤ (bivAbsSum u ‖x‖ ‖y‖) ^ q ∧
    bivEval (fpsPow u q) x y = (bivEval u x y) ^ q := by
  induction q with
  | zero =>
    have h1 : BivAbsSummable (fpsOne : ℕ → ℕ → ℂ) ‖x‖ ‖y‖ := by
      refine summable_of_ne_finset_zero (s := {(0, 0)}) fun ⟨m, k⟩ hne ↦ ?_
      simp only [Finset.mem_singleton, Prod.mk.injEq] at hne
      simp [fpsOne, hne]
    have h2 : bivAbsSum (fpsOne : ℕ → ℕ → ℂ) ‖x‖ ‖y‖ = 1 := by
      unfold bivAbsSum
      rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
      · simp [fpsOne]
      · intro ⟨m, k⟩ hne
        simp only [ne_eq, Prod.mk.injEq] at hne
        simp [fpsOne, hne]
    have h3 : bivEval (fpsOne : ℕ → ℕ → ℂ) x y = 1 := by
      unfold bivEval
      rw [tsum_eq_single ((0, 0) : ℕ × ℕ)]
      · simp [fpsOne]
      · intro ⟨m, k⟩ hne
        simp only [ne_eq, Prod.mk.injEq] at hne
        simp [fpsOne, hne]
    exact ⟨h1, by simp [fpsPow, h2], by simp [fpsPow, h3]⟩
  | succ q ih =>
    obtain ⟨habs, hle, heval⟩ := fpsMul_bivEval ih.1 hu
    refine ⟨habs, ?_, ?_⟩
    · calc bivAbsSum (fpsPow u (q + 1)) ‖x‖ ‖y‖
          ≤ bivAbsSum (fpsPow u q) ‖x‖ ‖y‖ * bivAbsSum u ‖x‖ ‖y‖ := hle
        _ ≤ (bivAbsSum u ‖x‖ ‖y‖) ^ q * bivAbsSum u ‖x‖ ‖y‖ :=
            mul_le_mul_of_nonneg_right ih.2.1 (bivAbsSum_nonneg u (norm_nonneg x) (norm_nonneg y))
        _ = (bivAbsSum u ‖x‖ ‖y‖) ^ (q + 1) := (pow_succ _ _).symm
    · rw [show fpsPow u (q + 1) = fpsMul (fpsPow u q) u from rfl, heval, ih.2.2, pow_succ]

/-- **Analytic composition theorem (`fpsComp_bivEval`):** if $u_{0, 0} = 0$, $u$ is absolutely
summable at $(x, y)$, and $A$ is absolutely summable at $(\|y\|, \mathrm{bivAbsSum}(u, \|x\|, \|y\|))$,
then `fpsComp A u` is absolutely summable at $(x, y)$ and evaluates to $A(y, u(x, y))$. -/
theorem fpsComp_bivEval {A u : ℕ → ℕ → ℂ} {x y : ℂ} (hu0 : u 0 0 = 0)
    (hu : BivAbsSummable u ‖x‖ ‖y‖) (hA : BivAbsSummable A ‖y‖ (bivAbsSum u ‖x‖ ‖y‖)) :
    BivAbsSummable (fpsComp A u) ‖x‖ ‖y‖ ∧
    bivEval (fpsComp A u) x y = bivEval A y (bivEval u x y) := by
  let f : (ℕ × ℕ) × (ℕ × ℕ) → ℂ := fun a ↦
    A a.1.1 a.1.2 * fpsPow u a.1.2 a.2.1 a.2.2 * x ^ a.2.1 * y ^ (a.1.1 + a.2.2)
  have hfnorm : Summable (fun a : (ℕ × ℕ) × (ℕ × ℕ) ↦ ‖f a‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun pq ↦ ?_, ?_⟩
    · refine ((fpsPow_bivEval hu pq.2).1.mul_left (‖A pq.1 pq.2‖ * ‖y‖ ^ pq.1)).congr fun mk ↦ ?_
      simp only [f, norm_mul, norm_pow, pow_add]
      ring
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun pq ↦ ?_) hA
      have heq : ∑' mk : ℕ × ℕ, ‖f (pq, mk)‖ =
          ‖A pq.1 pq.2‖ * ‖y‖ ^ pq.1 * bivAbsSum (fpsPow u pq.2) ‖x‖ ‖y‖ := by
        unfold bivAbsSum
        rw [← tsum_mul_left]
        refine tsum_congr fun mk ↦ ?_
        simp only [f, norm_mul, norm_pow, pow_add]
        ring
      rw [heq]
      have hpow := (fpsPow_bivEval hu pq.2).2.1
      calc ‖A pq.1 pq.2‖ * ‖y‖ ^ pq.1 * bivAbsSum (fpsPow u pq.2) ‖x‖ ‖y‖
          ≤ ‖A pq.1 pq.2‖ * ‖y‖ ^ pq.1 * (bivAbsSum u ‖x‖ ‖y‖) ^ pq.2 :=
            mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = ‖A pq.1 pq.2‖ * ‖y‖ ^ pq.1 * (bivAbsSum u ‖x‖ ‖y‖) ^ pq.2 := rfl
  have hf : Summable f := hfnorm.of_norm
  have htot : ∑' a : (ℕ × ℕ) × (ℕ × ℕ), f a = bivEval A y (bivEval u x y) := by
    rw [hf.tsum_prod]
    conv_rhs => unfold bivEval
    refine tsum_congr fun pq ↦ ?_
    have hinner : ∑' mn : ℕ × ℕ, f (pq, mn) =
        A pq.1 pq.2 * y ^ pq.1 * bivEval (fpsPow u pq.2) x y := by
      unfold bivEval
      rw [← tsum_mul_left]
      refine tsum_congr fun mn ↦ ?_
      simp only [f, pow_add]
      ring
    rw [hinner, (fpsPow_bivEval hu pq.2).2.2]
    rfl
  let π : (ℕ × ℕ) × (ℕ × ℕ) → ℕ × ℕ := fun a ↦ (a.2.1, a.1.1 + a.2.2)
  have hfib_supp : ∀ mn : ℕ × ℕ,
      let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
        (Finset.range (mn.2 + 1) ×ˢ Finset.range (mn.1 + mn.2 + 1)).image
          (fun pq ↦ ((pq.1, pq.2), (mn.1, mn.2 - pq.1)))
      (∀ a ∈ S, π a = mn) ∧
      (∀ a, π a = mn → a ∉ S → f a = 0) := by
    intro mn S
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_range] at ha
      rcases ha with ⟨⟨p, q⟩, ⟨hp, _⟩, rfl⟩
      simp only [π]
      exact Prod.ext rfl (by omega)
    · intro ⟨⟨p, q⟩, ⟨m', k'⟩⟩ hpi hnot
      have hm' : m' = mn.1 := congrArg Prod.fst hpi
      have hk' : p + k' = mn.2 := congrArg Prod.snd hpi
      have hp : p ≤ mn.2 := by omega
      have hk'eq : k' = mn.2 - p := by omega
      have hq : mn.1 + mn.2 < q := by
        by_contra hle
        push Not at hle
        apply hnot
        simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_range]
        exact ⟨(p, q), ⟨by omega, by omega⟩, by simp [hm', hk'eq]⟩
      have hzero := fpsPow_eq_zero_of_lt hu0 q m' k' (by omega)
      simp [f, hzero]
  -- Norm summability via fiberwise summation of `‖f‖`.
  have hfib_norm := (hfnorm.hasSum).tsum_fiberwise π
  have habs : BivAbsSummable (fpsComp A u) ‖x‖ ‖y‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun mn ↦ ?_) hfib_norm.summable
    let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (Finset.range (mn.2 + 1) ×ˢ Finset.range (mn.1 + mn.2 + 1)).image
        (fun pq ↦ ((pq.1, pq.2), (mn.1, mn.2 - pq.1)))
    have hts : ∑' b : π ⁻¹' {mn}, ‖f b‖ = ∑ a ∈ S, ‖f a‖ := by
      rw [tsum_subtype (π ⁻¹' {mn}) (fun a ↦ ‖f a‖)]
      rw [tsum_eq_sum (s := S) (fun a ha ↦ ?_)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
          ((hfib_supp mn).1 a ha)))]
      · by_cases hpi : a ∈ π ⁻¹' {mn}
        · rw [Set.indicator_of_mem hpi,
            (hfib_supp mn).2 a (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hpi)) ha, norm_zero]
        · rw [Set.indicator_of_notMem hpi]
    rw [hts, Finset.sum_image (by
      intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1.1 heq.1.2), Finset.sum_product]
    unfold fpsComp
    calc ‖∑ p ∈ Finset.range (mn.2 + 1), ∑ q ∈ Finset.range (mn.1 + mn.2 + 1),
            A p q * fpsPow u q mn.1 (mn.2 - p)‖ * ‖x‖ ^ mn.1 * ‖y‖ ^ mn.2
        ≤ (∑ p ∈ Finset.range (mn.2 + 1), ∑ q ∈ Finset.range (mn.1 + mn.2 + 1),
            ‖A p q * fpsPow u q mn.1 (mn.2 - p)‖) * ‖x‖ ^ mn.1 * ‖y‖ ^ mn.2 := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _)
      _ = ∑ p ∈ Finset.range (mn.2 + 1), ∑ q ∈ Finset.range (mn.1 + mn.2 + 1),
            ‖f ((p, q), (mn.1, mn.2 - p))‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpm : p ≤ mn.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [f, norm_mul, norm_pow, Nat.add_sub_of_le hpm]
  -- Complex evaluation via fiberwise summation of `f`.
  have hfib_val := (htot ▸ hf.hasSum).tsum_fiberwise π
  have hval : HasSum (fun mn : ℕ × ℕ ↦ fpsComp A u mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)
      (bivEval A y (bivEval u x y)) := by
    refine hfib_val.congr_fun fun mn ↦ ?_
    let S : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
      (Finset.range (mn.2 + 1) ×ˢ Finset.range (mn.1 + mn.2 + 1)).image
        (fun pq ↦ ((pq.1, pq.2), (mn.1, mn.2 - pq.1)))
    have hts : ∑' b : π ⁻¹' {mn}, f b = ∑ a ∈ S, f a := by
      rw [tsum_subtype (π ⁻¹' {mn}) f]
      rw [tsum_eq_sum (s := S) (fun a ha ↦ ?_)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
          ((hfib_supp mn).1 a ha)))]
      · by_cases hpi : a ∈ π ⁻¹' {mn}
        · rw [Set.indicator_of_mem hpi,
            (hfib_supp mn).2 a (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hpi)) ha]
        · rw [Set.indicator_of_notMem hpi]
    rw [hts, Finset.sum_image (by
      intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1.1 heq.1.2), Finset.sum_product]
    unfold fpsComp
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpm : p ≤ mn.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [f, Nat.add_sub_of_le hpm]
  exact ⟨habs, hval.tsum_eq⟩

/-- Elementary Bernoulli bound used for termwise differentiation of power series:
for $0 < r < R$ and every $m \in \mathbb{N}$, $m \, r^{m-1} \le (R - r)^{-1} R^m$. -/
lemma nat_mul_pow_pred_le {r R : ℝ} (hr : 0 < r) (hR : r < R) (m : ℕ) :
    (m : ℝ) * r ^ (m - 1) ≤ (R - r)⁻¹ * R ^ m := by
  have hRr : 0 < R - r := sub_pos.mpr hR
  have hRpos : 0 < R := hr.trans hR
  cases m with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, pow_zero, mul_one]
    exact inv_nonneg.mpr hRr.le
  | succ m =>
    have hbern := one_add_mul_le_pow (a := (R - r) / r) (by linarith [div_nonneg hRr.le hr.le])
      (m + 1)
    have h1 : 1 + (R - r) / r = R / r := by field_simp [hr.ne']; ring
    rw [h1, div_pow] at hbern
    have hmul : ((m + 1 : ℕ) : ℝ) * ((R - r) / r) * r ^ (m + 1) ≤ R ^ (m + 1) := by
      calc ((m + 1 : ℕ) : ℝ) * ((R - r) / r) * r ^ (m + 1)
          ≤ (1 + ((m + 1 : ℕ) : ℝ) * ((R - r) / r)) * r ^ (m + 1) := by
            nlinarith [pow_pos hr (m + 1)]
        _ ≤ (R ^ (m + 1) / r ^ (m + 1)) * r ^ (m + 1) :=
            mul_le_mul_of_nonneg_right hbern (pow_nonneg hr.le _)
        _ = R ^ (m + 1) := div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')
    have hsimp : ((m + 1 : ℕ) : ℝ) * ((R - r) / r) * r ^ (m + 1) =
        (R - r) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
      rw [pow_succ]; field_simp [hr.ne']
    rw [hsimp] at hmul
    rw [Nat.add_sub_cancel]
    calc ((m + 1 : ℕ) : ℝ) * r ^ m
        = (R - r)⁻¹ * ((R - r) * (((m + 1 : ℕ) : ℝ) * r ^ m)) := by field_simp [hRr.ne']
      _ ≤ (R - r)⁻¹ * R ^ (m + 1) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hRr.le)

/-- Termwise complex differentiation in $x$ of an absolutely convergent bivariate power series. -/
theorem bivEval_hasDerivAt_x {u : ℕ → ℕ → ℂ} {R_x R_y : ℝ} (hRx : 0 < R_x) (_hRy : 0 < R_y)
    (hu : BivAbsSummable u R_x R_y) {x y : ℂ} (hx : ‖x‖ < R_x) (hy : ‖y‖ < R_y) :
    BivAbsSummable (fpsDerivX u) ‖x‖ ‖y‖ ∧
    HasDerivAt (fun t ↦ bivEval u t y) (bivEval (fpsDerivX u) x y) x := by
  let r : ℝ := (‖x‖ + R_x) / 2
  have hxr : ‖x‖ < r := by dsimp only [r]; linarith
  have hrpos : 0 < r := (norm_nonneg x).trans_lt hxr
  have hrR : r < R_x := by dsimp only [r]; linarith
  have hbound : Summable (fun p : ℕ × ℕ ↦
      (R_x - r)⁻¹ * (‖u p.1 p.2‖ * R_x ^ p.1 * R_y ^ p.2)) :=
    hu.mul_left _
  have hderiv : HasDerivAt (fun t : ℂ ↦ ∑' p : ℕ × ℕ, u p.1 p.2 * t ^ p.1 * y ^ p.2)
      (∑' p : ℕ × ℕ, u p.1 p.2 * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2) x := by
    refine hasDerivAt_tsum_of_isPreconnected (F := ℂ) (t := Metric.ball (0 : ℂ) r) (y₀ := (0 : ℂ))
      (g := fun (p : ℕ × ℕ) (t : ℂ) ↦ u p.1 p.2 * t ^ p.1 * y ^ p.2)
      (g' := fun (p : ℕ × ℕ) (z : ℂ) ↦ u p.1 p.2 * ((p.1 : ℂ) * z ^ (p.1 - 1)) * y ^ p.2)
      hbound Metric.isOpen_ball (convex_ball (0 : ℂ) r).isPreconnected
      (fun p z _ ↦ ?_) (fun p z hz ↦ ?_) (Metric.mem_ball_self hrpos) ?_
      (by simpa [Metric.mem_ball, dist_zero_right] using hxr)
    · have hp : HasDerivAt (fun t : ℂ ↦ t ^ p.1) ((p.1 : ℂ) * z ^ (p.1 - 1)) z :=
        hasDerivAt_pow p.1 z
      exact (hp.const_mul (u p.1 p.2)).mul_const (y ^ p.2)
    · have hz' : ‖z‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hz)
      have h1 : ‖u p.1 p.2 * ((p.1 : ℂ) * z ^ (p.1 - 1)) * y ^ p.2‖ =
          ‖u p.1 p.2‖ * ((p.1 : ℝ) * ‖z‖ ^ (p.1 - 1)) * ‖y‖ ^ p.2 := by
        simp [norm_pow]
      rw [h1]
      have h2 : (p.1 : ℝ) * ‖z‖ ^ (p.1 - 1) ≤ (R_x - r)⁻¹ * R_x ^ p.1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hz' _)
          (Nat.cast_nonneg _)).trans (nat_mul_pow_pred_le hrpos hrR p.1)
      have h3 : ‖y‖ ^ p.2 ≤ R_y ^ p.2 := pow_le_pow_left₀ (norm_nonneg y) hy.le _
      calc ‖u p.1 p.2‖ * ((p.1 : ℝ) * ‖z‖ ^ (p.1 - 1)) * ‖y‖ ^ p.2
          ≤ ‖u p.1 p.2‖ * ((R_x - r)⁻¹ * R_x ^ p.1) * R_y ^ p.2 := by gcongr
        _ = (R_x - r)⁻¹ * (‖u p.1 p.2‖ * R_x ^ p.1 * R_y ^ p.2) := by ring
    · exact bivEval_summable (bivAbsSummable_mono (by simp) (norm_nonneg y)
        (by simp [hRx.le]) hy.le hu)
  have hshift_inj : Function.Injective (fun p : ℕ × ℕ ↦ (p.1 + 1, p.2)) := by
    intro ⟨m₁, k₁⟩ ⟨m₂, k₂⟩ h; simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) h.2
  have hder_abs : BivAbsSummable (fpsDerivX u) ‖x‖ ‖y‖ := by
    have h1 : Summable (fun p : ℕ × ℕ ↦
        ‖u p.1 p.2 * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_) hbound
      have h1' : ‖u p.1 p.2 * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2‖ =
          ‖u p.1 p.2‖ * ((p.1 : ℝ) * ‖x‖ ^ (p.1 - 1)) * ‖y‖ ^ p.2 := by
        simp [norm_pow]
      rw [h1']
      have h2 : (p.1 : ℝ) * ‖x‖ ^ (p.1 - 1) ≤ (R_x - r)⁻¹ * R_x ^ p.1 :=
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg x) hxr.le _)
          (Nat.cast_nonneg _)).trans (nat_mul_pow_pred_le hrpos hrR p.1)
      have h3 : ‖y‖ ^ p.2 ≤ R_y ^ p.2 := pow_le_pow_left₀ (norm_nonneg y) hy.le _
      calc ‖u p.1 p.2‖ * ((p.1 : ℝ) * ‖x‖ ^ (p.1 - 1)) * ‖y‖ ^ p.2
          ≤ ‖u p.1 p.2‖ * ((R_x - r)⁻¹ * R_x ^ p.1) * R_y ^ p.2 := by gcongr
        _ = (R_x - r)⁻¹ * (‖u p.1 p.2‖ * R_x ^ p.1 * R_y ^ p.2) := by ring
    refine (h1.comp_injective hshift_inj).congr fun p ↦ ?_
    unfold fpsDerivX
    simp only [Function.comp_apply, Nat.add_sub_cancel, norm_mul, norm_pow, Complex.norm_natCast]
    ring
  have htsum_eq : ∑' p : ℕ × ℕ, u p.1 p.2 * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2 =
      bivEval (fpsDerivX u) x y := by
    unfold bivEval
    rw [← Function.Injective.tsum_eq hshift_inj (f := fun p : ℕ × ℕ ↦
        u p.1 p.2 * ((p.1 : ℂ) * x ^ (p.1 - 1)) * y ^ p.2)]
    · refine tsum_congr fun p ↦ ?_
      unfold fpsDerivX
      simp only [Nat.add_sub_cancel]
      ring
    · intro ⟨m, k⟩ hsupp
      cases m with
      | zero => simp [Function.mem_support] at hsupp
      | succ m => exact ⟨(m, k), rfl⟩
  exact ⟨hder_abs, htsum_eq ▸ hderiv⟩

/-- Termwise complex differentiation in $y$ of an absolutely convergent bivariate power series. -/
theorem bivEval_hasDerivAt_y {u : ℕ → ℕ → ℂ} {R_x R_y : ℝ} (hRx : 0 < R_x) (hRy : 0 < R_y)
    (hu : BivAbsSummable u R_x R_y) {x y : ℂ} (hx : ‖x‖ < R_x) (hy : ‖y‖ < R_y) :
    BivAbsSummable (fpsDerivY u) ‖x‖ ‖y‖ ∧
    HasDerivAt (fun s ↦ bivEval u x s) (bivEval (fpsDerivY u) x y) y := by
  let uT : ℕ → ℕ → ℂ := fun k m ↦ u m k
  have huT : BivAbsSummable uT R_y R_x := by
    have h1 := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hu
    refine h1.congr fun p ↦ ?_
    dsimp [uT]
    ring
  obtain ⟨habsT, hderT⟩ := bivEval_hasDerivAt_x hRy hRx huT hy hx
  have habs : BivAbsSummable (fpsDerivY u) ‖x‖ ‖y‖ := by
    have h1 := (Equiv.prodComm ℕ ℕ).summable_iff.mpr habsT
    refine h1.congr fun p ↦ ?_
    unfold fpsDerivX fpsDerivY
    dsimp [uT]
    ring
  have hfun_eq : (fun s ↦ bivEval uT s x) = (fun s ↦ bivEval u x s) := by
    ext s
    unfold bivEval
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    dsimp [uT]
    ring
  have hval_eq : bivEval (fpsDerivX uT) y x = bivEval (fpsDerivY u) x y := by
    unfold bivEval fpsDerivX fpsDerivY
    rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
    refine tsum_congr fun p ↦ ?_
    dsimp [uT]
    ring
  rw [hfun_eq, hval_eq] at hderT
  exact ⟨habs, hderT⟩

/-- Every bivariate series majorized by `majorantBiv M r` is absolutely summable at any
`(s₁, s₂)` with $s_1 \ge 0, s_2 \ge 0, s_1 + s_2 < r$. -/
lemma bivAbsSummable_of_majorantBiv {A : ℕ → ℕ → ℂ} {M r s₁ s₂ : ℝ}
    (hM : 0 ≤ M) (hr : 0 < r) (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hsum : s₁ + s₂ < r)
    (hA : BivMajorizes A (majorantBiv M r)) :
    BivAbsSummable A s₁ s₂ := by
  have hdom : ∀ p : ℕ × ℕ, ‖A p.1 p.2‖ * s₁ ^ p.1 * s₂ ^ p.2 ≤
      majorantBiv M r p.1 p.2 * s₁ ^ p.1 * s₂ ^ p.2 := fun p ↦ by
    gcongr; exact (hA p.1 p.2).2
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom ?_
  have hratio : (s₁ + s₂) / r < 1 := (div_lt_one hr).mpr hsum
  have hgeom : HasSum (fun n : ℕ ↦ M * ((s₁ + s₂) / r) ^ n) (M / (1 - (s₁ + s₂) / r)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one (by positivity) hratio).mul_left M
  have hhom : ∀ n : ℕ,
      ∑ p ∈ Finset.antidiagonal n, majorantBiv M r p.1 p.2 * s₁ ^ p.1 * s₂ ^ p.2 =
        M * ((s₁ + s₂) / r) ^ n := by
    intro n
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ majorantBiv M r a b * s₁ ^ a * s₂ ^ b) n]
    rw [div_pow, add_pow, mul_div_assoc', div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    unfold majorantBiv
    rw [Nat.add_sub_of_le hin]
    ring
  refine summable_of_sum_le (fun p ↦ mul_nonneg (mul_nonneg (majorantBiv_nonneg hM hr p.1 p.2)
    (pow_nonneg hs₁ _)) (pow_nonneg hs₂ _)) (c := M / (1 - (s₁ + s₂) / r)) fun s ↦ ?_
  let N := s.sup (fun p : ℕ × ℕ ↦ p.1 + p.2) + 1
  have hsub : s ⊆ (Finset.range N).biUnion Finset.antidiagonal := by
    intro p hp
    rw [Finset.mem_biUnion]
    refine ⟨p.1 + p.2, Finset.mem_range.mpr ?_, Finset.mem_antidiagonal.mpr rfl⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := fun p : ℕ × ℕ ↦ p.1 + p.2) hp)
  have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ) Finset.antidiagonal := by
    intro n₁ _ n₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact hne ((Finset.mem_antidiagonal.mp h1).symm.trans (Finset.mem_antidiagonal.mp h2))
  calc ∑ p ∈ s, majorantBiv M r p.1 p.2 * s₁ ^ p.1 * s₂ ^ p.2
      ≤ ∑ p ∈ (Finset.range N).biUnion Finset.antidiagonal,
          majorantBiv M r p.1 p.2 * s₁ ^ p.1 * s₂ ^ p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (mul_nonneg (majorantBiv_nonneg hM hr p.1 p.2) (pow_nonneg hs₁ _))
            (pow_nonneg hs₂ _)
    _ = ∑ n ∈ Finset.range N,
          ∑ p ∈ Finset.antidiagonal n, majorantBiv M r p.1 p.2 * s₁ ^ p.1 * s₂ ^ p.2 :=
        Finset.sum_biUnion hdisj
    _ = ∑ n ∈ Finset.range N, M * ((s₁ + s₂) / r) ^ n :=
        Finset.sum_congr rfl fun n _ ↦ hhom n
    _ ≤ ∑' n : ℕ, M * ((s₁ + s₂) / r) ^ n :=
        hgeom.summable.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity
    _ = M / (1 - (s₁ + s₂) / r) := hgeom.tsum_eq

/-- **Cauchy–Kovalevskaya Convergence Theorem (§ I, Theorem B):**
For any bivariate analytic power series $F, G$ converging at $(r, r)$ ($r > 0$), there exist
$\delta_x > 0, \delta_y > 0$ such that the unique formal power-series solution `ckSol F G`
of $\partial_x u = F(y, u) \partial_y u + G(y, u)$ with $u(0, y) = 0$ is **absolutely summable**
on the polydisk $\{\|x\| < \delta_x, \|y\| < \delta_y\}$. -/
theorem cauchy_kovalevskaya_converges {F G : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2 * (r : ℂ) ^ p.1 * (r : ℂ) ^ p.2))
    (hG : Summable (fun p : ℕ × ℕ ↦ G p.1 p.2 * (r : ℂ) ^ p.1 * (r : ℂ) ^ p.2)) :
    ∃ δ_x > 0, ∃ δ_y > 0,
      BivAbsSummable (ckSol F G) δ_x δ_y ∧
      ∀ x y : ℂ, ‖x‖ < δ_x → ‖y‖ < δ_y →
        BivAbsSummable (ckSol F G) ‖x‖ ‖y‖ := by
  obtain ⟨M₁, hM₁, hFM₁⟩ := biv_exists_majorant hr hF
  obtain ⟨M₂, hM₂, hGM₂⟩ := biv_exists_majorant hr hG
  let M : ℝ := max M₁ M₂
  have hM : 0 < M := lt_of_lt_of_le hM₁ (le_max_left M₁ M₂)
  have hFM : BivMajorizes F (majorantBiv M r) := fun p q ↦
    ⟨majorantBiv_nonneg hM.le hr p q, (hFM₁ p q).2.trans (by
      unfold majorantBiv; gcongr; exact le_max_left M₁ M₂)⟩
  have hGM : BivMajorizes G (majorantBiv M r) := fun p q ↦
    ⟨majorantBiv_nonneg hM.le hr p q, (hGM₂ p q).2.trans (by
      unfold majorantBiv; gcongr; exact le_max_right M₁ M₂)⟩
  have hmaj : ∀ m k, ‖ckSol F G m k‖ ≤ majorantV M r 1 m k := fun m k ↦
    (ckSol_majorized hFM hGM m k).2.trans
      (ckSolReal_le_of_supersolution (majorantBiv_nonneg hM.le hr) (majorantBiv_nonneg hM.le hr)
        (majorantV_nonneg hM.le hr 1) (majorantV_supersolution_scalar hM hr) m k)
  let δ_x : ℝ := r / (64 * M)
  let δ_y : ℝ := r / 32
  have hδx : 0 < δ_x := by positivity
  have hδy : 0 < δ_y := by positivity
  have hrad : 2 * ((((1 : ℕ) : ℝ) + 1) ^ 2 / r) *
      (((((1 : ℕ) : ℝ) + 1) * M) * δ_x + δ_y) < 1 := by
    have heq : 2 * ((((1 : ℕ) : ℝ) + 1) ^ 2 / r) *
        (((((1 : ℕ) : ℝ) + 1) * M) * δ_x + δ_y) = 1 / 2 := by
      dsimp only [δ_x, δ_y]; field_simp [hr.ne', hM.ne']; ring
    linarith
  have hVsum := (majorantV_summable hM hr hδx.le hδy.le 1 hrad).1
  have habs : BivAbsSummable (ckSol F G) δ_x δ_y := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hVsum
    gcongr; exact hmaj p.1 p.2
  exact ⟨δ_x, hδx, δ_y, hδy, habs, fun x y hx hy ↦
    bivAbsSummable_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le habs⟩

/-- **Cauchy–Kovalevskaya Analytic Solution Theorem (§ I, Theorems A & B):**
For any bivariate analytic power series $F, G$ converging at $(r, r)$ ($r > 0$), there exist
$\delta_x > 0, \delta_y > 0$ such that $U(x, y) := \mathrm{bivEval}(\mathrm{ckSol}\,F\,G, x, y)$
is a genuine complex-analytic solution of the Cauchy problem on $\{\|x\| < \delta_x, \|y\| < \delta_y\}$:
1. The power series `ckSol F G` converges absolutely on $\{\|x\| < \delta_x, \|y\| < \delta_y\}$.
2. $U(0, y) = 0$ for all $\|y\| < \delta_y$.
3. $U(x, y)$ is complex-differentiable in both $x$ and $y$, and satisfies the PDE
   $$\frac{\partial U}{\partial x}(x, y)
     = F(y, U(x, y)) \frac{\partial U}{\partial y}(x, y) + G(y, U(x, y)).$$ -/
theorem cauchy_kovalevskaya_analytic_solution {F G : ℕ → ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (hF : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2 * (r : ℂ) ^ p.1 * (r : ℂ) ^ p.2))
    (hG : Summable (fun p : ℕ × ℕ ↦ G p.1 p.2 * (r : ℂ) ^ p.1 * (r : ℂ) ^ p.2)) :
    ∃ δ_x > 0, ∃ δ_y > 0,
      BivAbsSummable (ckSol F G) δ_x δ_y ∧
      (∀ y : ℂ, bivEval (ckSol F G) 0 y = 0) ∧
      (∀ x y : ℂ, ‖x‖ < δ_x → ‖y‖ < δ_y →
        BivAbsSummable (ckSol F G) ‖x‖ ‖y‖ ∧
        BivAbsSummable F ‖y‖ ‖bivEval (ckSol F G) x y‖ ∧
        BivAbsSummable G ‖y‖ ‖bivEval (ckSol F G) x y‖ ∧
        HasDerivAt (fun s ↦ bivEval (ckSol F G) x s)
          (bivEval (fpsDerivY (ckSol F G)) x y) y ∧
        HasDerivAt (fun t ↦ bivEval (ckSol F G) t y)
          (bivEval F y (bivEval (ckSol F G) x y) *
            deriv (fun s ↦ bivEval (ckSol F G) x s) y +
            bivEval G y (bivEval (ckSol F G) x y)) x) := by
  obtain ⟨M₁, hM₁, hFM₁⟩ := biv_exists_majorant hr hF
  obtain ⟨M₂, hM₂, hGM₂⟩ := biv_exists_majorant hr hG
  let M : ℝ := max M₁ M₂
  have hM : 0 < M := lt_of_lt_of_le hM₁ (le_max_left M₁ M₂)
  have hFM : BivMajorizes F (majorantBiv M r) := fun p q ↦
    ⟨majorantBiv_nonneg hM.le hr p q, (hFM₁ p q).2.trans (by
      unfold majorantBiv; gcongr; exact le_max_left M₁ M₂)⟩
  have hGM : BivMajorizes G (majorantBiv M r) := fun p q ↦
    ⟨majorantBiv_nonneg hM.le hr p q, (hGM₂ p q).2.trans (by
      unfold majorantBiv; gcongr; exact le_max_right M₁ M₂)⟩
  have hmaj : ∀ m k, ‖ckSol F G m k‖ ≤ majorantV M r 1 m k := fun m k ↦
    (ckSol_majorized hFM hGM m k).2.trans
      (ckSolReal_le_of_supersolution (majorantBiv_nonneg hM.le hr) (majorantBiv_nonneg hM.le hr)
        (majorantV_nonneg hM.le hr 1) (majorantV_supersolution_scalar hM hr) m k)
  let δ_x : ℝ := r / (64 * M)
  let δ_y : ℝ := r / 32
  have hδx : 0 < δ_x := by positivity
  have hδy : 0 < δ_y := by positivity
  have hrad_eq : 2 * ((((1 : ℕ) : ℝ) + 1) ^ 2 / r) *
      (((((1 : ℕ) : ℝ) + 1) * M) * δ_x + δ_y) = 1 / 2 := by
    dsimp only [δ_x, δ_y]; field_simp [hr.ne', hM.ne']; ring
  have hrad : 2 * ((((1 : ℕ) : ℝ) + 1) ^ 2 / r) *
      (((((1 : ℕ) : ℝ) + 1) * M) * δ_x + δ_y) < 1 := by linarith
  obtain ⟨hVsum, hVle⟩ := majorantV_summable hM hr hδx.le hδy.le 1 hrad
  have habs_δ : BivAbsSummable (ckSol F G) δ_x δ_y := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_) hVsum
    gcongr; exact hmaj p.1 p.2
  have hUbound_δ : bivAbsSum (ckSol F G) δ_x δ_y ≤ r / 8 := by
    have h1 : bivAbsSum (ckSol F G) δ_x δ_y ≤
        ∑' p : ℕ × ℕ, majorantV M r 1 p.1 p.2 * δ_x ^ p.1 * δ_y ^ p.2 :=
      habs_δ.tsum_le_tsum (fun p ↦ by gcongr; exact hmaj p.1 p.2) hVsum
    have h2 : (((((1 : ℕ) : ℝ) + 1) * M) * δ_x + δ_y) /
        (1 - 2 * ((((1 : ℕ) : ℝ) + 1) ^ 2 / r) *
          (((((1 : ℕ) : ℝ) + 1) * M) * δ_x + δ_y)) = r / 8 := by
      rw [hrad_eq]; dsimp only [δ_x, δ_y]; field_simp [hr.ne', hM.ne']; ring
    linarith
  have hinit : ∀ y : ℂ, bivEval (ckSol F G) 0 y = 0 := by
    intro y
    unfold bivEval
    have hzero : (fun p : ℕ × ℕ ↦ ckSol F G p.1 p.2 * (0 : ℂ) ^ p.1 * y ^ p.2) = fun _ ↦ 0 := by
      ext ⟨m, k⟩
      cases m with
      | zero => simp [(ckSol_isFormalSolution F G).1 k]
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    rw [hzero, tsum_zero]
  refine ⟨δ_x, hδx, δ_y, hδy, habs_δ, hinit, fun x y hx hy ↦ ?_⟩
  have habs_xy : BivAbsSummable (ckSol F G) ‖x‖ ‖y‖ :=
    bivAbsSummable_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le habs_δ
  have hUabs_le : bivAbsSum (ckSol F G) ‖x‖ ‖y‖ ≤ r / 8 :=
    (bivAbsSum_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le habs_δ).trans hUbound_δ
  have hsum_lt : ‖y‖ + bivAbsSum (ckSol F G) ‖x‖ ‖y‖ < r := by
    have hy' : ‖y‖ < r / 32 := hy
    linarith
  have hF_abs_U : BivAbsSummable F ‖y‖ (bivAbsSum (ckSol F G) ‖x‖ ‖y‖) :=
    bivAbsSummable_of_majorantBiv hM.le hr (norm_nonneg y)
      (bivAbsSum_nonneg _ (norm_nonneg x) (norm_nonneg y)) hsum_lt hFM
  have hG_abs_U : BivAbsSummable G ‖y‖ (bivAbsSum (ckSol F G) ‖x‖ ‖y‖) :=
    bivAbsSummable_of_majorantBiv hM.le hr (norm_nonneg y)
      (bivAbsSum_nonneg _ (norm_nonneg x) (norm_nonneg y)) hsum_lt hGM
  have hF_abs_val : BivAbsSummable F ‖y‖ ‖bivEval (ckSol F G) x y‖ :=
    bivAbsSummable_mono (norm_nonneg y) (norm_nonneg _) le_rfl (norm_bivEval_le habs_xy) hF_abs_U
  have hG_abs_val : BivAbsSummable G ‖y‖ ‖bivEval (ckSol F G) x y‖ :=
    bivAbsSummable_mono (norm_nonneg y) (norm_nonneg _) le_rfl (norm_bivEval_le habs_xy) hG_abs_U
  obtain ⟨-, hderX⟩ := bivEval_hasDerivAt_x hδx hδy habs_δ hx hy
  obtain ⟨hderY_abs, hderY⟩ := bivEval_hasDerivAt_y hδx hδy habs_δ hx hy
  have hu00 : ckSol F G 0 0 = 0 := (ckSol_isFormalSolution F G).1 0
  obtain ⟨hcompF_abs, hcompF_eval⟩ := fpsComp_bivEval hu00 habs_xy hF_abs_U
  obtain ⟨hcompG_abs, hcompG_eval⟩ := fpsComp_bivEval hu00 habs_xy hG_abs_U
  obtain ⟨hmul_abs, -, hmul_eval⟩ := fpsMul_bivEval hcompF_abs hderY_abs
  have hpde_series : fpsDerivX (ckSol F G) =
      fpsAdd (fpsMul (fpsComp F (ckSol F G)) (fpsDerivY (ckSol F G))) (fpsComp G (ckSol F G)) := by
    funext m k
    exact (ckSol_isFormalSolution F G).2 m k
  have hpde_eval : bivEval (fpsDerivX (ckSol F G)) x y =
      bivEval F y (bivEval (ckSol F G) x y) * deriv (fun s ↦ bivEval (ckSol F G) x s) y +
        bivEval G y (bivEval (ckSol F G) x y) := by
    rw [hpde_series, (bivEval_add hmul_abs hcompG_abs).2, hmul_eval, hcompF_eval, hcompG_eval,
      hderY.deriv]
  rw [hpde_eval] at hderX
  exact ⟨habs_xy, hF_abs_val, hG_abs_val, hderY, hderX⟩

/-!
## Part 7: Reduction of Arbitrary Analytic Initial Data (§ I, Theorem B & Addenda A–B)

Given an analytic initial datum $\varphi(y) = \sum_{k=0}^\infty \varphi_k y^k$ with $\varphi(0) = 0$
(a constant shift $u \mapsto u - \varphi(0)$ reduces any $\varphi(0) = c_0$ to $\varphi(0) = 0$,
Kovalevskaya § I Addendum A, p. 10), shifting $u(x, y) = v(x, y) + \varphi(y)$ reduces
$$\partial_x u = F(y, u) \partial_y u + G(y, u), \qquad u(0, y) = \varphi(y)$$
to the zero-initial-data Cauchy problem
$$\partial_x v = \widetilde{F}(y, v) \partial_y v + \widetilde{G}(y, v), \qquad v(0, y) = 0,$$
with $\widetilde{F}(y, v) = F(y, v + \varphi(y))$ and
$\widetilde{G}(y, v) = F(y, v + \varphi(y)) \varphi'(y) + G(y, v + \varphi(y))$.
-/

/-- Formal solution predicate with arbitrary initial datum $u(0, y) = \varphi(y)$. -/
def IsFormalCKSolutionWithInitial (F G : ℕ → ℕ → ℂ) (φ : ℕ → ℂ) (u : ℕ → ℕ → ℂ) : Prop :=
  (∀ k : ℕ, u 0 k = φ k) ∧
  (∀ m k : ℕ, fpsDerivX u m k = fpsMul (fpsComp F u) (fpsDerivY u) m k + fpsComp G u m k)

/-- **Uniqueness of formal solutions with arbitrary initial datum (§ I, Theorem A):**
any two formal solutions of $\partial_x u = F(y, u) \partial_y u + G(y, u)$ sharing the same
initial datum $u(0, y) = \varphi(y)$ are identical. -/
theorem ckSol_with_initial_unique {F G : ℕ → ℕ → ℂ} {φ : ℕ → ℂ} {u₁ u₂ : ℕ → ℕ → ℂ}
    (h₁ : IsFormalCKSolutionWithInitial F G φ u₁)
    (h₂ : IsFormalCKSolutionWithInitial F G φ u₂) : u₁ = u₂ := by
  funext m k
  induction m using Nat.strong_induction_on generalizing k with
  | _ m ih =>
    cases m with
    | zero => exact (h₁.1 k).trans (h₂.1 k).symm
    | succ m =>
      have hle : ∀ i ≤ m, ∀ j, u₁ i j = u₂ i j := fun i hi j ↦ ih i (Nat.lt_succ_of_le hi) j
      have hr1 := h₁.2 m k
      have hr2 := h₂.2 m k
      rw [fpsMul_eq_of_eq_le (fun i hi j ↦ fpsComp_eq_of_eq_le F hle i hi j)
        (fun i hi j ↦ fpsDerivY_eq_of_eq_le hle i hi j) k,
        fpsComp_eq_of_eq_le G hle m le_rfl k] at hr1
      have heq : fpsDerivX u₁ m k = fpsDerivX u₂ m k := hr1.trans hr2.symm
      unfold fpsDerivX at heq
      have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact mul_left_cancel₀ hm1 heq

/-- Auxiliary bivariate power series $w(v, y) = v + \varphi(y)$ used to shift the unknown. -/
def shiftInitSeries (φ : ℕ → ℂ) (v y : ℕ) : ℂ :=
  if v = 1 ∧ y = 0 then 1 else if v = 0 then φ y else 0

/-- Shifted coefficient power series $\widetilde{A}(y, v) = A(y, v + \varphi(y))$. -/
def shiftCoeffs (A : ℕ → ℕ → ℂ) (φ : ℕ → ℂ) (p q : ℕ) : ℂ :=
  fpsComp A (shiftInitSeries φ) q p

/-- Bivariate representation of the $y$-derivative $\varphi'(y) = \sum_p (p + 1) \varphi_{p+1} y^p$.
-/
def phiDerivSeries (φ : ℕ → ℂ) (p q : ℕ) : ℂ :=
  if q = 0 then ((p + 1 : ℕ) : ℂ) * φ (p + 1) else 0

/-- Helper: univariate power series converging at `r_φ > 0` with `φ 0 = 0` admits a geometric
bound and can be made arbitrarily small on `{‖y‖ ≤ s}`. -/
lemma univariate_small_tail {φ : ℕ → ℂ} {r_φ : ℝ} (hrφ : 0 < r_φ)
    (hφ : Summable (fun k : ℕ ↦ φ k * (r_φ : ℂ) ^ k)) :
    ∃ C > 0, ∀ k : ℕ, ‖φ k‖ * r_φ ^ k ≤ C := by
  have htend : Tendsto (fun k : ℕ ↦ ‖φ k * (r_φ : ℂ) ^ k‖) atTop (𝓝 0) := by
    simpa using hφ.tendsto_atTop_zero.norm
  have hbdd : BddAbove (Set.range (fun k : ℕ ↦ ‖φ k * (r_φ : ℂ) ^ k‖)) :=
    htend.bddAbove_range
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right B 1), fun k ↦ ?_⟩
  have h1 : ‖φ k‖ * r_φ ^ k = ‖φ k * (r_φ : ℂ) ^ k‖ := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrφ.le]
  rw [h1]
  exact (hB ⟨k, rfl⟩).trans (le_max_left B 1)

/-- **Cauchy–Kovalevskaya Theorem with Arbitrary Analytic Initial Data (§ I, Theorem B):**
Given bivariate analytic power series $F, G$ converging at $(r, r)$ ($r > 0$) and an analytic
initial datum $\varphi(y) = \sum_{k=0}^\infty \varphi_k y^k$ converging at $r_\varphi > 0$ with
$\varphi(0) = 0$, there exist $\delta_x > 0, \delta_y > 0$ and a convergent bivariate power series
$u$ (constructed by shifting $u = v + \varphi$ with $v = \mathrm{ckSol}\,\widetilde{F}\,\widetilde{G}$)
such that $U(x, y) := \mathrm{bivEval}\,u\,x\,y$ satisfies on $\{\|x\| < \delta_x, \|y\| < \delta_y\}$:
1. $u$ is absolutely summable on $\{\|x\| < \delta_x, \|y\| < \delta_y\}$;
2. $U(0, y) = \sum_{k=0}^\infty \varphi_k y^k$;
3. $U(x, y)$ is complex-differentiable in both $x$ and $y$, and satisfies
   $$\frac{\partial U}{\partial x}(x, y)
     = F(y, U(x, y)) \frac{\partial U}{\partial y}(x, y) + G(y, U(x, y)).$$ -/
theorem cauchy_kovalevskaya_with_initial_data {F G : ℕ → ℕ → ℂ} {φ : ℕ → ℂ} {r r_φ : ℝ}
    (hr : 0 < r) (hrφ : 0 < r_φ) (hφ0 : φ 0 = 0)
    (hF : Summable (fun p : ℕ × ℕ ↦ F p.1 p.2 * (r : ℂ) ^ p.1 * (r : ℂ) ^ p.2))
    (hG : Summable (fun p : ℕ × ℕ ↦ G p.1 p.2 * (r : ℂ) ^ p.1 * (r : ℂ) ^ p.2))
    (hφ : Summable (fun k : ℕ ↦ φ k * (r_φ : ℂ) ^ k)) :
    let F_tilde := shiftCoeffs F φ
    let G_tilde := fpsAdd (fpsMul F_tilde (phiDerivSeries φ)) (shiftCoeffs G φ)
    let u : ℕ → ℕ → ℂ := fun m k ↦ ckSol F_tilde G_tilde m k + if m = 0 then φ k else 0
    ∃ δ_x > 0, ∃ δ_y > 0,
      BivAbsSummable u δ_x δ_y ∧
      (∀ y : ℂ, ‖y‖ < δ_y → bivEval u 0 y = ∑' k : ℕ, φ k * y ^ k) ∧
      (∀ x y : ℂ, ‖x‖ < δ_x → ‖y‖ < δ_y →
        HasDerivAt (fun s ↦ bivEval u x s) (bivEval (fpsDerivY u) x y) y ∧
        HasDerivAt (fun t ↦ bivEval u t y)
          (bivEval F y (bivEval u x y) * deriv (fun s ↦ bivEval u x s) y +
            bivEval G y (bivEval u x y)) x) := by
  intro F_tilde G_tilde u
  obtain ⟨M₁, hM₁, hFM₁⟩ := biv_exists_majorant hr hF
  obtain ⟨M₂, hM₂, hGM₂⟩ := biv_exists_majorant hr hG
  let M : ℝ := max M₁ M₂
  have hM : 0 < M := lt_of_lt_of_le hM₁ (le_max_left M₁ M₂)
  have hFM : BivMajorizes F (majorantBiv M r) := fun p q ↦
    ⟨majorantBiv_nonneg hM.le hr p q, (hFM₁ p q).2.trans (by
      unfold majorantBiv; gcongr; exact le_max_left M₁ M₂)⟩
  have hGM : BivMajorizes G (majorantBiv M r) := fun p q ↦
    ⟨majorantBiv_nonneg hM.le hr p q, (hGM₂ p q).2.trans (by
      unfold majorantBiv; gcongr; exact le_max_right M₁ M₂)⟩
  obtain ⟨C, hC, hφC⟩ := univariate_small_tail hrφ hφ
  let s : ℝ := min (r / 4) (min (r_φ / 2) (r * r_φ / (8 * C)))
  have hs : 0 < s := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hs_r : s ≤ r / 4 := min_le_left _ _
  have hs_rφ : s ≤ r_φ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hs_C : s ≤ r * r_φ / (8 * C) := (min_le_right _ _).trans (min_le_right _ _)
  have hs_lt_rφ : s < r_φ := by linarith
  -- Bound `∑' k, ‖φ k‖ * s ^ k ≤ r / 4`.
  have hφ_dom : ∀ k : ℕ, ‖φ k‖ * s ^ k ≤ if k = 0 then 0 else C * (s / r_φ) ^ k := by
    intro k
    cases k with
    | zero => simp [hφ0]
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      have h1 : ‖φ (k + 1)‖ ≤ C / r_φ ^ (k + 1) :=
        (le_div_iff₀ (pow_pos hrφ _)).mpr (hφC (k + 1))
      calc ‖φ (k + 1)‖ * s ^ (k + 1)
          ≤ (C / r_φ ^ (k + 1)) * s ^ (k + 1) :=
            mul_le_mul_of_nonneg_right h1 (pow_nonneg hs.le _)
        _ = C * (s / r_φ) ^ (k + 1) := by rw [div_pow]; ring
  have hsr_lt : s / r_φ ≤ 1 / 2 := by
    rw [div_le_iff₀ hrφ]; linarith
  have hgeom_φ : HasSum (fun k : ℕ ↦ C * (s / r_φ) ^ (k + 1))
      (C * (s / r_φ) / (1 - s / r_φ)) := by
    have hg := (hasSum_geometric_of_lt_one (by positivity) (by linarith : s / r_φ < 1)).mul_left
      (C * (s / r_φ))
    rw [div_eq_mul_inv]
    refine hg.congr_fun fun k ↦ ?_
    rw [pow_succ']; ring
  have hφ_sum_s : Summable (fun k : ℕ ↦ ‖φ k‖ * s ^ k) := by
    have hmaj : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else C * (s / r_φ) ^ k) := by
      refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_)
        ((summable_geometric_of_lt_one (by positivity) (by linarith : s / r_φ < 1)).mul_left C)
      split_ifs
      · positivity
      · exact le_rfl
    exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hφ_dom hmaj
  have hφ_tsum_le : ∑' k : ℕ, ‖φ k‖ * s ^ k ≤ r / 4 := by
    have hshift_sum : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else C * (s / r_φ) ^ k)
        (C * (s / r_φ) / (1 - s / r_φ)) := by
      rw [← hasSum_nat_add_iff' 1] at hgeom_φ
      · simp only [Finset.sum_range_one] at hgeom_φ
        have hsub : C * (s / r_φ) / (1 - s / r_φ) =
            C * (s / r_φ) / (1 - s / r_φ) + 0 := by ring
        have h1 : HasSum (fun k : ℕ ↦ C * (s / r_φ) ^ (k + 1)) (C * (s / r_φ) / (1 - s / r_φ)) := by
          have hg := (hasSum_geometric_of_lt_one (by positivity) (by linarith : s / r_φ < 1)).mul_left
            (C * (s / r_φ))
          rw [div_eq_mul_inv]
          exact hg.congr_fun fun k ↦ by rw [pow_succ']; ring
        have h2 := (hasSum_nat_add_iff' 1 (f := fun k : ℕ ↦ if k = 0 then (0 : ℝ) else
            C * (s / r_φ) ^ k)).mp (by simpa using h1)
        simpa using h2
    have hle1 : ∑' k : ℕ, ‖φ k‖ * s ^ k ≤ C * (s / r_φ) / (1 - s / r_φ) :=
      (hφ_sum_s.tsum_le_tsum hφ_dom hshift_sum.summable).trans hshift_sum.tsum_eq.le
    have hle2 : C * (s / r_φ) / (1 - s / r_φ) ≤ r / 4 := by
      have hden : (1 / 2 : ℝ) ≤ 1 - s / r_φ := by linarith
      have hnum : C * (s / r_φ) ≤ r / 8 := by
        calc C * (s / r_φ) ≤ C * ((r * r_φ / (8 * C)) / r_φ) := by gcongr
          _ = r / 8 := by field_simp [hrφ.ne', hC.ne']
      calc C * (s / r_φ) / (1 - s / r_φ)
          ≤ (r / 8) / (1 / 2) := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = r / 4 := by ring
    exact hle1.trans hle2
  -- Show `w = shiftInitSeries φ` is absolutely summable at `(s, s)` with `bivAbsSum w s s ≤ r / 2`.
  have hw_abs : ∀ v y : ℂ, ‖v‖ ≤ s → ‖y‖ ≤ s →
      BivAbsSummable (shiftInitSeries φ) ‖v‖ ‖y‖ ∧
      bivAbsSum (shiftInitSeries φ) ‖v‖ ‖y‖ ≤ r / 2 ∧
      bivEval (shiftInitSeries φ) v y = v + ∑' k : ℕ, φ k * y ^ k := by
    intro v y hv hy
    let g₁ : ℕ × ℕ → ℂ := fun p ↦ if p.1 = 1 ∧ p.2 = 0 then v else 0
    let g₂ : ℕ × ℕ → ℂ := fun p ↦ if p.1 = 0 then φ p.2 * y ^ p.2 else 0
    have hterm_eq : ∀ p : ℕ × ℕ,
        shiftInitSeries φ p.1 p.2 * v ^ p.1 * y ^ p.2 = g₁ p + g₂ p := by
      intro ⟨m, k⟩
      unfold shiftInitSeries
      dsimp only [g₁, g₂]
      by_cases h10 : m = 1 ∧ k = 0
      · rcases h10 with ⟨rfl, rfl⟩; simp
      · by_cases h0 : m = 0
        · subst h0; simp
        · simp [h10, h0]
    have hnorm_eq : ∀ p : ℕ × ℕ,
        ‖shiftInitSeries φ p.1 p.2‖ * ‖v‖ ^ p.1 * ‖y‖ ^ p.2 = ‖g₁ p‖ + ‖g₂ p‖ := by
      intro ⟨m, k⟩
      unfold shiftInitSeries
      dsimp only [g₁, g₂]
      by_cases h10 : m = 1 ∧ k = 0
      · rcases h10 with ⟨rfl, rfl⟩; simp
      · by_cases h0 : m = 0
        · subst h0; simp [norm_pow]
        · simp [h10, h0]
    have hg1_norm : HasSum (fun p : ℕ × ℕ ↦ ‖g₁ p‖) ‖v‖ := by
      have hs1 := hasSum_single ((1, 0) : ℕ × ℕ) (f := fun p : ℕ × ℕ ↦ ‖g₁ p‖) (fun ⟨m, k⟩ hne ↦ by
        simp only [ne_eq, Prod.mk.injEq] at hne; simp [g₁, hne])
      simpa [g₁] using hs1
    have hg1_val : HasSum g₁ v := by
      have hs1 := hasSum_single ((1, 0) : ℕ × ℕ) (f := g₁) (fun ⟨m, k⟩ hne ↦ by
        simp only [ne_eq, Prod.mk.injEq] at hne; simp [g₁, hne])
      simpa [g₁] using hs1
    have hφ_norm_y : Summable (fun k : ℕ ↦ ‖φ k‖ * ‖y‖ ^ k) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun k ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg y) hy k) (norm_nonneg _))
        hφ_sum_s
    have hφ_val_y : Summable (fun k : ℕ ↦ φ k * y ^ k) :=
      Summable.of_norm_bounded hφ_norm_y fun k ↦ by simp [norm_pow]
    have hinj0 : Function.Injective (fun k : ℕ ↦ ((0 : ℕ), k)) :=
      fun _ _ h ↦ (Prod.mk.inj h).2
    have hg2_norm : HasSum (fun p : ℕ × ℕ ↦ ‖g₂ p‖) (∑' k : ℕ, ‖φ k‖ * ‖y‖ ^ k) := by
      have h1 : HasSum (fun k : ℕ ↦ ‖g₂ (0, k)‖) (∑' k : ℕ, ‖φ k‖ * ‖y‖ ^ k) := by
        refine hφ_norm_y.hasSum.congr_fun fun k ↦ ?_
        simp [g₂, norm_pow]
      exact (hinj0.hasSum_iff (f := fun p : ℕ × ℕ ↦ ‖g₂ p‖) (fun ⟨m, k⟩ hnot ↦ by
        cases m with
        | zero => exact absurd ⟨k, rfl⟩ hnot
        | succ m => simp [g₂])).mp h1
    have hg2_val : HasSum g₂ (∑' k : ℕ, φ k * y ^ k) := by
      have h1 : HasSum (fun k : ℕ ↦ g₂ (0, k)) (∑' k : ℕ, φ k * y ^ k) :=
        hφ_val_y.hasSum.congr_fun fun k ↦ by simp [g₂]
      exact (hinj0.hasSum_iff (f := g₂) (fun ⟨m, k⟩ hnot ↦ by
        cases m with
        | zero => exact absurd ⟨k, rfl⟩ hnot
        | succ m => simp [g₂])).mp h1
    have hsum_norm : HasSum (fun p : ℕ × ℕ ↦ ‖shiftInitSeries φ p.1 p.2‖ * ‖v‖ ^ p.1 * ‖y‖ ^ p.2)
        (‖v‖ + ∑' k : ℕ, ‖φ k‖ * ‖y‖ ^ k) :=
      (hg1_norm.add hg2_norm).congr_fun fun p ↦ hnorm_eq p
    have hsum_val : HasSum (fun p : ℕ × ℕ ↦ shiftInitSeries φ p.1 p.2 * v ^ p.1 * y ^ p.2)
        (v + ∑' k : ℕ, φ k * y ^ k) :=
      (hg1_val.add hg2_val).congr_fun fun p ↦ hterm_eq p
    have hle_y : ∑' k : ℕ, ‖φ k‖ * ‖y‖ ^ k ≤ r / 4 :=
      (hφ_norm_y.tsum_le_tsum (fun k ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg y) hy k) (norm_nonneg _)) hφ_sum_s).trans hφ_tsum_le
    refine ⟨hsum_norm.summable, ?_, hsum_val.tsum_eq⟩
    rw [bivAbsSum, hsum_norm.tsum_eq]
    linarith
  -- Show `F_tilde` and `G_tilde` are absolutely summable at `(s, s)`.
  have hshift_eval : ∀ A : ℕ → ℕ → ℂ, BivMajorizes A (majorantBiv M r) →
      BivAbsSummable (shiftCoeffs A φ) s s ∧
      ∀ y v : ℂ, ‖y‖ ≤ s → ‖v‖ ≤ s →
        bivEval (shiftCoeffs A φ) y v = bivEval A y (v + ∑' k : ℕ, φ k * y ^ k) := by
    intro A hA
    have hw00 : shiftInitSeries φ 0 0 = 0 := by simp [shiftInitSeries, hφ0]
    have hws := hw_abs (s : ℂ) (s : ℂ) (by simp [abs_of_pos hs]) (by simp [abs_of_pos hs])
    have hnorm_s : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
    rw [hnorm_s] at hws
    have hAs : BivAbsSummable A s (bivAbsSum (shiftInitSeries φ) s s) :=
      bivAbsSummable_of_majorantBiv hM.le hr hs.le (bivAbsSum_nonneg _ hs.le hs.le)
        (by linarith [hws.2.1]) hA
    have hcomp_s := fpsComp_bivEval (A := A) (u := shiftInitSeries φ) (x := (s : ℂ)) (y := (s : ℂ))
      hw00 (by rw [hnorm_s]; exact hws.1) (by rw [hnorm_s]; exact hAs)
    have habs_shift : BivAbsSummable (shiftCoeffs A φ) s s := by
      have h1 := (Equiv.prodComm ℕ ℕ).summable_iff.mpr hcomp_s.1
      refine h1.congr fun p ↦ ?_
      dsimp [shiftCoeffs]
      rw [hnorm_s]; ring
    refine ⟨habs_shift, fun y v hy hv ↦ ?_⟩
    obtain ⟨hw_yv, hw_le, hw_val⟩ := hw_abs v y hv hy
    have hAyv : BivAbsSummable A ‖y‖ (bivAbsSum (shiftInitSeries φ) ‖v‖ ‖y‖) :=
      bivAbsSummable_of_majorantBiv hM.le hr (norm_nonneg y)
        (bivAbsSum_nonneg _ (norm_nonneg v) (norm_nonneg y)) (by linarith) hA
    have hcomp_yv := (fpsComp_bivEval hw00 hw_yv hAyv).2
    have htrans : bivEval (shiftCoeffs A φ) y v = bivEval (fpsComp A (shiftInitSeries φ)) v y := by
      unfold bivEval shiftCoeffs
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
      refine tsum_congr fun p ↦ ?_
      dsimp
      ring
    rw [htrans, hcomp_yv, hw_val]
  obtain ⟨hFt_abs, hFt_eval⟩ := hshift_eval F hFM
  obtain ⟨hGt0_abs, hGt0_eval⟩ := hshift_eval G hGM
  have hphiD_abs : BivAbsSummable (phiDerivSeries φ) s s := by
    have hinj : Function.Injective (fun k : ℕ ↦ (k, (0 : ℕ))) := fun _ _ h ↦ (Prod.mk.inj h).1
    have h1 : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * ‖φ (k + 1)‖ * s ^ k) := by
      have hdom : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * ‖φ (k + 1)‖ * s ^ k ≤
          (C / r_φ) * (((k + 1 : ℕ) : ℝ) * (s / r_φ) ^ k) := by
        intro k
        have h1' : ‖φ (k + 1)‖ ≤ C / r_φ ^ (k + 1) :=
          (le_div_iff₀ (pow_pos hrφ _)).mpr (hφC (k + 1))
        calc ((k + 1 : ℕ) : ℝ) * ‖φ (k + 1)‖ * s ^ k
            ≤ ((k + 1 : ℕ) : ℝ) * (C / r_φ ^ (k + 1)) * s ^ k := by gcongr
          _ = (C / r_φ) * (((k + 1 : ℕ) : ℝ) * (s / r_φ) ^ k) := by
              rw [pow_succ', div_pow]; ring
      have hmid : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * (s / r_φ) ^ k) := by
        have hθ : (s / r_φ) < 3 / 4 := by linarith
        have hθpos : 0 < s / r_φ := div_pos hs hrφ
        have hdom2 : ∀ k : ℕ, ((k + 1 : ℕ) : ℝ) * (s / r_φ) ^ k ≤
            (3 / 4 - s / r_φ)⁻¹ * (3 / 4 : ℝ) ^ (k + 1) := fun k ↦ by
          simpa using nat_mul_pow_pred_le hθpos hθ (k + 1)
        exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom2
          (((summable_geometric_of_lt_one (by norm_num) (by norm_num : (3 / 4 : ℝ) < 1)).comp_injective
            Nat.succ_injective).mul_left _)
      exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hdom (hmid.mul_left _)
    have h2 : Summable (fun p : ℕ × ℕ ↦ ‖phiDerivSeries φ p.1 p.2‖ * s ^ p.1 * s ^ p.2) := by
      rw [← hinj.summable_iff (fun ⟨m, k⟩ hnot ↦ by
        cases k with
        | zero => exact absurd ⟨m, rfl⟩ hnot
        | succ k => simp [phiDerivSeries])]
      refine h1.congr fun k ↦ ?_
      dsimp only [Function.comp, phiDerivSeries]
      simp only [↓reduceIte, pow_zero, mul_one, norm_mul, Complex.norm_natCast]
    exact h2
  have hGt_abs : BivAbsSummable G_tilde s s := by
    have hnorm_s : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
    have hmul := (fpsMul_bivEval (x := (s : ℂ)) (y := (s : ℂ))
      (by rw [hnorm_s]; exact hFt_abs) (by rw [hnorm_s]; exact hphiD_abs)).1
    have hadd := (bivEval_add (x := (s : ℂ)) (y := (s : ℂ)) hmul
      (by rw [hnorm_s]; exact hGt0_abs)).1
    rw [hnorm_s] at hadd
    exact hadd
  -- Apply `cauchy_kovalevskaya_analytic_solution` to `(F_tilde, G_tilde)` at radius `s > 0`!
  have hnorm_s : ‖(s : ℂ)‖ = s := by simp [abs_of_pos hs]
  have hFt_summable : Summable (fun p : ℕ × ℕ ↦ F_tilde p.1 p.2 * (s : ℂ) ^ p.1 * (s : ℂ) ^ p.2) :=
    bivEval_summable (by rw [hnorm_s]; exact hFt_abs)
  have hGt_summable : Summable (fun p : ℕ × ℕ ↦ G_tilde p.1 p.2 * (s : ℂ) ^ p.1 * (s : ℂ) ^ p.2) :=
    bivEval_summable (by rw [hnorm_s]; exact hGt_abs)
  obtain ⟨δ_x', hδx', δ_y', hδy', hv_abs_δ', hv_init, hv_pde⟩ :=
    cauchy_kovalevskaya_analytic_solution hs hFt_summable hGt_summable
  -- Choose `δ_y = min δ_y' (s / 2)` and shrink `δ_x ≤ δ_x'` so `bivAbsSum v δ_x δ_y ≤ s`.
  let δ_y : ℝ := min δ_y' (s / 2)
  have hδy : 0 < δ_y := lt_min hδy' (by positivity)
  have hδy_le_y' : δ_y ≤ δ_y' := min_le_left _ _
  have hδy_lt_s : δ_y < s := (min_le_right _ _).trans_lt (by linarith)
  -- Since `ckSol F_tilde G_tilde 0 k = 0`, `bivAbsSum v δ_x δ_y ≤ (δ_x / δ_x') * bivAbsSum v δ_x' δ_y'`.
  let K : ℝ := bivAbsSum (ckSol F_tilde G_tilde) δ_x' δ_y' + 1
  have hK : 0 < K := add_pos_of_nonneg_of_pos (bivAbsSum_nonneg _ hδx'.le hδy'.le) one_pos
  let δ_x : ℝ := min (δ_x' / 2) (s * δ_x' / (2 * K))
  have hδx : 0 < δ_x := lt_min (by positivity) (by positivity)
  have hδx_lt_x' : δ_x < δ_x' := (min_le_left _ _).trans_lt (by linarith)
  have hv_abs_δ : BivAbsSummable (ckSol F_tilde G_tilde) δ_x δ_y :=
    bivAbsSummable_mono hδx.le hδy.le hδx_lt_x'.le hδy_le_y' hv_abs_δ'
  have hv_bound_δ : bivAbsSum (ckSol F_tilde G_tilde) δ_x δ_y ≤ s := by
    have hscale : ∀ p : ℕ × ℕ,
        ‖ckSol F_tilde G_tilde p.1 p.2‖ * δ_x ^ p.1 * δ_y ^ p.2 ≤
        (δ_x / δ_x') * (‖ckSol F_tilde G_tilde p.1 p.2‖ * δ_x' ^ p.1 * δ_y' ^ p.2) := by
      intro ⟨m, k⟩
      cases m with
      | zero =>
        simp [(ckSol_isFormalSolution F_tilde G_tilde).1 k]
      | succ m =>
        have h1 : δ_x ^ m ≤ δ_x' ^ m := pow_le_pow_left₀ hδx.le hδx_lt_x'.le m
        have h2 : δ_y ^ k ≤ δ_y' ^ k := pow_le_pow_left₀ hδy.le hδy_le_y' k
        have h3 : δ_x ^ (m + 1) ≤ (δ_x / δ_x') * δ_x' ^ (m + 1) := by
          rw [pow_succ', pow_succ',
            show (δ_x / δ_x') * (δ_x' * δ_x' ^ m) = δ_x * δ_x' ^ m by field_simp [hδx'.ne']]
          exact mul_le_mul_of_nonneg_left h1 hδx.le
        calc ‖ckSol F_tilde G_tilde (m + 1) k‖ * δ_x ^ (m + 1) * δ_y ^ k
            ≤ ‖ckSol F_tilde G_tilde (m + 1) k‖ * ((δ_x / δ_x') * δ_x' ^ (m + 1)) * δ_y' ^ k := by
              gcongr
          _ = (δ_x / δ_x') * (‖ckSol F_tilde G_tilde (m + 1) k‖ * δ_x' ^ (m + 1) * δ_y' ^ k) := by
              ring
    have hts : bivAbsSum (ckSol F_tilde G_tilde) δ_x δ_y ≤
        (δ_x / δ_x') * bivAbsSum (ckSol F_tilde G_tilde) δ_x' δ_y' := by
      unfold bivAbsSum
      rw [← tsum_mul_left]
      exact hv_abs_δ.tsum_le_tsum hscale (hv_abs_δ'.mul_left _)
    have hleK : (δ_x / δ_x') * bivAbsSum (ckSol F_tilde G_tilde) δ_x' δ_y' ≤ s / 2 := by
      have h1 : δ_x / δ_x' ≤ s / (2 * K) := by
        rw [div_le_iff₀ hδx']
        calc δ_x ≤ s * δ_x' / (2 * K) := min_le_right _ _
          _ = s / (2 * K) * δ_x' := by ring
      have h2 : bivAbsSum (ckSol F_tilde G_tilde) δ_x' δ_y' ≤ K := by dsimp only [K]; linarith
      calc (δ_x / δ_x') * bivAbsSum (ckSol F_tilde G_tilde) δ_x' δ_y'
          ≤ (s / (2 * K)) * K :=
            mul_le_mul h1 h2 (bivAbsSum_nonneg _ hδx'.le hδy'.le) (by positivity)
        _ = s / 2 := by field_simp [hK.ne']
    linarith
  -- Decompose `u = v + φ_biv`.
  let φ_biv : ℕ → ℕ → ℂ := fun m k ↦ if m = 0 then φ k else 0
  have hφ_biv_abs : BivAbsSummable φ_biv δ_x δ_y := by
    have hinj : Function.Injective (fun k : ℕ ↦ ((0 : ℕ), k)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [BivAbsSummable, ← hinj.summable_iff (fun ⟨m, k⟩ hnot ↦ by
      cases m with
      | zero => exact absurd ⟨k, rfl⟩ hnot
      | succ m => simp [φ_biv])]
    refine Summable.of_nonneg_of_le (fun _ ↦ by dsimp only [Function.comp, φ_biv]; positivity)
      (fun k ↦ ?_) hφ_sum_s
    dsimp only [Function.comp, φ_biv]
    simp only [↓reduceIte, pow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδy.le hδy_lt_s.le k) (norm_nonneg _)
  have hu_abs_δ : BivAbsSummable u δ_x δ_y := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
      (hv_abs_δ.add hφ_biv_abs)
    calc ‖u p.1 p.2‖ * δ_x ^ p.1 * δ_y ^ p.2
        ≤ (‖ckSol F_tilde G_tilde p.1 p.2‖ + ‖φ_biv p.1 p.2‖) * δ_x ^ p.1 * δ_y ^ p.2 := by
          gcongr; exact norm_add_le _ _
      _ = ‖ckSol F_tilde G_tilde p.1 p.2‖ * δ_x ^ p.1 * δ_y ^ p.2 +
            ‖φ_biv p.1 p.2‖ * δ_x ^ p.1 * δ_y ^ p.2 := by ring
  have hφ_biv_eval : ∀ x y : ℂ, ‖y‖ < δ_y →
      bivEval φ_biv x y = ∑' k : ℕ, φ k * y ^ k := by
    intro x y _
    unfold bivEval
    have hinj : Function.Injective (fun k : ℕ ↦ ((0 : ℕ), k)) := fun _ _ h ↦ (Prod.mk.inj h).2
    rw [← hinj.tsum_eq (f := fun p : ℕ × ℕ ↦ φ_biv p.1 p.2 * x ^ p.1 * y ^ p.2)]
    · refine tsum_congr fun k ↦ by simp [φ_biv]
    · intro ⟨m, k⟩ hsupp
      cases m with
      | zero => exact ⟨k, rfl⟩
      | succ m => simp [φ_biv, Function.mem_support] at hsupp
  have hu_eval_split : ∀ x y : ℂ, ‖x‖ < δ_x → ‖y‖ < δ_y →
      bivEval u x y = bivEval (ckSol F_tilde G_tilde) x y + ∑' k : ℕ, φ k * y ^ k := by
    intro x y hx hy
    have h1 := (bivEval_add
      (bivAbsSummable_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le hv_abs_δ)
      (bivAbsSummable_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le hφ_biv_abs)).2
    change bivEval u x y = bivEval (ckSol F_tilde G_tilde) x y + bivEval φ_biv x y at h1
    rw [h1, hφ_biv_eval x y hy]
  refine ⟨δ_x, hδx, δ_y, hδy, hu_abs_δ, ?_, ?_⟩
  · intro y hy
    rw [hu_eval_split 0 y (by simpa using hδx) hy, hv_init y, zero_add]
  · intro x y hx hy
    obtain ⟨-, hderY_u⟩ := bivEval_hasDerivAt_y hδx hδy hu_abs_δ hx hy
    refine ⟨hderY_u, ?_⟩
    have hx' : ‖x‖ < δ_x' := hx.trans hδx_lt_x'
    have hy' : ‖y‖ < δ_y' := hy.trans_le hδy_le_y'
    have hys : ‖y‖ ≤ s := (hy.trans hδy_lt_s).le
    obtain ⟨hv_xy, -, -, hderY_v, hderX_v⟩ := hv_pde x y hx' hy'
    have hv_le_s : ‖bivEval (ckSol F_tilde G_tilde) x y‖ ≤ s :=
      (norm_bivEval_le hv_xy).trans
        ((bivAbsSum_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le hv_abs_δ).trans hv_bound_δ)
    -- Derivative of `t ↦ bivEval u t y` equals derivative of `t ↦ bivEval v t y`.
    have hEq_t : (fun t ↦ bivEval u t y) =ᶠ[𝓝 x]
        fun t ↦ bivEval (ckSol F_tilde G_tilde) t y + ∑' k : ℕ, φ k * y ^ k := by
      have hopen : IsOpen {t : ℂ | ‖t‖ < δ_x} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hx] with t ht
      exact hu_eval_split t y ht hy
    have hderX_u : HasDerivAt (fun t ↦ bivEval u t y)
        (bivEval F_tilde y (bivEval (ckSol F_tilde G_tilde) x y) *
          deriv (fun s ↦ bivEval (ckSol F_tilde G_tilde) x s) y +
          bivEval G_tilde y (bivEval (ckSol F_tilde G_tilde) x y)) x :=
      (hderX_v.add_const _).congr_of_eventuallyEq hEq_t
    -- Derivative of `s ↦ bivEval u x s` equals `deriv_y v + φ'(y)`.
    have hderY_φ : HasDerivAt (fun z : ℂ ↦ bivEval φ_biv x z) (bivEval (fpsDerivY φ_biv) x y) y :=
      (bivEval_hasDerivAt_y hδx hδy hφ_biv_abs hx hy).2
    have hEq_s : (fun z ↦ bivEval u x z) =ᶠ[𝓝 y]
        fun z ↦ bivEval (ckSol F_tilde G_tilde) x z + bivEval φ_biv x z := by
      have hopen : IsOpen {z : ℂ | ‖z‖ < δ_y} := isOpen_lt continuous_norm continuous_const
      filter_upwards [hopen.mem_nhds hy] with z hz
      rw [hu_eval_split x z hx hz, hφ_biv_eval x z hz]
    have hderY_u_eq : deriv (fun z ↦ bivEval u x z) y =
        deriv (fun z ↦ bivEval (ckSol F_tilde G_tilde) x z) y +
          bivEval (fpsDerivY φ_biv) x y := by
      have hd := (hderY_v.add hderY_φ).congr_of_eventuallyEq hEq_s
      rw [hd.deriv, hderY_v.deriv]
    -- Identify `bivEval (phiDerivSeries φ) y v = bivEval (fpsDerivY φ_biv) x y`.
    have hphiD_eq : bivEval (phiDerivSeries φ) y (bivEval (ckSol F_tilde G_tilde) x y) =
        bivEval (fpsDerivY φ_biv) x y := by
      set Vxy : ℂ := bivEval (ckSol F_tilde G_tilde) x y
      unfold bivEval
      have hinj1 : Function.Injective (fun k : ℕ ↦ (k, (0 : ℕ))) := fun _ _ h ↦ (Prod.mk.inj h).1
      have hinj2 : Function.Injective (fun k : ℕ ↦ ((0 : ℕ), k)) := fun _ _ h ↦ (Prod.mk.inj h).2
      rw [← hinj1.tsum_eq (f := fun p : ℕ × ℕ ↦
          phiDerivSeries φ p.1 p.2 * y ^ p.1 * Vxy ^ p.2),
        ← hinj2.tsum_eq (f := fun p : ℕ × ℕ ↦ fpsDerivY φ_biv p.1 p.2 * x ^ p.1 * y ^ p.2)]
      · refine tsum_congr fun k ↦ by simp [phiDerivSeries, fpsDerivY, φ_biv]
      · intro ⟨m, k⟩ hsupp
        cases m with
        | zero => exact ⟨k, rfl⟩
        | succ m => simp [fpsDerivY, φ_biv, Function.mem_support] at hsupp
      · intro ⟨m, k⟩ hsupp
        cases k with
        | zero => exact ⟨m, rfl⟩
        | succ k => simp [phiDerivSeries, Function.mem_support] at hsupp
    -- Evaluate `F_tilde` and `G_tilde` at `(y, v)`.
    have hFt_yv := hFt_eval y (bivEval (ckSol F_tilde G_tilde) x y) hys hv_le_s
    have hGt0_yv := hGt0_eval y (bivEval (ckSol F_tilde G_tilde) x y) hys hv_le_s
    have hFt_abs_yv : BivAbsSummable F_tilde ‖y‖ ‖bivEval (ckSol F_tilde G_tilde) x y‖ :=
      bivAbsSummable_mono (norm_nonneg y) (norm_nonneg _) hys hv_le_s hFt_abs
    have hphiD_abs_yv : BivAbsSummable (phiDerivSeries φ) ‖y‖
        ‖bivEval (ckSol F_tilde G_tilde) x y‖ :=
      bivAbsSummable_mono (norm_nonneg y) (norm_nonneg _) hys hv_le_s hphiD_abs
    have hGt0_abs_yv : BivAbsSummable (shiftCoeffs G φ) ‖y‖
        ‖bivEval (ckSol F_tilde G_tilde) x y‖ :=
      bivAbsSummable_mono (norm_nonneg y) (norm_nonneg _) hys hv_le_s hGt0_abs
    obtain ⟨hmul_abs, -, hmul_eval⟩ := fpsMul_bivEval hFt_abs_yv hphiD_abs_yv
    have hGt_yv : bivEval G_tilde y (bivEval (ckSol F_tilde G_tilde) x y) =
        bivEval F y (bivEval u x y) * bivEval (fpsDerivY φ_biv) x y +
          bivEval G y (bivEval u x y) := by
      rw [show G_tilde = fpsAdd (fpsMul F_tilde (phiDerivSeries φ)) (shiftCoeffs G φ) from rfl,
        (bivEval_add hmul_abs hGt0_abs_yv).2, hmul_eval, hFt_yv, hGt0_yv, hphiD_eq,
        ← hu_eval_split x y hx hy]
    have hrhs_eq :
        bivEval F_tilde y (bivEval (ckSol F_tilde G_tilde) x y) *
          deriv (fun s ↦ bivEval (ckSol F_tilde G_tilde) x s) y +
          bivEval G_tilde y (bivEval (ckSol F_tilde G_tilde) x y) =
        bivEval F y (bivEval u x y) * deriv (fun s ↦ bivEval u x s) y +
          bivEval G y (bivEval u x y) := by
      rw [hFt_yv, ← hu_eval_split x y hx hy, hGt_yv, hderY_u_eq]
      ring
    exact hrhs_eq ▸ hderX_u

/-!
## Part 8: The $r$-Component Normal Quasilinear System (§ I, Eqs. (1.), ($1^a.$), Theorems A & B)

We extend Kovalevskaya's § I proof to an $r$-component first-order quasilinear normal system
$$\frac{\partial u_i}{\partial x}
  = \sum_{j=1}^r F_{i, j}(y, u_1, \ldots, u_r) \frac{\partial u_j}{\partial y}
    + G_i(y, u_1, \ldots, u_r),
  \qquad u_i(0, y) = 0 \quad (i = 1, \ldots, r),$$
using Kovalevskaya's symmetry reduction (pp. 8–9) to the single scalar algebraic majorant
`majorantV M ρ r`.
-/

/-- Finite Cauchy product of an `r`-tuple of bivariate formal power series. -/
def fpsFinProd {R : Type*} [CommSemiring R] :
    ∀ {r : ℕ}, (Fin r → ℕ → ℕ → R) → ℕ → ℕ → R
  | 0, _ => fpsOne
  | _ + 1, f => fpsMul (f 0) (fpsFinProd (fun l ↦ f l.succ))

/-- Multivariate formal monomial $\prod_{l : \mathrm{Fin}\,r} u_l^{\alpha_l}$. -/
def fpsMultiPow {R : Type*} [CommSemiring R] {r : ℕ}
    (u : Fin r → ℕ → ℕ → R) (α : Fin r → ℕ) : ℕ → ℕ → R :=
  fpsFinProd (fun l ↦ fpsPow (u l) (α l))

/-- Multivariate formal composition
$A(y, u_1, \ldots, u_r) = \sum_{p, \alpha} A_{p, \alpha} y^p \prod_{l} u_l^{\alpha_l}$
for $u_l(0, 0) = 0$. -/
def fpsCompMulti {R : Type*} [CommSemiring R] {r : ℕ}
    (A : ℕ → (Fin r → ℕ) → R) (u : Fin r → ℕ → ℕ → R) (m k : ℕ) : R :=
  ∑ p ∈ Finset.range (k + 1),
    ∑ d ∈ Finset.range (m + k + 1),
      ∑ α ∈ Finset.piAntidiag Finset.univ d,
        A p α * fpsMultiPow u α m (k - p)

lemma fpsPow_add {R : Type*} [CommSemiring R] (u : ℕ → ℕ → R) (a b : ℕ) :
    ∀ m k, fpsPow u (a + b) m k = fpsMul (fpsPow u a) (fpsPow u b) m k := by
  induction b with
  | zero =>
    intro m k
    rw [Nat.add_zero]
    exact (fpsMul_fpsOne _ m k).symm
  | succ b ih =>
    intro m k
    change fpsMul (fpsPow u (a + b)) u m k = fpsMul (fpsPow u a) (fpsMul (fpsPow u b) u) m k
    rw [← fpsMul_assoc]
    exact fpsMul_eq_of_eq_le (fun i _ j ↦ ih i j) (fun _ _ _ ↦ rfl) k

lemma fpsFinProd_eq_of_eq_le {R : Type*} [CommSemiring R] :
    ∀ {r : ℕ} {f₁ f₂ : Fin r → ℕ → ℕ → R} {m : ℕ},
      (∀ l i, i ≤ m → ∀ k, f₁ l i k = f₂ l i k) →
      ∀ i ≤ m, ∀ k, fpsFinProd f₁ i k = fpsFinProd f₂ i k
  | 0, _, _, _, _, _, _, _ => rfl
  | _ + 1, _, _, _, hf, _i, hi, k =>
    fpsMul_eq_of_eq_le (fun a ha b ↦ hf 0 a (ha.trans hi) b)
      (fun a ha b ↦ fpsFinProd_eq_of_eq_le (fun l c hc d ↦ hf l.succ c hc d) a (ha.trans hi) b) k

lemma fpsMultiPow_eq_of_eq_le {R : Type*} [CommSemiring R] {r : ℕ}
    {u₁ u₂ : Fin r → ℕ → ℕ → R} {m : ℕ}
    (hu : ∀ l i, i ≤ m → ∀ k, u₁ l i k = u₂ l i k) (α : Fin r → ℕ)
    (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    fpsMultiPow u₁ α i k = fpsMultiPow u₂ α i k :=
  fpsFinProd_eq_of_eq_le (fun l a ha b ↦ fpsPow_eq_of_eq_le (hu l) (α l) a ha b) i hi k

lemma fpsCompMulti_eq_of_eq_le {R : Type*} [CommSemiring R] {r : ℕ}
    (A : ℕ → (Fin r → ℕ) → R) {u₁ u₂ : Fin r → ℕ → ℕ → R} {m : ℕ}
    (hu : ∀ l i, i ≤ m → ∀ k, u₁ l i k = u₂ l i k) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    fpsCompMulti A u₁ i k = fpsCompMulti A u₂ i k := by
  unfold fpsCompMulti
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦
    Finset.sum_congr rfl fun α _ ↦ ?_
  rw [fpsMultiPow_eq_of_eq_le hu α i hi (k - p)]

lemma fpsMultiPow_eq_zero_of_lt {R : Type*} [CommSemiring R] :
    ∀ {r : ℕ} {u : Fin r → ℕ → ℕ → R}, (∀ l, u l 0 0 = 0) →
      ∀ (α : Fin r → ℕ) m k, m + k < ∑ l : Fin r, α l → fpsMultiPow u α m k = 0
  | 0, _, _, _, _, _, h => by simp at h
  | r + 1, u, hu0, α, m, k, h => by
    rw [Fin.sum_univ_succ] at h
    change fpsMul (fpsPow (u 0) (α 0)) (fpsMultiPow (fun l ↦ u l.succ) (fun l ↦ α l.succ)) m k = 0
    unfold fpsMul
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ ?_
    have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases h1 : i + j < α 0
    · rw [fpsPow_eq_zero_of_lt (hu0 0) (α 0) i j h1, zero_mul]
    · have h2 : (m - i) + (k - j) < ∑ l : Fin r, α l.succ := by omega
      rw [fpsMultiPow_eq_zero_of_lt (fun l ↦ hu0 l.succ) (fun l ↦ α l.succ) (m - i) (k - j) h2,
        mul_zero]

lemma fpsMultiPow_const {R : Type*} [CommSemiring R] :
    ∀ {r : ℕ} (V : ℕ → ℕ → R) (α : Fin r → ℕ) (m k : ℕ),
      fpsMultiPow (fun _ : Fin r ↦ V) α m k = fpsPow V (∑ l : Fin r, α l) m k
  | 0, _, _, _, _ => by simp [fpsMultiPow, fpsFinProd, fpsPow]
  | r + 1, V, α, m, k => by
    rw [Fin.sum_univ_succ, fpsPow_add]
    unfold fpsMultiPow fpsFinProd
    exact fpsMul_eq_of_eq_le (fun _ _ _ ↦ rfl)
      (fun i _ j ↦ fpsMultiPow_const V (fun l ↦ α l.succ) i j) k

/-- Formal solution predicate for an $r$-component normal quasilinear PDE system (§ I, Eq. ($1^a.$)):
$\partial_x u_i = \sum_j F_{i, j}(y, u) \partial_y u_j + G_i(y, u)$ with $u_i(0, y) = 0$. -/
def IsFormalCKSystemSolution {r : ℕ}
    (F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (G : Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (u : Fin r → ℕ → ℕ → ℂ) : Prop :=
  (∀ i k, u i 0 k = 0) ∧
  (∀ i m k, fpsDerivX (u i) m k =
    (∑ j : Fin r, fpsMul (fpsCompMulti (F i j) u) (fpsDerivY (u j)) m k) +
      fpsCompMulti (G i) u m k)

/-- Truncated recursive construction of the unique formal solution of the $r$-component system. -/
noncomputable def ckSysSolTrunc {r : ℕ}
    (F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (G : Fin r → ℕ → (Fin r → ℕ) → ℂ) : ℕ → Fin r → ℕ → ℕ → ℂ
  | 0, _, _, _ => 0
  | m + 1, i, a, k =>
    if a ≤ m then ckSysSolTrunc F G m i a k
    else if a = m + 1 then
      ((m + 1 : ℕ) : ℂ)⁻¹ *
        ((∑ j : Fin r,
          fpsMul (fpsCompMulti (F i j) (ckSysSolTrunc F G m))
            (fpsDerivY (ckSysSolTrunc F G m j)) m k) +
          fpsCompMulti (G i) (ckSysSolTrunc F G m) m k)
    else 0

/-- **Unique formal power-series solution (`ckSysSol`) of the $r$-component normal system (§ I,
Theorem A).** -/
noncomputable def ckSysSol {r : ℕ}
    (F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (G : Fin r → ℕ → (Fin r → ℕ) → ℂ) (i : Fin r) (m k : ℕ) : ℂ :=
  ckSysSolTrunc F G m i m k

lemma ckSysSolTrunc_succ {r : ℕ}
    (F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (G : Fin r → ℕ → (Fin r → ℕ) → ℂ) (m : ℕ) (i : Fin r) (a k : ℕ) :
    ckSysSolTrunc F G (m + 1) i a k =
      if a ≤ m then ckSysSolTrunc F G m i a k
      else if a = m + 1 then
        ((m + 1 : ℕ) : ℂ)⁻¹ *
          ((∑ j : Fin r,
            fpsMul (fpsCompMulti (F i j) (ckSysSolTrunc F G m))
              (fpsDerivY (ckSysSolTrunc F G m j)) m k) +
            fpsCompMulti (G i) (ckSysSolTrunc F G m) m k)
      else 0 := rfl

lemma ckSysSolTrunc_eq_of_le {r : ℕ}
    (F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (G : Fin r → ℕ → (Fin r → ℕ) → ℂ) {m₁ m₂ a : ℕ} (ha : a ≤ m₁) (hm : m₁ ≤ m₂)
    (i : Fin r) (k : ℕ) : ckSysSolTrunc F G m₂ i a k = ckSysSolTrunc F G m₁ i a k := by
  induction hm with
  | refl => rfl
  | @step m₂ hle ih =>
    have ham2 : a ≤ m₂ := ha.trans hle
    rw [ckSysSolTrunc_succ]
    simp only [ham2, ↓reduceIte]
    exact ih

/-- **Existence of the formal solution to the $r$-component system (§ I, Theorem A).** -/
theorem ckSysSol_isFormalSolution {r : ℕ}
    (F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (G : Fin r → ℕ → (Fin r → ℕ) → ℂ) :
    IsFormalCKSystemSolution F G (ckSysSol F G) := by
  refine ⟨fun _ _ ↦ rfl, fun i m k ↦ ?_⟩
  have hL : fpsDerivX (ckSysSol F G i) m k =
      (∑ j : Fin r,
        fpsMul (fpsCompMulti (F i j) (ckSysSolTrunc F G m))
          (fpsDerivY (ckSysSolTrunc F G m j)) m k) +
        fpsCompMulti (G i) (ckSysSolTrunc F G m) m k := by
    unfold fpsDerivX ckSysSol
    rw [ckSysSolTrunc_succ]
    simp only [show ¬ (m + 1 ≤ m) by omega, ↓reduceIte]
    have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    rw [mul_inv_cancel_left₀ hm1]
  rw [hL]
  have htrunc : ∀ l a, a ≤ m → ∀ j, ckSysSolTrunc F G m l a j = ckSysSol F G l a j :=
    fun l a ha j ↦ ckSysSolTrunc_eq_of_le F G le_rfl ha l j
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact fpsMul_eq_of_eq_le (fun a ha b ↦ fpsCompMulti_eq_of_eq_le (F i j) htrunc a ha b)
      (fun a ha b ↦ fpsDerivY_eq_of_eq_le (htrunc j) a ha b) k
  · exact fpsCompMulti_eq_of_eq_le (G i) htrunc m le_rfl k

/-- **Uniqueness of the formal solution to the $r$-component system (§ I, Theorem A).** -/
theorem ckSysSol_unique {r : ℕ}
    (F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (G : Fin r → ℕ → (Fin r → ℕ) → ℂ)
    (u : Fin r → ℕ → ℕ → ℂ) (hu : IsFormalCKSystemSolution F G u) :
    u = ckSysSol F G := by
  have hall : ∀ m (i : Fin r) k, u i m k = ckSysSol F G i m k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i k
      cases m with
      | zero => exact hu.1 i k
      | succ m =>
        have hle : ∀ l a, a ≤ m → ∀ b, u l a b = ckSysSol F G l a b :=
          fun l a ha b ↦ ih a (Nat.lt_succ_of_le ha) l b
        have hr := hu.2 i m k
        have hs := (ckSysSol_isFormalSolution F G).2 i m k
        have hr' : fpsDerivX (u i) m k = fpsDerivX (ckSysSol F G i) m k := by
          rw [hr, hs]
          refine congrArg₂ (· + ·) ?_ ?_
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            exact fpsMul_eq_of_eq_le (fun a ha b ↦ fpsCompMulti_eq_of_eq_le (F i j) hle a ha b)
              (fun a ha b ↦ fpsDerivY_eq_of_eq_le (hle j) a ha b) k
          · exact fpsCompMulti_eq_of_eq_le (G i) hle m le_rfl k
        unfold fpsDerivX at hr'
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        exact mul_left_cancel₀ hm1 hr'
  funext i m k
  exact hall m i k

/-- Geometric majorant coefficients in $(y, u_1, \ldots, u_r)$ from Part 1's `majorantCoeff`. -/
noncomputable def majorantMulti (r : ℕ) (M ρ : ℝ) (p : ℕ) (α : Fin r → ℕ) : ℝ :=
  majorantCoeff (r + 1) M ρ (Fin.cons p α)

lemma multinomial_fin_cons {r : ℕ} (p : ℕ) (α : Fin r → ℕ) :
    Nat.multinomial Finset.univ (Fin.cons p α) =
      Nat.choose (p + ∑ l : Fin r, α l) p * Nat.multinomial Finset.univ α := by
  have h1 := Nat.multinomial_spec (Finset.univ : Finset (Fin (r + 1))) (Fin.cons p α)
  rw [Fin.prod_univ_succ, Fin.sum_univ_succ] at h1
  simp only [Fin.cons_zero, Fin.cons_succ] at h1
  have h2 := Nat.multinomial_spec (Finset.univ : Finset (Fin r)) α
  have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p (∑ l : Fin r, α l))
  rw [Nat.add_sub_cancel_left] at h3
  have hpos : 0 < p.factorial * ∏ l : Fin r, (α l).factorial :=
    Nat.mul_pos (Nat.factorial_pos p) (Finset.prod_pos fun l _ ↦ Nat.factorial_pos (α l))
  apply Nat.eq_of_mul_eq_mul_left hpos
  calc p.factorial * (∏ l : Fin r, (α l).factorial) *
        Nat.multinomial Finset.univ (Fin.cons p α)
      = (p + ∑ l : Fin r, α l).factorial := h1
    _ = Nat.choose (p + ∑ l : Fin r, α l) p * p.factorial * (∑ l : Fin r, α l).factorial := h3.symm
    _ = Nat.choose (p + ∑ l : Fin r, α l) p * p.factorial *
          ((∏ l : Fin r, (α l).factorial) * Nat.multinomial Finset.univ α) := by rw [← h2]
    _ = p.factorial * (∏ l : Fin r, (α l).factorial) *
          (Nat.choose (p + ∑ l : Fin r, α l) p * Nat.multinomial Finset.univ α) := by ring

lemma majorantMulti_comp_const {r : ℕ} {M ρ : ℝ} (V : ℕ → ℕ → ℝ) (m k : ℕ) :
    fpsCompMulti (majorantMulti r M ρ) (fun _ : Fin r ↦ V) m k =
      fpsComp (majorantBiv M ρ) (fpsSmul (r : ℝ) V) m k := by
  unfold fpsCompMulti fpsComp
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
  have hsum_mult : ∑ α ∈ Finset.piAntidiag Finset.univ d,
      majorantMulti r M ρ p α * fpsMultiPow (fun _ : Fin r ↦ V) α m (k - p) =
      majorantBiv M ρ p d * ((r : ℝ) ^ d * fpsPow V d m (k - p)) := by
    have hpow_r : (r : ℝ) ^ d =
        ∑ α ∈ Finset.piAntidiag (Finset.univ : Finset (Fin r)) d,
          (Nat.multinomial Finset.univ α : ℝ) := by
      have h := Finset.sum_pow_eq_sum_piAntidiag (Finset.univ : Finset (Fin r))
        (fun _ : Fin r ↦ (1 : ℝ)) d
      simpa using h
    rw [hpow_r, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    have hαd : ∑ l : Fin r, α l = d := (Finset.mem_piAntidiag.mp hα).1
    rw [fpsMultiPow_const, hαd]
    unfold majorantMulti majorantCoeff majorantBiv
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [multinomial_fin_cons, hαd]
    push_cast
    ring
  rw [hsum_mult, fpsPow_smul]

lemma bivMajorizes_finProd_le :
    ∀ {r : ℕ} {f : Fin r → ℕ → ℕ → ℂ} {F : Fin r → ℕ → ℕ → ℝ} {m : ℕ},
      (∀ l i, i ≤ m → ∀ k, 0 ≤ F l i k ∧ ‖f l i k‖ ≤ F l i k) →
      ∀ i ≤ m, ∀ k, 0 ≤ fpsFinProd F i k ∧ ‖fpsFinProd f i k‖ ≤ fpsFinProd F i k
  | 0, _, _, _, _, i, _, k => by unfold fpsFinProd fpsOne; split_ifs <;> simp
  | _ + 1, _, _, _, hf, i, hi, k =>
    bivMajorizes_mul_le (fun a ha b ↦ hf 0 a (ha.trans hi) b)
      (fun a ha b ↦ bivMajorizes_finProd_le (fun l c hc d ↦ hf l.succ c hc d) a (ha.trans hi) b) k

lemma bivMajorizes_compMulti_le {r : ℕ} {A : ℕ → (Fin r → ℕ) → ℂ}
    {A_maj : ℕ → (Fin r → ℕ) → ℝ} {u : Fin r → ℕ → ℕ → ℂ} {U : Fin r → ℕ → ℕ → ℝ} {m : ℕ}
    (hA : ∀ p α, 0 ≤ A_maj p α ∧ ‖A p α‖ ≤ A_maj p α)
    (hu : ∀ l i, i ≤ m → ∀ k, 0 ≤ U l i k ∧ ‖u l i k‖ ≤ U l i k) (i : ℕ) (hi : i ≤ m) (k : ℕ) :
    0 ≤ fpsCompMulti A_maj U i k ∧ ‖fpsCompMulti A u i k‖ ≤ fpsCompMulti A_maj U i k := by
  unfold fpsCompMulti
  have hmp : ∀ α j, 0 ≤ fpsMultiPow U α i j ∧ ‖fpsMultiPow u α i j‖ ≤ fpsMultiPow U α i j :=
    fun α j ↦ bivMajorizes_finProd_le
      (fun l a ha b ↦ bivMajorizes_pow_le (hu l) (α l) a ha b) i hi j
  refine ⟨Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun α _ ↦
    mul_nonneg (hA p α).1 (hmp α (k - p)).1, ?_⟩
  calc ‖∑ p ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (i + k + 1),
          ∑ α ∈ Finset.piAntidiag Finset.univ d, A p α * fpsMultiPow u α i (k - p)‖
      ≤ ∑ p ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (i + k + 1),
          ∑ α ∈ Finset.piAntidiag Finset.univ d, ‖A p α * fpsMultiPow u α i (k - p)‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
    _ ≤ ∑ p ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (i + k + 1),
          ∑ α ∈ Finset.piAntidiag Finset.univ d, A_maj p α * fpsMultiPow U α i (k - p) := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun d _ ↦
          Finset.sum_le_sum fun α _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (hA p α).2 (hmp α (k - p)).2 (norm_nonneg _) (hA p α).1

/-- **Kovalevskaya's Symmetry Reduction & Majorization for $r$-Component Systems (§ I, pp. 8–9):**
If every $F_{i, j}$ and $G_i$ is majorized by `majorantMulti r M ρ`, then every component
`ckSysSol F G i` is coefficientwise majorized by the single scalar algebraic majorant
`majorantV M ρ r`. -/
theorem ckSysSol_majorized {r : ℕ} {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    {F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ} {G : Fin r → ℕ → (Fin r → ℕ) → ℂ}
    (hF : ∀ i j p α, ‖F i j p α‖ ≤ majorantMulti r M ρ p α)
    (hG : ∀ i p α, ‖G i p α‖ ≤ majorantMulti r M ρ p α) :
    ∀ (i : Fin r) (m k : ℕ), ‖ckSysSol F G i m k‖ ≤ majorantV M ρ r m k := by
  set V := majorantV M ρ r
  have hV0 : ∀ i j, 0 ≤ V i j := fun i j ↦ majorantV_nonneg hM.le hρ r i j
  have hV00 : V 0 0 = 0 := majorantV_zero_zero M ρ r
  have hMaj_nn : ∀ p α, 0 ≤ majorantMulti r M ρ p α := fun p α ↦
    (majorantCoeff_pos hM hρ (Fin.cons p α)).le
  -- First establish the scalar supersolution inequality for `r` components.
  have hcomp_le : ∀ i j, fpsCompMulti (majorantMulti r M ρ) (fun _ : Fin r ↦ V) i j ≤
      ∑ d ∈ Finset.range (i + j + 1), M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d i j := by
    intro i j
    rw [majorantMulti_comp_const]
    have hsmul00 : fpsSmul (r : ℝ) V 0 0 = 0 := by simp [fpsSmul, hV00]
    have hcomp_eq : fpsComp (majorantBiv M ρ) (fpsSmul (r : ℝ) V) i j =
        ∑ d ∈ Finset.range (i + j + 1),
          M / ρ ^ d * fpsPow (fpsAdd fpsY (fpsSmul (r : ℝ) V)) d i j := by
      unfold fpsComp majorantBiv
      simp_rw [fpsPow_add_y, Finset.mul_sum]
      trans ∑ p ∈ Finset.range (j + 1), ∑ q ∈ Finset.range (i + j - p + 1),
          M * (Nat.choose (p + q) p : ℝ) / ρ ^ (p + q) *
            fpsPow (fpsSmul (r : ℝ) V) q i (j - p)
      · refine Finset.sum_congr rfl fun p hp ↦ ?_
        have hpj : p ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
        refine (Finset.sum_subset (Finset.range_mono (by omega)) fun q hq hnot ↦ ?_).symm
        have hgt : i + (j - p) < q := by simp only [Finset.mem_range] at hq hnot; omega
        rw [fpsPow_eq_zero_of_lt hsmul00 q i (j - p) hgt, mul_zero]
      · rw [← Finset.sum_sigma (Finset.range (j + 1)) (fun p ↦ Finset.range (i + j - p + 1))
            (fun a ↦ M * (Nat.choose (a.1 + a.2) a.1 : ℝ) / ρ ^ (a.1 + a.2) *
              fpsPow (fpsSmul (r : ℝ) V) a.2 i (j - a.1))]
        have hR : ∑ d ∈ Finset.range (i + j + 1), ∑ p ∈ Finset.range (d + 1),
            M / ρ ^ d * ((Nat.choose d p : ℝ) *
              (if p ≤ j then fpsPow (fpsSmul (r : ℝ) V) (d - p) i (j - p) else 0)) =
            ∑ a ∈ ((Finset.range (i + j + 1)).sigma (fun d ↦ Finset.range (d + 1))).filter
              (fun a ↦ a.2 ≤ j),
              M / ρ ^ a.1 * ((Nat.choose a.1 a.2 : ℝ) *
                fpsPow (fpsSmul (r : ℝ) V) (a.1 - a.2) i (j - a.2)) := by
          rw [← Finset.sum_sigma (Finset.range (i + j + 1)) (fun d ↦ Finset.range (d + 1))
            (fun a ↦ M / ρ ^ a.1 * ((Nat.choose a.1 a.2 : ℝ) *
              (if a.2 ≤ j then fpsPow (fpsSmul (r : ℝ) V) (a.1 - a.2) i (j - a.2) else 0)))]
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
        rw [hR]
        refine Finset.sum_bij (fun a _ ↦ ⟨a.1 + a.2, a.1⟩) ?_ ?_ ?_ ?_
        · intro ⟨p, q⟩ ha
          simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at ha ⊢; omega
        · intro ⟨p₁, q₁⟩ _ ⟨p₂, q₂⟩ _ heq
          simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq ⊢; omega
        · intro ⟨d, p⟩ ha
          simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at ha
          refine ⟨⟨p, d - p⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_range]; omega
          · simp [Nat.add_sub_of_le (by omega : p ≤ d)]
        · intro ⟨p, q⟩ _; simp only [Nat.add_sub_cancel_left]; ring
    rw [hcomp_eq]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have hadd_le : ∀ a b, fpsAdd fpsY (fpsSmul (r : ℝ) V) a b ≤
        fpsSmul ((r : ℝ) + 1) V a b := by
      intro a b
      unfold fpsAdd fpsSmul
      have hy : fpsY a b ≤ V a b := majorantV_ge_y hM.le hρ r a b
      linarith
    have hpow_le : fpsPow (fpsAdd fpsY (fpsSmul (r : ℝ) V)) d i j ≤
        ((r : ℝ) + 1) ^ d * fpsPow V d i j := by
      rw [← fpsPow_smul]
      exact fpsPow_mono_le
        (fun a _ b ↦ add_nonneg (by unfold fpsY; split_ifs <;> norm_num)
          (mul_nonneg (Nat.cast_nonneg r) (hV0 a b)))
        (fun a _ b ↦ hadd_le a b) d i le_rfl j
    calc M / ρ ^ d * fpsPow (fpsAdd fpsY (fpsSmul (r : ℝ) V)) d i j
        ≤ M / ρ ^ d * (((r : ℝ) + 1) ^ d * fpsPow V d i j) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d i j := by rw [div_pow]; ring
  have hsuper : ∀ m k,
      (∑ _ : Fin r, fpsMul (fpsCompMulti (majorantMulti r M ρ) (fun _ : Fin r ↦ V))
          (fpsDerivY V) m k) +
        fpsCompMulti (majorantMulti r M ρ) (fun _ : Fin r ↦ V) m k ≤ fpsDerivX V m k := by
    intro m k
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [majorantV_pde_exact hM hρ r m k]
    have hsplit : fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d i j)
        (fun i j ↦ (r : ℝ) * fpsDerivY V i j + fpsOne i j) m k =
      (r : ℝ) * fpsMul
        (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
          M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d i j)
        (fpsDerivY V) m k +
      (∑ d ∈ Finset.range (m + k + 1), M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d m k) := by
      have h1 : fpsMul
          (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
            M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d i j)
          (fun i j ↦ (r : ℝ) * fpsDerivY V i j + fpsOne i j) m k =
        (r : ℝ) * fpsMul
          (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
            M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d i j)
          (fpsDerivY V) m k +
        fpsMul
          (fun i j ↦ ∑ d ∈ Finset.range (i + j + 1),
            M * (((r : ℝ) + 1) / ρ) ^ d * fpsPow V d i j)
          fpsOne m k := by
        unfold fpsMul
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
      rw [h1, fpsMul_fpsOne]
    rw [hsplit]
    refine add_le_add ?_ (hcomp_le m k)
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg r)
    refine fpsMul_mono_le ?_ (fun i _ j ↦ mul_nonneg (Nat.cast_nonneg _) (hV0 i (j + 1)))
      (fun i _ j ↦ hcomp_le i j) (fun _ _ _ ↦ le_rfl) k
    intro i _ j
    unfold fpsCompMulti
    exact Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun α _ ↦
      mul_nonneg (hMaj_nn p α) (by
        rw [fpsMultiPow_const]
        exact fpsPow_nonneg_le (fun a _ b ↦ hV0 a b) (∑ l : Fin r, α l) i le_rfl (j - p))
  -- Strong induction on `m`.
  intro i m
  induction m using Nat.strong_induction_on generalizing i with
  | _ m ih =>
    intro k
    cases m with
    | zero =>
      rw [(ckSysSol_isFormalSolution F G).1 i k, norm_zero]
      exact hV0 0 k
    | succ m =>
      have hle : ∀ l a, a ≤ m → ∀ b, 0 ≤ V a b ∧ ‖ckSysSol F G l a b‖ ≤ V a b :=
        fun l a ha b ↦ ⟨hV0 a b, ih a (Nat.lt_succ_of_le ha) l b⟩
      have hsol := (ckSysSol_isFormalSolution F G).2 i m k
      have hm1pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos m)
      have hderivY : ∀ j a, a ≤ m → ∀ b,
          0 ≤ fpsDerivY V a b ∧ ‖fpsDerivY (ckSysSol F G j) a b‖ ≤ fpsDerivY V a b := by
        intro j a ha b
        unfold fpsDerivY
        refine ⟨mul_nonneg (Nat.cast_nonneg _) (hV0 a (b + 1)), ?_⟩
        rw [norm_mul, Complex.norm_natCast]
        exact mul_le_mul_of_nonneg_left (hle j a ha (b + 1)).2 (Nat.cast_nonneg _)
      have hstep : ((m + 1 : ℕ) : ℝ) * ‖ckSysSol F G i (m + 1) k‖ ≤ fpsDerivX V m k := by
        calc ((m + 1 : ℕ) : ℝ) * ‖ckSysSol F G i (m + 1) k‖
            = ‖fpsDerivX (ckSysSol F G i) m k‖ := by
                unfold fpsDerivX; rw [norm_mul, Complex.norm_natCast]
          _ = ‖(∑ j : Fin r, fpsMul (fpsCompMulti (F i j) (ckSysSol F G))
                  (fpsDerivY (ckSysSol F G j)) m k) +
                fpsCompMulti (G i) (ckSysSol F G) m k‖ := by rw [hsol]
          _ ≤ (∑ j : Fin r, ‖fpsMul (fpsCompMulti (F i j) (ckSysSol F G))
                  (fpsDerivY (ckSysSol F G j)) m k‖) +
                ‖fpsCompMulti (G i) (ckSysSol F G) m k‖ :=
              (norm_add_le _ _).trans (add_le_add (norm_sum_le _ _) le_rfl)
          _ ≤ (∑ _ : Fin r, fpsMul (fpsCompMulti (majorantMulti r M ρ) (fun _ : Fin r ↦ V))
                  (fpsDerivY V) m k) +
                fpsCompMulti (majorantMulti r M ρ) (fun _ : Fin r ↦ V) m k := by
              refine add_le_add (Finset.sum_le_sum fun j _ ↦ ?_)
                (bivMajorizes_compMulti_le (fun p α ↦ ⟨hMaj_nn p α, hG i p α⟩) hle m le_rfl k).2
              exact (bivMajorizes_mul_le
                (fun a ha b ↦ bivMajorizes_compMulti_le
                  (fun p α ↦ ⟨hMaj_nn p α, hF i j p α⟩) hle a ha b)
                (hderivY j) k).2
          _ ≤ fpsDerivX V m k := hsuper m k
      unfold fpsDerivX at hstep
      exact le_of_mul_le_mul_left hstep hm1pos

/-- Evaluation of a multivariate series $A(y, v_1, \ldots, v_r) = \sum_{p, \alpha} A_{p, \alpha}
y^p \prod_l v_l^{\alpha_l}$. -/
noncomputable def multiEval {r : ℕ} (A : ℕ → (Fin r → ℕ) → ℂ) (y : ℂ) (v : Fin r → ℂ) : ℂ :=
  ∑' p : ℕ × (Fin r → ℕ), A p.1 p.2 * y ^ p.1 * ∏ l : Fin r, v l ^ p.2 l

/-- Absolute summability of $A(y, v_1, \ldots, v_r)$ at radii `(s_y, s_v)`. -/
def MultiAbsSummable {r : ℕ} (A : ℕ → (Fin r → ℕ) → ℂ) (s_y : ℝ) (s_v : Fin r → ℝ) : Prop :=
  Summable (fun p : ℕ × (Fin r → ℕ) ↦ ‖A p.1 p.2‖ * s_y ^ p.1 * ∏ l : Fin r, s_v l ^ p.2 l)

lemma fpsFinProd_bivEval :
    ∀ {r : ℕ} {f : Fin r → ℕ → ℕ → ℂ} {x y : ℂ},
      (∀ l, BivAbsSummable (f l) ‖x‖ ‖y‖) →
      BivAbsSummable (fpsFinProd f) ‖x‖ ‖y‖ ∧
      bivAbsSum (fpsFinProd f) ‖x‖ ‖y‖ ≤ ∏ l : Fin r, bivAbsSum (f l) ‖x‖ ‖y‖ ∧
      bivEval (fpsFinProd f) x y = ∏ l : Fin r, bivEval (f l) x y
  | 0, _, x, y, _ => by
    have h0 := fpsPow_bivEval (u := fun _ _ ↦ (0 : ℂ)) (x := x) (y := y)
      (by simp [BivAbsSummable]) 0
    simpa [fpsFinProd, fpsPow] using h0
  | _ + 1, f, x, y, hf => by
    obtain ⟨habs_t, hle_t, heval_t⟩ := fpsFinProd_bivEval (fun l ↦ hf l.succ)
    obtain ⟨habs_m, hle_m, heval_m⟩ := fpsMul_bivEval (hf 0) habs_t
    refine ⟨habs_m, ?_, ?_⟩
    · rw [Fin.prod_univ_succ]
      exact hle_m.trans (mul_le_mul_of_nonneg_left hle_t
        (bivAbsSum_nonneg _ (norm_nonneg x) (norm_nonneg y)))
    · rw [Fin.prod_univ_succ]
      exact heval_m.trans (congrArg (bivEval (f 0) x y * ·) heval_t)

lemma fpsMultiPow_bivEval {r : ℕ} {u : Fin r → ℕ → ℕ → ℂ} {x y : ℂ}
    (hu : ∀ l, BivAbsSummable (u l) ‖x‖ ‖y‖) (α : Fin r → ℕ) :
    BivAbsSummable (fpsMultiPow u α) ‖x‖ ‖y‖ ∧
    bivAbsSum (fpsMultiPow u α) ‖x‖ ‖y‖ ≤ ∏ l : Fin r, (bivAbsSum (u l) ‖x‖ ‖y‖) ^ α l ∧
    bivEval (fpsMultiPow u α) x y = ∏ l : Fin r, (bivEval (u l) x y) ^ α l := by
  obtain ⟨habs, hle, heval⟩ := fpsFinProd_bivEval (fun l ↦ (fpsPow_bivEval (hu l) (α l)).1)
  refine ⟨habs, ?_, ?_⟩
  · refine hle.trans ?_
    gcongr with l _
    · intro l _
      exact bivAbsSum_nonneg _ (norm_nonneg x) (norm_nonneg y)
    · exact (fpsPow_bivEval (hu l) (α l)).2.1
  · exact heval.trans (Finset.prod_congr rfl fun l _ ↦ (fpsPow_bivEval (hu l) (α l)).2.2)

lemma fpsCompMulti_bivEval {r : ℕ} {A : ℕ → (Fin r → ℕ) → ℂ} {u : Fin r → ℕ → ℕ → ℂ} {x y : ℂ}
    (hu0 : ∀ l, u l 0 0 = 0) (hu : ∀ l, BivAbsSummable (u l) ‖x‖ ‖y‖)
    (hA : MultiAbsSummable A ‖y‖ (fun l ↦ bivAbsSum (u l) ‖x‖ ‖y‖)) :
    BivAbsSummable (fpsCompMulti A u) ‖x‖ ‖y‖ ∧
    bivEval (fpsCompMulti A u) x y = multiEval A y (fun l ↦ bivEval (u l) x y) := by
  let f : (ℕ × (Fin r → ℕ)) × (ℕ × ℕ) → ℂ := fun a ↦
    A a.1.1 a.1.2 * fpsMultiPow u a.1.2 a.2.1 a.2.2 * x ^ a.2.1 * y ^ (a.1.1 + a.2.2)
  have hfnorm : Summable (fun a : (ℕ × (Fin r → ℕ)) × (ℕ × ℕ) ↦ ‖f a‖) := by
    rw [summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun pα ↦ ?_, ?_⟩
    · refine ((fpsMultiPow_bivEval hu pα.2).1.mul_left
        (‖A pα.1 pα.2‖ * ‖y‖ ^ pα.1)).congr fun mn ↦ ?_
      simp only [f, norm_mul, norm_pow, pow_add]; ring
    · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _)
        (fun pα ↦ ?_) hA
      have heq : ∑' mn : ℕ × ℕ, ‖f (pα, mn)‖ =
          ‖A pα.1 pα.2‖ * ‖y‖ ^ pα.1 * bivAbsSum (fpsMultiPow u pα.2) ‖x‖ ‖y‖ := by
        unfold bivAbsSum
        rw [← tsum_mul_left]
        refine tsum_congr fun mn ↦ by simp only [f, norm_mul, norm_pow, pow_add]; ring
      rw [heq]
      exact mul_le_mul_of_nonneg_left (fpsMultiPow_bivEval hu pα.2).2.1 (by positivity)
  have hf : Summable f := hfnorm.of_norm
  have htot : ∑' a : (ℕ × (Fin r → ℕ)) × (ℕ × ℕ), f a =
      multiEval A y (fun l ↦ bivEval (u l) x y) := by
    rw [hf.tsum_prod]
    unfold multiEval
    refine tsum_congr fun pα ↦ ?_
    have hinner : ∑' mn : ℕ × ℕ, f (pα, mn) =
        A pα.1 pα.2 * y ^ pα.1 * bivEval (fpsMultiPow u pα.2) x y := by
      unfold bivEval
      rw [← tsum_mul_left]
      refine tsum_congr fun mn ↦ by simp only [f, pow_add]; ring
    rw [hinner, (fpsMultiPow_bivEval hu pα.2).2.2]
  let π : (ℕ × (Fin r → ℕ)) × (ℕ × ℕ) → ℕ × ℕ := fun a ↦ (a.2.1, a.1.1 + a.2.2)
  have hdisj : ∀ n : ℕ, Set.PairwiseDisjoint (Finset.range n : Set ℕ)
      (fun d ↦ Finset.piAntidiag (Finset.univ : Finset (Fin r)) d) := by
    intro n d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro α h1 h2
    exact hne ((Finset.mem_piAntidiag.mp h1).1.symm.trans (Finset.mem_piAntidiag.mp h2).1)
  have hfib_supp : ∀ mn : ℕ × ℕ,
      let T : Finset (Fin r → ℕ) :=
        (Finset.range (mn.1 + mn.2 + 1)).biUnion (fun d ↦ Finset.piAntidiag Finset.univ d)
      let S : Finset ((ℕ × (Fin r → ℕ)) × (ℕ × ℕ)) :=
        (Finset.range (mn.2 + 1) ×ˢ T).image (fun pα ↦ ((pα.1, pα.2), (mn.1, mn.2 - pα.1)))
      (∀ a ∈ S, π a = mn) ∧ (∀ a, π a = mn → a ∉ S → f a = 0) := by
    intro mn T S
    refine ⟨?_, ?_⟩
    · intro a ha
      simp only [S, Finset.mem_image, Finset.mem_product, Finset.mem_range] at ha
      rcases ha with ⟨⟨p, α⟩, ⟨hp, _⟩, rfl⟩
      simp only [π]
      exact Prod.ext rfl (by omega)
    · intro ⟨⟨p, α⟩, ⟨m', k'⟩⟩ hpi hnot
      have hm' : m' = mn.1 := congrArg Prod.fst hpi
      have hk' : p + k' = mn.2 := congrArg Prod.snd hpi
      have hp : p ≤ mn.2 := by omega
      have hk'eq : k' = mn.2 - p := by omega
      have hsum_gt : mn.1 + mn.2 < ∑ l : Fin r, α l := by
        by_contra hle
        push Not at hle
        apply hnot
        simp only [S, T, Finset.mem_image, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion]
        exact ⟨(p, α), ⟨by omega, ∑ l : Fin r, α l, by omega,
          Finset.mem_piAntidiag.mpr ⟨rfl, fun _ _ ↦ Finset.mem_univ _⟩⟩, by simp [hm', hk'eq]⟩
      have hzero := fpsMultiPow_eq_zero_of_lt hu0 α m' k' (by omega)
      simp [f, hzero]
  have hfib_norm := (hfnorm.hasSum).tsum_fiberwise π
  have habs : BivAbsSummable (fpsCompMulti A u) ‖x‖ ‖y‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun mn ↦ ?_) hfib_norm.summable
    let T : Finset (Fin r → ℕ) :=
      (Finset.range (mn.1 + mn.2 + 1)).biUnion (fun d ↦ Finset.piAntidiag Finset.univ d)
    let S : Finset ((ℕ × (Fin r → ℕ)) × (ℕ × ℕ)) :=
      (Finset.range (mn.2 + 1) ×ˢ T).image (fun pα ↦ ((pα.1, pα.2), (mn.1, mn.2 - pα.1)))
    have hts : ∑' b : π ⁻¹' {mn}, ‖f b‖ = ∑ a ∈ S, ‖f a‖ := by
      rw [tsum_subtype (π ⁻¹' {mn}) (fun a ↦ ‖f a‖)]
      rw [tsum_eq_sum (s := S) (fun a ha ↦ ?_)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
          ((hfib_supp mn).1 a ha)))]
      · by_cases hpi : a ∈ π ⁻¹' {mn}
        · rw [Set.indicator_of_mem hpi,
            (hfib_supp mn).2 a (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hpi)) ha, norm_zero]
        · rw [Set.indicator_of_notMem hpi]
    rw [hts, Finset.sum_image (by
      intro ⟨p₁, α₁⟩ _ ⟨p₂, α₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1.1 heq.1.2), Finset.sum_product]
    unfold fpsCompMulti
    calc ‖∑ p ∈ Finset.range (mn.2 + 1), ∑ d ∈ Finset.range (mn.1 + mn.2 + 1),
            ∑ α ∈ Finset.piAntidiag Finset.univ d,
              A p α * fpsMultiPow u α mn.1 (mn.2 - p)‖ * ‖x‖ ^ mn.1 * ‖y‖ ^ mn.2
        ≤ (∑ p ∈ Finset.range (mn.2 + 1), ∑ d ∈ Finset.range (mn.1 + mn.2 + 1),
            ∑ α ∈ Finset.piAntidiag Finset.univ d,
              ‖A p α * fpsMultiPow u α mn.1 (mn.2 - p)‖) * ‖x‖ ^ mn.1 * ‖y‖ ^ mn.2 := by
          gcongr
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _))
      _ = ∑ p ∈ Finset.range (mn.2 + 1), ∑ α ∈ T, ‖f ((p, α), (mn.1, mn.2 - p))‖ := by
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpm : p ≤ mn.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
          rw [Finset.sum_mul, Finset.sum_mul]
          dsimp only [T]
          rw [Finset.sum_biUnion (hdisj _)]
          refine Finset.sum_congr rfl fun d _ ↦ ?_
          rw [Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [f, norm_mul, norm_pow, Nat.add_sub_of_le hpm]
  have hfib_val := (htot ▸ hf.hasSum).tsum_fiberwise π
  have hval : HasSum (fun mn : ℕ × ℕ ↦ fpsCompMulti A u mn.1 mn.2 * x ^ mn.1 * y ^ mn.2)
      (multiEval A y (fun l ↦ bivEval (u l) x y)) := by
    refine hfib_val.congr_fun fun mn ↦ ?_
    let T : Finset (Fin r → ℕ) :=
      (Finset.range (mn.1 + mn.2 + 1)).biUnion (fun d ↦ Finset.piAntidiag Finset.univ d)
    let S : Finset ((ℕ × (Fin r → ℕ)) × (ℕ × ℕ)) :=
      (Finset.range (mn.2 + 1) ×ˢ T).image (fun pα ↦ ((pα.1, pα.2), (mn.1, mn.2 - pα.1)))
    have hts : ∑' b : π ⁻¹' {mn}, f b = ∑ a ∈ S, f a := by
      rw [tsum_subtype (π ⁻¹' {mn}) f]
      rw [tsum_eq_sum (s := S) (fun a ha ↦ ?_)]
      · refine Finset.sum_congr rfl fun a ha ↦ ?_
        rw [Set.indicator_of_mem (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr
          ((hfib_supp mn).1 a ha)))]
      · by_cases hpi : a ∈ π ⁻¹' {mn}
        · rw [Set.indicator_of_mem hpi,
            (hfib_supp mn).2 a (Set.mem_singleton_iff.mp (Set.mem_preimage.mp hpi)) ha]
        · rw [Set.indicator_of_notMem hpi]
    rw [hts, Finset.sum_image (by
      intro ⟨p₁, α₁⟩ _ ⟨p₂, α₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.1.1 heq.1.2), Finset.sum_product]
    unfold fpsCompMulti
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hpm : p ≤ mn.2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [Finset.sum_mul, Finset.sum_mul]
    dsimp only [T]
    rw [Finset.sum_biUnion (hdisj _)]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [f, Nat.add_sub_of_le hpm]
  exact ⟨habs, hval.tsum_eq⟩

lemma multi_exists_majorant {r : ℕ} {A : ℕ → (Fin r → ℕ) → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hconv : Summable (fun p : ℕ × (Fin r → ℕ) ↦
      A p.1 p.2 * (ρ : ℂ) ^ (p.1 + ∑ l : Fin r, p.2 l))) :
    ∃ M > 0, ∀ p α, ‖A p α‖ ≤ majorantMulti r M ρ p α := by
  let e : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) :=
    { toFun := fun β ↦ (β 0, fun l ↦ β l.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun β ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨p, α⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
  let c : (Fin (r + 1) → ℕ) → ℂ := fun β ↦ A (β 0) (fun l ↦ β l.succ)
  have hconv' : Summable (fun β : Fin (r + 1) → ℕ ↦ c β * (ρ : ℂ) ^ (∑ i : Fin (r + 1), β i)) := by
    refine (e.summable_iff.mpr hconv).congr fun β ↦ ?_
    dsimp [c, e]
    rw [Fin.sum_univ_succ]
  obtain ⟨M, hM, hcoeff, -⟩ := cauchy_kovalevskaya_majorant c hρ hconv'
  refine ⟨M, hM, fun p α ↦ ?_⟩
  have h := (hcoeff (Fin.cons p α)).2.le
  simpa [c, majorantMulti] using h

lemma multiAbsSummable_of_majorantMulti {r : ℕ} {A : ℕ → (Fin r → ℕ) → ℂ} {M ρ s_y : ℝ}
    {s_v : Fin r → ℝ} (hM : 0 < M) (hρ : 0 < ρ) (hsy : 0 ≤ s_y) (hsv : ∀ l, 0 ≤ s_v l)
    (hsum : s_y + ∑ l : Fin r, s_v l < ρ)
    (hA : ∀ p α, ‖A p α‖ ≤ majorantMulti r M ρ p α) :
    MultiAbsSummable A s_y s_v := by
  let e : (Fin (r + 1) → ℕ) ≃ ℕ × (Fin r → ℕ) :=
    { toFun := fun β ↦ (β 0, fun l ↦ β l.succ)
      invFun := fun p ↦ Fin.cons p.1 p.2
      left_inv := fun β ↦ by ext i; refine Fin.cases rfl (fun _ ↦ rfl) i
      right_inv := fun ⟨p, α⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
  let sv : Fin (r + 1) → ℝ := Fin.cons s_y s_v
  have hsv_nn : ∀ i : Fin (r + 1), 0 ≤ sv i := fun i ↦ Fin.cases hsy hsv i
  have hsum_sv : ∑ i : Fin (r + 1), sv i < ρ := by
    rw [Fin.sum_univ_succ]; simpa [sv] using hsum
  have hratio : (∑ i : Fin (r + 1), sv i) / ρ < 1 := (div_lt_one hρ).mpr hsum_sv
  have hgeom : HasSum (fun k : ℕ ↦ M * ((∑ i : Fin (r + 1), sv i) / ρ) ^ k)
      (M / (1 - (∑ i : Fin (r + 1), sv i) / ρ)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one
      (div_nonneg (Finset.sum_nonneg fun i _ ↦ hsv_nn i) hρ.le) hratio).mul_left M
  have hhom : Summable (fun k : ℕ ↦ ∑ β ∈ Finset.piAntidiag Finset.univ k,
      majorantCoeff (r + 1) M ρ β * ∏ i : Fin (r + 1), sv i ^ β i) := by
    refine hgeom.summable.congr fun k ↦ ?_
    rw [← majorant_homogeneous_expansion_real, div_pow]; ring
  have hmaj_sum := (summable_multiindex_of_homogeneous
    (fun β ↦ mul_nonneg (majorantCoeff_pos hM hρ β).le
      (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hsv_nn i) _)) hhom).1
  have hdom : ∀ β : Fin (r + 1) → ℕ,
      ‖A (β 0) (fun l ↦ β l.succ)‖ * s_y ^ β 0 * ∏ l : Fin r, s_v l ^ β l.succ ≤
      majorantCoeff (r + 1) M ρ β * ∏ i : Fin (r + 1), sv i ^ β i := by
    intro β
    have hprod : s_y ^ β 0 * ∏ l : Fin r, s_v l ^ β l.succ = ∏ i : Fin (r + 1), sv i ^ β i := by
      rw [Fin.prod_univ_succ]; rfl
    rw [mul_assoc, hprod]
    refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ ↦ pow_nonneg (hsv_nn i) _)
    have hcons : Fin.cons (β 0) (fun l : Fin r ↦ β l.succ) = β := by
      ext i; exact Fin.cases rfl (fun _ ↦ rfl) i
    simpa [majorantMulti, hcons] using hA (β 0) (fun l ↦ β l.succ)
  have hsub : Summable (fun β : Fin (r + 1) → ℕ ↦
      ‖A (β 0) (fun l ↦ β l.succ)‖ * s_y ^ β 0 * ∏ l : Fin r, s_v l ^ β l.succ) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg hsy _))
      (Finset.prod_nonneg fun l _ ↦ pow_nonneg (hsv l) _)) hdom hmaj_sum
  exact e.summable_iff.mp hsub

/-- **Cauchy–Kovalevskaya Analytic Convergence and Existence Theorem for $r$-Component Systems
(§ I, Theorems A & B, Eqs. (1.), ($1^a.$)):**
Given an $r$-component first-order quasilinear system with analytic coefficients $F_{i, j}, G_i$
converging at $(\rho, \rho, \ldots, \rho)$ ($\rho > 0$), there exist $\delta_x > 0, \delta_y > 0$
such that every component `ckSysSol F G i` is absolutely summable on
$\{\|x\| < \delta_x, \|y\| < \delta_y\}$, vanishes at $x = 0$, and its sum
$U_i(x, y) := \mathrm{bivEval}(\mathrm{ckSysSol}\,F\,G\,i, x, y)$ is a genuine complex-analytic
solution of
$$\frac{\partial U_i}{\partial x}(x, y)
  = \sum_{j=1}^r F_{i, j}(y, U_1(x, y), \ldots, U_r(x, y)) \frac{\partial U_j}{\partial y}(x, y)
    + G_i(y, U_1(x, y), \ldots, U_r(x, y)).$$ -/
theorem cauchy_kovalevskaya_system_analytic_solution {r : ℕ}
    {F : Fin r → Fin r → ℕ → (Fin r → ℕ) → ℂ} {G : Fin r → ℕ → (Fin r → ℕ) → ℂ} {ρ : ℝ}
    (hρ : 0 < ρ)
    (hF : ∀ i j, Summable (fun p : ℕ × (Fin r → ℕ) ↦
      F i j p.1 p.2 * (ρ : ℂ) ^ (p.1 + ∑ l : Fin r, p.2 l)))
    (hG : ∀ i, Summable (fun p : ℕ × (Fin r → ℕ) ↦
      G i p.1 p.2 * (ρ : ℂ) ^ (p.1 + ∑ l : Fin r, p.2 l))) :
    ∃ δ_x > 0, ∃ δ_y > 0,
      (∀ i : Fin r, BivAbsSummable (ckSysSol F G i) δ_x δ_y) ∧
      (∀ (i : Fin r) (y : ℂ), bivEval (ckSysSol F G i) 0 y = 0) ∧
      (∀ (i : Fin r) (x y : ℂ), ‖x‖ < δ_x → ‖y‖ < δ_y →
        HasDerivAt (fun s ↦ bivEval (ckSysSol F G i) x s)
          (bivEval (fpsDerivY (ckSysSol F G i)) x y) y ∧
        HasDerivAt (fun t ↦ bivEval (ckSysSol F G i) t y)
          ((∑ j : Fin r,
              multiEval (F i j) y (fun l ↦ bivEval (ckSysSol F G l) x y) *
                deriv (fun s ↦ bivEval (ckSysSol F G j) x s) y) +
            multiEval (G i) y (fun l ↦ bivEval (ckSysSol F G l) x y)) x) := by
  -- Extract a single uniform majorant constant `M > 0` across all `i, j : Fin r`.
  have hMF : ∀ i j : Fin r, ∃ M > 0, ∀ p α, ‖F i j p α‖ ≤ majorantMulti r M ρ p α :=
    fun i j ↦ multi_exists_majorant hρ (hF i j)
  have hMG : ∀ i : Fin r, ∃ M > 0, ∀ p α, ‖G i p α‖ ≤ majorantMulti r M ρ p α :=
    fun i ↦ multi_exists_majorant hρ (hG i)
  choose MF hMF_pos hMF_le using hMF
  choose MG hMG_pos hMG_le using hMG
  let M : ℝ := 1 + (∑ i : Fin r, ∑ j : Fin r, MF i j) + (∑ i : Fin r, MG i)
  have hM : 0 < M := by
    have h1 : 0 ≤ ∑ i : Fin r, ∑ j : Fin r, MF i j :=
      Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ (hMF_pos i j).le
    have h2 : 0 ≤ ∑ i : Fin r, MG i := Finset.sum_nonneg fun i _ ↦ (hMG_pos i).le
    linarith
  have hFM : ∀ i j p α, ‖F i j p α‖ ≤ majorantMulti r M ρ p α := by
    intro i j p α
    have hle : MF i j ≤ M := by
      have h1 : MF i j ≤ ∑ i' : Fin r, ∑ j' : Fin r, MF i' j' :=
        (Finset.single_le_sum (f := fun j' ↦ MF i j')
          (fun j' _ ↦ (hMF_pos i j').le) (Finset.mem_univ j)).trans
          (Finset.single_le_sum (f := fun i' ↦ ∑ j' : Fin r, MF i' j')
            (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ (hMF_pos i' j').le) (Finset.mem_univ i))
      have h2 : 0 ≤ ∑ i' : Fin r, MG i' := Finset.sum_nonneg fun i' _ ↦ (hMG_pos i').le
      dsimp only [M]; linarith
    refine (hMF_le i j p α).trans ?_
    unfold majorantMulti majorantCoeff
    gcongr
  have hGM : ∀ i p α, ‖G i p α‖ ≤ majorantMulti r M ρ p α := by
    intro i p α
    have hle : MG i ≤ M := by
      have h1 : 0 ≤ ∑ i' : Fin r, ∑ j' : Fin r, MF i' j' :=
        Finset.sum_nonneg fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ (hMF_pos i' j').le
      have h2 : MG i ≤ ∑ i' : Fin r, MG i' :=
        Finset.single_le_sum (f := fun i' ↦ MG i') (fun i' _ ↦ (hMG_pos i').le) (Finset.mem_univ i)
      dsimp only [M]; linarith
    refine (hMG_le i p α).trans ?_
    unfold majorantMulti majorantCoeff
    gcongr
  have hmaj := ckSysSol_majorized hM hρ hFM hGM
  let c : ℝ := ((r : ℝ) + 1) * M
  let A : ℝ := ((r : ℝ) + 1) ^ 2 / ρ
  have hc : 0 < c := by positivity
  have hA : 0 < A := by positivity
  let δ_x : ℝ := 1 / (8 * A * c)
  let δ_y : ℝ := 1 / (8 * A)
  have hδx : 0 < δ_x := by positivity
  have hδy : 0 < δ_y := by positivity
  have hrad_eq : 2 * A * (c * δ_x + δ_y) = 1 / 2 := by
    dsimp only [δ_x, δ_y]; field_simp [hA.ne', hc.ne']; ring
  have hrad : 2 * (((r : ℝ) + 1) ^ 2 / ρ) * ((((r : ℝ) + 1) * M) * δ_x + δ_y) < 1 := by
    change 2 * A * (c * δ_x + δ_y) < 1; linarith
  obtain ⟨hVsum, hVle⟩ := majorantV_summable hM hρ hδx.le hδy.le r hrad
  have habs_δ : ∀ i : Fin r, BivAbsSummable (ckSysSol F G i) δ_x δ_y := fun i ↦
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun p ↦ by gcongr; exact hmaj i p.1 p.2) hVsum
  have hUbound_δ : ∀ i : Fin r, bivAbsSum (ckSysSol F G i) δ_x δ_y ≤ 1 / (2 * A) := by
    intro i
    have h1 : bivAbsSum (ckSysSol F G i) δ_x δ_y ≤
        ∑' p : ℕ × ℕ, majorantV M ρ r p.1 p.2 * δ_x ^ p.1 * δ_y ^ p.2 :=
      (habs_δ i).tsum_le_tsum (fun p ↦ by gcongr; exact hmaj i p.1 p.2) hVsum
    have h2 : (c * δ_x + δ_y) / (1 - 2 * A * (c * δ_x + δ_y)) = 1 / (2 * A) := by
      rw [hrad_eq]; dsimp only [δ_x, δ_y]; field_simp [hA.ne', hc.ne']; ring
    exact h1.trans (hVle.trans h2.le)
  have hinit : ∀ (i : Fin r) (y : ℂ), bivEval (ckSysSol F G i) 0 y = 0 := by
    intro i y
    unfold bivEval
    have hzero : (fun p : ℕ × ℕ ↦ ckSysSol F G i p.1 p.2 * (0 : ℂ) ^ p.1 * y ^ p.2) =
        fun _ ↦ 0 := by
      ext ⟨m, k⟩
      cases m with
      | zero => simp [(ckSysSol_isFormalSolution F G).1 i k]
      | succ m => simp [zero_pow (Nat.succ_ne_zero m)]
    rw [hzero, tsum_zero]
  refine ⟨δ_x, hδx, δ_y, hδy, habs_δ, hinit, fun i x y hx hy ↦ ?_⟩
  have habs_xy : ∀ l : Fin r, BivAbsSummable (ckSysSol F G l) ‖x‖ ‖y‖ := fun l ↦
    bivAbsSummable_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le (habs_δ l)
  have hsum_lt : ‖y‖ + ∑ l : Fin r, bivAbsSum (ckSysSol F G l) ‖x‖ ‖y‖ < ρ := by
    have h1 : ∑ l : Fin r, bivAbsSum (ckSysSol F G l) ‖x‖ ‖y‖ ≤ (r : ℝ) * (1 / (2 * A)) := by
      calc ∑ l : Fin r, bivAbsSum (ckSysSol F G l) ‖x‖ ‖y‖
          ≤ ∑ _ : Fin r, (1 / (2 * A)) :=
            Finset.sum_le_sum fun l _ ↦
              (bivAbsSum_mono (norm_nonneg x) (norm_nonneg y) hx.le hy.le (habs_δ l)).trans
                (hUbound_δ l)
        _ = (r : ℝ) * (1 / (2 * A)) := by simp
    have h2 : δ_y + (r : ℝ) * (1 / (2 * A)) < ρ := by
      have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
      have heq : δ_y + (r : ℝ) * (1 / (2 * A)) =
          (4 * (r : ℝ) + 1) * ρ / (8 * ((r : ℝ) + 1) ^ 2) := by
        dsimp only [δ_y, A]; field_simp [hρ.ne', hr1.ne']; ring
      rw [heq, div_lt_iff₀ (by positivity)]
      nlinarith [sq_nonneg (r : ℝ)]
    linarith
  obtain ⟨-, hderX⟩ := bivEval_hasDerivAt_x hδx hδy (habs_δ i) hx hy
  obtain ⟨-, hderY⟩ := bivEval_hasDerivAt_y hδx hδy (habs_δ i) hx hy
  have hu00 : ∀ l : Fin r, ckSysSol F G l 0 0 = 0 := fun l ↦
    (ckSysSol_isFormalSolution F G).1 l 0
  have hF_eval : ∀ j : Fin r,
      BivAbsSummable (fpsCompMulti (F i j) (ckSysSol F G)) ‖x‖ ‖y‖ ∧
      bivEval (fpsCompMulti (F i j) (ckSysSol F G)) x y =
        multiEval (F i j) y (fun l ↦ bivEval (ckSysSol F G l) x y) := fun j ↦
    fpsCompMulti_bivEval hu00 habs_xy (multiAbsSummable_of_majorantMulti hM hρ (norm_nonneg y)
      (fun l ↦ bivAbsSum_nonneg _ (norm_nonneg x) (norm_nonneg y)) hsum_lt (hFM i j))
  obtain ⟨hG_abs, hG_eval⟩ := fpsCompMulti_bivEval hu00 habs_xy
    (multiAbsSummable_of_majorantMulti hM hρ (norm_nonneg y)
      (fun l ↦ bivAbsSum_nonneg _ (norm_nonneg x) (norm_nonneg y)) hsum_lt (hGM i))
  have hterm : ∀ j : Fin r,
      BivAbsSummable (fpsMul (fpsCompMulti (F i j) (ckSysSol F G))
        (fpsDerivY (ckSysSol F G j))) ‖x‖ ‖y‖ ∧
      bivEval (fpsMul (fpsCompMulti (F i j) (ckSysSol F G))
        (fpsDerivY (ckSysSol F G j))) x y =
        multiEval (F i j) y (fun l ↦ bivEval (ckSysSol F G l) x y) *
          deriv (fun s ↦ bivEval (ckSysSol F G j) x s) y := by
    intro j
    obtain ⟨hderY_j_abs, hderY_j⟩ := bivEval_hasDerivAt_y hδx hδy (habs_δ j) hx hy
    obtain ⟨hmul_abs, -, hmul_eval⟩ := fpsMul_bivEval (hF_eval j).1 hderY_j_abs
    exact ⟨hmul_abs, by rw [hmul_eval, (hF_eval j).2, hderY_j.deriv]⟩
  have hsum_term :
      BivAbsSummable (fun m k ↦ ∑ j : Fin r,
        fpsMul (fpsCompMulti (F i j) (ckSysSol F G)) (fpsDerivY (ckSysSol F G j)) m k) ‖x‖ ‖y‖ ∧
      bivEval (fun m k ↦ ∑ j : Fin r,
        fpsMul (fpsCompMulti (F i j) (ckSysSol F G)) (fpsDerivY (ckSysSol F G j)) m k) x y =
        ∑ j : Fin r, multiEval (F i j) y (fun l ↦ bivEval (ckSysSol F G l) x y) *
          deriv (fun s ↦ bivEval (ckSysSol F G j) x s) y := by
    refine ⟨?_, ?_⟩
    · refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun p ↦ ?_)
        (summable_sum (s := Finset.univ) fun j _ ↦ (hterm j).1)
      have h1 : ‖∑ j : Fin r, fpsMul (fpsCompMulti (F i j) (ckSysSol F G))
          (fpsDerivY (ckSysSol F G j)) p.1 p.2‖ * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 ≤
          (∑ j : Fin r, ‖fpsMul (fpsCompMulti (F i j) (ckSysSol F G))
            (fpsDerivY (ckSysSol F G j)) p.1 p.2‖) * ‖x‖ ^ p.1 * ‖y‖ ^ p.2 := by
        gcongr; exact norm_sum_le _ _
      rw [Finset.sum_mul, Finset.sum_mul] at h1
      exact h1
    · unfold bivEval
      have heq : (fun p : ℕ × ℕ ↦ (∑ j : Fin r,
          fpsMul (fpsCompMulti (F i j) (ckSysSol F G)) (fpsDerivY (ckSysSol F G j)) p.1 p.2) *
            x ^ p.1 * y ^ p.2) =
        fun p ↦ ∑ j : Fin r,
          fpsMul (fpsCompMulti (F i j) (ckSysSol F G)) (fpsDerivY (ckSysSol F G j)) p.1 p.2 *
            x ^ p.1 * y ^ p.2 := by
        ext p; rw [Finset.sum_mul, Finset.sum_mul]
      rw [heq, Summable.tsum_finsetSum (fun j _ ↦ bivEval_summable (hterm j).1)]
      exact Finset.sum_congr rfl fun j _ ↦ (hterm j).2
  have hpde_series : fpsDerivX (ckSysSol F G i) =
      fpsAdd (fun m k ↦ ∑ j : Fin r,
        fpsMul (fpsCompMulti (F i j) (ckSysSol F G)) (fpsDerivY (ckSysSol F G j)) m k)
        (fpsCompMulti (G i) (ckSysSol F G)) := by
    funext m k
    exact (ckSysSol_isFormalSolution F G).2 i m k
  have hpde_eval : bivEval (fpsDerivX (ckSysSol F G i)) x y =
      (∑ j : Fin r, multiEval (F i j) y (fun l ↦ bivEval (ckSysSol F G l) x y) *
        deriv (fun s ↦ bivEval (ckSysSol F G j) x s) y) +
        multiEval (G i) y (fun l ↦ bivEval (ckSysSol F G l) x y) := by
    rw [hpde_series, (bivEval_add hsum_term.1 hG_abs).2, hsum_term.2, hG_eval]
  exact ⟨hderY, hpde_eval ▸ hderX⟩

end SovietLean.Kovalevskaya1875
