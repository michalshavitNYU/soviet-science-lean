module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt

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

end SovietLean.Kovalevskaya1875
