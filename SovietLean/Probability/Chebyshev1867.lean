module

public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Chebyshev (1867), *Des valeurs moyennes*

Entry: `entries/probability/1867-chebyshev-des-valeurs-moyennes/`.

P.-L. de Tchébychef, « Des valeurs moyennes » (translated from the Russian by N. de Khanikof,
extracted from *Matematicheskii Sbornik* / *Recueil des Sciences mathématiques*, vol. 2),
*Journal de mathématiques pures et appliquées*, 2e série, tome 12 (1867), pp. 177–184.

## The paper

In eight pages, Chebyshev proves his celebrated inequality for sums of independent random
variables and deduces the general weak law of large numbers, together with Poisson's and
Bernoulli's theorems as immediate corollaries.

* **Theorem 1 (pp. 177–182).** Let $x, y, z, \ldots$ be quantities with expectations
  $a, b, c, \ldots$ and second moments $a_1, b_1, c_1, \ldots$. Then for every $\alpha > 0$, the
  probability $P$ that the sum $x + y + z + \cdots$ lies between
  $$a + b + c + \cdots \pm \alpha \sqrt{a_1 + b_1 + c_1 + \cdots - a^2 - b^2 - c^2 - \cdots}$$
  is strictly greater than $1 - 1/\alpha^2$. Chebyshev proves this for finitely many quantities
  each taking finitely many values, multiplying their probabilities $p_\lambda q_\mu r_\nu \cdots$
  (implicitly assuming independence), computing the exact second central moment
  $$\sum (x_\lambda + y_\mu + z_\nu + \cdots - a - b - c - \cdots)^2 p_\lambda q_\mu r_\nu \cdots
    = a_1 + b_1 + c_1 + \cdots - a^2 - b^2 - c^2 - \cdots,$$
  and bounding the tail probability $1 - P$ where the normalized squared deviation exceeds $1$
  (Eq. (4)).
* **Theorem 2 (pp. 182–183).** Setting $\alpha = \sqrt{N}/t$ for $N$ quantities and dividing by
  $N$, the probability that the difference between the arithmetic mean of $x, y, z, \ldots$ and
  the arithmetic mean of their expectations does not exceed
  $$\frac{1}{t}\sqrt{\frac{a_1 + b_1 + c_1 + \cdots}{N} - \frac{a^2 + b^2 + c^2 + \cdots}{N}}$$
  is strictly greater than $1 - t^2/N$.
* **Theorem 3 (p. 183, Chebyshev's Weak Law of Large Numbers).** If the expectations of
  $U_1, U_2, U_3, \ldots$ and of their squares $U_1^2, U_2^2, U_3^2, \ldots$ stay below a finite
  bound, then for any $\varepsilon > 0$ the probability that
  $\left|\frac{1}{N}\sum_{k=1}^N U_k - \frac{1}{N}\sum_{k=1}^N \mathbb{E}[U_k]\right| < \varepsilon$
  tends to $1$ as $N \to \infty$.
* **Corollaries (pp. 183–184).** Taking $U_k \in \{0, 1\}$ to be the indicator of an event $E$ on
  the $k$-th trial with probability $P_k$ gives Poisson's law of large numbers
  ($\frac{1}{N}\sum U_k - \frac{1}{N}\sum P_k \to 0$ in probability) and, when all $P_k = p$ are
  equal, Bernoulli's theorem.

## Formal version

| Paper | Lean | Status |
|---|---|---|
| pp. 179–181 (discrete): variance of sum of quantities | `discrete_sum_sq_dev_eq` | proved |
| Theorem 1 (pp. 177–182, discrete): $P > 1 - 1/\alpha^2$ | `discrete_theorem_sum` | proved |
| General strict Chebyshev inequality (closed interval) | `chebyshev_ineq` | proved |
| pp. 179–181 (general): $\mathbb{E}[(\sum X_i - \sum a_i)^2]$ | `integral_sq_sub_sum_eq` | proved |
| Theorem 1 (p. 177, general probability space): $P > 1 - 1/\alpha^2$ | `theorem_sum` | proved |
| Theorem 2 (p. 183): mean deviation bound, $P > 1 - t^2/N$ | `theorem_mean_ineq` | proved |
| Theorem 3 (p. 183): weak law of large numbers | `theorem_wlln` | proved |
| p. 184: Poisson's law of large numbers for events | `poisson_lln` | proved |
| p. 184: Bernoulli's theorem | `bernoulli_theorem` | proved |

## How the formal statements match the source

* **Two levels of formalization.** We formalize Theorem 1 both in Chebyshev's exact discrete
  finite-product setting (`discrete_sum_sq_dev_eq`, `discrete_theorem_sum`) — directly mirroring
  Eqs. (1)–(4) on pp. 178–182 — and on a general probability space `(Ω, μ)` (`theorem_sum`,
  `theorem_mean_ineq`, `theorem_wlln`, `poisson_lln`, `bernoulli_theorem`).
* **Strict inequality.** Chebyshev states $P > 1 - 1/\alpha^2$ (and $> 1 - t^2/N$) strictly,
  for the *closed* interval ("n'est pas $> 1$", "ne surpassera pas"). Because the complement
  event is the *strict* inequality $|Y - \mathbb{E}[Y]| > \alpha \sigma$, the strict bound
  $P > 1 - 1/\alpha^2$ actually holds unconditionally for every $\alpha > 0$ — even when the
  variance vanishes (where $P = 1 > 1 - 1/\alpha^2$). We prove the exact strict inequalities.
* **Independence.** Chebyshev omits independence from the verbal theorem statements, introducing
  it in the proof by writing the joint probability as $p_\lambda q_\mu r_\nu \cdots$. In the
  measure-theoretic formalization we assume pairwise independence (`Pairwise fun i j ↦ IndepFun ...`
  and `Pairwise fun i j ↦ IndepSet ...`), which is weaker than mutual independence and suffices
  for the variance identity.
* **Parameter signs.** Chebyshev writes "whatever $\alpha$ may be" and "whatever $t$ may be"; we
  explicitly assume $0 < \alpha$ and $0 < t$ (and $1 \le N$ in Theorem 2).
* **Uniform moment bound in Theorem 3.** Chebyshev assumes both $\mathbb{E}[U_k]$ and
  $\mathbb{E}[U_k^2]$ are bounded. Because $\mathrm{Var}(U_k) = \mathbb{E}[U_k^2] -
  \mathbb{E}[U_k]^2 \le \mathbb{E}[U_k^2]$, a uniform bound $\forall k, \int U_k^2\,d\mu \le M$
  already implies $|\mathbb{E}[U_k]| \le \sqrt{M}$ and suffices for the proof.
* **Indexing.** Sequences are indexed from $0$ rather than $1$.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace SovietLean.Chebyshev1867

/-! ## Part 1: Chebyshev's discrete finite-product proof (pp. 177–182) -/

section Discrete

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {S : ι → Type*} [∀ i, Fintype (S i)]

/-- Helper: summing a single coordinate function against the product distribution collapses to
the marginal expectation. -/
private theorem sum_pi_prod_mul_single (p : ∀ i, S i → ℝ) (hp1 : ∀ i, ∑ s, p i s = 1)
    (i : ι) (f : S i → ℝ) :
    ∑ ω : ∀ j, S j, (∏ j, p j (ω j)) * f (ω i) = ∑ s, p i s * f s := by
  let g : ∀ j, S j → ℝ := fun j s ↦ if h : j = i then p j s * f (h ▸ s) else p j s
  have hprod : ∀ ω : ∀ j, S j, (∏ j, p j (ω j)) * f (ω i) = ∏ j, g j (ω j) := by
    intro ω
    rw [← Finset.mul_prod_erase univ (fun j ↦ p j (ω j)) (mem_univ i),
        ← Finset.mul_prod_erase univ (fun j ↦ g j (ω j)) (mem_univ i)]
    have hi : g i (ω i) = p i (ω i) * f (ω i) := by simp [g]
    rw [hi]
    have hrest : ∏ j ∈ univ.erase i, g j (ω j) = ∏ j ∈ univ.erase i, p j (ω j) := by
      refine prod_congr rfl fun j hj ↦ ?_
      simp [g, ne_of_mem_erase hj]
    rw [hrest]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  rw [← Finset.mul_prod_erase univ (fun j ↦ ∑ s, g j s) (mem_univ i)]
  have hi : ∑ s, g i s = ∑ s, p i s * f s := by
    refine sum_congr rfl fun s _ ↦ ?_; simp [g]
  have hrest : ∏ j ∈ univ.erase i, ∑ s, g j s = 1 := by
    refine prod_eq_one fun j hj ↦ ?_
    have hne : j ≠ i := ne_of_mem_erase hj
    have : ∑ s, g j s = ∑ s, p j s := sum_congr rfl fun s _ ↦ by simp [g, hne]
    rw [this, hp1 j]
  rw [hi, hrest, mul_one]

/-- Helper: summing a product of two distinct coordinates against the product distribution
factors as the product of their marginal expectations. -/
private theorem sum_pi_prod_mul_pair (p : ∀ i, S i → ℝ) (hp1 : ∀ i, ∑ s, p i s = 1)
    {i k : ι} (hik : i ≠ k) (f : S i → ℝ) (h : S k → ℝ) :
    ∑ ω : ∀ j, S j, (∏ j, p j (ω j)) * (f (ω i) * h (ω k)) =
      (∑ s, p i s * f s) * (∑ t, p k t * h t) := by
  let g : ∀ j, S j → ℝ := fun j s ↦
    if hij : j = i then p j s * f (hij ▸ s)
    else if hjk : j = k then p j s * h (hjk ▸ s)
    else p j s
  have hprod : ∀ ω : ∀ j, S j, (∏ j, p j (ω j)) * (f (ω i) * h (ω k)) = ∏ j, g j (ω j) := by
    intro ω
    have hk_mem : k ∈ univ.erase i := mem_erase.2 ⟨hik.symm, mem_univ k⟩
    rw [← Finset.mul_prod_erase univ (fun j ↦ p j (ω j)) (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) (fun j ↦ p j (ω j)) hk_mem,
        ← Finset.mul_prod_erase univ (fun j ↦ g j (ω j)) (mem_univ i),
        ← Finset.mul_prod_erase (univ.erase i) (fun j ↦ g j (ω j)) hk_mem]
    have hi : g i (ω i) = p i (ω i) * f (ω i) := by simp [g]
    have hk : g k (ω k) = p k (ω k) * h (ω k) := by simp [g, hik.symm]
    have hrest : ∏ j ∈ (univ.erase i).erase k, g j (ω j) =
        ∏ j ∈ (univ.erase i).erase k, p j (ω j) := by
      refine prod_congr rfl fun j hj ↦ ?_
      have hjk : j ≠ k := ne_of_mem_erase hj
      have hji : j ≠ i := ne_of_mem_erase (mem_of_mem_erase hj)
      simp [g, hji, hjk]
    rw [hi, hk, hrest]; ring
  simp_rw [hprod]
  rw [← Fintype.prod_sum g]
  have hk_mem : k ∈ univ.erase i := mem_erase.2 ⟨hik.symm, mem_univ k⟩
  rw [← Finset.mul_prod_erase univ (fun j ↦ ∑ s, g j s) (mem_univ i),
      ← Finset.mul_prod_erase (univ.erase i) (fun j ↦ ∑ s, g j s) hk_mem]
  have hi : ∑ s, g i s = ∑ s, p i s * f s := sum_congr rfl fun s _ ↦ by simp [g]
  have hk : ∑ s, g k s = ∑ s, p k s * h s := sum_congr rfl fun s _ ↦ by simp [g, hik.symm]
  have hrest : ∏ j ∈ (univ.erase i).erase k, ∑ s, g j s = 1 := by
    refine prod_eq_one fun j hj ↦ ?_
    have hjk : j ≠ k := ne_of_mem_erase hj
    have hji : j ≠ i := ne_of_mem_erase (mem_of_mem_erase hj)
    have : ∑ s, g j s = ∑ s, p j s := sum_congr rfl fun s _ ↦ by simp [g, hji, hjk]
    rw [this, hp1 j]
  rw [hi, hk, hrest, mul_one]

/-- **pp. 179–181 (discrete variance identity):** Under Chebyshev's equations (1), (2), (3),
summing `(x_λ + y_μ + z_ν + ⋯ - a - b - c - ⋯)² p_λ q_μ r_ν ⋯` over all tuples of possible values
yields `a₁ + b₁ + c₁ + ⋯ - a² - b² - c² - ⋯`. -/
theorem discrete_sum_sq_dev_eq (val p : ∀ i, S i → ℝ) (hp1 : ∀ i, ∑ s, p i s = 1) :
    ∑ ω : ∀ i, S i,
      (∑ i, val i (ω i) - ∑ i, ∑ s, p i s * val i s) ^ 2 * ∏ i, p i (ω i) =
      ∑ i, ((∑ s, p i s * val i s ^ 2) - (∑ s, p i s * val i s) ^ 2) := by
  let a : ι → ℝ := fun i ↦ ∑ s, p i s * val i s
  let d : ∀ i, S i → ℝ := fun i s ↦ val i s - a i
  have hd_mean : ∀ i, ∑ s, p i s * d i s = 0 := by
    intro i
    simp only [d, mul_sub, sum_sub_distrib, ← sum_mul, hp1 i, one_mul, a, sub_self]
  have hd_sq : ∀ i, ∑ s, p i s * d i s ^ 2 = (∑ s, p i s * val i s ^ 2) - a i ^ 2 := by
    intro i
    have h1 : ∀ s, p i s * d i s ^ 2 =
        p i s * val i s ^ 2 - 2 * a i * (p i s * val i s) + a i ^ 2 * p i s := fun s ↦ by
      simp only [d]; ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1 i]
    change (∑ s, p i s * val i s ^ 2) - 2 * a i * a i + a i ^ 2 * 1 = _
    ring
  have hsub : ∀ ω : ∀ i, S i,
      (∑ i, val i (ω i) - ∑ i, a i) ^ 2 * ∏ i, p i (ω i) =
      ∑ i, ∑ k, (∏ j, p j (ω j)) * (d i (ω i) * d k (ω k)) := by
    intro ω
    rw [← sum_sub_distrib]
    change (∑ i, d i (ω i)) ^ 2 * ∏ j, p j (ω j) = _
    rw [sq, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_mul]
    refine sum_congr rfl fun k _ ↦ by ring
  change ∑ ω : ∀ i, S i, (∑ i, val i (ω i) - ∑ i, a i) ^ 2 * ∏ i, p i (ω i) =
    ∑ i, ((∑ s, p i s * val i s ^ 2) - a i ^ 2)
  simp_rw [hsub]
  rw [sum_comm]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [sum_comm]
  rw [← Finset.add_sum_erase _ _ (mem_univ i)]
  have hdiag : ∑ ω : ∀ j, S j, (∏ j, p j (ω j)) * (d i (ω i) * d i (ω i)) =
      (∑ s, p i s * val i s ^ 2) - a i ^ 2 := by
    simp_rw [← sq]
    rw [sum_pi_prod_mul_single p hp1 i (fun s ↦ d i s ^ 2), hd_sq i]
  have hoff : ∑ k ∈ univ.erase i, ∑ ω : ∀ j, S j,
      (∏ j, p j (ω j)) * (d i (ω i) * d k (ω k)) = 0 := by
    refine sum_eq_zero fun k hk ↦ ?_
    rw [sum_pi_prod_mul_pair p hp1 (ne_of_mem_erase hk).symm (d i) (d k), hd_mean i, zero_mul]
  rw [hdiag, hoff, add_zero]

/-- **Theorem 1 (pp. 177–182, discrete product space):** For finitely many independent discrete
quantities `x, y, z, …` with expectations `a, b, c, …` and second moments `a₁, b₁, c₁, …`, and
any `α > 0`, the probability `P` that `x + y + z + ⋯` lies in the closed interval
`[a + b + c + ⋯ - α √(a₁ + b₁ + c₁ + ⋯ - a² - b² - c² - ⋯),
  a + b + c + ⋯ + α √(a₁ + b₁ + c₁ + ⋯ - a² - b² - c² - ⋯)]`
is strictly greater than `1 - 1 / α²`. -/
theorem discrete_theorem_sum (val p : ∀ i, S i → ℝ) (a a₁ : ι → ℝ)
    (ha : ∀ i, a i = ∑ s, p i s * val i s)
    (ha₁ : ∀ i, a₁ i = ∑ s, p i s * val i s ^ 2)
    (hp0 : ∀ i s, 0 ≤ p i s) (hp1 : ∀ i, ∑ s, p i s = 1) {α : ℝ} (hα : 0 < α) :
    1 - 1 / α ^ 2 <
      ∑ ω ∈ univ.filter (fun ω : ∀ i, S i ↦
        ∑ i, a i - α * Real.sqrt (∑ i, (a₁ i - a i ^ 2)) ≤ ∑ i, val i (ω i) ∧
        ∑ i, val i (ω i) ≤ ∑ i, a i + α * Real.sqrt (∑ i, (a₁ i - a i ^ 2))),
        ∏ i, p i (ω i) := by
  classical
  have ha_eq : a = fun i ↦ ∑ s, p i s * val i s := funext ha
  have ha₁_eq : a₁ = fun i ↦ ∑ s, p i s * val i s ^ 2 := funext ha₁
  subst ha_eq; subst ha₁_eq
  set V : ℝ := ∑ i, ((∑ s, p i s * val i s ^ 2) - (∑ s, p i s * val i s) ^ 2)
  let D : (∀ i, S i) → ℝ := fun ω ↦ ∑ i, val i (ω i) - ∑ i, ∑ s, p i s * val i s
  have hvar : ∑ ω : ∀ i, S i, D ω ^ 2 * ∏ i, p i (ω i) = V :=
    discrete_sum_sq_dev_eq val p hp1
  have hprod_nonneg : ∀ ω : ∀ i, S i, 0 ≤ ∏ i, p i (ω i) :=
    fun ω ↦ prod_nonneg fun i _ ↦ hp0 i (ω i)
  have hV_nonneg : 0 ≤ V := by
    rw [← hvar]
    exact sum_nonneg fun ω _ ↦ mul_nonneg (sq_nonneg _) (hprod_nonneg ω)
  have htot : ∑ ω : ∀ i, S i, ∏ i, p i (ω i) = 1 := by
    rw [← Fintype.prod_sum p]
    exact prod_eq_one fun i _ ↦ hp1 i
  set Good := univ.filter (fun ω : ∀ i, S i ↦
    ∑ i, ∑ s, p i s * val i s - α * Real.sqrt V ≤ ∑ i, val i (ω i) ∧
    ∑ i, val i (ω i) ≤ ∑ i, ∑ s, p i s * val i s + α * Real.sqrt V)
  set Bad := univ.filter (fun ω : ∀ i, S i ↦ α ^ 2 * V < D ω ^ 2)
  have hcompl : ∀ ω : ∀ i, S i,
      (∑ i, ∑ s, p i s * val i s - α * Real.sqrt V ≤ ∑ i, val i (ω i) ∧
       ∑ i, val i (ω i) ≤ ∑ i, ∑ s, p i s * val i s + α * Real.sqrt V) ↔
      ¬ (α ^ 2 * V < D ω ^ 2) := by
    intro ω
    rw [not_lt]
    have h1 : (∑ i, ∑ s, p i s * val i s - α * Real.sqrt V ≤ ∑ i, val i (ω i) ∧
        ∑ i, val i (ω i) ≤ ∑ i, ∑ s, p i s * val i s + α * Real.sqrt V) ↔
        |D ω| ≤ α * Real.sqrt V := by
      rw [abs_le]; constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> dsimp [D] at * <;> linarith
    rw [h1]
    have hsq : (α * Real.sqrt V) ^ 2 = α ^ 2 * V := by
      rw [mul_pow, Real.sq_sqrt hV_nonneg]
    rw [← hsq, ← sq_abs (D ω), sq_le_sq₀ (abs_nonneg _) (by positivity)]
  have hsplit : ∑ ω ∈ Good, ∏ i, p i (ω i) + ∑ ω ∈ Bad, ∏ i, p i (ω i) = 1 := by
    have hdisj : Disjoint Good Bad := by
      rw [disjoint_left]
      intro ω hG hB
      simp only [Good, Bad, mem_filter, mem_univ, true_and] at hG hB
      exact (hcompl ω).1 hG hB
    have hunion : Good ∪ Bad = univ := by
      ext ω
      simp only [Good, Bad, mem_union, mem_filter, mem_univ, true_and, iff_true]
      by_cases h : α ^ 2 * V < D ω ^ 2
      · exact Or.inr h
      · exact Or.inl ((hcompl ω).2 h)
    rw [← sum_union hdisj, hunion, htot]
  suffices hbad : ∑ ω ∈ Bad, ∏ i, p i (ω i) < 1 / α ^ 2 by linarith
  by_cases hzero : ∀ ω ∈ Bad, ∏ i, p i (ω i) = 0
  · rw [sum_eq_zero hzero]; positivity
  · push Not at hzero
    obtain ⟨ω₀, hω₀B, hω₀ne⟩ := hzero
    have hω₀pos : 0 < ∏ i, p i (ω₀ i) := lt_of_le_of_ne (hprod_nonneg ω₀) hω₀ne.symm
    have hω₀gt : α ^ 2 * V < D ω₀ ^ 2 := (mem_filter.1 hω₀B).2
    have hstrict : ∑ ω ∈ Bad, (α ^ 2 * V) * ∏ i, p i (ω i) <
        ∑ ω ∈ Bad, D ω ^ 2 * ∏ i, p i (ω i) := by
      refine sum_lt_sum (fun ω hω ↦ ?_) ⟨ω₀, hω₀B, ?_⟩
      · exact mul_le_mul_of_nonneg_right (mem_filter.1 hω).2.le (hprod_nonneg ω)
      · exact mul_lt_mul_of_pos_right hω₀gt hω₀pos
    have hle_tot : ∑ ω ∈ Bad, D ω ^ 2 * ∏ i, p i (ω i) ≤
        ∑ ω : ∀ i, S i, D ω ^ 2 * ∏ i, p i (ω i) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ Bad) fun ω _ _ ↦
        mul_nonneg (sq_nonneg _) (hprod_nonneg ω)
    rw [← mul_sum] at hstrict
    have hchain : (α ^ 2 * V) * ∑ ω ∈ Bad, ∏ i, p i (ω i) < V := by linarith
    have hV_pos : 0 < V := by
      rcases hV_nonneg.eq_or_lt with hV0 | hVpos
      · rw [← hV0] at hchain; simp at hchain
      · exact hVpos
    have hαV : 0 < α ^ 2 * V := by positivity
    rw [lt_div_iff₀ (sq_pos_of_pos hα)]
    nlinarith

end Discrete

/-! ## Part 2: General probability space formalization (pp. 177–184) -/

section MeasureTheoretic

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Variance identity `∫ (Y - E[Y])² = ∫ Y² - (E[Y])²` for a square-integrable variable. -/
theorem integral_sq_sub_mean (Y : Ω → ℝ) (hY : MemLp Y 2 μ) :
    ∫ ω, (Y ω - ∫ ω', Y ω' ∂μ) ^ 2 ∂μ = (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, Y ω ∂μ) ^ 2 := by
  set m := ∫ ω', Y ω' ∂μ
  have hY1 : Integrable Y μ := hY.integrable one_le_two
  have hY2 : Integrable (fun ω ↦ Y ω ^ 2) μ := hY.integrable_sq
  have hsub : Integrable (fun ω ↦ Y ω ^ 2 - 2 * m * Y ω) μ := hY2.sub (hY1.const_mul (2 * m))
  have hfun : (fun ω ↦ (Y ω - m) ^ 2) = fun ω ↦ (Y ω ^ 2 - 2 * m * Y ω) + m ^ 2 := by
    funext ω; ring
  rw [hfun, integral_add hsub (integrable_const _),
      integral_sub hY2 (hY1.const_mul (2 * m)), integral_const_mul, integral_const, probReal_univ,
      smul_eq_mul, one_mul]
  ring

/-- **Strict Chebyshev inequality (closed interval):** For any square-integrable real random
variable `Y` and any `α > 0`, letting `a = E[Y]` and `a₁ = E[Y²]`,
`P(|Y - a| ≤ α √(a₁ - a²)) > 1 - 1/α²`. -/
theorem chebyshev_ineq (Y : Ω → ℝ) (hY : MemLp Y 2 μ) {α : ℝ} (hα : 0 < α) :
    1 - 1 / α ^ 2 <
      μ.real {ω | |Y ω - ∫ ω', Y ω' ∂μ| ≤
        α * Real.sqrt ((∫ ω', Y ω' ^ 2 ∂μ) - (∫ ω', Y ω' ∂μ) ^ 2)} := by
  set m := ∫ ω', Y ω' ∂μ
  set V := (∫ ω', Y ω' ^ 2 ∂μ) - m ^ 2
  have hV_eq : ∫ ω, (Y ω - m) ^ 2 ∂μ = V := integral_sq_sub_mean Y hY
  have hV_nonneg : 0 ≤ V := hV_eq ▸ integral_nonneg fun ω ↦ sq_nonneg _
  set Z : Ω → ℝ := fun ω ↦ (Y ω - m) ^ 2
  have hZ_int : Integrable Z μ := (hY.sub (memLp_const m)).integrable_sq
  have hZ_aem : AEMeasurable Z μ := hZ_int.aemeasurable
  set Bad : Set Ω := {ω | α ^ 2 * V < Z ω}
  have hBad_nm : NullMeasurableSet Bad μ :=
    hZ_aem.nullMeasurable measurableSet_Ioi
  have hGood_eq : {ω | |Y ω - m| ≤ α * Real.sqrt V} = Badᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Bad, not_lt, Z]
    have hsq : (α * Real.sqrt V) ^ 2 = α ^ 2 * V := by
      rw [mul_pow, Real.sq_sqrt hV_nonneg]
    rw [← hsq, ← sq_abs (Y ω - m), sq_le_sq₀ (abs_nonneg _) (by positivity)]
  rw [hGood_eq, measureReal_compl₀ hBad_nm, probReal_univ]
  suffices hbad : μ.real Bad < 1 / α ^ 2 by linarith
  by_cases hμBad : μ Bad = 0
  · rw [Measure.real, hμBad, ENNReal.toReal_zero]; positivity
  · have hdiff_int : IntegrableOn (fun ω ↦ Z ω - α ^ 2 * V) Bad μ :=
      (hZ_int.sub (integrable_const (α ^ 2 * V))).integrableOn
    have hdiff_nn : 0 ≤ᵐ[μ.restrict Bad] (fun ω ↦ Z ω - α ^ 2 * V) := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset Set.Subset.rfl
        (ae_restrict_mem₀ hBad_nm)] with ω hω
      exact sub_nonneg.2 (le_of_lt hω)
    have hpos_int : 0 < ∫ ω in Bad, (Z ω - α ^ 2 * V) ∂μ := by
      rw [integral_pos_iff_support_of_nonneg_ae hdiff_nn hdiff_int]
      have hsup : Bad ⊆ Function.support (fun ω ↦ Z ω - α ^ 2 * V) := fun ω hω ↦
        ne_of_gt (sub_pos.2 hω)
      rw [Measure.restrict_apply₀' hBad_nm]
      have hinter : Function.support (fun ω ↦ Z ω - α ^ 2 * V) ∩ Bad = Bad :=
        Set.inter_eq_right.2 hsup
      rw [hinter]
      exact pos_iff_ne_zero.2 hμBad
    rw [integral_sub hZ_int.integrableOn (integrable_const _).integrableOn,
        setIntegral_const, smul_eq_mul] at hpos_int
    have hle : ∫ ω in Bad, Z ω ∂μ ≤ V := by
      rw [← hV_eq]
      exact setIntegral_le_integral hZ_int (Eventually.of_forall fun ω ↦ sq_nonneg _)
    have hchain : α ^ 2 * V * μ.real Bad < V := by
      have : μ.real Bad * (α ^ 2 * V) < ∫ ω in Bad, Z ω ∂μ := by linarith
      linarith
    have hV_pos : 0 < V := by
      rcases hV_nonneg.eq_or_lt with hV0 | hVpos
      · rw [← hV0] at hchain; simp at hchain
      · exact hVpos
    rw [lt_div_iff₀ (sq_pos_of_pos hα)]
    nlinarith

/-- **pp. 179–181 (general variance additivity):** For pairwise independent square-integrable
random variables `X_i` (`i ∈ s`),
`E[(∑ X_i - ∑ a_i)²] = ∑ (E[X_i²] - a_i²)`. -/
theorem integral_sq_sub_sum_eq {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hind : (s : Set ι).Pairwise fun i j ↦ IndepFun (X i) (X j) μ) :
    ∫ ω, (∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ) ^ 2 ∂μ =
      ∑ i ∈ s, ((∫ ω, X i ω ^ 2 ∂μ) - (∫ ω, X i ω ∂μ) ^ 2) := by
  classical
  let a : ι → ℝ := fun i ↦ ∫ ω', X i ω' ∂μ
  let z : ι → Ω → ℝ := fun i ω ↦ X i ω - a i
  have hzL : ∀ i ∈ s, MemLp (z i) 2 μ := fun i hi ↦ (hX i hi).sub (memLp_const _)
  have hz_mean : ∀ i ∈ s, ∫ ω, z i ω ∂μ = 0 := by
    intro i hi
    simp only [z, integral_sub ((hX i hi).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, a, sub_self]
  have hprod_int : ∀ i ∈ s, ∀ j ∈ s, Integrable (fun ω ↦ z i ω * z j ω) μ :=
    fun i hi j hj ↦ (hzL i hi).integrable_mul (hzL j hj)
  have hcross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∫ ω, z i ω * z j ω ∂μ = 0 := by
    intro i hi j hj hij
    have hind_z : IndepFun (z i) (z j) μ :=
      (hind hi hj hij).comp (measurable_id.sub measurable_const) (measurable_id.sub measurable_const)
    have hmul := hind_z.integral_mul_eq_mul_integral (hzL i hi).aestronglyMeasurable
      (hzL j hj).aestronglyMeasurable
    simpa only [Pi.mul_apply, hz_mean i hi, zero_mul] using hmul
  have hexp : ∀ ω, (∑ i ∈ s, X i ω - ∑ i ∈ s, ∫ ω', X i ω' ∂μ) ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, z i ω * z j ω := by
    intro ω
    rw [← sum_sub_distrib, sq, sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum s (fun i hi ↦ integrable_finsetSum s fun j hj ↦ hprod_int i hi j hj)]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [integral_finsetSum s (fun j hj ↦ hprod_int i hi j hj)]
  rw [← Finset.add_sum_erase _ _ hi]
  have hoff : ∑ j ∈ s.erase i, ∫ ω, z i ω * z j ω ∂μ = 0 :=
    sum_eq_zero fun j hj ↦ hcross i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  rw [hoff, add_zero, ← integral_sq_sub_mean (X i) (hX i hi)]
  congr 1; funext ω; simp only [z, a, sq]

/-- **Theorem 1 (p. 177, general probability space):** If `X_i` (`i ∈ s`) are pairwise independent
square-integrable random variables with expectations `a_i = E[X_i]` and second moments
`a₁_i = E[X_i²]`, then for every `α > 0`, the probability that `∑ X_i` lies between
`∑ a_i - α √(∑ (a₁_i - a_i²))` and `∑ a_i + α √(∑ (a₁_i - a_i²))` is strictly greater than
`1 - 1 / α²`. -/
theorem theorem_sum {ι : Type*} (s : Finset ι) (X : ι → Ω → ℝ) (a a₁ : ι → ℝ)
    (hX : ∀ i ∈ s, MemLp (X i) 2 μ)
    (hind : (s : Set ι).Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (ha : ∀ i ∈ s, a i = ∫ ω, X i ω ∂μ)
    (ha₁ : ∀ i ∈ s, a₁ i = ∫ ω, X i ω ^ 2 ∂μ) {α : ℝ} (hα : 0 < α) :
    1 - 1 / α ^ 2 <
      μ.real {ω |
        ∑ i ∈ s, a i - α * Real.sqrt (∑ i ∈ s, (a₁ i - a i ^ 2)) ≤ ∑ i ∈ s, X i ω ∧
        ∑ i ∈ s, X i ω ≤ ∑ i ∈ s, a i + α * Real.sqrt (∑ i ∈ s, (a₁ i - a i ^ 2))} := by
  set Y : Ω → ℝ := fun ω ↦ ∑ i ∈ s, X i ω
  have hY : MemLp Y 2 μ := by
    have : Y = ∑ i ∈ s, X i := by funext ω; simp [Y, Finset.sum_apply]
    rw [this]; exact memLp_finsetSum' s hX
  have hY_mean : ∫ ω, Y ω ∂μ = ∑ i ∈ s, a i := by
    rw [integral_finsetSum s fun i hi ↦ (hX i hi).integrable one_le_two]
    exact sum_congr rfl fun i hi ↦ (ha i hi).symm
  have hY_var : (∫ ω, Y ω ^ 2 ∂μ) - (∫ ω, Y ω ∂μ) ^ 2 = ∑ i ∈ s, (a₁ i - a i ^ 2) := by
    rw [← integral_sq_sub_mean Y hY,
        integral_finsetSum s fun i hi ↦ (hX i hi).integrable one_le_two,
        integral_sq_sub_sum_eq s X hX hind]
    exact sum_congr rfl fun i hi ↦ by rw [ha i hi, ha₁ i hi]
  have hc := chebyshev_ineq Y hY hα
  rw [hY_var, hY_mean] at hc
  convert hc using 2
  ext ω
  simp only [Set.mem_ofPred_eq, Y, abs_le]
  constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- **Theorem 2 (p. 183):** For `N ≥ 1` pairwise independent square-integrable random variables
`X₀, …, X_{N-1}` with expectations `a_i` and second moments `a₁_i`, and any `t > 0`, the
probability that the difference between the arithmetic mean `(1/N) ∑ X_i` and the arithmetic mean
`(1/N) ∑ a_i` does not exceed `(1/t) √((∑ a₁_i)/N - (∑ a_i²)/N)` is strictly greater than
`1 - t² / N`. -/
theorem theorem_mean_ineq (N : ℕ) (hN : 1 ≤ N) (X : ℕ → Ω → ℝ) (a a₁ : ℕ → ℝ)
    (hX : ∀ i ∈ range N, MemLp (X i) 2 μ)
    (hind : (range N : Set ℕ).Pairwise fun i j ↦ IndepFun (X i) (X j) μ)
    (ha : ∀ i ∈ range N, a i = ∫ ω, X i ω ∂μ)
    (ha₁ : ∀ i ∈ range N, a₁ i = ∫ ω, X i ω ^ 2 ∂μ) {t : ℝ} (ht : 0 < t) :
    1 - t ^ 2 / (N : ℝ) <
      μ.real {ω |
        |(∑ i ∈ range N, X i ω) / N - (∑ i ∈ range N, a i) / N| ≤
          (1 / t) * Real.sqrt ((∑ i ∈ range N, a₁ i) / N - (∑ i ∈ range N, a i ^ 2) / N)} := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  set α : ℝ := Real.sqrt N / t
  have hα : 0 < α := by positivity
  have h1 := theorem_sum (range N) X a a₁ hX hind ha ha₁ hα
  have hbound : 1 - 1 / α ^ 2 = 1 - t ^ 2 / (N : ℝ) := by
    simp only [α, div_pow, Real.sq_sqrt hNpos.le]
    field_simp
  rw [hbound] at h1
  convert h1 using 2
  ext ω
  simp only [Set.mem_ofPred_eq]
  have hrad : (∑ i ∈ range N, a₁ i) / (N : ℝ) - (∑ i ∈ range N, a i ^ 2) / (N : ℝ) =
      (∑ i ∈ range N, (a₁ i - a i ^ 2)) / (N : ℝ) := by
    rw [← sub_div, sum_sub_distrib]
  have hrhs : (1 / t) * Real.sqrt ((∑ i ∈ range N, a₁ i) / N - (∑ i ∈ range N, a i ^ 2) / N) =
      (α * Real.sqrt (∑ i ∈ range N, (a₁ i - a i ^ 2))) / N := by
    rw [hrad, Real.sqrt_div' _ hNpos.le]
    simp only [α]
    have hsqN : Real.sqrt (N : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hNpos)
    field_simp
    rw [Real.sq_sqrt hNpos.le]
  rw [hrhs, ← sub_div, abs_div, abs_of_pos hNpos, div_le_div_iff_of_pos_right hNpos, abs_le]
  constructor <;> intro ⟨hl, hr⟩ <;> constructor <;> linarith

/-- **Theorem 3 (p. 183, Chebyshev's Weak Law of Large Numbers):** If `U₀, U₁, …` are pairwise
independent square-integrable random variables whose second moments `E[U_k²]` are uniformly
bounded by a finite constant `M`, then for every `ε > 0`, the probability that the difference
between the arithmetic mean of `U₀, …, U_{N-1}` and the arithmetic mean of their expectations is
less than `ε` tends to `1` as `N → ∞`. -/
theorem theorem_wlln (U : ℕ → Ω → ℝ) (hU : ∀ k, MemLp (U k) 2 μ)
    (hind : Pairwise fun i j ↦ IndepFun (U i) (U j) μ)
    {M : ℝ} (hM : ∀ k, ∫ ω, U k ω ^ 2 ∂μ ≤ M) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ μ.real {ω |
      |(∑ k ∈ range N, U k ω) / N - (∑ k ∈ range N, ∫ ω', U k ω' ∂μ) / N| < ε})
      atTop (𝓝 1) := by
  have hM0 : 0 ≤ M := (integral_nonneg fun ω ↦ sq_nonneg (U 0 ω)).trans (hM 0)
  set t : ℝ := (Real.sqrt M + 1) / ε
  have ht : 0 < t := by positivity
  have hlim : Tendsto (fun N : ℕ ↦ 1 - t ^ 2 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (t ^ 2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_
    (Eventually.of_forall fun N ↦ measureReal_le_one)
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 := theorem_mean_ineq N hN U (fun k ↦ ∫ ω', U k ω' ∂μ) (fun k ↦ ∫ ω', U k ω' ^ 2 ∂μ)
    (fun i _ ↦ hU i) (fun i _ j _ hij ↦ hind hij) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) ht
  refine h2.le.trans (measureReal_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  have hrad_le : (∑ k ∈ range N, ∫ ω', U k ω' ^ 2 ∂μ) / (N : ℝ) -
      (∑ k ∈ range N, (∫ ω', U k ω' ∂μ) ^ 2) / (N : ℝ) ≤ M := by
    have h1 : (∑ k ∈ range N, ∫ ω', U k ω' ^ 2 ∂μ) / (N : ℝ) ≤ M := by
      rw [div_le_iff₀ hNpos]
      calc ∑ k ∈ range N, ∫ ω', U k ω' ^ 2 ∂μ ≤ ∑ _k ∈ range N, M :=
            sum_le_sum fun k _ ↦ hM k
        _ = M * N := by simp [mul_comm]
    have h2' : 0 ≤ (∑ k ∈ range N, (∫ ω', U k ω' ∂μ) ^ 2) / (N : ℝ) :=
      div_nonneg (sum_nonneg fun k _ ↦ sq_nonneg _) hNpos.le
    linarith
  have hsqrt_le : Real.sqrt ((∑ k ∈ range N, ∫ ω', U k ω' ^ 2 ∂μ) / N -
      (∑ k ∈ range N, (∫ ω', U k ω' ∂μ) ^ 2) / N) ≤ Real.sqrt M :=
    Real.sqrt_le_sqrt hrad_le
  have hlt : (1 / t) * Real.sqrt M < ε := by
    simp only [t]
    rw [one_div_div, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  calc |(∑ k ∈ range N, U k ω) / N - (∑ k ∈ range N, ∫ ω', U k ω' ∂μ) / N|
      ≤ (1 / t) * Real.sqrt ((∑ k ∈ range N, ∫ ω', U k ω' ^ 2 ∂μ) / N -
          (∑ k ∈ range N, (∫ ω', U k ω' ∂μ) ^ 2) / N) := hω
    _ ≤ (1 / t) * Real.sqrt M := mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
    _ < ε := hlt

/-! ## Part 3: Poisson's Law of Large Numbers and Bernoulli's Theorem (pp. 183–184) -/

/-- Helper: two independent events have independent `{0, 1}`-valued indicator functions. -/
private theorem indepFun_indicator_of_indepSet {A B : Set Ω} (hAB : IndepSet A B μ) :
    IndepFun (A.indicator (1 : Ω → ℝ)) (B.indicator (1 : Ω → ℝ)) μ := by
  have hle : ∀ E : Set Ω,
      MeasurableSpace.comap (E.indicator (1 : Ω → ℝ)) inferInstance ≤
        MeasurableSpace.generateFrom {E} := by
    rintro E _ ⟨s, _, rfl⟩
    by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s
    · have : E.indicator (1 : Ω → ℝ) ⁻¹' s = Set.univ := by
        ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1, h0]
      rw [this]; exact @MeasurableSet.univ Ω (MeasurableSpace.generateFrom {E})
    · have : E.indicator (1 : Ω → ℝ) ⁻¹' s = E := by
        ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1, h0]
      rw [this]; exact MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E)
    · have : E.indicator (1 : Ω → ℝ) ⁻¹' s = Eᶜ := by
        ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1, h0]
      rw [this]; exact (MeasurableSpace.measurableSet_generateFrom (Set.mem_singleton E)).compl
    · have : E.indicator (1 : Ω → ℝ) ⁻¹' s = ∅ := by
        ext ω; by_cases hω : ω ∈ E <;> simp [hω, h1, h0]
      rw [this]; exact @MeasurableSet.empty Ω (MeasurableSpace.generateFrom {E})
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hAB (hle B)) (hle A)

/-- **p. 184 (Poisson's Law of Large Numbers):** If `E₀, E₁, …` are pairwise independent
measurable events with probabilities `P_k = μ.real (E k)` and indicators `U_k = 1_{E_k}`, then
for every `ε > 0`, the probability that the relative frequency `(1/N) ∑ U_k` differs from the
average probability `(1/N) ∑ P_k` by less than `ε` tends to `1` as `N → ∞`. -/
theorem poisson_lln (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    (hind : Pairwise fun i j ↦ IndepSet (E i) (E j) μ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ μ.real {ω |
      |(∑ k ∈ range N, (E k).indicator (1 : Ω → ℝ) ω) / N -
        (∑ k ∈ range N, μ.real (E k)) / N| < ε})
      atTop (𝓝 1) := by
  let U : ℕ → Ω → ℝ := fun k ↦ (E k).indicator 1
  have hU_memLp : ∀ k, MemLp (U k) 2 μ := fun k ↦
    MemLp.of_bound (measurable_const.indicator (hE k)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω ↦ by
        by_cases hω : ω ∈ E k <;> simp [U, hω])
  have hU_ind : Pairwise fun i j ↦ IndepFun (U i) (U j) μ :=
    fun _ _ hij ↦ indepFun_indicator_of_indepSet (hind hij)
  have hU_mean : ∀ k, ∫ ω, U k ω ∂μ = μ.real (E k) := fun k ↦
    integral_indicator_one (hE k)
  have hU_sq : ∀ k, ∫ ω, U k ω ^ 2 ∂μ ≤ 1 := by
    intro k
    have hsq_eq : (fun ω ↦ U k ω ^ 2) = U k := by
      funext ω; by_cases hω : ω ∈ E k <;> simp [U, hω]
    rw [hsq_eq, hU_mean k]
    exact measureReal_le_one
  simpa only [U, hU_mean] using theorem_wlln U hU_memLp hU_ind hU_sq hε

/-- **p. 184 (Bernoulli's Theorem):** In the special case of Poisson's law where every trial has
the same probability `p = μ.real (E k)`, the relative frequency `(1/N) ∑ 1_{E_k}` converges in
probability to `p`. -/
theorem bernoulli_theorem (E : ℕ → Set Ω) (hE : ∀ k, MeasurableSet (E k))
    (hind : Pairwise fun i j ↦ IndepSet (E i) (E j) μ) {p : ℝ}
    (hp : ∀ k, μ.real (E k) = p) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℕ ↦ μ.real {ω |
      |(∑ k ∈ range N, (E k).indicator (1 : Ω → ℝ) ω) / N - p| < ε})
      atTop (𝓝 1) := by
  have hP := poisson_lln E hE hind hε
  refine hP.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hNne : (N : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hN
  congr 1; ext ω
  simp only [Set.mem_ofPred_eq, hp, sum_const, card_range, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hNne]

end MeasureTheoretic

end SovietLean.Chebyshev1867
