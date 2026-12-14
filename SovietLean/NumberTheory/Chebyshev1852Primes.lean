module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Tactic.NormNum.Prime

/-!
# Chebyshev (1852), *Mémoire sur les nombres premiers*

Entry: `entries/number-theory/1852-chebyshev-nombres-premiers/`.

P. L. Chebyshev's landmark memoir (presented to the Imperial Academy of Sciences of
Saint Petersburg in 1850; published in Liouville's *Journal de Mathématiques Pures et
Appliquées*, 1re série, t. 17 (1852), pp. 366–390) established the first explicit linear
bounds for the prime-counting functions $\vartheta(x)$, $\psi(x)$, and $\pi(x)$, proved
Bertrand's postulate rigorously for the first time, and gave a general convergence criterion
and summation-by-parts bounds for series $\sum_p F(p)$ over primes.

## Structure of the paper and formal version

| Paper | Lean | Status |
|---|---|---|
| § II, Eq. (3): $\psi(x) = \sum \theta(x^{1/m})$ | `psi_eq_sum_theta` | proved |
| § II, Eq. (2): $T(x) = \sum \psi(x / n)$ | `T_eq_sum_psi` | proved |
| § III, Eq. (4): 30-comb. $= \sum A_n \psi(x/n)$ | `T_combination_eq_sum_coeffA_psi` | proved |
| § III (pp. 372–373): $30$-periodicity of $A_n$ | `coeffA_periodic` | proved |
| § III (p. 374): $\psi(x)-\psi(x/6) \le \dots \le \psi(x)$ | `T_combination_bounds_psi` | proved |
| § IV (p. 374): Stirling bounds on $T(x)$ | `T_stirling_bounds` | proved |
| § IV, Eq. (5): Chebyshev's constant $A$ | `chebyshevA_eq_log`, `chebyshevA_bounds` | proved |
| § IV (p. 375): 30-comb. ($x \ge 30$) | `T_combination_bounds_large` | proved |
| § IV (p. 376): 30-comb. ($x \ge 1$) | `T_combination_bounds` | proved |
| § V (pp. 377–378): explicit bounds on $\psi(x)$ | `psi_gt`, `psi_lt` | proved |
| § V, Eq. (6): $\theta(x)$ via $\psi(x), \psi(\sqrt{x})$ | `theta_bounds_psi` | proved |
| § V, Eq. (7): $\theta_2(x) < \theta(x) < \theta_1(x)$ | `theta_bounds_eq7` | proved |
| § VI (pp. 380–381): primes in $(l, L]$ | `card_primes_Ioc_gt` | proved |
| § VI (p. 381): prime in $(l(L), L]$ | `exists_prime_in_chebyshev_interval` | proved |
| § VI: Bertrand's postulate | `bertrand_postulate_sharp`, `bertrand_postulate` | proved |
| § VII, Eq. (9): bounds on $\sum F(p)$ | `sum_primes_bounds` | proved |
| § VII, *Théorème* (p. 384): prime series criterion | `summable_primes_iff` | proved |
| § VII (p. 386): $\sum_p \frac{1}{p\log p}$ | `summable_one_div_prime_mul_log` | proved |
| § VII (p. 386): $\sum_p \frac{1}{p}$ diverges | `not_summable_one_div_prime` | proved |
| § IX, Eq. (11): $\pi(L)$ bounds | `primeCounting_bounds_eq11` | proved |
| § IX (p. 390): $1/11$ relative-error limit | `piUpper_piLower_ratio_tendsto` | proved |
| § IX: $A \lesssim \pi(x)/(x/\log x)$ | `primeCounting_chebyshev_bounds` | proved |

## How the formal statements match the paper

* **Functions $\theta$, $\psi$, $T$.** We use Mathlib's `Chebyshev.theta` and `Chebyshev.psi`
  (`Mathlib.NumberTheory.Chebyshev`, by Alastair Irving, Terry Tao, and Ruben Van de Velde),
  which coincide verbatim with Chebyshev's $\theta(x) = \sum_{p \le x} \log p$ and
  $\psi(x) = \sum_{m \ge 1} \theta(x^{1/m}) = \sum_{n \le x} \Lambda(n)$ (and vanish for $x < 2$).
  Chebyshev's $T(x) = \log(1 \cdot 2 \cdot 3 \cdots [x])$ is defined as
  `T x := Real.log (Nat.factorial ⌊x⌋₊)`, which automatically vanishes for $x < 2$ (matching
  Chebyshev's convention on p. 371).
* **Stirling bounds (§ IV).** The paper invokes Stirling's two-sided inequalities for $\log(a!)$
  and $\log((a+1)!)$. We derive these directly from Mathlib's `Stirling.le_log_factorial_stirling`
  and Robbins' stepwise bound `Stirling.log_stirlingSeq_sdiff_le`
  (`Mathlib.Analysis.SpecialFunctions.Stirling`, by Moritz Firsching, Fabian Kruse, and
  Nikolas Kuhn). Note that $x \mapsto x\log x - x - \frac{1}{2}\log x$ is not monotone on $[1, 2]$,
  but is convex on $(0, \infty)$ with value $-1$ at $x = 1$ and $\frac{3}{2}\log 2 - 2 > -1$ at
  $x = 2$, so Chebyshev's inequality on p. 375 nevertheless holds for all $x \ge 1$.
* **Bertrand's postulate (§ VI).** Unlike Mathlib's `Nat.bertrand` (which uses Erdős's 1932
  central-binomial-coefficient proof), our proof of `bertrand_postulate_sharp` follows
  Chebyshev's actual 1852 proof: it applies `exists_prime_in_chebyshev_interval` at $L = 2a - 3$
  for all $a > 160$, and checks $4 \le a \le 160$ via an explicit ladder of eight primes.
* **Convergence criterion (§ VII, p. 384).** In the bold statement of the *Théorème*, Chebyshev
  omits the hypothesis that $F(x)/\log x$ is decreasing, though he immediately states it in the
  first sentence of the *Démonstration*. We make this monotonicity hypothesis explicit in
  `summable_primes_iff`.
-/

@[expose] public section

open Nat hiding log
open Finset Real Filter
open ArithmeticFunction hiding log id
open scoped Topology Nat.Prime

namespace SovietLean.Chebyshev1852

/-! ### Core definitions (§ II–§ IX) -/

/-- Chebyshev's function $T(x) = \log(1 \cdot 2 \cdot 3 \cdots [x])$ (§ II, Eq. (3), p. 371).
For $x < 2$ we have $\lfloor x \rfloor_+ \le 1$, so $\lfloor x \rfloor_+ ! = 1$ and $T(x) = 0$,
matching Chebyshev's convention on p. 371. -/
noncomputable def T (x : ℝ) : ℝ :=
  Real.log (Nat.factorial ⌊x⌋₊)

/-- Chebyshev's constant $A = \frac{\log 2}{2} + \frac{\log 3}{3} + \frac{\log 5}{5}
- \frac{\log 30}{30} \approx 0.92129202$ (§ IV, Eq. (5), p. 376). -/
noncomputable def chebyshevA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

/-- The $30$-periodic coefficient $A_n$ in Chebyshev's expansion
$T(x) + T(x/30) - T(x/2) - T(x/3) - T(x/5) = \sum_{n \ge 1} A_n \psi(x/n)$
(§ III, Eq. (4), p. 372). -/
def coeffA (n : ℕ) : ℤ :=
  1 + (if 30 ∣ n then 1 else 0) - (if 2 ∣ n then 1 else 0)
    - (if 3 ∣ n then 1 else 0) - (if 5 ∣ n then 1 else 0)

/-- Chebyshev's upper bounding function $\theta_1(x)$
(§ V, Eq. (7), and § VII, Eq. (8), p. 383). -/
noncomputable def thetaUpper (x : ℝ) : ℝ :=
  (6 / 5 : ℝ) * chebyshevA * x - chebyshevA * Real.sqrt x
    + (5 / (4 * Real.log 6)) * (Real.log x) ^ 2 + (5 / 2) * Real.log x + 2

/-- Chebyshev's lower bounding function $\theta_2(x)$
(§ V, Eq. (7), and § VII, Eq. (8), p. 383). -/
noncomputable def thetaLower (x : ℝ) : ℝ :=
  chebyshevA * x - (12 / 5 : ℝ) * chebyshevA * Real.sqrt x
    - (5 / (8 * Real.log 6)) * (Real.log x) ^ 2 - (15 / 4) * Real.log x - 3

/-- Chebyshev's lower bound on $\pi(L)$ from § IX, Eq. (11) (p. 389). -/
noncomputable def piLower (L : ℕ) : ℝ :=
  thetaLower 1 / Real.log 2 - thetaUpper 1 / Real.log 2
    + ∑ n ∈ Finset.Icc 2 L, (thetaLower n - thetaLower (n - 1 : ℕ)) / Real.log n

/-- Chebyshev's upper bound on $\pi(L)$ from § IX, Eq. (11) (p. 389). -/
noncomputable def piUpper (L : ℕ) : ℝ :=
  thetaUpper 1 / Real.log 2 - thetaLower 1 / Real.log 2
    + ∑ n ∈ Finset.Icc 2 L, (thetaUpper n - thetaUpper (n - 1 : ℕ)) / Real.log n

/-! ### § II: Fundamental identities for $\theta$, $\psi$, and $T$ (pp. 369–371) -/

/-- **§ II, Eq. (3) (p. 371):** $\psi(x) = \sum_{m=1}^{N} \theta(x^{1/m})$ whenever
$N \ge \lfloor \log x / \log 2 \rfloor_+$. -/
theorem psi_eq_sum_theta {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊Real.log x / Real.log 2⌋₊ ≤ N) :
    Chebyshev.psi x = ∑ m ∈ Finset.Icc 1 N, Chebyshev.theta (x ^ ((1 : ℝ) / m)) :=
  Chebyshev.psi_eq_sum_theta' hx hN

theorem T_eq_zero_of_lt_two {x : ℝ} (hx : x < 2) : T x = 0 := by
  unfold T
  have hfl : ⌊x⌋₊ ≤ 1 := by
    by_cases h0 : 0 ≤ x
    · exact Nat.lt_succ_iff.mp ((Nat.floor_lt h0).mpr (by exact_mod_cast hx))
    · rw [Nat.floor_eq_zero.mpr (by linarith)]; omega
  have hfac : (⌊x⌋₊ ! : ℕ) = 1 := by
    interval_cases ⌊x⌋₊ <;> rfl
  rw [hfac, Nat.cast_one, Real.log_one]

theorem T_eq_sum_log (x : ℝ) : T x = ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Real.log k := by
  unfold T
  have hprod : (⌊x⌋₊ ! : ℝ) = ∏ k ∈ Finset.Icc 1 ⌊x⌋₊, (k : ℝ) := by
    induction ⌊x⌋₊ with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (Nat.succ_pos n), Nat.factorial_succ, Nat.cast_mul,
        ih, mul_comm]
  rw [hprod, Real.log_prod]
  intro k hk
  exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1)

/-- **§ II, Eq. (2) (p. 371):** Legendre–Chebyshev's fundamental identity
$T(x) = \sum_{n=1}^{N} \psi(x / n)$ for all $x \ge 0$ and $N \ge \lfloor x \rfloor_+$. -/
theorem T_eq_sum_psi {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    T x = ∑ n ∈ Finset.Icc 1 N, Chebyshev.psi (x / n) := by
  have htail : ∑ n ∈ Finset.Icc 1 N, Chebyshev.psi (x / n) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Chebyshev.psi (x / n) := by
    symm
    refine Finset.sum_subset (Finset.Icc_subset_Icc_right hN) fun n hn hn' ↦ ?_
    simp only [Finset.mem_Icc] at hn hn'
    have hgt : ⌊x⌋₊ < n := by omega
    have hxlt : x < n := (Nat.floor_lt hx).mp hgt
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn.1
    apply Chebyshev.psi_eq_zero_of_lt_two
    have : x / n < 1 := (div_lt_one hn_pos).mpr hxlt
    linarith
  rw [htail, T_eq_sum_log]
  have h1 : ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, Real.log k =
      ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ k.divisors, Λ d :=
    Finset.sum_congr rfl fun k _ ↦ (ArithmeticFunction.vonMangoldt_sum).symm
  rw [h1]
  have h2 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, Chebyshev.psi (x / n) =
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ∑ d ∈ Finset.Icc 1 (⌊x⌋₊ / n), Λ d := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp only [Chebyshev.psi, Nat.floor_div_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  rw [h2]
  let S := ((Finset.Icc 1 ⌊x⌋₊) ×ˢ (Finset.Icc 1 ⌊x⌋₊)).filter (fun p ↦ p.1 * p.2 ≤ ⌊x⌋₊)
  trans ∑ p ∈ S, Λ p.2
  · rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.1 / p.2, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨k, d⟩ hk
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hk
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hk.2.1 hk.1.1
      have hkd : k / d * d = k := Nat.div_mul_cancel hk.2.1
      have hq_pos : 1 ≤ k / d :=
        Nat.pos_of_ne_zero fun h0 ↦ by
          have hk0 : k = 0 := by rw [← hkd, h0, zero_mul]
          have hk1 : 1 ≤ k := hk.1.1
          omega
      have hd_le : d ≤ ⌊x⌋₊ := (Nat.le_of_dvd hk.1.1 hk.2.1).trans hk.1.2
      have hq_le : k / d ≤ ⌊x⌋₊ := (Nat.div_le_self k d).trans hk.1.2
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨⟨hq_pos, hq_le⟩, ⟨hd_pos, hd_le⟩⟩, hkd.le.trans hk.1.2⟩
    · rintro ⟨k₁, d₁⟩ hk₁ ⟨k₂, d₂⟩ hk₂ heq
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hk₁ hk₂
      simp only [Prod.mk.injEq] at heq
      have h1 : k₁ = k₁ / d₁ * d₁ := (Nat.div_mul_cancel hk₁.2.1).symm
      have h2 : k₂ = k₂ / d₂ * d₂ := (Nat.div_mul_cancel hk₂.2.1).symm
      have hk : k₁ = k₂ := by rw [h1, h2, heq.1, heq.2]
      exact Sigma.ext hk (heq_of_eq heq.2)
    · rintro ⟨n, d⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨n * d, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨Nat.mul_pos hp.1.1.1 hp.1.2.1, hp.2⟩, ⟨dvd_mul_left d n,
          (Nat.mul_pos hp.1.1.1 hp.1.2.1).ne'⟩⟩
      · simp only [Prod.mk.injEq, and_true]
        exact Nat.mul_div_cancel n hp.1.2.1
    · intro p _; rfl
  · symm
    rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.2)) ?_ ?_ ?_ ?_
    · rintro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      have hnd : n * d ≤ ⌊x⌋₊ := by
        have := Nat.mul_le_mul_left n hp.2.2
        exact this.trans (Nat.mul_div_le ⌊x⌋₊ n)
      have hd_le : d ≤ ⌊x⌋₊ := (Nat.le_mul_of_pos_left d hp.1.1).trans hnd
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨hp.1, ⟨hp.2.1, hd_le⟩⟩, hnd⟩
    · rintro ⟨n₁, d₁⟩ _ ⟨n₂, d₂⟩ _ heq
      simp only [Prod.mk.injEq] at heq
      exact Sigma.ext heq.1 (heq_of_eq heq.2)
    · rintro ⟨n, d⟩ hp
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hp
      refine ⟨⟨n, d⟩, ?_, rfl⟩
      simp only [Finset.mem_sigma, Finset.mem_Icc]
      exact ⟨hp.1.1, ⟨hp.1.2.1, (Nat.le_div_iff_mul_le hp.1.1.1).mpr (mul_comm n d ▸ hp.2)⟩⟩
    · intro p _; rfl

/-! ### § III: Chebyshev's 30-periodic identity and alternating inequalities (pp. 371–374) -/

/-- **§ III (pp. 372–373):** Periodicity of Chebyshev's coefficients $A_n$ modulo $30$. -/
theorem coeffA_periodic (n : ℕ) : coeffA (n + 30) = coeffA n := by
  unfold coeffA
  have h30 : (30 ∣ n + 30) ↔ (30 ∣ n) := Nat.dvd_add_self_right
  have h2 : (2 ∣ n + 30) ↔ (2 ∣ n) := Nat.dvd_add_left (by decide : 2 ∣ 30)
  have h3 : (3 ∣ n + 30) ↔ (3 ∣ n) := Nat.dvd_add_left (by decide : 3 ∣ 30)
  have h5 : (5 ∣ n + 30) ↔ (5 ∣ n) := Nat.dvd_add_left (by decide : 5 ∣ 30)
  simp only [h30, h2, h3, h5]

private theorem sum_psi_div_mul {x : ℝ} (hx : 0 ≤ x) {d N : ℕ} (hd : 0 < d) (hN : ⌊x⌋₊ ≤ N) :
    T (x / d) = ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then (1 : ℝ) else 0) * Chebyshev.psi (x / n) := by
  have hxd : 0 ≤ x / d := div_nonneg hx (Nat.cast_nonneg d)
  have hfl : ⌊x / d⌋₊ ≤ N / d := by
    rw [Nat.floor_div_natCast]
    exact Nat.div_le_div_right hN
  rw [T_eq_sum_psi hxd hfl]
  have hrhs : ∑ n ∈ Finset.Icc 1 N, (if d ∣ n then (1 : ℝ) else 0) * Chebyshev.psi (x / n) =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ∣ n), Chebyshev.psi (x / n) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    split_ifs <;> simp
  rw [hrhs]
  refine Finset.sum_bij (fun k _ ↦ d * k) ?_ ?_ ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk
    simp only [Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨Nat.mul_pos hd hk.1, (Nat.mul_le_mul_left d hk.2).trans (Nat.mul_div_le N d)⟩,
      dvd_mul_right d k⟩
  · intro k₁ _ k₂ _ heq
    exact Nat.eq_of_mul_eq_mul_left hd heq
  · intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨k, rfl⟩ := hn.2
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_Icc]
    have hk_pos : 1 ≤ k := by
      by_contra h
      have h0 : k = 0 := by omega
      rw [h0, mul_zero] at hn
      omega
    exact ⟨hk_pos, (Nat.le_div_iff_mul_le hd).mpr (mul_comm d k ▸ hn.1.2)⟩
  · intro k _
    simp only [div_div, Nat.cast_mul]

/-- **§ III, Eq. (4) (p. 372):** Chebyshev's exact linear combination identity
$T(x) + T(x/30) - T(x/2) - T(x/3) - T(x/5) = \sum_{n=1}^{N} A_n \psi(x / n)$. -/
theorem T_combination_eq_sum_coeffA_psi {x : ℝ} (hx : 0 ≤ x) {N : ℕ} (hN : ⌊x⌋₊ ≤ N) :
    T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) =
      ∑ n ∈ Finset.Icc 1 N, (coeffA n : ℝ) * Chebyshev.psi (x / n) := by
  have h1 := T_eq_sum_psi hx hN
  have h30 := sum_psi_div_mul hx (d := 30) (by norm_num) hN
  have h2 := sum_psi_div_mul hx (d := 2) (by norm_num) hN
  have h3 := sum_psi_div_mul hx (d := 3) (by norm_num) hN
  have h5 := sum_psi_div_mul hx (d := 5) (by norm_num) hN
  simp only [Nat.cast_ofNat] at h30 h2 h3 h5
  rw [h1, h30, h2, h3, h5]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  unfold coeffA
  push_cast
  split_ifs <;> ring

private theorem coeffA_mod30 (m : ℕ) :
    (coeffA (30 * m + 1) = 1 ∧ coeffA (30 * m + 2) = 0 ∧ coeffA (30 * m + 3) = 0 ∧
     coeffA (30 * m + 4) = 0 ∧ coeffA (30 * m + 5) = 0 ∧ coeffA (30 * m + 6) = -1 ∧
     coeffA (30 * m + 7) = 1 ∧ coeffA (30 * m + 8) = 0 ∧ coeffA (30 * m + 9) = 0 ∧
     coeffA (30 * m + 10) = -1 ∧ coeffA (30 * m + 11) = 1 ∧ coeffA (30 * m + 12) = -1 ∧
     coeffA (30 * m + 13) = 1 ∧ coeffA (30 * m + 14) = 0 ∧ coeffA (30 * m + 15) = -1) ∧
    (coeffA (30 * m + 16) = 0 ∧ coeffA (30 * m + 17) = 1 ∧ coeffA (30 * m + 18) = -1 ∧
     coeffA (30 * m + 19) = 1 ∧ coeffA (30 * m + 20) = -1 ∧ coeffA (30 * m + 21) = 0 ∧
     coeffA (30 * m + 22) = 0 ∧ coeffA (30 * m + 23) = 1 ∧ coeffA (30 * m + 24) = -1 ∧
     coeffA (30 * m + 25) = 0 ∧ coeffA (30 * m + 26) = 0 ∧ coeffA (30 * m + 27) = 0 ∧
     coeffA (30 * m + 28) = 0 ∧ coeffA (30 * m + 29) = 1 ∧ coeffA (30 * m + 30) = -1) := by
  induction m with
  | zero =>
    constructor <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide
  | succ m ih =>
    have hshift (r : ℕ) : coeffA (30 * (m + 1) + r) = coeffA (30 * m + r) := by
      rw [show 30 * (m + 1) + r = (30 * m + r) + 30 by ring, coeffA_periodic]
    simp only [hshift]
    exact ih

private theorem psi_div_antitone {x : ℝ} (hx : 0 ≤ x) {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    Chebyshev.psi (x / b) ≤ Chebyshev.psi (x / a) := by
  apply Chebyshev.psi_mono
  exact div_le_div_of_nonneg_left hx (by exact_mod_cast ha) (by exact_mod_cast hab)

private theorem block_sum_eq (x : ℝ) (m : ℕ) :
    ∑ k ∈ Finset.Icc (30 * m + 1) (30 * m + 30), (coeffA k : ℝ) * Chebyshev.psi (x / k) =
      Chebyshev.psi (x / (30 * m + 1 : ℕ)) - Chebyshev.psi (x / (30 * m + 6 : ℕ))
      + Chebyshev.psi (x / (30 * m + 7 : ℕ)) - Chebyshev.psi (x / (30 * m + 10 : ℕ))
      + Chebyshev.psi (x / (30 * m + 11 : ℕ)) - Chebyshev.psi (x / (30 * m + 12 : ℕ))
      + Chebyshev.psi (x / (30 * m + 13 : ℕ)) - Chebyshev.psi (x / (30 * m + 15 : ℕ))
      + Chebyshev.psi (x / (30 * m + 17 : ℕ)) - Chebyshev.psi (x / (30 * m + 18 : ℕ))
      + Chebyshev.psi (x / (30 * m + 19 : ℕ)) - Chebyshev.psi (x / (30 * m + 20 : ℕ))
      + Chebyshev.psi (x / (30 * m + 23 : ℕ)) - Chebyshev.psi (x / (30 * m + 24 : ℕ))
      + Chebyshev.psi (x / (30 * m + 29 : ℕ)) - Chebyshev.psi (x / (30 * m + 30 : ℕ)) := by
  have hIcc : Finset.Icc (30 * m + 1) (30 * m + 30) =
      (Finset.range 30).image (fun r ↦ 30 * m + (r + 1)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - (30 * m + 1), by omega, by omega⟩
    · rintro ⟨r, hr, rfl⟩; omega
  rw [hIcc, Finset.sum_image (fun a _ b _ h ↦ by omega)]
  have h := coeffA_mod30 m
  rcases h with ⟨⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15⟩,
    ⟨c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30⟩⟩
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
  simp only [c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15,
    c16, c17, c18, c19, c20, c21, c22, c23, c24, c25, c26, c27, c28, c29, c30]
  norm_num
  ring

private theorem block_sum_nonneg {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ ∑ k ∈ Finset.Icc (30 * m + 1) (30 * m + 30), (coeffA k : ℝ) * Chebyshev.psi (x / k) := by
  rw [block_sum_eq]
  have h1 := psi_div_antitone hx (a := 30 * m + 1) (b := 30 * m + 6) (by omega) (by omega)
  have h2 := psi_div_antitone hx (a := 30 * m + 7) (b := 30 * m + 10) (by omega) (by omega)
  have h3 := psi_div_antitone hx (a := 30 * m + 11) (b := 30 * m + 12) (by omega) (by omega)
  have h4 := psi_div_antitone hx (a := 30 * m + 13) (b := 30 * m + 15) (by omega) (by omega)
  have h5 := psi_div_antitone hx (a := 30 * m + 17) (b := 30 * m + 18) (by omega) (by omega)
  have h6 := psi_div_antitone hx (a := 30 * m + 19) (b := 30 * m + 20) (by omega) (by omega)
  have h7 := psi_div_antitone hx (a := 30 * m + 23) (b := 30 * m + 24) (by omega) (by omega)
  have h8 := psi_div_antitone hx (a := 30 * m + 29) (b := 30 * m + 30) (by omega) (by omega)
  linarith

private theorem block_sum_le_first_sub_last {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑ k ∈ Finset.Icc (30 * m + 1) (30 * m + 30), (coeffA k : ℝ) * Chebyshev.psi (x / k) ≤
      Chebyshev.psi (x / (30 * m + 1 : ℕ)) - Chebyshev.psi (x / (30 * m + 30 : ℕ)) := by
  rw [block_sum_eq]
  have h1 := psi_div_antitone hx (a := 30 * m + 6) (b := 30 * m + 7) (by omega) (by omega)
  have h2 := psi_div_antitone hx (a := 30 * m + 10) (b := 30 * m + 11) (by omega) (by omega)
  have h3 := psi_div_antitone hx (a := 30 * m + 12) (b := 30 * m + 13) (by omega) (by omega)
  have h4 := psi_div_antitone hx (a := 30 * m + 15) (b := 30 * m + 17) (by omega) (by omega)
  have h5 := psi_div_antitone hx (a := 30 * m + 18) (b := 30 * m + 19) (by omega) (by omega)
  have h6 := psi_div_antitone hx (a := 30 * m + 20) (b := 30 * m + 23) (by omega) (by omega)
  have h7 := psi_div_antitone hx (a := 30 * m + 24) (b := 30 * m + 29) (by omega) (by omega)
  linarith

private theorem sum_Icc_blocks (f : ℕ → ℝ) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 (30 * (M + 1)), f k =
      ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.Icc (30 * m + 1) (30 * m + 30), f k := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Finset.sum_range_succ, ← ih]
    have hunion : Finset.Icc 1 (30 * (M + 2)) =
        Finset.Icc 1 (30 * (M + 1)) ∪ Finset.Icc (30 * (M + 1) + 1) (30 * (M + 1) + 30) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (30 * (M + 1)))
        (Finset.Icc (30 * (M + 1) + 1) (30 * (M + 1) + 30)) := by
      rw [Finset.disjoint_left]; intro k h1 h2
      simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hunion, Finset.sum_union hdisj]

/-- **§ III (p. 374):** Chebyshev's two-sided inequalities relating $\psi(x)$ to the
$30$-combination:
$\psi(x) - \psi(x/6) \le T(x) + T(x/30) - T(x/2) - T(x/3) - T(x/5) \le \psi(x)$. -/
theorem T_combination_bounds_psi {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) ≤
      T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) ∧
    T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) ≤ Chebyshev.psi x := by
  set M := ⌊x⌋₊
  have hN : ⌊x⌋₊ ≤ 30 * (M + 1) := by omega
  rw [T_combination_eq_sum_coeffA_psi hx hN, sum_Icc_blocks]
  constructor
  · rw [Finset.sum_range_succ']
    have h0 : Chebyshev.psi x - Chebyshev.psi (x / 6) ≤
        ∑ k ∈ Finset.Icc (30 * 0 + 1) (30 * 0 + 30),
          (coeffA k : ℝ) * Chebyshev.psi (x / k) := by
      rw [block_sum_eq]
      have h2 := psi_div_antitone hx (a := 7) (b := 10) (by omega) (by omega)
      have h3 := psi_div_antitone hx (a := 11) (b := 12) (by omega) (by omega)
      have h4 := psi_div_antitone hx (a := 13) (b := 15) (by omega) (by omega)
      have h5 := psi_div_antitone hx (a := 17) (b := 18) (by omega) (by omega)
      have h6 := psi_div_antitone hx (a := 19) (b := 20) (by omega) (by omega)
      have h7 := psi_div_antitone hx (a := 23) (b := 24) (by omega) (by omega)
      have h8 := psi_div_antitone hx (a := 29) (b := 30) (by omega) (by omega)
      simp only [mul_zero, zero_add, Nat.cast_one, div_one, Nat.cast_ofNat] at *
      linarith
    have hrest : 0 ≤ ∑ k ∈ Finset.range M,
        ∑ j ∈ Finset.Icc (30 * (k + 1) + 1) (30 * (k + 1) + 30),
          (coeffA j : ℝ) * Chebyshev.psi (x / j) :=
      Finset.sum_nonneg fun k _ ↦ block_sum_nonneg hx (k + 1)
    linarith
  · have hbound : ∀ K : ℕ, ∑ m ∈ Finset.range (K + 1),
        ∑ k ∈ Finset.Icc (30 * m + 1) (30 * m + 30), (coeffA k : ℝ) * Chebyshev.psi (x / k) ≤
        Chebyshev.psi x - Chebyshev.psi (x / (30 * K + 30 : ℕ)) := by
      intro K
      induction K with
      | zero =>
        simp only [Finset.range_one, Finset.sum_singleton, mul_zero, zero_add]
        have h := block_sum_le_first_sub_last hx 0
        simp only [mul_zero, zero_add, Nat.cast_one, div_one] at h
        exact h
      | succ K ih =>
        rw [Finset.sum_range_succ]
        have hstep := block_sum_le_first_sub_last hx (K + 1)
        have hlink := psi_div_antitone hx (a := 30 * K + 30) (b := 30 * (K + 1) + 1)
          (by omega) (by omega)
        linarith
    have hlast : 0 ≤ Chebyshev.psi (x / (30 * M + 30 : ℕ)) := Chebyshev.psi_nonneg _
    linarith [hbound M]

/-! ### § IV: Stirling bounds, Chebyshev's constant $A$, and 30-combination bounds (pp. 374–376) -/

private theorem log_stirlingSeq_le_log_sqrt_pi_add {a : ℕ} (ha : 1 ≤ a) :
    Real.log (Stirling.stirlingSeq a) ≤ Real.log (Real.sqrt Real.pi) + 1 / (12 * (a : ℝ)) := by
  have hstep : ∀ k : ℕ,
      Real.log (Stirling.stirlingSeq (a + k)) - Real.log (Stirling.stirlingSeq (a + (k + 1))) ≤
        1 / (12 * ((a + k : ℕ) : ℝ)) - 1 / (12 * ((a + (k + 1) : ℕ) : ℝ)) := by
    intro k
    have h1 := Stirling.log_stirlingSeq_sdiff_le (a + k)
    have hak : (0 : ℝ) < (a + k : ℕ) := by exact_mod_cast (show 0 < a + k by omega)
    have hak1 : (0 : ℝ) < (a + k + 1 : ℕ) := by exact_mod_cast (show 0 < a + k + 1 by omega)
    have heq : 1 / (12 * ((a + k : ℕ) : ℝ) * (((a + k : ℕ) : ℝ) + 1)) =
        1 / (12 * ((a + k : ℕ) : ℝ)) - 1 / (12 * ((a + (k + 1) : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    have hidx : a + (k + 1) = a + k + 1 := by omega
    rw [hidx] at heq ⊢
    linarith [heq, h1]
  have htel : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq a) - Real.log (Stirling.stirlingSeq (a + m)) ≤
        1 / (12 * (a : ℝ)) - 1 / (12 * ((a + m : ℕ) : ℝ)) := by
    intro m
    have hsum := Finset.sum_le_sum (s := Finset.range m) fun k _ ↦ hstep k
    rw [Finset.sum_range_sub' (fun k ↦ Real.log (Stirling.stirlingSeq (a + k))) m,
        Finset.sum_range_sub' (fun k ↦ 1 / (12 * ((a + k : ℕ) : ℝ))) m] at hsum
    simpa only [add_zero] using hsum
  have hle_m : ∀ m : ℕ,
      Real.log (Stirling.stirlingSeq a) - 1 / (12 * (a : ℝ)) ≤
        Real.log (Stirling.stirlingSeq (a + m)) := by
    intro m
    have hm := htel m
    have hpos : (0 : ℝ) ≤ 1 / (12 * ((a + m : ℕ) : ℝ)) := by positivity
    linarith
  have htend : Tendsto (fun m : ℕ ↦ Real.log (Stirling.stirlingSeq (a + m))) atTop
      (𝓝 (Real.log (Real.sqrt Real.pi))) := by
    have hshift : Tendsto (fun m : ℕ ↦ a + m) atTop atTop := by
      simpa only [add_comm] using tendsto_add_atTop_nat a
    have h1 : Tendsto (fun m : ℕ ↦ Stirling.stirlingSeq (a + m)) atTop (𝓝 (Real.sqrt Real.pi)) :=
      Stirling.tendsto_stirlingSeq_sqrt_pi.comp hshift
    exact (Real.continuousAt_log (Real.sqrt_pos.mpr Real.pi_pos).ne').tendsto.comp h1
  have hlim : Real.log (Stirling.stirlingSeq a) - 1 / (12 * (a : ℝ)) ≤
      Real.log (Real.sqrt Real.pi) :=
    ge_of_tendsto' htend hle_m
  linarith

private theorem log_factorial_le_stirling {a : ℕ} (ha : 1 ≤ a) :
    Real.log (a ! : ℝ) ≤
      Real.log (Real.sqrt (2 * Real.pi)) + a * Real.log a - a + Real.log a / 2
        + 1 / (12 * (a : ℝ)) := by
  have h := log_stirlingSeq_le_log_sqrt_pi_add ha
  rw [Stirling.log_stirlingSeq_formula] at h
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have hlog2a : Real.log (2 * (a : ℝ)) = Real.log 2 + Real.log a :=
    Real.log_mul two_ne_zero ha_pos.ne'
  have hlogae : Real.log ((a : ℝ) / Real.exp 1) = Real.log a - 1 := by
    rw [Real.log_div ha_pos.ne' (Real.exp_ne_zero 1), Real.log_exp]
  have hlog2pi : Real.log (Real.sqrt (2 * Real.pi)) =
      Real.log 2 / 2 + Real.log (Real.sqrt Real.pi) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.log_mul (Real.sqrt_pos.mpr two_pos).ne' (Real.sqrt_pos.mpr Real.pi_pos).ne',
        Real.log_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hlog2a, hlogae] at h
  linarith

private theorem log_factorial_ge_stirling (a : ℕ) :
    Real.log (Real.sqrt (2 * Real.pi)) + ((a + 1 : ℕ) : ℝ) * Real.log (a + 1 : ℕ) - (a + 1 : ℕ)
      - Real.log (a + 1 : ℕ) / 2 ≤ Real.log (a ! : ℝ) := by
  have h := Stirling.le_log_factorial_stirling (n := a + 1) (Nat.succ_ne_zero a)
  rw [Nat.factorial_succ, Nat.cast_mul,
      Real.log_mul (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a))] at h
  have hlog2pi : Real.log (Real.sqrt (2 * Real.pi)) = Real.log (2 * Real.pi) / 2 :=
    Real.log_sqrt (by positivity)
  linarith

private theorem upper_stirling_mono {a x : ℝ} (ha : 1 ≤ a) (hax : a ≤ x) :
    a * Real.log a - a + Real.log a / 2 ≤ x * Real.log x - x + Real.log x / 2 := by
  let g : ℝ → ℝ := fun t ↦ t * Real.log t - t + Real.log t / 2
  have hderiv : ∀ t ∈ Set.Ici (1 : ℝ), HasDerivAt g (Real.log t + 1 / (2 * t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [Set.mem_Ici.mp ht]
    have h1 : HasDerivAt (fun t ↦ t * Real.log t) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have h2 : HasDerivAt (fun t ↦ Real.log t / 2) (t⁻¹ / 2) t :=
      (Real.hasDerivAt_log ht0).div_const 2
    have h3 : HasDerivAt g (1 * Real.log t + t * t⁻¹ - 1 + t⁻¹ / 2) t :=
      (h1.sub (hasDerivAt_id t)).add h2
    convert h3 using 1
    field_simp
    ring
  have hmono : MonotoneOn g (Set.Ici 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      have ht_gt : (1 : ℝ) < t := ht
      rw [(hderiv t ht_gt.le).deriv]
      have hlog : 0 ≤ Real.log t := Real.log_nonneg ht_gt.le
      have hinv : 0 ≤ 1 / (2 * t) := by positivity
      linarith
  exact hmono ha (ha.trans hax) hax

private theorem lower_stirling_le {a : ℕ} {x : ℝ} (ha : 1 ≤ a) (hax : (a : ℝ) ≤ x)
    (hxa : x < (a : ℝ) + 1) :
    x * Real.log x - x - Real.log x / 2 ≤
      ((a + 1 : ℕ) : ℝ) * Real.log (a + 1 : ℕ) - (a + 1 : ℕ) - Real.log (a + 1 : ℕ) / 2 := by
  let g : ℝ → ℝ := fun t ↦ t * Real.log t - t - Real.log t / 2
  have hderiv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt g (Real.log t - 1 / (2 * t)) t := by
    intro t ht
    have ht0 : t ≠ 0 := (Set.mem_Ioi.mp ht).ne'
    have h1 : HasDerivAt (fun t ↦ t * Real.log t) (1 * Real.log t + t * t⁻¹) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_log ht0)
    have h2 : HasDerivAt (fun t ↦ Real.log t / 2) (t⁻¹ / 2) t :=
      (Real.hasDerivAt_log ht0).div_const 2
    have h3 : HasDerivAt g (1 * Real.log t + t * t⁻¹ - 1 - t⁻¹ / 2) t :=
      (h1.sub (hasDerivAt_id t)).sub h2
    convert h3 using 1
    field_simp
    ring
  have hderiv2 : ∀ t ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (deriv g) (t⁻¹ + 1 / (2 * t ^ 2)) t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have ht0 : t ≠ 0 := ht_pos.ne'
    have hfd : deriv g =ᶠ[𝓝 t] fun s ↦ Real.log s - 1 / (2 * s) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact (hderiv s hs).deriv
    have h1 := Real.hasDerivAt_log ht0
    have h2 : HasDerivAt (fun s ↦ 1 / (2 * s)) (-(1 / (2 * t ^ 2))) t := by
      have := ((hasDerivAt_id t).const_mul 2).inv (by positivity : 2 * t ≠ 0)
      convert this using 1
      · ext s; simp [one_div]
      · simp only [id_eq]; field_simp [ht0]
    have hd2 : HasDerivAt (fun s ↦ Real.log s - 1 / (2 * s)) (t⁻¹ + 1 / (2 * t ^ 2)) t := by
      convert h1.sub h2 using 1; ring
    exact hd2.congr_of_eventuallyEq hfd
  have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) g := by
    apply convexOn_of_deriv2_nonneg (convex_Ioi 0)
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      exact (hderiv2 t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioi] at ht
      have ht_pos : 0 < t := ht
      rw [Function.iterate_succ_apply', Function.iterate_one, (hderiv2 t ht_pos).deriv]
      positivity
  have ha_pos : (0 : ℝ) < a := by exact_mod_cast ha
  have ha1_pos : (0 : ℝ) < (a : ℝ) + 1 := by linarith
  have ht0 : 0 ≤ (a : ℝ) + 1 - x := by linarith
  have ht1 : 0 ≤ x - a := by linarith
  have htsum : ((a : ℝ) + 1 - x) + (x - a) = 1 := by ring
  have hcomb : ((a : ℝ) + 1 - x) • (a : ℝ) + (x - a) • ((a : ℝ) + 1) = x := by
    simp only [smul_eq_mul]; ring
  have hle_max : g x ≤ max (g a) (g ((a : ℝ) + 1)) := by
    have hcx := hconv.2 ha_pos ha1_pos ht0 ht1 htsum
    rw [hcomb] at hcx
    simp only [smul_eq_mul] at hcx
    have h1 : ((a : ℝ) + 1 - x) * g a ≤
        ((a : ℝ) + 1 - x) * max (g a) (g ((a : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) ht0
    have h2 : (x - a) * g ((a : ℝ) + 1) ≤
        (x - a) * max (g a) (g ((a : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) ht1
    linarith
  have hga_le : g a ≤ g ((a : ℝ) + 1) := by
    by_cases ha1 : a = 1
    · subst ha1
      simp only [g, Nat.cast_one, Real.log_one, mul_zero, zero_sub, zero_div, sub_zero]
      have hlog2 := Real.log_two_gt_d9
      norm_num at *
      linarith
    · have ha2 : (2 : ℝ) ≤ a := by exact_mod_cast (show 2 ≤ a by omega)
      have hmono2 : MonotoneOn g (Set.Ici (2 : ℝ)) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 2)
        · exact fun t ht ↦ (hderiv t (lt_of_lt_of_le two_pos ht)).continuousAt.continuousWithinAt
        · intro t ht
          have ht2 : (2 : ℝ) ≤ t := interior_subset ht
          exact (hderiv t (lt_of_lt_of_le two_pos ht2)).differentiableAt.differentiableWithinAt
        · intro t ht
          rw [interior_Ici] at ht
          have ht2 : (2 : ℝ) < t := ht
          rw [(hderiv t (by linarith : (0 : ℝ) < t)).deriv]
          have hlog : Real.log 2 ≤ Real.log t := Real.log_le_log two_pos ht2.le
          have hinv : 1 / (2 * t) ≤ 1 / 4 := by
            rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
          linarith [Real.log_two_gt_d9]
      exact hmono2 (Set.mem_Ici.mpr ha2) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  have hmax : max (g a) (g ((a : ℝ) + 1)) = g ((a : ℝ) + 1) := max_eq_right hga_le
  rw [hmax] at hle_max
  simpa only [g, Nat.cast_add, Nat.cast_one] using hle_max

/-- **§ IV (p. 374):** Chebyshev's Stirling bounds on $T(x)$ for all $x \ge 1$:
$\log\sqrt{2\pi} + x\log x - x - \frac{1}{2}\log x \le T(x)
\le \log\sqrt{2\pi} + x\log x - x + \frac{1}{2}\log x + \frac{1}{12}$. -/
theorem T_stirling_bounds {x : ℝ} (hx : 1 ≤ x) :
    Real.log (Real.sqrt (2 * Real.pi)) + x * Real.log x - x - Real.log x / 2 ≤ T x ∧
    T x ≤ Real.log (Real.sqrt (2 * Real.pi)) + x * Real.log x - x + Real.log x / 2 + 1 / 12 := by
  have ha : 1 ≤ ⌊x⌋₊ := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
  have hax : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hxa : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  constructor
  · have h1 := lower_stirling_le ha hax hxa
    have h2 := log_factorial_ge_stirling ⌊x⌋₊
    unfold T
    linarith
  · have h1 := log_factorial_le_stirling ha
    have h2 := upper_stirling_mono (by exact_mod_cast ha) hax
    have h3 : 1 / (12 * (⌊x⌋₊ : ℝ)) ≤ 1 / 12 := by
      have : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast ha
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    unfold T
    linarith

/-- **§ IV, Eq. (5) (p. 376):** Chebyshev's constant expressed as a single logarithm:
$A = \log\frac{2^{1/2} 3^{1/3} 5^{1/5}}{30^{1/30}}$. -/
theorem chebyshevA_eq_log :
    chebyshevA =
      Real.log (2 ^ ((1 : ℝ) / 2) * 3 ^ ((1 : ℝ) / 3) * 5 ^ ((1 : ℝ) / 5)
        / 30 ^ ((1 : ℝ) / 30)) := by
  unfold chebyshevA
  rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_rpow two_pos, Real.log_rpow (by norm_num),
      Real.log_rpow (by norm_num), Real.log_rpow (by norm_num)]
  ring

private theorem chebyshevA_eq_lincomb :
    chebyshevA =
      (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 := by
  unfold chebyshevA
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  rw [h30]
  ring

/-- **§ IV, Eq. (5) (p. 376):** Numerical enclosure $0.92129202 < A < 0.92129203$. -/
theorem chebyshevA_bounds : (0.92129202 : ℝ) < chebyshevA ∧ chebyshevA < 0.92129203 := by
  rw [chebyshevA_eq_lincomb]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  constructor <;> linarith

private theorem chebyshevA_pos : 0 < chebyshevA :=
  lt_trans (by norm_num) chebyshevA_bounds.1

private theorem exp_chebyshevA_bounds :
    (5 / 2 : ℝ) < Real.exp chebyshevA ∧ Real.exp chebyshevA < 13 / 5 := by
  have hpow : (Real.exp chebyshevA) ^ 30 = (2 ^ 14 * 3 ^ 9 * 5 ^ 5 : ℝ) := by
    rw [← Real.exp_nat_mul, chebyshevA_eq_lincomb]
    have hmul : (30 : ℕ) * ((7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3
        + (1 / 6 : ℝ) * Real.log 5) =
        14 * Real.log 2 + 9 * Real.log 3 + 5 * Real.log 5 := by push_cast; ring
    rw [hmul, Real.exp_add, Real.exp_add]
    have he (k : ℕ) {a : ℝ} (ha : 0 < a) : Real.exp ((k : ℝ) * Real.log a) = a ^ k := by
      rw [← Real.log_pow, Real.exp_log (pow_pos ha k)]
    rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
        show (9 : ℝ) = ((9 : ℕ) : ℝ) by norm_num,
        show (5 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
        he 14 two_pos, he 9 (by norm_num), he 5 (by norm_num)]
  constructor
  · by_contra h
    push Not at h
    have h30 := pow_le_pow_left₀ (Real.exp_pos _).le h 30
    rw [hpow] at h30
    norm_num at h30
  · by_contra h
    push Not at h
    have h30 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 13 / 5) h 30
    rw [hpow] at h30
    norm_num at h30

/-- **§ IV (pp. 375–376):** Sharp Stirling-derived bounds on the $30$-combination for $x \ge 30$. -/
theorem T_combination_bounds_large {x : ℝ} (hx : 30 ≤ x) :
    chebyshevA * x - (5 / 2) * Real.log x + Real.log (450 / Real.pi) / 2 - 3 / 12 ≤
      T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) ∧
    T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) ≤
      chebyshevA * x + (5 / 2) * Real.log x - Real.log (1800 * Real.pi) / 2 + 2 / 12 := by
  have hx0 : 0 < x := by linarith
  have h1 := T_stirling_bounds (x := x) (by linarith)
  have h30 := T_stirling_bounds (x := x / 30) (by linarith)
  have h2 := T_stirling_bounds (x := x / 2) (by linarith)
  have h3 := T_stirling_bounds (x := x / 3) (by linarith)
  have h5 := T_stirling_bounds (x := x / 5) (by linarith)
  rw [Real.log_div hx0.ne' (by norm_num : (30 : ℝ) ≠ 0)] at h30
  rw [Real.log_div hx0.ne' (by norm_num : (2 : ℝ) ≠ 0)] at h2
  rw [Real.log_div hx0.ne' (by norm_num : (3 : ℝ) ≠ 0)] at h3
  rw [Real.log_div hx0.ne' (by norm_num : (5 : ℝ) ≠ 0)] at h5
  have hlog30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  have hlog_sqrt : Real.log (Real.sqrt (2 * Real.pi)) = (Real.log 2 + Real.log Real.pi) / 2 := by
    rw [Real.log_sqrt (by positivity), Real.log_mul two_ne_zero Real.pi_pos.ne']
  have hlog1800 : Real.log (1800 * Real.pi) = 2 * Real.log 30 + Real.log 2 + Real.log Real.pi := by
    rw [show (1800 * Real.pi : ℝ) = 30 ^ 2 * (2 * Real.pi) by ring,
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_mul two_ne_zero Real.pi_pos.ne']
    push_cast; ring
  have hlog450 : Real.log (450 / Real.pi) = 2 * Real.log 30 - Real.log 2 - Real.log Real.pi := by
    rw [show (450 / Real.pi : ℝ) = 30 ^ 2 / (2 * Real.pi) by ring,
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_mul two_ne_zero Real.pi_pos.ne']
    push_cast; ring
  unfold chebyshevA
  constructor <;> linarith [h1.1, h1.2, h30.1, h30.2, h2.1, h2.2, h3.1, h3.2, h5.1, h5.2]

private theorem small_upper_nat_check :
    ∀ n : Fin 30, 1 ≤ n.1 →
      ((n.1)! * 2 ^ n.1) ^ 2 < ((n.1 / 2)! * (n.1 / 3)! * (n.1 / 5)! * 5 ^ n.1) ^ 2 * n.1 ^ 5 := by
  decide

private theorem small_lower_nat_check_left :
    ∀ n : Fin 30, 1 ≤ n.1 →
      (37 * 13 ^ n.1 * (n.1 / 2)! * (n.1 / 3)! * (n.1 / 5)!) ^ 2 <
        (100 * 5 ^ n.1 * (n.1)!) ^ 2 * n.1 ^ 5 := by
  decide

private theorem small_lower_nat_check_right :
    ∀ n : Fin 30, 1 ≤ n.1 →
      (37 * 13 ^ (n.1 + 1) * (n.1 / 2)! * (n.1 / 3)! * (n.1 / 5)!) ^ 2 <
        (100 * 5 ^ (n.1 + 1) * (n.1)!) ^ 2 * (n.1 + 1) ^ 5 := by
  decide

private theorem T_comb_eq_log_ratio {x : ℝ} (hx30 : x < 30) :
    T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) =
      Real.log ((⌊x⌋₊ ! : ℝ) / (((⌊x⌋₊ / 2)! * (⌊x⌋₊ / 3)! * (⌊x⌋₊ / 5)! : ℕ) : ℝ)) := by
  have hT30 : T (x / 30) = 0 := T_eq_zero_of_lt_two (by linarith)
  rw [hT30, add_zero]
  unfold T
  rw [Nat.floor_div_ofNat, Nat.floor_div_ofNat, Nat.floor_div_ofNat]
  have hp2 : ((⌊x⌋₊ / 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp3 : ((⌊x⌋₊ / 3)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp5 : ((⌊x⌋₊ / 5)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpn : (⌊x⌋₊ ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  rw [Real.log_div hpn (by positivity),
      Real.log_mul (by positivity) hp5,
      Real.log_mul hp2 hp3]
  ring

/-- **§ IV (p. 376):** Chebyshev's simplified bounds on the $30$-combination for all $x \ge 1$:
$A x - \frac{5}{2}\log x - 1 < T(x) + T(x/30) - T(x/2) - T(x/3) - T(x/5)
< A x + \frac{5}{2}\log x$. -/
theorem T_combination_bounds {x : ℝ} (hx : 1 ≤ x) :
    chebyshevA * x - (5 / 2) * Real.log x - 1 <
      T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) ∧
    T x + T (x / 30) - T (x / 2) - T (x / 3) - T (x / 5) <
      chebyshevA * x + (5 / 2) * Real.log x := by
  by_cases hx30 : 30 ≤ x
  · obtain ⟨hlo, hup⟩ := T_combination_bounds_large hx30
    have hpi_gt := Real.pi_gt_three
    have hpi_lt := Real.pi_lt_four
    have hc1 : 0 < Real.log (450 / Real.pi) / 2 - 3 / 12 + 1 := by
      have : 1 < 450 / Real.pi := by rw [one_lt_div Real.pi_pos]; linarith
      have : 0 < Real.log (450 / Real.pi) := Real.log_pos this
      linarith
    have hc2 : 2 / 12 < Real.log (1800 * Real.pi) / 2 := by
      have h1800 : Real.exp 1 < 1800 * Real.pi := by linarith [Real.exp_one_lt_three]
      have : 1 < Real.log (1800 * Real.pi) := by
        rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) h1800
      linarith
    constructor <;> linarith
  · push Not at hx30
    set n := ⌊x⌋₊
    have hn1 : 1 ≤ n := (Nat.le_floor_iff (by linarith)).mpr (by exact_mod_cast hx)
    have hn30 : n < 30 := (Nat.floor_lt (by linarith)).mpr (by exact_mod_cast hx30)
    have hnx : (n : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hxn1 : x < (n : ℝ) + 1 := Nat.lt_floor_add_one x
    have hcomb := T_comb_eq_log_ratio hx30
    set D : ℝ := (((n / 2)! * (n / 3)! * (n / 5)! : ℕ) : ℝ)
    have hD_pos : 0 < D := by
      simp only [D]; exact_mod_cast (show 0 < (n / 2)! * (n / 3)! * (n / 5)! by positivity)
    have hfac_pos : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hexp_lo := exp_chebyshevA_bounds.1
    have hexp_hi := exp_chebyshevA_bounds.2
    have hexp_neg1 : Real.exp (-1) < 37 / 100 :=
      lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
    constructor
    · let g : ℝ → ℝ := fun t ↦ chebyshevA * t - (5 / 2) * Real.log t - 1
      have hconv : ConvexOn ℝ (Set.Ioi (0 : ℝ)) g := by
        have h1 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ chebyshevA * t) :=
          (convexOn_id (convex_Ioi 0)).smul chebyshevA_pos.le
        have h2 : ConvexOn ℝ (Set.Ioi (0 : ℝ)) (fun t ↦ -(5 / 2) * Real.log t) := by
          have :=
            (strictConcaveOn_log_Ioi.concaveOn.smul (show (0 : ℝ) ≤ 5 / 2 by norm_num)).neg
          convert this using 1; ext t; simp [smul_eq_mul]
        have h3 := (h1.add h2).add (convexOn_const (-1 : ℝ) (convex_Ioi 0))
        convert h3 using 1; ext t; simp only [Pi.add_apply, g]; ring
      have hg_end : ∀ m : ℕ, 1 ≤ m →
          (37 * 13 ^ m * (n / 2)! * (n / 3)! * (n / 5)!) ^ 2 <
            (100 * 5 ^ m * (n)!) ^ 2 * m ^ 5 →
          g m < Real.log ((n ! : ℝ) / D) := by
        intro m hm hnat
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
        rw [← Real.exp_lt_exp, Real.exp_log (div_pos hfac_pos hD_pos)]
        have hexp_g : Real.exp (g m) =
            Real.exp (-1) * (Real.exp chebyshevA) ^ m / (m : ℝ) ^ ((5 : ℝ) / 2) := by
          simp only [g]
          rw [show chebyshevA * m - (5 / 2) * Real.log m - 1 =
              (-1) + (m : ℕ) * chebyshevA - (5 / 2) * Real.log m by ring,
              Real.exp_sub, Real.exp_add, Real.exp_nat_mul,
              show (5 / 2 : ℝ) * Real.log m = Real.log ((m : ℝ) ^ ((5 : ℝ) / 2)) by
                rw [Real.log_rpow hm_pos],
              Real.exp_log (Real.rpow_pos_of_pos hm_pos _)]
        rw [hexp_g]
        have hsq_lt : (Real.exp (-1) * (Real.exp chebyshevA) ^ m) ^ 2 <
            ((n ! : ℝ) / D) ^ 2 * (m : ℝ) ^ 5 := by
          have h1 : Real.exp (-1) * (Real.exp chebyshevA) ^ m <
              (37 / 100 : ℝ) * (13 / 5 : ℝ) ^ m := by
            have hpow : (Real.exp chebyshevA) ^ m < (13 / 5 : ℝ) ^ m :=
              pow_lt_pow_left₀ hexp_hi (Real.exp_pos _).le (by omega)
            exact mul_lt_mul'' hexp_neg1 hpow (Real.exp_pos _).le (by positivity)
          have h2 : ((37 / 100 : ℝ) * (13 / 5 : ℝ) ^ m) ^ 2 <
              ((n ! : ℝ) / D) ^ 2 * (m : ℝ) ^ 5 := by
            have hcast : (((37 * 13 ^ m * (n / 2)! * (n / 3)! * (n / 5)!) ^ 2 : ℕ) : ℝ) <
                (((100 * 5 ^ m * (n)!) ^ 2 * m ^ 5 : ℕ) : ℝ) := by exact_mod_cast hnat
            have hD_eq : D = ((n / 2)! : ℝ) * ((n / 3)! : ℝ) * ((n / 5)! : ℝ) := by
              simp only [D]; push_cast; rfl
            have hscale : (0 : ℝ) < D ^ 2 * (100 * (5 : ℝ) ^ m) ^ 2 := by positivity
            rw [← mul_lt_mul_iff_right₀ hscale]
            have hL : ((37 / 100 : ℝ) * (13 / 5 : ℝ) ^ m) ^ 2 * (D ^ 2 * (100 * 5 ^ m) ^ 2) =
                (((37 * 13 ^ m * (n / 2)! * (n / 3)! * (n / 5)!) ^ 2 : ℕ) : ℝ) := by
              rw [hD_eq]; push_cast
              have h5 : ((13 / 5 : ℝ) ^ m * 5 ^ m) = 13 ^ m := by rw [← mul_pow]; norm_num
              calc ((37 / 100 : ℝ) * (13 / 5 : ℝ) ^ m) ^ 2 *
                    ((((n / 2)! : ℝ) * ((n / 3)! : ℝ) * ((n / 5)! : ℝ)) ^ 2 * (100 * 5 ^ m) ^ 2)
                  = (37 * ((13 / 5 : ℝ) ^ m * 5 ^ m) * ((n / 2)! : ℝ) * ((n / 3)! : ℝ)
                      * ((n / 5)! : ℝ)) ^ 2 := by ring
                _ = (37 * 13 ^ m * ((n / 2)! : ℝ) * ((n / 3)! : ℝ) * ((n / 5)! : ℝ)) ^ 2 := by
                      rw [h5]
            have hR : ((n ! : ℝ) / D) ^ 2 * (m : ℝ) ^ 5 * (D ^ 2 * (100 * 5 ^ m) ^ 2) =
                (((100 * 5 ^ m * (n)!) ^ 2 * m ^ 5 : ℕ) : ℝ) := by
              push_cast; field_simp [hD_pos.ne']
            linarith
          have hsq1 : (Real.exp (-1) * (Real.exp chebyshevA) ^ m) ^ 2 <
              ((37 / 100 : ℝ) * (13 / 5 : ℝ) ^ m) ^ 2 :=
            pow_lt_pow_left₀ h1 (by positivity) (by norm_num)
          exact hsq1.trans h2
        rw [div_lt_iff₀ (Real.rpow_pos_of_pos hm_pos _)]
        have hrpow_sq : ((m : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (m : ℝ) ^ 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
          norm_num
        have hsq_lt' : (Real.exp (-1) * (Real.exp chebyshevA) ^ m) ^ 2 <
            ((n ! : ℝ) / D * (m : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
          conv_rhs => rw [mul_pow, hrpow_sq]
          exact hsq_lt
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_lt'
      have hgn : g n < Real.log ((n ! : ℝ) / D) :=
        hg_end n hn1 (small_lower_nat_check_left ⟨n, hn30⟩ hn1)
      have hgn1 : g ((n + 1 : ℕ) : ℝ) < Real.log ((n ! : ℝ) / D) :=
        hg_end (n + 1) (by omega) (small_lower_nat_check_right ⟨n, hn30⟩ hn1)
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
      have ht0 : 0 ≤ (n : ℝ) + 1 - x := by linarith
      have ht1 : 0 ≤ x - n := by linarith
      have hcx := hconv.2 hn_pos hn1_pos ht0 ht1 (by ring)
      have hcomb_x : ((n : ℝ) + 1 - x) • (n : ℝ) + (x - n) • ((n : ℝ) + 1) = x := by
        simp only [smul_eq_mul]; ring
      rw [hcomb_x] at hcx
      simp only [smul_eq_mul] at hcx
      rw [Nat.cast_add, Nat.cast_one] at hgn1
      have hgx : g x < Real.log ((n ! : ℝ) / D) := by
        have hmax : max (g n) (g ((n : ℝ) + 1)) < Real.log ((n ! : ℝ) / D) := max_lt hgn hgn1
        have h1 : ((n : ℝ) + 1 - x) * g n ≤
            ((n : ℝ) + 1 - x) * max (g n) (g ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (le_max_left _ _) ht0
        have h2 : (x - n) * g ((n : ℝ) + 1) ≤
            (x - n) * max (g n) (g ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left (le_max_right _ _) ht1
        linarith
      rw [hcomb]
      exact hgx
    · rw [hcomb]
      have hmono : chebyshevA * n + (5 / 2) * Real.log n ≤
          chebyshevA * x + (5 / 2) * Real.log x := by
        have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
        have hlog : Real.log n ≤ Real.log x := Real.log_le_log hn_pos hnx
        have hlin : chebyshevA * n ≤ chebyshevA * x :=
          mul_le_mul_of_nonneg_left hnx chebyshevA_pos.le
        linarith
      suffices h : Real.log ((n ! : ℝ) / D) < chebyshevA * n + (5 / 2) * Real.log n from
        lt_of_lt_of_le h hmono
      have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
      rw [← Real.exp_lt_exp, Real.exp_log (div_pos hfac_pos hD_pos)]
      have hexp_rhs : Real.exp (chebyshevA * n + (5 / 2) * Real.log n) =
          (Real.exp chebyshevA) ^ n * (n : ℝ) ^ ((5 : ℝ) / 2) := by
        rw [Real.exp_add, mul_comm chebyshevA n, Real.exp_nat_mul,
            show (5 / 2 : ℝ) * Real.log n = Real.log ((n : ℝ) ^ ((5 : ℝ) / 2)) by
              rw [Real.log_rpow hn_pos],
            Real.exp_log (Real.rpow_pos_of_pos hn_pos _)]
      rw [hexp_rhs]
      have hnat := small_upper_nat_check ⟨n, hn30⟩ hn1
      have hsq : ((n ! : ℝ) / D) ^ 2 < ((5 / 2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ 5 := by
        have hcast : ((((n)! * 2 ^ n) ^ 2 : ℕ) : ℝ) <
            ((((n / 2)! * (n / 3)! * (n / 5)! * 5 ^ n) ^ 2 * n ^ 5 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        have hD_eq : D = ((n / 2)! : ℝ) * ((n / 3)! : ℝ) * ((n / 5)! : ℝ) := by
          simp only [D]; push_cast; rfl
        rw [div_pow, div_lt_iff₀ (pow_pos hD_pos 2)]
        have h2p : (0 : ℝ) < ((2 : ℝ) ^ n) ^ 2 := by positivity
        rw [← mul_lt_mul_iff_right₀ h2p]
        have hL : (n ! : ℝ) ^ 2 * ((2 : ℝ) ^ n) ^ 2 = ((((n)! * 2 ^ n) ^ 2 : ℕ) : ℝ) := by
          push_cast; ring
        have hR : ((5 / 2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ 5 * D ^ 2 * ((2 : ℝ) ^ n) ^ 2 =
            ((((n / 2)! * (n / 3)! * (n / 5)! * 5 ^ n) ^ 2 * n ^ 5 : ℕ) : ℝ) := by
          rw [hD_eq]; push_cast
          have h5 : ((5 / 2 : ℝ) ^ n * 2 ^ n) = 5 ^ n := by rw [← mul_pow]; norm_num
          calc ((5 / 2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ 5 *
                (((n / 2)! : ℝ) * ((n / 3)! : ℝ) * ((n / 5)! : ℝ)) ^ 2 * ((2 : ℝ) ^ n) ^ 2
              = (((n / 2)! : ℝ) * ((n / 3)! : ℝ) * ((n / 5)! : ℝ)
                  * ((5 / 2 : ℝ) ^ n * 2 ^ n)) ^ 2 * (n : ℝ) ^ 5 := by ring
            _ = (((n / 2)! : ℝ) * ((n / 3)! : ℝ) * ((n / 5)! : ℝ) * 5 ^ n) ^ 2 * (n : ℝ) ^ 5 := by
                  rw [h5]
        linarith
      have hpow_lt : (5 / 2 : ℝ) ^ n < (Real.exp chebyshevA) ^ n :=
        pow_lt_pow_left₀ hexp_lo (by norm_num) (by omega)
      have hsq2 : ((n ! : ℝ) / D) ^ 2 <
          ((Real.exp chebyshevA) ^ n * (n : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 := by
        have hrpow_sq : ((n : ℝ) ^ ((5 : ℝ) / 2)) ^ 2 = (n : ℝ) ^ 5 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]; norm_num
        rw [mul_pow, hrpow_sq]
        calc ((n ! : ℝ) / D) ^ 2 < ((5 / 2 : ℝ) ^ n) ^ 2 * (n : ℝ) ^ 5 := hsq
          _ ≤ ((Real.exp chebyshevA) ^ n) ^ 2 * (n : ℝ) ^ 5 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq2

/-! ### § V: Explicit linear bounds on $\psi(x)$ and $\theta(x)$ (pp. 377–379) -/

/-- **§ V (p. 377):** Chebyshev's explicit lower bound on $\psi(x)$ for all $x \ge 1$:
$A x - \frac{5}{2} \log x - 1 < \psi(x)$. -/
theorem psi_gt {x : ℝ} (hx : 1 ≤ x) :
    chebyshevA * x - (5 / 2) * Real.log x - 1 < Chebyshev.psi x :=
  lt_of_lt_of_le (T_combination_bounds hx).1 (T_combination_bounds_psi (by linarith)).2

/-- **§ V (p. 377):** Chebyshev's difference bound $\psi(x) - \psi(x/6) < A x + \frac{5}{2}\log x$
for all $x \ge 1$. -/
theorem psi_sub_psi_div_six_lt {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x - Chebyshev.psi (x / 6) < chebyshevA * x + (5 / 2) * Real.log x :=
  lt_of_le_of_lt (T_combination_bounds_psi (by linarith)).1 (T_combination_bounds hx).2

private noncomputable def auxF (x : ℝ) : ℝ :=
  (6 / 5 : ℝ) * chebyshevA * x + (5 / (4 * Real.log 6)) * (Real.log x) ^ 2 + (5 / 4) * Real.log x

private theorem auxF_sub_div_six {x : ℝ} (hx : 0 < x) :
    auxF x - auxF (x / 6) = chebyshevA * x + (5 / 2) * Real.log x := by
  unfold auxF
  have hlog6 : Real.log 6 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 6)).ne'
  rw [Real.log_div hx.ne' (by norm_num : (6 : ℝ) ≠ 0)]
  field_simp
  ring

private theorem neg_auxF_lt_one {z : ℝ} (hz1 : 1 / 6 ≤ z) :
    -auxF z < 1 := by
  unfold auxF
  have hlog6_pos : 0 < Real.log 6 := Real.log_pos (by norm_num : (1 : ℝ) < 6)
  have hlog6_lt : Real.log 6 < 2 := by
    have h : Real.log 6 = Real.log 2 + Real.log 3 := by
      rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  set u := -Real.log z
  have hsq : 0 ≤ (5 / (4 * Real.log 6)) * (u - Real.log 6 / 2) ^ 2 := by positivity
  have hquad : -(5 / (4 * Real.log 6)) * (Real.log z) ^ 2 - (5 / 4) * Real.log z ≤
      5 * Real.log 6 / 16 := by
    have hid : -(5 / (4 * Real.log 6)) * (Real.log z) ^ 2 - (5 / 4) * Real.log z =
        5 * Real.log 6 / 16 - (5 / (4 * Real.log 6)) * (u - Real.log 6 / 2) ^ 2 := by
      simp only [u]; field_simp; ring
    linarith
  have hAz : 0 < (6 / 5 : ℝ) * chebyshevA * z := by
    have := chebyshevA_pos; positivity
  linarith

/-- **§ V (p. 378):** Chebyshev's explicit upper bound on $\psi(x)$ for all $x \ge 1$:
$\psi(x) < \frac{6}{5} A x + \frac{5}{4\log 6} \log^2 x + \frac{5}{4}\log x + 1$. -/
theorem psi_lt {x : ℝ} (hx : 1 ≤ x) :
    Chebyshev.psi x <
      (6 / 5 : ℝ) * chebyshevA * x + (5 / (4 * Real.log 6)) * (Real.log x) ^ 2
        + (5 / 4) * Real.log x + 1 := by
  suffices h : Chebyshev.psi x - auxF x < 1 by unfold auxF at h; linarith
  obtain ⟨k, hk⟩ :=
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 6)).eventually_gt_atTop x).exists
  induction k generalizing x with
  | zero =>
    simp only [pow_zero] at hk
    linarith
  | succ k ih =>
    have hstep : Chebyshev.psi x - auxF x < Chebyshev.psi (x / 6) - auxF (x / 6) := by
      have h1 := psi_sub_psi_div_six_lt hx
      have h2 := auxF_sub_div_six (by linarith : 0 < x)
      linarith
    by_cases hx6 : 1 ≤ x / 6
    · have hk' : x / 6 < (6 : ℝ) ^ k := by
        rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 6)]
        rw [pow_succ] at hk
        linarith
      exact hstep.trans (ih hx6 hk')
    · push Not at hx6
      have hpsi0 : Chebyshev.psi (x / 6) = 0 := Chebyshev.psi_eq_zero_of_lt_two (by linarith)
      have hneg : -auxF (x / 6) < 1 := neg_auxF_lt_one (by linarith)
      linarith

/-- **§ V, Eq. (6) (p. 378):**
$\psi(x) - 2\psi(\sqrt{x}) \le \theta(x) \le \psi(x) - \psi(\sqrt{x})$ for all $x \ge 0$. -/
theorem theta_bounds_psi {x : ℝ} (hx : 0 ≤ x) :
    Chebyshev.psi x - 2 * Chebyshev.psi (Real.sqrt x) ≤ Chebyshev.theta x ∧
    Chebyshev.theta x ≤ Chebyshev.psi x - Chebyshev.psi (Real.sqrt x) := by
  set M := ⌊Real.log x / Real.log 2⌋₊ + 1
  have hN1 : ⌊Real.log x / Real.log 2⌋₊ ≤ 2 * M + 1 := by omega
  have hN2 : ⌊Real.log (Real.sqrt x) / Real.log 2⌋₊ ≤ M := by
    by_cases hx1 : x ≤ 1
    · have hsq : Real.sqrt x ≤ 1 := Real.sqrt_le_one.mpr hx1
      have hlog : Real.log (Real.sqrt x) ≤ 0 := Real.log_nonpos (Real.sqrt_nonneg x) hsq
      have hdiv : Real.log (Real.sqrt x) / Real.log 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hlog (Real.log_pos one_lt_two).le
      rw [Nat.floor_eq_zero.mpr (by linarith)]; omega
    · push Not at hx1
      have hlog : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt hx
      have hle : Real.log (Real.sqrt x) / Real.log 2 ≤ Real.log x / Real.log 2 := by
        rw [hlog, div_div]
        have hpos : 0 < Real.log x := Real.log_pos hx1
        have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
        rw [div_le_div_iff₀ (by positivity) hlog2]
        nlinarith
      exact (Nat.floor_mono hle).trans (by omega)
  have hpsi1 := Chebyshev.psi_eq_sum_theta' hx hN1
  have hpsi2 := Chebyshev.psi_eq_sum_theta' (Real.sqrt_nonneg x) hN2
  have hsqrt_pow : ∀ k : ℕ, 1 ≤ k →
      (Real.sqrt x) ^ ((1 : ℝ) / k) = x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ)) := by
    intro k _
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    congr 1; push_cast; ring
  have hpsi2' : Chebyshev.psi (Real.sqrt x) =
      ∑ k ∈ Finset.Icc 1 M, Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) := by
    rw [hpsi2]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hsqrt_pow k (Finset.mem_Icc.mp hk).1]
  have hsplit : ∑ n ∈ Finset.Icc 1 (2 * M + 1), Chebyshev.theta (x ^ ((1 : ℝ) / n)) =
      Chebyshev.theta x +
      ∑ k ∈ Finset.Icc 1 M,
        (Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) +
         Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)))) := by
    induction M with
    | zero => simp
    | succ M ih =>
      have h2m : 2 * (M + 1) + 1 = (2 * M + 1) + 1 + 1 := by omega
      rw [h2m, Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega),
          ih, Finset.sum_Icc_succ_top (by omega)]
      have he1 : (2 * M + 1) + 1 = 2 * (M + 1) := by omega
      rw [he1]
      ring
  have hpair_ge : ∀ k ∈ Finset.Icc 1 M,
      Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ))) ≤
        Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) := by
    intro k hk
    by_cases hx1 : x ≤ 1
    · have h1 : x ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one hx hx1 (by positivity)
      have h2 : x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ)) ≤ 1 :=
        Real.rpow_le_one hx hx1 (by positivity)
      rw [Chebyshev.theta_eq_zero_of_le_one h1, Chebyshev.theta_eq_zero_of_le_one h2]
    · push Not at hx1
      apply Chebyshev.theta_mono
      apply Real.rpow_le_rpow_of_exponent_le hx1.le
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      push_cast; linarith
  rw [hpsi1, hpsi2', hsplit]
  constructor
  · have hsum : ∑ k ∈ Finset.Icc 1 M,
        (Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) +
         Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)))) ≤
        2 * ∑ k ∈ Finset.Icc 1 M, Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk ↦ ?_
      linarith [hpair_ge k hk]
    linarith
  · have hsum : ∑ k ∈ Finset.Icc 1 M, Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) ≤
        ∑ k ∈ Finset.Icc 1 M,
          (Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k : ℕ) : ℝ))) +
           Chebyshev.theta (x ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)))) :=
      Finset.sum_le_sum fun k _ ↦ by
        linarith [Chebyshev.theta_nonneg (x ^ ((1 : ℝ) / ((2 * k + 1 : ℕ) : ℝ)))]
    linarith

/-- **§ V, Eq. (7) (p. 379):** Chebyshev's explicit bounds on $\theta(x)$ for all $x \ge 1$:
$\theta_2(x) < \theta(x) < \theta_1(x)$. -/
theorem theta_bounds_eq7 {x : ℝ} (hx : 1 ≤ x) :
    thetaLower x < Chebyshev.theta x ∧ Chebyshev.theta x < thetaUpper x := by
  have hsq1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hlog_sq : Real.log (Real.sqrt x) = Real.log x / 2 := Real.log_sqrt (by linarith)
  have hpsi_lo := psi_gt hx
  have hpsi_hi := psi_lt hx
  have hpsisq_lo := psi_gt hsq1
  have hpsisq_hi := psi_lt hsq1
  rw [hlog_sq] at hpsisq_lo hpsisq_hi
  obtain ⟨ht_lo, ht_hi⟩ := theta_bounds_psi (x := x) (by linarith)
  unfold thetaLower thetaUpper
  have h1 : (5 / (4 * Real.log 6)) * (Real.log x / 2) ^ 2 =
      (5 / (16 * Real.log 6)) * (Real.log x) ^ 2 := by ring
  have h2 : 2 * ((5 / (16 * Real.log 6)) * (Real.log x) ^ 2) =
      (5 / (8 * Real.log 6)) * (Real.log x) ^ 2 := by ring
  rw [h1] at hpsisq_hi
  constructor <;> linarith

/-! ### § VI: Primes in intervals and Bertrand's Postulate (pp. 379–382) -/

/-- **§ VI (pp. 380–381):** If $L > 1$, $k \ge 0$, and
$l = \frac{5}{6} L - 2\sqrt{L} - \frac{25 (\log L)^2}{16 \log 6 \cdot A}
- \frac{5}{6 A}\left(\frac{25}{4} + k\right)\log L - \frac{25}{6 A} \ge 1$,
then there are strictly more than $k$ primes in $(l, L]$. -/
theorem card_primes_Ioc_gt {L k : ℝ} (hL : 1 < L) (hk : 0 ≤ k)
    (hl1 : 1 ≤ (5 / 6 : ℝ) * L - 2 * Real.sqrt L
      - (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA)
      - (5 / (6 * chebyshevA)) * (25 / 4 + k) * Real.log L - 25 / (6 * chebyshevA)) :
    k < (((Finset.Ioc ⌊(5 / 6 : ℝ) * L - 2 * Real.sqrt L
      - (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA)
      - (5 / (6 * chebyshevA)) * (25 / 4 + k) * Real.log L - 25 / (6 * chebyshevA)⌋₊
        ⌊L⌋₊).filter Nat.Prime).card : ℝ) := by
  set l := (5 / 6 : ℝ) * L - 2 * Real.sqrt L
    - (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA)
    - (5 / (6 * chebyshevA)) * (25 / 4 + k) * Real.log L - 25 / (6 * chebyshevA) with hl_def
  have hA := chebyshevA_pos
  have hlog6 : 0 < Real.log 6 := Real.log_pos (by norm_num : (1 : ℝ) < 6)
  have hlogL : 0 < Real.log L := Real.log_pos hL
  have hl_lt_L : l < L := by
    have h1 : 0 < Real.sqrt L := Real.sqrt_pos.mpr (by linarith)
    have h2 : 0 ≤ (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA) := by positivity
    have h3 : 0 ≤ (5 / (6 * chebyshevA)) * (25 / 4 + k) * Real.log L := by positivity
    have h4 : 0 < 25 / (6 * chebyshevA) := by positivity
    rw [hl_def]
    linarith
  have hfl_le : ⌊l⌋₊ ≤ ⌊L⌋₊ := Nat.floor_mono hl_lt_L.le
  have htheta_diff : Chebyshev.theta L - Chebyshev.theta l =
      ∑ p ∈ (Finset.Ioc ⌊l⌋₊ ⌊L⌋₊).filter Nat.Prime, Real.log p := by
    unfold Chebyshev.theta
    have hsplit : Finset.Ioc 0 ⌊L⌋₊ = Finset.Ioc 0 ⌊l⌋₊ ∪ Finset.Ioc ⌊l⌋₊ ⌊L⌋₊ := by
      ext p; simp only [Finset.mem_Ioc, Finset.mem_union]; omega
    have hdisj : Disjoint ((Finset.Ioc 0 ⌊l⌋₊).filter Nat.Prime)
        ((Finset.Ioc ⌊l⌋₊ ⌊L⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_filter, Finset.mem_Ioc] at h1 h2; omega
    rw [hsplit, Finset.filter_union, Finset.sum_union hdisj, add_sub_cancel_left]
  have htheta_le : Chebyshev.theta L - Chebyshev.theta l ≤
      (((Finset.Ioc ⌊l⌋₊ ⌊L⌋₊).filter Nat.Prime).card : ℝ) * Real.log L := by
    rw [htheta_diff, ← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.2.pos
    have hp_le : (p : ℝ) ≤ L := (Nat.le_floor_iff (by linarith)).mp hp.1.2
    exact Real.log_le_log hp_pos hp_le
  have hthL := (theta_bounds_eq7 hL.le).1
  have hthl := (theta_bounds_eq7 hl1).2
  have hlogl_le : Real.log l ≤ Real.log L := Real.log_le_log (by linarith) hl_lt_L.le
  have hlogl_nonneg : 0 ≤ Real.log l := Real.log_nonneg hl1
  have hlogl_sq : (Real.log l) ^ 2 ≤ (Real.log L) ^ 2 := by nlinarith
  have hsqrtl : 0 < Real.sqrt l := Real.sqrt_pos.mpr (by linarith)
  have hlower : k * Real.log L < thetaLower L - thetaUpper l := by
    unfold thetaLower thetaUpper
    have halg : chebyshevA * L - (6 / 5 : ℝ) * chebyshevA * l
        - (12 / 5 : ℝ) * chebyshevA * Real.sqrt L
        - (5 / (8 * Real.log 6)) * (Real.log L) ^ 2
        - (5 / (4 * Real.log 6)) * (Real.log L) ^ 2
        - (15 / 4 : ℝ) * Real.log L - (5 / 2 : ℝ) * Real.log L - 5 =
        k * Real.log L := by
      rw [hl_def]
      field_simp [hA.ne', hlog6.ne']
      ring
    have hterm1 : 0 < chebyshevA * Real.sqrt l := mul_pos hA hsqrtl
    have hterm2 : (5 / (4 * Real.log 6)) * (Real.log l) ^ 2 ≤
        (5 / (4 * Real.log 6)) * (Real.log L) ^ 2 := by gcongr
    have hterm3 : (5 / 2 : ℝ) * Real.log l ≤ (5 / 2 : ℝ) * Real.log L := by linarith
    linarith
  have hstrict : k * Real.log L <
      (((Finset.Ioc ⌊l⌋₊ ⌊L⌋₊).filter Nat.Prime).card : ℝ) * Real.log L := by
    linarith
  exact (mul_lt_mul_iff_left₀ hlogL).mp hstrict

/-- **§ VI (p. 381):** Specialization $k = 0$: if $L > 1$ and
$l = \frac{5}{6} L - 2\sqrt{L} - \frac{25(\log L)^2}{16 \log 6 \cdot A}
- \frac{125 \log L}{24 A} - \frac{25}{6 A} \ge 1$,
then there exists a prime $p$ with $l < p \le L$. -/
theorem exists_prime_in_chebyshev_interval {L : ℝ} (hL : 1 < L)
    (hl1 : 1 ≤ (5 / 6 : ℝ) * L - 2 * Real.sqrt L
      - (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA)
      - (125 * Real.log L) / (24 * chebyshevA) - 25 / (6 * chebyshevA)) :
    ∃ p : ℕ, p.Prime ∧
      (5 / 6 : ℝ) * L - 2 * Real.sqrt L
        - (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA)
        - (125 * Real.log L) / (24 * chebyshevA) - 25 / (6 * chebyshevA) < p ∧
      (p : ℝ) ≤ L := by
  have heq : (5 / (6 * chebyshevA)) * (25 / 4 + 0) * Real.log L =
      (125 * Real.log L) / (24 * chebyshevA) := by ring
  have hcard := card_primes_Ioc_gt hL le_rfl (by rw [heq]; exact hl1)
  rw [heq] at hcard
  have hpos : 0 < ((Finset.Ioc ⌊(5 / 6 : ℝ) * L - 2 * Real.sqrt L
      - (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA)
      - (125 * Real.log L) / (24 * chebyshevA) - 25 / (6 * chebyshevA)⌋₊
        ⌊L⌋₊).filter Nat.Prime).card := by
    exact_mod_cast hcard
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
  refine ⟨p, hp.2, ?_, (Nat.le_floor_iff (by linarith)).mp hp.1.2⟩
  exact (Nat.floor_lt (by linarith)).mp hp.1.1

private theorem chebyshev_bertrand_ineq {a : ℕ} (ha : 160 < a) :
    (a : ℝ) < (5 / 6 : ℝ) * (2 * (a : ℝ) - 3) - 2 * Real.sqrt (2 * (a : ℝ) - 3)
      - (25 * (Real.log (2 * (a : ℝ) - 3)) ^ 2) / (16 * Real.log 6 * chebyshevA)
      - (125 * Real.log (2 * (a : ℝ) - 3)) / (24 * chebyshevA) - 25 / (6 * chebyshevA) := by
  let h : ℝ → ℝ := fun L ↦
    (1 / 3 : ℝ) * L - 2 * Real.sqrt L
      - (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA)
      - (125 * Real.log L) / (24 * chebyshevA) - 25 / (6 * chebyshevA) - 3 / 2
  have hA_lo : (0.92129202 : ℝ) < chebyshevA := chebyshevA_bounds.1
  have hA := chebyshevA_pos
  have hlog6_lo : (1.79175946 : ℝ) < Real.log 6 := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul two_ne_zero (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9]
  have hlog6 : 0 < Real.log 6 := by linarith
  have hderiv : ∀ L ∈ Set.Ici (319 : ℝ),
      HasDerivAt h
        (1 / 3 - 1 / Real.sqrt L
          - (25 * Real.log L) / (8 * Real.log 6 * chebyshevA * L)
          - 125 / (24 * chebyshevA * L)) L := by
    intro L hL
    have hL_pos : 0 < L := lt_of_lt_of_le (by norm_num) hL
    have h1 : HasDerivAt (fun L ↦ (1 / 3 : ℝ) * L) (1 / 3) L := by
      simpa using (hasDerivAt_id L).const_mul (1 / 3 : ℝ)
    have h2 : HasDerivAt (fun L ↦ 2 * Real.sqrt L) (1 / Real.sqrt L) L := by
      convert (Real.hasDerivAt_sqrt hL_pos.ne').const_mul 2 using 1; field_simp
    have h3 : HasDerivAt (fun L ↦ (25 * (Real.log L) ^ 2) / (16 * Real.log 6 * chebyshevA))
        ((25 * Real.log L) / (8 * Real.log 6 * chebyshevA * L)) L := by
      have hsq : HasDerivAt (fun L ↦ (Real.log L) ^ 2) (2 * Real.log L * L⁻¹) L := by
        have := (Real.hasDerivAt_log hL_pos.ne').pow 2
        convert this using 1; ring
      convert (hsq.const_mul 25).div_const (16 * Real.log 6 * chebyshevA) using 1
      field_simp [hA.ne', hlog6.ne', hL_pos.ne']
      ring
    have h4 : HasDerivAt (fun L ↦ (125 * Real.log L) / (24 * chebyshevA))
        (125 / (24 * chebyshevA * L)) L := by
      convert ((Real.hasDerivAt_log hL_pos.ne').const_mul 125).div_const (24 * chebyshevA) using 1
      field_simp [hA.ne', hL_pos.ne']
    have h5 : HasDerivAt h
        (1 / 3 - 1 / Real.sqrt L
          - (25 * Real.log L) / (8 * Real.log 6 * chebyshevA * L)
          - 125 / (24 * chebyshevA * L) - 0 - 0) L :=
      ((((h1.sub h2).sub h3).sub h4).sub (hasDerivAt_const L (25 / (6 * chebyshevA)))).sub
        (hasDerivAt_const L (3 / 2 : ℝ))
    convert h5 using 1
    ring
  have hmono : MonotoneOn h (Set.Ici (319 : ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 319)
    · exact fun L hL ↦ (hderiv L hL).continuousAt.continuousWithinAt
    · exact fun L hL ↦ (hderiv L (interior_subset hL)).differentiableAt.differentiableWithinAt
    · intro L hL
      rw [interior_Ici] at hL
      have hL_gt : (319 : ℝ) < L := hL
      rw [(hderiv L hL_gt.le).deriv]
      have hL_pos : 0 < L := by linarith
      have hsq_ge : (17 : ℝ) ≤ Real.sqrt L := by
        rw [Real.le_sqrt (by norm_num) hL_pos.le]; linarith
      have hlog_le : Real.log L ≤ 2 * Real.sqrt L := by
        have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L :=
          (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)).trans (by linarith)
        rw [Real.log_sqrt hL_pos.le] at h1
        linarith
      have ht1 : 1 / Real.sqrt L ≤ 1 / 17 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
      have ht2 : (25 * Real.log L) / (8 * Real.log 6 * chebyshevA * L) ≤
          50 / (8 * 1.79 * 0.92 * 17) := by
        have hnum : 25 * Real.log L ≤ 50 * Real.sqrt L := by linarith
        have hden : 8 * 1.79 * 0.92 * 17 * Real.sqrt L ≤ 8 * Real.log 6 * chebyshevA * L := by
          have hsq2 : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
          have hcoef : (8 : ℝ) * 1.79 * 0.92 ≤ 8 * Real.log 6 * chebyshevA := by nlinarith
          have hstep : 8 * 1.79 * 0.92 * 17 ≤ 8 * Real.log 6 * chebyshevA * Real.sqrt L := by
            nlinarith
          nlinarith [Real.sqrt_pos.mpr hL_pos]
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.sqrt_pos.mpr hL_pos]
      have ht3 : 125 / (24 * chebyshevA * L) ≤ 125 / (24 * 0.92 * 319) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
      linarith
  have h319 : 0 < h 319 := by
    simp only [h]
    have hsq319 : Real.sqrt 319 < 18 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlog319 : Real.log 319 < 5.768321 := by
      have h1 : Real.log 319 < Real.log 320 := Real.log_lt_log (by norm_num) (by norm_num)
      have h320 : Real.log 320 = 6 * Real.log 2 + Real.log 5 := by
        rw [show (320 : ℝ) = 2 ^ 6 * 5 by norm_num,
            Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
    have hlog319_nn : 0 ≤ Real.log 319 := Real.log_nonneg (by norm_num)
    have ht1 : (25 * (Real.log 319) ^ 2) / (16 * Real.log 6 * chebyshevA) <
        (25 * (5.768321 : ℝ) ^ 2) / (16 * 1.79175946 * 0.92129202) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hsq_lt : (Real.log 319) ^ 2 < (5.768321 : ℝ) ^ 2 := by nlinarith
      have hden_lt : (16 : ℝ) * 1.79175946 * 0.92129202 < 16 * Real.log 6 * chebyshevA := by
        nlinarith
      nlinarith
    have ht2 : (125 * Real.log 319) / (24 * chebyshevA) <
        (125 * 5.768321) / (24 * 0.92129202) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have ht3 : 25 / (6 * chebyshevA) < 25 / (6 * 0.92129202) := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hL319 : (319 : ℝ) ≤ 2 * (a : ℝ) - 3 := by
    have : (161 : ℝ) ≤ a := by exact_mod_cast ha
    linarith
  have hpos := lt_of_lt_of_le h319 (hmono (le_refl 319) hL319 hL319)
  simp only [h] at hpos
  linarith

/-- **§ I & § VI (pp. 366, 381–382) — Bertrand's Postulate (Chebyshev's sharp form):**
For every integer $a > 3$, there exists a prime $p$ with $a < p < 2a - 2$.
Proved directly by Chebyshev's 1852 method: `exists_prime_in_chebyshev_interval` at $L = 2a - 3$
for $a > 160$, and an explicit prime ladder for $4 \le a \le 160$. -/
theorem bertrand_postulate_sharp {a : ℕ} (ha : 3 < a) :
    ∃ p : ℕ, p.Prime ∧ a < p ∧ p < 2 * a - 2 := by
  by_cases h160 : 160 < a
  · have hL : (1 : ℝ) < 2 * (a : ℝ) - 3 := by
      have : (161 : ℝ) ≤ a := by exact_mod_cast h160
      linarith
    have hineq := chebyshev_bertrand_ineq h160
    have hl1 : (1 : ℝ) ≤ (5 / 6 : ℝ) * (2 * (a : ℝ) - 3) - 2 * Real.sqrt (2 * (a : ℝ) - 3)
        - (25 * (Real.log (2 * (a : ℝ) - 3)) ^ 2) / (16 * Real.log 6 * chebyshevA)
        - (125 * Real.log (2 * (a : ℝ) - 3)) / (24 * chebyshevA) - 25 / (6 * chebyshevA) := by
      have : (1 : ℝ) ≤ a := by exact_mod_cast (show 1 ≤ a by omega)
      linarith
    obtain ⟨p, hp, hlp, hpL⟩ := exists_prime_in_chebyshev_interval hL hl1
    refine ⟨p, hp, ?_, ?_⟩
    · exact_mod_cast (lt_trans hineq hlp)
    · have : p + 2 < 2 * a := by exact_mod_cast (show (p : ℝ) + 2 < 2 * (a : ℝ) by linarith)
      omega
  · push Not at h160
    by_cases h1 : a < 5
    · exact ⟨5, by norm_num, by omega, by omega⟩
    by_cases h2 : a < 7
    · exact ⟨7, by norm_num, by omega, by omega⟩
    by_cases h3 : a < 11
    · exact ⟨11, by norm_num, by omega, by omega⟩
    by_cases h4 : a < 13
    · exact ⟨13, by norm_num, by omega, by omega⟩
    by_cases h5 : a < 23
    · exact ⟨23, by norm_num, by omega, by omega⟩
    by_cases h6 : a < 43
    · exact ⟨43, by norm_num, by omega, by omega⟩
    by_cases h7 : a < 83
    · exact ⟨83, by norm_num, by omega, by omega⟩
    exact ⟨163, by norm_num, by omega, by omega⟩

/-- **Bertrand's Postulate (classic form):** For every integer $n \ge 1$, there exists a prime $p$
such that $n < p \le 2n$. Immediate corollary of `bertrand_postulate_sharp`. -/
theorem bertrand_postulate {n : ℕ} (hn : 1 ≤ n) :
    ∃ p : ℕ, p.Prime ∧ n < p ∧ p ≤ 2 * n := by
  by_cases h3 : 3 < n
  · obtain ⟨p, hp, h1, h2⟩ := bertrand_postulate_sharp h3
    exact ⟨p, hp, h1, by omega⟩
  · interval_cases n
    · exact ⟨2, by norm_num, by omega, by omega⟩
    · exact ⟨3, by norm_num, by omega, by omega⟩
    · exact ⟨5, by norm_num, by omega, by omega⟩

/-! ### § VII: Summation by parts and convergence criterion for $\sum_p F(p)$ (pp. 382–386) -/

private theorem theta_diff_nat {n : ℕ} (hn : 2 ≤ n) :
    Chebyshev.theta n - Chebyshev.theta (n - 1 : ℕ) = if n.Prime then Real.log n else 0 := by
  unfold Chebyshev.theta
  rw [Nat.floor_natCast, Nat.floor_natCast]
  have hIoc : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
  have hnot : n ∉ Finset.Ioc 0 (n - 1) := by simp only [Finset.mem_Ioc]; omega
  rw [hIoc, Finset.filter_insert]
  split_ifs with hp
  · rw [Finset.sum_insert (fun h ↦ hnot (Finset.mem_filter.mp h).1)]
    ring
  · ring

private theorem sum_by_parts_eq (g a : ℕ → ℝ) {l L : ℕ} (hL : l ≤ L) :
    ∑ n ∈ Finset.Icc l L, a n * (g n - g (n - 1)) =
      -g (l - 1) * a l + ∑ n ∈ Finset.Icc l L, (a n - a (n + 1)) * g n + a (L + 1) * g L := by
  induction L, hL using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    ring
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    simp only [Nat.add_sub_cancel]
    ring

/-- **§ VII, Eq. (9) (p. 384):** Chebyshev's summation-by-parts bounds for
$\sum_{l \le p \le L} F(p)$ when $n \mapsto F(n) / \log n$ is positive and nonincreasing
on $[l, L + 1]$. -/
theorem sum_primes_bounds (F : ℕ → ℝ) {l L : ℕ} (hl : 2 ≤ l) (hL : l ≤ L)
    (hpos : ∀ n ∈ Finset.Icc l (L + 1), 0 < F n / Real.log n)
    (hanti : ∀ n ∈ Finset.Icc l L, F (n + 1) / Real.log (n + 1 : ℕ) ≤ F n / Real.log n) :
    thetaLower (l - 1 : ℕ) * (F l / Real.log l) - thetaUpper (l - 1 : ℕ) * (F l / Real.log l)
      + ∑ n ∈ Finset.Icc l L, F n * ((thetaLower n - thetaLower (n - 1 : ℕ)) / Real.log n) <
      ∑ p ∈ (Finset.Icc l L).filter Nat.Prime, F p ∧
    ∑ p ∈ (Finset.Icc l L).filter Nat.Prime, F p <
      thetaUpper (l - 1 : ℕ) * (F l / Real.log l) - thetaLower (l - 1 : ℕ) * (F l / Real.log l)
      + ∑ n ∈ Finset.Icc l L, F n * ((thetaUpper n - thetaUpper (n - 1 : ℕ)) / Real.log n) := by
  let a : ℕ → ℝ := fun n ↦ F n / Real.log n
  have hU : ∑ p ∈ (Finset.Icc l L).filter Nat.Prime, F p =
      ∑ n ∈ Finset.Icc l L, a n * (Chebyshev.theta n - Chebyshev.theta (n - 1 : ℕ)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn2 : 2 ≤ n := le_trans hl (Finset.mem_Icc.mp hn).1
    rw [theta_diff_nat hn2]
    split_ifs with hp
    · have hlog : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (show 1 < n by omega))).ne'
      simp only [a]; field_simp
    · simp
  rw [hU]
  have hU_parts := sum_by_parts_eq (fun n ↦ Chebyshev.theta n) a hL
  have hlo_parts := sum_by_parts_eq (fun n ↦ thetaLower n) a hL
  have hhi_parts := sum_by_parts_eq (fun n ↦ thetaUpper n) a hL
  have hcast_sub : ∀ n ∈ Finset.Icc l L,
      F n * ((thetaLower n - thetaLower (n - 1 : ℕ)) / Real.log n) =
        a n * (thetaLower n - thetaLower (n - 1 : ℕ)) := fun n _ ↦ by simp only [a]; ring
  have hcast_sub' : ∀ n ∈ Finset.Icc l L,
      F n * ((thetaUpper n - thetaUpper (n - 1 : ℕ)) / Real.log n) =
        a n * (thetaUpper n - thetaUpper (n - 1 : ℕ)) := fun n _ ↦ by simp only [a]; ring
  rw [Finset.sum_congr rfl hcast_sub, Finset.sum_congr rfl hcast_sub',
      hU_parts, hlo_parts, hhi_parts]
  have hal : 0 < a l := hpos l (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
  have haL1 : 0 < a (L + 1) := hpos (L + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
  have hth_l1 := theta_bounds_eq7 (x := ((l - 1 : ℕ) : ℝ))
    (by exact_mod_cast (show 1 ≤ l - 1 by omega))
  have hth_L := theta_bounds_eq7 (x := (L : ℝ)) (by exact_mod_cast (show 1 ≤ L by omega))
  have hsum_lo : ∑ n ∈ Finset.Icc l L, (a n - a (n + 1)) * thetaLower n ≤
      ∑ n ∈ Finset.Icc l L, (a n - a (n + 1)) * Chebyshev.theta n := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hdiff : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (hanti n hn)
    have hth := (theta_bounds_eq7 (x := (n : ℝ))
      (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega))).1
    exact mul_le_mul_of_nonneg_left hth.le hdiff
  have hsum_hi : ∑ n ∈ Finset.Icc l L, (a n - a (n + 1)) * Chebyshev.theta n ≤
      ∑ n ∈ Finset.Icc l L, (a n - a (n + 1)) * thetaUpper n := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hdiff : 0 ≤ a n - a (n + 1) := sub_nonneg.mpr (hanti n hn)
    have hth := (theta_bounds_eq7 (x := (n : ℝ))
      (by exact_mod_cast (show 1 ≤ n by have := (Finset.mem_Icc.mp hn).1; omega))).2
    exact mul_le_mul_of_nonneg_left hth.le hdiff
  constructor
  · have h1 : -thetaUpper (l - 1 : ℕ) * a l < -Chebyshev.theta (l - 1 : ℕ) * a l := by nlinarith
    have h2 : a (L + 1) * thetaLower L < a (L + 1) * Chebyshev.theta L := by nlinarith
    simp only [a] at *
    linarith
  · have h1 : -Chebyshev.theta (l - 1 : ℕ) * a l < -thetaLower (l - 1 : ℕ) * a l := by nlinarith
    have h2 : a (L + 1) * Chebyshev.theta L < a (L + 1) * thetaUpper L := by nlinarith
    simp only [a] at *
    linarith

private theorem tendsto_sqrt_sub_sqrt_pred :
    Tendsto (fun n : ℕ ↦ Real.sqrt n - Real.sqrt (n - 1 : ℕ)) atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      Real.sqrt n - Real.sqrt (n - 1 : ℕ) = 1 / (Real.sqrt n + Real.sqrt (n - 1 : ℕ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hpos : 0 < Real.sqrt n + Real.sqrt (n - 1 : ℕ) := by
      have : (0 : ℝ) < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
      linarith [Real.sqrt_nonneg (n - 1 : ℕ)]
    rw [eq_div_iff hpos.ne']
    have h1 : Real.sqrt n ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have h2 : Real.sqrt (n - 1 : ℕ) ^ 2 = ((n - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
    have h3 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    nlinarith
  rw [tendsto_congr' heq]
  apply Tendsto.div_atTop tendsto_const_nhds
  exact Filter.tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right (Real.sqrt_nonneg _))
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private theorem nat_div_sub_one_eq {n : ℕ} (hn : 2 ≤ n) :
    (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
  have h1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  have hne : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]
  linarith

private theorem tendsto_log_sub_log_pred :
    Tendsto (fun n : ℕ ↦ Real.log n - Real.log (n - 1 : ℕ)) atTop (𝓝 0) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      Real.log n - Real.log (n - 1 : ℕ) = Real.log (1 + 1 / ((n - 1 : ℕ) : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Real.log_div hn0 hn1, nat_div_sub_one_eq hn]
  rw [tendsto_congr' heq]
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) + 1 / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  have h2 := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  simpa only [Function.comp_def, Real.log_one] using h2

private theorem tendsto_log_sq_sub_log_sq_pred :
    Tendsto (fun n : ℕ ↦ (Real.log n) ^ 2 - (Real.log (n - 1 : ℕ)) ^ 2) atTop (𝓝 0) := by
  have hbound : ∀ᶠ n : ℕ in atTop,
      0 ≤ (Real.log n) ^ 2 - (Real.log (n - 1 : ℕ)) ^ 2 ∧
      (Real.log n) ^ 2 - (Real.log (n - 1 : ℕ)) ^ 2 ≤ 2 * Real.log n / ((n - 1 : ℕ) : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have hn_ge : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
    have hlog_mono : Real.log (n - 1 : ℕ) ≤ Real.log n := Real.log_le_log hn1_pos hn_ge
    have hlog_nn : 0 ≤ Real.log (n - 1 : ℕ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ n - 1 by omega))
    have hdiff : Real.log n - Real.log (n - 1 : ℕ) ≤ 1 / ((n - 1 : ℕ) : ℝ) := by
      have hdiv : Real.log n - Real.log (n - 1 : ℕ) = Real.log (1 + 1 / ((n - 1 : ℕ) : ℝ)) := by
        rw [← Real.log_div (by positivity) hn1_pos.ne', nat_div_sub_one_eq hn]
      rw [hdiv]
      exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    constructor
    · nlinarith
    · have hfac : (Real.log n) ^ 2 - (Real.log (n - 1 : ℕ)) ^ 2 =
          (Real.log n + Real.log (n - 1 : ℕ)) * (Real.log n - Real.log (n - 1 : ℕ)) := by ring
      rw [hfac]
      calc (Real.log n + Real.log (n - 1 : ℕ)) * (Real.log n - Real.log (n - 1 : ℕ))
          ≤ (2 * Real.log n) * (1 / ((n - 1 : ℕ) : ℝ)) :=
            mul_le_mul (by linarith) hdiff (by linarith) (by linarith)
        _ = 2 * Real.log n / ((n - 1 : ℕ) : ℝ) := by ring
  refine squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) ?_
  have hlog_div : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have heq : ∀ᶠ n : ℕ in atTop,
        (n : ℝ) / ((n - 1 : ℕ) : ℝ) = 1 + 1 / ((n - 1 : ℕ) : ℝ) := by
      filter_upwards [eventually_ge_atTop 2] with n hn using nat_div_sub_one_eq hn
    rw [tendsto_congr' heq]
    have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n - 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
  have hprod : Tendsto (fun n : ℕ ↦ 2 * (Real.log n / n) * ((n : ℝ) / ((n - 1 : ℕ) : ℝ)))
      atTop (𝓝 (2 * 0 * 1)) :=
    ((hlog_div.comp tendsto_natCast_atTop_atTop).const_mul 2).mul hratio
  simp only [mul_zero, zero_mul] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn0]

/-- As $n \to \infty$, $\theta_2(n) - \theta_2(n - 1) \to A$ (§ VII, pp. 385–386). -/
theorem tendsto_thetaLower_diff :
    Tendsto (fun n : ℕ ↦ thetaLower n - thetaLower (n - 1 : ℕ)) atTop (𝓝 chebyshevA) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      thetaLower n - thetaLower (n - 1 : ℕ) =
        chebyshevA - (12 / 5 : ℝ) * chebyshevA * (Real.sqrt n - Real.sqrt (n - 1 : ℕ))
          - (5 / (8 * Real.log 6)) * ((Real.log n) ^ 2 - (Real.log (n - 1 : ℕ)) ^ 2)
          - (15 / 4 : ℝ) * (Real.log n - Real.log (n - 1 : ℕ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold thetaLower
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [tendsto_congr' heq]
  have h := (((tendsto_const_nhds (x := chebyshevA)).sub
      (tendsto_sqrt_sub_sqrt_pred.const_mul ((12 / 5 : ℝ) * chebyshevA))).sub
      (tendsto_log_sq_sub_log_sq_pred.const_mul (5 / (8 * Real.log 6)))).sub
      (tendsto_log_sub_log_pred.const_mul (15 / 4 : ℝ))
  simpa using h

/-- As $n \to \infty$, $\theta_1(n) - \theta_1(n - 1) \to \frac{6}{5} A$ (§ VII, pp. 385–386). -/
theorem tendsto_thetaUpper_diff :
    Tendsto (fun n : ℕ ↦ thetaUpper n - thetaUpper (n - 1 : ℕ)) atTop
      (𝓝 ((6 / 5 : ℝ) * chebyshevA)) := by
  have heq : ∀ᶠ n : ℕ in atTop,
      thetaUpper n - thetaUpper (n - 1 : ℕ) =
        (6 / 5 : ℝ) * chebyshevA - chebyshevA * (Real.sqrt n - Real.sqrt (n - 1 : ℕ))
          + (5 / (4 * Real.log 6)) * ((Real.log n) ^ 2 - (Real.log (n - 1 : ℕ)) ^ 2)
          + (5 / 2 : ℝ) * (Real.log n - Real.log (n - 1 : ℕ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    unfold thetaUpper
    rw [Nat.cast_sub hn, Nat.cast_one]
    ring
  rw [tendsto_congr' heq]
  have h := (((tendsto_const_nhds (x := (6 / 5 : ℝ) * chebyshevA)).sub
      (tendsto_sqrt_sub_sqrt_pred.const_mul chebyshevA)).add
      (tendsto_log_sq_sub_log_sq_pred.const_mul (5 / (4 * Real.log 6)))).add
      (tendsto_log_sub_log_pred.const_mul (5 / 2 : ℝ))
  simpa using h

/-- **§ VII, *Théorème* (p. 384):** Chebyshev's convergence criterion for prime series.
If $F(n) > 0$ and $F(n)/\log n$ is nonincreasing for all $n \ge l_0 \ge 2$, then
$\sum_{p \text{ prime}} F(p)$ converges if and only if $\sum_{n} F(n)/\log n$ converges. -/
theorem summable_primes_iff (F : ℕ → ℝ) (l₀ : ℕ) (hl₀ : 2 ≤ l₀)
    (hpos : ∀ n ≥ l₀, 0 < F n)
    (hanti : ∀ n ≥ l₀, F (n + 1) / Real.log (n + 1 : ℕ) ≤ F n / Real.log n) :
    Summable (fun p : {p : ℕ // p.Prime} ↦ F p.1) ↔
      Summable (fun n : ℕ ↦ F n / Real.log n) := by
  have hA := chebyshevA_pos
  have hev_lo : ∀ᶠ n : ℕ in atTop, chebyshevA / 2 ≤ thetaLower n - thetaLower (n - 1 : ℕ) :=
    tendsto_thetaLower_diff.eventually (Ici_mem_nhds (by linarith))
  have hev_hi : ∀ᶠ n : ℕ in atTop, thetaUpper n - thetaUpper (n - 1 : ℕ) ≤ 2 * chebyshevA :=
    tendsto_thetaUpper_diff.eventually (Iic_mem_nhds (by linarith))
  obtain ⟨l₁, hl₁⟩ := eventually_atTop.mp (hev_lo.and hev_hi)
  set l := max l₀ l₁
  have hl_ge2 : 2 ≤ l := le_trans hl₀ (le_max_left _ _)
  have hFdiv_pos : ∀ n ≥ l, 0 < F n / Real.log n := fun n hn ↦
    div_pos (hpos n (le_trans (le_max_left _ _) hn))
      (Real.log_pos (by exact_mod_cast (show 1 < n by omega)))
  let fP : ℕ → ℝ := fun n ↦ if n.Prime ∧ l ≤ n then F n else 0
  let fN : ℕ → ℝ := fun n ↦ if l ≤ n then F n / Real.log n else 0
  have hfP_nn : ∀ n, 0 ≤ fP n := fun n ↦ by
    simp only [fP]; split_ifs with h
    · exact (hpos n (le_trans (le_max_left _ _) h.2)).le
    · exact le_rfl
  have hfN_nn : ∀ n, 0 ≤ fN n := fun n ↦ by
    simp only [fN]; split_ifs with h
    · exact (hFdiv_pos n h).le
    · exact le_rfl
  have hiffP : Summable (fun p : {p : ℕ // p.Prime} ↦ F p.1) ↔ Summable fP := by
    let gP : ℕ → ℝ := fun n ↦ if n.Prime then F n else 0
    have h1 : Summable (fun p : {p : ℕ // p.Prime} ↦ F p.1) ↔ Summable gP := by
      have hcomp : (fun p : {p : ℕ // p.Prime} ↦ F p.1) = gP ∘ Subtype.val := by
        ext p; simp only [Function.comp_def, gP, p.2, ↓reduceIte]
      rw [hcomp]
      exact Subtype.val_injective.summable_iff fun n hn ↦ by
        simp only [Set.mem_range, Subtype.exists, exists_prop, exists_eq_right] at hn
        simp only [gP, hn, ↓reduceIte]
    rw [h1, ← summable_nat_add_iff l, ← summable_nat_add_iff l (f := fP)]
    refine iff_of_eq (congrArg Summable (funext fun k ↦ ?_))
    have hkl : l ≤ k + l := Nat.le_add_left l k
    simp only [gP, fP, hkl, and_true]
  have hiffN : Summable (fun n : ℕ ↦ F n / Real.log n) ↔ Summable fN := by
    rw [← summable_nat_add_iff l, ← summable_nat_add_iff l (f := fN)]
    refine iff_of_eq (congrArg Summable (funext fun k ↦ ?_))
    have hkl : l ≤ k + l := Nat.le_add_left l k
    simp only [fN, hkl, ↓reduceIte]
  rw [hiffP, hiffN]
  have hsumP_eq : ∀ L ≥ l,
      ∑ n ∈ Finset.range (L + 1), fP n = ∑ p ∈ (Finset.Icc l L).filter Nat.Prime, F p := by
    intro L hL
    rw [Finset.sum_filter]
    have hsub : ∑ n ∈ Finset.range (L + 1), fP n = ∑ n ∈ Finset.Icc l L, fP n := by
      symm
      refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hn' ↦ ?_)
      · simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      · simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc] at hn'
        have hnot : ¬ l ≤ n := by omega
        simp only [fP, hnot, and_false, ↓reduceIte]
    rw [hsub]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnl : l ≤ n := (Finset.mem_Icc.mp hn).1
    simp only [fP, hnl, and_true]
  have hsumN_eq : ∀ L ≥ l,
      ∑ n ∈ Finset.range (L + 1), fN n = ∑ n ∈ Finset.Icc l L, F n / Real.log n := by
    intro L hL
    have hsub : ∑ n ∈ Finset.range (L + 1), fN n = ∑ n ∈ Finset.Icc l L, fN n := by
      symm
      refine Finset.sum_subset (fun n hn ↦ ?_) (fun n hn hn' ↦ ?_)
      · simp only [Finset.mem_Icc] at hn; simp only [Finset.mem_range]; omega
      · simp only [Finset.mem_range] at hn; simp only [Finset.mem_Icc] at hn'
        have hnot : ¬ l ≤ n := by omega
        simp only [fN, hnot, ↓reduceIte]
    rw [hsub]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnl : l ≤ n := (Finset.mem_Icc.mp hn).1
    simp only [fN, hnl, ↓reduceIte]
  have hcomp : ∀ L ≥ l,
      (thetaLower (l - 1 : ℕ) - thetaUpper (l - 1 : ℕ)) * (F l / Real.log l)
        + (chebyshevA / 2) * ∑ n ∈ Finset.range (L + 1), fN n ≤
        ∑ n ∈ Finset.range (L + 1), fP n ∧
      ∑ n ∈ Finset.range (L + 1), fP n ≤
        (thetaUpper (l - 1 : ℕ) - thetaLower (l - 1 : ℕ)) * (F l / Real.log l)
          + (2 * chebyshevA) * ∑ n ∈ Finset.range (L + 1), fN n := by
    intro L hL
    rw [hsumP_eq L hL, hsumN_eq L hL]
    have hsb := sum_primes_bounds F hl_ge2 hL
      (fun n hn ↦ hFdiv_pos n (Finset.mem_Icc.mp hn).1)
      (fun n hn ↦ hanti n (le_trans (le_max_left _ _) (Finset.mem_Icc.mp hn).1))
    constructor
    · have hlo : (chebyshevA / 2) * ∑ n ∈ Finset.Icc l L, F n / Real.log n ≤
          ∑ n ∈ Finset.Icc l L, F n * ((thetaLower n - thetaLower (n - 1 : ℕ)) / Real.log n) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnl : l ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : chebyshevA / 2 ≤ thetaLower n - thetaLower (n - 1 : ℕ) :=
          (hl₁ n (le_trans (le_max_right _ _) hnl)).1
        have hFn : 0 < F n / Real.log n := hFdiv_pos n hnl
        calc (chebyshevA / 2) * (F n / Real.log n)
            ≤ (thetaLower n - thetaLower (n - 1 : ℕ)) * (F n / Real.log n) :=
              mul_le_mul_of_nonneg_right h1 hFn.le
          _ = F n * ((thetaLower n - thetaLower (n - 1 : ℕ)) / Real.log n) := by ring
      linarith [hsb.1]
    · have hhi : ∑ n ∈ Finset.Icc l L,
            F n * ((thetaUpper n - thetaUpper (n - 1 : ℕ)) / Real.log n) ≤
          (2 * chebyshevA) * ∑ n ∈ Finset.Icc l L, F n / Real.log n := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hnl : l ≤ n := (Finset.mem_Icc.mp hn).1
        have h1 : thetaUpper n - thetaUpper (n - 1 : ℕ) ≤ 2 * chebyshevA :=
          (hl₁ n (le_trans (le_max_right _ _) hnl)).2
        have hFn : 0 < F n / Real.log n := hFdiv_pos n hnl
        calc F n * ((thetaUpper n - thetaUpper (n - 1 : ℕ)) / Real.log n)
            = (thetaUpper n - thetaUpper (n - 1 : ℕ)) * (F n / Real.log n) := by ring
          _ ≤ (2 * chebyshevA) * (F n / Real.log n) :=
              mul_le_mul_of_nonneg_right h1 hFn.le
      linarith [hsb.2]
  constructor
  · intro hP
    refine summable_of_sum_range_le hfN_nn
      (c := (∑' n, fP n - (thetaLower (l - 1 : ℕ) - thetaUpper (l - 1 : ℕ)) * (F l / Real.log l))
        / (chebyshevA / 2)) fun N ↦ ?_
    set L := max N l
    have hmono : ∑ n ∈ Finset.range N, fN n ≤ ∑ n ∈ Finset.range (L + 1), fN n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hfN_nn _
    have hP_le : ∑ n ∈ Finset.range (L + 1), fP n ≤ ∑' n, fP n :=
      hP.sum_le_tsum (Finset.range (L + 1)) fun _ _ ↦ hfP_nn _
    have hc := (hcomp L (le_max_right _ _)).1
    rw [le_div_iff₀ (by linarith : 0 < chebyshevA / 2)]
    nlinarith
  · intro hN
    refine summable_of_sum_range_le hfP_nn
      (c := (thetaUpper (l - 1 : ℕ) - thetaLower (l - 1 : ℕ)) * (F l / Real.log l)
        + (2 * chebyshevA) * ∑' n, fN n) fun N ↦ ?_
    set L := max N l
    have hmono : ∑ n ∈ Finset.range N, fP n ≤ ∑ n ∈ Finset.range (L + 1), fP n :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ ↦ hfP_nn _
    have hN_le : ∑ n ∈ Finset.range (L + 1), fN n ≤ ∑' n, fN n :=
      hN.sum_le_tsum (Finset.range (L + 1)) fun _ _ ↦ hfN_nn _
    have hc := (hcomp L (le_max_right _ _)).2
    nlinarith

/-- **§ VII (p. 386):** Convergence of $\sum_{p \text{ prime}} \frac{1}{p \log p}$,
deduced from Chebyshev's convergence criterion `summable_primes_iff`. -/
theorem summable_one_div_prime_mul_log :
    Summable (fun p : {p : ℕ // p.Prime} ↦ (1 : ℝ) / ((p.1 : ℝ) * Real.log p.1)) := by
  rw [summable_primes_iff (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * Real.log n)) 2 le_rfl]
  · have hcond : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) * Real.log n) / Real.log n) ↔
        Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * ((1 : ℝ) / (((2 ^ k : ℕ) : ℝ) *
          Real.log (2 ^ k : ℕ)) / Real.log (2 ^ k : ℕ))) := by
      refine (summable_condensed_iff_of_eventually_nonneg ?_ ?_).symm
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn1
        have hln1 : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℕ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
        have hnle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
        rw [div_div, div_div]
        gcongr
    rw [hcond, ← summable_nat_add_iff 1]
    have hsimp : (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * ((1 : ℝ) / (((2 ^ (k + 1) : ℕ) : ℝ) *
        Real.log (2 ^ (k + 1) : ℕ)) / Real.log (2 ^ (k + 1) : ℕ))) =
        fun k : ℕ ↦ (1 / (Real.log 2) ^ 2) * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      ext k
      have h2k : (((2 ^ (k + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
      rw [h2k, Real.log_pow]
      have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast
      field_simp [h2ne, hlog2, hk1]
    rw [hsimp]
    have hp : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) ^ 2)) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    have hp1 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hp
    exact hp1.mul_left _
  · intro n hn
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    positivity
  · intro n hn
    have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos h1
    have hln1 : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hn1 : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    rw [div_div, div_div]
    gcongr

/-- **§ VII (p. 386):** Divergence of $\sum_{p \text{ prime}} \frac{1}{p}$,
deduced from Chebyshev's convergence criterion `summable_primes_iff`. -/
theorem not_summable_one_div_prime :
    ¬ Summable (fun p : {p : ℕ // p.Prime} ↦ (1 : ℝ) / (p.1 : ℝ)) := by
  rw [summable_primes_iff (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 2 le_rfl]
  · intro hsum
    have hcond : Summable (fun k : ℕ ↦ (2 : ℝ) ^ k * ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ) /
        Real.log (2 ^ k : ℕ))) := by
      refine (summable_condensed_iff_of_eventually_nonneg
        (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) / Real.log n) ?_ ?_).mpr hsum
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
        positivity
      · filter_upwards [eventually_ge_atTop 2] with n hn
        have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
        have hln : 0 < Real.log (n : ℝ) := Real.log_pos hn1
        have hln1 : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℕ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
        have hnle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
        rw [div_div, div_div]
        gcongr
    have hshift := (summable_nat_add_iff 1).mpr hcond
    have hsimp : (fun k : ℕ ↦ (2 : ℝ) ^ (k + 1) * ((1 : ℝ) / ((2 ^ (k + 1) : ℕ) : ℝ) /
        Real.log (2 ^ (k + 1) : ℕ))) =
        fun k : ℕ ↦ (1 / Real.log 2) * (((k + 1 : ℕ) : ℝ)⁻¹) := by
      ext k
      have h2k : (((2 ^ (k + 1) : ℕ) : ℝ)) = (2 : ℝ) ^ (k + 1) := by push_cast; rfl
      rw [h2k, Real.log_pow]
      have h2ne : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      push_cast
      field_simp [h2ne, hlog2, hk1]
    rw [hsimp] at hshift
    have hinv : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹) := by
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
      have := hshift.mul_left (Real.log 2)
      refine this.congr fun k ↦ ?_
      field_simp [hlog2]
    have hharm : Summable (fun k : ℕ ↦ (k : ℝ)⁻¹) :=
      (summable_nat_add_iff 1).mp (by simpa only [Nat.cast_add, Nat.cast_one] using hinv)
    exact Real.not_summable_natCast_inv hharm
  · intro n hn
    positivity
  · intro n hn
    have h1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hln : 0 < Real.log (n : ℝ) := Real.log_pos h1
    have hln1 : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℕ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
    have hn1 : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
    rw [div_div, div_div]
    gcongr

/-! ### § IX: Bounds on $\pi(L)$, the $1/11$ ratio, and prime-counting bounds (pp. 389–390) -/

/-- **§ IX, Eq. (11) (p. 389):** Chebyshev's explicit two-sided bounds on the prime-counting
function $\pi(L)$ for every integer $L \ge 2$: `piLower L < π(L) < piUpper L`. -/
theorem primeCounting_bounds_eq11 {L : ℕ} (hL : 2 ≤ L) :
    piLower L < (Nat.primeCounting L : ℝ) ∧ (Nat.primeCounting L : ℝ) < piUpper L := by
  have hsb := sum_primes_bounds (fun _ ↦ (1 : ℝ)) le_rfl hL
    (fun n hn ↦ by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      exact div_pos one_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))))
    (fun n hn ↦ by
      have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
      have hln : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
      have hle : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℕ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n)
      exact one_div_le_one_div_of_le hln hle)
  have hpi : ∑ _p ∈ (Finset.Icc 2 L).filter Nat.Prime, (1 : ℝ) = (Nat.primeCounting L : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← Nat.primesLE_card_eq_primeCounting]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesLE]
    exact ⟨fun ⟨⟨_, hpL⟩, hp⟩ ↦ ⟨hpL, hp⟩, fun ⟨hpL, hp⟩ ↦ ⟨⟨hp.two_le, hpL⟩, hp⟩⟩
  rw [hpi] at hsb
  unfold piLower piUpper
  simpa only [show (2 - 1 : ℕ) = 1 by rfl, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one_div]
    using hsb

private theorem tendsto_weighted_avg {b w : ℕ → ℝ} {c C : ℝ}
    (hb : Tendsto b atTop (𝓝 c))
    (hw_nn : ∀ n : ℕ, 2 ≤ n → 0 ≤ w n)
    (hw_sum : Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc 2 L, w n) atTop atTop) :
    Tendsto (fun L : ℕ ↦ (C + ∑ n ∈ Finset.Icc 2 L, b n * w n) /
      (∑ n ∈ Finset.Icc 2 L, w n)) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hb (ε / 2) (by linarith)
  set N := max N₀ 2
  set K : ℝ := |C + ∑ n ∈ Finset.Icc 2 (N - 1), (b n - c) * w n|
  obtain ⟨M₁, hM₁⟩ := eventually_atTop.mp
    (hw_sum.eventually_gt_atTop (max 0 (2 * K / ε)))
  refine ⟨max N M₁, fun L hL ↦ ?_⟩
  have hLN : N ≤ L := le_trans (le_max_left _ _) hL
  have hS_gt : max 0 (2 * K / ε) < ∑ n ∈ Finset.Icc 2 L, w n :=
    hM₁ L (le_trans (le_max_right _ _) hL)
  have hS_pos : 0 < ∑ n ∈ Finset.Icc 2 L, w n := lt_of_le_of_lt (le_max_left _ _) hS_gt
  rw [Real.dist_eq]
  have hsub : (C + ∑ n ∈ Finset.Icc 2 L, b n * w n) / (∑ n ∈ Finset.Icc 2 L, w n) - c =
      (C + ∑ n ∈ Finset.Icc 2 L, (b n - c) * w n) / (∑ n ∈ Finset.Icc 2 L, w n) := by
    field_simp [hS_pos.ne']
    have hdiff : ∑ n ∈ Finset.Icc 2 L, (b n - c) * w n =
        (∑ n ∈ Finset.Icc 2 L, b n * w n) - (∑ n ∈ Finset.Icc 2 L, w n) * c := by
      rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    linarith
  rw [hsub, abs_div, abs_of_pos hS_pos, div_lt_iff₀ hS_pos]
  have hsplit : Finset.Icc 2 L = Finset.Icc 2 (N - 1) ∪ Finset.Icc N L := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 2 (N - 1)) (Finset.Icc N L) := by
    rw [Finset.disjoint_left]; intro n h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hsum_split : ∑ n ∈ Finset.Icc 2 L, (b n - c) * w n =
      ∑ n ∈ Finset.Icc 2 (N - 1), (b n - c) * w n + ∑ n ∈ Finset.Icc N L, (b n - c) * w n := by
    rw [hsplit, Finset.sum_union hdisj]
  rw [hsum_split, ← add_assoc]
  have htri : |C + ∑ n ∈ Finset.Icc 2 (N - 1), (b n - c) * w n
        + ∑ n ∈ Finset.Icc N L, (b n - c) * w n| ≤
      K + ∑ n ∈ Finset.Icc N L, (ε / 2) * w n := by
    calc |C + ∑ n ∈ Finset.Icc 2 (N - 1), (b n - c) * w n
            + ∑ n ∈ Finset.Icc N L, (b n - c) * w n|
        ≤ K + |∑ n ∈ Finset.Icc N L, (b n - c) * w n| := abs_add_le _ _
      _ ≤ K + ∑ n ∈ Finset.Icc N L, |(b n - c) * w n| := by
            gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ K + ∑ n ∈ Finset.Icc N L, (ε / 2) * w n := by
            gcongr with n hn
            have hnN : N ≤ n := (Finset.mem_Icc.mp hn).1
            have hwn : 0 ≤ w n := hw_nn n (le_trans (le_max_right _ _) hnN)
            rw [abs_mul, abs_of_nonneg hwn]
            have hbn : |b n - c| < ε / 2 := by
              simpa only [Real.dist_eq] using hN₀ n (le_trans (le_max_left _ _) hnN)
            exact mul_le_mul_of_nonneg_right hbn.le hwn
  have htail_le : ∑ n ∈ Finset.Icc N L, (ε / 2) * w n ≤
      (ε / 2) * ∑ n ∈ Finset.Icc 2 L, w n := by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by linarith)
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Icc_subset_Icc_left (le_max_right _ _)) fun n hn _ ↦
        hw_nn n (Finset.mem_Icc.mp hn).1
  have hK_lt : K < (ε / 2) * ∑ n ∈ Finset.Icc 2 L, w n := by
    have h2 : 2 * K / ε < ∑ n ∈ Finset.Icc 2 L, w n := lt_of_le_of_lt (le_max_right _ _) hS_gt
    rw [div_lt_iff₀ hε] at h2
    linarith
  linarith

private theorem tendsto_sum_inv_log_atTop :
    Tendsto (fun L : ℕ ↦ ∑ n ∈ Finset.Icc 2 L, (1 : ℝ) / Real.log n) atTop atTop := by
  have hsqrt3 : Tendsto (fun L : ℕ ↦ Real.sqrt L / 3) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  refine Filter.tendsto_atTop_mono' atTop ?_ hsqrt3
  filter_upwards [eventually_ge_atTop 4] with L hL
  have hL_pos : (0 : ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  have hlogL : Real.log (L : ℝ) ≤ 2 * Real.sqrt L := by
    have h1 : Real.log (Real.sqrt L) ≤ Real.sqrt L :=
      (Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hL_pos)).trans (by linarith)
    rw [Real.log_sqrt hL_pos.le] at h1
    linarith
  have hlogL_pos : 0 < Real.log (L : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hsum_ge : ((L - 1 : ℕ) : ℝ) / Real.log L ≤
      ∑ n ∈ Finset.Icc 2 L, (1 : ℝ) / Real.log n := by
    have hcard : (Finset.Icc 2 L).card = L - 1 := by rw [Nat.card_Icc]; omega
    calc ((L - 1 : ℕ) : ℝ) / Real.log L
        = ∑ _n ∈ Finset.Icc 2 L, (1 : ℝ) / Real.log L := by
            rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one_div]
      _ ≤ ∑ n ∈ Finset.Icc 2 L, (1 : ℝ) / Real.log n := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
            have hnL : n ≤ L := (Finset.mem_Icc.mp hn).2
            have hln : 0 < Real.log (n : ℝ) :=
              Real.log_pos (by exact_mod_cast (show 1 < n by omega))
            exact one_div_le_one_div_of_le hln
              (Real.log_le_log (by positivity) (by exact_mod_cast hnL))
  have hsq_le : Real.sqrt L / 3 ≤ ((L - 1 : ℕ) : ℝ) / (2 * Real.sqrt L) := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    have hL1 : 1 ≤ L := le_trans (by norm_num) hL
    have hLsub : ((L - 1 : ℕ) : ℝ) = (L : ℝ) - 1 := by
      rw [Nat.cast_sub hL1, Nat.cast_one]
    have hsq2 : Real.sqrt L * Real.sqrt L = (L : ℝ) := Real.mul_self_sqrt hL_pos.le
    have hL4 : (4 : ℝ) ≤ L := by exact_mod_cast hL
    nlinarith
  have hmid : ((L - 1 : ℕ) : ℝ) / (2 * Real.sqrt L) ≤ ((L - 1 : ℕ) : ℝ) / Real.log L :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) hlogL_pos hlogL
  exact hsq_le.trans (hmid.trans hsum_ge)

/-- **§ IX (p. 390):** The ratio of the half-difference of Chebyshev's Eq. (11) bounds to their
half-sum tends to $\frac{1}{11}$ as $L \to \infty$ (hence eventually falls below $\frac{1}{10}$). -/
theorem piUpper_piLower_ratio_tendsto :
    Tendsto (fun L : ℕ ↦ ((piUpper L - piLower L) / 2) / ((piUpper L + piLower L) / 2))
      atTop (𝓝 (1 / 11 : ℝ)) := by
  let S : ℕ → ℝ := fun L ↦ ∑ n ∈ Finset.Icc 2 L, (1 : ℝ) / Real.log n
  have hw_nn : ∀ n : ℕ, 2 ≤ n → 0 ≤ (1 : ℝ) / Real.log (n : ℝ) := fun n hn ↦ by
    have : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
    positivity
  have hS_top : Tendsto S atTop atTop := tendsto_sum_inv_log_atTop
  have hlo : Tendsto (fun L : ℕ ↦ piLower L / S L) atTop (𝓝 chebyshevA) := by
    have heq : (fun L : ℕ ↦ piLower L / S L) = fun L : ℕ ↦
        ((thetaLower 1 / Real.log 2 - thetaUpper 1 / Real.log 2) +
          ∑ n ∈ Finset.Icc 2 L, (thetaLower n - thetaLower (n - 1 : ℕ)) *
            ((1 : ℝ) / Real.log n)) / S L := by
      ext L; unfold piLower; simp only [S, mul_one_div]
    rw [heq]
    exact tendsto_weighted_avg tendsto_thetaLower_diff hw_nn hS_top
  have hhi : Tendsto (fun L : ℕ ↦ piUpper L / S L) atTop (𝓝 ((6 / 5 : ℝ) * chebyshevA)) := by
    have heq : (fun L : ℕ ↦ piUpper L / S L) = fun L : ℕ ↦
        ((thetaUpper 1 / Real.log 2 - thetaLower 1 / Real.log 2) +
          ∑ n ∈ Finset.Icc 2 L, (thetaUpper n - thetaUpper (n - 1 : ℕ)) *
            ((1 : ℝ) / Real.log n)) / S L := by
      ext L; unfold piUpper; simp only [S, mul_one_div]
    rw [heq]
    exact tendsto_weighted_avg tendsto_thetaUpper_diff hw_nn hS_top
  have hnum : Tendsto (fun L : ℕ ↦ piUpper L / S L - piLower L / S L) atTop
      (𝓝 ((6 / 5 : ℝ) * chebyshevA - chebyshevA)) := hhi.sub hlo
  have hden : Tendsto (fun L : ℕ ↦ piUpper L / S L + piLower L / S L) atTop
      (𝓝 ((6 / 5 : ℝ) * chebyshevA + chebyshevA)) := hhi.add hlo
  have hden_ne : (6 / 5 : ℝ) * chebyshevA + chebyshevA ≠ 0 := by linarith [chebyshevA_pos]
  have hquot : Tendsto (fun L : ℕ ↦
      (piUpper L / S L - piLower L / S L) / (piUpper L / S L + piLower L / S L))
      atTop (𝓝 (((6 / 5 : ℝ) * chebyshevA - chebyshevA) /
        ((6 / 5 : ℝ) * chebyshevA + chebyshevA))) := hnum.div hden hden_ne
  have hval : ((6 / 5 : ℝ) * chebyshevA - chebyshevA) /
      ((6 / 5 : ℝ) * chebyshevA + chebyshevA) = (1 / 11 : ℝ) := by
    have hA : chebyshevA ≠ 0 := chebyshevA_pos.ne'
    field_simp [hA]; ring
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [hS_top.eventually_gt_atTop 0] with L hSL
  field_simp [hSL.ne']

/-- **§ IX (pp. 389–390) — Chebyshev's Prime-Counting Bounds:**
For every $\varepsilon > 0$, eventually as $x \to \infty$,
$(A - \varepsilon) \frac{x}{\log x} \le \pi(\lfloor x \rfloor_+)
\le \left(\frac{6}{5} A + \varepsilon\right) \frac{x}{\log x}$. -/
theorem primeCounting_chebyshev_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (chebyshevA - ε) * (x / Real.log x) ≤ (Nat.primeCounting ⌊x⌋₊ : ℝ) ∧
      (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ ((6 / 5 : ℝ) * chebyshevA + ε) * (x / Real.log x) := by
  have hlog_x : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
    simpa [Real.rpow_one] using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have hlog2_x : Tendsto (fun x : ℝ ↦ (Real.log x) ^ 2 / x) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have hsqrt_x : Tendsto (fun x : ℝ ↦ Real.sqrt x / x) atTop (𝓝 0) := by
    have h1 : ∀ᶠ x : ℝ in atTop, Real.sqrt x / x = 1 / Real.sqrt x := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [div_eq_div_iff hx.ne' (Real.sqrt_pos.mpr hx).ne', one_mul, Real.mul_self_sqrt hx.le]
    rw [tendsto_congr' h1]
    exact tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have hinv_x : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hlo_div : Tendsto (fun x : ℝ ↦ thetaLower x / x) atTop (𝓝 chebyshevA) := by
    have heq : ∀ᶠ x : ℝ in atTop, thetaLower x / x =
        chebyshevA - (12 / 5 : ℝ) * chebyshevA * (Real.sqrt x / x)
          - (5 / (8 * Real.log 6)) * ((Real.log x) ^ 2 / x)
          - (15 / 4 : ℝ) * (Real.log x / x) - 3 * (1 / x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      unfold thetaLower; field_simp [hx.ne']
    rw [tendsto_congr' heq]
    simpa using ((((tendsto_const_nhds (x := chebyshevA)).sub
      (hsqrt_x.const_mul ((12 / 5 : ℝ) * chebyshevA))).sub
      (hlog2_x.const_mul (5 / (8 * Real.log 6)))).sub
      (hlog_x.const_mul (15 / 4 : ℝ))).sub (hinv_x.const_mul 3)
  have hhi_div : Tendsto (fun x : ℝ ↦ thetaUpper x / x) atTop (𝓝 ((6 / 5 : ℝ) * chebyshevA)) := by
    have heq : ∀ᶠ x : ℝ in atTop, thetaUpper x / x =
        (6 / 5 : ℝ) * chebyshevA - chebyshevA * (Real.sqrt x / x)
          + (5 / (4 * Real.log 6)) * ((Real.log x) ^ 2 / x)
          + (5 / 2 : ℝ) * (Real.log x / x) + 2 * (1 / x) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      unfold thetaUpper; field_simp [hx.ne']
    rw [tendsto_congr' heq]
    simpa using ((((tendsto_const_nhds (x := (6 / 5 : ℝ) * chebyshevA)).sub
      (hsqrt_x.const_mul chebyshevA)).add
      (hlog2_x.const_mul (5 / (4 * Real.log 6)))).add
      (hlog_x.const_mul (5 / 2 : ℝ))).add (hinv_x.const_mul 2)
  have hint := Chebyshev.integral_theta_div_log_sq_isLittleO.bound (by linarith : 0 < ε / 2)
  have hev_lo := hlo_div.eventually (Ici_mem_nhds (by linarith : chebyshevA - ε / 2 < chebyshevA))
  have hev_hi := hhi_div.eventually
    (Iic_mem_nhds (by linarith : (6 / 5 : ℝ) * chebyshevA < (6 / 5 : ℝ) * chebyshevA + ε / 2))
  filter_upwards [eventually_ge_atTop (2 : ℝ), hint, hev_lo, hev_hi] with x hx hint_x hlo_x hhi_x
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have habel := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hth := theta_bounds_eq7 (by linarith : 1 ≤ x)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ x / Real.log x)]
    at hint_x
  have hint_abs := abs_le.mp hint_x
  have htheta_lo : (chebyshevA - ε / 2) * (x / Real.log x) ≤ Chebyshev.theta x / Real.log x := by
    have h1 : (chebyshevA - ε / 2) * x ≤ thetaLower x := (le_div_iff₀ hx0).mp hlo_x
    have h2 : (chebyshevA - ε / 2) * x ≤ Chebyshev.theta x := h1.trans hth.1.le
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h2 hlog_pos.le
  have htheta_hi : Chebyshev.theta x / Real.log x ≤
      ((6 / 5 : ℝ) * chebyshevA + ε / 2) * (x / Real.log x) := by
    have h1 : thetaUpper x ≤ ((6 / 5 : ℝ) * chebyshevA + ε / 2) * x := (div_le_iff₀ hx0).mp hhi_x
    have h2 : Chebyshev.theta x ≤ ((6 / 5 : ℝ) * chebyshevA + ε / 2) * x := hth.2.le.trans h1
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right h2 hlog_pos.le
  constructor <;> linarith

end SovietLean.Chebyshev1852
