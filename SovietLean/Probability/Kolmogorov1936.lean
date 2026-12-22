module

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Kolmogorov (1936), *Foundations of the theory of Markov chains with infinitely many states*

Entry: `entries/probability/1936-kolmogorov-markoffsche-ketten/`.

A. N. Kolmogorov, *Anfangsgründe der Theorie der Markoffschen Ketten mit unendlich vielen
möglichen Zuständen*, Matematicheskii Sbornik (N.S.) 1(43) (1936), no. 4, 607–610.

## The paper

In this four-page note (later expanded in his 1937 *Bull. Univ. Moscou* memoir), Kolmogorov lays
the foundations of the theory of discrete-time Markov chains on a countably infinite state space.
Starting from one-step transition probabilities $P_{ij} \ge 0$ with $\sum_j P_{ij} = 1$, he
defines the $n$-step transition probabilities $P^{(n)}_{ij}$ via the Chapman–Kolmogorov
equations, introduces first-passage probabilities $L^{(n)}_{ij}$ and total hitting probabilities
$L_{ij} = \sum_{n=1}^{\infty} L^{(n)}_{ij}$, and develops the classification of states by
communication, period, and recurrence versus transience. He characterizes recurrence by both the
return-probability condition $L_{ii} = 1$ and the divergence of the Green's series
$\sum_{n=0}^{\infty} P^{(n)}_{ii} = \infty$, establishes solidarity of period and recurrence
across communicating classes, proves that $P^{(n)}_{ji} \to 0$ whenever $i$ is transient, and
investigates the ergodic limit behaviour of $P^{(n)}_{ij}$ as $n \to \infty$.

In the finite-state setting, this framework subsumes and extends Markov (1906): rather than
requiring every one-step transition probability $p_{ij}$ to be strictly positive, irreducibility
and aperiodicity suffice for primitivity, existence and uniqueness of a strictly positive
stationary distribution $\pi$, and uniform geometric convergence $P^{(n)}_{ij} \to \pi_j$.

## Formal version

| Paper | Lean | Status |
|---|---|---|
| $n$-step stochasticity $\sum_j P^{(n)}_{ij} = 1$ | `hasSum_step_one` | proved |
| Chapman–Kolmogorov equation | `chapman_kolmogorov` | proved |
| Communication is an equivalence relation | `communicates_equivalence` | proved |
| Solidarity of period | `period_eq_of_communicates` | proved |
| First-passage decomposition | `step_succ_eq_sum_firstHit` | proved |
| Recurrence criterion ($L_{ii} = 1$) | `isRecurrent_iff_tsum_firstHit_eq_one` | proved |
| Solidarity of recurrence and transience | `isRecurrent_iff_of_communicates` | proved |
| Transient decay ($P^{(n)}_{ji} \to 0$) | `tendsto_zero_of_isTransient` | proved |
| Irreducible aperiodic $\implies$ primitive | `isPrimitive_of_irreducible_aperiodic` | proved |
| Finite primitive ergodic theorem | `ergodic_theorem_primitive` | proved |
| Finite irreducible aperiodic ergodic | `ergodic_theorem_finite_irreducible_aperiodic` | proved |
| Erdős–Feller–Pollard discrete renewal theorem | `renewal_tendsto_inv_mean` | proved |
| Mean return time lower bound ($\mu_j \ge 1$) | `meanReturnTime_ge_one_of_isRecurrent` | proved |
| Diagonal aperiodic limit ($P^{(n)}_{jj} \to 1/\mu_j$) | `tendsto_step_self_of_recurrent_aperiodic` | proved |
| Periodic diagonal limit ($P^{(md)}_{jj} \to d/\mu_j$) | `tendsto_step_periodic` | proved |
| Solidarity of positive & null recurrence | `isPositiveRecurrent_iff_of_communicates` | proved |
| Off-diagonal aperiodic limit ($P^{(n)}_{ij} \to 1/\mu_j$) | `tendsto_step_of_irreducible_aperiodic` | proved |
| Cesàro ergodic theorem (all periods $d \ge 1$) | `tendsto_cesaro_of_irreducible_recurrent` | proved |
| Stationary distribution iff positive recurrent | `exists_stationary_iff_positiveRecurrent` | proved |
| Existence & uniqueness of $\pi_j = 1/\mu_j$ | `exists_unique_stationary_of_positiveRecurrent` | proved |

All Markov chain declarations above are inside `SovietLean.Kolmogorov1936.CountableChain`
(with `renewal_tendsto_inv_mean` in `SovietLean.Kolmogorov1936`).

## How the formal statements match the source

* **Countable state space and transition kernel.** Kolmogorov works with states indexed by
  positive integers $i, j = 1, 2, \dots$; here the state space is any countable type `ι`
  (`[Countable ι]`), and a chain `P : CountableChain ι` records transition probabilities
  `P.p i j ≥ 0` with `HasSum (P.p i) 1`. The $n$-step transition probabilities `P.step n i j` are
  defined recursively with `P.step 0 i j = δ_{ij}` and
  `P.step (n + 1) i k = ∑' j, P.step n i j * P.p j k`.
* **Communication and period.** `P.Communicates i j` means
  `(∃ m, 0 < P.step m i j) ∧ (∃ n, 0 < P.step n j i)`. Allowing `m = 0` makes `P.Communicates`
  reflexive on all of `ι`, hence an equivalence relation on the entire state space. The period
  `P.period i` is the greatest common divisor (`setGcd`) of the positive return times
  `{n : ℕ | 0 < n ∧ 0 < P.step n i i}` (with the standard convention `0` when no positive return
  time exists).
* **First-passage probabilities and recurrence.** The paper's first-passage probabilities
  $L^{(n)}_{ji}$ (probability of reaching $i$ for the first time at step $n$, starting from $j$)
  are defined analytically via taboo transition probabilities `P.taboo i n j k` avoiding $i$ at
  steps $1, \dots, n$, setting `P.firstHit i 0 j = 0` and
  `P.firstHit i (n + 1) j = ∑' l, P.taboo i n j l * P.p l i`. Recurrence is defined via
  divergence of the Green's series (`P.IsRecurrent i := ¬ Summable (fun n ↦ P.step n i i)`), and
  shown equivalent both to `P.greenSeries i = ⊤` (in `ENNReal`) and to
  `∑' m, P.firstHit i m i = 1`.
* **Finite-state ergodic theorem.** When `[Fintype ι] [Nonempty ι]`, `ι` is automatically
  countable so the same `CountableChain ι` structure applies directly. Primitivity is proved from
  irreducibility and aperiodicity via a self-contained Frobenius/Schur lemma on additive
  subsemigroups of `ℕ` with `gcd = 1`. Existence, uniqueness, strict positivity of the stationary
  distribution, and uniform geometric convergence `|P.step n i j - π j| ≤ C * r ^ n` are proved
  by Dobrushin/Markov contraction on the strictly positive power `P^m`, extending the `m = 1`
  contraction of `SovietLean.Markov1906`.

* **Infinite-state ergodic theory (positive recurrence, null recurrence, stationary distributions,
  periodic and Cesàro limits).** For any recurrent state `j`, the mean return time is defined in
  `ENNReal` as `P.meanReturnTime j = ∑' n, (n : ENNReal) * ENNReal.ofReal (P.firstHit j n j)`,
  distinguishing positive recurrence (`P.meanReturnTime j ≠ ⊤`) from null recurrence
  (`P.meanReturnTime j = ⊤`). A self-contained proof of the Erdős–Feller–Pollard (1949) discrete
  renewal theorem (`renewal_tendsto_inv_mean`) yields the diagonal aperiodic limit
  `P^{(n)}_{jj} → (μ_j)⁻¹`, its periodic decimation `P^{(md)}_{jj} → d (μ_j)⁻¹`, solidarity of
  positive and null recurrence across communicating classes, the off-diagonal aperiodic limit
  `P^{(n)}_{ij} → (μ_j)⁻¹`, the Cesàro ergodic theorem for arbitrary period `d ≥ 1`, and the
  characterization that an irreducible countable chain admits a stationary probability distribution
  `π` if and only if it is positive recurrent, in which case `π` is unique and given explicitly by
  `π j = (P.meanReturnTime j)⁻¹.toReal > 0`.
-/

@[expose] public section

set_option linter.unusedSectionVars false

open Filter Finset
open scoped Topology

namespace SovietLean.Kolmogorov1936

/-! ## Helper lemmas on `setGcd` and additive subsemigroups of `ℕ` -/

open Classical in
/-- Greatest common divisor of a set of natural numbers (returning `0` if every element is `0`). -/
noncomputable def setGcd (S : Set ℕ) : ℕ :=
  if ∃ n ∈ S, 0 < n then sSup {d : ℕ | ∀ n ∈ S, d ∣ n} else 0

theorem setGcd_dvd {S : Set ℕ} {n : ℕ} (hn : n ∈ S) : setGcd S ∣ n := by
  classical
  unfold setGcd
  split_ifs with h
  · obtain ⟨n₀, hn₀S, hn₀pos⟩ := h
    have hmem : sSup {d : ℕ | ∀ m ∈ S, d ∣ m} ∈ {d : ℕ | ∀ m ∈ S, d ∣ m} :=
      Nat.sSup_mem ⟨1, fun _ _ ↦ one_dvd _⟩
        ⟨n₀, fun d hd ↦ Nat.le_of_dvd hn₀pos (hd n₀ hn₀S)⟩
    exact hmem n hn
  · push Not at h
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero (h n hn)
    simp [hn0]

theorem dvd_setGcd {S : Set ℕ} {k : ℕ} (hk : ∀ n ∈ S, k ∣ n) : k ∣ setGcd S := by
  classical
  unfold setGcd
  split_ifs with h
  · obtain ⟨n₀, hn₀S, hn₀pos⟩ := h
    set D : Set ℕ := {d : ℕ | ∀ m ∈ S, d ∣ m}
    have hD_ne : D.Nonempty := ⟨1, fun _ _ ↦ one_dvd _⟩
    have hD_bdd : BddAbove D := ⟨n₀, fun d hd ↦ Nat.le_of_dvd hn₀pos (hd n₀ hn₀S)⟩
    have hd_mem : sSup D ∈ D := Nat.sSup_mem hD_ne hD_bdd
    have hd_pos : 0 < sSup D := lt_of_lt_of_le Nat.one_pos (le_csSup hD_bdd (fun _ _ ↦ one_dvd _))
    have hk_ne : k ≠ 0 := by
      rintro rfl
      exact Nat.ne_of_gt hn₀pos (zero_dvd_iff.mp (hk n₀ hn₀S))
    have hlcm_mem : Nat.lcm k (sSup D) ∈ D := fun m hm ↦ Nat.lcm_dvd (hk m hm) (hd_mem m hm)
    have hlcm_le : Nat.lcm k (sSup D) ≤ sSup D := le_csSup hD_bdd hlcm_mem
    have hlcm_pos : 0 < Nat.lcm k (sSup D) :=
      Nat.pos_of_ne_zero (Nat.lcm_ne_zero hk_ne (Nat.ne_of_gt hd_pos))
    have hd_le : sSup D ≤ Nat.lcm k (sSup D) :=
      Nat.le_of_dvd hlcm_pos (Nat.dvd_lcm_right k (sSup D))
    have hlcm_eq : Nat.lcm k (sSup D) = sSup D := le_antisymm hlcm_le hd_le
    rw [← hlcm_eq]
    exact Nat.dvd_lcm_left k (sSup D)
  · exact dvd_zero k

theorem setGcd_pos_of_exists_pos {S : Set ℕ} (h : ∃ n ∈ S, 0 < n) : 0 < setGcd S := by
  classical
  unfold setGcd
  split_ifs
  obtain ⟨n₀, hn₀S, hn₀pos⟩ := h
  have hD_bdd : BddAbove {d : ℕ | ∀ m ∈ S, d ∣ m} :=
    ⟨n₀, fun d hd ↦ Nat.le_of_dvd hn₀pos (hd n₀ hn₀S)⟩
  exact lt_of_lt_of_le Nat.one_pos (le_csSup hD_bdd (fun _ _ ↦ one_dvd _))

/-- If `S` contains a positive element, some finite subset `F ⊆ S` of positive elements has the
same `gcd` as `S`. -/
theorem exists_finset_gcd_eq_setGcd {S : Set ℕ} (h : ∃ n ∈ S, 0 < n) :
    ∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S ∧ 0 < x) ∧ F.gcd (id : ℕ → ℕ) = setGcd S := by
  classical
  obtain ⟨n₀, hn₀S, hn₀pos⟩ := h
  let P : ℕ → Prop := fun g ↦
    0 < g ∧ ∃ F : Finset ℕ, (∀ x ∈ F, x ∈ S ∧ 0 < x) ∧ F.gcd (id : ℕ → ℕ) = g
  have hP : ∃ g, P g := ⟨n₀, hn₀pos, {n₀}, by simp [hn₀S, hn₀pos], by simp⟩
  set g := Nat.find hP with hg_def
  obtain ⟨hg_pos, F, hFS, hFg⟩ := Nat.find_spec hP
  rw [← hg_def] at hg_pos hFg
  refine ⟨F, hFS, le_antisymm ?_ ?_⟩
  · refine Nat.le_of_dvd (setGcd_pos_of_exists_pos ⟨n₀, hn₀S, hn₀pos⟩) ?_
    rw [hFg]
    refine dvd_setGcd fun n hn ↦ ?_
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · exact dvd_zero _
    · let F' : Finset ℕ := insert n F
      have hF'S : ∀ x ∈ F', x ∈ S ∧ 0 < x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxF
        · exact ⟨hn, hn_pos⟩
        · exact hFS x hxF
      have hF'g : F'.gcd (id : ℕ → ℕ) = Nat.gcd n g := by
        dsimp only [F']
        rw [Finset.gcd_insert, hFg]
        rfl
      have hgcd_pos : 0 < Nat.gcd n g := Nat.gcd_pos_of_pos_left g hn_pos
      have hle : g ≤ Nat.gcd n g := Nat.find_min' hP ⟨hgcd_pos, F', hF'S, hF'g⟩
      have hge : Nat.gcd n g ≤ g := Nat.gcd_le_right n hg_pos
      have heq : Nat.gcd n g = g := le_antisymm hge hle
      rw [← heq]
      exact Nat.gcd_dvd_left n g
  · refine Nat.le_of_dvd (by rw [hFg]; exact hg_pos) ?_
    exact Finset.dvd_gcd (f := (id : ℕ → ℕ)) fun x hx ↦ setGcd_dvd (hFS x hx).1

/-- Bézout decomposition for the `gcd` of a finite set of natural numbers, split into positive
and negative `ℕ`-linear combinations. -/
theorem finset_gcd_eq_sub_linear_comb (F : Finset ℕ) :
    ∃ p q : ℕ → ℕ,
      (∑ x ∈ F, (p x : ℤ) * (x : ℤ)) - (∑ x ∈ F, (q x : ℤ) * (x : ℤ)) =
        ((F.gcd (id : ℕ → ℕ) : ℕ) : ℤ) := by
  classical
  induction F using Finset.induction with
  | empty =>
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, by simp⟩
  | @insert a s has ih =>
    obtain ⟨p, q, hpq⟩ := ih
    set g : ℕ := s.gcd (id : ℕ → ℕ)
    have hbez : (Nat.gcd a g : ℤ) = (a : ℤ) * Nat.gcdA a g + (g : ℤ) * Nat.gcdB a g :=
      Nat.gcd_eq_gcd_ab a g
    let u₁ : ℕ := (Nat.gcdA a g).toNat
    let u₂ : ℕ := (-Nat.gcdA a g).toNat
    let v₁ : ℕ := (Nat.gcdB a g).toNat
    let v₂ : ℕ := (-Nat.gcdB a g).toNat
    have hu : (u₁ : ℤ) - (u₂ : ℤ) = Nat.gcdA a g := by
      dsimp [u₁, u₂]; omega
    have hv : (v₁ : ℤ) - (v₂ : ℤ) = Nat.gcdB a g := by
      dsimp [v₁, v₂]; omega
    refine ⟨fun x ↦ if x = a then u₁ else v₁ * p x + v₂ * q x,
            fun x ↦ if x = a then u₂ else v₁ * q x + v₂ * p x, ?_⟩
    rw [Finset.gcd_insert, Finset.sum_insert has, Finset.sum_insert has]
    simp only [↓reduceIte]
    have hsum1 : ∑ x ∈ s, ((if x = a then u₁ else v₁ * p x + v₂ * q x : ℕ) : ℤ) * (x : ℤ) =
        (v₁ : ℤ) * (∑ x ∈ s, (p x : ℤ) * (x : ℤ)) +
          (v₂ : ℤ) * (∑ x ∈ s, (q x : ℤ) * (x : ℤ)) := by
      have : ∀ x ∈ s, ((if x = a then u₁ else v₁ * p x + v₂ * q x : ℕ) : ℤ) * (x : ℤ) =
          (v₁ : ℤ) * ((p x : ℤ) * (x : ℤ)) + (v₂ : ℤ) * ((q x : ℤ) * (x : ℤ)) := by
        intro x hx
        have hxa : x ≠ a := fun h ↦ has (h ▸ hx)
        simp only [hxa, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hsum2 : ∑ x ∈ s, ((if x = a then u₂ else v₁ * q x + v₂ * p x : ℕ) : ℤ) * (x : ℤ) =
        (v₁ : ℤ) * (∑ x ∈ s, (q x : ℤ) * (x : ℤ)) +
          (v₂ : ℤ) * (∑ x ∈ s, (p x : ℤ) * (x : ℤ)) := by
      have : ∀ x ∈ s, ((if x = a then u₂ else v₁ * q x + v₂ * p x : ℕ) : ℤ) * (x : ℤ) =
          (v₁ : ℤ) * ((q x : ℤ) * (x : ℤ)) + (v₂ : ℤ) * ((p x : ℤ) * (x : ℤ)) := by
        intro x hx
        have hxa : x ≠ a := fun h ↦ has (h ▸ hx)
        simp only [hxa, ↓reduceIte, Nat.cast_add, Nat.cast_mul]
        ring
      rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hsum1, hsum2]
    have hgcd_eq : ((GCDMonoid.gcd (id a) g : ℕ) : ℤ) = (Nat.gcd a g : ℤ) := rfl
    rw [hgcd_eq, hbez, ← hu, ← hv, ← hpq]
    ring

/-- **Schur / Frobenius coin-problem lemma.** Any additive subsemigroup `S ⊆ ℕ` containing a
positive element and having `setGcd S = 1` contains all sufficiently large natural numbers. -/
theorem exists_forall_ge_mem_of_add_closed_gcd_one {S : Set ℕ}
    (hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (hpos : ∃ n ∈ S, 0 < n) (hgcd : setGcd S = 1) :
    ∃ N : ℕ, ∀ n ≥ N, n ∈ S := by
  classical
  have hmul : ∀ c : ℕ, 0 < c → ∀ a ∈ S, c * a ∈ S := by
    intro c hc a ha
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hc)
    clear hc
    induction k with
    | zero => simpa using ha
    | succ k ih =>
      rw [Nat.succ_mul]
      exact hadd _ ih a ha
  have hlin : ∀ (F : Finset ℕ) (c : ℕ → ℕ), (∀ x ∈ F, x ∈ S) →
      0 < ∑ x ∈ F, c x * x → (∑ x ∈ F, c x * x) ∈ S := by
    intro F
    induction F using Finset.induction with
    | empty => intro _ _ h; simp at h
    | @insert a s has ih =>
      intro c hc hsum
      rw [Finset.sum_insert has] at hsum ⊢
      rcases Nat.eq_zero_or_pos (c a * a) with ha0 | hapos
      · rw [ha0, zero_add] at hsum ⊢
        exact ih c (fun x hx ↦ hc x (Finset.mem_insert_of_mem hx)) hsum
      · have hca : 0 < c a := Nat.pos_of_mul_pos_right hapos
        have hmem_a : c a * a ∈ S := hmul (c a) hca a (hc a (Finset.mem_insert_self a s))
        rcases Nat.eq_zero_or_pos (∑ x ∈ s, c x * x) with hs0 | hspos
        · rw [hs0, add_zero]; exact hmem_a
        · exact hadd _ hmem_a _
            (ih c (fun x hx ↦ hc x (Finset.mem_insert_of_mem hx)) hspos)
  obtain ⟨F, hFS, hFg⟩ := exists_finset_gcd_eq_setGcd hpos
  rw [hgcd] at hFg
  obtain ⟨p, q, hpq⟩ := finset_gcd_eq_sub_linear_comb F
  rw [hFg] at hpq
  set A : ℕ := ∑ x ∈ F, p x * x
  set B : ℕ := ∑ x ∈ F, q x * x
  have hAB : (A : ℤ) - (B : ℤ) = 1 := by
    simpa [A, B, Nat.cast_sum, Nat.cast_mul] using hpq
  have hAB_nat : A = B + 1 := by omega
  have hA_mem : A ∈ S := hlin F p (fun x hx ↦ (hFS x hx).1) (by omega)
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · have h1 : 1 ∈ S := by rw [hB0, zero_add] at hAB_nat; rwa [← hAB_nat]
    refine ⟨1, fun n hn ↦ ?_⟩
    simpa using hmul n hn 1 h1
  · have hB_mem : B ∈ S := hlin F q (fun x hx ↦ (hFS x hx).1) hBpos
    refine ⟨B * B, fun n hn ↦ ?_⟩
    set qn := n / B
    set rn := n % B
    have hdiv : n = B * qn + rn := (Nat.div_add_mod n B).symm
    have hrn : rn < B := Nat.mod_lt n hBpos
    have hqn : B ≤ qn := (Nat.le_div_iff_mul_le hBpos).mpr hn
    have hsub_pos : 0 < qn - rn := by omega
    have hdecomp : n = (qn - rn) * B + rn * A := by
      have : (qn - rn) * B + rn * (B + 1) = B * qn + rn := by
        zify [show rn ≤ qn by omega]
        ring
      rw [hAB_nat, this, ← hdiv]
    rw [hdecomp]
    rcases Nat.eq_zero_or_pos rn with hr0 | hrpos
    · simpa [hr0] using hmul (qn - rn) hsub_pos B hB_mem
    · exact hadd _ (hmul (qn - rn) hsub_pos B hB_mem) _ (hmul rn hrpos A hA_mem)

/-! ## Section 1: Countable-state Markov chains and Chapman–Kolmogorov -/

/-- A discrete-time homogeneous Markov chain on a countable state space `ι`, specified by its
one-step transition probabilities `p i j ≥ 0` with `∑' j, p i j = 1`. -/
structure CountableChain (ι : Type*) [Countable ι] where
  /-- One-step transition probability `p_{ij}` from state `i` to state `j`. -/
  p : ι → ι → ℝ
  /-- Transition probabilities are nonnegative. -/
  nonneg : ∀ i j, 0 ≤ p i j
  /-- Each row sums to `1`: `∑' j, p i j = 1`. -/
  hasSum_one : ∀ i, HasSum (p i) 1

namespace CountableChain

variable {ι : Type*} [Countable ι]

theorem summable_p (P : CountableChain ι) (i : ι) : Summable (P.p i) :=
  (P.hasSum_one i).summable

theorem tsum_p (P : CountableChain ι) (i : ι) : ∑' j, P.p i j = 1 :=
  (P.hasSum_one i).tsum_eq

theorem p_le_one (P : CountableChain ι) (i j : ι) : P.p i j ≤ 1 :=
  le_hasSum (P.hasSum_one i) j (fun k _ ↦ P.nonneg i k)

open Classical in
/-- The `n`-step transition probability `P^{(n)}_{ij}`, defined recursively by
`P^{(0)}_{ij} = δ_{ij}` and `P^{(n+1)}_{ik} = ∑'_j P^{(n)}_{ij} p_{jk}`. -/
noncomputable def step (P : CountableChain ι) : ℕ → ι → ι → ℝ
  | 0, i, j => if i = j then 1 else 0
  | n + 1, i, k => ∑' j, P.step n i j * P.p j k

open Classical in
theorem step_zero (P : CountableChain ι) (i j : ι) :
    P.step 0 i j = if i = j then 1 else 0 := rfl

theorem step_succ (P : CountableChain ι) (n : ℕ) (i k : ι) :
    P.step (n + 1) i k = ∑' j, P.step n i j * P.p j k := rfl

theorem step_one (P : CountableChain ι) (i j : ι) :
    P.step 1 i j = P.p i j := by
  classical
  rw [step_succ]
  have hrew : (fun k ↦ P.step 0 i k * P.p k j) = fun k ↦ if k = i then P.p i j else 0 := by
    funext k
    rw [step_zero]
    by_cases hki : k = i
    · subst hki; simp
    · have hik : i ≠ k := Ne.symm hki
      simp [hki, hik]
  rw [hrew, tsum_ite_eq]

theorem step_nonneg (P : CountableChain ι) (n : ℕ) (i j : ι) :
    0 ≤ P.step n i j := by
  classical
  induction n generalizing i j with
  | zero =>
    rw [step_zero]
    split_ifs <;> norm_num
  | succ n ih =>
    rw [step_succ]
    exact tsum_nonneg fun l ↦ mul_nonneg (ih i l) (P.nonneg l j)

/-- Helper: Tonelli / Fubini for nonnegative summable products indexed by `ι × ι`. -/
private theorem summable_prod_of_row_bound {f : ι → ι → ℝ}
    (hf : ∀ j k, 0 ≤ f j k)
    (hrow : ∀ j, Summable (fun k ↦ f j k))
    (houter : Summable (fun j ↦ ∑' k, f j k)) :
    Summable (Function.uncurry f) :=
  (summable_prod_of_nonneg (f := Function.uncurry f) (fun p ↦ hf p.1 p.2)).mpr ⟨hrow, houter⟩

/-- Helper: swap the order of summation for a nonnegative product-summable double series. -/
private theorem tsum_swap_of_nonneg {f : ι → ι → ℝ}
    (hf : ∀ j k, 0 ≤ f j k)
    (hprod : Summable (Function.uncurry f)) :
    (∑' k, ∑' j, f j k) = ∑' j, ∑' k, f j k := by
  have hswap : Summable (fun p : ι × ι ↦ f p.2 p.1) :=
    (Equiv.summable_iff (Equiv.prodComm ι ι)).mpr hprod
  have hrow1 : ∀ k, Summable (fun j ↦ f j k) :=
    ((summable_prod_of_nonneg (f := fun p : ι × ι ↦ f p.2 p.1) (fun p ↦ hf p.2 p.1)).mp hswap).1
  have hrow2 : ∀ j, Summable (fun k ↦ f j k) :=
    ((summable_prod_of_nonneg (f := Function.uncurry f) (fun p ↦ hf p.1 p.2)).mp hprod).1
  have h1 : (∑' k, ∑' j, f j k) = ∑' p : ι × ι, f p.2 p.1 :=
    (hswap.tsum_prod' hrow1).symm
  have h2 : (∑' j, ∑' k, f j k) = ∑' p : ι × ι, f p.1 p.2 :=
    (hprod.tsum_prod' hrow2).symm
  rw [h1, h2]
  exact Equiv.tsum_eq (Equiv.prodComm ι ι) (fun p : ι × ι ↦ f p.1 p.2)

/-- Every row of the `n`-step transition matrix sums to `1`: `∑' j, P^{(n)}_{ij} = 1`. -/
theorem hasSum_step_one (P : CountableChain ι) (n : ℕ) (i : ι) :
    HasSum (P.step n i) 1 := by
  classical
  induction n with
  | zero =>
    have hrew : P.step 0 i = fun j ↦ if j = i then (1 : ℝ) else 0 := by
      funext j
      rw [step_zero]
      simp [eq_comm]
    rw [hrew]
    exact hasSum_ite_eq i (1 : ℝ)
  | succ n ih =>
    have hf : ∀ j k, 0 ≤ P.step n i j * P.p j k :=
      fun j k ↦ mul_nonneg (P.step_nonneg n i j) (P.nonneg j k)
    have hprod : Summable (Function.uncurry fun j k ↦ P.step n i j * P.p j k) := by
      refine summable_prod_of_row_bound hf
        (fun j ↦ (P.summable_p j).mul_left (P.step n i j)) ?_
      have : (fun j ↦ ∑' k, P.step n i j * P.p j k) = P.step n i := by
        funext j
        rw [tsum_mul_left, P.tsum_p j, mul_one]
      rw [this]
      exact ih.summable
    have hswap : Summable (fun p : ι × ι ↦ P.step n i p.2 * P.p p.2 p.1) :=
      (Equiv.summable_iff (Equiv.prodComm ι ι)).mpr hprod
    have hsumm_outer : Summable (fun k ↦ ∑' j, P.step n i j * P.p j k) :=
      ((summable_prod_of_nonneg (f := fun p : ι × ι ↦ P.step n i p.2 * P.p p.2 p.1)
        (fun p ↦ hf p.2 p.1)).mp hswap).2
    have hsum_eq : ∑' k, ∑' j, P.step n i j * P.p j k = 1 := by
      rw [tsum_swap_of_nonneg hf hprod]
      simp_rw [tsum_mul_left, P.tsum_p, mul_one]
      exact ih.tsum_eq
    rw [← hsum_eq]
    exact hsumm_outer.hasSum

theorem summable_step (P : CountableChain ι) (n : ℕ) (i : ι) :
    Summable (P.step n i) :=
  (P.hasSum_step_one n i).summable

theorem tsum_step (P : CountableChain ι) (n : ℕ) (i : ι) :
    ∑' j, P.step n i j = 1 :=
  (P.hasSum_step_one n i).tsum_eq

theorem step_le_one (P : CountableChain ι) (n : ℕ) (i j : ι) :
    P.step n i j ≤ 1 :=
  le_hasSum (P.hasSum_step_one n i) j (fun k _ ↦ P.step_nonneg n i k)

theorem summable_step_mul_step (P : CountableChain ι) (m n : ℕ) (i k : ι) :
    Summable (fun j ↦ P.step m i j * P.step n j k) :=
  Summable.of_nonneg_of_le
    (fun j ↦ mul_nonneg (P.step_nonneg m i j) (P.step_nonneg n j k))
    (fun j ↦ mul_le_of_le_one_right (P.step_nonneg m i j) (P.step_le_one n j k))
    (P.summable_step m i)

/-- **Chapman–Kolmogorov equation** for countable-state Markov chains:
`P^{(m + n)}_{ik} = ∑' j, P^{(m)}_{ij} P^{(n)}_{jk}`. -/
theorem chapman_kolmogorov (P : CountableChain ι) (m n : ℕ) (i k : ι) :
    P.step (m + n) i k = ∑' j, P.step m i j * P.step n j k := by
  classical
  induction n generalizing k with
  | zero =>
    have hrew : (fun j ↦ P.step m i j * P.step 0 j k) =
        fun j ↦ if j = k then P.step m i k else 0 := by
      funext j
      rw [step_zero]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [add_zero, hrew, tsum_ite_eq]
  | succ n ih =>
    rw [← add_assoc, step_succ]
    have hrew : ∀ l, P.step (m + n) i l * P.p l k =
        ∑' j, P.step m i j * (P.step n j l * P.p l k) := by
      intro l
      rw [ih l, ← tsum_mul_right]
      congr 1; funext j; ring
    simp_rw [hrew]
    have hf : ∀ j l, 0 ≤ P.step m i j * (P.step n j l * P.p l k) :=
      fun j l ↦ mul_nonneg (P.step_nonneg m i j) (mul_nonneg (P.step_nonneg n j l) (P.nonneg l k))
    have hprod : Summable (Function.uncurry fun j l ↦ P.step m i j * (P.step n j l * P.p l k)) := by
      refine summable_prod_of_row_bound hf
        (fun j ↦ (Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (P.step_nonneg n j l) (P.nonneg l k))
          (fun l ↦ mul_le_of_le_one_right (P.step_nonneg n j l) (P.p_le_one l k))
          (P.summable_step n j)).mul_left (P.step m i j)) ?_
      refine Summable.of_nonneg_of_le
        (fun j ↦ tsum_nonneg fun l ↦ hf j l)
        (fun j ↦ ?_) (P.summable_step m i)
      rw [tsum_mul_left]
      have hle : ∑' l, P.step n j l * P.p l k ≤ 1 := by
        rw [← step_succ]
        exact P.step_le_one (n + 1) j k
      exact mul_le_of_le_one_right (P.step_nonneg m i j) hle
    rw [tsum_swap_of_nonneg hf hprod]
    congr 1; funext j
    rw [tsum_mul_left, ← step_succ]

theorem step_add_ge_mul (P : CountableChain ι) (m n : ℕ) (i j k : ι) :
    P.step m i j * P.step n j k ≤ P.step (m + n) i k := by
  rw [P.chapman_kolmogorov m n i k]
  exact (P.summable_step_mul_step m n i k).le_tsum j
    (fun l _ ↦ mul_nonneg (P.step_nonneg m i l) (P.step_nonneg n l k))

theorem step_add_add_ge (P : CountableChain ι) (m n k : ℕ) (i j : ι) :
    P.step m i j * P.step n j j * P.step k j i ≤ P.step (m + n + k) i i := by
  have h1 := P.step_add_ge_mul m n i j j
  have h2 := P.step_add_ge_mul (m + n) k i j i
  exact (mul_le_mul_of_nonneg_right h1 (P.step_nonneg k j i)).trans h2

/-! ## Section 2: Classification of states (communication, period, recurrence, transience) -/

/-- State `i` leads to state `j` if `P^{(n)}_{ij} > 0` for some `n : ℕ`. -/
def LeadsTo (P : CountableChain ι) (i j : ι) : Prop :=
  ∃ n : ℕ, 0 < P.step n i j

/-- States `i` and `j` communicate (`i ↔ j`) if each is reachable from the other in some number
of steps. -/
def Communicates (P : CountableChain ι) (i j : ι) : Prop :=
  (∃ m : ℕ, 0 < P.step m i j) ∧ (∃ n : ℕ, 0 < P.step n j i)

theorem communicates_refl (P : CountableChain ι) (i : ι) : P.Communicates i i :=
  ⟨⟨0, by simp [step_zero]⟩, ⟨0, by simp [step_zero]⟩⟩

theorem communicates_symm (P : CountableChain ι) {i j : ι} (h : P.Communicates i j) :
    P.Communicates j i :=
  ⟨h.2, h.1⟩

theorem communicates_trans (P : CountableChain ι) {i j k : ι}
    (h₁ : P.Communicates i j) (h₂ : P.Communicates j k) : P.Communicates i k := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨n₁, hn₁⟩⟩ := h₁
  obtain ⟨⟨m₂, hm₂⟩, ⟨n₂, hn₂⟩⟩ := h₂
  exact ⟨⟨m₁ + m₂, lt_of_lt_of_le (mul_pos hm₁ hm₂) (P.step_add_ge_mul m₁ m₂ i j k)⟩,
         ⟨n₂ + n₁, lt_of_lt_of_le (mul_pos hn₂ hn₁) (P.step_add_ge_mul n₂ n₁ k j i)⟩⟩

/-- Communication is an equivalence relation on the state space `ι`, partitioning `ι` into
communicating classes. -/
theorem communicates_equivalence (P : CountableChain ι) : Equivalence P.Communicates :=
  ⟨P.communicates_refl, fun h ↦ P.communicates_symm h, fun h₁ h₂ ↦ P.communicates_trans h₁ h₂⟩

/-- The set of positive return times `{n ≥ 1 | P^{(n)}_{ii} > 0}` of state `i`. -/
def returnTimes (P : CountableChain ι) (i : ι) : Set ℕ :=
  {n : ℕ | 0 < n ∧ 0 < P.step n i i}

/-- The **period** `d_i` of state `i`: the greatest common divisor of `{n ≥ 1 | P^{(n)}_{ii} > 0}`
(or `0` if state `i` has no positive return time). -/
noncomputable def period (P : CountableChain ι) (i : ι) : ℕ :=
  setGcd (P.returnTimes i)

theorem returnTimes_add_closed (P : CountableChain ι) (i : ι) {a b : ℕ}
    (ha : a ∈ P.returnTimes i) (hb : b ∈ P.returnTimes i) : a + b ∈ P.returnTimes i :=
  ⟨Nat.add_pos_left ha.1 b,
   lt_of_lt_of_le (mul_pos ha.2 hb.2) (P.step_add_ge_mul a b i i i)⟩

/-- **Solidarity of period.** Communicating states have the same period. -/
theorem period_eq_of_communicates (P : CountableChain ι) {i j : ι} (h : P.Communicates i j) :
    P.period i = P.period j := by
  rcases eq_or_ne i j with rfl | hij
  · rfl
  · have hdvd : ∀ a b, a ≠ b → P.Communicates a b → P.period a ∣ P.period b := by
      intro a b hab ⟨⟨m, hm⟩, ⟨k, hk⟩⟩
      have hm_pos : 0 < m := by
        rcases Nat.eq_zero_or_pos m with rfl | hpos
        · simp [step_zero, hab] at hm
        · exact hpos
      have hmk_mem : m + k ∈ P.returnTimes a :=
        ⟨Nat.add_pos_left hm_pos k,
         lt_of_lt_of_le (mul_pos hm hk) (P.step_add_ge_mul m k a b a)⟩
      have hd_mk : P.period a ∣ m + k := setGcd_dvd hmk_mem
      refine dvd_setGcd fun n hn ↦ ?_
      have hmnk_mem : m + n + k ∈ P.returnTimes a :=
        ⟨by omega,
         lt_of_lt_of_le (mul_pos (mul_pos hm hn.2) hk) (P.step_add_add_ge m n k a b)⟩
      have hd_mnk : P.period a ∣ (m + k) + n := by
        rw [show m + k + n = m + n + k by omega]
        exact setGcd_dvd hmnk_mem
      exact (Nat.dvd_add_right hd_mk).mp hd_mnk
    exact Nat.dvd_antisymm (hdvd i j hij h) (hdvd j i hij.symm (P.communicates_symm h))

/-! ### First-passage (taboo) probabilities and Kolmogorov's recurrence criterion -/

open Classical in
/-- Taboo transition probability `P.taboo i n j k`: probability of moving from `j` to `k` in `n`
steps without visiting `i` at any of the steps `1, …, n`. -/
noncomputable def taboo (P : CountableChain ι) (i : ι) : ℕ → ι → ι → ℝ
  | 0, j, k => if j = k then 1 else 0
  | n + 1, j, k => if k = i then 0 else ∑' l, P.taboo i n j l * P.p l k

/-- First-passage probability `P.firstHit i n j` (Kolmogorov's `L^{(n)}_{ji}`): probability of
hitting state `i` for the first time at step `n ≥ 1`, starting from state `j` (with value `0` at
`n = 0`). -/
noncomputable def firstHit (P : CountableChain ι) (i : ι) : ℕ → ι → ℝ
  | 0, _ => 0
  | n + 1, j => ∑' l, P.taboo i n j l * P.p l i

theorem taboo_nonneg (P : CountableChain ι) (i : ι) (n : ℕ) (j k : ι) :
    0 ≤ P.taboo i n j k := by
  classical
  induction n generalizing k with
  | zero =>
    simp only [taboo]; split_ifs <;> norm_num
  | succ n ih =>
    simp only [taboo]
    split_ifs
    · exact le_rfl
    · exact tsum_nonneg fun l ↦ mul_nonneg (ih l) (P.nonneg l k)

theorem taboo_le_step (P : CountableChain ι) (i : ι) (n : ℕ) (j k : ι) :
    P.taboo i n j k ≤ P.step n j k := by
  classical
  induction n generalizing k with
  | zero => simp [taboo, step_zero]
  | succ n ih =>
    simp only [taboo, step_succ]
    split_ifs
    · exact P.step_nonneg (n + 1) j k
    · have hs : Summable (fun l ↦ P.step n j l * P.p l k) := by
        simpa [step_one] using P.summable_step_mul_step n 1 j k
      have ht : Summable (fun l ↦ P.taboo i n j l * P.p l k) :=
        Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (P.taboo_nonneg i n j l) (P.nonneg l k))
          (fun l ↦ mul_le_mul_of_nonneg_right (ih l) (P.nonneg l k)) hs
      exact ht.tsum_le_tsum (fun l ↦ mul_le_mul_of_nonneg_right (ih l) (P.nonneg l k)) hs

theorem firstHit_nonneg (P : CountableChain ι) (i : ι) (n : ℕ) (j : ι) :
    0 ≤ P.firstHit i n j := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    exact tsum_nonneg fun l ↦ mul_nonneg (P.taboo_nonneg i n j l) (P.nonneg l i)

theorem summable_taboo (P : CountableChain ι) (i : ι) (n : ℕ) (j : ι) :
    Summable (P.taboo i n j) :=
  Summable.of_nonneg_of_le (P.taboo_nonneg i n j) (P.taboo_le_step i n j) (P.summable_step n j)

/-- Conservation of probability for taboo and first-passage paths: after `n` steps from `j`,
either the chain has already hit `i` at some step `1 ≤ m ≤ n`, or it is at some state `k` along
a path avoiding `i`. -/
theorem firstHit_conservation (P : CountableChain ι) (i : ι) (n : ℕ) (j : ι) :
    (∑ m ∈ Finset.range (n + 1), P.firstHit i m j) + ∑' k, P.taboo i n j k = 1 := by
  classical
  induction n with
  | zero =>
    have hrew : (fun k ↦ P.taboo i 0 j k) = fun k ↦ if k = j then (1 : ℝ) else 0 := by
      funext k; simp [taboo, eq_comm]
    simp [firstHit, hrew, tsum_ite_eq]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_assoc]
    suffices hstep : P.firstHit i (n + 1) j + ∑' k, P.taboo i (n + 1) j k =
        ∑' l, P.taboo i n j l by
      rw [hstep, ih]
    have hf : ∀ l k, 0 ≤ P.taboo i n j l * P.p l k :=
      fun l k ↦ mul_nonneg (P.taboo_nonneg i n j l) (P.nonneg l k)
    have hprod : Summable (Function.uncurry fun l k ↦ P.taboo i n j l * P.p l k) := by
      refine summable_prod_of_row_bound hf
        (fun l ↦ (P.summable_p l).mul_left (P.taboo i n j l)) ?_
      have : (fun l ↦ ∑' k, P.taboo i n j l * P.p l k) = P.taboo i n j := by
        funext l
        rw [tsum_mul_left, P.tsum_p l, mul_one]
      rw [this]
      exact P.summable_taboo i n j
    have hsplit : ∑' k, (∑' l, P.taboo i n j l * P.p l k) =
        P.firstHit i (n + 1) j + ∑' k, P.taboo i (n + 1) j k := by
      have hdecomp : ∀ k, (∑' l, P.taboo i n j l * P.p l k) =
          (if k = i then ∑' l, P.taboo i n j l * P.p l i else 0) + P.taboo i (n + 1) j k := by
        intro k
        simp only [taboo]
        split_ifs with hki
        · subst hki; simp
        · simp
      have h1 : Summable (fun k ↦ if k = i then ∑' l, P.taboo i n j l * P.p l i else 0) :=
        (hasSum_ite_eq i (∑' l, P.taboo i n j l * P.p l i)).summable
      have h2 : Summable (P.taboo i (n + 1) j) := P.summable_taboo i (n + 1) j
      calc ∑' k, (∑' l, P.taboo i n j l * P.p l k)
          = ∑' k, ((if k = i then ∑' l, P.taboo i n j l * P.p l i else 0) +
              P.taboo i (n + 1) j k) := by
            congr 1; funext k; exact hdecomp k
        _ = (∑' k, if k = i then ∑' l, P.taboo i n j l * P.p l i else 0) +
            ∑' k, P.taboo i (n + 1) j k := h1.tsum_add h2
        _ = P.firstHit i (n + 1) j + ∑' k, P.taboo i (n + 1) j k := by
            rw [tsum_ite_eq i, firstHit]
    rw [← hsplit, tsum_swap_of_nonneg hf hprod]
    simp_rw [tsum_mul_left, P.tsum_p, mul_one]

theorem sum_firstHit_le_one (P : CountableChain ι) (i : ι) (n : ℕ) (j : ι) :
    ∑ m ∈ Finset.range n, P.firstHit i m j ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have h := P.firstHit_conservation i n j
    have hnn : 0 ≤ ∑' k, P.taboo i n j k := tsum_nonneg (P.taboo_nonneg i n j)
    linarith

theorem summable_firstHit (P : CountableChain ι) (i j : ι) :
    Summable (fun m ↦ P.firstHit i m j) :=
  summable_of_sum_range_le (fun m ↦ P.firstHit_nonneg i m j) (fun n ↦ P.sum_firstHit_le_one i n j)

theorem tsum_firstHit_le_one (P : CountableChain ι) (i j : ι) :
    ∑' m, P.firstHit i m j ≤ 1 :=
  (P.summable_firstHit i j).tsum_le_of_sum_range_le (fun n ↦ P.sum_firstHit_le_one i n j)

/-- General first-entrance decomposition of `P^{(n)}_{jk}` with respect to a state `i`:
every path from `j` to `k` of length `n` either avoids `i` at steps `1, …, n` or hits `i` for the
first time at some step `1 ≤ m ≤ n`. -/
theorem step_eq_taboo_add_sum_firstHit (P : CountableChain ι) (i : ι) (n : ℕ) (j k : ι) :
    P.step n j k =
      P.taboo i n j k + ∑ m ∈ Finset.range (n + 1), P.firstHit i m j * P.step (n - m) i k := by
  induction n generalizing k with
  | zero =>
    simp [step_zero, taboo, firstHit]
  | succ n ih =>
    rw [step_succ]
    have hterm : ∀ l, P.step n j l * P.p l k =
        P.taboo i n j l * P.p l k +
          ∑ m ∈ Finset.range (n + 1), P.firstHit i m j * (P.step (n - m) i l * P.p l k) := by
      intro l
      rw [ih l, add_mul, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      ring
    simp_rw [hterm]
    have hs_tab : Summable (fun l ↦ P.taboo i n j l * P.p l k) :=
      Summable.of_nonneg_of_le
        (fun l ↦ mul_nonneg (P.taboo_nonneg i n j l) (P.nonneg l k))
        (fun l ↦ mul_le_of_le_one_right (P.taboo_nonneg i n j l) (P.p_le_one l k))
        (P.summable_taboo i n j)
    have hs_m : ∀ m ∈ Finset.range (n + 1),
        Summable (fun l ↦ P.firstHit i m j * (P.step (n - m) i l * P.p l k)) := by
      intro m _
      have hs1 : Summable (fun l ↦ P.step (n - m) i l * P.p l k) := by
        simpa [step_one] using P.summable_step_mul_step (n - m) 1 i k
      exact hs1.mul_left (P.firstHit i m j)
    have hs_sum : Summable (fun l ↦
        ∑ m ∈ Finset.range (n + 1), P.firstHit i m j * (P.step (n - m) i l * P.p l k)) :=
      summable_sum hs_m
    rw [hs_tab.tsum_add hs_sum, Summable.tsum_finsetSum hs_m]
    have hinner : ∀ m ∈ Finset.range (n + 1),
        ∑' l, P.firstHit i m j * (P.step (n - m) i l * P.p l k) =
          P.firstHit i m j * P.step (n + 1 - m) i k := by
      intro m hm
      rw [tsum_mul_left, ← step_succ]
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show n - m + 1 = n + 1 - m by omega]
    rw [Finset.sum_congr rfl hinner]
    have htop : ∑' l, P.taboo i n j l * P.p l k =
        P.taboo i (n + 1) j k + P.firstHit i (n + 1) j * P.step 0 i k := by
      by_cases hki : k = i
      · subst hki; simp [taboo, firstHit, step_zero]
      · have hik : i ≠ k := Ne.symm hki
        simp [taboo, firstHit, step_zero, hki, hik]
    rw [htop, Finset.sum_range_succ (n := n + 1), Nat.sub_self]
    ring

/-- **First-passage (renewal) decomposition** for `n ≥ 1`:
`P^{(n)}_{ji} = ∑_{m=0}^{n} L^{(m)}_{ji} P^{(n-m)}_{ii}` (where `L^{(0)}_{ji} = 0`). -/
theorem step_succ_eq_sum_firstHit (P : CountableChain ι) (n : ℕ) (j i : ι) :
    P.step (n + 1) j i =
      ∑ m ∈ Finset.range (n + 2), P.firstHit i m j * P.step (n + 1 - m) i i := by
  have h := P.step_eq_taboo_add_sum_firstHit i (n + 1) j i
  simpa only [taboo, ↓reduceIte, zero_add] using h

/-- A state `i` is **transient** if its Green's series `∑_n P^{(n)}_{ii}` converges. -/
def IsTransient (P : CountableChain ι) (i : ι) : Prop :=
  Summable (fun n ↦ P.step n i i)

/-- A state `i` is **recurrent** if its Green's series `∑_n P^{(n)}_{ii}` diverges. -/
def IsRecurrent (P : CountableChain ι) (i : ι) : Prop :=
  ¬ Summable (fun n ↦ P.step n i i)

/-- The Green's series `∑' n, ENNReal.ofReal (P^{(n)}_{ii})` in `[0, ∞]`. -/
noncomputable def greenSeries (P : CountableChain ι) (i : ι) : ENNReal :=
  ∑' n, ENNReal.ofReal (P.step n i i)

theorem isTransient_iff_greenSeries_lt_top (P : CountableChain ι) (i : ι) :
    P.IsTransient i ↔ P.greenSeries i < ⊤ := by
  unfold IsTransient greenSeries
  simp only [ENNReal.ofReal, lt_top_iff_ne_top, ENNReal.tsum_coe_ne_top_iff_summable]
  constructor
  · intro h
    exact NNReal.summable_coe.mp (by simpa [Real.coe_toNNReal _ (P.step_nonneg _ i i)] using h)
  · intro h
    simpa [Real.coe_toNNReal _ (P.step_nonneg _ i i)] using NNReal.summable_coe.mpr h

theorem isRecurrent_iff_greenSeries_eq_top (P : CountableChain ι) (i : ι) :
    P.IsRecurrent i ↔ P.greenSeries i = ⊤ := by
  unfold IsRecurrent
  have h := P.isTransient_iff_greenSeries_lt_top i
  unfold IsTransient at h
  rw [h, not_lt, top_le_iff]

/-- **Solidarity of transience.** Communicating states are either both transient or both
recurrent. -/
theorem isTransient_iff_of_communicates (P : CountableChain ι) {i j : ι}
    (h : P.Communicates i j) : P.IsTransient i ↔ P.IsTransient j := by
  have himp : ∀ a b, P.Communicates a b → P.IsTransient a → P.IsTransient b := by
    intro a b ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ hta
    set c := P.step m a b * P.step k b a
    have hc : 0 < c := mul_pos hm hk
    have hshift : Summable (fun n ↦ P.step (n + (m + k)) a a) :=
      (summable_nat_add_iff (m + k)).mpr hta
    have hle : Summable (fun n ↦ c * P.step n b b) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg hc.le (P.step_nonneg n b b))
        (fun n ↦ ?_) hshift
      have hge := P.step_add_add_ge m n k a b
      rw [show m + n + k = n + (m + k) by omega] at hge
      linarith
    have hmul := hle.mul_left c⁻¹
    have heq : (fun n ↦ c⁻¹ * (c * P.step n b b)) = fun n ↦ P.step n b b := by
      funext n
      rw [inv_mul_cancel_left₀ (ne_of_gt hc)]
    rwa [heq] at hmul
  exact ⟨himp i j h, himp j i (P.communicates_symm h)⟩

/-- **Solidarity of recurrence.** If states `i` and `j` communicate, then `i` is recurrent if and
only if `j` is recurrent. -/
theorem isRecurrent_iff_of_communicates (P : CountableChain ι) {i j : ι}
    (h : P.Communicates i j) : P.IsRecurrent i ↔ P.IsRecurrent j :=
  not_congr (P.isTransient_iff_of_communicates h)

/-- Finite partial-sum upper bound for the renewal convolution `P^{(n)}_{ji}`. -/
private theorem sum_step_succ_le_mul (P : CountableChain ι) (N : ℕ) (j i : ι) :
    ∑ n ∈ Finset.range N, P.step (n + 1) j i ≤
      (∑ m ∈ Finset.range (N + 1), P.firstHit i m j) *
        (∑ r ∈ Finset.range N, P.step r i i) := by
  have hrew : ∑ n ∈ Finset.range N, P.step (n + 1) j i =
      ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 2),
        P.firstHit i m j * P.step (n + 1 - m) i i :=
    Finset.sum_congr rfl fun n _ ↦ P.step_succ_eq_sum_firstHit n j i
  rw [hrew]
  calc ∑ n ∈ Finset.range N, ∑ m ∈ Finset.range (n + 2),
          P.firstHit i m j * P.step (n + 1 - m) i i
      ≤ ∑ m ∈ Finset.range (N + 1), ∑ r ∈ Finset.range N,
          P.firstHit i m j * P.step r i i := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        let S₁ := (Finset.range N).sigma fun n ↦ Finset.range (n + 2)
        let S₂ := (Finset.range (N + 1)).sigma fun _ ↦ Finset.range N
        have hzero : ∑ p ∈ S₁, P.firstHit i p.2 j * P.step (p.1 + 1 - p.2) i i =
            ∑ p ∈ S₁.filter (fun p ↦ 0 < p.2),
              P.firstHit i p.2 j * P.step (p.1 + 1 - p.2) i i := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnf ↦ ?_
          have hm0 : p.2 = 0 := by
            simp only [Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hnf
            exact hnf hp
          simp [hm0, firstHit]
        rw [hzero]
        let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦ ⟨p.2, p.1 + 1 - p.2⟩
        let g : (Σ _ : ℕ, ℕ) → ℝ := fun q ↦ P.firstHit i q.1 j * P.step q.2 i i
        have himg : (S₁.filter (fun p ↦ 0 < p.2)).image f ⊆ S₂ := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          simp only [S₁, S₂, f, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        have hinj : ∀ p₁ ∈ S₁.filter (fun p ↦ 0 < p.2), ∀ p₂ ∈ S₁.filter (fun p ↦ 0 < p.2),
            f p₁ = f p₂ → p₁ = p₂ := by
          intro p₁ hp₁ p₂ hp₂ heq
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          simp only [S₁, f, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range,
            Sigma.mk.inj_iff, heq_eq_eq] at hp₁ hp₂ heq ⊢
          omega
        have hsum_img : ∑ p ∈ S₁.filter (fun p ↦ 0 < p.2),
            P.firstHit i p.2 j * P.step (p.1 + 1 - p.2) i i =
            ∑ q ∈ (S₁.filter (fun p ↦ 0 < p.2)).image f, g q := by
          rw [Finset.sum_image hinj]
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg fun q _ _ ↦
          mul_nonneg (P.firstHit_nonneg i q.1 j) (P.step_nonneg q.2 i i)
    _ = (∑ m ∈ Finset.range (N + 1), P.firstHit i m j) * ∑ r ∈ Finset.range N, P.step r i i := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul]

/-- Lower bound for partial sums of the renewal convolution `P^{(n)}_{ji}`:
for any `M, R`, `∑_{m ≤ M} L^{(m)}_{ji} * ∑_{r < R} P^{(r)}_{ii} ≤ ∑_{n < M + R} P^{(n+1)}_{ji}`. -/
private theorem mul_sum_le_sum_step_succ (P : CountableChain ι) (M R : ℕ) (j i : ι) :
    (∑ m ∈ Finset.range (M + 1), P.firstHit i m j) * (∑ r ∈ Finset.range R, P.step r i i) ≤
      ∑ n ∈ Finset.range (M + R), P.step (n + 1) j i := by
  have hrew : ∑ n ∈ Finset.range (M + R), P.step (n + 1) j i =
      ∑ n ∈ Finset.range (M + R), ∑ m ∈ Finset.range (n + 2),
        P.firstHit i m j * P.step (n + 1 - m) i i :=
    Finset.sum_congr rfl fun n _ ↦ P.step_succ_eq_sum_firstHit n j i
  rw [hrew]
  calc (∑ m ∈ Finset.range (M + 1), P.firstHit i m j) * ∑ r ∈ Finset.range R, P.step r i i
      = ∑ m ∈ Finset.range (M + 1), ∑ r ∈ Finset.range R, P.firstHit i m j * P.step r i i := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ ∑ n ∈ Finset.range (M + R), ∑ m ∈ Finset.range (n + 2),
          P.firstHit i m j * P.step (n + 1 - m) i i := by
        rw [Finset.sum_sigma', Finset.sum_sigma']
        let S₁ := (Finset.range (M + 1)).sigma fun _ ↦ Finset.range R
        let S₂ := (Finset.range (M + R)).sigma fun n ↦ Finset.range (n + 2)
        have hzero : ∑ p ∈ S₁, P.firstHit i p.1 j * P.step p.2 i i =
            ∑ p ∈ S₁.filter (fun p ↦ 0 < p.1), P.firstHit i p.1 j * P.step p.2 i i := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnf ↦ ?_
          have hm0 : p.1 = 0 := by
            simp only [Finset.mem_filter, not_and, not_lt, Nat.le_zero] at hnf
            exact hnf hp
          simp [hm0, firstHit]
        rw [hzero]
        let f : (Σ _ : ℕ, ℕ) → (Σ _ : ℕ, ℕ) := fun p ↦ ⟨p.1 + p.2 - 1, p.1⟩
        let g : (Σ _ : ℕ, ℕ) → ℝ := fun q ↦ P.firstHit i q.2 j * P.step (q.1 + 1 - q.2) i i
        have himg : (S₁.filter (fun p ↦ 0 < p.1)).image f ⊆ S₂ := by
          intro q hq
          obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
          simp only [S₁, S₂, f, Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢
          omega
        have hinj : ∀ p₁ ∈ S₁.filter (fun p ↦ 0 < p.1), ∀ p₂ ∈ S₁.filter (fun p ↦ 0 < p.1),
            f p₁ = f p₂ → p₁ = p₂ := by
          intro p₁ hp₁ p₂ hp₂ heq
          rcases p₁ with ⟨a₁, b₁⟩
          rcases p₂ with ⟨a₂, b₂⟩
          simp only [f, Finset.mem_filter, Sigma.mk.inj_iff, heq_eq_eq] at hp₁ hp₂ heq ⊢
          omega
        have hsum_img : ∑ p ∈ S₁.filter (fun p ↦ 0 < p.1), P.firstHit i p.1 j * P.step p.2 i i =
            ∑ q ∈ (S₁.filter (fun p ↦ 0 < p.1)).image f, g q := by
          rw [Finset.sum_image hinj]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hpos : 0 < p.1 := (Finset.mem_filter.mp hp).2
          have hsub : p.1 + p.2 - 1 + 1 - p.1 = p.2 := by omega
          simp [f, g, hsub]
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg himg fun q _ _ ↦
          mul_nonneg (P.firstHit_nonneg i q.2 j) (P.step_nonneg (q.1 + 1 - q.2) i i)

/-- **Kolmogorov's (1936) recurrence criterion:** a state `i` is recurrent
(`∑_n P^{(n)}_{ii} = ∞`) if and only if the total probability of eventually returning to `i` is
`1` (`∑_m L^{(m)}_{ii} = 1`). -/
theorem isRecurrent_iff_tsum_firstHit_eq_one (P : CountableChain ι) (i : ι) :
    P.IsRecurrent i ↔ ∑' m, P.firstHit i m i = 1 := by
  constructor
  · intro hrec
    by_contra hne
    have hlt : ∑' m, P.firstHit i m i < 1 := lt_of_le_of_ne (P.tsum_firstHit_le_one i i) hne
    have h1 : 0 < 1 - ∑' m, P.firstHit i m i := sub_pos.mpr hlt
    apply hrec
    refine summable_of_sum_range_le (fun n ↦ P.step_nonneg n i i)
      (c := 1 / (1 - ∑' m, P.firstHit i m i)) fun N ↦ ?_
    cases N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact div_nonneg zero_le_one h1.le
    | succ N =>
      have hsplit : ∑ n ∈ Finset.range (N + 1), P.step n i i =
          1 + ∑ n ∈ Finset.range N, P.step (n + 1) i i := by
        rw [Finset.sum_range_succ']
        simp [step_zero]
        ring
      have hconv := P.sum_step_succ_le_mul N i i
      have hF : ∑ m ∈ Finset.range (N + 1), P.firstHit i m i ≤ ∑' m, P.firstHit i m i :=
        (P.summable_firstHit i i).sum_le_tsum (Finset.range (N + 1))
          (fun m _ ↦ P.firstHit_nonneg i m i)
      have hS_le : ∑ r ∈ Finset.range N, P.step r i i ≤
          ∑ r ∈ Finset.range (N + 1), P.step r i i := by
        rw [Finset.sum_range_succ]
        linarith [P.step_nonneg N i i]
      have hS_nn : 0 ≤ ∑ r ∈ Finset.range N, P.step r i i :=
        Finset.sum_nonneg fun r _ ↦ P.step_nonneg r i i
      have hF_nn : 0 ≤ ∑' m, P.firstHit i m i := tsum_nonneg (P.firstHit_nonneg i · i)
      have hkey : ∑ n ∈ Finset.range (N + 1), P.step n i i ≤
          1 + (∑' m, P.firstHit i m i) * ∑ n ∈ Finset.range (N + 1), P.step n i i := by
        calc ∑ n ∈ Finset.range (N + 1), P.step n i i
            = 1 + ∑ n ∈ Finset.range N, P.step (n + 1) i i := hsplit
          _ ≤ 1 + (∑ m ∈ Finset.range (N + 1), P.firstHit i m i) *
                ∑ r ∈ Finset.range N, P.step r i i := by linarith
          _ ≤ 1 + (∑' m, P.firstHit i m i) * ∑ r ∈ Finset.range N, P.step r i i := by
                gcongr
          _ ≤ 1 + (∑' m, P.firstHit i m i) * ∑ r ∈ Finset.range (N + 1), P.step r i i := by
                gcongr
      rw [le_div_iff₀ h1]
      linarith
  · intro hF1 htr
    set G := ∑' n, P.step n i i
    have hshift : Summable (fun n ↦ P.step (n + 1) i i) :=
      (summable_nat_add_iff 1).mpr htr
    have hG_succ : ∑' n, P.step (n + 1) i i = G - 1 := by
      have h1 := htr.tsum_eq_zero_add
      simp only [step_zero, ↓reduceIte] at h1
      linarith
    have hMR : ∀ M R, (∑ m ∈ Finset.range (M + 1), P.firstHit i m i) *
        (∑ r ∈ Finset.range R, P.step r i i) ≤ G - 1 := by
      intro M R
      calc (∑ m ∈ Finset.range (M + 1), P.firstHit i m i) *
              (∑ r ∈ Finset.range R, P.step r i i)
          ≤ ∑ n ∈ Finset.range (M + R), P.step (n + 1) i i :=
            P.mul_sum_le_sum_step_succ M R i i
        _ ≤ ∑' n, P.step (n + 1) i i :=
            hshift.sum_le_tsum (Finset.range (M + R)) (fun n _ ↦ P.step_nonneg (n + 1) i i)
        _ = G - 1 := hG_succ
    have hR : ∀ M, (∑ m ∈ Finset.range (M + 1), P.firstHit i m i) * G ≤ G - 1 := by
      intro M
      have ht : Tendsto (fun R ↦ (∑ m ∈ Finset.range (M + 1), P.firstHit i m i) *
          ∑ r ∈ Finset.range R, P.step r i i) atTop
          (𝓝 ((∑ m ∈ Finset.range (M + 1), P.firstHit i m i) * G)) :=
        (htr.hasSum.tendsto_sum_nat).const_mul _
      exact le_of_tendsto ht (Eventually.of_forall (hMR M))
    have hlim : Tendsto (fun M ↦ (∑ m ∈ Finset.range (M + 1), P.firstHit i m i) * G) atTop
        (𝓝 ((∑' m, P.firstHit i m i) * G)) :=
      (((P.summable_firstHit i i).hasSum.tendsto_sum_nat).comp
        (tendsto_add_atTop_nat 1)).mul_const G
    have hcontra : (∑' m, P.firstHit i m i) * G ≤ G - 1 :=
      le_of_tendsto hlim (Eventually.of_forall hR)
    rw [hF1, one_mul] at hcontra
    linarith

/-- If state `i` is transient, then `∑_n P^{(n)}_{ji}` converges for every starting state `j`. -/
theorem summable_step_of_isTransient (P : CountableChain ι) {i : ι} (hi : P.IsTransient i)
    (j : ι) : Summable (fun n ↦ P.step n j i) := by
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (fun n ↦ P.step_nonneg (n + 1) j i)
    (c := ∑' r, P.step r i i) fun N ↦ ?_
  have h1 := P.sum_step_succ_le_mul N j i
  have hF : ∑ m ∈ Finset.range (N + 1), P.firstHit i m j ≤ 1 := P.sum_firstHit_le_one i (N + 1) j
  have hG : ∑ r ∈ Finset.range N, P.step r i i ≤ ∑' r, P.step r i i :=
    hi.sum_le_tsum (Finset.range N) (fun r _ ↦ P.step_nonneg r i i)
  have hS_nn : 0 ≤ ∑ r ∈ Finset.range N, P.step r i i :=
    Finset.sum_nonneg fun r _ ↦ P.step_nonneg r i i
  calc ∑ n ∈ Finset.range N, P.step (n + 1) j i
      ≤ (∑ m ∈ Finset.range (N + 1), P.firstHit i m j) * ∑ r ∈ Finset.range N, P.step r i i := h1
    _ ≤ 1 * ∑ r ∈ Finset.range N, P.step r i i := mul_le_mul_of_nonneg_right hF hS_nn
    _ = ∑ r ∈ Finset.range N, P.step r i i := one_mul _
    _ ≤ ∑' r, P.step r i i := hG

/-- **Transient decay.** If state `i` is transient, then `P^{(n)}_{ji} → 0` as `n → ∞` for every
starting state `j`. -/
theorem tendsto_zero_of_isTransient (P : CountableChain ι) {i : ι} (hi : P.IsTransient i)
    (j : ι) : Tendsto (fun n ↦ P.step n j i) atTop (𝓝 0) :=
  (P.summable_step_of_isTransient hi j).tendsto_atTop_zero

/-! ## Section 3: Irreducibility, aperiodicity, primitivity, and the finite-state ergodic theorem -/

/-- A Markov chain is **irreducible** if every pair of states communicates. -/
def IsIrreducible (P : CountableChain ι) : Prop :=
  ∀ i j, P.Communicates i j

/-- A state `i` is **aperiodic** if its period is `1`. -/
def IsAperiodic (P : CountableChain ι) (i : ι) : Prop :=
  P.period i = 1

/-- A Markov chain is **primitive** if some positive power of its transition matrix has strictly
positive entries everywhere. -/
def IsPrimitive (P : CountableChain ι) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∀ i j, 0 < P.step m i j

/-- **Irreducible aperiodic finite chains are primitive.** Every finite irreducible Markov chain
with an aperiodic state has some positive power `P^m` with all entries strictly positive. -/
theorem isPrimitive_of_irreducible_aperiodic [Finite ι] [Nonempty ι] (P : CountableChain ι)
    (hirr : P.IsIrreducible) (haper : ∃ i₀, P.IsAperiodic i₀) : P.IsPrimitive := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  obtain ⟨i₀, hi₀⟩ := haper
  have hpos_ret : ∃ n ∈ P.returnTimes i₀, 0 < n := by
    by_contra h
    have h0 : P.period i₀ = 0 := by
      unfold period setGcd
      split_ifs
      rfl
    rw [IsAperiodic] at hi₀
    omega
  obtain ⟨N₀, hN₀⟩ := exists_forall_ge_mem_of_add_closed_gcd_one
    (fun a ha b hb ↦ P.returnTimes_add_closed i₀ ha hb) hpos_ret hi₀
  have hreach_to : ∀ i, ∃ a : ℕ, 0 < P.step a i i₀ := fun i ↦ (hirr i i₀).1
  have hreach_from : ∀ j, ∃ b : ℕ, 0 < P.step b i₀ j := fun j ↦ (hirr i₀ j).1
  choose a ha using hreach_to
  choose b hb using hreach_from
  let A := Finset.univ.sup a
  let B := Finset.univ.sup b
  refine ⟨A + N₀ + B + 1, by omega, fun i j ↦ ?_⟩
  have hai : a i ≤ A := Finset.le_sup (f := a) (Finset.mem_univ i)
  have hbj : b j ≤ B := Finset.le_sup (f := b) (Finset.mem_univ j)
  let r := A + N₀ + B + 1 - a i - b j
  have hr_ge : N₀ ≤ r := by omega
  have hr_pos : 0 < P.step r i₀ i₀ := (hN₀ r hr_ge).2
  have hdecomp : a i + r + b j = A + N₀ + B + 1 := by omega
  rw [← hdecomp]
  have h1 := P.step_add_ge_mul (a i) r i i₀ i₀
  have h2 := P.step_add_ge_mul (a i + r) (b j) i i₀ j
  have hmul : 0 < P.step (a i) i i₀ * P.step r i₀ i₀ * P.step (b j) i₀ j :=
    mul_pos (mul_pos (ha i) hr_pos) (hb j)
  exact lt_of_lt_of_le hmul ((mul_le_mul_of_nonneg_right h1 (P.step_nonneg (b j) i₀ j)).trans h2)

/-- A probability distribution `π` on a finite state space `ι` is **stationary** for `P` if
`π_i ≥ 0`, `∑_i π_i = 1`, and `∑_i π_i p_{ij} = π_j` for all `j`. -/
def IsStationaryDist [Fintype ι] (P : CountableChain ι) (π : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ π i) ∧ (∑ i, π i = 1) ∧ ∀ j, ∑ i, π i * P.p i j = π j

section FiniteErgodic

variable [Fintype ι]

theorem sum_p_eq_one (P : CountableChain ι) (i : ι) : ∑ j, P.p i j = 1 := by
  rw [← P.tsum_p i]
  exact (tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)).symm

theorem sum_step_eq_one (P : CountableChain ι) (n : ℕ) (i : ι) : ∑ j, P.step n i j = 1 := by
  rw [← P.tsum_step n i]
  exact (tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)).symm

theorem step_succ_eq_sum (P : CountableChain ι) (n : ℕ) (i k : ι) :
    P.step (n + 1) i k = ∑ j, P.step n i j * P.p j k := by
  rw [step_succ, tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]

theorem chapman_kolmogorov_fin (P : CountableChain ι) (m n : ℕ) (i k : ι) :
    P.step (m + n) i k = ∑ j, P.step m i j * P.step n j k := by
  rw [P.chapman_kolmogorov m n i k,
    tsum_eq_sum (s := Finset.univ) (fun _ h ↦ (h (Finset.mem_univ _)).elim)]

theorem isStationaryDist_step {P : CountableChain ι} {π : ι → ℝ}
    (hπ : P.IsStationaryDist π) (n : ℕ) (j : ι) :
    ∑ i, π i * P.step n i j = π j := by
  classical
  induction n generalizing j with
  | zero =>
    simp [step_zero]
  | succ n ih =>
    simp_rw [P.step_succ_eq_sum n, Finset.mul_sum]
    rw [Finset.sum_comm]
    have hrew : ∀ l, ∑ i, π i * (P.step n i l * P.p l j) =
        (∑ i, π i * P.step n i l) * P.p l j := by
      intro l
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hrew, ih]
    exact hπ.2.2 j

/-- Action of the `n`-step transition kernel on a bounded function `f : ι → ℝ`. -/
noncomputable def stepOp (P : CountableChain ι) (n : ℕ) (f : ι → ℝ) (i : ι) : ℝ :=
  ∑ j, P.step n i j * f j

/-- Dobrushin's ergodicity coefficient for a pair of rows of `P^m`. -/
noncomputable def dobrushinRow (P : CountableChain ι) (m : ℕ) (i i' : ι) : ℝ :=
  ∑ j, max (P.step m i j - P.step m i' j) 0

private theorem stepOp_add (P : CountableChain ι) (a b : ℕ) (f : ι → ℝ) (i : ι) :
    P.stepOp (a + b) f i = P.stepOp a (P.stepOp b f) i := by
  simp only [stepOp, P.chapman_kolmogorov_fin a b, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

private theorem stepOp_mem (P : CountableChain ι) (n : ℕ) {f : ι → ℝ} {lo hi : ℝ}
    (hf : ∀ j, lo ≤ f j ∧ f j ≤ hi) (i : ι) :
    lo ≤ P.stepOp n f i ∧ P.stepOp n f i ≤ hi := by
  constructor
  · calc lo = ∑ j, P.step n i j * lo := by rw [← Finset.sum_mul, P.sum_step_eq_one, one_mul]
      _ ≤ P.stepOp n f i := Finset.sum_le_sum fun j _ ↦
          mul_le_mul_of_nonneg_left (hf j).1 (P.step_nonneg n i j)
  · calc P.stepOp n f i ≤ ∑ j, P.step n i j * hi :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hf j).2 (P.step_nonneg n i j)
      _ = hi := by rw [← Finset.sum_mul, P.sum_step_eq_one, one_mul]

private theorem stepOp_sub_le (P : CountableChain ι) (m : ℕ) {f : ι → ℝ} {lo hi : ℝ}
    (hf : ∀ j, lo ≤ f j ∧ f j ≤ hi) (i i' : ι) :
    P.stepOp m f i - P.stepOp m f i' ≤ P.dobrushinRow m i i' * (hi - lo) := by
  have hsum : ∑ j, (P.step m i j - P.step m i' j) * lo = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, P.sum_step_eq_one, P.sum_step_eq_one,
      sub_self, zero_mul]
  calc P.stepOp m f i - P.stepOp m f i'
      = ∑ j, (P.step m i j - P.step m i' j) * (f j - lo) := by
        simp only [stepOp, mul_sub, sub_mul, Finset.sum_sub_distrib] at hsum ⊢; linarith
    _ ≤ ∑ j, max (P.step m i j - P.step m i' j) 0 * (hi - lo) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h0 : 0 ≤ f j - lo := by linarith [(hf j).1]
        calc (P.step m i j - P.step m i' j) * (f j - lo)
            ≤ max (P.step m i j - P.step m i' j) 0 * (f j - lo) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) h0
          _ ≤ max (P.step m i j - P.step m i' j) 0 * (hi - lo) :=
              mul_le_mul_of_nonneg_left (by linarith [(hf j).2]) (le_max_right _ _)
    _ = P.dobrushinRow m i i' * (hi - lo) := by rw [dobrushinRow, Finset.sum_mul]

private theorem exists_dobrushin_bound [Nonempty ι] (P : CountableChain ι) {m : ℕ}
    (hpos : ∀ i j, 0 < P.step m i j) :
    ∃ H : ℝ, 0 < H ∧ H < 1 ∧ ∀ i i', P.dobrushinRow m i i' ≤ H := by
  have hlt : ∀ i i', P.dobrushinRow m i i' < 1 := by
    intro i i'
    rw [dobrushinRow, ← P.sum_step_eq_one m i]
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦ max_lt ?_ (hpos i j)
    linarith [hpos i' j]
  let δ := Finset.univ.sup' Finset.univ_nonempty fun p : ι × ι ↦ P.dobrushinRow m p.1 p.2
  have hδ_nn : 0 ≤ δ := by
    obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
    have h0 : 0 ≤ P.dobrushinRow m i₀ i₀ := Finset.sum_nonneg fun _ _ ↦ le_max_right _ _
    exact h0.trans
      (Finset.le_sup' (fun p : ι × ι ↦ P.dobrushinRow m p.1 p.2) (Finset.mem_univ (i₀, i₀)))
  have hδ_lt : δ < 1 := (Finset.sup'_lt_iff _).mpr fun p _ ↦ hlt p.1 p.2
  refine ⟨(1 + δ) / 2, by linarith, by linarith, fun i i' ↦ ?_⟩
  have hle : P.dobrushinRow m i i' ≤ δ :=
    Finset.le_sup' (fun p : ι × ι ↦ P.dobrushinRow m p.1 p.2) (Finset.mem_univ (i, i'))
  linarith

private theorem stepOp_spread_mul [Nonempty ι] (P : CountableChain ι) {m : ℕ} {H : ℝ}
    (hH0 : 0 ≤ H) (hH : ∀ i i', P.dobrushinRow m i i' ≤ H)
    {f : ι → ℝ} {lo hi : ℝ} (hf : ∀ j, lo ≤ f j ∧ f j ≤ hi) (k : ℕ) :
    ∃ a b : ℝ, (∀ i, a ≤ P.stepOp (k * m) f i ∧ P.stepOp (k * m) f i ≤ b) ∧
      b - a ≤ H ^ k * (hi - lo) := by
  classical
  induction k with
  | zero =>
    refine ⟨lo, hi, fun i ↦ ?_, by simp⟩
    have h0 : P.stepOp 0 f i = f i := by simp [stepOp, step_zero]
    rw [zero_mul, h0]
    exact hf i
  | succ k ih =>
    obtain ⟨a, b, hab, hlen⟩ := ih
    have hspread : 0 ≤ b - a := by
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      linarith [(hab i₀).1, (hab i₀).2]
    set g := P.stepOp (k * m) f
    obtain ⟨β, -, hβ⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty (α := ι)) (P.stepOp m g)
    have hEq : ∀ i, P.stepOp ((k + 1) * m) f i = P.stepOp m g i := by
      intro i
      rw [show (k + 1) * m = m + k * m by ring, P.stepOp_add]
    refine ⟨P.stepOp m g β, P.stepOp m g β + H * (b - a), fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · rw [hEq i, ← hβ]
      exact Finset.inf'_le _ (Finset.mem_univ i)
    · rw [hEq i]
      have h1 := P.stepOp_sub_le m hab i β
      have h2 := mul_le_mul_of_nonneg_right (hH i β) hspread
      linarith
    · rw [pow_succ']
      have := mul_le_mul_of_nonneg_left hlen hH0
      linarith

private theorem stepOp_tendsto_geometric [Nonempty ι] (P : CountableChain ι)
    {m : ℕ} (hm : 0 < m) {H : ℝ} (hH0 : 0 < H) (hH1 : H < 1)
    (hH : ∀ i i', P.dobrushinRow m i i' ≤ H)
    {f : ι → ℝ} {lo hi : ℝ} (hf : ∀ j, lo ≤ f j ∧ f j ≤ hi) :
    ∃ c : ℝ, ∀ n i, |P.stepOp n f i - c| ≤ H ^ (n / m) * (hi - lo) := by
  have hstay : ∀ n a b, (∀ i, a ≤ P.stepOp n f i ∧ P.stepOp n f i ≤ b) →
      ∀ s i, a ≤ P.stepOp (n + s) f i ∧ P.stepOp (n + s) f i ≤ b := by
    intro n a b hab s i
    rw [show n + s = s + n by omega, P.stepOp_add]
    exact P.stepOp_mem s hab i
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  let seq : ℕ → ℝ := fun k ↦ P.stepOp (k * m) f i₀
  have hstep : ∀ k, dist (seq k) (seq (k + 1)) ≤ (hi - lo) * H ^ k := by
    intro k
    obtain ⟨a, b, hab, hlen⟩ := P.stepOp_spread_mul hH0.le hH hf k
    have h1 := hstay (k * m) a b hab m i₀
    rw [show k * m + m = (k + 1) * m by ring] at h1
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith [(hab i₀).1, (hab i₀).2]
  obtain ⟨c, hc⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric H (hi - lo) hH1 hstep)
  refine ⟨c, fun n i ↦ ?_⟩
  set q := n / m
  set r := n % m
  have hn_eq : n = q * m + r := by
    rw [Nat.mul_comm q m]
    exact (Nat.div_add_mod n m).symm
  have hfg : ∀ j, lo ≤ P.stepOp r f j ∧ P.stepOp r f j ≤ hi := fun j ↦ P.stepOp_mem r hf j
  obtain ⟨a, b, hab, hlen⟩ := P.stepOp_spread_mul hH0.le hH hfg q
  have hab' : ∀ j, a ≤ P.stepOp n f j ∧ P.stepOp n f j ≤ b := by
    intro j
    rw [hn_eq, P.stepOp_add]
    exact hab j
  have hev : ∀ᶠ k in atTop, a ≤ seq k ∧ seq k ≤ b := by
    refine eventually_atTop.mpr ⟨q + 1, fun k hk ↦ ?_⟩
    have hle : n ≤ k * m := by
      have hr : r < m := Nat.mod_lt n hm
      have hqm : (q + 1) * m ≤ k * m := Nat.mul_le_mul_right m hk
      nlinarith
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
    change a ≤ P.stepOp (k * m) f i₀ ∧ P.stepOp (k * m) f i₀ ≤ b
    rw [hs]
    exact hstay n a b hab' s i₀
  have ha_le : a ≤ c := ge_of_tendsto hc (hev.mono fun _ h ↦ h.1)
  have hc_le : c ≤ b := le_of_tendsto hc (hev.mono fun _ h ↦ h.2)
  rw [abs_le]
  constructor <;> linarith [(hab' i).1, (hab' i).2]

/-- **Finite-State Ergodic Theorem (primitive chains).** Extending Markov (1906) from strictly
positive one-step kernels to any primitive finite chain (`∃ m > 0, ∀ i j, 0 < P^{(m)}_{ij}`):
there exists a unique stationary distribution `π`, it is strictly positive everywhere, and the
`n`-step transition probabilities converge uniformly to `π` at a geometric rate `C r^n`
(`0 < r < 1`). -/
theorem ergodic_theorem_primitive [Nonempty ι] (P : CountableChain ι) (hprim : P.IsPrimitive) :
    ∃ π : ι → ℝ,
      P.IsStationaryDist π ∧
      (∀ π', P.IsStationaryDist π' → π' = π) ∧
      (∀ j, 0 < π j) ∧
      ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ r < 1 ∧
        ∀ n i j, |P.step n i j - π j| ≤ C * r ^ n := by
  classical
  obtain ⟨m, hm, hpos⟩ := hprim
  obtain ⟨H, hH0, hH1, hH⟩ := P.exists_dobrushin_bound hpos
  have hconv : ∀ j : ι, ∃ c : ℝ, ∀ n i, |P.step n i j - c| ≤ H ^ (n / m) := by
    intro j
    let f : ι → ℝ := fun k ↦ if k = j then 1 else 0
    have hf : ∀ k, (0 : ℝ) ≤ f k ∧ f k ≤ 1 := fun k ↦ by
      dsimp [f]; split_ifs <;> norm_num
    obtain ⟨c, hc⟩ := P.stepOp_tendsto_geometric hm hH0 hH1 hH hf
    refine ⟨c, fun n i ↦ ?_⟩
    have hstep_eq : P.stepOp n f i = P.step n i j := by
      simp [stepOp, f]
    simpa [hstep_eq] using hc n i
  choose π hπ_bound using hconv
  let r : ℝ := H ^ ((1 : ℝ) / (m : ℝ))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hr_pos : 0 < r := Real.rpow_pos_of_pos hH0 _
  have hr_lt : r < 1 := Real.rpow_lt_one hH0.le hH1 (one_div_pos.mpr hm_pos)
  have hrm : r ^ m = H := by
    rw [← Real.rpow_natCast r m, ← Real.rpow_mul hH0.le]
    have : (1 : ℝ) / (m : ℝ) * (m : ℝ) = 1 := one_div_mul_cancel hm_pos.ne'
    rw [this, Real.rpow_one]
  have hgeom : ∀ n : ℕ, H ^ (n / m) ≤ (1 / H) * r ^ n := by
    intro n
    have hdiv : m * (n / m) + n % m = n := Nat.div_add_mod n m
    have hrem : n % m ≤ m := (Nat.mod_lt n hm).le
    have hrm_le : r ^ m ≤ r ^ (n % m) := pow_le_pow_of_le_one hr_pos.le hr_lt.le hrem
    have hpow_eq : H ^ (n / m) = r ^ (m * (n / m)) := by
      rw [← hrm, pow_mul]
    rw [hpow_eq, one_div, ← div_eq_inv_mul, le_div_iff₀ hH0, ← hrm]
    calc r ^ (m * (n / m)) * r ^ m
        ≤ r ^ (m * (n / m)) * r ^ (n % m) :=
          mul_le_mul_of_nonneg_left hrm_le (pow_nonneg hr_pos.le _)
      _ = r ^ (m * (n / m) + n % m) := (pow_add r _ _).symm
      _ = r ^ n := by rw [hdiv]
  have hbound : ∀ n i j, |P.step n i j - π j| ≤ (1 / H) * r ^ n := fun n i j ↦
    (hπ_bound j n i).trans (hgeom n)
  have htend : ∀ i j, Tendsto (fun n ↦ P.step n i j) atTop (𝓝 (π j)) := by
    intro i j
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hlim0 : Tendsto (fun n ↦ (1 / H) * r ^ n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr_pos.le hr_lt).const_mul (1 / H)
    filter_upwards [(Metric.tendsto_nhds.mp hlim0) ε hε] with n hn
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hr_pos.le n))] at hn
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hbound n i j) hn
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hπ_nn : ∀ j, 0 ≤ π j := fun j ↦
    ge_of_tendsto (htend i₀ j) (Eventually.of_forall fun n ↦ P.step_nonneg n i₀ j)
  have hπ_sum : ∑ j, π j = 1 := by
    have hsum_t : Tendsto (fun n ↦ ∑ j, P.step n i₀ j) atTop (𝓝 (∑ j, π j)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦ htend i₀ j
    have hconst : (fun n ↦ ∑ j, P.step n i₀ j) = fun _ ↦ 1 := by
      funext n; exact P.sum_step_eq_one n i₀
    rw [hconst] at hsum_t
    exact tendsto_nhds_unique hsum_t tendsto_const_nhds
  have hπ_stat : ∀ j, ∑ i, π i * P.p i j = π j := by
    intro j
    have h1 : Tendsto (fun n ↦ P.step (n + 1) i₀ j) atTop (𝓝 (π j)) :=
      (htend i₀ j).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun n ↦ ∑ k, P.step n i₀ k * P.p k j) atTop (𝓝 (∑ k, π k * P.p k j)) :=
      tendsto_finsetSum Finset.univ fun k _ ↦ (htend i₀ k).mul_const (P.p k j)
    have heq : (fun n ↦ P.step (n + 1) i₀ j) = fun n ↦ ∑ k, P.step n i₀ k * P.p k j := by
      funext n; exact P.step_succ_eq_sum n i₀ j
    rw [heq] at h1
    exact tendsto_nhds_unique h2 h1
  have hπ_dist : P.IsStationaryDist π := ⟨hπ_nn, hπ_sum, hπ_stat⟩
  have hπ_uniq : ∀ π', P.IsStationaryDist π' → π' = π := by
    intro π' hπ'
    funext j
    have h1 : Tendsto (fun n ↦ ∑ i, π' i * P.step n i j) atTop (𝓝 (∑ i, π' i * π j)) :=
      tendsto_finsetSum Finset.univ fun i _ ↦ (htend i j).const_mul (π' i)
    have hconst : (fun n ↦ ∑ i, π' i * P.step n i j) = fun _ ↦ π' j := by
      funext n; exact P.isStationaryDist_step hπ' n j
    rw [hconst, ← Finset.sum_mul, hπ'.2.1, one_mul] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hπ_pos : ∀ j, 0 < π j := by
    intro j
    have hex : ∃ i₁, 0 < π i₁ := by
      by_contra h
      push Not at h
      have h0 : ∑ i, π i ≤ 0 := Finset.sum_nonpos fun i _ ↦ h i
      linarith
    obtain ⟨i₁, hi₁⟩ := hex
    rw [← P.isStationaryDist_step hπ_dist m j]
    exact lt_of_lt_of_le (mul_pos hi₁ (hpos i₁ j))
      (Finset.single_le_sum (fun i _ ↦ mul_nonneg (hπ_nn i) (P.step_nonneg m i j))
        (Finset.mem_univ i₁))
  exact ⟨π, hπ_dist, hπ_uniq, hπ_pos, 1 / H, r, one_div_pos.mpr hH0, hr_pos.le, hr_lt, hbound⟩

/-- **Finite-State Irreducible Aperiodic Ergodic Theorem.** Every finite irreducible aperiodic
Markov chain has a unique stationary distribution `π`, which is strictly positive everywhere,
and its `n`-step transition probabilities converge uniformly to `π` at a geometric rate
(`P^{(n)}_{ij} → π_j` as `n → ∞`). -/
theorem ergodic_theorem_finite_irreducible_aperiodic [Nonempty ι] (P : CountableChain ι)
    (hirr : P.IsIrreducible) (haper : ∃ i₀, P.IsAperiodic i₀) :
    ∃ π : ι → ℝ,
      P.IsStationaryDist π ∧
      (∀ π', P.IsStationaryDist π' → π' = π) ∧
      (∀ j, 0 < π j) ∧
      (∀ i j, Tendsto (fun n ↦ P.step n i j) atTop (𝓝 (π j))) ∧
      ∃ C r : ℝ, 0 < C ∧ 0 ≤ r ∧ r < 1 ∧
        ∀ n i j, |P.step n i j - π j| ≤ C * r ^ n := by
  obtain ⟨π, hstat, huniq, hpos, C, r, hC, hr0, hr1, hbound⟩ :=
    P.ergodic_theorem_primitive (P.isPrimitive_of_irreducible_aperiodic hirr haper)
  refine ⟨π, hstat, huniq, hpos, fun i j ↦ ?_, C, r, hC, hr0, hr1, hbound⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hlim0 : Tendsto (fun n ↦ C * r ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr0 hr1).const_mul C
  filter_upwards [(Metric.tendsto_nhds.mp hlim0) ε hε] with n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC.le (pow_nonneg hr0 n))] at hn
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hbound n i j) hn

end FiniteErgodic

end CountableChain

/-! ## Section 4: Erdős–Feller–Pollard discrete renewal theorem -/

section RenewalTheorem

/-- A renewal sequence `u` driven by a nonnegative sequence `f` with `f 0 = 0`, `u 0 = 1`, and
`u (n + 1) = ∑_{k ≤ n} f (k + 1) * u (n - k)` has the exact same support gcd as `f`. -/
theorem setGcd_renewal_eq {f u : ℕ → ℝ} (hf_nn : ∀ n, 0 ≤ f n) (hu0 : u 0 = 1)
    (hu_rec : ∀ n, u (n + 1) = ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k)) :
    setGcd {n : ℕ | 0 < n ∧ 0 < f n} = setGcd {n : ℕ | 0 < n ∧ 0 < u n} := by
  have hu_nn : ∀ n, 0 ≤ u n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [hu0]; exact zero_le_one
      | succ m =>
        rw [hu_rec]
        exact Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hf_nn (k + 1)) (ih (m - k) (by have := Finset.mem_range.mp hk; omega))
  have hsub : {n : ℕ | 0 < n ∧ 0 < f n} ⊆ {n : ℕ | 0 < n ∧ 0 < u n} := by
    intro n ⟨hn_pos, hfn⟩
    refine ⟨hn_pos, ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn_pos)
    rw [hu_rec]
    have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_self m)
    have hle := Finset.single_le_sum
      (f := fun k ↦ f (k + 1) * u (m - k))
      (fun k _ ↦ mul_nonneg (hf_nn (k + 1)) (hu_nn (m - k))) hmem
    rw [Nat.sub_self, hu0, mul_one] at hle
    exact lt_of_lt_of_le hfn hle
  have hdvd1 : setGcd {n : ℕ | 0 < n ∧ 0 < u n} ∣ setGcd {n : ℕ | 0 < n ∧ 0 < f n} :=
    dvd_setGcd fun n hn ↦ setGcd_dvd (hsub hn)
  have hdvd2 : setGcd {n : ℕ | 0 < n ∧ 0 < f n} ∣ setGcd {n : ℕ | 0 < n ∧ 0 < u n} := by
    set d := setGcd {n : ℕ | 0 < n ∧ 0 < f n}
    have hzero : ∀ n, ¬ d ∣ n → u n = 0 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hndvd
        cases n with
        | zero => exact (hndvd (dvd_zero d)).elim
        | succ m =>
          rw [hu_rec]
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rcases (hf_nn (k + 1)).eq_or_lt with hfk0 | hfk_pos
          · rw [← hfk0, zero_mul]
          · have hdk : d ∣ k + 1 := setGcd_dvd ⟨Nat.succ_pos k, hfk_pos⟩
            have hndvd_sub : ¬ d ∣ m - k := by
              intro hdsub
              apply hndvd
              have hadd : (k + 1) + (m - k) = m + 1 := by omega
              rw [← hadd]
              exact dvd_add hdk hdsub
            rw [ih (m - k) (by omega) hndvd_sub, mul_zero]
    refine dvd_setGcd fun n ⟨_, hun_pos⟩ ↦ ?_
    by_contra hndvd
    linarith [hzero n hndvd]
  exact Nat.dvd_antisymm hdvd2 hdvd1

/-- Helper: every bounded sequence `u : ℕ → [0, 1]` has an upper limit point `L = limsup u`
attained along a diverging sequence of indices. -/
private theorem exists_upper_limit_point {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    ∃ L : ℝ, 0 ≤ L ∧ L ≤ 1 ∧
      (∀ ε > 0, ∀ᶠ n in atTop, u n ≤ L + ε) ∧
      ∃ seq : ℕ → ℕ, Tendsto seq atTop atTop ∧ Tendsto (fun m ↦ u (seq m)) atTop (𝓝 L) := by
  let S : Set ℝ := {M : ℝ | ∀ᶠ n in atTop, u n ≤ M}
  have hS_ne : S.Nonempty := ⟨1, Eventually.of_forall fun n ↦ (hu n).2⟩
  have hS_bdd : BddBelow S := by
    refine ⟨0, fun M hM ↦ ?_⟩
    obtain ⟨N, hN⟩ := eventually_atTop.mp hM
    exact (hu N).1.trans (hN N le_rfl)
  set L := sInf S
  have hL0 : 0 ≤ L := le_csInf hS_ne fun M hM ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hM
    exact (hu N).1.trans (hN N le_rfl)
  have hL1 : L ≤ 1 := csInf_le hS_bdd (Eventually.of_forall fun n ↦ (hu n).2)
  have hub : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ L + ε := by
    intro ε hε
    obtain ⟨M, hMS, hML⟩ := exists_lt_of_csInf_lt hS_ne (by linarith : L < L + ε)
    exact hMS.mono fun n hn ↦ hn.trans hML.le
  have hfreq : ∀ (ε : ℝ) (_ : 0 < ε) (N : ℕ), ∃ n ≥ N, L - ε < u n := by
    intro ε hε N
    by_contra h
    push Not at h
    have hmem : L - ε ∈ S := eventually_atTop.mpr ⟨N, h⟩
    have hle : L ≤ L - ε := csInf_le hS_bdd hmem
    linarith
  have hstep : ∀ (m prev : ℕ), ∃ n > prev, L - 1 / ((m + 1 : ℕ) : ℝ) < u n := fun m prev ↦ by
    obtain ⟨n, hn, hlt⟩ := hfreq (1 / ((m + 1 : ℕ) : ℝ)) (by positivity) (prev + 1)
    exact ⟨n, by omega, hlt⟩
  let seq : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0)) fun m prev ↦
    Classical.choose (hstep (m + 1) prev)
  have hseq_gt : ∀ m, seq m < seq (m + 1) := fun m ↦
    (Classical.choose_spec (hstep (m + 1) (seq m))).1
  have hseq_lb : ∀ m, L - 1 / ((m + 1 : ℕ) : ℝ) < u (seq m) := fun m ↦ by
    cases m with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ m => exact (Classical.choose_spec (hstep (m + 1) (seq m))).2
  have hseq_ge : ∀ m, m ≤ seq m := by
    intro m
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih => have := hseq_gt m; omega
  have hseq_top : Tendsto seq atTop atTop :=
    tendsto_atTop_mono hseq_ge tendsto_id
  have hseq_lim : Tendsto (fun m ↦ u (seq m)) atTop (𝓝 L) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hub_seq : ∀ᶠ m in atTop, u (seq m) ≤ L + ε / 2 :=
      hseq_top.eventually (hub (ε / 2) (half_pos hε))
    obtain ⟨M₀, hM₀⟩ := exists_nat_one_div_lt hε
    filter_upwards [hub_seq, eventually_ge_atTop M₀] with m hm_ub hm_ge
    have h1 : 1 / ((m + 1 : ℕ) : ℝ) ≤ 1 / ((M₀ + 1 : ℕ) : ℝ) := by
      gcongr
    have hM₀' : 1 / ((M₀ + 1 : ℕ) : ℝ) < ε := by push_cast; exact hM₀
    have h2 : L - ε < u (seq m) := by linarith [hseq_lb m]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact ⟨L, hL0, hL1, hub, seq, hseq_top, hseq_lim⟩

/-- Helper: every bounded sequence `u : ℕ → [0, 1]` has a lower limit point `l = liminf u`
attained along a diverging sequence of indices. -/
private theorem exists_lower_limit_point {u : ℕ → ℝ} (hu : ∀ n, 0 ≤ u n ∧ u n ≤ 1) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧
      (∀ ε > 0, ∀ᶠ n in atTop, l - ε ≤ u n) ∧
      ∃ seq : ℕ → ℕ, Tendsto seq atTop atTop ∧ Tendsto (fun m ↦ u (seq m)) atTop (𝓝 l) := by
  let v : ℕ → ℝ := fun n ↦ 1 - u n
  have hv : ∀ n, 0 ≤ v n ∧ v n ≤ 1 := fun n ↦ ⟨by linarith [(hu n).2], by linarith [(hu n).1]⟩
  obtain ⟨L, hL0, hL1, hub, seq, hseq_top, hseq_lim⟩ := exists_upper_limit_point hv
  refine ⟨1 - L, by linarith, by linarith, fun ε hε ↦ ?_, seq, hseq_top, ?_⟩
  · exact (hub ε hε).mono fun n hn ↦ by dsimp [v] at hn; linarith
  · have hlim : Tendsto (fun m ↦ 1 - v (seq m)) atTop (𝓝 (1 - L)) :=
      tendsto_const_nhds.sub hseq_lim
    simpa [v] using hlim

/-- Helper: if `seq → ∞` then `fun m ↦ seq m - a` also tends to `∞`. -/
private theorem tendsto_sub_const_atTop {seq : ℕ → ℕ} (h : Tendsto seq atTop atTop) (a : ℕ) :
    Tendsto (fun m ↦ seq m - a) atTop atTop := by
  rw [tendsto_atTop_atTop] at h ⊢
  intro b
  obtain ⟨N, hN⟩ := h (b + a)
  exact ⟨N, fun m hm ↦ by have := hN m hm; omega⟩

/-- Helper: the Erdős–Feller–Pollard shift lemma for an upper bound `L` on a renewal sequence. -/
private theorem renewal_shift_upper {f u : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_sum : HasSum f 1) (hu_bounds : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (hu_rec : ∀ n, u (n + 1) = ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k))
    {L : ℝ} (hL0 : 0 ≤ L) (hL_ub : ∀ ε > 0, ∀ᶠ n in atTop, u n ≤ L + ε)
    {k : ℕ} (hk_pos : 0 < k) (hfk : 0 < f k)
    {seq : ℕ → ℕ} (hseq_top : Tendsto seq atTop atTop)
    (hseq_lim : Tendsto (fun m ↦ u (seq m)) atTop (𝓝 L)) :
    Tendsto (fun m ↦ u (seq m - k)) atTop (𝓝 L) := by
  have hu_rec' : ∀ n, 1 ≤ n → u n = ∑ j ∈ Finset.range (n + 1), f j * u (n - j) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Finset.sum_range_succ', hf0, zero_mul, add_zero, hu_rec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.succ_sub_succ]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := min (ε / 2) (ε * f k / 4)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by positivity)
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_le2 : η ≤ ε * f k / 4 := min_le_right _ _
  have htail_lim : Tendsto (fun M ↦ 1 - ∑ j ∈ Finset.range (M + 1), f j) atTop (𝓝 0) := by
    have h1 := hf_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rwa [sub_self] at h2
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htail_lim) η hη_pos)
  set M := max M₀ k
  have hMk : k ≤ M := le_max_right _ _
  have hrM_lt : 1 - ∑ j ∈ Finset.range (M + 1), f j < η := by
    have h := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hrM_nn : 0 ≤ 1 - ∑ j ∈ Finset.range (M + 1), f j := by
    have hle := hf_sum.summable.sum_le_tsum (Finset.range (M + 1)) (fun j _ ↦ hf_nn j)
    rw [hf_sum.tsum_eq] at hle
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hL_ub η hη_pos)
  have hseq_big : ∀ᶠ m in atTop, N₁ + M ≤ seq m :=
    hseq_top.eventually (eventually_ge_atTop (N₁ + M))
  have hseq_close : ∀ᶠ m in atTop, L - u (seq m) < η := by
    filter_upwards [(Metric.tendsto_nhds.mp hseq_lim) η hη_pos] with m hm
    rw [Real.dist_eq, abs_lt] at hm
    linarith
  filter_upwards [hseq_big, hseq_close] with m hm_big hm_close
  set n := seq m
  have hn_pos : 1 ≤ n := by omega
  have hMn : M + 1 ≤ n + 1 := by omega
  have hsplit : u n = (∑ j ∈ Finset.range (M + 1), f j * u (n - j)) +
      ∑ j ∈ Finset.Ico (M + 1) (n + 1), f j * u (n - j) := by
    rw [hu_rec' n hn_pos, Finset.sum_range_add_sum_Ico _ hMn]
  have htail_le : ∑ j ∈ Finset.Ico (M + 1) (n + 1), f j * u (n - j) ≤
      1 - ∑ j ∈ Finset.range (M + 1), f j := by
    calc ∑ j ∈ Finset.Ico (M + 1) (n + 1), f j * u (n - j)
        ≤ ∑ j ∈ Finset.Ico (M + 1) (n + 1), f j :=
          Finset.sum_le_sum fun j _ ↦ mul_le_of_le_one_right (hf_nn j) (hu_bounds (n - j)).2
      _ = (∑ j ∈ Finset.range (n + 1), f j) - ∑ j ∈ Finset.range (M + 1), f j := by
          have := Finset.sum_range_add_sum_Ico f hMn; linarith
      _ ≤ 1 - ∑ j ∈ Finset.range (M + 1), f j := by
          have hle := hf_sum.summable.sum_le_tsum (Finset.range (n + 1)) (fun j _ ↦ hf_nn j)
          rw [hf_sum.tsum_eq] at hle
          linarith
  have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hhead : ∑ j ∈ Finset.range (M + 1), f j * u (n - j) =
      f k * u (n - k) + ∑ j ∈ (Finset.range (M + 1)).erase k, f j * u (n - j) :=
    (Finset.add_sum_erase (Finset.range (M + 1)) (fun j ↦ f j * u (n - j)) hk_mem).symm
  have hrest_le : ∑ j ∈ (Finset.range (M + 1)).erase k, f j * u (n - j) ≤
      (∑ j ∈ (Finset.range (M + 1)).erase k, f j) * (L + η) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
    exact mul_le_mul_of_nonneg_left (hN₁ (n - j) (by omega)) (hf_nn j)
  have hsum_erase : ∑ j ∈ (Finset.range (M + 1)).erase k, f j =
      (∑ j ∈ Finset.range (M + 1), f j) - f k := by
    have := Finset.add_sum_erase (Finset.range (M + 1)) f hk_mem
    linarith
  have hsum_erase_le : ∑ j ∈ (Finset.range (M + 1)).erase k, f j ≤ 1 - f k := by
    linarith
  have hfk_mul : f k * (L - u (n - k)) < 3 * η := by
    have h1 : (∑ j ∈ (Finset.range (M + 1)).erase k, f j) * (L + η) ≤ (1 - f k) * (L + η) :=
      mul_le_mul_of_nonneg_right hsum_erase_le (by linarith)
    nlinarith [hfk]
  have hlb : L - u (n - k) < ε := by nlinarith [hfk]
  have hub_nk : u (n - k) ≤ L + η := hN₁ (n - k) (by omega)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Helper: the Erdős–Feller–Pollard shift lemma for a lower bound `l` on a renewal sequence. -/
private theorem renewal_shift_lower {f u : ℕ → ℝ} (hf0 : f 0 = 0) (hf_nn : ∀ n, 0 ≤ f n)
    (hf_sum : HasSum f 1) (hu_bounds : ∀ n, 0 ≤ u n ∧ u n ≤ 1)
    (hu_rec : ∀ n, u (n + 1) = ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k))
    {l : ℝ} (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (hl_lb : ∀ ε > 0, ∀ᶠ n in atTop, l - ε ≤ u n)
    {k : ℕ} (hk_pos : 0 < k) (hfk : 0 < f k)
    {seq : ℕ → ℕ} (hseq_top : Tendsto seq atTop atTop)
    (hseq_lim : Tendsto (fun m ↦ u (seq m)) atTop (𝓝 l)) :
    Tendsto (fun m ↦ u (seq m - k)) atTop (𝓝 l) := by
  have hu_rec' : ∀ n, 1 ≤ n → u n = ∑ j ∈ Finset.range (n + 1), f j * u (n - j) := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
    rw [Finset.sum_range_succ', hf0, zero_mul, add_zero, hu_rec]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.succ_sub_succ]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := min (ε / 2) (ε * f k / 4)
  have hη_pos : 0 < η := lt_min (half_pos hε) (by positivity)
  have hη_le1 : η ≤ ε / 2 := min_le_left _ _
  have hη_le2 : η ≤ ε * f k / 4 := min_le_right _ _
  have htail_lim : Tendsto (fun M ↦ 1 - ∑ j ∈ Finset.range (M + 1), f j) atTop (𝓝 0) := by
    have h1 := hf_sum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub h1
    rwa [sub_self] at h2
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htail_lim) η hη_pos)
  set M := max M₀ k
  have hMk : k ≤ M := le_max_right _ _
  have hrM_lt : 1 - ∑ j ∈ Finset.range (M + 1), f j < η := by
    have h := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hrM_nn : 0 ≤ 1 - ∑ j ∈ Finset.range (M + 1), f j := by
    have hle := hf_sum.summable.sum_le_tsum (Finset.range (M + 1)) (fun j _ ↦ hf_nn j)
    rw [hf_sum.tsum_eq] at hle
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hl_lb η hη_pos)
  have hseq_big : ∀ᶠ m in atTop, N₁ + M ≤ seq m :=
    hseq_top.eventually (eventually_ge_atTop (N₁ + M))
  have hseq_close : ∀ᶠ m in atTop, u (seq m) - l < η := by
    filter_upwards [(Metric.tendsto_nhds.mp hseq_lim) η hη_pos] with m hm
    rw [Real.dist_eq, abs_lt] at hm
    linarith
  filter_upwards [hseq_big, hseq_close] with m hm_big hm_close
  set n := seq m
  have hn_pos : 1 ≤ n := by omega
  have hMn : M + 1 ≤ n + 1 := by omega
  have hge_head : ∑ j ∈ Finset.range (M + 1), f j * u (n - j) ≤ u n := by
    rw [hu_rec' n hn_pos, ← Finset.sum_range_add_sum_Ico _ hMn]
    have hnn : 0 ≤ ∑ j ∈ Finset.Ico (M + 1) (n + 1), f j * u (n - j) :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hf_nn j) (hu_bounds (n - j)).1
    linarith
  have hk_mem : k ∈ Finset.range (M + 1) := Finset.mem_range.mpr (by omega)
  have hhead : ∑ j ∈ Finset.range (M + 1), f j * u (n - j) =
      f k * u (n - k) + ∑ j ∈ (Finset.range (M + 1)).erase k, f j * u (n - j) :=
    (Finset.add_sum_erase (Finset.range (M + 1)) (fun j ↦ f j * u (n - j)) hk_mem).symm
  have hrest_ge : (∑ j ∈ (Finset.range (M + 1)).erase k, f j) * (l - η) ≤
      ∑ j ∈ (Finset.range (M + 1)).erase k, f j * u (n - j) := by
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjM : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_of_mem_erase hj))
    exact mul_le_mul_of_nonneg_left (hN₁ (n - j) (by omega)) (hf_nn j)
  set A := ∑ j ∈ (Finset.range (M + 1)).erase k, f j
  have hA_nn : 0 ≤ A := Finset.sum_nonneg fun j _ ↦ hf_nn j
  have hA_eq : A = (∑ j ∈ Finset.range (M + 1), f j) - f k := by
    have := Finset.add_sum_erase (Finset.range (M + 1)) f hk_mem
    linarith
  have hA_le : A ≤ 1 := by linarith
  have hfk_mul : f k * (u (n - k) - l) < 3 * η := by
    nlinarith [hA_nn, hA_le, hl0, hl1, hrM_nn, hrM_lt, hη_pos]
  have hub : u (n - k) - l < ε := by nlinarith [hfk]
  have hlb_nk : l - η ≤ u (n - k) := hN₁ (n - k) (by omega)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Helper: upgrading single-step shifts on `{k > 0 | f k > 0}` (with `gcd = 1`) to a diverging
sequence along which ALL backward shifts `u (p m - k)` converge to `c`. -/
private theorem renewal_all_shifts {f u : ℕ → ℝ} {c : ℝ}
    (hgcd : setGcd {n : ℕ | 0 < n ∧ 0 < f n} = 1)
    (hshift : ∀ k, 0 < k → 0 < f k → ∀ seq : ℕ → ℕ,
      Tendsto seq atTop atTop → Tendsto (fun m ↦ u (seq m)) atTop (𝓝 c) →
      Tendsto (fun m ↦ u (seq m - k)) atTop (𝓝 c))
    {seq : ℕ → ℕ} (hseq_top : Tendsto seq atTop atTop)
    (hseq_lim : Tendsto (fun m ↦ u (seq m)) atTop (𝓝 c)) :
    ∃ p : ℕ → ℕ, Tendsto p atTop atTop ∧ ∀ k : ℕ, Tendsto (fun m ↦ u (p m - k)) atTop (𝓝 c) := by
  let S : Set ℕ := {k : ℕ | 0 < k ∧ ∀ s : ℕ → ℕ,
    Tendsto s atTop atTop → Tendsto (fun m ↦ u (s m)) atTop (𝓝 c) →
    Tendsto (fun m ↦ u (s m - k)) atTop (𝓝 c)}
  have hadd : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S := by
    intro a ⟨ha_pos, ha⟩ b ⟨_, hb⟩
    refine ⟨Nat.add_pos_left ha_pos b, fun s hs_top hs_lim ↦ ?_⟩
    have h1 := hb (fun m ↦ s m - a) (tendsto_sub_const_atTop hs_top a) (ha s hs_top hs_lim)
    simpa [Nat.sub_sub] using h1
  have hsub : {n : ℕ | 0 < n ∧ 0 < f n} ⊆ S :=
    fun k ⟨hk_pos, hfk⟩ ↦ ⟨hk_pos, hshift k hk_pos hfk⟩
  have hpos_f : ∃ n ∈ {n : ℕ | 0 < n ∧ 0 < f n}, 0 < n := by
    by_contra h
    have h0 : setGcd {n : ℕ | 0 < n ∧ 0 < f n} = 0 := by
      unfold setGcd; split_ifs; rfl
    omega
  obtain ⟨n₀, hn₀, hn₀_pos⟩ := hpos_f
  have hpos_S : ∃ n ∈ S, 0 < n := ⟨n₀, hsub hn₀, hn₀_pos⟩
  have hgcd_S : setGcd S = 1 := by
    have hdvd : setGcd S ∣ 1 := by
      rw [← hgcd]
      exact dvd_setGcd fun n hn ↦ setGcd_dvd (hsub hn)
    exact Nat.dvd_one.mp hdvd
  obtain ⟨N, hN⟩ := exists_forall_ge_mem_of_add_closed_gcd_one hadd hpos_S hgcd_S
  refine ⟨fun m ↦ seq m - N, tendsto_sub_const_atTop hseq_top N, fun k ↦ ?_⟩
  have hNk : N + k ∈ S := hN (N + k) (Nat.le_add_right N k)
  simpa [Nat.sub_sub] using hNk.2 seq hseq_top hseq_lim

/-- **Erdős–Feller–Pollard Discrete Renewal Theorem (1949).**
For any aperiodic probability distribution `f : ℕ → ℝ` supported on `ℕ \ {0}` (`f 0 = 0`, `f ≥ 0`,
`HasSum f 1`, `gcd {n > 0 | f n > 0} = 1`), the renewal sequence `u` defined by `u 0 = 1` and
`u (n + 1) = ∑_{k=0}^n f (k + 1) * u (n - k)` converges to `1 / μ`, where
`μ = ∑' n, n * f n ∈ [1, ∞]` (with the convention `⊤⁻¹.toReal = 0`). -/
theorem renewal_tendsto_inv_mean {f u : ℕ → ℝ}
    (hf0 : f 0 = 0)
    (hf_nn : ∀ n, 0 ≤ f n)
    (hf_sum : HasSum f 1)
    (hgcd : setGcd {n : ℕ | 0 < n ∧ 0 < f n} = 1)
    (hu0 : u 0 = 1)
    (hu_rec : ∀ n, u (n + 1) = ∑ k ∈ Finset.range (n + 1), f (k + 1) * u (n - k)) :
    Tendsto u atTop (𝓝 (∑' n : ℕ, (n : ENNReal) * ENNReal.ofReal (f n))⁻¹.toReal) := by
  have hu_bounds : ∀ n, 0 ≤ u n ∧ u n ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero => rw [hu0]; exact ⟨zero_le_one, le_rfl⟩
      | succ m =>
        rw [hu_rec]
        refine ⟨Finset.sum_nonneg fun k hk ↦
          mul_nonneg (hf_nn (k + 1)) (ih (m - k) (by have := Finset.mem_range.mp hk; omega)).1, ?_⟩
        calc ∑ k ∈ Finset.range (m + 1), f (k + 1) * u (m - k)
            ≤ ∑ k ∈ Finset.range (m + 1), f (k + 1) :=
              Finset.sum_le_sum fun k hk ↦
                mul_le_of_le_one_right (hf_nn (k + 1))
                  (ih (m - k) (by have := Finset.mem_range.mp hk; omega)).2
          _ = ∑ k ∈ Finset.range (m + 2), f k := by
              symm; rw [Finset.sum_range_succ', hf0, add_zero]
          _ ≤ ∑' k, f k := hf_sum.summable.sum_le_tsum (Finset.range (m + 2)) (fun k _ ↦ hf_nn k)
          _ = 1 := hf_sum.tsum_eq
  let r : ℕ → ℝ := fun k ↦ 1 - ∑ m ∈ Finset.range (k + 1), f m
  have hr0 : r 0 = 1 := by simp [r, hf0]
  have hr_step : ∀ k, f (k + 1) + r (k + 1) = r k := by
    intro k; simp only [r, Finset.sum_range_succ]; ring
  have hr_nn : ∀ k, 0 ≤ r k := fun k ↦ by
    have hle := hf_sum.summable.sum_le_tsum (Finset.range (k + 1)) (fun m _ ↦ hf_nn m)
    rw [hf_sum.tsum_eq] at hle
    dsimp [r]; linarith
  have hr_eq_tsum : ∀ k, r k = ∑' j, f (j + (k + 1)) := by
    intro k
    have h := hf_sum.summable.sum_add_tsum_nat_add (k + 1)
    rw [hf_sum.tsum_eq] at h
    dsimp [r]; linarith
  have hconv_r : ∀ n, ∑ k ∈ Finset.range (n + 1), r k * u (n - k) = 1 := by
    intro n
    induction n with
    | zero => simp [hr0, hu0]
    | succ n ih =>
      rw [Finset.sum_range_succ', hr0, one_mul, Nat.sub_zero, hu_rec, ← Finset.sum_add_distrib]
      have hrew : ∀ k ∈ Finset.range (n + 1),
          r (k + 1) * u (n + 1 - (k + 1)) + f (k + 1) * u (n - k) = r k * u (n - k) := by
        intro k _
        rw [Nat.succ_sub_succ, ← add_mul, add_comm, hr_step k]
      rw [Finset.sum_congr rfl hrew, ih]
  set μ : ENNReal := ∑' n : ℕ, (n : ENNReal) * ENNReal.ofReal (f n)
  have hts_r_eq_mu : ∑' k : ℕ, ENNReal.ofReal (r k) = μ := by
    have hterm : ∀ k : ℕ, ENNReal.ofReal (r k) =
        ∑' n : ℕ, if k < n then ENNReal.ofReal (f n) else 0 := by
      intro k
      rw [hr_eq_tsum k,
        ENNReal.ofReal_tsum_of_nonneg (fun j ↦ hf_nn (j + (k + 1)))
          ((summable_nat_add_iff (k + 1)).mpr hf_sum.summable)]
      refine le_antisymm ?_ ?_
      · refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
        have hsub : (Finset.range M).image (fun j ↦ j + (k + 1)) ⊆
            Finset.range (M + (k + 1)) := by
          intro n hn
          obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
          rw [Finset.mem_range] at hj ⊢; omega
        have hinj : ∀ j₁ ∈ Finset.range M, ∀ j₂ ∈ Finset.range M,
            j₁ + (k + 1) = j₂ + (k + 1) → j₁ = j₂ := fun _ _ _ _ h ↦ by omega
        calc ∑ j ∈ Finset.range M, ENNReal.ofReal (f (j + (k + 1)))
            = ∑ j ∈ Finset.range M,
                (if k < j + (k + 1) then ENNReal.ofReal (f (j + (k + 1))) else 0) :=
              Finset.sum_congr rfl fun j _ ↦ by simp [show k < j + (k + 1) by omega]
          _ = ∑ n ∈ (Finset.range M).image (fun j ↦ j + (k + 1)),
                (if k < n then ENNReal.ofReal (f n) else 0) :=
              (Finset.sum_image (f := fun n ↦ if k < n then ENNReal.ofReal (f n) else 0) hinj).symm
          _ ≤ ∑ n ∈ Finset.range (M + (k + 1)),
                (if k < n then ENNReal.ofReal (f n) else 0) := Finset.sum_le_sum_of_subset hsub
          _ ≤ ∑' n : ℕ, if k < n then ENNReal.ofReal (f n) else 0 :=
              ENNReal.sum_le_tsum _
      · refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
        by_cases hN : N ≤ k + 1
        · have h0 : ∑ n ∈ Finset.range N, (if k < n then ENNReal.ofReal (f n) else 0) = 0 :=
            Finset.sum_eq_zero fun n hn ↦ by
              have : ¬ k < n := by have := Finset.mem_range.mp hn; omega
              simp [this]
          rw [h0]; exact bot_le
        · push Not at hN
          have hsub : (Finset.range (N - (k + 1))).image (fun j ↦ j + (k + 1)) ⊆
              Finset.range N := by
            intro n hn
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
            rw [Finset.mem_range] at hj ⊢; omega
          have hinj : ∀ j₁ ∈ Finset.range (N - (k + 1)), ∀ j₂ ∈ Finset.range (N - (k + 1)),
              j₁ + (k + 1) = j₂ + (k + 1) → j₁ = j₂ := fun _ _ _ _ h ↦ by omega
          have heq : ∑ n ∈ Finset.range N, (if k < n then ENNReal.ofReal (f n) else 0) =
              ∑ j ∈ Finset.range (N - (k + 1)), ENNReal.ofReal (f (j + (k + 1))) := by
            calc ∑ n ∈ Finset.range N, (if k < n then ENNReal.ofReal (f n) else 0)
                = ∑ n ∈ (Finset.range (N - (k + 1))).image (fun j ↦ j + (k + 1)),
                    (if k < n then ENNReal.ofReal (f n) else 0) := by
                  symm
                  refine Finset.sum_subset hsub fun n hn hni ↦ ?_
                  have : ¬ k < n := by
                    intro hlt
                    apply hni
                    rw [Finset.mem_image]
                    refine ⟨n - (k + 1), Finset.mem_range.mpr ?_, by omega⟩
                    rw [Finset.mem_range] at hn; omega
                  simp [this]
              _ = ∑ j ∈ Finset.range (N - (k + 1)),
                    (if k < j + (k + 1) then ENNReal.ofReal (f (j + (k + 1))) else 0) :=
                  Finset.sum_image hinj
              _ = ∑ j ∈ Finset.range (N - (k + 1)), ENNReal.ofReal (f (j + (k + 1))) :=
                  Finset.sum_congr rfl fun j _ ↦ by simp [show k < j + (k + 1) by omega]
          rw [heq]
          exact ENNReal.sum_le_tsum _
    simp_rw [hterm]
    rw [ENNReal.tsum_comm]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_eq_sum (s := Finset.range n) (fun k hk ↦ by
      have : ¬ k < n := by simpa using hk
      simp [this])]
    have hcongr : ∑ k ∈ Finset.range n, (if k < n then ENNReal.ofReal (f n) else 0) =
        ∑ _k ∈ Finset.range n, ENNReal.ofReal (f n) :=
      Finset.sum_congr rfl fun k hk ↦ by simp [Finset.mem_range.mp hk]
    rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  obtain ⟨L, hL0, hL1, hL_ub, seqL, hseqL_top, hseqL_lim⟩ := exists_upper_limit_point hu_bounds
  obtain ⟨pL, hpL_top, hpL_lim⟩ := renewal_all_shifts hgcd
    (fun k hk hfk _ hs_top hs_lim ↦
      renewal_shift_upper hf0 hf_nn hf_sum hu_bounds hu_rec hL0 hL_ub hk hfk hs_top hs_lim)
    hseqL_top hseqL_lim
  have hL_bound : ∀ K : ℕ, L * (∑ k ∈ Finset.range K, r k) ≤ 1 := by
    intro K
    have ht : Tendsto (fun m ↦ ∑ k ∈ Finset.range K, r k * u (pL m - k)) atTop
        (𝓝 (∑ k ∈ Finset.range K, r k * L)) :=
      tendsto_finsetSum (Finset.range K) fun k _ ↦ (hpL_lim k).const_mul (r k)
    have hev : ∀ᶠ m in atTop, ∑ k ∈ Finset.range K, r k * u (pL m - k) ≤ 1 := by
      filter_upwards [hpL_top.eventually (eventually_ge_atTop K)] with m hm
      calc ∑ k ∈ Finset.range K, r k * u (pL m - k)
          ≤ ∑ k ∈ Finset.range (pL m + 1), r k * u (pL m - k) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
              fun k _ _ ↦ mul_nonneg (hr_nn k) (hu_bounds _).1
        _ = 1 := hconv_r (pL m)
    have hle := le_of_tendsto ht hev
    rw [← Finset.sum_mul, mul_comm] at hle
    exact hle
  by_cases hμ_top : μ = ⊤
  · have hnsum : ¬ Summable r := by
      intro hsr
      have hne : ∑' k, ENNReal.ofReal (r k) ≠ ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg hr_nn hsr]
        exact ENNReal.ofReal_ne_top
      rw [hts_r_eq_mu, hμ_top] at hne
      exact hne rfl
    have hL_zero : L = 0 := by
      by_contra hne
      have hL_pos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
      apply hnsum
      refine summable_of_sum_range_le hr_nn (c := 1 / L) fun K ↦ ?_
      rw [le_div_iff₀ hL_pos, mul_comm]
      exact hL_bound K
    rw [hμ_top, ENNReal.inv_top, ENNReal.toReal_zero]
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hL_ub (ε / 2) (half_pos hε)] with n hn
    rw [hL_zero, zero_add] at hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hu_bounds n).1]
    linarith
  · have hsr : Summable r := by
      have hne : ∑' k, ENNReal.ofReal (r k) ≠ ⊤ := by rwa [hts_r_eq_mu]
      simp only [ENNReal.ofReal, ENNReal.tsum_coe_ne_top_iff_summable] at hne
      simpa [Real.coe_toNNReal _ (hr_nn _)] using NNReal.summable_coe.mpr hne
    have hts_r_eq : ∑' k, r k = μ.toReal := by
      have h1 : ENNReal.ofReal (∑' k, r k) = μ := by
        rw [ENNReal.ofReal_tsum_of_nonneg hr_nn hsr, hts_r_eq_mu]
      rw [← h1, ENNReal.toReal_ofReal (tsum_nonneg hr_nn)]
    have hμ_ge_one : 1 ≤ μ.toReal := by
      rw [← hts_r_eq, ← hr0]
      exact hsr.le_tsum 0 (fun k _ ↦ hr_nn k)
    have hμ_pos : 0 < μ.toReal := lt_of_lt_of_le zero_lt_one hμ_ge_one
    have hL_le : L * μ.toReal ≤ 1 := by
      have ht : Tendsto (fun K ↦ L * ∑ k ∈ Finset.range K, r k) atTop (𝓝 (L * μ.toReal)) := by
        rw [← hts_r_eq]
        exact hsr.hasSum.tendsto_sum_nat.const_mul L
      exact le_of_tendsto ht (Eventually.of_forall hL_bound)
    obtain ⟨l, hl0, hl1, hl_lb, seql, hseql_top, hseql_lim⟩ := exists_lower_limit_point hu_bounds
    obtain ⟨pl, hpl_top, hpl_lim⟩ := renewal_all_shifts hgcd
      (fun k hk hfk _ hs_top hs_lim ↦
        renewal_shift_lower hf0 hf_nn hf_sum hu_bounds hu_rec hl0 hl1 hl_lb hk hfk hs_top hs_lim)
      hseql_top hseql_lim
    have hl_bound : ∀ K : ℕ, 1 ≤ l * (∑ k ∈ Finset.range K, r k) +
        (μ.toReal - ∑ k ∈ Finset.range K, r k) := by
      intro K
      have ht : Tendsto (fun m ↦ (∑ k ∈ Finset.range K, r k * u (pl m - k)) +
          (μ.toReal - ∑ k ∈ Finset.range K, r k)) atTop
          (𝓝 ((∑ k ∈ Finset.range K, r k * l) + (μ.toReal - ∑ k ∈ Finset.range K, r k))) :=
        (tendsto_finsetSum (Finset.range K) fun k _ ↦ (hpl_lim k).const_mul (r k)).add
          tendsto_const_nhds
      have hev : ∀ᶠ m in atTop, 1 ≤ (∑ k ∈ Finset.range K, r k * u (pl m - k)) +
          (μ.toReal - ∑ k ∈ Finset.range K, r k) := by
        filter_upwards [hpl_top.eventually (eventually_ge_atTop K)] with m hm
        have hsplit := Finset.sum_range_add_sum_Ico (fun k ↦ r k * u (pl m - k))
          (show K ≤ pl m + 1 by omega)
        rw [hconv_r (pl m)] at hsplit
        have htail : ∑ k ∈ Finset.Ico K (pl m + 1), r k * u (pl m - k) ≤
            μ.toReal - ∑ k ∈ Finset.range K, r k := by
          calc ∑ k ∈ Finset.Ico K (pl m + 1), r k * u (pl m - k)
              ≤ ∑ k ∈ Finset.Ico K (pl m + 1), r k :=
                Finset.sum_le_sum fun k _ ↦ mul_le_of_le_one_right (hr_nn k) (hu_bounds _).2
            _ = (∑ k ∈ Finset.range (pl m + 1), r k) - ∑ k ∈ Finset.range K, r k := by
                have := Finset.sum_range_add_sum_Ico r (show K ≤ pl m + 1 by omega); linarith
            _ ≤ μ.toReal - ∑ k ∈ Finset.range K, r k := by
                rw [← hts_r_eq]
                have := hsr.sum_le_tsum (Finset.range (pl m + 1)) (fun k _ ↦ hr_nn k)
                linarith
        linarith
      have hge := ge_of_tendsto ht hev
      rw [← Finset.sum_mul, mul_comm] at hge
      exact hge
    have hl_ge : 1 ≤ l * μ.toReal := by
      have ht1 : Tendsto (fun K ↦ l * ∑ k ∈ Finset.range K, r k) atTop (𝓝 (l * μ.toReal)) := by
        rw [← hts_r_eq]
        exact hsr.hasSum.tendsto_sum_nat.const_mul l
      have ht2 : Tendsto (fun K ↦ μ.toReal - ∑ k ∈ Finset.range K, r k) atTop (𝓝 0) := by
        rw [← hts_r_eq]
        have h := (tendsto_const_nhds (x := ∑' k, r k)).sub hsr.hasSum.tendsto_sum_nat
        rwa [sub_self] at h
      have ht := ht1.add ht2
      rw [add_zero] at ht
      exact ge_of_tendsto ht (Eventually.of_forall hl_bound)
    have hinv_eq : μ⁻¹.toReal = 1 / μ.toReal := by
      rw [ENNReal.toReal_inv, one_div]
    have hL_le_inv : L ≤ μ⁻¹.toReal := by
      rw [hinv_eq, le_div_iff₀ hμ_pos]; exact hL_le
    have hinv_le_l : μ⁻¹.toReal ≤ l := by
      rw [hinv_eq, div_le_iff₀ hμ_pos]; linarith
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hL_ub (ε / 2) (half_pos hε), hl_lb (ε / 2) (half_pos hε)] with n hn_ub hn_lb
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

end RenewalTheorem

/-! ## Section 5: Mean return times, positive/null recurrence, and infinite-state ergodic theory -/

namespace CountableChain

variable {ι : Type*} [Countable ι]

/-- The **mean return time** `μ_j = ∑' n, n * L^{(n)}_{jj} ∈ [0, ∞]` of state `j`. -/
noncomputable def meanReturnTime (P : CountableChain ι) (j : ι) : ENNReal :=
  ∑' n : ℕ, (n : ENNReal) * ENNReal.ofReal (P.firstHit j n j)

/-- A state `j` is **positive recurrent** if it is recurrent and has finite mean return time
`μ_j < ∞`. -/
def IsPositiveRecurrent (P : CountableChain ι) (j : ι) : Prop :=
  P.IsRecurrent j ∧ P.meanReturnTime j ≠ ⊤

/-- A state `j` is **null recurrent** if it is recurrent and has infinite mean return time
`μ_j = ∞`. -/
def IsNullRecurrent (P : CountableChain ι) (j : ι) : Prop :=
  P.IsRecurrent j ∧ P.meanReturnTime j = ⊤

/-- Every recurrent state has mean return time at least `1`. -/
theorem meanReturnTime_ge_one_of_isRecurrent (P : CountableChain ι) {j : ι}
    (hrec : P.IsRecurrent j) : 1 ≤ P.meanReturnTime j := by
  have hsum1 : ∑' n, P.firstHit j n j = 1 := (P.isRecurrent_iff_tsum_firstHit_eq_one j).mp hrec
  have h1 : (1 : ENNReal) = ∑' n, ENNReal.ofReal (P.firstHit j n j) := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ P.firstHit_nonneg j n j) (P.summable_firstHit j j),
      hsum1, ENNReal.ofReal_one]
  rw [h1, meanReturnTime]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  cases n with
  | zero => simp [firstHit]
  | succ m =>
    have hge : (1 : ENNReal) ≤ ((m + 1 : ℕ) : ENNReal) := by exact_mod_cast Nat.succ_pos m
    calc ENNReal.ofReal (P.firstHit j (m + 1) j)
        = 1 * ENNReal.ofReal (P.firstHit j (m + 1) j) := (one_mul _).symm
      _ ≤ ((m + 1 : ℕ) : ENNReal) * ENNReal.ofReal (P.firstHit j (m + 1) j) := by gcongr

/-- The reciprocal mean return time `(μ_j)⁻¹.toReal` is strictly positive for positive-recurrent
states. -/
theorem inv_meanReturnTime_pos_of_isPositiveRecurrent (P : CountableChain ι) {j : ι}
    (hpos : P.IsPositiveRecurrent j) : 0 < (P.meanReturnTime j)⁻¹.toReal := by
  have hge : 1 ≤ P.meanReturnTime j := P.meanReturnTime_ge_one_of_isRecurrent hpos.1
  have hne0 : P.meanReturnTime j ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hge)
  rw [ENNReal.toReal_inv]
  exact inv_pos.mpr (ENNReal.toReal_pos hne0 hpos.2)

/-- The reciprocal mean return time `(μ_j)⁻¹.toReal` vanishes for null-recurrent states. -/
theorem inv_meanReturnTime_eq_zero_of_isNullRecurrent (P : CountableChain ι) {j : ι}
    (hnull : P.IsNullRecurrent j) : (P.meanReturnTime j)⁻¹.toReal = 0 := by
  rw [hnull.2, ENNReal.inv_top, ENNReal.toReal_zero]

/-- Renewal recurrence for diagonal transition probabilities `P^{(n)}_{jj}`. -/
private theorem step_self_renewal (P : CountableChain ι) (j : ι) (n : ℕ) :
    P.step (n + 1) j j =
      ∑ k ∈ Finset.range (n + 1), P.firstHit j (k + 1) j * P.step (n - k) j j := by
  rw [P.step_succ_eq_sum_firstHit n j j, Finset.sum_range_succ']
  simp only [firstHit, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Nat.succ_sub_succ]

/-- The support gcd of first-return probabilities `L^{(n)}_{jj}` equals the period of `j`. -/
theorem setGcd_firstHit_eq_period (P : CountableChain ι) (j : ι) :
    setGcd {n : ℕ | 0 < n ∧ 0 < P.firstHit j n j} = P.period j := by
  exact setGcd_renewal_eq (fun n ↦ P.firstHit_nonneg j n j) (by simp [step_zero])
    (P.step_self_renewal j)

/-- Every recurrent state has positive period `d_j ≥ 1`. -/
theorem period_pos_of_isRecurrent (P : CountableChain ι) {j : ι} (hrec : P.IsRecurrent j) :
    0 < P.period j := by
  have hsum1 : ∑' n, P.firstHit j n j = 1 := (P.isRecurrent_iff_tsum_firstHit_eq_one j).mp hrec
  have hex : ∃ n, 0 < n ∧ 0 < P.firstHit j n j := by
    by_contra h
    push Not at h
    have hzero : ∀ n, P.firstHit j n j = 0 := fun n ↦ by
      cases n with
      | zero => rfl
      | succ m => exact le_antisymm (h (m + 1) (Nat.succ_pos m)) (P.firstHit_nonneg j (m + 1) j)
    simp [hzero] at hsum1
  obtain ⟨n, hn_pos, hfn⟩ := hex
  rw [← P.setGcd_firstHit_eq_period j]
  exact setGcd_pos_of_exists_pos ⟨n, ⟨hn_pos, hfn⟩, hn_pos⟩

theorem firstHit_eq_zero_of_not_dvd_period (P : CountableChain ι) (j : ι) {n : ℕ}
    (h : ¬ P.period j ∣ n) : P.firstHit j n j = 0 := by
  rcases (P.firstHit_nonneg j n j).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exfalso
    have hn_pos : 0 < n := by
      cases n with
      | zero => simp [firstHit] at hpos
      | succ m => exact Nat.succ_pos m
    apply h
    rw [← P.setGcd_firstHit_eq_period j]
    exact setGcd_dvd ⟨hn_pos, hpos⟩

theorem step_self_eq_zero_of_not_dvd_period (P : CountableChain ι) (j : ι) {n : ℕ}
    (h : ¬ P.period j ∣ n) : P.step n j j = 0 := by
  rcases (P.step_nonneg n j j).eq_or_lt with h0 | hpos
  · exact h0.symm
  · exfalso
    have hn_pos : 0 < n := by
      cases n with
      | zero => exact (h (dvd_zero _)).elim
      | succ m => exact Nat.succ_pos m
    exact h (setGcd_dvd (S := P.returnTimes j) ⟨hn_pos, hpos⟩)

/-- **Diagonal Aperiodic Ergodic Limit (Kolmogorov 1936 / Erdős–Feller–Pollard 1949).**
For any recurrent aperiodic state `j`, `P^{(n)}_{jj} → (μ_j)⁻¹` (and `0` if null recurrent). -/
theorem tendsto_step_self_of_recurrent_aperiodic (P : CountableChain ι) {j : ι}
    (hrec : P.IsRecurrent j) (haper : P.IsAperiodic j) :
    Tendsto (fun n ↦ P.step n j j) atTop (𝓝 (P.meanReturnTime j)⁻¹.toReal) := by
  have hsum : HasSum (fun n ↦ P.firstHit j n j) 1 := by
    rw [← (P.isRecurrent_iff_tsum_firstHit_eq_one j).mp hrec]
    exact (P.summable_firstHit j j).hasSum
  have hgcd : setGcd {n : ℕ | 0 < n ∧ 0 < P.firstHit j n j} = 1 := by
    rw [P.setGcd_firstHit_eq_period j]
    exact haper
  exact renewal_tendsto_inv_mean rfl (fun n ↦ P.firstHit_nonneg j n j) hsum hgcd
    (by simp [step_zero]) (P.step_self_renewal j)

/-- Helper: sum over `range (M * d)` of a function supported on multiples of `d > 0` equals the
decimated sum over `range M`. -/
private theorem sum_range_mul_of_support_dvd {M d : ℕ} (hd : 0 < d) {α : Type*}
    [AddCommMonoid α] (g : ℕ → α) (hsupp : ∀ n, ¬ d ∣ n → g n = 0) :
    ∑ n ∈ Finset.range (M * d), g n = ∑ m ∈ Finset.range M, g (m * d) := by
  have hinj : ∀ m₁ ∈ Finset.range M, ∀ m₂ ∈ Finset.range M, m₁ * d = m₂ * d → m₁ = m₂ :=
    fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd h
  have hsub : (Finset.range M).image (· * d) ⊆ Finset.range (M * d) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
    rw [Finset.mem_range] at hm ⊢
    exact Nat.mul_lt_mul_of_pos_right hm hd
  rw [← Finset.sum_image hinj]
  symm
  refine Finset.sum_subset hsub fun n hn hni ↦ ?_
  refine hsupp n fun hdvd ↦ hni ?_
  obtain ⟨m, rfl⟩ := hdvd
  rw [Finset.mem_image]
  refine ⟨m, Finset.mem_range.mpr ?_, mul_comm m d⟩
  rw [Finset.mem_range] at hn
  rw [mul_comm] at hn
  exact Nat.lt_of_mul_lt_mul_right hn

/-- **Periodic Diagonal Ergodic Theorem (Kolmogorov 1936).**
For any recurrent state `j` with period `d = P.period j ≥ 1`,
`P^{(m d)}_{jj} → d * (μ_j)⁻¹` as `m → ∞` (and `0` in the null-recurrent case). -/
theorem tendsto_step_periodic (P : CountableChain ι) {j : ι} (hrec : P.IsRecurrent j) :
    Tendsto (fun m ↦ P.step (m * P.period j) j j) atTop
      (𝓝 ((P.period j : ℝ) * (P.meanReturnTime j)⁻¹.toReal)) := by
  set d := P.period j
  have hd : 0 < d := P.period_pos_of_isRecurrent hrec
  let f' : ℕ → ℝ := fun m ↦ P.firstHit j (m * d) j
  let u' : ℕ → ℝ := fun m ↦ P.step (m * d) j j
  have hf'0 : f' 0 = 0 := by simp [f', firstHit]
  have hf'_nn : ∀ m, 0 ≤ f' m := fun m ↦ P.firstHit_nonneg j (m * d) j
  have hsum_f' : HasSum f' 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg hf'_nn]
    have hrew : (fun M ↦ ∑ m ∈ Finset.range M, f' m) =
        fun M ↦ ∑ n ∈ Finset.range (M * d), P.firstHit j n j := by
      funext M
      exact (sum_range_mul_of_support_dvd hd (fun n ↦ P.firstHit j n j)
        (fun n hn ↦ P.firstHit_eq_zero_of_not_dvd_period j hn)).symm
    rw [hrew]
    have hmul_top : Tendsto (fun M ↦ M * d) atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      exact ⟨b, fun m hm ↦ le_trans hm (Nat.le_mul_of_pos_right m hd)⟩
    have hbase : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, P.firstHit j n j) atTop (𝓝 1) := by
      have h1 : HasSum (fun n ↦ P.firstHit j n j) 1 := by
        rw [← (P.isRecurrent_iff_tsum_firstHit_eq_one j).mp hrec]
        exact (P.summable_firstHit j j).hasSum
      exact h1.tendsto_sum_nat
    exact hbase.comp hmul_top
  have hgcd' : setGcd {m : ℕ | 0 < m ∧ 0 < f' m} = 1 := by
    have hex : ∃ m, 0 < m ∧ 0 < f' m := by
      by_contra h
      push Not at h
      have hzero : ∀ m, f' m = 0 := fun m ↦ by
        cases m with
        | zero => exact hf'0
        | succ k => exact le_antisymm (h (k + 1) (Nat.succ_pos k)) (hf'_nn (k + 1))
      have h1 := hsum_f'.tsum_eq
      simp [hzero] at h1
    obtain ⟨m₀, hm₀_pos, hm₀⟩ := hex
    set g := setGcd {m : ℕ | 0 < m ∧ 0 < f' m}
    have hg_pos : 0 < g := setGcd_pos_of_exists_pos ⟨m₀, ⟨hm₀_pos, hm₀⟩, hm₀_pos⟩
    have hdvd : g * d ∣ d := by
      change g * d ∣ P.period j
      rw [← P.setGcd_firstHit_eq_period j]
      refine dvd_setGcd fun n ⟨hn_pos, hfn⟩ ↦ ?_
      have hd_n : d ∣ n := by
        by_contra hnd
        linarith [P.firstHit_eq_zero_of_not_dvd_period j hnd]
      obtain ⟨m, rfl⟩ := hd_n
      have hm_pos : 0 < m := Nat.pos_of_mul_pos_left hn_pos
      have hm_mem : m ∈ {m : ℕ | 0 < m ∧ 0 < f' m} := ⟨hm_pos, by dsimp [f']; rwa [mul_comm]⟩
      have hgm : g ∣ m := setGcd_dvd hm_mem
      rw [mul_comm d m]
      exact mul_dvd_mul_right hgm d
    have hle : g * d ≤ d := Nat.le_of_dvd hd hdvd
    have hg_le : g ≤ 1 := by nlinarith
    omega
  have hu'0 : u' 0 = 1 := by simp [u', step_zero]
  have hu'_rec : ∀ m, u' (m + 1) = ∑ k ∈ Finset.range (m + 1), f' (k + 1) * u' (m - k) := by
    intro m
    have hpos : 0 < (m + 1) * d := Nat.mul_pos (Nat.succ_pos m) hd
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    change (m + 1) * d = t + 1 at ht
    dsimp [u', f']
    rw [ht, P.step_succ_eq_sum_firstHit t j j, ← ht]
    have hsplit : ∑ r ∈ Finset.range ((m + 1) * d + 1),
        P.firstHit j r j * P.step ((m + 1) * d - r) j j =
        ∑ r ∈ Finset.range ((m + 2) * d),
        P.firstHit j r j * P.step ((m + 1) * d - r) j j := by
      refine Finset.sum_subset (Finset.range_mono (by nlinarith)) fun r hr hr_not ↦ ?_
      have hr_gt : (m + 1) * d < r := by
        rw [Finset.mem_range] at hr hr_not; omega
      have hndvd : ¬ d ∣ r := by
        intro ⟨q, hq⟩
        rw [Finset.mem_range] at hr
        have : m + 1 < q := by nlinarith
        have : q < m + 2 := by nlinarith
        omega
      rw [P.firstHit_eq_zero_of_not_dvd_period j hndvd, zero_mul]
    rw [show t + 2 = (m + 1) * d + 1 by omega, hsplit]
    rw [sum_range_mul_of_support_dvd hd
      (fun r ↦ P.firstHit j r j * P.step ((m + 1) * d - r) j j)
      (fun r hr ↦ by rw [P.firstHit_eq_zero_of_not_dvd_period j hr, zero_mul])]
    rw [Finset.sum_range_succ']
    simp only [zero_mul, firstHit, add_zero]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    congr 1
    have hsub : (m + 1) * d - (k + 1) * d = (m - k) * d := by
      rw [← Nat.sub_mul, Nat.succ_sub_succ]
    rw [hsub]
  have hlim := renewal_tendsto_inv_mean hf'0 hf'_nn hsum_f' hgcd' hu'0 hu'_rec
  set μ' : ENNReal := ∑' m : ℕ, (m : ENNReal) * ENNReal.ofReal (f' m)
  have hmul_mu : (d : ENNReal) * μ' = P.meanReturnTime j := by
    rw [meanReturnTime, ← ENNReal.tsum_mul_left]
    have hrew : (fun m : ℕ ↦ (d : ENNReal) * ((m : ENNReal) * ENNReal.ofReal (f' m))) =
        fun m : ℕ ↦ ((m * d : ℕ) : ENNReal) * ENNReal.ofReal (P.firstHit j (m * d) j) := by
      funext m
      rw [Nat.cast_mul, mul_comm (m : ENNReal) (d : ENNReal), mul_assoc]
    rw [hrew]
    refine le_antisymm ?_ ?_
    · refine ENNReal.tsum_le_of_sum_range_le fun M ↦ ?_
      rw [← sum_range_mul_of_support_dvd hd
        (fun n ↦ (n : ENNReal) * ENNReal.ofReal (P.firstHit j n j))
        (fun n hn ↦ by rw [P.firstHit_eq_zero_of_not_dvd_period j hn, ENNReal.ofReal_zero,
          mul_zero])]
      exact ENNReal.sum_le_tsum (Finset.range (M * d))
    · refine ENNReal.tsum_le_of_sum_range_le fun N ↦ ?_
      calc ∑ n ∈ Finset.range N, (n : ENNReal) * ENNReal.ofReal (P.firstHit j n j)
          ≤ ∑ n ∈ Finset.range (N * d), (n : ENNReal) * ENNReal.ofReal (P.firstHit j n j) :=
            Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.le_mul_of_pos_right N hd))
        _ = ∑ m ∈ Finset.range N,
              ((m * d : ℕ) : ENNReal) * ENNReal.ofReal (P.firstHit j (m * d) j) :=
            sum_range_mul_of_support_dvd hd
              (fun n ↦ (n : ENNReal) * ENNReal.ofReal (P.firstHit j n j))
              (fun n hn ↦ by rw [P.firstHit_eq_zero_of_not_dvd_period j hn, ENNReal.ofReal_zero,
                mul_zero])
        _ ≤ ∑' m : ℕ, ((m * d : ℕ) : ENNReal) * ENNReal.ofReal (P.firstHit j (m * d) j) :=
            ENNReal.sum_le_tsum (Finset.range N)
  have hval : μ'⁻¹.toReal = (d : ℝ) * (P.meanReturnTime j)⁻¹.toReal := by
    by_cases htop : P.meanReturnTime j = ⊤
    · have hμ'_top : μ' = ⊤ := by
        by_contra hne
        have hlt : (d : ENNReal) * μ' ≠ ⊤ := ENNReal.mul_ne_top (ENNReal.natCast_ne_top d) hne
        rw [hmul_mu, htop] at hlt
        exact hlt rfl
      rw [htop, hμ'_top, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero]
    · have hμ'_ne_top : μ' ≠ ⊤ := by
        intro hμ'_top
        rw [hμ'_top, ENNReal.mul_top (by exact_mod_cast Nat.ne_of_gt hd)] at hmul_mu
        exact htop hmul_mu.symm
      have hd_ne0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd)
      have htoReal : (d : ℝ) * μ'.toReal = (P.meanReturnTime j).toReal := by
        rw [← hmul_mu, ENNReal.toReal_mul, ENNReal.toReal_natCast]
      have hμ_ge : 1 ≤ P.meanReturnTime j := P.meanReturnTime_ge_one_of_isRecurrent hrec
      have hμ_pos : 0 < (P.meanReturnTime j).toReal :=
        ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le zero_lt_one hμ_ge)) htop
      have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hμ'_pos : 0 < μ'.toReal := by nlinarith
      rw [ENNReal.toReal_inv, ENNReal.toReal_inv]
      field_simp [hd_ne0, hμ_pos.ne', hμ'_pos.ne']
      linarith
  rwa [hval] at hlim

/-- **Solidarity of positive recurrence.** Communicating states are either both positive recurrent
or neither is positive recurrent. -/
theorem isPositiveRecurrent_iff_of_communicates (P : CountableChain ι) {i j : ι}
    (h : P.Communicates i j) : P.IsPositiveRecurrent i ↔ P.IsPositiveRecurrent j := by
  have himp : ∀ a b, P.Communicates a b → P.IsPositiveRecurrent b → P.IsPositiveRecurrent a := by
    intro a b hab hpos_b
    have hrec_a : P.IsRecurrent a := (P.isRecurrent_iff_of_communicates hab).mpr hpos_b.1
    refine ⟨hrec_a, ?_⟩
    set d := P.period a
    have hd_eq : P.period b = d := (P.period_eq_of_communicates hab).symm
    have hd_pos : 0 < d := P.period_pos_of_isRecurrent hrec_a
    obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hab
    have hrs_pos : 0 < P.step (r + s) a a :=
      lt_of_lt_of_le (mul_pos hr hs) (P.step_add_ge_mul r s a b a)
    have hd_rs : d ∣ r + s := by
      by_contra hnd
      linarith [P.step_self_eq_zero_of_not_dvd_period a hnd]
    obtain ⟨q, hq⟩ := hd_rs
    have hle : ∀ m : ℕ, P.step r a b * P.step (m * d) b b * P.step s b a ≤
        P.step ((m + q) * d) a a := by
      intro m
      have hidx : r + m * d + s = (m + q) * d := by nlinarith
      rw [← hidx]
      exact P.step_add_add_ge r (m * d) s a b
    have ht_b : Tendsto (fun m ↦ P.step r a b * P.step (m * d) b b * P.step s b a) atTop
        (𝓝 (P.step r a b * ((d : ℝ) * (P.meanReturnTime b)⁻¹.toReal) * P.step s b a)) := by
      have hb := P.tendsto_step_periodic hpos_b.1
      rw [hd_eq] at hb
      exact (hb.const_mul (P.step r a b)).mul_const (P.step s b a)
    have ht_a : Tendsto (fun m ↦ P.step ((m + q) * d) a a) atTop
        (𝓝 ((d : ℝ) * (P.meanReturnTime a)⁻¹.toReal)) :=
      (P.tendsto_step_periodic hrec_a).comp (tendsto_add_atTop_nat q)
    have hlim_le := le_of_tendsto_of_tendsto ht_b ht_a (Eventually.of_forall hle)
    have hinv_b_pos : 0 < (P.meanReturnTime b)⁻¹.toReal :=
      P.inv_meanReturnTime_pos_of_isPositiveRecurrent hpos_b
    have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd_pos
    have hinv_a_pos : 0 < (P.meanReturnTime a)⁻¹.toReal := by
      have hprod : 0 < P.step r a b * ((d : ℝ) * (P.meanReturnTime b)⁻¹.toReal) * P.step s b a :=
        by positivity
      nlinarith
    intro htop
    rw [htop, ENNReal.inv_top, ENNReal.toReal_zero] at hinv_a_pos
    exact lt_irrefl 0 hinv_a_pos
  exact ⟨himp j i (P.communicates_symm h), himp i j h⟩

/-- **Solidarity of null recurrence.** Communicating states are either both null recurrent or
neither is null recurrent. -/
theorem isNullRecurrent_iff_of_communicates (P : CountableChain ι) {i j : ι}
    (h : P.Communicates i j) : P.IsNullRecurrent i ↔ P.IsNullRecurrent j := by
  have hrec := P.isRecurrent_iff_of_communicates h
  have hpos := P.isPositiveRecurrent_iff_of_communicates h
  unfold IsPositiveRecurrent at hpos
  unfold IsNullRecurrent
  tauto

/-! ### Off-diagonal hitting probabilities, aperiodic limit, and Cesàro ergodic theorem -/

/-- Path-concatenation lower bound for taboo transition probabilities. -/
private theorem taboo_add_ge_mul (P : CountableChain ι) (j : ι) (m n : ℕ) (a b c : ι) :
    P.taboo j m a b * P.taboo j n b c ≤ P.taboo j (m + n) a c := by
  classical
  induction n generalizing c with
  | zero =>
    simp only [taboo, add_zero]
    split_ifs with hbc
    · subst hbc; simp
    · simp [P.taboo_nonneg j m a c]
  | succ n ih =>
    simp only [taboo]
    split_ifs with hcj
    · simp
    · have hs_left : Summable (fun l ↦ P.taboo j n b l * P.p l c) :=
        Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (P.taboo_nonneg j n b l) (P.nonneg l c))
          (fun l ↦ mul_le_of_le_one_right (P.taboo_nonneg j n b l) (P.p_le_one l c))
          (P.summable_taboo j n b)
      have hs_right : Summable (fun l ↦ P.taboo j (m + n) a l * P.p l c) :=
        Summable.of_nonneg_of_le
          (fun l ↦ mul_nonneg (P.taboo_nonneg j (m + n) a l) (P.nonneg l c))
          (fun l ↦ mul_le_of_le_one_right (P.taboo_nonneg j (m + n) a l) (P.p_le_one l c))
          (P.summable_taboo j (m + n) a)
      rw [← tsum_mul_left]
      have hs_mul : Summable (fun l ↦ P.taboo j m a b * (P.taboo j n b l * P.p l c)) :=
        hs_left.mul_left _
      refine hs_mul.tsum_le_tsum (fun l ↦ ?_) hs_right
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (ih l) (P.nonneg l c)

/-- If state `i` communicates with a recurrent state `j`, then the chain started at `i` hits `j`
with probability `1`: `∑' m, L^{(m)}_{ij} = 1`. -/
theorem tsum_firstHit_eq_one_of_communicates_recurrent (P : CountableChain ι) {i j : ι}
    (h : P.Communicates i j) (hrec : P.IsRecurrent j) : ∑' m, P.firstHit j m i = 1 := by
  classical
  rcases eq_or_ne i j with rfl | hij
  · exact (P.isRecurrent_iff_tsum_firstHit_eq_one i).mp hrec
  · have hex : ∃ m : ℕ, 0 < P.step m j i := h.2
    set m₀ := Nat.find hex with hm₀_def
    have hm₀_pos_step : 0 < P.step m₀ j i := Nat.find_spec hex
    have hm₀_min : ∀ k < m₀, P.step k j i = 0 := fun k hk ↦
      le_antisymm (le_of_not_gt (Nat.find_min hex hk)) (P.step_nonneg k j i)
    have htab_pos : 0 < P.taboo j m₀ j i := by
      have hdecomp := P.step_eq_taboo_add_sum_firstHit j m₀ j i
      have hsum0 : ∑ k ∈ Finset.range (m₀ + 1), P.firstHit j k j * P.step (m₀ - k) j i = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        cases k with
        | zero => simp [firstHit]
        | succ k' =>
          have hlt : m₀ - (k' + 1) < m₀ := by
            have hm₀_pos : 0 < m₀ := by
              by_contra h0
              have hm0 : m₀ = 0 := by omega
              rw [hm0, step_zero] at hm₀_pos_step
              simp [hij.symm] at hm₀_pos_step
            omega
          rw [hm₀_min _ hlt, mul_zero]
      linarith
    have hineq : ∀ n : ℕ, P.taboo j m₀ j i * (1 - ∑ k ∈ Finset.range (n + 1), P.firstHit j k i) ≤
        1 - ∑ k ∈ Finset.range (m₀ + n + 1), P.firstHit j k j := by
      intro n
      have hc1 := P.firstHit_conservation j n i
      have hc2 := P.firstHit_conservation j (m₀ + n) j
      have hts : P.taboo j m₀ j i * ∑' c, P.taboo j n i c ≤ ∑' c, P.taboo j (m₀ + n) j c := by
        rw [← tsum_mul_left]
        exact ((P.summable_taboo j n i).mul_left _).tsum_le_tsum
          (fun c ↦ P.taboo_add_ge_mul j m₀ n j i c) (P.summable_taboo j (m₀ + n) j)
      have h1 : ∑' c, P.taboo j n i c = 1 - ∑ k ∈ Finset.range (n + 1), P.firstHit j k i := by
        linarith
      have h2 : ∑' c, P.taboo j (m₀ + n) j c =
          1 - ∑ k ∈ Finset.range (m₀ + n + 1), P.firstHit j k j := by
        linarith
      rw [h1, h2] at hts
      exact hts
    have ht1 : Tendsto (fun n ↦ P.taboo j m₀ j i *
        (1 - ∑ k ∈ Finset.range (n + 1), P.firstHit j k i)) atTop
        (𝓝 (P.taboo j m₀ j i * (1 - ∑' k, P.firstHit j k i))) := by
      have hs := ((P.summable_firstHit j i).hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
      exact ((tendsto_const_nhds (x := (1 : ℝ))).sub hs).const_mul _
    have ht2 : Tendsto (fun n ↦ 1 - ∑ k ∈ Finset.range (m₀ + n + 1), P.firstHit j k j) atTop
        (𝓝 0) := by
      have hjj : HasSum (fun k ↦ P.firstHit j k j) 1 := by
        rw [← (P.isRecurrent_iff_tsum_firstHit_eq_one j).mp hrec]
        exact (P.summable_firstHit j j).hasSum
      have hs := hjj.tendsto_sum_nat.comp
        ((tendsto_add_atTop_nat (m₀ + 1)).congr (f₂ := fun n ↦ m₀ + n + 1) fun n ↦ by omega)
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub hs
      rwa [sub_self] at hsub
    have hlim := le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall hineq)
    have hle1 : ∑' k, P.firstHit j k i ≤ 1 := P.tsum_firstHit_le_one j i
    nlinarith

/-- Helper: discrete dominated convergence for truncated weighted sums `∑_{m < N} a m * g m N`. -/
private theorem tendsto_sum_range_mul_of_hasSum {a : ℕ → ℝ} {s L : ℝ}
    (ha_nn : ∀ m, 0 ≤ a m) (ha_sum : HasSum a s)
    {g : ℕ → ℕ → ℝ} (hg : ∀ m N, 0 ≤ g m N ∧ g m N ≤ 1)
    (hg_lim : ∀ m, Tendsto (fun N ↦ g m N) atTop (𝓝 L)) :
    Tendsto (fun N ↦ ∑ m ∈ Finset.range N, a m * g m N) atTop (𝓝 (s * L)) := by
  have hs_nn : 0 ≤ s := by
    rw [← ha_sum.tsum_eq]; exact tsum_nonneg ha_nn
  have hL0 : 0 ≤ L := ge_of_tendsto (hg_lim 0) (Eventually.of_forall fun N ↦ (hg 0 N).1)
  have hL1 : L ≤ 1 := le_of_tendsto (hg_lim 0) (Eventually.of_forall fun N ↦ (hg 0 N).2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htail_lim : Tendsto (fun K ↦ s - ∑ m ∈ Finset.range K, a m) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := s)).sub ha_sum.tendsto_sum_nat
    rwa [sub_self] at h
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp htail_lim) (ε / 4) (by linarith))
  have hK_tail : s - ∑ m ∈ Finset.range K, a m < ε / 4 := by
    have h := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hK_le : ∑ m ∈ Finset.range K, a m ≤ s := by
    rw [← ha_sum.tsum_eq]
    exact ha_sum.summable.sum_le_tsum (Finset.range K) (fun m _ ↦ ha_nn m)
  have hfin : ∀ᶠ N in atTop, ∀ m ∈ Finset.range K, |g m N - L| < ε / (2 * (s + 1)) := by
    rw [Filter.eventually_all_finset]
    intro m _
    filter_upwards [(Metric.tendsto_nhds.mp (hg_lim m)) (ε / (2 * (s + 1))) (by positivity)] with
      N hN
    simpa [Real.dist_eq] using hN
  filter_upwards [hfin, eventually_ge_atTop K] with N hN_fin hNK
  rw [Real.dist_eq]
  have hsplit := Finset.sum_range_add_sum_Ico (fun m ↦ a m * g m N) hNK
  have hdecomp : (∑ m ∈ Finset.range N, a m * g m N) - s * L =
      (∑ m ∈ Finset.range K, a m * (g m N - L)) +
      (∑ m ∈ Finset.Ico K N, a m * g m N) -
      (s - ∑ m ∈ Finset.range K, a m) * L := by
    rw [← hsplit]
    have h1 : ∑ m ∈ Finset.range K, a m * (g m N - L) =
        (∑ m ∈ Finset.range K, a m * g m N) - (∑ m ∈ Finset.range K, a m) * L := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    linarith
  rw [hdecomp]
  have hterm1 : |∑ m ∈ Finset.range K, a m * (g m N - L)| < ε / 2 := by
    calc |∑ m ∈ Finset.range K, a m * (g m N - L)|
        ≤ ∑ m ∈ Finset.range K, |a m * (g m N - L)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ m ∈ Finset.range K, a m * |g m N - L| :=
          Finset.sum_congr rfl fun m _ ↦ by rw [abs_mul, abs_of_nonneg (ha_nn m)]
      _ ≤ ∑ m ∈ Finset.range K, a m * (ε / (2 * (s + 1))) :=
          Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_left (hN_fin m hm).le (ha_nn m)
      _ = (∑ m ∈ Finset.range K, a m) * (ε / (2 * (s + 1))) := (Finset.sum_mul _ _ _).symm
      _ ≤ s * (ε / (2 * (s + 1))) :=
          mul_le_mul_of_nonneg_right hK_le (by positivity)
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
          nlinarith
  have hterm2_nn : 0 ≤ ∑ m ∈ Finset.Ico K N, a m * g m N :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (ha_nn m) (hg m N).1
  have hterm2 : |∑ m ∈ Finset.Ico K N, a m * g m N| < ε / 4 := by
    rw [abs_of_nonneg hterm2_nn]
    calc ∑ m ∈ Finset.Ico K N, a m * g m N
        ≤ ∑ m ∈ Finset.Ico K N, a m :=
          Finset.sum_le_sum fun m _ ↦ mul_le_of_le_one_right (ha_nn m) (hg m N).2
      _ = (∑ m ∈ Finset.range N, a m) - ∑ m ∈ Finset.range K, a m := by
          have := Finset.sum_range_add_sum_Ico a hNK; linarith
      _ ≤ s - ∑ m ∈ Finset.range K, a m := by
          have hle := ha_sum.summable.sum_le_tsum (Finset.range N) (fun m _ ↦ ha_nn m)
          rw [ha_sum.tsum_eq] at hle; linarith
      _ < ε / 4 := hK_tail
  have hterm3 : |(s - ∑ m ∈ Finset.range K, a m) * L| < ε / 4 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hL0)]
    nlinarith
  have htri1 := abs_sub ((∑ m ∈ Finset.range K, a m * (g m N - L)) +
      ∑ m ∈ Finset.Ico K N, a m * g m N) ((s - ∑ m ∈ Finset.range K, a m) * L)
  have htri2 := abs_add_le (∑ m ∈ Finset.range K, a m * (g m N - L))
      (∑ m ∈ Finset.Ico K N, a m * g m N)
  linarith

/-- **Off-Diagonal Aperiodic Ergodic Theorem (Kolmogorov 1936).**
For an irreducible aperiodic recurrent countable Markov chain, `P^{(n)}_{ij} → (μ_j)⁻¹` as
`n → ∞` for every pair of states `i, j` (in particular, `P^{(n)}_{ij} → 0` when null recurrent). -/
theorem tendsto_step_of_irreducible_aperiodic (P : CountableChain ι)
    (hirr : P.IsIrreducible) (hrec : ∃ i₀, P.IsRecurrent i₀)
    (haper : ∃ i₀, P.IsAperiodic i₀) (i j : ι) :
    Tendsto (fun n ↦ P.step n i j) atTop (𝓝 (P.meanReturnTime j)⁻¹.toReal) := by
  obtain ⟨i₁, hi₁⟩ := hrec
  obtain ⟨i₂, hi₂⟩ := haper
  have hrec_j : P.IsRecurrent j := (P.isRecurrent_iff_of_communicates (hirr i₁ j)).mp hi₁
  have haper_j : P.IsAperiodic j := by
    unfold IsAperiodic at hi₂ ⊢
    rw [← P.period_eq_of_communicates (hirr i₂ j)]
    exact hi₂
  have hhit1 : HasSum (fun m ↦ P.firstHit j m i) 1 := by
    rw [← P.tsum_firstHit_eq_one_of_communicates_recurrent (hirr i j) hrec_j]
    exact (P.summable_firstHit j i).hasSum
  have hdiag := P.tendsto_step_self_of_recurrent_aperiodic hrec_j haper_j
  have hlim_succ : Tendsto (fun N ↦ ∑ m ∈ Finset.range N,
      P.firstHit j m i * P.step (N - 1 - m) j j) atTop
      (𝓝 (1 * (P.meanReturnTime j)⁻¹.toReal)) := by
    refine tendsto_sum_range_mul_of_hasSum (fun m ↦ P.firstHit_nonneg j m i) hhit1
      (fun m N ↦ ⟨P.step_nonneg _ j j, P.step_le_one _ j j⟩) fun m ↦ ?_
    exact hdiag.comp (tendsto_sub_const_atTop (tendsto_sub_const_atTop tendsto_id 1) m)
  rw [one_mul] at hlim_succ
  have hshift : Tendsto (fun n ↦ ∑ m ∈ Finset.range (n + 2),
      P.firstHit j m i * P.step (n + 2 - 1 - m) j j) atTop
      (𝓝 (P.meanReturnTime j)⁻¹.toReal) :=
    hlim_succ.comp (tendsto_add_atTop_nat 2)
  have hrew : (fun n ↦ ∑ m ∈ Finset.range (n + 2),
      P.firstHit j m i * P.step (n + 2 - 1 - m) j j) = fun n ↦ P.step (n + 1) i j := by
    funext n
    rw [P.step_succ_eq_sum_firstHit n i j]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  rw [hrew] at hshift
  exact (tendsto_add_atTop_iff_nat 1).mp hshift

/-- Helper: Cesàro mean of a convergent sequence converges to the same limit. -/
private theorem tendsto_cesaro_of_tendsto {a : ℕ → ℝ} {L : ℝ}
    (ha : Tendsto a atTop (𝓝 L)) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, a n) atTop (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp ha) (ε / 2) (half_pos hε))
  set C := ∑ n ∈ Finset.range K, |a n - L|
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * C / ε)
  refine eventually_atTop.mpr ⟨max (max K 1) N₁, fun N hN ↦ ?_⟩
  have hNK : K ≤ N := le_trans (le_max_left K 1) (le_trans (le_max_left _ N₁) hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_trans (le_max_right K 1) (le_trans (le_max_left _ N₁) hN)
    exact Nat.cast_pos.mpr (by omega)
  have hN_gt : 2 * C / ε < (N : ℝ) :=
    lt_of_lt_of_le hN₁ (Nat.cast_le.mpr (le_trans (le_max_right _ N₁) hN))
  rw [Real.dist_eq]
  have hrew : (1 / (N : ℝ)) * (∑ n ∈ Finset.range N, a n) - L =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, (a n - L) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
    field_simp [hN_pos.ne']
  rw [hrew, abs_mul, abs_of_pos (one_div_pos.mpr hN_pos)]
  have hsum_le : |∑ n ∈ Finset.range N, (a n - L)| ≤ C + ((N - K : ℕ) : ℝ) * (ε / 2) := by
    rw [← Finset.sum_range_add_sum_Ico (fun n ↦ a n - L) hNK]
    calc |∑ n ∈ Finset.range K, (a n - L) + ∑ n ∈ Finset.Ico K N, (a n - L)|
        ≤ |∑ n ∈ Finset.range K, (a n - L)| + |∑ n ∈ Finset.Ico K N, (a n - L)| :=
          abs_add_le _ _
      _ ≤ C + ∑ n ∈ Finset.Ico K N, |a n - L| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
      _ ≤ C + ∑ _n ∈ Finset.Ico K N, (ε / 2) := by
          gcongr with n hn
          have h := hK n (Finset.mem_Ico.mp hn).1
          rw [Real.dist_eq] at h
          exact h.le
      _ = C + ((N - K : ℕ) : ℝ) * (ε / 2) := by
          rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
  have hNK_le : ((N - K : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N K)
  have hC_lt : (1 / (N : ℝ)) * C < ε / 2 := by
    rw [one_div, inv_mul_lt_iff₀ hN_pos]
    rw [div_lt_iff₀ hε] at hN_gt
    linarith
  have h2 : (1 / (N : ℝ)) * (((N - K : ℕ) : ℝ) * (ε / 2)) ≤ ε / 2 := by
    have : (1 / (N : ℝ)) * ((N - K : ℕ) : ℝ) ≤ 1 := by
      rw [one_div, inv_mul_le_iff₀ hN_pos, mul_one]; exact hNK_le
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left hsum_le (one_div_pos.mpr hN_pos).le
  rw [mul_add] at h3
  linarith

/-- Diagonal Cesàro limit for any recurrent state `j` (any period `d ≥ 1`). -/
theorem tendsto_cesaro_self_of_isRecurrent (P : CountableChain ι) {j : ι}
    (hrec : P.IsRecurrent j) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n j j)
      atTop (𝓝 (P.meanReturnTime j)⁻¹.toReal) := by
  set d := P.period j
  have hd : 0 < d := P.period_pos_of_isRecurrent hrec
  have hd_rpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hces_d := tendsto_cesaro_of_tendsto (P.tendsto_step_periodic hrec)
  have hdiv_top : Tendsto (fun N : ℕ ↦ N / d) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨b * d, fun N hN ↦ (Nat.le_div_iff_mul_le hd).mpr hN⟩
  have hratio_lo : Tendsto (fun N : ℕ ↦ ((N / d : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 (1 / (d : ℝ))) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
    refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
    have hN_pos : (0 : ℝ) < (N : ℝ) :=
      Nat.cast_pos.mpr (by have := le_trans (le_max_right N₀ 1) hN; omega)
    have hN_gt : 1 / ε < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN))
    have hdiv : ((N / d : ℕ) : ℝ) * (d : ℝ) + ((N % d : ℕ) : ℝ) = (N : ℝ) := by
      exact_mod_cast (by rw [mul_comm]; exact Nat.div_add_mod N d : N / d * d + N % d = N)
    have hrem_lt : ((N % d : ℕ) : ℝ) < (d : ℝ) := Nat.cast_lt.mpr (Nat.mod_lt N hd)
    have hrem_nn : (0 : ℝ) ≤ ((N % d : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [Real.dist_eq]
    have hdiff : ((N / d : ℕ) : ℝ) / (N : ℝ) - 1 / (d : ℝ) =
        -(((N % d : ℕ) : ℝ) / ((N : ℝ) * (d : ℝ))) := by
      field_simp [hN_pos.ne', hd_rpos.ne']
      linarith
    rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
    have h1 : ((N % d : ℕ) : ℝ) / ((N : ℝ) * (d : ℝ)) < 1 / (N : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hN_pos]
      nlinarith
    have h2 : 1 / (N : ℝ) < ε := by
      rw [div_lt_iff₀ hN_pos]
      rw [div_lt_iff₀ hε] at hN_gt
      linarith
    linarith
  have hratio_hi : Tendsto (fun N : ℕ ↦ ((N / d + 1 : ℕ) : ℝ) / (N : ℝ)) atTop
      (𝓝 (1 / (d : ℝ))) := by
    have h1 : (fun N : ℕ ↦ ((N / d + 1 : ℕ) : ℝ) / (N : ℝ)) =
        fun N : ℕ ↦ ((N / d : ℕ) : ℝ) / (N : ℝ) + 1 / (N : ℝ) := by
      funext N; push_cast; ring
    rw [h1]
    have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_one_div_atTop_nhds_zero_nat
    simpa using hratio_lo.add h0
  have hlo : Tendsto (fun N : ℕ ↦
      (((N / d : ℕ) : ℝ) / (N : ℝ)) *
        ((1 / ((N / d : ℕ) : ℝ)) * ∑ m ∈ Finset.range (N / d), P.step (m * d) j j))
      atTop (𝓝 (P.meanReturnTime j)⁻¹.toReal) := by
    have h := hratio_lo.mul (hces_d.comp hdiv_top)
    have heq : (1 / (d : ℝ)) * ((d : ℝ) * (P.meanReturnTime j)⁻¹.toReal) =
        (P.meanReturnTime j)⁻¹.toReal := by field_simp [hd_rpos.ne']
    rwa [heq] at h
  have hhi : Tendsto (fun N : ℕ ↦
      (((N / d + 1 : ℕ) : ℝ) / (N : ℝ)) *
        ((1 / ((N / d + 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.range (N / d + 1), P.step (m * d) j j))
      atTop (𝓝 (P.meanReturnTime j)⁻¹.toReal) := by
    have h := hratio_hi.mul (hces_d.comp ((tendsto_add_atTop_nat 1).comp hdiv_top))
    have heq : (1 / (d : ℝ)) * ((d : ℝ) * (P.meanReturnTime j)⁻¹.toReal) =
        (P.meanReturnTime j)⁻¹.toReal := by field_simp [hd_rpos.ne']
    rwa [heq] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
  · filter_upwards [eventually_ge_atTop d] with N hN
    have hqd_pos : (0 : ℝ) < ((N / d : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.div_pos_iff.mpr ⟨hd, hN⟩)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcancel : (((N / d : ℕ) : ℝ) / (N : ℝ)) *
        ((1 / ((N / d : ℕ) : ℝ)) * ∑ m ∈ Finset.range (N / d), P.step (m * d) j j) =
        (1 / (N : ℝ)) * ∑ m ∈ Finset.range (N / d), P.step (m * d) j j := by
      field_simp [hqd_pos.ne', hN_pos.ne']
    rw [hcancel]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_range_mul_of_support_dvd hd (fun n ↦ P.step n j j)
      (fun n hn ↦ P.step_self_eq_zero_of_not_dvd_period j hn)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (Nat.div_mul_le_self N d)) (fun n _ _ ↦ P.step_nonneg n j j)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hqd_pos : (0 : ℝ) < ((N / d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcancel : (((N / d + 1 : ℕ) : ℝ) / (N : ℝ)) *
        ((1 / ((N / d + 1 : ℕ) : ℝ)) * ∑ m ∈ Finset.range (N / d + 1), P.step (m * d) j j) =
        (1 / (N : ℝ)) * ∑ m ∈ Finset.range (N / d + 1), P.step (m * d) j j := by
      field_simp [hqd_pos.ne', hN_pos.ne']
    rw [hcancel]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [← sum_range_mul_of_support_dvd hd (fun n ↦ P.step n j j)
      (fun n hn ↦ P.step_self_eq_zero_of_not_dvd_period j hn)]
    have hle : N ≤ (N / d + 1) * d := by
      have hdiv := Nat.div_add_mod N d
      have hmod := Nat.mod_lt N hd
      nlinarith
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle)
      (fun n _ _ ↦ P.step_nonneg n j j)

/-- Exact finite-sum convolution identity for partial sums of `P^{(n)}_{ij}`:
`∑_{n < N} P^{(n)}_{ij} = P^{(0)}_{ij} + ∑_{m < N} L^{(m)}_{ij} ∑_{r < N - m} P^{(r)}_{jj}`
for `N ≥ 1`. -/
private theorem sum_step_eq_firstHit_conv (P : CountableChain ι) (i j : ι) (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, P.step n i j =
      P.step 0 i j +
        ∑ m ∈ Finset.range N, P.firstHit j m i * ∑ r ∈ Finset.range (N - m), P.step r j j := by
  induction N with
  | zero => omega
  | succ N ih =>
    cases N with
    | zero => simp [firstHit]
    | succ N =>
      rw [Finset.sum_range_succ, ih (Nat.succ_pos N), P.step_succ_eq_sum_firstHit N i j]
      conv_rhs => rw [Finset.sum_range_succ (n := N + 1)]
      have htop : P.firstHit j (N + 1) i * ∑ r ∈ Finset.range (N + 2 - (N + 1)), P.step r j j =
          P.firstHit j (N + 1) i * P.step 0 j j := by simp
      rw [show N + 1 + 1 = N + 2 by omega, htop]
      have hterm : ∀ m ∈ Finset.range (N + 1),
          P.firstHit j m i * ∑ r ∈ Finset.range (N + 2 - m), P.step r j j =
          P.firstHit j m i * (∑ r ∈ Finset.range (N + 1 - m), P.step r j j) +
            P.firstHit j m i * P.step (N + 1 - m) j j := by
        intro m hm
        have hlt : m ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
        rw [show N + 2 - m = (N + 1 - m) + 1 by omega, Finset.sum_range_succ, mul_add]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (f := fun m ↦ P.firstHit j m i * P.step (N + 1 - m) j j),
        Nat.sub_self]
      ring

/-- **Cesàro Ergodic Theorem (Kolmogorov 1936).**
For any irreducible recurrent countable Markov chain (of arbitrary period `d ≥ 1`, positive or null
recurrent) and any states `i, j`,
`(1 / N) * ∑_{n < N} P^{(n)}_{ij} → (μ_j)⁻¹` as `N → ∞`. -/
theorem tendsto_cesaro_of_irreducible_recurrent (P : CountableChain ι)
    (hirr : P.IsIrreducible) (hrec : ∃ i₀, P.IsRecurrent i₀) (i j : ι) :
    Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j)
      atTop (𝓝 (P.meanReturnTime j)⁻¹.toReal) := by
  obtain ⟨i₀, hi₀⟩ := hrec
  have hrec_j : P.IsRecurrent j := (P.isRecurrent_iff_of_communicates (hirr i₀ j)).mp hi₀
  have hhit1 : HasSum (fun m ↦ P.firstHit j m i) 1 := by
    rw [← P.tsum_firstHit_eq_one_of_communicates_recurrent (hirr i j) hrec_j]
    exact (P.summable_firstHit j i).hasSum
  have hdiag := P.tendsto_cesaro_self_of_isRecurrent hrec_j
  let g : ℕ → ℕ → ℝ := fun m N ↦ (1 / (N : ℝ)) * ∑ r ∈ Finset.range (N - m), P.step r j j
  have hg_bounds : ∀ m N, 0 ≤ g m N ∧ g m N ≤ 1 := by
    intro m N
    refine ⟨mul_nonneg (by positivity)
      (Finset.sum_nonneg fun r _ ↦ P.step_nonneg r j j), ?_⟩
    cases N with
    | zero => simp [g]
    | succ N =>
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      have hsum_le : ∑ r ∈ Finset.range (N + 1 - m), P.step r j j ≤ ((N + 1 : ℕ) : ℝ) := by
        calc ∑ r ∈ Finset.range (N + 1 - m), P.step r j j
            ≤ ∑ _r ∈ Finset.range (N + 1 - m), (1 : ℝ) :=
              Finset.sum_le_sum fun r _ ↦ P.step_le_one r j j
          _ = ((N + 1 - m : ℕ) : ℝ) := by simp
          _ ≤ ((N + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.sub_le _ _)
      dsimp [g]
      rw [one_div, inv_mul_le_iff₀ hN_pos, mul_one]
      exact hsum_le
  have hg_lim : ∀ m, Tendsto (fun N ↦ g m N) atTop (𝓝 (P.meanReturnTime j)⁻¹.toReal) := by
    intro m
    have hratio : Tendsto (fun N : ℕ ↦ ((N - m : ℕ) : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
      have h0 : Tendsto (fun N : ℕ ↦ (1 : ℝ) - (m : ℝ) / (N : ℝ)) atTop (𝓝 1) := by
        have hdiv : Tendsto (fun N : ℕ ↦ (m : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
          simpa [div_eq_mul_inv] using
            (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (m : ℝ)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      refine h0.congr' ?_
      filter_upwards [eventually_ge_atTop (max m 1)] with N hN
      have hmN : m ≤ N := le_trans (le_max_left m 1) hN
      have hN_pos : (0 : ℝ) < (N : ℝ) :=
        Nat.cast_pos.mpr (by have := le_trans (le_max_right m 1) hN; omega)
      rw [Nat.cast_sub hmN]
      field_simp [hN_pos.ne']
    have hprod := hratio.mul (hdiag.comp (tendsto_sub_const_atTop tendsto_id m))
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop (m + 1)] with N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hNm_pos : (0 : ℝ) < ((N - m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp [g]
    field_simp [hN_pos.ne', hNm_pos.ne']
  have hconv_lim := tendsto_sum_range_mul_of_hasSum (fun m ↦ P.firstHit_nonneg j m i) hhit1
    hg_bounds hg_lim
  rw [one_mul] at hconv_lim
  have hzero_lim : Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * P.step 0 i j) atTop (𝓝 0) := by
    simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (P.step 0 i j)
  have htot := hzero_lim.add hconv_lim
  rw [zero_add] at htot
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [P.sum_step_eq_firstHit_conv i j N hN, mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  dsimp [g]; ring

/-! ### Stationary probability distributions on countable state spaces -/

/-- A probability distribution `π : ι → ℝ` on a countable state space `ι` is **stationary** for
`P` if `π j ≥ 0` for all `j`, `HasSum π 1`, and `∑' i, π i * P.p i j = π j` for all `j`. -/
def IsStationary (P : CountableChain ι) (π : ι → ℝ) : Prop :=
  (∀ j, 0 ≤ π j) ∧ HasSum π 1 ∧ ∀ j, ∑' i, π i * P.p i j = π j

/-- Invariance of a countable stationary distribution under `n`-step transitions. -/
theorem isStationary_step {P : CountableChain ι} {π : ι → ℝ} (hπ : P.IsStationary π)
    (n : ℕ) (j : ι) : ∑' i, π i * P.step n i j = π j := by
  classical
  induction n generalizing j with
  | zero =>
    have hrew : (fun i ↦ π i * P.step 0 i j) = fun i ↦ if i = j then π j else 0 := by
      funext i
      rw [step_zero]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [hrew, tsum_ite_eq]
  | succ n ih =>
    have hrew : ∀ i, π i * P.step (n + 1) i j = ∑' k, π i * (P.step n i k * P.p k j) := by
      intro i
      rw [step_succ, tsum_mul_left]
    simp_rw [hrew]
    have hf : ∀ i k, 0 ≤ π i * (P.step n i k * P.p k j) :=
      fun i k ↦ mul_nonneg (hπ.1 i) (mul_nonneg (P.step_nonneg n i k) (P.nonneg k j))
    have hprod : Summable (Function.uncurry fun i k ↦ π i * (P.step n i k * P.p k j)) := by
      refine summable_prod_of_row_bound hf (fun i ↦ ?_) ?_
      · exact (Summable.of_nonneg_of_le
          (fun k ↦ mul_nonneg (P.step_nonneg n i k) (P.nonneg k j))
          (fun k ↦ mul_le_of_le_one_right (P.step_nonneg n i k) (P.p_le_one k j))
          (P.summable_step n i)).mul_left (π i)
      · refine Summable.of_nonneg_of_le (fun i ↦ tsum_nonneg fun k ↦ hf i k) (fun i ↦ ?_)
          hπ.2.1.summable
        rw [tsum_mul_left, ← step_succ]
        exact mul_le_of_le_one_right (hπ.1 i) (P.step_le_one (n + 1) i j)
    rw [← tsum_swap_of_nonneg hf hprod]
    have hinner : ∀ k, ∑' i, π i * (P.step n i k * P.p k j) = π k * P.p k j := by
      intro k
      have h1 : (fun i ↦ π i * (P.step n i k * P.p k j)) =
          fun i ↦ (π i * P.step n i k) * P.p k j := by funext i; ring
      rw [h1, tsum_mul_right, ih k]
    simp_rw [hinner]
    exact hπ.2.2 j

/-- Helper: discrete dominated convergence on a countable index type `ι`. -/
private theorem tendsto_tsum_mul_of_hasSum {w : ι → ℝ} {s L : ℝ}
    (hw_nn : ∀ i, 0 ≤ w i) (hw_sum : HasSum w s)
    {g : ι → ℕ → ℝ} (hg : ∀ i N, 0 ≤ g i N ∧ g i N ≤ 1)
    (hg_lim : ∀ i, Tendsto (fun N ↦ g i N) atTop (𝓝 L)) :
    Tendsto (fun N ↦ ∑' i, w i * g i N) atTop (𝓝 (s * L)) := by
  classical
  by_cases hne : Nonempty ι
  swap
  · have : IsEmpty ι := not_nonempty_iff.mp hne
    have hs0 : s = 0 := by rw [← hw_sum.tsum_eq]; exact tsum_empty
    simp [hs0, tsum_empty]
  obtain ⟨i₀⟩ := hne
  have hs_nn : 0 ≤ s := by rw [← hw_sum.tsum_eq]; exact tsum_nonneg hw_nn
  have hL_bounds : 0 ≤ L ∧ L ≤ 1 :=
    ⟨ge_of_tendsto (hg_lim i₀) (Eventually.of_forall fun N ↦ (hg i₀ N).1),
     le_of_tendsto (hg_lim i₀) (Eventually.of_forall fun N ↦ (hg i₀ N).2)⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨F, hF⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hw_sum) (ε / 4) (by linarith))
  have hF_le : ∑ i ∈ F, w i ≤ s := by
    rw [← hw_sum.tsum_eq]
    exact hw_sum.summable.sum_le_tsum F (fun i _ ↦ hw_nn i)
  have hF_tail : s - ∑ i ∈ F, w i < ε / 4 := by
    have h := hF F le_rfl
    rw [Real.dist_eq, abs_sub_comm] at h
    exact (le_abs_self _).trans_lt h
  have hfin : ∀ᶠ N in atTop, ∀ i ∈ F, |g i N - L| < ε / (2 * (s + 1)) := by
    rw [Filter.eventually_all_finset]
    intro i _
    filter_upwards [(Metric.tendsto_nhds.mp (hg_lim i)) (ε / (2 * (s + 1))) (by positivity)] with
      N hN
    simpa [Real.dist_eq] using hN
  filter_upwards [hfin] with N hN_fin
  rw [Real.dist_eq]
  have hsumm_wg : Summable (fun i ↦ w i * g i N) :=
    Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hw_nn i) (hg i N).1)
      (fun i ↦ mul_le_of_le_one_right (hw_nn i) (hg i N).2) hw_sum.summable
  have hsplit_wg : ∑' i, w i * g i N =
      (∑ i ∈ F, w i * g i N) + ∑' i, (if i ∈ F then 0 else w i * g i N) := by
    have h1 : Summable (fun i ↦ if i ∈ F then w i * g i N else 0) :=
      summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
    have h2 : Summable (fun i ↦ if i ∈ F then 0 else w i * g i N) :=
      Summable.of_nonneg_of_le
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (hw_nn i) (hg i N).1])
        (fun i ↦ by split_ifs <;> [exact mul_nonneg (hw_nn i) (hg i N).1; exact le_rfl]) hsumm_wg
    have heq : (fun i ↦ w i * g i N) =
        fun i ↦ (if i ∈ F then w i * g i N else 0) + (if i ∈ F then 0 else w i * g i N) := by
      funext i; split_ifs <;> ring
    rw [heq, h1.tsum_add h2]
    congr 1
    rw [tsum_eq_sum (s := F) (fun i hi ↦ by simp [hi])]
    exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
  have hsplit_w : s - ∑ i ∈ F, w i = ∑' i, (if i ∈ F then 0 else w i) := by
    have h1 : Summable (fun i ↦ if i ∈ F then w i else 0) :=
      summable_of_ne_finset_zero (s := F) fun i hi ↦ by simp [hi]
    have h2 : Summable (fun i ↦ if i ∈ F then 0 else w i) :=
      Summable.of_nonneg_of_le
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact hw_nn i])
        (fun i ↦ by split_ifs <;> [exact hw_nn i; exact le_rfl]) hw_sum.summable
    have heq : w = fun i ↦ (if i ∈ F then w i else 0) + (if i ∈ F then 0 else w i) := by
      funext i; split_ifs <;> ring
    have htot : s = (∑ i ∈ F, w i) + ∑' i, (if i ∈ F then 0 else w i) := by
      rw [← hw_sum.tsum_eq]
      conv_lhs => rw [heq]
      rw [h1.tsum_add h2]
      congr 1
      rw [tsum_eq_sum (s := F) (fun i hi ↦ by simp [hi])]
      exact Finset.sum_congr rfl fun i hi ↦ by simp [hi]
    linarith
  have hdecomp : (∑' i, w i * g i N) - s * L =
      (∑ i ∈ F, w i * (g i N - L)) +
      (∑' i, (if i ∈ F then 0 else w i * g i N)) -
      (s - ∑ i ∈ F, w i) * L := by
    rw [hsplit_wg]
    have h1 : ∑ i ∈ F, w i * (g i N - L) =
        (∑ i ∈ F, w i * g i N) - (∑ i ∈ F, w i) * L := by
      simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    linarith
  rw [hdecomp]
  have hterm1 : |∑ i ∈ F, w i * (g i N - L)| < ε / 2 := by
    calc |∑ i ∈ F, w i * (g i N - L)|
        ≤ ∑ i ∈ F, |w i * (g i N - L)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i ∈ F, w i * |g i N - L| :=
          Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hw_nn i)]
      _ ≤ ∑ i ∈ F, w i * (ε / (2 * (s + 1))) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left (hN_fin i hi).le (hw_nn i)
      _ = (∑ i ∈ F, w i) * (ε / (2 * (s + 1))) := (Finset.sum_mul _ _ _).symm
      _ ≤ s * (ε / (2 * (s + 1))) := mul_le_mul_of_nonneg_right hF_le (by positivity)
      _ < ε / 2 := by
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
          nlinarith
  have htail_nn : 0 ≤ ∑' i, (if i ∈ F then 0 else w i * g i N) :=
    tsum_nonneg fun i ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (hw_nn i) (hg i N).1]
  have hterm2 : |∑' i, (if i ∈ F then 0 else w i * g i N)| < ε / 4 := by
    rw [abs_of_nonneg htail_nn]
    have h2 : Summable (fun i ↦ if i ∈ F then 0 else w i * g i N) :=
      Summable.of_nonneg_of_le
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact mul_nonneg (hw_nn i) (hg i N).1])
        (fun i ↦ by split_ifs <;> [exact mul_nonneg (hw_nn i) (hg i N).1; exact le_rfl]) hsumm_wg
    have h2w : Summable (fun i ↦ if i ∈ F then 0 else w i) :=
      Summable.of_nonneg_of_le
        (fun i ↦ by split_ifs <;> [exact le_rfl; exact hw_nn i])
        (fun i ↦ by split_ifs <;> [exact hw_nn i; exact le_rfl]) hw_sum.summable
    calc ∑' i, (if i ∈ F then 0 else w i * g i N)
        ≤ ∑' i, (if i ∈ F then 0 else w i) :=
          h2.tsum_le_tsum (fun i ↦ by
            split_ifs
            · exact le_rfl
            · exact mul_le_of_le_one_right (hw_nn i) (hg i N).2) h2w
      _ = s - ∑ i ∈ F, w i := hsplit_w.symm
      _ < ε / 4 := hF_tail
  have hterm3 : |(s - ∑ i ∈ F, w i) * L| < ε / 4 := by
    rw [abs_of_nonneg (mul_nonneg (by linarith) hL_bounds.1)]
    nlinarith [hL_bounds.2]
  have htri1 := abs_sub ((∑ i ∈ F, w i * (g i N - L)) +
      ∑' i, (if i ∈ F then 0 else w i * g i N)) ((s - ∑ i ∈ F, w i) * L)
  have htri2 := abs_add_le (∑ i ∈ F, w i * (g i N - L))
      (∑' i, (if i ∈ F then 0 else w i * g i N))
  linarith

/-- If an irreducible countable chain admits a stationary distribution `π`, then every state is
positive recurrent and `π j = (μ_j)⁻¹` for every `j`. -/
theorem isStationary_eq_invMeanReturnTime (P : CountableChain ι) (hirr : P.IsIrreducible)
    {π : ι → ℝ} (hπ : P.IsStationary π) :
    (∀ j, P.IsPositiveRecurrent j) ∧ ∀ j, π j = (P.meanReturnTime j)⁻¹.toReal := by
  have hces_eq : ∀ (j : ι) (N : ℕ), 1 ≤ N →
      ∑' i, π i * ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j) = π j := by
    intro j N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrew : (fun i ↦ π i * ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j)) =
        fun i ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, π i * P.step n i j := by
      funext i; rw [← mul_assoc, mul_comm (π i), mul_assoc, Finset.mul_sum]
    rw [hrew, tsum_mul_left]
    have hsumm : ∀ n ∈ Finset.range N, Summable (fun i ↦ π i * P.step n i j) := fun n _ ↦
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hπ.1 i) (P.step_nonneg n i j))
        (fun i ↦ mul_le_of_le_one_right (hπ.1 i) (P.step_le_one n i j)) hπ.2.1.summable
    rw [Summable.tsum_finsetSum hsumm]
    simp_rw [isStationary_step hπ]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp [hN_pos.ne']
  have hces_bounds : ∀ (j i : ι) (N : ℕ), 0 ≤ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j ∧
      (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j ≤ 1 := by
    intro j i N
    refine ⟨mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ P.step_nonneg n i j), ?_⟩
    cases N with
    | zero => simp
    | succ N =>
      have hN_pos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos N)
      rw [one_div, inv_mul_le_iff₀ hN_pos, mul_one]
      calc ∑ n ∈ Finset.range (N + 1), P.step n i j
          ≤ ∑ _n ∈ Finset.range (N + 1), (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ P.step_le_one n i j
        _ = ((N + 1 : ℕ) : ℝ) := by simp
  have hex_pos : ∃ j₀ : ι, 0 < π j₀ := by
    by_contra h
    push Not at h
    have h0 : ∀ j, π j = 0 := fun j ↦ le_antisymm (h j) (hπ.1 j)
    have h1 := hπ.2.1.tsum_eq
    simp [h0] at h1
  obtain ⟨j₀, hj₀⟩ := hex_pos
  have hrec_j₀ : P.IsRecurrent j₀ := by
    by_contra htr
    have htr' : P.IsTransient j₀ := not_not.mp htr
    have hlim0 : Tendsto (fun N : ℕ ↦ ∑' i, π i *
        ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j₀)) atTop (𝓝 (1 * 0)) :=
      tendsto_tsum_mul_of_hasSum hπ.1 hπ.2.1 (hces_bounds j₀)
        (fun i ↦ tendsto_cesaro_of_tendsto (P.tendsto_zero_of_isTransient htr' i))
    rw [mul_zero] at hlim0
    have hconst : Tendsto (fun N : ℕ ↦ ∑' i, π i *
        ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j₀)) atTop (𝓝 (π j₀)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (hces_eq j₀ N hN).symm)
    have h0 := tendsto_nhds_unique hconst hlim0
    linarith
  have hformula : ∀ j, π j = (P.meanReturnTime j)⁻¹.toReal := by
    intro j
    have hlim : Tendsto (fun N : ℕ ↦ ∑' i, π i *
        ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j)) atTop
        (𝓝 (1 * (P.meanReturnTime j)⁻¹.toReal)) :=
      tendsto_tsum_mul_of_hasSum hπ.1 hπ.2.1 (hces_bounds j)
        (fun i ↦ P.tendsto_cesaro_of_irreducible_recurrent hirr ⟨j₀, hrec_j₀⟩ i j)
    rw [one_mul] at hlim
    have hconst : Tendsto (fun N : ℕ ↦ ∑' i, π i *
        ((1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i j)) atTop (𝓝 (π j)) :=
      tendsto_const_nhds.congr' ((eventually_ge_atTop 1).mono fun N hN ↦ (hces_eq j N hN).symm)
    exact tendsto_nhds_unique hconst hlim
  have hpos_j₀ : P.IsPositiveRecurrent j₀ := by
    refine ⟨hrec_j₀, fun htop ↦ ?_⟩
    have h0 := hformula j₀
    rw [htop, ENNReal.inv_top, ENNReal.toReal_zero] at h0
    linarith
  exact ⟨fun j ↦ (P.isPositiveRecurrent_iff_of_communicates (hirr j₀ j)).mp hpos_j₀, hformula⟩

/-- For an irreducible positive-recurrent countable chain, `π j = (μ_j)⁻¹` is a stationary
probability distribution. -/
theorem isStationary_invMeanReturnTime_of_positiveRecurrent (P : CountableChain ι)
    (hirr : P.IsIrreducible) (hpos : ∃ i₀ : ι, P.IsPositiveRecurrent i₀) :
    P.IsStationary (fun j ↦ (P.meanReturnTime j)⁻¹.toReal) := by
  obtain ⟨i₀, hi₀⟩ := hpos
  let π : ι → ℝ := fun j ↦ (P.meanReturnTime j)⁻¹.toReal
  let c : ℕ → ι → ℝ := fun N j ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i₀ j
  have hc_nn : ∀ N j, 0 ≤ c N j := fun N j ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ P.step_nonneg n i₀ j)
  have hc_hasSum : ∀ N, 1 ≤ N → HasSum (c N) 1 := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsum_fin : HasSum (fun j ↦ ∑ n ∈ Finset.range N, P.step n i₀ j) (N : ℝ) := by
      have h := hasSum_sum (s := Finset.range N) (f := fun n j ↦ P.step n i₀ j)
        (a := fun _ ↦ (1 : ℝ)) (fun n _ ↦ P.hasSum_step_one n i₀)
      simpa using h
    have hmul := hsum_fin.mul_left (1 / (N : ℝ))
    have h1 : (1 / (N : ℝ)) * (N : ℝ) = 1 := one_div_mul_cancel hN_pos.ne'
    rwa [h1] at hmul
  have hc_lim : ∀ j, Tendsto (fun N ↦ c N j) atTop (𝓝 (π j)) :=
    fun j ↦ P.tendsto_cesaro_of_irreducible_recurrent hirr ⟨i₀, hi₀.1⟩ i₀ j
  have hπ_nn : ∀ j, 0 ≤ π j := fun j ↦ ENNReal.toReal_nonneg
  have hπ_sum_le : ∀ F : Finset ι, ∑ j ∈ F, π j ≤ 1 := by
    intro F
    have ht : Tendsto (fun N ↦ ∑ j ∈ F, c N j) atTop (𝓝 (∑ j ∈ F, π j)) :=
      tendsto_finsetSum F fun j _ ↦ hc_lim j
    refine le_of_tendsto ht ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hhs := hc_hasSum N hN
    calc ∑ j ∈ F, c N j ≤ ∑' j, c N j := hhs.summable.sum_le_tsum F (fun j _ ↦ hc_nn N j)
      _ = 1 := hhs.tsum_eq
  have hπ_summ : Summable π := summable_of_sum_le hπ_nn hπ_sum_le
  have hsubinv : ∀ j, ∑' i, π i * P.p i j ≤ π j := by
    intro j
    have hsumm_p : Summable (fun i ↦ π i * P.p i j) :=
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hπ_nn i) (P.nonneg i j))
        (fun i ↦ mul_le_of_le_one_right (hπ_nn i) (P.p_le_one i j)) hπ_summ
    refine hsumm_p.tsum_le_of_sum_le fun F ↦ ?_
    have ht_lhs : Tendsto (fun N ↦ ∑ i ∈ F, c N i * P.p i j) atTop (𝓝 (∑ i ∈ F, π i * P.p i j)) :=
      tendsto_finsetSum F fun i _ ↦ (hc_lim i).mul_const (P.p i j)
    have hstep_c : ∀ N, 1 ≤ N → ∑' i, c N i * P.p i j =
        c N j + (P.step N i₀ j - P.step 0 i₀ j) / (N : ℝ) := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hrew : (fun i ↦ c N i * P.p i j) =
          fun i ↦ (1 / (N : ℝ)) * ∑ n ∈ Finset.range N, P.step n i₀ i * P.p i j := by
        funext i; dsimp [c]; rw [mul_assoc, Finset.sum_mul]
      rw [hrew, tsum_mul_left]
      have hsumm_n : ∀ n ∈ Finset.range N, Summable (fun i ↦ P.step n i₀ i * P.p i j) :=
        fun n _ ↦ by simpa [step_one] using P.summable_step_mul_step n 1 i₀ j
      rw [Summable.tsum_finsetSum hsumm_n]
      simp_rw [← step_succ]
      have htele : ∑ n ∈ Finset.range N, P.step (n + 1) i₀ j =
          (∑ n ∈ Finset.range N, P.step n i₀ j) + P.step N i₀ j - P.step 0 i₀ j := by
        have h1 := Finset.sum_range_succ (fun n ↦ P.step n i₀ j) N
        have h2 := Finset.sum_range_succ' (fun n ↦ P.step n i₀ j) N
        linarith
      rw [htele]
      dsimp [c]
      field_simp [hN_pos.ne']
      ring
    have ht_rhs : Tendsto (fun N ↦ c N j + (P.step N i₀ j - P.step 0 i₀ j) / (N : ℝ))
        atTop (𝓝 (π j)) := by
      have hdiff0 : Tendsto (fun N : ℕ ↦ (P.step N i₀ j - P.step 0 i₀ j) / (N : ℝ))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / ε)
        refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN ↦ ?_⟩
        have hN_pos : (0 : ℝ) < (N : ℝ) :=
          Nat.cast_pos.mpr (by have := le_trans (le_max_right N₀ 1) hN; omega)
        have hN_gt : 1 / ε < (N : ℝ) :=
          lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left N₀ 1) hN))
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hN_pos]
        have habs : |P.step N i₀ j - P.step 0 i₀ j| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [P.step_nonneg N i₀ j, P.step_le_one N i₀ j,
            P.step_nonneg 0 i₀ j, P.step_le_one 0 i₀ j]
        calc |P.step N i₀ j - P.step 0 i₀ j| / (N : ℝ)
            ≤ 1 / (N : ℝ) := by gcongr
          _ < ε := by
              rw [div_lt_iff₀ hN_pos]
              rw [div_lt_iff₀ hε] at hN_gt
              linarith
      simpa using (hc_lim j).add hdiff0
    refine le_of_tendsto_of_tendsto ht_lhs ht_rhs ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [← hstep_c N hN]
    have hsumm_c : Summable (fun i ↦ c N i * P.p i j) :=
      Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (hc_nn N i) (P.nonneg i j))
        (fun i ↦ mul_le_of_le_one_right (hc_nn N i) (P.p_le_one i j)) (hc_hasSum N hN).summable
    exact hsumm_c.sum_le_tsum F (fun i _ ↦ mul_nonneg (hc_nn N i) (P.nonneg i j))
  have hinv : ∀ j, ∑' i, π i * P.p i j = π j := by
    have hf : ∀ i j, 0 ≤ π i * P.p i j := fun i j ↦ mul_nonneg (hπ_nn i) (P.nonneg i j)
    have hprod : Summable (Function.uncurry fun i j ↦ π i * P.p i j) := by
      refine summable_prod_of_row_bound hf (fun i ↦ (P.summable_p i).mul_left (π i)) ?_
      have : (fun i ↦ ∑' j, π i * P.p i j) = π := by
        funext i; rw [tsum_mul_left, P.tsum_p i, mul_one]
      rw [this]
      exact hπ_summ
    have hswap : Summable (fun p : ι × ι ↦ π p.2 * P.p p.2 p.1) :=
      (Equiv.summable_iff (Equiv.prodComm ι ι)).mpr hprod
    have hsumm_outer : Summable (fun j ↦ ∑' i, π i * P.p i j) :=
      ((summable_prod_of_nonneg (f := fun p : ι × ι ↦ π p.2 * P.p p.2 p.1)
        (fun p ↦ hf p.2 p.1)).mp hswap).2
    have hsum_eq : ∑' j, (∑' i, π i * P.p i j) = ∑' j, π j := by
      rw [tsum_swap_of_nonneg hf hprod]
      simp_rw [tsum_mul_left, P.tsum_p, mul_one]
    have hdiff_summ : Summable (fun j ↦ π j - ∑' i, π i * P.p i j) :=
      hπ_summ.sub hsumm_outer
    have hdiff_nn : ∀ j, 0 ≤ π j - ∑' i, π i * P.p i j := fun j ↦ sub_nonneg.mpr (hsubinv j)
    have hdiff_sum : ∑' j, (π j - ∑' i, π i * P.p i j) = 0 := by
      rw [hπ_summ.tsum_sub hsumm_outer, hsum_eq, sub_self]
    intro j
    have hle := hdiff_summ.le_tsum j (fun k _ ↦ hdiff_nn k)
    rw [hdiff_sum] at hle
    linarith [hsubinv j]
  set S := ∑' j, π j
  have hπi₀_pos : 0 < π i₀ := P.inv_meanReturnTime_pos_of_isPositiveRecurrent hi₀
  have hS_pos : 0 < S := lt_of_lt_of_le hπi₀_pos (hπ_summ.le_tsum i₀ (fun j _ ↦ hπ_nn j))
  let π' : ι → ℝ := fun j ↦ π j / S
  have hπ'_stat : P.IsStationary π' := by
    refine ⟨fun j ↦ div_nonneg (hπ_nn j) hS_pos.le, ?_, fun j ↦ ?_⟩
    · have h := hπ_summ.hasSum.div_const S
      rwa [div_self hS_pos.ne'] at h
    · have hrew : (fun i ↦ π' i * P.p i j) = fun i ↦ (π i * P.p i j) / S := by
        funext i; dsimp [π']; ring
      rw [hrew, tsum_div_const, hinv j]
  have huniq := (P.isStationary_eq_invMeanReturnTime hirr hπ'_stat).2 i₀
  have hS_eq : S = 1 := by
    dsimp [π'] at huniq
    change π i₀ / S = π i₀ at huniq
    have : π i₀ = π i₀ * S := (div_eq_iff hS_pos.ne').mp huniq
    nlinarith
  refine ⟨hπ_nn, ?_, hinv⟩
  rw [← hS_eq]
  exact hπ_summ.hasSum

/-- **Existence of a Stationary Distribution iff Positive Recurrent (Kolmogorov 1936).**
An irreducible countable Markov chain has a stationary probability distribution if and only if
it is positive recurrent. -/
theorem exists_stationary_iff_positiveRecurrent (P : CountableChain ι)
    (hirr : P.IsIrreducible) :
    (∃ π : ι → ℝ, P.IsStationary π) ↔ (∃ i₀ : ι, P.IsPositiveRecurrent i₀) := by
  constructor
  · rintro ⟨π, hπ⟩
    have hex : ∃ i₀ : ι, 0 < π i₀ := by
      by_contra h
      push Not at h
      have h0 : ∀ j, π j = 0 := fun j ↦ le_antisymm (h j) (hπ.1 j)
      have h1 := hπ.2.1.tsum_eq
      simp [h0] at h1
    obtain ⟨i₀, _⟩ := hex
    exact ⟨i₀, (P.isStationary_eq_invMeanReturnTime hirr hπ).1 i₀⟩
  · intro hpos
    exact ⟨fun j ↦ (P.meanReturnTime j)⁻¹.toReal,
      P.isStationary_invMeanReturnTime_of_positiveRecurrent hirr hpos⟩

/-- **Existence and Uniqueness of the Stationary Distribution (Kolmogorov 1936).**
Every irreducible positive-recurrent countable Markov chain has a unique stationary probability
distribution `π`, which is strictly positive everywhere and given explicitly by
`π j = (P.meanReturnTime j)⁻¹.toReal`. -/
theorem exists_unique_stationary_of_positiveRecurrent (P : CountableChain ι)
    (hirr : P.IsIrreducible) (hpos : ∃ i₀ : ι, P.IsPositiveRecurrent i₀) :
    let π : ι → ℝ := fun j ↦ (P.meanReturnTime j)⁻¹.toReal
    P.IsStationary π ∧ (∀ j, 0 < π j) ∧ ∀ π', P.IsStationary π' → π' = π := by
  obtain ⟨i₀, hi₀⟩ := hpos
  refine ⟨P.isStationary_invMeanReturnTime_of_positiveRecurrent hirr ⟨i₀, hi₀⟩,
    fun j ↦ P.inv_meanReturnTime_pos_of_isPositiveRecurrent
      ((P.isPositiveRecurrent_iff_of_communicates (hirr i₀ j)).mp hi₀),
    fun π' hπ' ↦ funext (P.isStationary_eq_invMeanReturnTime hirr hπ').2⟩

end CountableChain

end SovietLean.Kolmogorov1936
