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

All declarations above are inside `SovietLean.Kolmogorov1936.CountableChain`.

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

## What is not formalized

The infinite-state positive-recurrent ergodic theorem (mean return times
$\mu_j = \sum_{n=1}^\infty n L^{(n)}_{jj}$ and the limit $P^{(n)}_{ij} \to 1 / \mu_j$ for
irreducible aperiodic recurrent countable chains, or its Cesàro / periodic versions) is left open
for future work.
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

end SovietLean.Kolmogorov1936
