module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

/-!
# Zolotarev (1872), *Nouvelle démonstration de la loi de réciprocité de Legendre*

Entry: `entries/number-theory/1872-zolotarev-quadratic-reciprocity/`.

E. I. Zolotarev's 9-page paper in *Nouvelles Annales de Mathématiques*, 2e série, tome 11 (1872),
pp. 354–362, gives a purely combinatorial proof of Legendre's law of quadratic reciprocity using
the parity (sign) of permutations.

## Structure of the paper

1. **Théorème I (pp. 354–355 — Zolotarev's Lemma).** For an odd prime $p$ and an integer $k$
   not divisible by $p$, the sign (*caractère*) of the multiplication permutation
   $x \mapsto kx \pmod p$ on $\{1, 2, \ldots, p - 1\}$ equals the Legendre symbol
   $\left(\frac{k}{p}\right)$. Zolotarev proves this by taking a primitive root $a$ modulo $p$,
   writing $k \equiv a^f \pmod p$, and noting that multiplication by $a$ is a single cycle of
   length $p - 1$, equivalent to $p - 2$ (an odd number of) transpositions, so multiplication by
   $a^f$ has sign $(-1)^{(p-2)f} = (-1)^f = \left(\frac{k}{p}\right)$.
2. **Supplementary laws (mentioned on p. 356).** Zolotarev remarks that the quadratic characters
   of $-1$ and $2$ follow immediately from Théorème I; we formalize both directly via exact
   inversion counts for multiplication by $-1$ and $2$ modulo any odd $n$.
3. **Théorème II (pp. 356–357).** For odd $p, q$, adding a multiple $\lambda_r p$ to all elements
   congruent to $r \pmod p$ in $\{1, \ldots, pq - 1\}$ (reduced modulo $pq$) is an even
   permutation, because each congruence class undergoes a cyclic shift of odd length $q$
   (equivalent to $q - 1$ transpositions).
4. **Théorème III (pp. 357–358).** Rearranging $\{1, \ldots, pq - 1\}$ by residue class modulo $q$
   — i.e. sequence (8), $q, 2q, \ldots, (p-1)q, 1, 1+q, \ldots, 1+(p-1)q, 2, 2+q, \ldots$ —
   takes exactly $\frac{q(q-1)}{2}\frac{p(p-1)}{2}$ adjacent transpositions (inversions), hence
   has sign $(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$.
5. **Law of Quadratic Reciprocity (pp. 358–362).** Zolotarev evaluates the sign of the mixed
   sequence (9) — $q, 2q, \ldots, (p-1)q, p, p+q, \ldots, p+(p-1)q, 2p, \ldots$ (reduced modulo
   $pq$) — in two ways:
   - First (pp. 358–360): permuting each block of length $p - 1$ according to multiplication by $q$
     mod $p$ takes $\sigma q$ transpositions and lands in a sequence of type (7), which is even by
     Théorème II, giving sign $\left(\frac{q}{p}\right)$.
   - Second (pp. 360–362): cyclic shifts of length $p$ within each block congruent to $jp \pmod q$
     (even since $p$ is odd) reduce (9) to (11), and applying the permutation of multiplication by
     $p$ mod $q$ across $p$ rows takes $\delta p$ transpositions to reach (8), giving sign
     $\left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$.
   Equating the two evaluations yields $\left(\frac{q}{p}\right) =
   \left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$.

## Formalization notes

All proofs in this file are self-contained via Zolotarev's permutation-sign method and do **not**
invoke Mathlib's `legendreSym.quadratic_reciprocity`, `jacobiSym.quadratic_reciprocity`, or
Mathlib's supplementary laws for `-1` and `2`. Mathlib's `legendreSym` and `jacobiSym` are used
only for their definitions and basic definitional properties (`legendreSym.eq_one_iff`,
`legendreSym.eq_neg_one_iff`, `jacobiSym.one_right`, `jacobiSym.mul_right'`,
`jacobiSym.legendreSym.to_jacobiSym`).

Adjoining `0` at the beginning of Zolotarev's sequences on $\{1, \ldots, N - 1\}$ leaves every
permutation sign unchanged (since $0$ is fixed and participates in zero inversions), allowing us
to work cleanly with `Equiv.Perm (ZMod n)` and `Fin p × Fin q`. We also prove that restricting
`mulPerm p a ha` to `{x : ZMod p // x ≠ 0}` preserves its sign (`sign_mulPerm_nonzero`), matching
Zolotarev's original sequences `(1)` and `(3)` literally.

Finally, we include the composite-modulus extension (Frobenius / Lerch): multiplicativity of
`sign (mulPerm n a)` in the odd modulus `n` (via both the Chinese Remainder Theorem for coprime
moduli and Theorem II for arbitrary odd moduli), yielding Zolotarev's identity for the Jacobi
symbol and Jacobi reciprocity.
-/

@[expose] public section

open Equiv Equiv.Perm Finset

namespace SovietLean.Zolotarev1872

/-! ### 0. Elementary helpers for `ZMod.finEquiv` and ordered pairs -/

private theorem zMod_finEquiv_eq_natCast (n : ℕ) [NeZero n] (x : Fin n) :
    (ZMod.finEquiv n x : ZMod n) = (x.val : ZMod n) := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ m =>
    exact (ZMod.natCast_zmod_val (ZMod.finEquiv (m + 1) x)).symm

private theorem zMod_finEquiv_symm_val (n : ℕ) [NeZero n] (z : ZMod n) :
    ((ZMod.finEquiv n).symm z).val = z.val := by
  cases n with
  | zero => exact absurd rfl (NeZero.ne 0)
  | succ _ => rfl

private theorem card_lt_pairs (m : ℕ) :
    (Finset.univ.filter fun p : Fin m × Fin m => p.1 < p.2).card = m.choose 2 := by
  induction m with
  | zero => simp
  | succ k ih =>
    let S := Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2
    let S_old := S.filter fun p => p.2.val < k
    let S_last := S.filter fun p => ¬ (p.2.val < k)
    have hsplit : S.card = S_old.card + S_last.card :=
      (Finset.card_filter_add_card_filter_not (s := S) (fun p => p.2.val < k)).symm
    have hcard_old : S_old.card = k.choose 2 := by
      rw [← ih]
      refine Finset.card_bij
        (fun p hp =>
          have hp' : p.1 < p.2 ∧ p.2.val < k := by
            simpa only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and] using hp
          (⟨p.1.val, lt_trans hp'.1 hp'.2⟩, ⟨p.2.val, hp'.2⟩))
        ?_ ?_ ?_
      · intro p hp
        have hp' : p.1 < p.2 ∧ p.2.val < k := by
          simpa only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and] using hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact hp'.1
      · intro p₁ _ p₂ _ h
        rcases p₁ with ⟨i₁, j₁⟩
        rcases p₂ with ⟨i₂, j₂⟩
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨(⟨q.1.val, by omega⟩, ⟨q.2.val, by omega⟩), ?_, ?_⟩
        · simp only [S_old, S, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hq, q.2.isLt⟩
        · ext <;> rfl
    have hcard_last : S_last.card = k := by
      calc
        S_last.card = (Finset.univ : Finset (Fin k)).card := by
          refine Finset.card_bij
            (fun p hp =>
              have hp' : p.1 < p.2 ∧ ¬ (p.2.val < k) := by
                simpa only [S_last, S, Finset.mem_filter, Finset.mem_univ, true_and] using hp
              ⟨p.1.val, by have : p.1.val < p.2.val := hp'.1; have := p.2.isLt; omega⟩)
            ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [S_last, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            simp only [Fin.mk.injEq] at h
            have h21 : p₁.2.val = k := by have := p₁.2.isLt; omega
            have h22 : p₂.2.val = k := by have := p₂.2.isLt; omega
            exact Prod.ext (Fin.ext h) (Fin.ext (h21.trans h22.symm))
          · intro i _
            refine ⟨(⟨i.val, by omega⟩, ⟨k, by omega⟩), ?_, by ext; rfl⟩
            simp only [S_last, S, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨i.isLt, by omega⟩
        _ = k := by simp
    rw [show (Finset.univ.filter fun p : Fin (k + 1) × Fin (k + 1) => p.1 < p.2) = S from rfl,
      hsplit, hcard_old, hcard_last, Nat.choose_succ_succ, Nat.choose_one_right, add_comm]

private theorem neg_one_pow_eq_of_mod_two {m k : ℕ} (h : m % 2 = k % 2) :
    (-1 : ℤˣ) ^ m = (-1 : ℤˣ) ^ k := by
  rw [← Nat.div_add_mod m 2, ← Nat.div_add_mod k 2, pow_add, pow_add, pow_mul, pow_mul]
  simp [h]

/-! ### 1. Multiplication permutations and the sign homomorphism -/

/-- Multiplication by a unit `a` modulo `n` as a permutation of `ZMod n`. -/
noncomputable def mulPerm (n : ℕ) (a : ℤ) (ha : IsUnit (a : ZMod n)) : Equiv.Perm (ZMod n) where
  toFun x := (a : ZMod n) * x
  invFun x := ((ha.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * x
  left_inv x := by
    change ((ha.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * (((ha.unit : (ZMod n)ˣ) : ZMod n) * x) = x
    rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  right_inv x := by
    change ((ha.unit : (ZMod n)ˣ) : ZMod n) * (((ha.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * x) = x
    rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]

@[simp]
theorem mulPerm_apply (n : ℕ) (a : ℤ) (ha : IsUnit (a : ZMod n)) (x : ZMod n) :
    mulPerm n a ha x = (a : ZMod n) * x := rfl

theorem mulPerm_one (n : ℕ) (h1 : IsUnit ((1 : ℤ) : ZMod n)) :
    mulPerm n 1 h1 = 1 := by
  ext x
  simp

theorem mulPerm_mul (n : ℕ) (a b : ℤ) (ha : IsUnit (a : ZMod n)) (hb : IsUnit (b : ZMod n))
    (hab : IsUnit ((a * b : ℤ) : ZMod n)) :
    mulPerm n (a * b) hab = mulPerm n a ha * mulPerm n b hb := by
  ext x
  simp [mul_assoc]

/-- Zolotarev's sign homomorphism: `sign (μ_{ab, n}) = sign (μ_{a, n}) * sign (μ_{b, n})`. -/
theorem sign_mulPerm_mul (n : ℕ) [NeZero n] (a b : ℤ)
    (ha : IsUnit (a : ZMod n)) (hb : IsUnit (b : ZMod n))
    (hab : IsUnit ((a * b : ℤ) : ZMod n)) :
    (mulPerm n (a * b) hab).sign = (mulPerm n a ha).sign * (mulPerm n b hb).sign := by
  rw [mulPerm_mul n a b ha hb hab, Equiv.Perm.sign_mul]

theorem mulPerm_pow (n : ℕ) (a : ℤ) (k : ℕ)
    (ha : IsUnit (a : ZMod n)) (hak : IsUnit ((a ^ k : ℤ) : ZMod n)) :
    mulPerm n (a ^ k) hak = (mulPerm n a ha) ^ k := by
  induction k with
  | zero =>
    ext x
    simp [mulPerm_apply]
  | succ k ih =>
    have hpow : IsUnit ((a ^ k : ℤ) : ZMod n) := by
      push_cast
      exact ha.pow k
    ext x
    conv_rhs => rw [pow_succ']
    rw [Equiv.Perm.mul_apply, ← ih hpow]
    simp only [mulPerm_apply, Int.cast_pow, pow_succ', Int.cast_mul, mul_assoc]

/-- Multiplication by a unit `a` restricted to the nonzero residues `{x : ZMod n // x ≠ 0}`,
matching Zolotarev's sequences `(1)` and `(3)` literally. -/
noncomputable def mulPermNonzero (n : ℕ) (a : ℤ) (ha : IsUnit (a : ZMod n)) :
    Equiv.Perm {x : ZMod n // x ≠ 0} :=
  (mulPerm n a ha).subtypePerm fun x => by
    simp only [mulPerm_apply, ne_eq]
    exact ⟨fun h hx => h (by rw [hx, mul_zero]), fun h hx => h (by
      have h' := congrArg (fun y => ((ha.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * y) hx
      have hl : ((ha.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * ((a : ZMod n) * x) = x := by
        change ((ha.unit⁻¹ : (ZMod n)ˣ) : ZMod n) * (((ha.unit : (ZMod n)ˣ) : ZMod n) * x) = x
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      rw [hl, mul_zero] at h'
      exact h')⟩

/-- Restricting `mulPerm` from `ZMod n` to nonzero residues `{x : ZMod n // x ≠ 0}` (Zolotarev's
sequences `(1)` and `(3)`) preserves the sign, because `0` is fixed. -/
theorem sign_mulPerm_nonzero (n : ℕ) [NeZero n] (a : ℤ) (ha : IsUnit (a : ZMod n)) :
    (mulPermNonzero n a ha).sign = (mulPerm n a ha).sign := by
  unfold mulPermNonzero
  apply Equiv.Perm.sign_subtypePerm
  intro x hx h0
  exact hx (by rw [h0, mulPerm_apply, mul_zero])

/-! ### 2. Inversion counts and the supplementary laws for `-1` and `2` -/

/-- The set of inversions `{(i, j) | i < j ∧ σ j < σ i}` of a permutation `σ : Perm (Fin n)`. -/
def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p => p.1 < p.2 ∧ σ p.2 < σ p.1

/-- The sign of a permutation of `Fin n` is `(-1)` raised to its number of inversions. -/
theorem sign_eq_neg_one_pow_card_inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.sign = (-1 : ℤˣ) ^ (inversions σ).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Ioi]
  let P : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2
  have hprod :
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (if σ i < σ j then (1 : ℤˣ) else -1)) =
      ∏ p ∈ P, (if σ p.1 < σ p.2 then (1 : ℤˣ) else -1) := by
    rw [Finset.prod_filter, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← Finset.prod_filter]
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext j
    simp [Finset.mem_Ioi]
  rw [hprod]
  have hsplit :
      (∏ p ∈ P, (if σ p.1 < σ p.2 then (1 : ℤˣ) else -1)) =
      ∏ p ∈ P.filter (fun p => ¬ (σ p.1 < σ p.2)), (-1 : ℤˣ) := by
    rw [Finset.prod_ite, Finset.prod_const_one, one_mul]
  rw [hsplit, Finset.prod_const]
  congr 1
  congr 1
  ext ⟨i, j⟩
  simp only [P, inversions, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hij, hnot⟩
    refine ⟨hij, ?_⟩
    exact lt_of_le_of_ne (le_of_not_gt hnot) (fun h => (ne_of_lt hij) (σ.injective h.symm))
  · rintro ⟨hij, hlt⟩
    exact ⟨hij, not_lt_of_gt hlt⟩

/-- Exact inversion count of negation modulo `n`: `(n - 1).choose 2`. -/
theorem card_inversions_neg_one (n : ℕ) [NeZero n] (h : IsUnit ((-1 : ℤ) : ZMod n)) :
    (inversions ((ZMod.finEquiv n).toEquiv.symm.permCongr (mulPerm n (-1) h))).card =
      (n - 1).choose 2 := by
  let σ : Equiv.Perm (Fin n) := (ZMod.finEquiv n).toEquiv.symm.permCongr (mulPerm n (-1) h)
  have hσ_val : ∀ i : Fin n, (σ i).val = if i.val = 0 then 0 else n - i.val := by
    intro i
    have h1 : σ i = (ZMod.finEquiv n).symm (- (ZMod.finEquiv n i)) := by
      simp [σ, Equiv.permCongr_apply, mulPerm_apply]
    have h2 : (σ i).val = (- (i.val : ZMod n)).val := by
      rw [h1, zMod_finEquiv_symm_val, zMod_finEquiv_eq_natCast]
    rw [h2]
    split_ifs with hi
    · simp [hi]
    · have hne : (i.val : ZMod n) ≠ 0 := by
        intro hz
        rw [ZMod.natCast_eq_zero_iff] at hz
        have hpos : 0 < i.val := Nat.pos_of_ne_zero hi
        exact absurd (Nat.le_of_dvd hpos hz) (not_le_of_gt i.isLt)
      rw [ZMod.neg_val, ite_eq_right hne, ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]
  have hset : inversions σ =
      Finset.univ.filter fun p : Fin n × Fin n => 0 < p.1.val ∧ p.1 < p.2 := by
    ext ⟨i, j⟩
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hij, hlt⟩
      refine ⟨?_, hij⟩
      by_contra h0
      have hi0 : i.val = 0 := Nat.eq_zero_of_not_pos h0
      have hσi : (σ i).val = 0 := by rw [hσ_val i]; simp [hi0]
      have : (σ j).val < (σ i).val := hlt
      omega
    · rintro ⟨hi0, hij⟩
      refine ⟨hij, ?_⟩
      change (σ j).val < (σ i).val
      have hj0 : j.val ≠ 0 := by
        have : i.val < j.val := hij
        omega
      rw [hσ_val i, hσ_val j, ite_eq_right (Nat.ne_of_gt hi0), ite_eq_right hj0]
      have : i.val < j.val := hij
      have := j.isLt
      omega
  rw [hset, ← card_lt_pairs (n - 1)]
  refine Finset.card_bij
    (fun p hp =>
      have hp' := (Finset.mem_filter.mp hp).2
      (⟨p.1.val - 1, by have := p.1.isLt; omega⟩, ⟨p.2.val - 1, by have := p.2.isLt; omega⟩))
    ?_ ?_ ?_
  · intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    change p.1.val - 1 < p.2.val - 1
    have : p.1.val < p.2.val := hp'.2
    omega
  · intro p₁ hp₁ p₂ hp₂ heq
    have h₁ := (Finset.mem_filter.mp hp₁).2
    have h₂ := (Finset.mem_filter.mp hp₂).2
    simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
    have : p₁.1.val < p₁.2.val := h₁.2
    have : p₂.1.val < p₂.2.val := h₂.2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · intro q hq
    have hq' := (Finset.mem_filter.mp hq).2
    have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
    refine ⟨(⟨q.1.val + 1, by have := q.1.isLt; omega⟩, ⟨q.2.val + 1, by have := q.2.isLt; omega⟩),
      ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, ?_⟩
      change q.1.val + 1 < q.2.val + 1
      have : q.1.val < q.2.val := hq'
      omega
    · ext <;> simp

/-- First supplementary law (via Zolotarev's sign of negation): for odd `n`,
`sign (μ_{-1, n}) = (-1) ^ (n / 2)`. -/
theorem sign_mulPerm_neg_one (n : ℕ) [NeZero n] (hn : Odd n) (h : IsUnit ((-1 : ℤ) : ZMod n)) :
    (mulPerm n (-1) h).sign = (-1 : ℤˣ) ^ (n / 2) := by
  rw [← Equiv.Perm.sign_permCongr (ZMod.finEquiv n).toEquiv.symm,
    sign_eq_neg_one_pow_card_inversions, card_inversions_neg_one]
  rcases hn with ⟨k, rfl⟩
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hdiv]
  have hsub : 2 * k + 1 - 1 = 2 * k := by omega
  rw [hsub, Nat.choose_two_right]
  apply neg_one_pow_eq_of_mod_two
  cases k with
  | zero => simp
  | succ m =>
    have hmul : 2 * (m + 1) * (2 * (m + 1) - 1) / 2 = (m + 1) * (2 * m + 1) := by
      have h1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [h1, mul_assoc, Nat.mul_div_right _ (by norm_num)]
    rw [hmul, Nat.mul_mod]
    have hodd : (2 * m + 1) % 2 = 1 := by omega
    rw [hodd, mul_one, Nat.mod_mod]

/-- Exact inversion count of doubling modulo an odd integer `n`: `(n ^ 2 - 1) / 8`. -/
theorem card_inversions_two (n : ℕ) [NeZero n] (hn : Odd n) (h : IsUnit ((2 : ℤ) : ZMod n)) :
    (inversions ((ZMod.finEquiv n).toEquiv.symm.permCongr (mulPerm n 2 h))).card =
      (n ^ 2 - 1) / 8 := by
  let σ : Equiv.Perm (Fin n) := (ZMod.finEquiv n).toEquiv.symm.permCongr (mulPerm n 2 h)
  rcases hn with ⟨k, rfl⟩
  have hσ_val : ∀ i : Fin (2 * k + 1), (σ i).val = (2 * i.val) % (2 * k + 1) := by
    intro i
    have h1 : σ i = (ZMod.finEquiv (2 * k + 1)).symm (2 * (ZMod.finEquiv (2 * k + 1) i)) := by
      simp [σ, Equiv.permCongr_apply, mulPerm_apply]
    have h2 : (σ i).val = ((2 : ZMod (2 * k + 1)) * (i.val : ZMod (2 * k + 1))).val := by
      rw [h1, zMod_finEquiv_symm_val, zMod_finEquiv_eq_natCast]
    have h3 : ((2 : ZMod (2 * k + 1)) * (i.val : ZMod (2 * k + 1))) =
        ((2 * i.val : ℕ) : ZMod (2 * k + 1)) := by
      push_cast; rfl
    rw [h2, h3, ZMod.val_natCast]
  have hinv_iff : ∀ i j : Fin (2 * k + 1),
      (i, j) ∈ inversions σ ↔ i.val ≤ k ∧ k + 1 ≤ j.val ∧ j.val - (k + 1) < i.val := by
    intro i j
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]
    have hi_lt := i.isLt
    have hj_lt := j.isLt
    have hσi := hσ_val i
    have hσj := hσ_val j
    have hlt_iff : σ j < σ i ↔ (σ j).val < (σ i).val := Iff.rfl
    have hij_iff : i < j ↔ i.val < j.val := Iff.rfl
    rw [hlt_iff, hij_iff, hσi, hσj]
    by_cases hi : i.val ≤ k <;> by_cases hj : j.val ≤ k
    · have hmi : (2 * i.val) % (2 * k + 1) = 2 * i.val := Nat.mod_eq_of_lt (by omega)
      have hmj : (2 * j.val) % (2 * k + 1) = 2 * j.val := Nat.mod_eq_of_lt (by omega)
      rw [hmi, hmj]; omega
    · have hmi : (2 * i.val) % (2 * k + 1) = 2 * i.val := Nat.mod_eq_of_lt (by omega)
      have hmj : (2 * j.val) % (2 * k + 1) = 2 * j.val - (2 * k + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmi, hmj]; omega
    · have hmi : (2 * i.val) % (2 * k + 1) = 2 * i.val - (2 * k + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmj : (2 * j.val) % (2 * k + 1) = 2 * j.val := Nat.mod_eq_of_lt (by omega)
      rw [hmi, hmj]; omega
    · have hmi : (2 * i.val) % (2 * k + 1) = 2 * i.val - (2 * k + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      have hmj : (2 * j.val) % (2 * k + 1) = 2 * j.val - (2 * k + 1) := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [hmi, hmj]; omega
  have hcard_eq : (inversions σ).card = (k + 1).choose 2 := by
    rw [← card_lt_pairs (k + 1)]
    refine Finset.card_bij
      (fun p hp =>
        have h' := (hinv_iff p.1 p.2).mp hp
        (⟨p.2.val - (k + 1), by omega⟩, ⟨p.1.val, by omega⟩))
      ?_ ?_ ?_
    · intro p hp
      have h' := (hinv_iff p.1 p.2).mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h'.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      have h₁ := (hinv_iff p₁.1 p₁.2).mp hp₁
      have h₂ := (hinv_iff p₂.1 p₂.2).mp hp₂
      simp only [Prod.mk.injEq, Fin.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.2) (Fin.ext (by omega))
    · intro q hq
      have hq' := (Finset.mem_filter.mp hq).2
      have hq1 := q.1.isLt
      have hq2 := q.2.isLt
      have hlt : q.1.val < q.2.val := hq'
      refine ⟨(⟨q.2.val, by omega⟩, ⟨q.1.val + (k + 1), by omega⟩), ?_, ?_⟩
      · rw [hinv_iff]
        dsimp only
        exact ⟨by omega, by omega, by omega⟩
      · ext <;> simp
  rw [hcard_eq, Nat.choose_two_right]
  have halg : (2 * k + 1) ^ 2 - 1 = 4 * ((k + 1) * k) := by
    have : (2 * k + 1) ^ 2 = 4 * ((k + 1) * k) + 1 := by ring
    omega
  have hsub : k + 1 - 1 = k := by omega
  rw [hsub, halg, show (8 : ℕ) = 4 * 2 by norm_num, Nat.mul_div_mul_left _ _ (by norm_num)]

/-- Second supplementary law (via Zolotarev's sign of doubling): for odd `n`,
`sign (μ_{2, n}) = (-1) ^ ((n ^ 2 - 1) / 8)`. -/
theorem sign_mulPerm_two (n : ℕ) [NeZero n] (hn : Odd n) (h : IsUnit ((2 : ℤ) : ZMod n)) :
    (mulPerm n 2 h).sign = (-1 : ℤˣ) ^ ((n ^ 2 - 1) / 8) := by
  rw [← Equiv.Perm.sign_permCongr (ZMod.finEquiv n).toEquiv.symm,
    sign_eq_neg_one_pow_card_inversions, card_inversions_two n hn h]

/-! ### 3. Zolotarev's Lemma — Théorème I (pp. 354–355) -/

/-- For a primitive root `g : (ZMod p)ˣ` modulo an odd prime `p`, multiplication by `g` on `ZMod p`
is a single cycle of length `p - 1`, hence has sign `-1`. -/
private theorem sign_mulPerm_generator (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (g : (ZMod p)ˣ) (hg : ∀ x : (ZMod p)ˣ, x ∈ Subgroup.zpowers g) :
    (mulPerm p ((g : ZMod p).val : ℤ) (by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact g.isUnit)).sign = -1 := by
  have hpPrime : p.Prime := Fact.out
  have hp3 : 3 ≤ p := by
    have := hpPrime.two_le
    omega
  let σ : Equiv.Perm (ZMod p) := mulPerm p ((g : ZMod p).val : ℤ) (by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]; exact g.isUnit)
  have hσ_apply : ∀ x : ZMod p, σ x = (g : ZMod p) * x := fun x => by
    simp [σ, mulPerm_apply]
  have hσ_zpow : ∀ (k : ℤ) (x : ZMod p), (σ ^ k) x = ((g ^ k : (ZMod p)ˣ) : ZMod p) * x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, hσ_apply, ih, zpow_add_one, Units.val_mul]
      ring
    | pred n ih =>
      intro x
      have hinv : σ⁻¹ x = ((g⁻¹ : (ZMod p)ˣ) : ZMod p) * x := by
        apply σ.injective
        change σ (σ.symm x) = σ (((g⁻¹ : (ZMod p)ˣ) : ZMod p) * x)
        rw [Equiv.apply_symm_apply, hσ_apply, ← mul_assoc, ← Units.val_mul, mul_inv_cancel,
          Units.val_one, one_mul]
      rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih, zpow_sub_one, Units.val_mul]
      ring
  have hg_ne_one : g ≠ 1 := by
    intro h1
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hpPrime]
    have hle : Fintype.card (ZMod p)ˣ ≤ 1 := by
      have : ∀ x : (ZMod p)ˣ, x = 1 := fun x => by
        rcases Subgroup.mem_zpowers_iff.mp (hg x) with ⟨k, rfl⟩
        simp [h1]
      exact Fintype.card_le_one_iff.mpr fun a b => by rw [this a, this b]
    omega
  have hsupp : σ.support = Finset.univ.erase 0 := by
    ext x
    simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq]
    rw [hσ_apply]
    constructor
    · intro h hx
      rw [hx, mul_zero] at h
      exact h rfl
    · intro hx heq
      have h1 : (g : ZMod p) * x = 1 * x := by simpa using heq
      have hg1 : (g : ZMod p) = 1 := mul_right_cancel₀ hx h1
      exact hg_ne_one (Units.ext hg1)
  have hcycle : σ.IsCycle := by
    refine ⟨1, ?_, ?_⟩
    · rw [hσ_apply, mul_one]
      intro h1
      exact hg_ne_one (Units.ext h1)
    · intro y hy
      rw [← Equiv.Perm.mem_support, hsupp, Finset.mem_erase] at hy
      let uy : (ZMod p)ˣ := Units.mk0 y hy.1
      rcases Subgroup.mem_zpowers_iff.mp (hg uy) with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      rw [hσ_zpow, hk, mul_one]
      rfl
  rw [hcycle.sign, hsupp, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ, ZMod.card]
  have heven : Even (p - 1) := by
    have hodd : Odd p := hpPrime.odd_of_ne_two hp
    rcases hodd with ⟨m, rfl⟩
    exact ⟨m, by omega⟩
  rcases heven with ⟨m, hm⟩
  rw [hm, ← two_mul, pow_mul]
  simp

/-- **Théorème I (Zolotarev's Lemma, pp. 354–355).**
For an odd prime `p` and an integer `a` not divisible by `p`, the sign of multiplication by `a`
on `ZMod p` equals the Legendre symbol `legendreSym p a`. -/
theorem zolotarev_lemma (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (a : ℤ)
    (ha : IsUnit (a : ZMod p)) :
    ((mulPerm p a ha).sign : ℤ) = legendreSym p a := by
  have hpPrime : p.Prime := Fact.out
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  rcases Subgroup.mem_zpowers_iff.mp (hg ha.unit) with ⟨f, hf⟩
  have ha_eq : (a : ZMod p) = ((g ^ f : (ZMod p)ˣ) : ZMod p) := (congrArg Units.val hf).symm
  let gInt : ℤ := ((g : ZMod p).val : ℤ)
  have hgUnit : IsUnit (gInt : ZMod p) := by
    simp only [gInt, Int.cast_natCast, ZMod.natCast_zmod_val]
    exact g.isUnit
  have hσ_zpow : ∀ (k : ℤ) (x : ZMod p),
      ((mulPerm p gInt hgUnit) ^ k) x = ((g ^ k : (ZMod p)ˣ) : ZMod p) * x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ n ih =>
      intro x
      rw [zpow_add_one, Equiv.Perm.mul_apply, mulPerm_apply, ih, zpow_add_one, Units.val_mul]
      simp only [gInt, Int.cast_natCast, ZMod.natCast_zmod_val]
      ring
    | pred n ih =>
      intro x
      have hinv : (mulPerm p gInt hgUnit)⁻¹ x = ((g⁻¹ : (ZMod p)ˣ) : ZMod p) * x := by
        apply (mulPerm p gInt hgUnit).injective
        change (mulPerm p gInt hgUnit) ((mulPerm p gInt hgUnit).symm x) =
          (mulPerm p gInt hgUnit) (((g⁻¹ : (ZMod p)ˣ) : ZMod p) * x)
        rw [Equiv.apply_symm_apply, mulPerm_apply]
        simp only [gInt, Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
      rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih, zpow_sub_one, Units.val_mul]
      ring
  have hperm : mulPerm p a ha = (mulPerm p gInt hgUnit) ^ f := by
    ext x
    rw [mulPerm_apply, hσ_zpow, ha_eq]
  have hsign : (mulPerm p a ha).sign = (-1 : ℤˣ) ^ f := by
    rw [hperm, map_zpow, sign_mulPerm_generator p hp g hg]
  rw [hsign]
  have ha0 : (a : ZMod p) ≠ 0 := ha.ne_zero
  rcases Int.even_or_odd f with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hsq : IsSquare (a : ZMod p) := by
      refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
      rw [ha_eq, zpow_add, Units.val_mul]
    rw [(legendreSym.eq_one_iff p ha0).mpr hsq, ← two_mul, zpow_mul]
    simp
  · have hnsq : ¬ IsSquare (a : ZMod p) := by
      rintro ⟨y, hy⟩
      have hy0 : y ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hy; exact ha0 hy
      let uy : (ZMod p)ˣ := Units.mk0 y hy0
      rcases Subgroup.mem_zpowers_iff.mp (hg uy) with ⟨r, hr⟩
      have hgeq : g ^ (2 * m + 1) = g ^ (2 * r) := by
        apply Units.ext
        rw [hf, two_mul, zpow_add, Units.val_mul, hr]
        exact hy
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
          ZMod.card_units_eq_totient, Nat.totient_prime hpPrime]
      have hdvd : (orderOf g : ℤ) ∣ (2 * m + 1) - (2 * r) := by
        have hmod := zpow_eq_zpow_iff_modEq.mp hgeq
        exact Int.modEq_iff_dvd.mp hmod.symm
      have heven : 2 ∣ p - 1 := by
        have hodd : Odd p := hpPrime.odd_of_ne_two hp
        rcases hodd with ⟨t, rfl⟩
        exact ⟨t, by omega⟩
      have h2dvd : (2 : ℤ) ∣ (2 * m + 1) - (2 * r) :=
        dvd_trans (by exact_mod_cast (hord ▸ heven)) hdvd
      omega
    rw [(legendreSym.eq_neg_one_iff p).mpr hnsq, zpow_add, zpow_mul]
    simp

/-! ### 4. Zolotarev's Théorème II (pp. 356–357) — Fiber-shift permutations are even -/

/-- Translation `y ↦ y + c` on `ZMod n` as a permutation. -/
def addRightPerm (n : ℕ) (c : ZMod n) : Equiv.Perm (ZMod n) :=
  Equiv.addRight c

/-- Translation by `1` on `ZMod n` is conjugate to `finRotate n`, hence has sign `(-1)^(n-1)`. -/
theorem sign_addRightPerm_one (n : ℕ) [NeZero n] :
    (addRightPerm n 1).sign = (-1 : ℤˣ) ^ (n - 1) := by
  have hconj : (ZMod.finEquiv n).toEquiv.symm.permCongr (addRightPerm n 1) = finRotate n := by
    cases n with
    | zero => exact absurd rfl (NeZero.ne 0)
    | succ m =>
      cases m with
      | zero =>
        ext x
        have h1 : ((ZMod.finEquiv 1).toEquiv.symm.permCongr (addRightPerm 1 1) x) = 0 :=
          Fin.eq_zero _
        have h2 : finRotate 1 x = 0 := Fin.eq_zero _
        rw [h1, h2]
      | succ k =>
        ext x
        change ((x : ZMod (k + 2)) + 1).val = (finRotate (k + 2) x).val
        rw [finRotate_apply]
  rw [← Equiv.Perm.sign_permCongr (ZMod.finEquiv n).toEquiv.symm, hconj, sign_finRotate]

/-- For odd `n`, every translation `y ↦ y + c` on `ZMod n` is an even permutation. -/
theorem sign_addRightPerm_of_odd (n : ℕ) [NeZero n] (hn : Odd n) (c : ZMod n) :
    (addRightPerm n c).sign = 1 := by
  have hpow : addRightPerm n c = (addRightPerm n 1) ^ c.val := by
    have hrec : ∀ (k : ℕ) (x : ZMod n), ((addRightPerm n 1) ^ k) x = x + (k : ZMod n) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        simp [addRightPerm, add_assoc]
    ext x
    rw [hrec, ZMod.natCast_zmod_val]
    rfl
  rw [hpow, map_pow, sign_addRightPerm_one]
  rcases hn with ⟨m, rfl⟩
  have hsub : 2 * m + 1 - 1 = 2 * m := by omega
  rw [hsub, pow_mul]
  simp

/-- Right fiber-shift `(x, y) ↦ (x, y + f x)` on `ZMod p × ZMod q` (Zolotarev's sequence `(7)`). -/
def fiberShiftRight (p q : ℕ) (f : ZMod p → ZMod q) : Equiv.Perm (ZMod p × ZMod q) :=
  Equiv.prodCongrRight fun x => addRightPerm q (f x)

/-- Left fiber-shift `(x, y) ↦ (x + f y, y)` on `ZMod p × ZMod q`. -/
def fiberShiftLeft (p q : ℕ) (f : ZMod q → ZMod p) : Equiv.Perm (ZMod p × ZMod q) :=
  Equiv.prodCongrLeft fun y => addRightPerm p (f y)

/-- **Théorème II (pp. 356–357).**
For odd `q`, shifting each `ZMod q`-fiber by an arbitrary function `f : ZMod p → ZMod q`
yields an even permutation of `ZMod p × ZMod q`. -/
theorem theorem_II (p q : ℕ) [NeZero p] [NeZero q] (hq : Odd q) (f : ZMod p → ZMod q) :
    (fiberShiftRight p q f).sign = 1 := by
  rw [fiberShiftRight, Equiv.Perm.sign_prodCongrRight]
  exact Finset.prod_eq_one fun x _ => sign_addRightPerm_of_odd q hq (f x)

/-- Symmetric form of Théorème II: for odd `p`, shifting each `ZMod p`-fiber by
`f : ZMod q → ZMod p` yields an even permutation of `ZMod p × ZMod q` (pp. 360–361). -/
theorem theorem_II_left (p q : ℕ) [NeZero p] [NeZero q] (hp : Odd p) (f : ZMod q → ZMod p) :
    (fiberShiftLeft p q f).sign = 1 := by
  rw [fiberShiftLeft, Equiv.Perm.sign_prodCongrLeft]
  exact Finset.prod_eq_one fun y _ => sign_addRightPerm_of_odd p hp (f y)

/-! ### 5. Product-permutation lemma, CRT sign identity, and the Jacobi symbol -/

/-- A permutation `(x, y) ↦ (σ x, y)` on `α × β` has sign `(sign σ) ^ |β| = sign σ` when `|β|` is
odd. -/
theorem sign_prodCongrLeft_const {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (σ : Equiv.Perm α) (hβ : Odd (Fintype.card β)) :
    Equiv.Perm.sign (Equiv.prodCongrLeft fun _ : β => σ) = σ.sign := by
  rw [Equiv.Perm.sign_prodCongrLeft, Finset.prod_const, Finset.card_univ]
  rcases hβ with ⟨k, hk⟩
  rw [hk, pow_add, pow_mul, Int.units_sq, one_pow, one_mul, pow_one]

/-- A permutation `(x, y) ↦ (x, τ y)` on `α × β` has sign `(sign τ) ^ |α| = sign τ` when `|α|` is
odd. -/
theorem sign_prodCongrRight_const {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (τ : Equiv.Perm β) (hα : Odd (Fintype.card α)) :
    Equiv.Perm.sign (Equiv.prodCongrRight fun _ : α => τ) = τ.sign := by
  rw [Equiv.Perm.sign_prodCongrRight, Finset.prod_const, Finset.card_univ]
  rcases hα with ⟨k, hk⟩
  rw [hk, pow_add, pow_mul, Int.units_sq, one_pow, one_mul, pow_one]

/-- **CRT Sign Identity**: for coprime odd integers `p, q` and `a` coprime to `p * q`,
`sign (μ_{a, pq}) = sign (μ_{a, p}) * sign (μ_{a, q})`. -/
theorem sign_mulPerm_mul_coprime (p q : ℕ) [NeZero p] [NeZero q]
    (hp : Odd p) (hq : Odd q) (hcop : Nat.Coprime p q) (a : ℤ)
    (hpq : IsUnit (a : ZMod (p * q)))
    (hap : IsUnit (a : ZMod p)) (haq : IsUnit (a : ZMod q)) :
    (mulPerm (p * q) a hpq).sign = (mulPerm p a hap).sign * (mulPerm q a haq).sign := by
  let crt : ZMod (p * q) ≃ ZMod p × ZMod q := (ZMod.chineseRemainder hcop).toEquiv
  have hconj : crt.permCongr (mulPerm (p * q) a hpq) =
      (Equiv.prodCongrLeft fun _ : ZMod q => mulPerm p a hap) *
      (Equiv.prodCongrRight fun _ : ZMod p => mulPerm q a haq) := by
    ext ⟨x, y⟩
    · simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.prodCongrLeft_apply,
        Equiv.prodCongrRight_apply, mulPerm_apply, crt]
      have hmap := map_mul (ZMod.chineseRemainder hcop) (a : ZMod (p * q))
        ((ZMod.chineseRemainder hcop).symm (x, y))
      simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.apply_symm_apply,
        map_intCast] at hmap ⊢
      exact congrArg Prod.fst hmap
    · simp only [Equiv.permCongr_apply, Equiv.Perm.mul_apply, Equiv.prodCongrLeft_apply,
        Equiv.prodCongrRight_apply, mulPerm_apply, crt]
      have hmap := map_mul (ZMod.chineseRemainder hcop) (a : ZMod (p * q))
        ((ZMod.chineseRemainder hcop).symm (x, y))
      simp only [RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, RingEquiv.apply_symm_apply,
        map_intCast] at hmap ⊢
      exact congrArg Prod.snd hmap
  rw [← Equiv.Perm.sign_permCongr crt, hconj, Equiv.Perm.sign_mul]
  rw [sign_prodCongrLeft_const _ (by simpa [ZMod.card] using hq)]
  rw [sign_prodCongrRight_const _ (by simpa [ZMod.card] using hp)]

/-- **General Odd-Modulus Multiplicativity** (Frobenius / Lerch, via Zolotarev's Théorème II):
for ANY odd `m, n` (not necessarily coprime!) and `a` coprime to `m * n`,
`sign (μ_{a, mn}) = sign (μ_{a, m}) * sign (μ_{a, n})`. -/
theorem sign_mulPerm_mul_modulus (m n : ℕ) [NeZero m] [NeZero n]
    (hm : Odd m) (hn : Odd n) (a : ℤ)
    (hmn : IsUnit (a : ZMod (m * n)))
    (ham : IsUnit (a : ZMod m)) (han : IsUnit (a : ZMod n)) :
    (mulPerm (m * n) a hmn).sign = (mulPerm m a ham).sign * (mulPerm n a han).sign := by
  let eFin : Fin m × Fin n ≃ Fin (m * n) :=
    (Equiv.prodComm (Fin m) (Fin n)).trans (finProdFinEquiv.trans (finCongr (mul_comm n m)))
  let e : ZMod m × ZMod n ≃ ZMod (m * n) :=
    ((ZMod.finEquiv m).toEquiv.symm.prodCongr (ZMod.finEquiv n).toEquiv.symm).trans
      (eFin.trans (ZMod.finEquiv (m * n)).toEquiv)
  have he_apply : ∀ x : ZMod m, ∀ y : ZMod n,
      e (x, y) = (x.val : ZMod (m * n)) + (m : ZMod (m * n)) * (y.val : ZMod (m * n)) := by
    intro x y
    have hval : (eFin ((ZMod.finEquiv m).symm x, (ZMod.finEquiv n).symm y)).val =
        x.val + m * y.val := by
      simp [eFin, finProdFinEquiv, zMod_finEquiv_symm_val]
    change (ZMod.finEquiv (m * n) (eFin ((ZMod.finEquiv m).symm x, (ZMod.finEquiv n).symm y))) = _
    rw [zMod_finEquiv_eq_natCast, hval]
    push_cast
    rfl
  let qfun : ZMod m → ZMod n := fun x => (((a * (x.val : ℤ)) / (m : ℤ) : ℤ) : ZMod n)
  let τ : Equiv.Perm (ZMod m × ZMod n) :=
    (Equiv.prodCongrLeft fun _ : ZMod n => mulPerm m a ham) *
    (fiberShiftRight m n qfun) *
    (Equiv.prodCongrRight fun _ : ZMod m => mulPerm n a han)
  have hconj : e.symm.permCongr (mulPerm (m * n) a hmn) = τ := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    apply e.injective
    simp only [Equiv.permCongr_apply, Equiv.symm_symm, Equiv.apply_symm_apply, mulPerm_apply]
    have hτ : τ (x, y) = ((a : ZMod m) * x, (a : ZMod n) * y + qfun x) := by
      change ((mulPerm m a ham x), ((addRightPerm n (qfun x)) (mulPerm n a han y))) = _
      rfl
    rw [hτ, he_apply, he_apply]
    have hdiv : a * (x.val : ℤ) = (m : ℤ) * ((a * (x.val : ℤ)) / (m : ℤ)) +
        (a * (x.val : ℤ)) % (m : ℤ) := (Int.mul_ediv_add_emod _ _).symm
    have hmod_nonneg : 0 ≤ (a * (x.val : ℤ)) % (m : ℤ) :=
      Int.emod_nonneg _ (Nat.cast_ne_zero.mpr (NeZero.ne m))
    have hmod_lt : (a * (x.val : ℤ)) % (m : ℤ) < (m : ℤ) :=
      Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne m)))
    have hrem : (((a : ZMod m) * x).val : ℤ) = (a * (x.val : ℤ)) % (m : ℤ) := by
      have h1 : (a : ZMod m) * x = (((a * (x.val : ℤ)) % (m : ℤ) : ℤ) : ZMod m) := by
        rw [ZMod.intCast_mod, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [h1]
      set r := (a * (x.val : ℤ)) % (m : ℤ)
      have hr : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hmod_nonneg
      rw [← hr, Int.cast_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hsecond : (m : ZMod (m * n)) * ((((a : ZMod n) * y + qfun x).val : ℕ) : ZMod (m * n)) =
        (m : ZMod (m * n)) * ((a : ZMod (m * n)) * (y.val : ZMod (m * n)) +
          (((a * (x.val : ℤ)) / (m : ℤ) : ℤ) : ZMod (m * n))) := by
      set LHS : ℤ := (((a : ZMod n) * y + qfun x).val : ℤ)
      set RHS : ℤ := a * (y.val : ℤ) + (a * (x.val : ℤ)) / (m : ℤ)
      have hcongr : (LHS : ZMod n) = (RHS : ZMod n) := by
        simp only [LHS, RHS, Int.cast_natCast, ZMod.natCast_zmod_val, Int.cast_add, Int.cast_mul,
          qfun]
      have hdvd : (n : ℤ) ∣ LHS - RHS := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hcongr, sub_self]
      rcases hdvd with ⟨t, ht⟩
      have hmul : (m : ℤ) * LHS - (m : ℤ) * RHS = ((m * n : ℕ) : ℤ) * t := by
        calc
          (m : ℤ) * LHS - (m : ℤ) * RHS = (m : ℤ) * (LHS - RHS) := by ring
          _ = (m : ℤ) * ((n : ℤ) * t) := by rw [ht]
          _ = ((m * n : ℕ) : ℤ) * t := by push_cast; ring
      have hzero : ((((m : ℤ) * LHS - (m : ℤ) * RHS : ℤ)) : ZMod (m * n)) = 0 := by
        rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
        exact ⟨t, hmul⟩
      have hcast_eq : ((m : ℤ) * LHS : ZMod (m * n)) = ((m : ℤ) * RHS : ZMod (m * n)) :=
        sub_eq_zero.mp (by simpa [Int.cast_sub, Int.cast_mul] using hzero)
      simpa [LHS, RHS, Int.cast_mul, Int.cast_add, Int.cast_natCast] using hcast_eq
    rw [hsecond]
    have hrem_cast : ((((a : ZMod m) * x).val : ℕ) : ZMod (m * n)) =
        (((a * (x.val : ℤ)) % (m : ℤ) : ℤ) : ZMod (m * n)) := by
      have := congrArg (Int.cast (R := ZMod (m * n))) hrem
      simpa [Int.cast_natCast] using this
    rw [hrem_cast]
    have hdiv_cast : (a : ZMod (m * n)) * (x.val : ZMod (m * n)) =
        (m : ZMod (m * n)) * (((a * (x.val : ℤ)) / (m : ℤ) : ℤ) : ZMod (m * n)) +
        (((a * (x.val : ℤ)) % (m : ℤ) : ℤ) : ZMod (m * n)) := by
      have := congrArg (Int.cast (R := ZMod (m * n))) hdiv
      simpa [Int.cast_mul, Int.cast_add, Int.cast_natCast] using this
    calc
      (a : ZMod (m * n)) * ((x.val : ZMod (m * n)) + (m : ZMod (m * n)) * (y.val : ZMod (m * n)))
          = (a : ZMod (m * n)) * (x.val : ZMod (m * n)) +
            (m : ZMod (m * n)) * ((a : ZMod (m * n)) * (y.val : ZMod (m * n))) := by ring
      _ = ((m : ZMod (m * n)) * (((a * (x.val : ℤ)) / (m : ℤ) : ℤ) : ZMod (m * n)) +
            (((a * (x.val : ℤ)) % (m : ℤ) : ℤ) : ZMod (m * n))) +
            (m : ZMod (m * n)) * ((a : ZMod (m * n)) * (y.val : ZMod (m * n))) := by rw [hdiv_cast]
      _ = (((a * (x.val : ℤ)) % (m : ℤ) : ℤ) : ZMod (m * n)) +
          (m : ZMod (m * n)) * ((a : ZMod (m * n)) * (y.val : ZMod (m * n)) +
            (((a * (x.val : ℤ)) / (m : ℤ) : ℤ) : ZMod (m * n))) := by ring
  rw [← Equiv.Perm.sign_permCongr e.symm, hconj]
  simp only [τ, Equiv.Perm.sign_mul]
  rw [theorem_II m n hn qfun, mul_one]
  rw [sign_prodCongrLeft_const _ (by simpa [ZMod.card] using hn)]
  rw [sign_prodCongrRight_const _ (by simpa [ZMod.card] using hm)]

/-- **Zolotarev's Theorem for Composite Odd Moduli (Jacobi Symbol)**:
for any odd `n` and integer `a` coprime to `n`, the sign of multiplication by `a` on `ZMod n`
equals the Jacobi symbol `jacobiSym a n`. -/
theorem zolotarev_jacobi (n : ℕ) [NeZero n] (hn : Odd n) (a : ℤ)
    (ha : IsUnit (a : ZMod n)) :
    ((mulPerm n a ha).sign : ℤ) = jacobiSym a n := by
  suffices h : ∀ k : ℕ, ∀ [NeZero k], Odd k → ∀ (b : ℤ) (hb : IsUnit (b : ZMod k)),
      ((mulPerm k b hb).sign : ℤ) = jacobiSym b k from h n hn a ha
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro inst hk b hb
    by_cases hk1 : k = 1
    · subst hk1
      have hperm : mulPerm 1 b hb = 1 := Equiv.ext fun x => Subsingleton.elim _ _
      rw [hperm, Equiv.Perm.sign_one, Units.val_one, jacobiSym.one_right]
    · have hpPrime : k.minFac.Prime := Nat.minFac_prime hk1
      obtain ⟨m, hm_eq⟩ := Nat.minFac_dvd k
      generalize hp_eq : k.minFac = p at hpPrime hm_eq
      subst hm_eq
      have hpOdd : Odd p := (Nat.odd_mul.mp hk).1
      have hmOdd : Odd m := (Nat.odd_mul.mp hk).2
      have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hpOdd; exact absurd hpOdd (by decide)
      have : Fact p.Prime := ⟨hpPrime⟩
      have : NeZero p := ⟨hpPrime.ne_zero⟩
      have : NeZero m := ⟨hmOdd.pos.ne'⟩
      have hmlt : m < p * m := lt_mul_of_one_lt_left hmOdd.pos hpPrime.one_lt
      have hbp : IsUnit (b : ZMod p) := by
        have h1 := hb.map (ZMod.castHom (dvd_mul_right p m) (ZMod p))
        simpa using h1
      have hbm : IsUnit (b : ZMod m) := by
        have h1 := hb.map (ZMod.castHom (dvd_mul_left m p) (ZMod m))
        simpa using h1
      rw [sign_mulPerm_mul_modulus p m hpOdd hmOdd b hb hbp hbm, Units.val_mul]
      rw [zolotarev_lemma p hp_ne2 b hbp, ih m hmlt hmOdd b hbm]
      rw [jacobiSym.mul_right' b hpPrime.ne_zero hmOdd.pos.ne',
        ← jacobiSym.legendreSym.to_jacobiSym p b]

/-! ### 6. Théorème III (pp. 357–358) & Quadratic Reciprocity (pp. 358–362) -/

/-- Row-major bijection `α : Fin p × Fin q ≃ Fin (p * q)`, sending `(i, j) ↦ q * i + j`. -/
def rowMajorEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) :=
  finProdFinEquiv

/-- Column-major bijection `β : Fin p × Fin q ≃ Fin (p * q)`, sending `(i, j) ↦ p * j + i`. -/
def colMajorEquiv (p q : ℕ) : Fin p × Fin q ≃ Fin (p * q) :=
  (Equiv.prodComm (Fin p) (Fin q)).trans (finProdFinEquiv.trans (finCongr (mul_comm q p)))

/-- Exact inversion count of Zolotarev's sequence `(8)` (`β⁻¹ ∘ α`):
it equals `p.choose 2 * q.choose 2 = p(p-1)/2 * q(q-1)/2` (p. 358). -/
theorem card_inversions_transpose (p q : ℕ) :
    (inversions ((colMajorEquiv p q).symm.trans (rowMajorEquiv p q))).card =
      p.choose 2 * q.choose 2 := by
  let α := rowMajorEquiv p q
  let β := colMajorEquiv p q
  let σ : Equiv.Perm (Fin (p * q)) := β.symm.trans α
  have hα_lt : ∀ x y : Fin p × Fin q,
      α x < α y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2 < y.2) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    change j.val + q * i.val < j'.val + q * i'.val ↔
      i.val < i'.val ∨ (i = i' ∧ j.val < j'.val)
    have hj := j.isLt
    have hj' := j'.isLt
    constructor
    · intro h
      by_cases hi : i.val < i'.val
      · exact Or.inl hi
      · by_cases heq : i.val = i'.val
        · rw [heq] at h
          exact Or.inr ⟨Fin.ext heq, by omega⟩
        · have hle : i'.val + 1 ≤ i.val := by omega
          have hmul : q * (i'.val + 1) ≤ q * i.val := Nat.mul_le_mul_left q hle
          nlinarith
    · rintro (hi | ⟨rfl, hjlt⟩)
      · have hle : i.val + 1 ≤ i'.val := hi
        have hmul : q * (i.val + 1) ≤ q * i'.val := Nat.mul_le_mul_left q hle
        nlinarith
      · omega
  have hβ_lt : ∀ x y : Fin p × Fin q,
      β x < β y ↔ x.2 < y.2 ∨ (x.2 = y.2 ∧ x.1 < y.1) := by
    rintro ⟨i, j⟩ ⟨i', j'⟩
    change i.val + p * j.val < i'.val + p * j'.val ↔
      j.val < j'.val ∨ (j = j' ∧ i.val < i'.val)
    have hi := i.isLt
    have hi' := i'.isLt
    constructor
    · intro h
      by_cases hj : j.val < j'.val
      · exact Or.inl hj
      · by_cases heq : j.val = j'.val
        · rw [heq] at h
          exact Or.inr ⟨Fin.ext heq, by omega⟩
        · have hle : j'.val + 1 ≤ j.val := by omega
          have hmul : p * (j'.val + 1) ≤ p * j.val := Nat.mul_le_mul_left p hle
          nlinarith
    · rintro (hj | ⟨rfl, hilt⟩)
      · have hle : j.val + 1 ≤ j'.val := hj
        have hmul : p * (j.val + 1) ≤ p * j'.val := Nat.mul_le_mul_left p hle
        nlinarith
      · omega
  have hinv_β : ∀ x y : Fin p × Fin q,
      (β x, β y) ∈ inversions σ ↔ y.1 < x.1 ∧ x.2 < y.2 := by
    intro x y
    simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and]
    change (β x < β y ∧ α (β.symm (β y)) < α (β.symm (β x))) ↔ y.1 < x.1 ∧ x.2 < y.2
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, hβ_lt, hα_lt]
    constructor
    · rintro ⟨hj | ⟨hj, hi⟩, hi' | ⟨hi', hj'⟩⟩
      · exact ⟨hi', hj⟩
      · exact absurd hj' (not_lt_of_gt hj)
      · exact absurd hi' (not_lt_of_gt hi)
      · exact absurd hi (by rw [hi']; exact lt_irrefl _)
    · rintro ⟨hi', hj⟩
      exact ⟨Or.inl hj, Or.inl hi'⟩
  let ePair : {u : Fin (p * q) × Fin (p * q) // u ∈ inversions σ} ≃
      {a : Fin p × Fin p // a.1 < a.2} × {b : Fin q × Fin q // b.1 < b.2} :=
    { toFun := fun ⟨⟨u, v⟩, huv⟩ =>
        let x := β.symm u
        let y := β.symm v
        have hxy : y.1 < x.1 ∧ x.2 < y.2 := by
          rw [← hinv_β x y]; simpa [x, y] using huv
        (⟨(y.1, x.1), hxy.1⟩, ⟨(x.2, y.2), hxy.2⟩)
      invFun := fun ⟨⟨⟨i', i⟩, hi⟩, ⟨⟨j, j'⟩, hj⟩⟩ =>
        ⟨(β (i, j), β (i', j')), (hinv_β (i, j) (i', j')).mpr ⟨hi, hj⟩⟩
      left_inv := fun ⟨⟨u, v⟩, huv⟩ => by
        apply Subtype.ext
        ext <;> simp
      right_inv := fun ⟨⟨⟨i', i⟩, hi⟩, ⟨⟨j, j'⟩, hj⟩⟩ => by
        simp }
  have hc1 : (inversions σ).card = Fintype.card {u // u ∈ inversions σ} := (Fintype.card_coe _).symm
  have hcp : Fintype.card {a : Fin p × Fin p // a.1 < a.2} = p.choose 2 := by
    rw [Fintype.card_subtype, card_lt_pairs]
  have hcq : Fintype.card {b : Fin q × Fin q // b.1 < b.2} = q.choose 2 := by
    rw [Fintype.card_subtype, card_lt_pairs]
  rw [hc1, Fintype.card_congr ePair, Fintype.card_prod, hcp, hcq]

/-- **Théorème III (pp. 357–358).**
For odd `p, q`, the transpose permutation `β⁻¹ ∘ α` (Zolotarev's sequence `(8)`) has sign
`(-1) ^ ((p / 2) * (q / 2))`. -/
theorem theorem_III (p q : ℕ) (hp : Odd p) (hq : Odd q) :
    Equiv.Perm.sign ((colMajorEquiv p q).symm.trans (rowMajorEquiv p q)) =
      (-1 : ℤˣ) ^ ((p / 2) * (q / 2)) := by
  rw [sign_eq_neg_one_pow_card_inversions, card_inversions_transpose]
  rcases hp with ⟨a, rfl⟩
  rcases hq with ⟨b, rfl⟩
  have hda : (2 * a + 1) / 2 = a := by omega
  have hdb : (2 * b + 1) / 2 = b := by omega
  rw [hda, hdb]
  have hca : (2 * a + 1).choose 2 = (2 * a + 1) * a := by
    rw [Nat.choose_two_right]
    have h1 : 2 * a + 1 - 1 = 2 * a := by omega
    rw [h1, ← mul_assoc, mul_comm (2 * a + 1) 2, mul_assoc, Nat.mul_div_right _ (by norm_num)]
  have hcb : (2 * b + 1).choose 2 = (2 * b + 1) * b := by
    rw [Nat.choose_two_right]
    have h1 : 2 * b + 1 - 1 = 2 * b := by omega
    rw [h1, ← mul_assoc, mul_comm (2 * b + 1) 2, mul_assoc, Nat.mul_div_right _ (by norm_num)]
  rw [hca, hcb]
  apply neg_one_pow_eq_of_mod_two
  have : ((2 * a + 1) * a) * ((2 * b + 1) * b) =
      (2 * a + 1) * (2 * b + 1) * (a * b) := by ring
  rw [this, Nat.mul_mod]
  have hodd : (2 * a + 1) * (2 * b + 1) % 2 = 1 := by
    rw [Nat.mul_mod]
    have ha1 : (2 * a + 1) % 2 = 1 := by omega
    have hb1 : (2 * b + 1) % 2 = 1 := by omega
    rw [ha1, hb1]
  rw [hodd, one_mul, Nat.mod_mod]

/-- Zolotarev's mixed CRT bijection `γ : Fin p × Fin q ≃ ZMod (p * q)`,
sending `(i, j) ↦ q * i + p * j (mod pq)` (sequence `(9)` on p. 358). -/
noncomputable def mixedCRTEquiv (p q : ℕ) [NeZero p] [NeZero q] (hcop : Nat.Coprime p q)
    (hqp : IsUnit ((q : ℤ) : ZMod p)) (hpq : IsUnit ((p : ℤ) : ZMod q)) :
    Fin p × Fin q ≃ ZMod (p * q) :=
  (((ZMod.finEquiv p).toEquiv.prodCongr (ZMod.finEquiv q).toEquiv).trans
    (Equiv.prodCongr (mulPerm p q hqp) (mulPerm q p hpq))).trans
      (ZMod.chineseRemainder hcop).toEquiv.symm

/-- Explicit formula for `mixedCRTEquiv`: `γ (i, j) = q * i + p * j` in `ZMod (p * q)`. -/
theorem mixedCRTEquiv_apply (p q : ℕ) [NeZero p] [NeZero q] (hcop : Nat.Coprime p q)
    (hqp : IsUnit ((q : ℤ) : ZMod p)) (hpq : IsUnit ((p : ℤ) : ZMod q))
    (i : Fin p) (j : Fin q) :
    mixedCRTEquiv p q hcop hqp hpq (i, j) =
      (q : ZMod (p * q)) * (i.val : ZMod (p * q)) +
      (p : ZMod (p * q)) * (j.val : ZMod (p * q)) := by
  apply (ZMod.chineseRemainder hcop).injective
  simp only [mixedCRTEquiv, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_apply,
    RingEquiv.toEquiv_eq_coe, EquivLike.coe_coe, mulPerm_apply,
    Int.cast_natCast, zMod_finEquiv_eq_natCast]
  rw [map_add, map_mul, map_mul, map_natCast, map_natCast, map_natCast, map_natCast]
  ext
  · simp
  · simp

/-- **First evaluation of sequence `(9)` (pp. 358–360).**
Comparing `γ` (sequence `(9)`) to `β` (sequence `(6)`):
`sign (γ⁻¹ ∘ β) = sign (μ_{q, p})`. -/
theorem sign_seq9_first (p q : ℕ) [NeZero p] [NeZero q]
    (hq : Odd q) (hcop : Nat.Coprime p q)
    (hqp : IsUnit ((q : ℤ) : ZMod p)) (hpq : IsUnit ((p : ℤ) : ZMod q)) :
    Equiv.Perm.sign ((mixedCRTEquiv p q hcop hqp hpq).symm.trans
      ((colMajorEquiv p q).trans (ZMod.finEquiv (p * q)).toEquiv)) =
      (mulPerm p q hqp).sign := by
  let βZ : Fin p × Fin q ≃ ZMod (p * q) :=
    (colMajorEquiv p q).trans (ZMod.finEquiv (p * q)).toEquiv
  let γ := mixedCRTEquiv p q hcop hqp hpq
  let crt : ZMod (p * q) ≃ ZMod p × ZMod q := (ZMod.chineseRemainder hcop).toEquiv
  let rhs : Equiv.Perm (ZMod p × ZMod q) :=
    (fiberShiftRight p q (fun u => (u.val : ZMod q))) *
    (Equiv.prodCongrLeft fun _ : ZMod q => (mulPerm p q hqp).symm)
  have hrhs_apply : ∀ x : ZMod p, ∀ y : ZMod q,
      rhs (x, y) = ((mulPerm p q hqp).symm x, y + (((mulPerm p q hqp).symm x).val : ZMod q)) :=
    fun _ _ => rfl
  have hconj : crt.permCongr (γ.symm.trans βZ) = rhs := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    set i : Fin p := (ZMod.finEquiv p).symm ((mulPerm p q hqp).symm x)
    set j : Fin q := (ZMod.finEquiv q).symm ((mulPerm q p hpq).symm y)
    have hγ_inv : γ.symm (crt.symm (x, y)) = (i, j) := by
      simp [γ, crt, mixedCRTEquiv, i, j]
    have hβ : βZ (i, j) =
        (i.val : ZMod (p * q)) + (p : ZMod (p * q)) * (j.val : ZMod (p * q)) := by
      change (ZMod.finEquiv (p * q) (colMajorEquiv p q (i, j))) = _
      rw [zMod_finEquiv_eq_natCast]
      change ((i.val + p * j.val : ℕ) : ZMod (p * q)) = _
      push_cast; rfl
    have hlhs : crt.permCongr (γ.symm.trans βZ) (x, y) =
        (ZMod.chineseRemainder hcop) (βZ (i, j)) := by
      rw [Equiv.permCongr_apply, Equiv.trans_apply, hγ_inv]
      rfl
    rw [hlhs, hrhs_apply, hβ, map_add, map_mul, map_natCast, map_natCast, map_natCast]
    ext
    · simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
      rw [← zMod_finEquiv_eq_natCast p i]
      simp [i]
    · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_natCast]
      have hj : (j.val : ZMod q) = (mulPerm q p hpq).symm y := by
        rw [← zMod_finEquiv_eq_natCast q j]; simp [j]
      have hi : i.val = ((mulPerm p q hqp).symm x).val :=
        zMod_finEquiv_symm_val p ((mulPerm p q hqp).symm x)
      rw [hj, hi]
      have hmul : (p : ZMod q) * (mulPerm q p hpq).symm y = y := by
        have := (mulPerm q p hpq).apply_symm_apply y
        rw [mulPerm_apply, Int.cast_natCast] at this
        exact this
      rw [hmul, add_comm]
  rw [← Equiv.Perm.sign_permCongr crt, hconj]
  simp only [rhs, Equiv.Perm.sign_mul]
  rw [theorem_II p q hq, one_mul]
  rw [sign_prodCongrLeft_const _ (by simpa [ZMod.card] using hq), Equiv.Perm.sign_symm]

/-- **Second evaluation of sequence `(9)` (pp. 360–362).**
Comparing `γ` (sequence `(9)`) to `α` (sequence `(8)`):
`sign (γ⁻¹ ∘ α) = sign (μ_{p, q})`. -/
theorem sign_seq9_second (p q : ℕ) [NeZero p] [NeZero q]
    (hp : Odd p) (hcop : Nat.Coprime p q)
    (hqp : IsUnit ((q : ℤ) : ZMod p)) (hpq : IsUnit ((p : ℤ) : ZMod q)) :
    Equiv.Perm.sign ((mixedCRTEquiv p q hcop hqp hpq).symm.trans
      ((rowMajorEquiv p q).trans (ZMod.finEquiv (p * q)).toEquiv)) =
      (mulPerm q p hpq).sign := by
  let αZ : Fin p × Fin q ≃ ZMod (p * q) :=
    (rowMajorEquiv p q).trans (ZMod.finEquiv (p * q)).toEquiv
  let γ := mixedCRTEquiv p q hcop hqp hpq
  let crt : ZMod (p * q) ≃ ZMod p × ZMod q := (ZMod.chineseRemainder hcop).toEquiv
  let rhs : Equiv.Perm (ZMod p × ZMod q) :=
    (fiberShiftLeft p q (fun v => (v.val : ZMod p))) *
    (Equiv.prodCongrRight fun _ : ZMod p => (mulPerm q p hpq).symm)
  have hrhs_apply : ∀ x : ZMod p, ∀ y : ZMod q,
      rhs (x, y) = (x + (((mulPerm q p hpq).symm y).val : ZMod p), (mulPerm q p hpq).symm y) :=
    fun _ _ => rfl
  have hconj : crt.permCongr (γ.symm.trans αZ) = rhs := by
    apply Equiv.ext
    rintro ⟨x, y⟩
    set i : Fin p := (ZMod.finEquiv p).symm ((mulPerm p q hqp).symm x)
    set j : Fin q := (ZMod.finEquiv q).symm ((mulPerm q p hpq).symm y)
    have hγ_inv : γ.symm (crt.symm (x, y)) = (i, j) := by
      simp [γ, crt, mixedCRTEquiv, i, j]
    have hα : αZ (i, j) =
        (j.val : ZMod (p * q)) + (q : ZMod (p * q)) * (i.val : ZMod (p * q)) := by
      change (ZMod.finEquiv (p * q) (rowMajorEquiv p q (i, j))) = _
      rw [zMod_finEquiv_eq_natCast]
      change ((j.val + q * i.val : ℕ) : ZMod (p * q)) = _
      push_cast; rfl
    have hlhs : crt.permCongr (γ.symm.trans αZ) (x, y) =
        (ZMod.chineseRemainder hcop) (αZ (i, j)) := by
      rw [Equiv.permCongr_apply, Equiv.trans_apply, hγ_inv]
      rfl
    rw [hlhs, hrhs_apply, hα, map_add, map_mul, map_natCast, map_natCast, map_natCast]
    ext
    · simp only [Prod.fst_add, Prod.fst_mul, Prod.fst_natCast]
      have hi : (i.val : ZMod p) = (mulPerm p q hqp).symm x := by
        rw [← zMod_finEquiv_eq_natCast p i]; simp [i]
      have hj : j.val = ((mulPerm q p hpq).symm y).val :=
        zMod_finEquiv_symm_val q ((mulPerm q p hpq).symm y)
      rw [hi, hj]
      have hmul : (q : ZMod p) * (mulPerm p q hqp).symm x = x := by
        have := (mulPerm p q hqp).apply_symm_apply x
        rw [mulPerm_apply, Int.cast_natCast] at this
        exact this
      rw [hmul, add_comm]
    · simp only [Prod.snd_add, Prod.snd_mul, Prod.snd_natCast, ZMod.natCast_self, zero_mul,
        add_zero]
      rw [← zMod_finEquiv_eq_natCast q j]
      simp [j]
  rw [← Equiv.Perm.sign_permCongr crt, hconj]
  simp only [rhs, Equiv.Perm.sign_mul]
  rw [theorem_II_left p q hp, one_mul]
  rw [sign_prodCongrRight_const _ (by simpa [ZMod.card] using hp), Equiv.Perm.sign_symm]

/-- **Zolotarev's Permutation-Sign Reciprocity Identity (p. 362).**
For any coprime odd integers `p, q`:
`sign (μ_{q, p}) * sign (μ_{p, q}) = (-1) ^ ((p / 2) * (q / 2))`. -/
theorem zolotarev_sign_reciprocity (p q : ℕ) [NeZero p] [NeZero q]
    (hp : Odd p) (hq : Odd q) (hcop : Nat.Coprime p q)
    (hqp : IsUnit ((q : ℤ) : ZMod p)) (hpq : IsUnit ((p : ℤ) : ZMod q)) :
    (mulPerm p q hqp).sign * (mulPerm q p hpq).sign = (-1 : ℤˣ) ^ ((p / 2) * (q / 2)) := by
  let αZ : Fin p × Fin q ≃ ZMod (p * q) :=
    (rowMajorEquiv p q).trans (ZMod.finEquiv (p * q)).toEquiv
  let βZ : Fin p × Fin q ≃ ZMod (p * q) :=
    (colMajorEquiv p q).trans (ZMod.finEquiv (p * q)).toEquiv
  let γ := mixedCRTEquiv p q hcop hqp hpq
  have hcomp : βZ.symm.trans αZ = (γ.symm.trans βZ).symm.trans (γ.symm.trans αZ) := by
    ext z
    simp
  have hconj : (ZMod.finEquiv (p * q)).toEquiv.permCongr
      ((colMajorEquiv p q).symm.trans (rowMajorEquiv p q)) = βZ.symm.trans αZ := by
    ext z
    simp [αZ, βZ, Equiv.permCongr_apply]
  rw [← sign_seq9_first p q hq hcop hqp hpq, ← sign_seq9_second p q hp hcop hqp hpq]
  rw [← Equiv.Perm.sign_symm (γ.symm.trans βZ), mul_comm, ← Equiv.Perm.sign_trans, ← hcomp,
    ← hconj, Equiv.Perm.sign_permCongr, theorem_III p q hp hq]

/-- **Legendre's Law of Quadratic Reciprocity (Zolotarev 1872, p. 362)**, in Zolotarev's exact form:
`(q / p) = (p / q) * (-1) ^ ((p / 2) * (q / 2))`. -/
theorem quadratic_reciprocity (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym p q = legendreSym q p * (-1 : ℤ) ^ ((p / 2) * (q / 2)) := by
  have hpPrime : p.Prime := Fact.out
  have hqPrime : q.Prime := Fact.out
  have hpOdd : Odd p := hpPrime.odd_of_ne_two hp
  have hqOdd : Odd q := hqPrime.odd_of_ne_two hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpPrime hqPrime).mpr hpq
  have hqpUnit : IsUnit ((q : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop.symm
  have hpqUnit : IsUnit ((p : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop
  have hrec := zolotarev_sign_reciprocity p q hpOdd hqOdd hcop hqpUnit hpqUnit
  have hval := congrArg Units.val hrec
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
  rw [zolotarev_lemma p hp q hqpUnit, zolotarev_lemma q hq p hpqUnit] at hval
  have hsq : legendreSym q p * legendreSym q p = 1 := by
    have h1 := zolotarev_lemma q hq p hpqUnit
    rw [← h1, ← Units.val_mul, Int.units_mul_self, Units.val_one]
  calc
    legendreSym p q = (legendreSym p q * legendreSym q p) * legendreSym q p := by
      rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℤ) ^ ((p / 2) * (q / 2)) * legendreSym q p := by rw [hval]
    _ = legendreSym q p * (-1 : ℤ) ^ ((p / 2) * (q / 2)) := mul_comm _ _

/-- **Legendre's Law of Quadratic Reciprocity (symmetric product form)**:
`(q / p) * (p / q) = (-1) ^ ((p / 2) * (q / 2))`. -/
theorem quadratic_reciprocity_mul (p q : ℕ) [Fact p.Prime] [Fact q.Prime]
    (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym p q * legendreSym q p = (-1 : ℤ) ^ ((p / 2) * (q / 2)) := by
  have hpPrime : p.Prime := Fact.out
  have hqPrime : q.Prime := Fact.out
  have hpOdd : Odd p := hpPrime.odd_of_ne_two hp
  have hqOdd : Odd q := hqPrime.odd_of_ne_two hq
  have hcop : Nat.Coprime p q := (Nat.coprime_primes hpPrime hqPrime).mpr hpq
  have hqpUnit : IsUnit ((q : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop.symm
  have hpqUnit : IsUnit ((p : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop
  have hval := congrArg Units.val (zolotarev_sign_reciprocity p q hpOdd hqOdd hcop hqpUnit hpqUnit)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
  rwa [zolotarev_lemma p hp q hqpUnit, zolotarev_lemma q hq p hpqUnit] at hval

/-- **Jacobi Reciprocity** (via Zolotarev's permutation-sign reciprocity and `zolotarev_jacobi`):
for any coprime odd integers `p, q`,
`jacobiSym p q * jacobiSym q p = (-1) ^ ((p / 2) * (q / 2))`. -/
theorem jacobi_reciprocity (p q : ℕ) (hp : Odd p) (hq : Odd q) (hcop : Nat.Coprime p q) :
    jacobiSym p q * jacobiSym q p = (-1 : ℤ) ^ ((p / 2) * (q / 2)) := by
  have : NeZero p := ⟨hp.pos.ne'⟩
  have : NeZero q := ⟨hq.pos.ne'⟩
  have hqpUnit : IsUnit ((q : ℤ) : ZMod p) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop.symm
  have hpqUnit : IsUnit ((p : ℤ) : ZMod q) := by
    rw [Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact hcop
  have hval := congrArg Units.val (zolotarev_sign_reciprocity p q hp hq hcop hqpUnit hpqUnit)
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hval
  rw [zolotarev_jacobi p hp q hqpUnit, zolotarev_jacobi q hq p hpqUnit] at hval
  rw [mul_comm]
  exact hval

/-- First supplementary law for the Legendre symbol (via Zolotarev's sign of negation). -/
theorem legendre_at_neg_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have h1 : IsUnit ((-1 : ℤ) : ZMod p) := by simp
  rw [← zolotarev_lemma p hp (-1) h1, sign_mulPerm_neg_one p hpOdd h1]
  simp

/-- Second supplementary law for the Legendre symbol (via Zolotarev's sign of doubling). -/
theorem legendre_at_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    legendreSym p 2 = (-1 : ℤ) ^ ((p ^ 2 - 1) / 8) := by
  have hpOdd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  have h2 : IsUnit ((2 : ℤ) : ZMod p) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.symm (Nat.coprime_two_right.mpr hpOdd)
  rw [← zolotarev_lemma p hp 2 h2, sign_mulPerm_two p hpOdd h2]
  simp

/-- First supplementary law for the Jacobi symbol (via Zolotarev's sign of negation). -/
theorem jacobi_at_neg_one (n : ℕ) (hn : Odd n) :
    jacobiSym (-1) n = (-1 : ℤ) ^ (n / 2) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have h1 : IsUnit ((-1 : ℤ) : ZMod n) := by simp
  rw [← zolotarev_jacobi n hn (-1) h1, sign_mulPerm_neg_one n hn h1]
  simp

/-- Second supplementary law for the Jacobi symbol (via Zolotarev's sign of doubling). -/
theorem jacobi_at_two (n : ℕ) (hn : Odd n) :
    jacobiSym 2 n = (-1 : ℤ) ^ ((n ^ 2 - 1) / 8) := by
  have : NeZero n := ⟨hn.pos.ne'⟩
  have h2 : IsUnit ((2 : ℤ) : ZMod n) := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Int.cast_natCast, ZMod.isUnit_iff_coprime]
    exact Nat.Coprime.symm (Nat.coprime_two_right.mpr hn)
  rw [← zolotarev_jacobi n hn 2 h2, sign_mulPerm_two n hn h2]
  simp

end SovietLean.Zolotarev1872
