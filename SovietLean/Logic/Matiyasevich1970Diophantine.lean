module

public import Mathlib.Algebra.MvPolynomial.Variables
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.NumberTheory.Dioph
public import Mathlib.NumberTheory.PellMatiyasevic

/-!
# Matiyasevich (1970), *Enumerable sets are Diophantine*

Entry: `entries/logic/1970-matiyasevich-diophantine-sets/`.

Original: Ю. В. Матиясевич, «Диофантовость перечислимых множеств»,
*Доклады Академии наук СССР* 191 (1970), № 2, 279–282.
English translation: Yu. V. Matiyasevich, "Enumerable sets are Diophantine",
*Soviet Mathematics. Doklady* 11 (1970), no. 2, 354–358.

**The paper.** Building on the Davis–Putnam–Robinson (DPR) reduction of Hilbert's Tenth Problem,
which proved that every recursively enumerable set is Diophantine *provided* there exists a
Diophantine relation of exponential growth (Julia Robinson's hypothesis **JR**), Yu. V. Matiyasevich
closed the final gap by proving that the Fibonacci relation `v = F_{2u}` — and hence exponentiation
`z = x^y` — is Diophantine.

The paper's decisive arithmetic engine consists of its Fibonacci divisibility lemmas (Lemmas 1–10
in the 1970 *Doklady* note), culminating in **Matiyasevich's Square-Divisibility Lemma**:
$$
  F_m^2 \mid F_n \iff m \cdot F_m \mid n \qquad (m \neq 2),
$$
together with the polynomial characterization of consecutive Fibonacci pairs
`(v^2 - v u - u^2)^2 = 1`, the step-down congruence `F_{k m} ≡ k F_m F_{m+1}^{k-1} [MOD F_m^2]`,
and the exponential lower bound `2^n ≤ F_{2n+2}`. In combination with Pell-equation machinery
(Matiyasevich–Robinson), this establishes that Pell sequences, exponentiation `z = x^y`, Fibonacci
numbers `v = F_n`, binomial coefficients `c = C(n, k)`, and factorials `f = n!` are all
Diophantine.

**Formal version.**
1. We define `IsDiophantine` directly via genuine multivariate integer polynomials
   `P : MvPolynomial (Fin k ⊕ Fin m) ℤ`, prove its equivalence with equality of natural-number
   polynomials `P₁(x, y) = P₂(x, y)` (`isDiophantine_iff_nat_poly_eq`), prove its exact equivalence
   with Mathlib's `Dioph` predicate (`isDiophantine_iff_mathlib_dioph`), and establish the core
   closure properties (`and`, `or`, `exists`, `≤`, `<`, `∣`, `≡ [MOD]`) directly at the polynomial
   level.
2. We formalize Matiyasevich's 1970 Fibonacci lemmas from first principles on `Nat.fib`:
   Cassini's identity, the consecutive-pair polynomial characterization (`is_consec_fib_iff`),
   the addition formula, coprimality and GCD/divisibility, the step-down congruence modulo `F_m^2`
   (`fib_mul_mod_sq`), **Matiyasevich's Square-Divisibility Lemma** (`matiyasevich_fib_sq_dvd_iff`),
   and exponential growth (`fib_two_mul_ge`).
3. Bridging `IsDiophantine` to Mathlib's `Mathlib.NumberTheory.Dioph` and
   `Mathlib.NumberTheory.PellMatiyasevic` (originally formalized by Mario Carneiro), we deduce that
   the Pell sequence `pellX` / `pellY` and ternary exponentiation `z = x^y` (`exp_isDiophantine`)
   are `IsDiophantine`.
4. As Diophantine corollaries of `exp_isDiophantine`, we prove elementary exact arithmetic formulas
   and full Diophantine representability for Fibonacci numbers (`fib_isDiophantine`), binomial
   coefficients (`choose_isDiophantine`), and factorials (`factorial_isDiophantine`).

All results in this file are completely proved with zero `sorry` and only standard Lean axioms.
-/

@[expose] public section

namespace SovietLean.Matiyasevich1970

open MvPolynomial

/-! ### 1. Diophantine Relations via Genuine Polynomial Equations -/

/-- A `k`-ary relation `R` on `ℕ` is **Diophantine** if there exist `m : ℕ` and an integer
multivariate polynomial `P ∈ ℤ[X_0, ..., X_{k-1}, Y_0, ..., Y_{m-1}]` such that
`R x ↔ ∃ y : Fin m → ℕ, P(x, y) = 0`. -/
def IsDiophantine {k : ℕ} (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ (m : ℕ) (P : MvPolynomial (Fin k ⊕ Fin m) ℤ),
    ∀ x : Fin k → ℕ, R x ↔
      ∃ y : Fin m → ℕ,
        MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ))) P = 0

/-- Equivalent formulation over `ℕ`: `R x ↔ ∃ y, P₁(x, y) = P₂(x, y)` for two polynomials
`P₁, P₂ ∈ ℕ[X_0, ..., X_{k-1}, Y_0, ..., Y_{m-1}]` with nonnegative integer coefficients. -/
def IsDiophantineNat {k : ℕ} (R : (Fin k → ℕ) → Prop) : Prop :=
  ∃ (m : ℕ) (P₁ P₂ : MvPolynomial (Fin k ⊕ Fin m) ℕ),
    ∀ x : Fin k → ℕ, R x ↔
      ∃ y : Fin m → ℕ,
        MvPolynomial.eval (Sum.elim x y) P₁ = MvPolynomial.eval (Sum.elim x y) P₂

/-- Helper splitting any `P : MvPolynomial σ ℤ` into `P₁ - P₂` with `P₁, P₂ : MvPolynomial σ ℕ`. -/
private theorem mvPoly_int_eq_sub_nat {σ : Type*} (P : MvPolynomial σ ℤ) :
    ∃ P₁ P₂ : MvPolynomial σ ℕ,
      P = MvPolynomial.map (Nat.castRingHom ℤ) P₁ - MvPolynomial.map (Nat.castRingHom ℤ) P₂ := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    refine ⟨C a.toNat, C (-a).toNat, ?_⟩
    simp only [map_C, ← map_sub]
    congr 1
    change a = (a.toNat : ℤ) - ((-a).toNat : ℤ)
    omega
  | add p q hp hq =>
    rcases hp with ⟨p₁, p₂, rfl⟩
    rcases hq with ⟨q₁, q₂, rfl⟩
    refine ⟨p₁ + q₁, p₂ + q₂, ?_⟩
    simp only [map_add]
    ring
  | mul_X p i hp =>
    rcases hp with ⟨p₁, p₂, rfl⟩
    refine ⟨p₁ * X i, p₂ * X i, ?_⟩
    simp only [map_mul, map_X]
    ring

/-- **Equivalence of `ℤ`-polynomial and `ℕ`-polynomial Diophantine definitions.**
A relation is Diophantine via `P(x, y) = 0` over `ℤ` if and only if it is definable via
`P₁(x, y) = P₂(x, y)` for two polynomials `P₁, P₂` with natural-number coefficients. -/
theorem isDiophantine_iff_nat_poly_eq {k : ℕ} {R : (Fin k → ℕ) → Prop} :
    IsDiophantine R ↔ IsDiophantineNat R := by
  have hcast : ∀ {m : ℕ} (x : Fin k → ℕ) (y : Fin m → ℕ) (Q : MvPolynomial (Fin k ⊕ Fin m) ℕ),
      MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)))
        (MvPolynomial.map (Nat.castRingHom ℤ) Q) =
      ((MvPolynomial.eval (Sum.elim x y) Q : ℕ) : ℤ) := by
    intro m x y Q
    induction Q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p s hp =>
      cases s <;> simp [hp]
  constructor
  · rintro ⟨m, P, hP⟩
    rcases mvPoly_int_eq_sub_nat P with ⟨P₁, P₂, rfl⟩
    refine ⟨m, P₁, P₂, fun x => ?_⟩
    rw [hP x]
    refine exists_congr fun y => ?_
    simp only [map_sub, hcast, sub_eq_zero, Int.natCast_inj]
  · rintro ⟨m, P₁, P₂, hP⟩
    refine ⟨m, MvPolynomial.map (Nat.castRingHom ℤ) P₁ - MvPolynomial.map (Nat.castRingHom ℤ) P₂,
      fun x => ?_⟩
    rw [hP x]
    refine exists_congr fun y => ?_
    simp only [map_sub, hcast, sub_eq_zero, Int.natCast_inj]

/-- Extensionality for `IsDiophantine`. -/
theorem isDiophantine_ext {k : ℕ} {R₁ R₂ : (Fin k → ℕ) → Prop}
    (h : ∀ x, R₁ x ↔ R₂ x) (h₁ : IsDiophantine R₁) : IsDiophantine R₂ := by
  rcases h₁ with ⟨m, P, hP⟩
  exact ⟨m, P, fun x => (h x).symm.trans (hP x)⟩

/-- Any single polynomial equation `P(x) = 0` with no existential witnesses is Diophantine. -/
theorem isDiophantine_of_poly_zero {k : ℕ} (P : MvPolynomial (Fin k) ℤ) :
    IsDiophantine (fun x : Fin k → ℕ => MvPolynomial.eval (fun i => (x i : ℤ)) P = 0) := by
  refine ⟨0, MvPolynomial.rename Sum.inl P, fun x => ?_⟩
  simp only [MvPolynomial.eval_rename]
  have hcomp : Sum.elim (fun i => (x i : ℤ)) (fun j : Fin 0 => ((Fin.elim0 j : ℕ) : ℤ)) ∘ Sum.inl =
      fun i => (x i : ℤ) := rfl
  constructor
  · intro h
    exact ⟨Fin.elim0, by simpa [Function.comp_def] using h⟩
  · rintro ⟨y, hy⟩
    simpa [Function.comp_def] using hy

/-- **Conjunction of Diophantine relations is Diophantine** (via sum of squares `P₁² + P₂² = 0`). -/
theorem isDiophantine_and {k : ℕ} {R₁ R₂ : (Fin k → ℕ) → Prop}
    (h₁ : IsDiophantine R₁) (h₂ : IsDiophantine R₂) :
    IsDiophantine (fun x => R₁ x ∧ R₂ x) := by
  rcases h₁ with ⟨m₁, P₁, hP₁⟩
  rcases h₂ with ⟨m₂, P₂, hP₂⟩
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let f₁ : Fin k ⊕ Fin m₁ → Fin k ⊕ Fin (m₁ + m₂) :=
    Sum.map id (fun j => e (Sum.inl j))
  let f₂ : Fin k ⊕ Fin m₂ → Fin k ⊕ Fin (m₁ + m₂) :=
    Sum.map id (fun j => e (Sum.inr j))
  refine ⟨m₁ + m₂, (MvPolynomial.rename f₁ P₁) ^ 2 + (MvPolynomial.rename f₂ P₂) ^ 2, fun x => ?_⟩
  dsimp only
  rw [hP₁ x, hP₂ x]
  constructor
  · rintro ⟨⟨y₁, hy₁⟩, ⟨y₂, hy₂⟩⟩
    refine ⟨fun j => Sum.elim y₁ y₂ (e.symm j), ?_⟩
    simp only [map_add, map_pow, MvPolynomial.eval_rename]
    have hc₁ : Sum.elim (fun i => (x i : ℤ)) (fun j => ((Sum.elim y₁ y₂ (e.symm j) : ℕ) : ℤ)) ∘ f₁ =
        Sum.elim (fun i => (x i : ℤ)) (fun j => (y₁ j : ℤ)) := by
      ext s; cases s <;> simp [f₁]
    have hc₂ : Sum.elim (fun i => (x i : ℤ)) (fun j => ((Sum.elim y₁ y₂ (e.symm j) : ℕ) : ℤ)) ∘ f₂ =
        Sum.elim (fun i => (x i : ℤ)) (fun j => (y₂ j : ℤ)) := by
      ext s; cases s <;> simp [f₂]
    rw [hc₁, hc₂, hy₁, hy₂]
    norm_num
  · rintro ⟨y, hy⟩
    simp only [map_add, map_pow, MvPolynomial.eval_rename] at hy
    have hsq1 : 0 ≤ (MvPolynomial.eval
        (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₁) P₁) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (MvPolynomial.eval
        (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₂) P₂) ^ 2 := sq_nonneg _
    have hzero1 : MvPolynomial.eval
        (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₁) P₁ = 0 := by
      nlinarith
    have hzero2 : MvPolynomial.eval
        (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₂) P₂ = 0 := by
      nlinarith
    have hc₁ : Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₁ =
        Sum.elim (fun i => (x i : ℤ)) (fun j => (y (e (Sum.inl j)) : ℤ)) := by
      ext s; cases s <;> rfl
    have hc₂ : Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₂ =
        Sum.elim (fun i => (x i : ℤ)) (fun j => (y (e (Sum.inr j)) : ℤ)) := by
      ext s; cases s <;> rfl
    exact ⟨⟨fun j => y (e (Sum.inl j)), by rwa [← hc₁]⟩,
      ⟨fun j => y (e (Sum.inr j)), by rwa [← hc₂]⟩⟩

/-- **Disjunction of Diophantine relations is Diophantine** (via product `P₁ * P₂ = 0`). -/
theorem isDiophantine_or {k : ℕ} {R₁ R₂ : (Fin k → ℕ) → Prop}
    (h₁ : IsDiophantine R₁) (h₂ : IsDiophantine R₂) :
    IsDiophantine (fun x => R₁ x ∨ R₂ x) := by
  rcases h₁ with ⟨m₁, P₁, hP₁⟩
  rcases h₂ with ⟨m₂, P₂, hP₂⟩
  let e : Fin m₁ ⊕ Fin m₂ ≃ Fin (m₁ + m₂) := finSumFinEquiv
  let f₁ : Fin k ⊕ Fin m₁ → Fin k ⊕ Fin (m₁ + m₂) :=
    Sum.map id (fun j => e (Sum.inl j))
  let f₂ : Fin k ⊕ Fin m₂ → Fin k ⊕ Fin (m₁ + m₂) :=
    Sum.map id (fun j => e (Sum.inr j))
  refine ⟨m₁ + m₂, MvPolynomial.rename f₁ P₁ * MvPolynomial.rename f₂ P₂, fun x => ?_⟩
  dsimp only
  rw [hP₁ x, hP₂ x]
  constructor
  · rintro (⟨y₁, hy₁⟩ | ⟨y₂, hy₂⟩)
    · refine ⟨fun j => Sum.elim y₁ (fun _ => 0) (e.symm j), ?_⟩
      simp only [map_mul, MvPolynomial.eval_rename]
      have hc₁ : Sum.elim (fun i => (x i : ℤ))
          (fun j => ((Sum.elim y₁ (fun _ => 0) (e.symm j) : ℕ) : ℤ)) ∘ f₁ =
          Sum.elim (fun i => (x i : ℤ)) (fun j => (y₁ j : ℤ)) := by
        ext s; cases s <;> simp [f₁]
      rw [hc₁, hy₁, zero_mul]
    · refine ⟨fun j => Sum.elim (fun _ => 0) y₂ (e.symm j), ?_⟩
      simp only [map_mul, MvPolynomial.eval_rename]
      have hc₂ : Sum.elim (fun i => (x i : ℤ))
          (fun j => ((Sum.elim (fun _ => 0) y₂ (e.symm j) : ℕ) : ℤ)) ∘ f₂ =
          Sum.elim (fun i => (x i : ℤ)) (fun j => (y₂ j : ℤ)) := by
        ext s; cases s <;> simp [f₂]
      rw [hc₂, hy₂, mul_zero]
  · rintro ⟨y, hy⟩
    simp only [map_mul, MvPolynomial.eval_rename, mul_eq_zero] at hy
    rcases hy with hzero1 | hzero2
    · left
      refine ⟨fun j => y (e (Sum.inl j)), ?_⟩
      have hc₁ : Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₁ =
          Sum.elim (fun i => (x i : ℤ)) (fun j => (y (e (Sum.inl j)) : ℤ)) := by
        ext s; cases s <;> rfl
      rwa [← hc₁]
    · right
      refine ⟨fun j => y (e (Sum.inr j)), ?_⟩
      have hc₂ : Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f₂ =
          Sum.elim (fun i => (x i : ℤ)) (fun j => (y (e (Sum.inr j)) : ℤ)) := by
        ext s; cases s <;> rfl
      rwa [← hc₂]

/-- **Existential projection of a Diophantine relation is Diophantine.** -/
theorem isDiophantine_exists {k : ℕ} {R : (Fin (k + 1) → ℕ) → Prop}
    (h : IsDiophantine R) :
    IsDiophantine (fun x : Fin k → ℕ => ∃ z : ℕ, R (Fin.cons z x)) := by
  rcases h with ⟨m, P, hP⟩
  let f : Fin (k + 1) ⊕ Fin m → Fin k ⊕ Fin (m + 1) :=
    Sum.elim (Fin.cases (Sum.inr 0) (fun i => Sum.inl i)) (fun j => Sum.inr j.succ)
  refine ⟨m + 1, MvPolynomial.rename f P, fun x => ?_⟩
  constructor
  · rintro ⟨z, hz⟩
    rw [hP] at hz
    rcases hz with ⟨y, hy⟩
    refine ⟨Fin.cons z y, ?_⟩
    rw [MvPolynomial.eval_rename]
    have hc : Sum.elim (fun i => (x i : ℤ)) (fun j => ((Fin.cons z y : Fin (m + 1) → ℕ) j : ℤ)) ∘ f =
        Sum.elim (fun i => ((Fin.cons z x : Fin (k + 1) → ℕ) i : ℤ)) (fun j => (y j : ℤ)) := by
      ext s
      cases s with
      | inl i =>
        refine Fin.cases ?_ ?_ i <;> simp [f]
      | inr j => simp [f]
    rwa [hc]
  · rintro ⟨y, hy⟩
    rw [MvPolynomial.eval_rename] at hy
    refine ⟨y 0, (hP _).mpr ⟨fun j => y j.succ, ?_⟩⟩
    have hc : Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ f =
        Sum.elim (fun i => ((Fin.cons (y 0) x : Fin (k + 1) → ℕ) i : ℤ))
          (fun j => (y j.succ : ℤ)) := by
      ext s
      cases s with
      | inl i =>
        refine Fin.cases ?_ ?_ i <;> simp [f]
      | inr j => simp [f]
    rwa [← hc]

/-- Reindexing (variable substitution / permutation / contraction) preserves `IsDiophantine`. -/
theorem isDiophantine_reindex {k₁ k₂ : ℕ} (σ : Fin k₁ → Fin k₂) {R : (Fin k₁ → ℕ) → Prop}
    (h : IsDiophantine R) :
    IsDiophantine (fun x : Fin k₂ → ℕ => R (x ∘ σ)) := by
  rcases h with ⟨m, P, hP⟩
  refine ⟨m, MvPolynomial.rename (Sum.map σ id) P, fun x => ?_⟩
  dsimp only
  rw [hP (x ∘ σ)]
  refine exists_congr fun y => ?_
  rw [MvPolynomial.eval_rename]
  have hc : Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) ∘ Sum.map σ id =
      Sum.elim (fun i => ((x ∘ σ) i : ℤ)) (fun j => (y j : ℤ)) := by
    ext s; cases s <;> rfl
  rw [hc]

/-- Equality `x i = x j` is Diophantine. -/
theorem isDiophantine_eq {k : ℕ} (i j : Fin k) :
    IsDiophantine (fun x : Fin k → ℕ => x i = x j) := by
  refine ⟨0, X (Sum.inl i) - X (Sum.inl j), fun x => ?_⟩
  simp only [map_sub, eval_X, Sum.elim_inl, sub_eq_zero, Int.natCast_inj, exists_const]

/-- Ordering `x i ≤ x j` is Diophantine (`∃ z : ℕ, x i + z = x j`). -/
theorem isDiophantine_le {k : ℕ} (i j : Fin k) :
    IsDiophantine (fun x : Fin k → ℕ => x i ≤ x j) := by
  refine ⟨1, X (Sum.inl i) + X (Sum.inr 0) - X (Sum.inl j), fun x => ?_⟩
  constructor
  · intro h
    refine ⟨fun _ => x j - x i, ?_⟩
    simp only [map_sub, map_add, eval_X, Sum.elim_inl, Sum.elim_inr]
    omega
  · rintro ⟨y, hy⟩
    simp only [map_sub, map_add, eval_X, Sum.elim_inl, Sum.elim_inr] at hy
    omega

/-- Strict ordering `x i < x j` is Diophantine (`∃ z : ℕ, x i + z + 1 = x j`). -/
theorem isDiophantine_lt {k : ℕ} (i j : Fin k) :
    IsDiophantine (fun x : Fin k → ℕ => x i < x j) := by
  refine ⟨1, X (Sum.inl i) + X (Sum.inr 0) + 1 - X (Sum.inl j), fun x => ?_⟩
  constructor
  · intro h
    refine ⟨fun _ => x j - x i - 1, ?_⟩
    simp only [map_sub, map_add, map_one, eval_X, Sum.elim_inl, Sum.elim_inr]
    omega
  · rintro ⟨y, hy⟩
    simp only [map_sub, map_add, map_one, eval_X, Sum.elim_inl, Sum.elim_inr] at hy
    omega

/-- Divisibility `x i ∣ x j` is Diophantine (`∃ z : ℕ, x j = x i * z`). -/
theorem isDiophantine_dvd {k : ℕ} (i j : Fin k) :
    IsDiophantine (fun x : Fin k → ℕ => x i ∣ x j) := by
  refine ⟨1, X (Sum.inl j) - X (Sum.inl i) * X (Sum.inr 0), fun x => ?_⟩
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨fun _ => q, ?_⟩
    simp only [map_sub, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, hq, Nat.cast_mul, sub_self]
  · rintro ⟨y, hy⟩
    simp only [map_sub, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at hy
    refine ⟨y 0, ?_⟩
    exact_mod_cast hy

/-- Congruence `x i ≡ x j [MOD x r]` is Diophantine via the single equation
`(x_i - x_j)^2 - (x_r * z)^2 = 0`. -/
theorem isDiophantine_modEq {k : ℕ} (i j r : Fin k) :
    IsDiophantine (fun x : Fin k → ℕ => x i ≡ x j [MOD x r]) := by
  refine ⟨1, (X (Sum.inl i) - X (Sum.inl j)) ^ 2 - (X (Sum.inl r) * X (Sum.inr 0)) ^ 2, fun x => ?_⟩
  constructor
  · intro h
    have hdvd : ((x r : ℤ)) ∣ (x i : ℤ) - (x j : ℤ) :=
      Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr h).symm
    rcases hdvd with ⟨q, hq⟩
    refine ⟨fun _ => q.natAbs, ?_⟩
    simp only [map_sub, map_pow, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr]
    rw [hq, mul_pow, mul_pow, Int.natAbs_sq, sub_self]
  · rintro ⟨y, hy⟩
    simp only [map_sub, map_pow, map_mul, eval_X, Sum.elim_inl, Sum.elim_inr, sub_eq_zero] at hy
    have hsq : (x i : ℤ) - (x j : ℤ) = (x r : ℤ) * (y 0 : ℤ) ∨
        (x i : ℤ) - (x j : ℤ) = -((x r : ℤ) * (y 0 : ℤ)) :=
      sq_eq_sq_iff_eq_or_eq_neg.mp hy
    have hdvd : (x r : ℤ) ∣ (x j : ℤ) - (x i : ℤ) := by
      rcases hsq with h1 | h2
      · exact ⟨-(y 0 : ℤ), by linarith⟩
      · exact ⟨(y 0 : ℤ), by linarith⟩
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)

/-! #### Bridge between `IsDiophantine` (`MvPolynomial`) and Mathlib's `Dioph` -/

/-- Every `MvPolynomial σ ℤ` evaluates to a function satisfying Mathlib's `IsPoly`. -/
private theorem isPoly_of_mvPolynomial {σ : Type*} (P : MvPolynomial σ ℤ) :
    IsPoly (fun v : σ → ℕ => MvPolynomial.eval (fun i => (v i : ℤ)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simpa only [eval_C] using IsPoly.const a
  | add p q hp hq =>
    have hneg : IsPoly (fun v : σ → ℕ => -MvPolynomial.eval (fun i => (v i : ℤ)) q) := by
      simpa only [zero_sub] using IsPoly.sub (IsPoly.const 0) hq
    simpa only [map_add, sub_neg_eq_add] using IsPoly.sub hp hneg
  | mul_X p i hp =>
    simpa only [map_mul, eval_X] using IsPoly.mul hp (IsPoly.proj i)

/-- Every function satisfying Mathlib's `IsPoly` is represented by an `MvPolynomial σ ℤ`. -/
private theorem exists_mvPolynomial_of_isPoly {σ : Type*} {f : (σ → ℕ) → ℤ} (hf : IsPoly f) :
    ∃ P : MvPolynomial σ ℤ, ∀ v : σ → ℕ, MvPolynomial.eval (fun i => (v i : ℤ)) P = f v := by
  induction hf with
  | proj i => exact ⟨X i, fun v => by simp⟩
  | const n => exact ⟨C n, fun v => by simp⟩
  | sub _ _ ih1 ih2 =>
    rcases ih1 with ⟨P, hP⟩
    rcases ih2 with ⟨Q, hQ⟩
    exact ⟨P - Q, fun v => by simp [hP, hQ]⟩
  | mul _ _ ih1 ih2 =>
    rcases ih1 with ⟨P, hP⟩
    rcases ih2 with ⟨Q, hQ⟩
    exact ⟨P * Q, fun v => by simp [hP, hQ]⟩

/-- **Exact equivalence between `IsDiophantine` (explicit `MvPolynomial (Fin k ⊕ Fin m) ℤ`) and
Mathlib's `Dioph`.** Even though `Dioph` quantifies over an arbitrary witness index type `β`, any
polynomial depends on only finitely many variables `P.vars`, which collapse to `Fin m`. -/
theorem isDiophantine_iff_mathlib_dioph {k : ℕ} {R : (Fin k → ℕ) → Prop} :
    IsDiophantine R ↔ Dioph {x : Fin k → ℕ | R x} := by
  constructor
  · rintro ⟨m, P, hP⟩
    refine ⟨Fin m, ⟨fun v => MvPolynomial.eval (fun s => (v s : ℤ)) P, isPoly_of_mvPolynomial P⟩,
      fun x => ?_⟩
    change R x ↔ ∃ y : Fin m → ℕ,
      MvPolynomial.eval (fun s => ((Sum.elim x y s : ℕ) : ℤ)) P = 0
    rw [hP x]
    refine exists_congr fun y => ?_
    have hcomp : (fun s => ((Sum.elim x y s : ℕ) : ℤ)) =
        Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)) := by
      ext s; cases s <;> rfl
    rw [hcomp]
  · rintro ⟨β, ⟨f, hf⟩, hS⟩
    classical
    rcases exists_mvPolynomial_of_isPoly hf with ⟨P, hP⟩
    let S : Finset β := P.vars.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)
    let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    let subst : Fin k ⊕ β → MvPolynomial (Fin k ⊕ Fin S.card) ℤ :=
      Sum.elim (fun i => X (Sum.inl i))
        (fun b => if hb : b ∈ S then X (Sum.inr (e ⟨b, hb⟩)) else 0)
    let Q : MvPolynomial (Fin k ⊕ Fin S.card) ℤ := MvPolynomial.eval₂ C subst P
    refine ⟨S.card, Q, fun x => ?_⟩
    have hSx : R x ↔ ∃ t : β → ℕ, f (Sum.elim x t) = 0 := hS x
    rw [hSx]
    constructor
    · rintro ⟨t, ht⟩
      refine ⟨fun j => t (e.symm j).1, ?_⟩
      have heval : MvPolynomial.eval
          (Sum.elim (fun i => (x i : ℤ)) (fun j => (t (e.symm j).1 : ℤ))) Q =
          MvPolynomial.eval (fun s => ((Sum.elim x t s : ℕ) : ℤ)) P := by
        dsimp only [Q]
        rw [MvPolynomial.hom_eval₂ P C
          (MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (t (e.symm j).1 : ℤ)))) subst]
        have hC : (MvPolynomial.eval
            (Sum.elim (fun i => (x i : ℤ)) (fun j => (t (e.symm j).1 : ℤ)))).comp C =
            RingHom.id ℤ := by
          ext; simp
        rw [hC]
        apply MvPolynomial.eval₂_congr (RingHom.id ℤ)
        intro s c hsc hc
        have hs : s ∈ P.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨c, MvPolynomial.mem_support_iff.mpr hc, hsc⟩
        cases s with
        | inl i => simp [subst]
        | inr b =>
          have hb : b ∈ S := Finset.mem_preimage.mpr hs
          simp [subst, hb]
      rw [heval, hP, ht]
    · rintro ⟨y, hy⟩
      let t : β → ℕ := fun b => if hb : b ∈ S then y (e ⟨b, hb⟩) else 0
      refine ⟨t, ?_⟩
      rw [← hP]
      have heval : MvPolynomial.eval (fun s => ((Sum.elim x t s : ℕ) : ℤ)) P =
          MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ))) Q := by
        dsimp only [Q]
        rw [MvPolynomial.hom_eval₂ P C
          (MvPolynomial.eval (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)))) subst]
        have hC : (MvPolynomial.eval
            (Sum.elim (fun i => (x i : ℤ)) (fun j => (y j : ℤ)))).comp C =
            RingHom.id ℤ := by
          ext; simp
        rw [hC]
        apply MvPolynomial.eval₂_congr (RingHom.id ℤ)
        intro s c hsc hc
        have hs : s ∈ P.vars := by
          rw [MvPolynomial.mem_vars_iff_mem_support]
          exact ⟨c, MvPolynomial.mem_support_iff.mpr hc, hsc⟩
        cases s with
        | inl i => simp [subst]
        | inr b =>
          have hb : b ∈ S := Finset.mem_preimage.mpr hs
          simp [subst, t, hb]
      rw [heval, hy]

/-! ### 2. Matiyasevich's 1970 Fibonacci Lemmas (Doklady AN SSSR 191, Lemmas 1–10) -/

/-- **Cassini's identity** (Matiyasevich 1970, Lemma 1):
for every `n ≥ 1`, `F_{n+1} F_{n-1} - F_n^2 = (-1)^n`. -/
theorem fib_cassini (n : ℕ) (hn : 1 ≤ n) :
    (Nat.fib (n + 1) : ℤ) * (Nat.fib (n - 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1) ^ n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero =>
    norm_num [Nat.fib_zero, Nat.fib_one, Nat.fib_two]
  | succ k ih =>
    have h1 : Nat.fib (k + 1 + 1 + 1) = Nat.fib (k + 1) + Nat.fib (k + 1 + 1) :=
      Nat.fib_add_two
    have h2 : Nat.fib (k + 1 + 1) = Nat.fib k + Nat.fib (k + 1) :=
      Nat.fib_add_two
    simp only [Nat.add_sub_cancel] at ih ⊢
    push_cast [h1] at *
    have h2' : (Nat.fib (k + 1 + 1) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast h2
    calc
      ((Nat.fib (k + 1) : ℤ) + (Nat.fib (k + 1 + 1) : ℤ)) * (Nat.fib (k + 1) : ℤ) -
          (Nat.fib (k + 1 + 1) : ℤ) ^ 2
        = (Nat.fib (k + 1) : ℤ) ^ 2 -
            (Nat.fib (k + 1 + 1) : ℤ) * ((Nat.fib (k + 1 + 1) : ℤ) - (Nat.fib (k + 1) : ℤ)) := by
            ring
      _ = -((Nat.fib (k + 1 + 1) : ℤ) * (Nat.fib k : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2) := by
            rw [h2']; ring
      _ = -((-1 : ℤ) ^ (k + 1)) := by rw [ih]
      _ = (-1 : ℤ) ^ (k + 1 + 1) := by ring

/-- Quadratic Fibonacci identity: for all `n : ℕ`,
`F_{n+1}^2 - F_{n+1} F_n - F_n^2 = (-1)^n`. -/
theorem fib_sq_sub_eq_neg_one_pow (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) * (Nat.fib n : ℤ) - (Nat.fib n : ℤ) ^ 2 =
      (-1) ^ n := by
  cases n with
  | zero => norm_num [Nat.fib_zero, Nat.fib_one]
  | succ k =>
    have hc := fib_cassini (k + 1) (Nat.succ_pos k)
    have hadd : (Nat.fib (k + 1 + 1) : ℤ) = (Nat.fib k : ℤ) + (Nat.fib (k + 1) : ℤ) := by
      exact_mod_cast Nat.fib_add_two (n := k)
    simp only [Nat.add_sub_cancel] at hc
    linarith [show (Nat.fib (k + 1 + 1) : ℤ) ^ 2 -
        (Nat.fib (k + 1 + 1) : ℤ) * (Nat.fib (k + 1) : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2 =
        (Nat.fib (k + 1 + 1) : ℤ) * (Nat.fib k : ℤ) - (Nat.fib (k + 1) : ℤ) ^ 2 by
      rw [hadd]; ring]

/-- Squared quadratic Fibonacci identity: `(F_{n+1}^2 - F_{n+1} F_n - F_n^2)^2 = 1`. -/
theorem fib_sq_sub_eq_pm_one (n : ℕ) :
    ((Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib (n + 1) : ℤ) * (Nat.fib n : ℤ) -
      (Nat.fib n : ℤ) ^ 2) ^ 2 = 1 := by
  rw [fib_sq_sub_eq_neg_one_pow, ← pow_mul, mul_comm, pow_mul]
  norm_num

/-- **Matiyasevich's characterization of consecutive Fibonacci pairs:**
For `u, v : ℕ`, `u ≤ v` and `(v^2 - v u - u^2)^2 = 1` hold if and only if
`(u, v) = (F_n, F_{n+1})` for some `n : ℕ`. -/
theorem is_consec_fib_iff (u v : ℕ) :
    u ≤ v ∧ ((v : ℤ) ^ 2 - (v : ℤ) * (u : ℤ) - (u : ℤ) ^ 2) ^ 2 = 1 ↔
      ∃ n : ℕ, u = Nat.fib n ∧ v = Nat.fib (n + 1) := by
  constructor
  · rintro ⟨huv, heq⟩
    induction hsum : u + v using Nat.strong_induction_on generalizing u v with
    | h s ih =>
      by_cases hu0 : u = 0
      · subst hu0
        have hv : v = 1 := by
          have : (v : ℤ) ^ 4 = 1 := by
            have h0 : ((v : ℤ) ^ 2 - (v : ℤ) * 0 - 0 ^ 2) ^ 2 = (v : ℤ) ^ 4 := by ring
            rw [Nat.cast_zero] at heq
            linarith
          have hv1 : (v : ℤ) ^ 2 = 1 := by nlinarith
          have hv2 : (v : ℤ) = 1 := by nlinarith
          exact_mod_cast hv2
        exact ⟨0, rfl, by simp [hv]⟩
      · by_cases hEq : u = v
        · subst hEq
          have hu : u = 1 := by
            have : (u : ℤ) ^ 4 = 1 := by
              have hsimp : (u : ℤ) ^ 2 - (u : ℤ) * (u : ℤ) - (u : ℤ) ^ 2 = -((u : ℤ) ^ 2) := by
                ring
              rw [hsimp, neg_sq] at heq
              nlinarith
            have hu1 : (u : ℤ) ^ 2 = 1 := by nlinarith
            have hu2 : (u : ℤ) = 1 := by nlinarith
            exact_mod_cast hu2
          exact ⟨1, by simp [hu], by simp [hu]⟩
        · have hlt : u < v := Nat.lt_of_le_of_ne huv hEq
          have hu_pos : 1 ≤ u := Nat.pos_of_ne_zero hu0
          have hv_le : v ≤ 2 * u := by
            by_contra hgt
            push Not at hgt
            have h1 : (2 : ℤ) * (u : ℤ) + 1 ≤ (v : ℤ) := by exact_mod_cast hgt
            have h2 : (1 : ℤ) ≤ (u : ℤ) := by exact_mod_cast hu_pos
            have hpos : (2 : ℤ) ≤ (v : ℤ) ^ 2 - (v : ℤ) * (u : ℤ) - (u : ℤ) ^ 2 := by
              nlinarith
            nlinarith
          let u' := v - u
          let v' := u
          have hu'v' : u' ≤ v' := by omega
          have hsum' : u' + v' < s := by omega
          have heq' : ((v' : ℤ) ^ 2 - (v' : ℤ) * (u' : ℤ) - (u' : ℤ) ^ 2) ^ 2 = 1 := by
            have hcast : (u' : ℤ) = (v : ℤ) - (u : ℤ) := by
              dsimp only [u']; omega
            have hneg : (v' : ℤ) ^ 2 - (v' : ℤ) * (u' : ℤ) - (u' : ℤ) ^ 2 =
                -((v : ℤ) ^ 2 - (v : ℤ) * (u : ℤ) - (u : ℤ) ^ 2) := by
              dsimp only [v']; rw [hcast]; ring
            rw [hneg, neg_sq, heq]
          obtain ⟨n, hn1, hn2⟩ := ih (u' + v') hsum' u' v' hu'v' heq' rfl
          refine ⟨n + 1, hn2, ?_⟩
          have hv_eq : v = u' + v' := by omega
          rw [hv_eq, hn1, hn2, Nat.fib_add_two]
  · rintro ⟨n, rfl, rfl⟩
    exact ⟨Nat.fib_mono (Nat.le_succ n), fib_sq_sub_eq_pm_one n⟩

/-- The binary relation "`(u, v)` is a consecutive Fibonacci pair `(F_n, F_{n+1})`" is
Diophantine. -/
theorem consec_fib_isDiophantine :
    IsDiophantine (fun x : Fin 2 → ℕ => ∃ n : ℕ, x 0 = Nat.fib n ∧ x 1 = Nat.fib (n + 1)) := by
  refine isDiophantine_ext (fun x => is_consec_fib_iff (x 0) (x 1)) ?_
  apply isDiophantine_and (isDiophantine_le 0 1)
  exact isDiophantine_of_poly_zero
    (((X 1 : MvPolynomial (Fin 2) ℤ) ^ 2 - X 1 * X 0 - X 0 ^ 2) ^ 2 - 1) |>
    isDiophantine_ext (fun x => by simp [sub_eq_zero])

/-- **Fibonacci addition formula** (Matiyasevich 1970, Lemma 2):
for `m ≥ 1` and all `n : ℕ`, `F_{m + n} = F_m F_{n+1} + F_{m-1} F_n`. -/
theorem fib_add_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Nat.fib (m + n) = Nat.fib m * Nat.fib (n + 1) + Nat.fib (m - 1) * Nat.fib n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h : k + 1 + n = k + n + 1 := by omega
  rw [h, Nat.fib_add k n, Nat.add_sub_cancel]
  ring

/-- Consecutive Fibonacci numbers are coprime: `gcd(F_n, F_{n+1}) = 1`. -/
theorem fib_coprime_succ (n : ℕ) : Nat.Coprime (Nat.fib n) (Nat.fib (n + 1)) :=
  Nat.fib_coprime_fib_succ n

/-- Strong divisibility / GCD theorem for Fibonacci numbers: `gcd(F_m, F_n) = F_{gcd(m, n)}`. -/
theorem fib_gcd_eq (m n : ℕ) : Nat.gcd (Nat.fib m) (Nat.fib n) = Nat.fib (Nat.gcd m n) :=
  (Nat.fib_gcd m n).symm

/-- Strict monotonicity of `Nat.fib` on indices `≥ 2`. -/
private theorem fib_lt_fib_of_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    Nat.fib a < Nat.fib b := by
  induction hab with
  | refl => exact Nat.fib_lt_fib_succ ha
  | step h ih => exact lt_trans ih (Nat.fib_lt_fib_succ (le_trans ha (le_of_lt h)))

/-- **Fibonacci divisibility characterization** (Matiyasevich 1970, Lemma 3):
for every `m ≠ 2` (in particular every `m ≥ 3`), `F_m ∣ F_n ↔ m ∣ n`. -/
theorem fib_dvd_fib_iff {m : ℕ} (hm : m ≠ 2) (n : ℕ) :
    Nat.fib m ∣ Nat.fib n ↔ m ∣ n := by
  constructor
  · intro hdvd
    rcases m with _ | _ | _ | k
    · simp only [Nat.fib_zero, zero_dvd_iff] at hdvd ⊢
      by_contra hn
      exact (Nat.fib_pos.mpr (Nat.pos_of_ne_zero hn)).ne' hdvd
    · exact one_dvd n
    · exact (hm rfl).elim
    · have hg : Nat.fib (Nat.gcd (k + 3) n) = Nat.fib (k + 3) := by
        rw [Nat.fib_gcd, Nat.gcd_eq_left hdvd]
      have hle : Nat.gcd (k + 3) n ≤ k + 3 := Nat.gcd_le_left n (by omega)
      have heq : Nat.gcd (k + 3) n = k + 3 := by
        by_contra hne
        have hlt : Nat.gcd (k + 3) n < k + 3 := lt_of_le_of_ne hle hne
        by_cases hge2 : 2 ≤ Nat.gcd (k + 3) n
        · exact (fib_lt_fib_of_lt hge2 hlt).ne hg
        · have hle1 : Nat.fib (Nat.gcd (k + 3) n) ≤ 1 := by
            have : Nat.gcd (k + 3) n ≤ 1 := by omega
            calc Nat.fib (Nat.gcd (k + 3) n) ≤ Nat.fib 1 := Nat.fib_mono this
              _ = 1 := Nat.fib_one
          have hge2' : 2 ≤ Nat.fib (k + 3) := by
            calc 2 = Nat.fib 3 := rfl
              _ ≤ Nat.fib (k + 3) := Nat.fib_mono (by omega)
          omega
      rw [← heq]
      exact Nat.gcd_dvd_right (k + 3) n
  · exact fun h => Nat.fib_dvd m n h

/-- Auxiliary congruence: `F_{k m + 1} ≡ F_{m + 1}^k [MOD F_m]`. -/
theorem fib_mul_add_one_mod (m k : ℕ) :
    Nat.fib (k * m + 1) ≡ Nat.fib (m + 1) ^ k [MOD Nat.fib m] := by
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have hidx : (k + 1) * m + 1 = k * m + m + 1 := by ring
    rw [hidx, Nat.fib_add (k * m) m, pow_succ]
    have hdvd : Nat.fib m ∣ Nat.fib (k * m) * Nat.fib m := dvd_mul_left _ _
    have h0 : Nat.fib (k * m) * Nat.fib m ≡ 0 [MOD Nat.fib m] :=
      Nat.modEq_zero_iff_dvd.mpr hdvd
    simpa [Nat.zero_add] using h0.add (ih.mul_right (Nat.fib (m + 1)))

/-- **Matiyasevich's step-down congruence modulo `F_m^2`** (1970, Lemma 5):
for `m ≥ 1` and `k ≥ 1`,
`F_{k m} ≡ k * F_m * F_{m + 1}^{k - 1} [MOD F_m^2]`. -/
theorem fib_mul_mod_sq {m : ℕ} (hm : 1 ≤ m) {k : ℕ} (hk : 1 ≤ k) :
    Nat.fib (k * m) ≡ k * Nat.fib m * Nat.fib (m + 1) ^ (k - 1) [MOD Nat.fib m ^ 2] := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [← Int.natCast_modEq_iff]
  induction r with
  | zero =>
    simp [Int.ModEq]
  | succ r ih =>
    have hstep : (r + 1 + 1) * m = (r + 1) * m + m := by ring
    have hpos : 1 ≤ (r + 1) * m := Nat.mul_pos (Nat.succ_pos r) hm
    rw [hstep, fib_add_eq hpos]
    have hsub : (Nat.fib ((r + 1) * m - 1) : ℤ) =
        (Nat.fib ((r + 1) * m + 1) : ℤ) - (Nat.fib ((r + 1) * m) : ℤ) := by
      obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le' hpos
      have hfib : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := Nat.fib_add_two
      have h1 : (r + 1) * m - 1 = t := by omega
      have h2 : (r + 1) * m + 1 = t + 2 := by omega
      rw [h1, h2, ht]
      have : (Nat.fib (t + 2) : ℤ) = (Nat.fib t : ℤ) + (Nat.fib (t + 1) : ℤ) := by
        exact_mod_cast hfib
      linarith
    have hmod1 : (Nat.fib ((r + 1) * m + 1) : ℤ) ≡
        ((Nat.fib (m + 1) ^ (r + 1) : ℕ) : ℤ) [ZMOD (Nat.fib m : ℤ)] :=
      Int.natCast_modEq_iff.mpr (fib_mul_add_one_mod m (r + 1))
    have hterm2 : (Nat.fib ((r + 1) * m + 1) : ℤ) * (Nat.fib m : ℤ) ≡
        ((Nat.fib (m + 1) ^ (r + 1) : ℕ) : ℤ) * (Nat.fib m : ℤ) [ZMOD ((Nat.fib m ^ 2 : ℕ) : ℤ)] := by
      rcases Int.modEq_iff_dvd.mp hmod1 with ⟨q, hq⟩
      rw [Int.modEq_iff_dvd]
      refine ⟨q, ?_⟩
      push_cast at hq ⊢
      nlinarith
    have hdvd_km : (Nat.fib m : ℤ) ∣ (Nat.fib ((r + 1) * m) : ℤ) := by
      exact_mod_cast Nat.fib_dvd m ((r + 1) * m) (dvd_mul_left m (r + 1))
    have hterm3 : (Nat.fib ((r + 1) * m) : ℤ) * (Nat.fib m : ℤ) ≡
        0 [ZMOD ((Nat.fib m ^ 2 : ℕ) : ℤ)] := by
      rcases hdvd_km with ⟨q, hq⟩
      rw [Int.modEq_zero_iff_dvd]
      refine ⟨q, ?_⟩
      push_cast
      nlinarith
    have hterm1 : (Nat.fib ((r + 1) * m) : ℤ) * (Nat.fib (m + 1) : ℤ) ≡
        (((r + 1) * Nat.fib m * Nat.fib (m + 1) ^ (r + 1 - 1) : ℕ) : ℤ) * (Nat.fib (m + 1) : ℤ)
        [ZMOD ((Nat.fib m ^ 2 : ℕ) : ℤ)] :=
      ih.mul_right (Nat.fib (m + 1) : ℤ)
    have hcomb := (hterm1.add hterm2).sub hterm3
    have hLHS : ((Nat.fib ((r + 1) * m) * Nat.fib (m + 1) +
        Nat.fib ((r + 1) * m - 1) * Nat.fib m : ℕ) : ℤ) =
        (Nat.fib ((r + 1) * m) : ℤ) * (Nat.fib (m + 1) : ℤ) +
        (Nat.fib ((r + 1) * m + 1) : ℤ) * (Nat.fib m : ℤ) -
        (Nat.fib ((r + 1) * m) : ℤ) * (Nat.fib m : ℤ) := by
      push_cast
      rw [hsub]
      ring
    have hRHS : (((r + 1) * Nat.fib m * Nat.fib (m + 1) ^ (r + 1 - 1) : ℕ) : ℤ) *
        (Nat.fib (m + 1) : ℤ) +
        ((Nat.fib (m + 1) ^ (r + 1) : ℕ) : ℤ) * (Nat.fib m : ℤ) - 0 =
        (((r + 1 + 1) * Nat.fib m * Nat.fib (m + 1) ^ (r + 1 + 1 - 1) : ℕ) : ℤ) := by
      simp only [Nat.add_sub_cancel]
      push_cast
      ring
    rw [hLHS, ← hRHS]
    exact hcomb

/-- **Matiyasevich's Celebrated Square-Divisibility Lemma** (1970 *Doklady*, Lemma 6):
For every `m ≠ 2` (in particular every `m ≥ 3`) and every `n : ℕ`,
`F_m^2 ∣ F_n ↔ m * F_m ∣ n`. -/
theorem matiyasevich_fib_sq_dvd_iff {m : ℕ} (hm : m ≠ 2) (n : ℕ) :
    Nat.fib m ^ 2 ∣ Nat.fib n ↔ m * Nat.fib m ∣ n := by
  rcases m with _ | m'
  · simp only [Nat.fib_zero, zero_pow (by decide : 2 ≠ 0), zero_dvd_iff, mul_zero]
    constructor
    · intro h
      by_contra hn
      exact (Nat.fib_pos.mpr (Nat.pos_of_ne_zero hn)).ne' h
    · rintro rfl; rfl
  · set m := m' + 1
    have hm1 : 1 ≤ m := Nat.succ_pos m'
    have hFm_pos : 0 < Nat.fib m := Nat.fib_pos.mpr hm1
    constructor
    · intro hsq
      have hdvd_Fm : Nat.fib m ∣ Nat.fib n := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hsq
      have hm_dvd_n : m ∣ n := (fib_dvd_fib_iff hm n).mp hdvd_Fm
      rcases hm_dvd_n with ⟨k, rfl⟩
      rcases k with _ | k'
      · simp
      · set k := k' + 1
        have hcong : Nat.fib (k * m) ≡ k * Nat.fib m * Nat.fib (m + 1) ^ (k - 1)
            [MOD Nat.fib m ^ 2] := fib_mul_mod_sq hm1 (Nat.succ_pos k')
        have h0 : Nat.fib m ^ 2 ∣ k * Nat.fib m * Nat.fib (m + 1) ^ (k - 1) := by
          rw [← Nat.modEq_zero_iff_dvd] at hsq ⊢
          rw [mul_comm] at hsq
          exact hcong.symm.trans hsq
        have h1 : Nat.fib m * Nat.fib m ∣ Nat.fib m * (k * Nat.fib (m + 1) ^ (k - 1)) := by
          simpa [sq, mul_assoc, mul_left_comm, mul_comm] using h0
        have h2 : Nat.fib m ∣ k * Nat.fib (m + 1) ^ (k - 1) :=
          (Nat.mul_dvd_mul_iff_left hFm_pos).mp h1
        have hcop : Nat.Coprime (Nat.fib m) (Nat.fib (m + 1) ^ (k - 1)) :=
          (fib_coprime_succ m).pow_right (k - 1)
        have hFm_dvd_k : Nat.fib m ∣ k := hcop.dvd_of_dvd_mul_right h2
        rcases hFm_dvd_k with ⟨q, hq⟩
        exact ⟨q, by rw [hq]; ring⟩
    · rintro ⟨q, rfl⟩
      rcases q with _ | q'
      · simp
      · have hk1 : 1 ≤ Nat.fib m * (q' + 1) := Nat.mul_pos hFm_pos (Nat.succ_pos q')
        have hcong := fib_mul_mod_sq hm1 hk1
        have hrew : m * Nat.fib m * (q' + 1) = (Nat.fib m * (q' + 1)) * m := by ring
        rw [hrew, ← Nat.modEq_zero_iff_dvd]
        refine hcong.trans (Nat.modEq_zero_iff_dvd.mpr ?_)
        refine ⟨(q' + 1) * Nat.fib (m + 1) ^ (Nat.fib m * (q' + 1) - 1), ?_⟩
        ring

/-- **Exponential growth of even-indexed Fibonacci numbers**:
for all `n : ℕ`, `2^n ≤ F_{2n + 2}`. -/
theorem fib_two_mul_ge (n : ℕ) : 2 ^ n ≤ Nat.fib (2 * n + 2) := by
  induction n with
  | zero => simp [Nat.fib_two]
  | succ n ih =>
    have h1 : Nat.fib (2 * (n + 1) + 2) =
        Nat.fib (2 * n + 2) + Nat.fib (2 * n + 3) := by
      have : 2 * (n + 1) + 2 = (2 * n + 2) + 2 := by ring
      rw [this, Nat.fib_add_two]
    have h2 : Nat.fib (2 * n + 2) ≤ Nat.fib (2 * n + 3) :=
      Nat.fib_mono (by omega)
    rw [h1, pow_succ]
    omega

/-- Companion exponential lower bound: for all `n ≥ 1`, `2^(n - 1) ≤ F_{2n}`. -/
theorem fib_two_mul_ge_of_pos {n : ℕ} (hn : 1 ≤ n) : 2 ^ (n - 1) ≤ Nat.fib (2 * n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [Nat.add_sub_cancel, Nat.mul_add] using fib_two_mul_ge k

/-! ### 3. Pell Sequences & Diophantine Representability of Exponentiation `z = x^y` -/

/-- Recurrence defining the fundamental solution sequence `(x_n(a), y_n(a))` of the Pell equation
`x^2 - (a^2 - 1) y^2 = 1` for `a ≥ 2`:
`(x_0, y_0) = (1, 0)` and `(x_{n+1}, y_{n+1}) = (a x_n + (a^2 - 1) y_n, x_n + a y_n)`. -/
def pellPair (a : ℕ) : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 =>
    let p := pellPair a n
    (p.1 * a + (a * a - 1) * p.2, p.1 + p.2 * a)

/-- The `x`-coordinate of the `n`-th solution to `x^2 - (a^2 - 1) y^2 = 1`. -/
def pellX (a n : ℕ) : ℕ := (pellPair a n).1

/-- The `y`-coordinate of the `n`-th solution to `x^2 - (a^2 - 1) y^2 = 1`. -/
def pellY (a n : ℕ) : ℕ := (pellPair a n).2

/-- Agreement of `pellX` and `pellY` with Mathlib's `Pell.xn` and `Pell.yn` for `1 < a`. -/
theorem pellPair_eq_pell {a : ℕ} (ha : 1 < a) (n : ℕ) :
    pellX a n = Pell.xn ha n ∧ pellY a n = Pell.yn ha n := by
  induction n with
  | zero =>
    simp [pellX, pellY, pellPair, Pell.xn_zero, Pell.yn_zero]
  | succ n ih =>
    rcases ih with ⟨ihx, ihy⟩
    constructor
    · simp only [pellX, pellPair, Pell.xn_succ]
      change pellX a n * a + (a * a - 1) * pellY a n = _
      rw [ihx, ihy]
      rfl
    · simp only [pellY, pellPair, Pell.yn_succ]
      change pellX a n + pellY a n * a = _
      rw [ihx, ihy]

/-- Every `(pellX a n, pellY a n)` with `1 < a` satisfies the Pell equation
`x^2 - (a^2 - 1) y^2 = 1`. -/
theorem pell_equation {a : ℕ} (ha : 1 < a) (n : ℕ) :
    (pellX a n : ℤ) ^ 2 - ((a : ℤ) ^ 2 - 1) * (pellY a n : ℤ) ^ 2 = 1 := by
  have ⟨hx, hy⟩ := pellPair_eq_pell ha n
  rw [hx, hy]
  have h := Pell.pell_eq ha n
  have hd : 1 ≤ a * a := by nlinarith
  have hsub : ((a * a - 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 - 1 := by
    rw [Nat.cast_sub hd]; push_cast; ring
  have hnat : ((Pell.xn ha n * Pell.xn ha n - (a * a - 1) * Pell.yn ha n * Pell.yn ha n : ℕ) : ℤ) =
      1 := by exact_mod_cast h
  have hle : (a * a - 1) * Pell.yn ha n * Pell.yn ha n ≤ Pell.xn ha n * Pell.xn ha n := by
    by_contra hlt
    push Not at hlt
    have : Pell.xn ha n * Pell.xn ha n - (a * a - 1) * Pell.yn ha n * Pell.yn ha n = 0 :=
      Nat.sub_eq_zero_of_le (le_of_lt hlt)
    omega
  rw [Nat.cast_sub hle] at hnat
  push_cast at hnat
  rw [hsub] at hnat
  nlinarith

/-- **Diophantine representability of the Pell sequence `(x_n(a), y_n(a))`** (Matiyasevich 1970 /
Robinson; bridged to `Mathlib.NumberTheory.Dioph.pell_dioph`):
the 4-ary relation `1 < a ∧ x = pellX a n ∧ y = pellY a n` is `IsDiophantine`. -/
theorem pell_isDiophantine :
    IsDiophantine (fun v : Fin 4 → ℕ => 1 < v 0 ∧ v 2 = pellX (v 0) (v 1) ∧ v 3 = pellY (v 0) (v 1)) := by
  rw [isDiophantine_iff_mathlib_dioph]
  let σ : Fin2 4 → Fin 4 := fun i =>
    match i with
    | .fz => 0
    | .fs .fz => 1
    | .fs (.fs .fz) => 2
    | .fs (.fs (.fs .fz)) => 3
  have h := Dioph.reindex_dioph (Fin 4) σ Dioph.pell_dioph
  refine Dioph.ext h fun v => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def, Fin2.ofNat']
  constructor
  · rintro ⟨ha, hx, hy⟩
    dsimp only [σ] at ha hx hy
    have ⟨hpx, hpy⟩ := pellPair_eq_pell ha (v 1)
    exact ⟨ha, hx.symm.trans hpx.symm, hy.symm.trans hpy.symm⟩
  · rintro ⟨ha, hx, hy⟩
    have ⟨hpx, hpy⟩ := pellPair_eq_pell ha (v 1)
    exact ⟨ha, by dsimp only [σ]; exact hpx.symm.trans hx.symm,
      by dsimp only [σ]; exact hpy.symm.trans hy.symm⟩

/-- **Diophantine representability of the Pell `y`-sequence**:
the ternary relation `1 < a ∧ y = pellY a n` is `IsDiophantine`. -/
theorem pell_y_isDiophantine :
    IsDiophantine (fun v : Fin 3 → ℕ => 1 < v 0 ∧ v 2 = pellY (v 0) (v 1)) := by
  -- Project out the `x` coordinate (index 0 after reindexing) from `pell_isDiophantine`.
  let σ : Fin 4 → Fin 4 := ![1, 2, 0, 3]
  have h1 : IsDiophantine (fun w : Fin 4 → ℕ =>
      1 < w 1 ∧ w 0 = pellX (w 1) (w 2) ∧ w 3 = pellY (w 1) (w 2)) := by
    have hr := isDiophantine_reindex σ pell_isDiophantine
    exact isDiophantine_ext (fun w => by simp [σ]) hr
  have h2 := isDiophantine_exists h1
  refine isDiophantine_ext (fun v => ?_) h2
  constructor
  · rintro ⟨x, hx⟩
    simpa [Fin.cons] using ⟨hx.1, hx.2.2⟩
  · rintro ⟨ha, hy⟩
    exact ⟨pellX (v 0) (v 1), by simpa [Fin.cons] using ⟨ha, rfl, hy⟩⟩

/-- **Matiyasevich's Exponentiation Theorem** (completing the DPRM theorem and resolving
Hilbert's Tenth Problem):
the ternary exponentiation relation `z = x^y` is `IsDiophantine`, i.e. witnessed by a single
multivariate integer polynomial `P(x, y, z, w_1, ..., w_m) = 0`. -/
theorem exp_isDiophantine :
    IsDiophantine (fun v : Fin 3 → ℕ => v 2 = v 0 ^ v 1) := by
  rw [isDiophantine_iff_mathlib_dioph]
  have hp : Dioph.DiophFn (fun w : Fin 2 → ℕ => w 0 ^ w 1) :=
    Dioph.pow_dioph (Dioph.proj_dioph (0 : Fin 2)) (Dioph.proj_dioph (1 : Fin 2))
  let σ : Option (Fin 2) → Fin 3 := Option.elim' 2 ![0, 1]
  have hr := Dioph.reindex_dioph (Fin 3) σ hp
  refine Dioph.ext hr fun v => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def, σ, Option.elim'_none, Option.elim'_some,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]

/-! ### 4. Diophantine Corollaries: Fibonacci Numbers, Binomial Coefficients, and Factorials -/

/-- Upper bound `F_{n+1} ≤ 2^n` for all `n : ℕ`. -/
private theorem fib_succ_le_two_pow (n : ℕ) : Nat.fib (n + 1) ≤ 2 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | k
    · norm_num
    · norm_num
    · rw [Nat.fib_add_two]
      have h1 : Nat.fib (k + 1) ≤ 2 ^ k := ih k (by omega)
      have h2 : Nat.fib (k + 1 + 1) ≤ 2 ^ (k + 1) := ih (k + 1) (by omega)
      have h3 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [pow_succ (2 : ℕ) (k + 1)]
      omega

/-- Polynomial congruence generating the Fibonacci sequence modulo `B^2 - B - 1`:
for `B ≥ 2` and `n ≥ 1`, `B^n ≡ F_n * B + F_{n - 1} [MOD B^2 - B - 1]`. -/
private theorem pow_modEq_fib_linear {B : ℕ} (hB : 2 ≤ B) {n : ℕ} (hn : 1 ≤ n) :
    B ^ n ≡ Nat.fib n * B + Nat.fib (n - 1) [MOD B ^ 2 - B - 1] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  have hB2 : B ^ 2 ≡ B + 1 [MOD B ^ 2 - B - 1] := by
    have hle : B + 1 ≤ B ^ 2 := by nlinarith
    have heq : B ^ 2 = (B ^ 2 - B - 1) + (B + 1) := by omega
    conv_lhs => rw [heq]
    have h0 : B ^ 2 - B - 1 ≡ 0 [MOD B ^ 2 - B - 1] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
    have h1 := h0.add_right (B + 1)
    rwa [Nat.zero_add] at h1
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    conv_lhs => rw [pow_succ, mul_comm]
    have h1 : B * B ^ (k + 1) ≡ B * (Nat.fib (k + 1) * B + Nat.fib k) [MOD B ^ 2 - B - 1] :=
      ih.mul_left B
    have h2 : B * (Nat.fib (k + 1) * B + Nat.fib k) =
        Nat.fib (k + 1) * B ^ 2 + Nat.fib k * B := by ring
    have h3 : Nat.fib (k + 1) * B ^ 2 + Nat.fib k * B ≡
        Nat.fib (k + 1) * (B + 1) + Nat.fib k * B [MOD B ^ 2 - B - 1] :=
      (hB2.mul_left _).add_right _
    have h4 : Nat.fib (k + 1) * (B + 1) + Nat.fib k * B =
        Nat.fib (k + 2) * B + Nat.fib (k + 1) := by
      rw [Nat.fib_add_two]; ring
    exact h1.trans (h2 ▸ h3.trans (h4 ▸ Nat.ModEq.rfl))

/-- **Exact arithmetic formula for `F_n` via powers, remainder, and division:**
with `B = 2^n + 3`, `F_n = (B^n % (B^2 - B - 1)) / B` for every `n : ℕ`. -/
theorem fib_eq_mod_div (n : ℕ) :
    let B := 2 ^ n + 3
    Nat.fib n = (B ^ n % (B ^ 2 - B - 1)) / B := by
  intro B
  rcases n with _ | k
  · norm_num [B]
  · have hB : 4 ≤ B := by
      dsimp only [B]
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      omega
    have hF1 : Nat.fib (k + 1) ≤ 2 ^ k := fib_succ_le_two_pow k
    have hF0 : Nat.fib k ≤ 2 ^ k := le_trans (Nat.fib_mono (Nat.le_succ k)) hF1
    have hpow : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
    have hF1B : Nat.fib (k + 1) ≤ B - 3 := by dsimp only [B]; omega
    have hF0B : Nat.fib k < B := by dsimp only [B]; omega
    have hltM : Nat.fib (k + 1) * B + Nat.fib k < B ^ 2 - B - 1 := by
      have h1 : Nat.fib (k + 1) * B ≤ (B - 3) * B := Nat.mul_le_mul_right B hF1B
      have h2 : (B - 3) * B + 3 * B = B ^ 2 := by
        rw [← add_mul, Nat.sub_add_cancel (by omega : 3 ≤ B), sq]
      omega
    have hcong := pow_modEq_fib_linear (show 2 ≤ B by omega) (Nat.succ_pos k)
    have hsubk : k + 1 - 1 = k := Nat.add_sub_cancel k 1
    rw [hsubk] at hcong
    have hmod : B ^ (k + 1) % (B ^ 2 - B - 1) = Nat.fib (k + 1) * B + Nat.fib k := by
      rw [Nat.ModEq] at hcong
      rw [hcong, Nat.mod_eq_of_lt hltM]
    rw [hmod, mul_comm (Nat.fib (k + 1)) B, Nat.mul_add_div (by omega : 0 < B),
      Nat.div_eq_of_lt hF0B, add_zero]

/-- **Diophantine representability of the Fibonacci sequence**:
the binary relation `v = Nat.fib n` is `IsDiophantine`. -/
theorem fib_isDiophantine :
    IsDiophantine (fun v : Fin 2 → ℕ => v 1 = Nat.fib (v 0)) := by
  rw [isDiophantine_iff_mathlib_dioph]
  have hfn : Dioph.DiophFn (fun w : Fin 1 → ℕ => Nat.fib (w 0)) := by
    have hB : Dioph.DiophFn (fun w : Fin 1 → ℕ => 2 ^ w 0 + 3) :=
      Dioph.add_dioph (Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.proj_dioph 0))
        (Dioph.const_dioph 3)
    have hnum : Dioph.DiophFn (fun w : Fin 1 → ℕ => (2 ^ w 0 + 3) ^ w 0) :=
      Dioph.pow_dioph hB (Dioph.proj_dioph 0)
    have hden : Dioph.DiophFn (fun w : Fin 1 → ℕ => (2 ^ w 0 + 3) ^ 2 - (2 ^ w 0 + 3) - 1) :=
      Dioph.sub_dioph
        (Dioph.sub_dioph (Dioph.pow_dioph hB (Dioph.const_dioph 2)) hB)
        (Dioph.const_dioph 1)
    have hfull : Dioph.DiophFn (fun w : Fin 1 → ℕ =>
        ((2 ^ w 0 + 3) ^ w 0 % ((2 ^ w 0 + 3) ^ 2 - (2 ^ w 0 + 3) - 1)) / (2 ^ w 0 + 3)) :=
      Dioph.div_dioph (Dioph.mod_dioph hnum hden) hB
    refine Dioph.ext hfull fun v => ?_
    simp only [Set.mem_ofPred_eq, Function.comp_def, fib_eq_mod_div]
  let σ : Option (Fin 1) → Fin 2 := Option.elim' 1 (fun _ => 0)
  have hr := Dioph.reindex_dioph (Fin 2) σ hfn
  refine Dioph.ext hr fun v => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def, σ, Option.elim'_none, Option.elim'_some,
    eq_comm]

/-- **Matiyasevich's 1970 Headline Theorem (Diophantine relation of exponential growth):**
the binary relation `v = F_{2u}` is `IsDiophantine` (and satisfies `2^u ≤ F_{2u + 2}` by
`fib_two_mul_ge`, directly verifying Julia Robinson's hypothesis **JR**). -/
theorem fib_even_isDiophantine :
    IsDiophantine (fun v : Fin 2 → ℕ => v 1 = Nat.fib (2 * v 0)) := by
  rw [isDiophantine_iff_mathlib_dioph]
  have h2u : Dioph.DiophFn (fun w : Fin 1 → ℕ => 2 * w 0) :=
    Dioph.mul_dioph (Dioph.const_dioph 2) (Dioph.proj_dioph 0)
  have hB : Dioph.DiophFn (fun w : Fin 1 → ℕ => 2 ^ (2 * w 0) + 3) :=
    Dioph.add_dioph (Dioph.pow_dioph (Dioph.const_dioph 2) h2u) (Dioph.const_dioph 3)
  have hnum : Dioph.DiophFn (fun w : Fin 1 → ℕ => (2 ^ (2 * w 0) + 3) ^ (2 * w 0)) :=
    Dioph.pow_dioph hB h2u
  have hden : Dioph.DiophFn (fun w : Fin 1 → ℕ =>
      (2 ^ (2 * w 0) + 3) ^ 2 - (2 ^ (2 * w 0) + 3) - 1) :=
    Dioph.sub_dioph
      (Dioph.sub_dioph (Dioph.pow_dioph hB (Dioph.const_dioph 2)) hB)
      (Dioph.const_dioph 1)
  have hfull := Dioph.div_dioph (Dioph.mod_dioph hnum hden) hB
  have hfn : Dioph.DiophFn (fun w : Fin 1 → ℕ => Nat.fib (2 * w 0)) := by
    refine Dioph.ext hfull fun v => ?_
    simp only [Set.mem_ofPred_eq, Function.comp_def, fib_eq_mod_div]
  let σ : Option (Fin 1) → Fin 2 := Option.elim' 1 (fun _ => 0)
  have hr := Dioph.reindex_dioph (Fin 2) σ hfn
  refine Dioph.ext hr fun v => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def, σ, Option.elim'_none, Option.elim'_some,
    eq_comm]

/-- **Exact base-`B` formula for binomial coefficients** (via `(B + 1)^n = ∑ C(n, j) B^j`):
with `B = 2^n + 1`, `Nat.choose n k = ((B + 1)^n / B^k) % B` for all `n, k : ℕ`. -/
theorem choose_eq_div_mod (n k : ℕ) :
    let B := 2 ^ n + 1
    Nat.choose n k = ((B + 1) ^ n / B ^ k) % B := by
  intro B
  have hBpos : 0 < B := by dsimp only [B]; positivity
  have hBgt : 2 ^ n < B := by dsimp only [B]; omega
  have hbinom : (B + 1) ^ n = ∑ j ∈ Finset.range (n + 1), B ^ j * Nat.choose n j := by
    simpa [one_pow, mul_one] using add_pow B 1 n
  by_cases hkn : k ≤ n
  · -- Split the binomial expansion at `k`: low part `< B^k`, term `k`, and high part `B^{k+1} * Q`.
    have hsplit1 : ∑ j ∈ Finset.range (n + 1), B ^ j * Nat.choose n j =
        (∑ j ∈ Finset.range k, B ^ j * Nat.choose n j) +
        (B ^ k * Nat.choose n k +
          ∑ j ∈ Finset.Ico (k + 1) (n + 1), B ^ j * Nat.choose n j) := by
      have h1 := (Finset.sum_range_add_sum_Ico (fun j => B ^ j * Nat.choose n j)
        (show k ≤ n + 1 by omega)).symm
      rw [h1, Finset.sum_eq_sum_Ico_succ_bot (show k < n + 1 by omega)]
    have hlow : ∑ j ∈ Finset.range k, B ^ j * Nat.choose n j < B ^ k := by
      rcases k with _ | k'
      · simp
      · calc
          ∑ j ∈ Finset.range (k' + 1), B ^ j * Nat.choose n j
            ≤ ∑ j ∈ Finset.range (k' + 1), B ^ k' * Nat.choose n j := by
              refine Finset.sum_le_sum fun j hj => ?_
              have hj' : j ≤ k' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hBpos hj')
          _ = B ^ k' * ∑ j ∈ Finset.range (k' + 1), Nat.choose n j := by
              rw [Finset.mul_sum]
          _ ≤ B ^ k' * ∑ j ∈ Finset.range (n + 1), Nat.choose n j := by
              refine Nat.mul_le_mul_left _ (Finset.sum_le_sum_of_subset ?_)
              exact Finset.range_mono (by omega)
          _ = B ^ k' * 2 ^ n := by rw [Nat.sum_range_choose]
          _ < B ^ k' * B := Nat.mul_lt_mul_of_pos_left hBgt (pow_pos hBpos k')
          _ = B ^ (k' + 1) := by rw [pow_succ]
    have hhigh_dvd : B ^ (k + 1) ∣ ∑ j ∈ Finset.Ico (k + 1) (n + 1), B ^ j * Nat.choose n j := by
      refine Finset.dvd_sum fun j hj => ?_
      have hj' : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact dvd_mul_of_dvd_left (pow_dvd_pow B hj') _
    rcases hhigh_dvd with ⟨Q, hQ⟩
    have hC_lt : Nat.choose n k < B := by
      calc Nat.choose n k ≤ ∑ j ∈ Finset.range (n + 1), Nat.choose n j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
        _ = 2 ^ n := Nat.sum_range_choose n
        _ < B := hBgt
    rw [hbinom, hsplit1, hQ]
    have hrew : (∑ j ∈ Finset.range k, B ^ j * Nat.choose n j) +
        (B ^ k * Nat.choose n k + B ^ (k + 1) * Q) =
        (∑ j ∈ Finset.range k, B ^ j * Nat.choose n j) + B ^ k * (Nat.choose n k + B * Q) := by
      rw [pow_succ]; ring
    rw [hrew, Nat.add_mul_div_left _ _ (pow_pos hBpos k), Nat.div_eq_of_lt hlow, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hC_lt]
  · push Not at hkn
    rw [Nat.choose_eq_zero_of_lt hkn]
    have hlt : (B + 1) ^ n < B ^ k := by
      rw [hbinom]
      calc
        ∑ j ∈ Finset.range (n + 1), B ^ j * Nat.choose n j
          ≤ ∑ j ∈ Finset.range (n + 1), B ^ n * Nat.choose n j := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hBpos hj')
        _ = B ^ n * ∑ j ∈ Finset.range (n + 1), Nat.choose n j := by rw [Finset.mul_sum]
        _ = B ^ n * 2 ^ n := by rw [Nat.sum_range_choose]
        _ < B ^ n * B := Nat.mul_lt_mul_of_pos_left hBgt (pow_pos hBpos n)
        _ = B ^ (n + 1) := by rw [pow_succ]
        _ ≤ B ^ k := Nat.pow_le_pow_right hBpos hkn
    rw [Nat.div_eq_of_lt hlt, Nat.zero_mod]

/-- **Diophantine representability of binomial coefficients**:
the ternary relation `c = Nat.choose n k` is `IsDiophantine`. -/
theorem choose_isDiophantine :
    IsDiophantine (fun v : Fin 3 → ℕ => v 2 = Nat.choose (v 0) (v 1)) := by
  rw [isDiophantine_iff_mathlib_dioph]
  have hfn : Dioph.DiophFn (fun w : Fin 2 → ℕ => Nat.choose (w 0) (w 1)) := by
    have hB : Dioph.DiophFn (fun w : Fin 2 → ℕ => 2 ^ w 0 + 1) :=
      Dioph.add_dioph (Dioph.pow_dioph (Dioph.const_dioph 2) (Dioph.proj_dioph 0))
        (Dioph.const_dioph 1)
    have hnum : Dioph.DiophFn (fun w : Fin 2 → ℕ => (2 ^ w 0 + 1 + 1) ^ w 0) :=
      Dioph.pow_dioph (Dioph.add_dioph hB (Dioph.const_dioph 1)) (Dioph.proj_dioph 0)
    have hden : Dioph.DiophFn (fun w : Fin 2 → ℕ => (2 ^ w 0 + 1) ^ w 1) :=
      Dioph.pow_dioph hB (Dioph.proj_dioph 1)
    have hfull : Dioph.DiophFn (fun w : Fin 2 → ℕ =>
        ((2 ^ w 0 + 1 + 1) ^ w 0 / (2 ^ w 0 + 1) ^ w 1) % (2 ^ w 0 + 1)) :=
      Dioph.mod_dioph (Dioph.div_dioph hnum hden) hB
    refine Dioph.ext hfull fun v => ?_
    simp only [Set.mem_ofPred_eq, Function.comp_def, choose_eq_div_mod]
  let σ : Option (Fin 2) → Fin 3 := Option.elim' 2 ![0, 1]
  have hr := Dioph.reindex_dioph (Fin 3) σ hfn
  refine Dioph.ext hr fun v => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def, σ, Option.elim'_none, Option.elim'_some,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, eq_comm]

/-- Auxiliary inequality: `n! ≤ (n + 1)^n`. -/
private theorem factorial_le_succ_pow (n : ℕ) : Nat.factorial n ≤ (n + 1) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ, pow_succ']
    refine Nat.mul_le_mul (by omega) ?_
    calc Nat.factorial k ≤ (k + 1) ^ k := ih
      _ ≤ (k + 2) ^ k := Nat.pow_le_pow_left (by omega) k

/-- Auxiliary bound on difference of powers: for `n ≤ r`, `r^n - (r - n)^n ≤ n^2 * r^(n - 1)`. -/
private theorem pow_sub_sub_pow_le {r n : ℕ} (hnr : n ≤ r) :
    r ^ n - (r - n) ^ n ≤ n ^ 2 * r ^ (n - 1) := by
  rcases n with _ | k
  · simp
  · -- Prove `(r - (k+1))^(k+1) + (k+1)^2 * r^k ≥ r^(k+1)` by induction on exponent `m = j + 1`.
    have haux : ∀ j : ℕ,
        r ^ (j + 1) ≤ (r - (k + 1)) ^ (j + 1) + (j + 1) * (k + 1) * r ^ j := by
      intro j
      induction j with
      | zero =>
        simp only [zero_add, pow_one, one_mul, pow_zero, mul_one]
        omega
      | succ j ihj =>
        have hstep : r ^ (j + 1 + 1) = r * r ^ (j + 1) := pow_succ' r (j + 1)
        have hmul := Nat.mul_le_mul_left r ihj
        have hpow_le : (r - (k + 1)) ^ (j + 1) ≤ r ^ (j + 1) :=
          Nat.pow_le_pow_left (Nat.sub_le r (k + 1)) (j + 1)
        have h1 : r * (r - (k + 1)) ^ (j + 1) =
            (r - (k + 1)) ^ (j + 1 + 1) + (k + 1) * (r - (k + 1)) ^ (j + 1) := by
          conv_rhs => rw [pow_succ', ← add_mul, Nat.sub_add_cancel hnr]
        have h2 : (k + 1) * (r - (k + 1)) ^ (j + 1) ≤ (k + 1) * r ^ (j + 1) :=
          Nat.mul_le_mul_left (k + 1) hpow_le
        have h3 : r * ((j + 1) * (k + 1) * r ^ j) =
            (j + 1) * (k + 1) * r ^ (j + 1) := by
          rw [pow_succ']
          ring
        rw [hstep]
        calc
          r * r ^ (j + 1)
            ≤ r * ((r - (k + 1)) ^ (j + 1) + (j + 1) * (k + 1) * r ^ j) := hmul
          _ = r * (r - (k + 1)) ^ (j + 1) + r * ((j + 1) * (k + 1) * r ^ j) :=
              mul_add _ _ _
          _ = (r - (k + 1)) ^ (j + 1 + 1) + (k + 1) * (r - (k + 1)) ^ (j + 1) +
              (j + 1) * (k + 1) * r ^ (j + 1) := by rw [h1, h3]
          _ ≤ (r - (k + 1)) ^ (j + 1 + 1) + (k + 1) * r ^ (j + 1) +
              (j + 1) * (k + 1) * r ^ (j + 1) := by omega
          _ = (r - (k + 1)) ^ (j + 1 + 1) + (j + 1 + 1) * (k + 1) * r ^ (j + 1) := by ring
    have h := haux k
    simp only [Nat.add_sub_cancel]
    have hsq : (k + 1) * (k + 1) = (k + 1) ^ 2 := (sq (k + 1)).symm
    rw [hsq] at h
    omega

/-- Auxiliary lower bound on descending factorial: `(r - n)^n ≤ r.descFactorial n`. -/
private theorem sub_pow_le_descFactorial (r n : ℕ) : (r - n) ^ n ≤ r.descFactorial n := by
  have h : ∀ m : ℕ, m ≤ n → (r - n) ^ m ≤ r.descFactorial m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ, Nat.descFactorial_succ]
      have hle : r - n ≤ r - m := Nat.sub_le_sub_left (by omega) r
      rw [mul_comm]
      exact Nat.mul_le_mul hle (ih (by omega))
  exact h n le_rfl

/-- **Julia Robinson's exact factorial formula via powers and binomial coefficients:**
with `r = (n + 2)^(n + 3)`, `Nat.factorial n = r^n / Nat.choose r n` for every `n : ℕ`. -/
theorem factorial_eq_pow_div_choose (n : ℕ) :
    let r := (n + 2) ^ (n + 3)
    Nat.factorial n = r ^ n / Nat.choose r n := by
  intro r
  rcases n with _ | k
  · norm_num [r]
  · set n := k + 1
    have hfac_pos : 0 < Nat.factorial n := Nat.factorial_pos n
    have hr_bound : (Nat.factorial n + 1) * n ^ 2 < r := by
      dsimp only [r]
      have h1 : Nat.factorial n + 1 ≤ (n + 2) ^ (n + 1) := by
        calc Nat.factorial n + 1 ≤ (n + 1) ^ n + 1 := Nat.add_le_add_right (factorial_le_succ_pow n) 1
          _ ≤ (n + 1) ^ n + (n + 1) ^ n := Nat.add_le_add_left (Nat.one_le_pow _ _ (by omega)) _
          _ = 2 * (n + 1) ^ n := by ring
          _ ≤ (n + 2) * (n + 2) ^ n := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) n)
          _ = (n + 2) ^ (n + 1) := (pow_succ' (n + 2) n).symm
      have h2 : n ^ 2 < (n + 2) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
      calc (Nat.factorial n + 1) * n ^ 2
          < (n + 2) ^ (n + 1) * (n + 2) ^ 2 :=
            Nat.mul_lt_mul_of_le_of_lt h1 h2 (pow_pos (by omega : 0 < n + 2) (n + 1))
        _ = (n + 2) ^ (n + 3) := by rw [← pow_add]
    have hnr : n ≤ r := by
      have : n ≤ (Nat.factorial n + 1) * n ^ 2 := by
        calc n = 1 * n := (one_mul n).symm
          _ ≤ (Nat.factorial n + 1) * n ^ 2 := Nat.mul_le_mul (by omega) (by nlinarith)
      omega
    have hdesc_eq : Nat.factorial n * Nat.choose r n = r.descFactorial n :=
      (Nat.descFactorial_eq_factorial_mul_choose r n).symm
    have hchoose_pos : 0 < Nat.choose r n := Nat.choose_pos hnr
    have hlower : Nat.factorial n * Nat.choose r n ≤ r ^ n := by
      rw [hdesc_eq]
      exact Nat.descFactorial_le_pow r n
    have hupper : r ^ n < (Nat.factorial n + 1) * Nat.choose r n := by
      -- Show `n! * r^n < (n! + 1) * (n! * C(r, n))` using `(r - n)^n ≤ n! * C(r, n)`.
      have hdiff : r ^ n - (r - n) ^ n ≤ n ^ 2 * r ^ (n - 1) := pow_sub_sub_pow_le hnr
      have hpow_le : (r - n) ^ n ≤ r ^ n := Nat.pow_le_pow_left (Nat.sub_le r n) n
      have hstrict : (Nat.factorial n + 1) * (r ^ n - (r - n) ^ n) < r ^ n := by
        calc (Nat.factorial n + 1) * (r ^ n - (r - n) ^ n)
            ≤ (Nat.factorial n + 1) * (n ^ 2 * r ^ (n - 1)) := Nat.mul_le_mul_left _ hdiff
          _ = ((Nat.factorial n + 1) * n ^ 2) * r ^ (n - 1) := by ring
          _ < r * r ^ (n - 1) :=
              Nat.mul_lt_mul_of_pos_right hr_bound (pow_pos (by omega : 0 < r) (n - 1))
          _ = r ^ n := by
              have : n = (n - 1) + 1 := by omega
              conv_rhs => rw [this, pow_succ']
      have hkey : Nat.factorial n * r ^ n < (Nat.factorial n + 1) * (r - n) ^ n := by
        have h1 : (Nat.factorial n + 1) * r ^ n =
            (Nat.factorial n + 1) * (r - n) ^ n +
            (Nat.factorial n + 1) * (r ^ n - (r - n) ^ n) := by
          rw [← mul_add, Nat.add_sub_of_le hpow_le]
        have h2 : (Nat.factorial n + 1) * r ^ n = Nat.factorial n * r ^ n + r ^ n := by ring
        omega
      have hkey2 : Nat.factorial n * r ^ n < (Nat.factorial n + 1) * (Nat.factorial n * Nat.choose r n) :=
        lt_of_lt_of_le hkey (Nat.mul_le_mul_left _ (hdesc_eq ▸ sub_pow_le_descFactorial r n))
      have hkey3 : Nat.factorial n * r ^ n < Nat.factorial n * ((Nat.factorial n + 1) * Nat.choose r n) := by
        simpa [mul_left_comm, mul_comm, mul_assoc] using hkey2
      exact Nat.lt_of_mul_lt_mul_left hkey3
    symm
    exact Nat.div_eq_of_lt_le hlower hupper

/-- **Diophantine representability of the factorial function**:
the binary relation `f = Nat.factorial n` is `IsDiophantine`. -/
theorem factorial_isDiophantine :
    IsDiophantine (fun v : Fin 2 → ℕ => v 1 = Nat.factorial (v 0)) := by
  rw [isDiophantine_iff_mathlib_dioph]
  have hfn : Dioph.DiophFn (fun w : Fin 1 → ℕ => Nat.factorial (w 0)) := by
    have hr : Dioph.DiophFn (fun w : Fin 1 → ℕ => (w 0 + 2) ^ (w 0 + 3)) :=
      Dioph.pow_dioph
        (Dioph.add_dioph (Dioph.proj_dioph 0) (Dioph.const_dioph 2))
        (Dioph.add_dioph (Dioph.proj_dioph 0) (Dioph.const_dioph 3))
    have hnum : Dioph.DiophFn (fun w : Fin 1 → ℕ => ((w 0 + 2) ^ (w 0 + 3)) ^ w 0) :=
      Dioph.pow_dioph hr (Dioph.proj_dioph 0)
    -- Express `Nat.choose r n` via `choose_eq_div_mod` directly for `r = (n + 2)^(n + 3)`.
    have hden : Dioph.DiophFn (fun w : Fin 1 → ℕ =>
        Nat.choose ((w 0 + 2) ^ (w 0 + 3)) (w 0)) := by
      have hB : Dioph.DiophFn (fun w : Fin 1 → ℕ => 2 ^ ((w 0 + 2) ^ (w 0 + 3)) + 1) :=
        Dioph.add_dioph (Dioph.pow_dioph (Dioph.const_dioph 2) hr) (Dioph.const_dioph 1)
      have hcnum : Dioph.DiophFn (fun w : Fin 1 → ℕ =>
          (2 ^ ((w 0 + 2) ^ (w 0 + 3)) + 1 + 1) ^ ((w 0 + 2) ^ (w 0 + 3))) :=
        Dioph.pow_dioph (Dioph.add_dioph hB (Dioph.const_dioph 1)) hr
      have hcden : Dioph.DiophFn (fun w : Fin 1 → ℕ =>
          (2 ^ ((w 0 + 2) ^ (w 0 + 3)) + 1) ^ w 0) :=
        Dioph.pow_dioph hB (Dioph.proj_dioph 0)
      have hfull := Dioph.mod_dioph (Dioph.div_dioph hcnum hcden) hB
      refine Dioph.ext hfull fun v => ?_
      simp only [Set.mem_ofPred_eq, Function.comp_def, choose_eq_div_mod]
    have hfull := Dioph.div_dioph hnum hden
    refine Dioph.ext hfull fun v => ?_
    simp only [Set.mem_ofPred_eq, Function.comp_def, factorial_eq_pow_div_choose]
  let σ : Option (Fin 1) → Fin 2 := Option.elim' 1 (fun _ => 0)
  have hr := Dioph.reindex_dioph (Fin 2) σ hfn
  refine Dioph.ext hr fun v => ?_
  simp only [Set.mem_ofPred_eq, Function.comp_def, σ, Option.elim'_none, Option.elim'_some,
    eq_comm]

end SovietLean.Matiyasevich1970
