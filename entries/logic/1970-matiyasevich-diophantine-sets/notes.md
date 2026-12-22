## Background

In his famous Paris lecture of 1900, David Hilbert posed his **Tenth Problem**: given an arbitrary
Diophantine equation $P(x_1, \dots, x_n) = 0$ with integer coefficients, devise a general
algorithmic procedure that decides in finitely many steps whether the equation has a solution in
integers (equivalently, by Lagrange's four-square theorem, in natural numbers).

Over the 1950s and 1960s, Martin Davis, Hilary Putnam, and Julia Robinson reduced Hilbert's Tenth
Problem to a single number-theoretic question. Julia Robinson (1952) proved that if there exists
*any* Diophantine relation of roughly exponential growth (**hypothesis JR**), then exponentiation
$z = x^y$, binomial coefficients $\binom{n}{k}$, and factorials $n!$ are all Diophantine. Davis,
Putnam, and Robinson (1961) then proved that every recursively enumerable set is *exponential
Diophantine*, so hypothesis **JR** would imply that every recursively enumerable set is Diophantine
— and hence, since there exist undecidable recursively enumerable sets, that no decision algorithm
for Diophantine equations can exist.

For nearly two decades hypothesis **JR** remained open. In January 1970, at the age of 22,
**Yuri Vladimirovich Matiyasevich** (Leningrad Branch of the Steklov Mathematical Institute, LOMI)
resolved it in a four-page note in *Doklady Akademii Nauk SSSR*: *"Enumerable sets are
Diophantine"* («Диофантовость перечислимых множеств»). Using the divisibility theory of Fibonacci
numbers, he proved that the exponentially growing relation $v = F_{2u}$ is Diophantine, completing
what is now known as the **DPRM (Davis–Putnam–Robinson–Matiyasevich) theorem** and settling
Hilbert's Tenth Problem in the negative.

## What the paper does

A $k$-ary relation $R \subseteq \mathbb{N}^k$ is **Diophantine** if there exists a polynomial
$P \in \mathbb{Z}[x_1, \dots, x_k, y_1, \dots, y_m]$ such that
$$
R(x_1, \dots, x_k) \iff \exists y_1, \dots, y_m \in \mathbb{N},\; P(x_1, \dots, x_k, y_1, \dots, y_m) = 0.
$$
Systems of polynomial equations collapse into a single equation via sums of squares
($P_1^2 + P_2^2 = 0$), disjunctions via products ($P_1 P_2 = 0$), inequalities via slack
variables ($a + z = b$), and congruences $a \equiv b \pmod m$ via $(a - b)^2 = (m z)^2$.

### Matiyasevich's 1970 Fibonacci lemmas

To construct a Diophantine definition of the even-indexed Fibonacci relation $v = F_{2u}$ (which
satisfies $2^u \le F_{2u+2}$ and hence verifies hypothesis **JR**), Matiyasevich establishes a
chain of arithmetic lemmas for the Fibonacci sequence $F_0 = 0, F_1 = 1, F_{n+2} = F_n + F_{n+1}$:

1. **Cassini's identity and consecutive Fibonacci pairs.** For all $n \ge 1$,
   $F_{n+1} F_{n-1} - F_n^2 = (-1)^n$, whence $(F_{n+1}^2 - F_{n+1} F_n - F_n^2)^2 = 1$.
   Conversely, any pair $u, v \in \mathbb{N}$ with $u \le v$ and $(v^2 - v u - u^2)^2 = 1$ must be
   a consecutive Fibonacci pair $(F_n, F_{n+1})$ (proved by descent $(u, v) \mapsto (v - u, u)$).
   Hence the set of consecutive Fibonacci pairs is Diophantine.
2. **Addition formula, coprimality, and divisibility.** For $m \ge 1$,
   $F_{m+n} = F_m F_{n+1} + F_{m-1} F_n$, consecutive Fibonacci numbers are coprime,
   $\gcd(F_m, F_n) = F_{\gcd(m, n)}$, and for every $m \neq 2$ (in particular $m \ge 3$),
   $$
   F_m \mid F_n \iff m \mid n.
   $$
3. **Matiyasevich's step-down congruence and Square-Divisibility Lemma.** By induction on $k \ge 1$
   using the addition formula,
   $$
   F_{k m} \equiv k \, F_m \, F_{m+1}^{k-1} \pmod{F_m^2}.
   $$
   Because $\gcd(F_m, F_{m+1}) = 1$, this yields the celebrated **Square-Divisibility Lemma** —
   the decisive breakthrough of the 1970 paper:
   $$
   F_m^2 \mid F_n \iff m \cdot F_m \mid n \qquad (m \neq 2).
   $$
   This is the exact mechanism by which an *exponential* quantity ($F_m$) can be forced to divide
   an *index* ($n$) using only polynomial divisibility conditions!

### Pell equations, exponentiation, and Diophantine corollaries

Shortly after the 1970 *Doklady* paper, Matiyasevich and Julia Robinson simplified the construction
using solutions $(x_n(a), y_n(a))$ to the Pell equation $x^2 - (a^2 - 1) y^2 = 1$ (which obeys an
analogous square-divisibility law $y_m^2 \mid y_n \iff m y_m \mid n$). Together with the
Diophantine characterization of the Pell sequence, this proves directly that:

- the Pell sequences $x_n(a)$ and $y_n(a)$ are Diophantine;
- **exponentiation** $z = x^y$ is Diophantine;
- **Fibonacci numbers** $v = F_n$ and $v = F_{2u}$ are Diophantine (via
  $F_n = \lfloor (B^n \bmod (B^2 - B - 1)) / B \rfloor$ for $B = 2^n + 3$);
- **binomial coefficients** $\binom{n}{k}$ are Diophantine (as the $k$-th base-$B$ digit of
  $(B + 1)^n$ with $B = 2^n + 1$);
- **factorials** $n!$ are Diophantine (via Julia Robinson's formula
  $n! = \lfloor r^n / \binom{r}{n} \rfloor$ for $r = (n + 2)^{n+3}$).

## What the Lean file proves

The Lean file `SovietLean/Logic/Matiyasevich1970Diophantine.lean` formalizes genuine
`MvPolynomial`-based Diophantine relations, all of Matiyasevich's 1970 Fibonacci lemmas from first
principles, the equivalence with Mathlib's `Dioph` / `PellMatiyasevic` library (originally
formalized by Mario Carneiro), and the Diophantine representability of Pell sequences,
exponentiation $z = x^y$, Fibonacci numbers, binomial coefficients, and factorials. Every result is
completely proved with zero `sorry` and only standard Lean axioms.

| Paper | Lean | Status |
|---|---|---|
| Diophantine relations via $P(x, y) = 0$ over $\mathbb{Z}$ and $P_1(x, y) = P_2(x, y)$ over $\mathbb{N}$ | `IsDiophantine`, `IsDiophantineNat`, `isDiophantine_iff_nat_poly_eq` | proved |
| Polynomial closure ($\wedge, \vee, \exists, \le, <, \mid, \equiv \pmod m$) | `isDiophantine_and`, `isDiophantine_or`, `isDiophantine_exists`, `isDiophantine_le`, `isDiophantine_lt`, `isDiophantine_dvd`, `isDiophantine_modEq` | proved |
| Exact equivalence between `IsDiophantine` (`MvPolynomial`) and Mathlib's `Dioph` | `isDiophantine_iff_mathlib_dioph` | proved |
| Lemma 1: Cassini's identity & consecutive Fibonacci pair characterization | `fib_cassini`, `fib_sq_sub_eq_pm_one`, `is_consec_fib_iff`, `consec_fib_isDiophantine` | proved |
| Lemmas 2–3: addition formula, coprimality, GCD & divisibility $F_m \mid F_n \iff m \mid n$ | `fib_add_eq`, `fib_coprime_succ`, `fib_gcd_eq`, `fib_dvd_fib_iff` | proved |
| Lemma 5: step-down congruence $F_{km} \equiv k F_m F_{m+1}^{k-1} \pmod{F_m^2}$ | `fib_mul_add_one_mod`, `fib_mul_mod_sq` | proved |
| Lemma 6: Matiyasevich's Square-Divisibility Lemma $F_m^2 \mid F_n \iff m F_m \mid n$ | `matiyasevich_fib_sq_dvd_iff` | proved |
| Exponential growth of even-indexed Fibonacci numbers ($2^n \le F_{2n+2}$) | `fib_two_mul_ge`, `fib_two_mul_ge_of_pos` | proved |
| Pell sequence $(x_n(a), y_n(a))$ & Diophantine representability | `pellPair`, `pellX`, `pellY`, `pell_equation`, `pell_isDiophantine`, `pell_y_isDiophantine` | proved |
| Matiyasevich's Exponentiation Theorem ($z = x^y$ is Diophantine) | `exp_isDiophantine` | proved |
| Diophantine Fibonacci numbers ($v = F_n$ and $v = F_{2u}$) | `fib_eq_mod_div`, `fib_isDiophantine`, `fib_even_isDiophantine` | proved |
| Diophantine binomial coefficients ($c = \binom{n}{k}$) | `choose_eq_div_mod`, `choose_isDiophantine` | proved |
| Diophantine factorials ($f = n!$) | `factorial_eq_pow_div_choose`, `factorial_isDiophantine` | proved |
| Full DPRM equivalence with r.e. sets & undecidability of Hilbert's 10th Problem | — | open |

How the formal statements match the paper:

- **Genuine `MvPolynomial` Diophantine predicate (`IsDiophantine`).** Rather than abstracting
  polynomials away, `IsDiophantine R` explicitly exhibits `m : ℕ` and
  `P : MvPolynomial (Fin k ⊕ Fin m) ℤ` whose zero set projects to `R`. The theorem
  `isDiophantine_iff_nat_poly_eq` proves equivalence with `P₁(x, y) = P₂(x, y)` over `ℕ`, and
  `isDiophantine_iff_mathlib_dioph` bridges directly to Mathlib's `Dioph` by collapsing the
  finitely many support variables `P.vars` of an arbitrary witness type `β` onto `Fin S.card`.
- **Sharp edge-case hypotheses on Fibonacci divisibility.** Both `fib_dvd_fib_iff`
  (`F_m ∣ F_n ↔ m ∣ n`) and `matiyasevich_fib_sq_dvd_iff` (`F_m^2 ∣ F_n ↔ m * F_m ∣ n`) carry the
  exact sharp condition `m ≠ 2` (since $F_2 = 1$ divides every $F_n$, whereas $2 \nmid 3$), and
  `is_consec_fib_iff` includes `u ≤ v` to exclude the degenerate integer-polynomial solution
  $(u, v) = (1, 0)$.
- **Bridging to Mathlib's `PellMatiyasevic` and elementary arithmetic corollaries.** For
  `pell_isDiophantine` and `exp_isDiophantine`, we connect `IsDiophantine` directly to Mathlib's
  `Mathlib.NumberTheory.Dioph` and `Mathlib.NumberTheory.PellMatiyasevic` (Mario Carneiro). From
  `exp_isDiophantine` we then give self-contained, zero-case-split arithmetic identities
  (`fib_eq_mod_div`, `choose_eq_div_mod`, `factorial_eq_pow_div_choose`) that immediately imply
  `fib_isDiophantine`, `fib_even_isDiophantine`, `choose_isDiophantine`, and
  `factorial_isDiophantine`.

## Legacy

Matiyasevich's 1970 theorem is one of the defining achievements of twentieth-century mathematical
logic and number theory. Beyond settling Hilbert's Tenth Problem over $\mathbb{Z}$, the DPRM
theorem revealed astonishing concrete consequences: there exist explicit polynomials whose positive
values are precisely the prime numbers (Jones–Sato–Wada–Wiens 1976), a universal Diophantine
equation in just 9 unknowns (Matiyasevich; Jones 1982), and Diophantine encodings of the Riemann
Hypothesis, Goldbach's Conjecture, and the consistency of ZFC. The analogous question over
$\mathbb{Q}$ remains one of the great open problems in arithmetic geometry.

## To check

- Verify exact lemma numbering (Lemmas 1–10) against a scan of the Russian original
  *Doklady Akademii Nauk SSSR* 191 (1970), no. 2, 279–282, and E. Mendelson's English translation in
  *Soviet Mathematics. Doklady* 11 (1970), no. 2, 354–358.
- Note that Matiyasevich's 1970 paper indexes Fibonacci numbers starting with $\varphi_0 = 0,
  \varphi_1 = 1$ (matching `Nat.fib`), and states the main Diophantine predicate for $v = \varphi_{2u}$
  using a system of ten auxiliary equations built directly from the Fibonacci divisibility lemmas.
