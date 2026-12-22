## Background

By the early 1960s, Claude Shannon's probabilistic information theory (1948) had become a central
pillar of communication engineering and mathematics, grounded in probability distributions over
ensembles of messages. Yet A. N. Kolmogorov (1903–1987) saw a fundamental conceptual gap: how much
information does a *single*, concrete finite object — such as a specific binary string, a genetic
sequence, or a literary text — contain, without pretending that it was drawn from a known
statistical ensemble?

In the inaugural issue of *Problemy Peredachi Informatsii* (1965), Kolmogorov published this
short, landmark paper *"Three approaches to the quantitative definition of information"*
(«Три подхода к определению понятия „количество информации“»). Alongside independent work by
Ray Solomonoff (1964) and Gregory Chaitin (1966), the paper founded **algorithmic information
theory** and introduced **Kolmogorov complexity** (plain conditional description complexity
$K(x \mid y)$).

## What the paper does

### § 1. The combinatorial approach (Hartley entropy)

If an element $x$ is known to belong to a finite nonempty set $S$, the combinatorial information
required to identify $x$ is Hartley's quantity
$$
H(S) = \log_2 |S|.
$$
It vanishes on singletons, is nonnegative and monotone under inclusion, is additive on Cartesian
products $H(S \times T) = H(S) + H(T)$, and equals $n$ for the set $\{0, 1\}^n$ of all $n$-bit
strings.

### § 2. The probabilistic approach (Shannon entropy)

When $x$ is drawn from a finite set $S$ according to a probability distribution $p$, Shannon's
entropy
$$
H(p) = -\sum_{x \in S} p(x) \log_2 p(x)
$$
satisfies $0 \le H(p) \le \log_2 |S|$, recovering Hartley's combinatorial entropy precisely for the
uniform distribution $p(x) = 1 / |S|$. Kolmogorov emphasizes that while the probabilistic approach
is powerful for ensembles and ergodic sources, it cannot assign an intrinsic information content to
an individual finite object without first positing a probabilistic model.

### § 3. The algorithmic approach (Kolmogorov complexity)

To measure the complexity of an individual object $x \in X$ given side information $y \in Y$,
Kolmogorov considers partial description methods (decoding algorithms)
$A : \{0, 1\}^* \times Y \rightharpoonup X$ and defines the **conditional complexity** of $x$ given
$y$ with respect to $A$:
$$
K_A(x \mid y) = \min \bigl\{\, |p| : p \in \{0, 1\}^*,\; A(p, y) = x \,\bigr\}
$$
(taken to be $\infty$ if no binary program $p$ satisfies $A(p, y) = x$).

Kolmogorov's central results in § 3 are:

1. **Theorem 1 (Optimality / Invariance Theorem).** Over the countable class $\mathcal{C}$ of
   partial recursive description methods (and abstractly over any countable enumerated class closed
   under prefix-indexed universal simulation), there exists an **asymptotically optimal**
   (universal) method $U \in \mathcal{C}$ such that for every $B \in \mathcal{C}$ there is a
   constant $c_B$ independent of $x$ and $y$ with
   $$
   K_U(x \mid y) \le K_B(x \mid y) + c_B \qquad (\forall x, y).
   $$
   Consequently, any two optimal methods $U_1, U_2 \in \mathcal{C}$ satisfy
   $|K_{U_1}(x \mid y) - K_{U_2}(x \mid y)| \le C$ uniformly for all $x, y$.
2. **Incompressibility (pigeonhole counting).** Because there are exactly
   $\sum_{k=0}^{m-1} 2^k = 2^m - 1$ binary strings of length strictly less than $m$, for *every*
   description method $A$, condition $y$, finite set $S$, and threshold $m$, at most $2^m - 1 < 2^m$
   elements $x \in S$ satisfy $K_A(x \mid y) < m$. For $S = \{0, 1\}^n$ and any compression margin
   $c \le n$, at least $2^n - 2^{n-c} + 1$ strings satisfy $K_A(x \mid y) \ge n - c$; setting
   $c = 0$ shows that incompressible strings with $K_A(x \mid y) \ge n$ exist for every $n$.
3. **Structural inequalities and comparison with § 1.** An optimal method $U$ satisfies
   $K_U(x \mid y) \le |x| + c$, the transformation / data-processing bound
   $K_U(f(x) \mid y) \le K_U(x \mid y) + c_f$, the conditioning bound
   $K_U(x \mid y) \le K_{U_0}(x) + c$, and subadditivity / chain-rule upper bounds via
   self-delimiting codes,
   $$
   K_U(x, y \mid z) \le K_A(x \mid z) + K_B(y \mid x, z) + 2\bigl(\lfloor \log_2 K_A(x \mid z) \rfloor + 1\bigr) + c.
   $$
   Finally, comparing § 1 and § 3 on any nonempty finite set $S$: indexing $S$ yields a method
   describing every $x \in S$ in at most $\lceil \log_2 |S| \rceil$ bits, while every method must
   assign complexity at least $\lfloor \log_2 |S| \rfloor$ to at least one $x \in S$ — sandwiching
   the Hartley entropy $H(S) = \log_2 |S|$ tightly from both sides.

## What the Lean file proves

The Lean file `SovietLean/Logic/Kolmogorov1965Complexity.lean` formalizes all three approaches
from Kolmogorov (1965), self-delimiting prefix and length-prefixed binary coding, the Optimality
and Invariance Theorem, pigeonhole incompressibility, structural upper bounds, and the tight
comparison between combinatorial and algorithmic complexity. Every result is completely proved with
zero `sorry` and only standard Lean axioms.

| Paper | Lean | Status |
|---|---|---|
| § 1: combinatorial (Hartley) entropy $H(S) = \log_2 |S|$ | `hartleyEntropy`, `hartleyEntropy_nonneg`, `hartleyEntropy_mono` | proved |
| § 1: product additivity & $n$-bit string entropy | `hartleyEntropy_product`, `hartleyEntropy_fin_bool` | proved |
| § 2: probabilistic (Shannon) entropy & Gibbs bound $H(p) \le H(S)$ | `shannonEntropy`, `shannonEntropy_nonneg`, `shannonEntropy_uniform`, `shannonEntropy_le_hartleyEntropy` | proved |
| § 3: conditional & unconditional complexity $K_A(x \mid y)$ in `ℕ∞` | `K`, `Ku`, `K_le_length`, `K_lt_top_iff`, `K_eq_top_iff`, `exists_shortest_program` | proved |
| § 3: unary prefix coding (`1^n 0`), doubled-bit & length-prefixed pairing | `unaryCode`, `unaryDecode_unaryCode_append`, `pairEncode`, `pairDecode_pairEncode`, `lenPrefixEncode`, `lenPrefixEncode_length_le` | proved |
| § 3, Theorem 1: universal method & Optimality Theorem | `universalMethod`, `kolmogorov_optimality_explicit`, `kolmogorov_optimality_theorem`, `IsOptimalIn`, `universalMethod_isOptimalIn` | proved |
| § 3, Theorem 1: Asymptotic Invariance (uniqueness up to $O(1)$) | `kolmogorov_invariance` | proved |
| § 3: binary string counting ($\sum_{k<m} 2^k = 2^m - 1$) & Universal Counting Bound | `binStrLtLength`, `card_binStrLtLength`, `kolmogorov_counting_bound`, `kolmogorov_counting_bound_lt` | proved |
| § 3: incompressibility fraction & existence of incompressible $n$-bit strings | `incompressibility_fraction`, `incompressibility_exists`, `exists_incompressible_string` | proved |
| § 3: identity bound, data processing, conditioning & pairing/chain-rule bounds | `K_le_length_add_const`, `K_map_le`, `K_cond_le_uncond`, `K_pair_le`, `K_pair_le_log`, `K_chain_rule_upper` | proved |
| §§ 1 & 3: tight sandwich between Hartley entropy and algorithmic complexity on $S$ | `hartleyEntropy_sandwiched`, `finsetMethod_upper_bound`, `finset_incompressibility_lower_bound`, `combinatorial_vs_algorithmic` | proved |
| Concrete partial-recursive Gödel numbering, uncomputability of $K$, Kolmogorov–Levin symmetry | — | open |

How the formal statements match the paper:

- **Complexity in `ℕ∞`.** Defining `K A x y : ℕ∞ := sInf { n : ℕ∞ | ∃ p, A p y = some x ∧ (p.length : ℕ∞) = n }`
  captures both finite minimum program lengths and $\infty$ (when no description exists) without
  case-splitting in arithmetic inequalities. `exists_shortest_program` uses well-ordering on `ℕ`
  (`Nat.find`) to extract an achieving shortest program whenever `K A x y < ⊤`.
- **Abstract countable universality (Theorem 1).** Rather than tying the Invariance Theorem to one
  particular machine model (Turing machines, Markov algorithms, or Kleene recursion),
  `universalMethod enum` constructs the universal decoder directly from any countable enumeration
  `enum : ℕ → Method X Y` using the unary prefix code `unaryCode i = 1^i 0`, proving
  `K (universalMethod enum) x y ≤ K (enum i) x y + (i + 1)` unconditionally. `IsOptimalIn 𝒞`
  isolates the exact closure hypothesis (`universalMethod enum ∈ 𝒞`) that Turing universality
  supplies for partial recursive functions, and `kolmogorov_invariance` proves that any two optimal
  methods in `𝒞` differ by a single uniform constant `max c₁ c₂`.
- **Exact finite-set counting and incompressibility.** `binStrOfLength` and `binStrLtLength`
  construct the exact `Finset BinStr` of all strings of length `k` and `< m`, proving
  `(binStrLtLength m).card = 2 ^ m - 1`. Choosing a shortest program for each element of
  `S.filter (fun x => K A x y < m)` yields an injection into `binStrLtLength m`
  (`kolmogorov_counting_bound`), immediately giving both the quantitative incompressibility count
  `incompressibility_fraction` on `Fin n → Bool` and the lower bound
  `finset_incompressibility_lower_bound` on arbitrary nonempty finite sets `S`.
- **Self-delimiting codes and logarithmic chain rule.** Both doubled-bit pairing (`pairEncode`,
  length `2|u| + 2 + |v|`) and little-endian length-prefixed pairing (`lenPrefixEncode`, length
  `≤ |u| + |v| + 2(⌊log₂ |u|⌋ + 1) + 2`) are defined computably with exact round-trip proofs,
  yielding both `K_pair_le` and the sharper logarithmic bounds `K_pair_le_log` and
  `K_chain_rule_upper`.

## Legacy

Kolmogorov's 1965 paper launched **algorithmic information theory** and inspired a rich Soviet and
international literature: Kolmogorov–Martin-Löf randomness (1966), the Kolmogorov–Levin symmetry
of information theorem (Zvonkin & Levin 1970), prefix-free Kolmogorov complexity $KP$ (Levin
1974; Chaitin 1975), Solomonoff–Levin universal semimeasures, and modern applications across
computability theory, randomness, compression, combinatorics (the incompressibility method), and
statistical learning theory.

## To check

- Verify exact section numbering (§ 1–§ 3) and Theorem 1 numbering against a scan of the Russian
  original *Problemy Peredachi Informatsii* 1 (1965), no. 1, 3–11, and the *Problems of Information
  Transmission* 1 (1965), no. 1, 1–7 translation.
- Check Kolmogorov's notation for the base universal complexity ($K_A(x \mid y)$ vs. $K_A(x / y)$
  in the 1965 Russian original).
