## Background

Andrei Andreyevich Markov (1856–1922) wrote this paper at the age of twenty-three in St. Petersburg,
building directly on the work of his teachers Aleksandr Korkin (1837–1908) and Yegor Zolotarev
(1847–1878) in Chebyshev's St. Petersburg school. In their 1873 memoir *Sur les formes quadratiques*
(*Mathematische Annalen* 6, p. 366), Korkin and Zolotarev stated that the sharp upper bound on the
arithmetic minimum $M(f) = \inf_{(x,y) \in \mathbb{Z}^2 \setminus \{(0,0)\}} |f(x, y)|$ of an
indefinite binary quadratic form $f(x, y) = a x^2 + 2 b x y + c y^2$ of positive Gauss determinant
$D = b^2 - a c$ is $\sqrt{\frac{4}{5} D}$ (attained uniquely up to equivalence by
$f_0 = \sqrt{\frac{4}{5} D}(x^2 - x y - y^2)$), and that for all inequivalent forms the sharp bound
drops to $\sqrt{\frac{1}{2} D}$ (attained by $f_1 = \sqrt{\frac{1}{2} D}(x^2 - 2 x y - y^2)$).

In this 1879 paper — the first of two *Mathematische Annalen* memoirs — Markov discovers the
entire discrete part of what is now called the **Markov spectrum** above the accumulation point
$\frac{2}{3}\sqrt{D}$ (equivalently, $\frac{1}{3}\sqrt{\Delta}$ in terms of the modern discriminant
$\Delta = 4 D$, or below $3$ in the reciprocal normalization $\sqrt{\Delta} / M(f)$). He computes
the third extremal form $f_2 = \sqrt{\frac{4 D}{221}}(5 x^2 - 11 x y - 5 y^2)$ and tabulates the
first ten extremal forms $f_0, \ldots, f_9$ (pp. 405–406), corresponding to the first ten **Markov
numbers** $1, 2, 5, 13, 29, 34, 89, 169, 194, 233$. In the closing sentence ("*Nous nous proposons
de revenir en detail sur ce sujet dans une autre occasion*"), Markov promises a sequel: in that
second memoir (*Mathematische Annalen* 17 (1880), 379–399), he explicitly linked the periodic
sequences $(J')$ constructed here to the positive integer solutions of the Diophantine equation
$m^2 + m_1^2 + m_2^2 = 3 m m_1 m_2$ and their associated quadratic forms.

## What the paper does

Markov writes binary forms with Gauss's convention $f(x, y) = a x^2 + 2 b x y + c y^2$ and positive
determinant $D = b^2 - a c$ (so the modern discriminant is $\Delta = 4 D$), and denotes absolute
value by parentheses $(A) = |A|$.

1. **Reduction and bi-infinite continued fractions (pp. 382–385).** Every indefinite form
   $(a_0, b_0, c_0)$ is equivalent via continued-fraction substitutions (5) and a shift to a
   *reduced* form whose quadratic equation $a_0 \xi^2 + 2 b_0 \xi + c_0 = 0$ has positive root
   $\xi_0 > 1$ and negative root $-1/\eta_0 \in (-1, 0)$. Applying the elementary substitutions
   $x_\mu = \alpha_\mu x_{\mu+1} + y_{\mu+1}, y_\mu = x_{\mu+1}$ forward and backward generates a
   doubly infinite chain $(F)$ of equivalent reduced forms $(a_\kappa, b_\kappa, c_\kappa)$ encoded
   by a doubly infinite sequence of positive integers
   $(J) = (\ldots, \alpha_{-1}, \alpha_0, \alpha_1, \ldots)$.
2. **Characterization of the minimum (pp. 385–388).** Assuming without loss of generality that
   $\xi_0 > 2$ (setting aside the golden form $f_0$), Markov splits $(x_0, y_0)$ according to the
   sign of $x_0 / y_0$ and uses Legendre's convergent criterion to show that
   $M(f) = \inf_\kappa |a_\kappa| = L \sqrt{D}$, where
   $$\frac{2}{L_\kappa} = \frac{2\sqrt{D}}{|a_\kappa|} = \alpha_\kappa + [0; \alpha_{\kappa+1}, \alpha_{\kappa+2}, \ldots] + [0; \alpha_{\kappa-1}, \alpha_{\kappa-2}, \ldots] \qquad \text{Eq. (17)}.$$
3. **Equivalence of reduced forms (pp. 388–392).** Expanding the matrix entries of any unimodular
   substitution ($\alpha \delta - \beta \gamma = \pm 1$) into continued fractions (19), Markov
   proves that two reduced forms are equivalent if and only if their sequences $(J)$ coincide up to
   a shift or a reversal.
4. **Combinatorial classification of sequences with $L_\kappa \ge \frac{2}{3}$ (pp. 392–402).**
   * Digits $\ge 3$, isolated $2$s (`1, 2, 1`), and isolated $1$s (`<3, 2, 1, 2`) all force
     $L_\kappa < \frac{2}{3}$ (p. 392).
   * Using the exact continued-fraction identity $\frac{1}{2 + 1/g} + \frac{1}{1 + \frac{1}{1 + 1/g}} = 1$
     (pp. 393, 395), Markov proves that outside the four special sequences $(J_0) = \overline{1}$,
     $(J_1) = \overline{2}$, $(J_\infty) = \ldots 1,1,2,2,1,1 \ldots$, and
     $(J^\infty) = \ldots 2,2,1,1,2,2 \ldots$, every admissible sequence has the form $(J')$ in which
     pairs $2, 2$ separate blocks of $2 r_\kappa$ ones.
   * The derived sequence $(R) = (\ldots, r_{-1}, r_0, r_1, \ldots)$ satisfies three mirror-comparison
     conditions (1)–(3) on p. 397, which are both necessary and sufficient for $L_\kappa \ge 2/3$.
   * Conditions (1)–(3) imply that $|r_\lambda - r_\mu| \le 1$ for all $\lambda, \mu$ (pp. 398–399),
     allowing the same block-length reduction to iterate to a tower $(\Phi): R, S, T, \ldots$ of
     derived sequences (the Christoffel / Sturmian hierarchy).
   * Whenever one derived sequence is constant, $(J')$ is periodic and $\inf L_\kappa > 2/3$, giving
     infinitely many equivalence classes above $\frac{2}{3}\sqrt{D}$. Whenever one derived sequence
     has a single defect $\delta \pm 1$ in a sea of $\delta$'s, $(J')$ attains $L_\kappa = 2/3$
     exactly, giving infinitely many inequivalent classes with minimum $\frac{2}{3}\sqrt{D}$,
     illustrated explicitly by $\frac{2}{3}\sqrt{D}(x^2 - \sqrt{5}\,xy - y^2)$ and
     $\frac{2}{3}\sqrt{D}(x^2 - (2\sqrt{2} - 1)xy - \sqrt{2}\,y^2)$ (pp. 382, 397).
5. **Finiteness, rationality, and the table of the first ten forms (pp. 402–406).** If
   $L_\kappa \ge l > \frac{2}{3}$ for all $\kappa$, the mirrored match length $2 j$ around any
   `2, 2, 1, 1` junction is uniformly bounded by $2 j'$, forcing the descending bounds (28)–(29)
   to terminate in finitely many steps with only finitely many integer parameters. Hence only
   finitely many classes have $M(f) \ge l \sqrt{D}$; all are periodic, hence have rational ratios
   $b/a, c/a$ and attain their minimum at finite integer pairs. The paper concludes with the table
   of the first ten extremal forms $f_0, \ldots, f_9$ (pp. 405–406).

## What the Lean file proves

`SovietLean/NumberTheory/Markov1879QuadraticForms.lean` formalizes both the core theory of Markov
triples and Markov binary quadratic forms (connecting the 1879 table to the Diophantine tree
developed in Markov's 1880 sequel) and key direct theorems from the 1879 memoir itself.

| Paper / Markov Theory | Lean | Status |
|---|---|---|
| Vieta involution on `a² + b² + c² = 3 a b c` | `markov_vieta_a`, `markov_vieta_b`, `markov_vieta_c`, `markov_vieta_a_invol` | proved |
| Generalized Markov–Hurwitz bound (`a² + b² + c² = K a b c ⇒ K ≤ 3`) | `hurwitz_equation_le_three` | proved |
| Pairwise coprimality of Markov triples | `markov_coprime_ab`, `markov_coprime_bc`, `markov_coprime_ac` | proved |
| Classification of singular Markov triples (`(1,1,1)` and perms of `(1,1,2)`) | `markov_singular_classification` | proved |
| Strict descent (`0 < 3 a b - c < b`) and ascent (`3 a c - b > c`, `3 b c - a > c`) | `markov_strict_descent`, `markov_ascent_b`, `markov_ascent_a` | proved |
| Markov's Tree Theorem: every solution is generated from `(1,1,1)` | `markov_tree_complete` | proved |
| Infinitude of Markov numbers (Fibonacci & Pell families) | `markov_fib_family`, `markov_pell_family`, `infinite_markov_numbers` | proved |
| `GL₂(ℤ)`-invariance of discriminant `Δ` and infimum `M(f)` (p. 389) | `transform_disc_unimodular`, `transform_infAbs_unimodular` | proved |
| Existence & uniqueness of `(k, l)` with `m₁ k ≡ m₂ (mod m)`, `k² + 1 = l m` | `markov_kl_existsUnique` | proved |
| Discriminant `Δ(f_m) = 9 m² - 4` and upper bound `M(f_m)/√Δ ≤ 1/√(9 - 4/m²)` | `markovForm_disc`, `markovForm_infAbs_le` | proved |
| Markov spectrum constants `√(9 - 4/m²)` strictly increase and converge to `3` | `markovConst_bounds`, `markovConst_strictMono`, `markovConst_tendsto_three` | proved |
| Exact minima of `f₀` (`1/√5`), `f₁` (`1/√8`), and `f₂` (`5/√221`, p. 381) | `goldenForm_exact_minimum`, `silverForm_exact_minimum`, `markovFormFive_exact_minimum` | proved |
| Korkin–Zolotarev / Markov bound `M(f) ≤ √(Δ / 5) = √(4 D / 5)` (p. 381) | `korkin_zolotarev_markov_bound` | proved |
| Continued-fraction identity `1/(2 + 1/g) + 1/(1 + 1/(1 + 1/g)) = 1` (pp. 393, 395) | `markov_cf_identity` | proved |
| Digit & isolated-digit exclusions for `L_κ ≥ 2/3` (p. 392) | `markov_digit_ge_three_lt`, `markov_isolated_two_lt`, `markov_isolated_one_lt` | proved |
| Balancedness theorem `|r_i - r_j| ≤ 1` for derived sequences `(R)` (pp. 397–399) | `markov_derived_seq_balanced` | proved |
| Exact Gauss determinant `D` for Markov's two irrational threshold forms (pp. 382, 397) | `markov_threshold_form_inf_det`, `markov_threshold_form_sup_det` | proved |
| Verification of all ten forms `f₀, …, f₉` in Markov's 1879 table (pp. 405–406) | `markov_table_1879_verified` | proved |

How the formal statements match the paper:

- **Discriminant vs. Gauss determinant.** Markov writes $a x^2 + 2 b x y + c y^2$ with Gauss
  determinant $D = b^2 - a c$. In Lean, `BinQuadForm` stores $f(x, y) = a x^2 + b x y + c y^2$
  with modern discriminant `disc := b ^ 2 - 4 * a * c` and `gaussDet := disc / 4`, so
  $\sqrt{\Delta / 5} = \sqrt{\frac{4}{5} D}$ and
  $\frac{1}{\sqrt{9 - 4/m^2}} \sqrt{\Delta} = \sqrt{\frac{4 m^2}{9 m^2 - 4} D}$.
- **Equivalence of forms.** On p. 389 Markov defines equivalence via integer substitutions with
  $\alpha \delta - \beta \gamma = \pm 1$ (i.e., $\mathrm{GL}_2(\mathbb{Z})$, including improper
  equivalence). Both `transform_disc_unimodular` and `transform_infAbs_unimodular` are proved for
  the full group $\det M = \pm 1$ (which includes $\mathrm{SL}_2(\mathbb{Z})$).
- **Proof of `korkin_zolotarev_markov_bound`.** Rather than passing through doubly infinite
  continued-fraction chains, the Lean proof gives a self-contained elementary $\mathrm{GL}_2(\mathbb{Z})$
  reduction: assuming $M = M(f) > \sqrt{\Delta / 5}$, pick a primitive vector with $M \le |f(x_1, y_1)| < 2 M$,
  complete it via Bézout's identity to a unimodular matrix, shift to achieve $0 \le B \le A < 2 M$,
  and evaluate at $(0, 1)$ and $(1, -1)$ to reach a contradiction via the identity
  $(2 M - u)^2 + 4 M u = 4 M^2 + u^2 \ge 5 M^2$.
- **Exact minimum of `f₂` (`m = 5`).** `markovFormFive_exact_minimum` proves $|5 x^2 - 11 x y - 5 y^2| \ge 5$
  on $\mathbb{Z}^2 \setminus \{(0, 0)\}$ via the identity $(10 x - 11 y)^2 - 221 y^2 = 20 k$,
  showing $k = \pm 1, \pm 3, \pm 4$ are quadratic non-residues mod $13$, $k = \pm 2$ are quadratic
  non-residues mod $17$, and $k = 0$ is impossible by $13$-adic descent.
- **Proof of `markov_derived_seq_balanced`.** Minimizing $|i - j|$ among counterexamples
  $|r_i - r_j| \ge 2$ yields a clean 15-line proof directly from Markov's three conditions (1)–(3)
  without needing Markov's auxiliary sub-cases $(C)$ and $(C')$.
- **Markov's 1879 table.** For even Markov numbers $m \in \{2, 34, 194\}$ ($f_1, f_5, f_8$), the
  standard Markov form $m x^2 + (3 m - 2 k) x y + (l - 3 k) y^2$ has all coefficients even, so
  Markov divides out the factor of $2$ (and applies the reflection $y \mapsto -y$, switching the
  sign of the middle term) to list primitive integer forms in the table. All ten forms in the table
  are verified in `markov_table_1879_verified`.

## Remarks on the text

- **Absolute value notation.** As explained in the footnote on p. 382, Markov writes $(A)$ for
  $|A|$ throughout the paper (e.g., $(f)$, $(a_\kappa)$, $(\frac{x_0}{y_0} - \xi_0)$).
- **Clever integrality step on p. 387.** In Case (II), Markov deduces
  $\frac{x_0}{y_0} + \frac{1}{\eta_0} \ge 2$ from $\xi_0 > 2$ and $|\frac{x_0}{y_0} - \xi_0| \le \frac{1}{|y_0|}$.
  At first glance this looks tight when $|y_0|$ is small, since $\xi_0 - \frac{1}{|y_0|}$ can be
  arbitrarily close to $2 - \frac{1}{|y_0|}$. However, because $x_0$ and $y_0$ are integers of the
  same sign, the strict inequality $\frac{x_0}{y_0} > 2 - \frac{1}{|y_0|}$ implies $|x_0| > 2|y_0| - 1$,
  hence $|x_0| \ge 2 |y_0|$, i.e., $\frac{x_0}{y_0} \ge 2$ on its own!
- **Sign of $f_4, f_7, f_8$.** For non-Fibonacci/non-Pell asymmetric Markov triples like
  $(2, 5, 29)$, $(2, 29, 169)$, and $(5, 13, 194)$, the outer coefficients $a$ and $-c$ differ
  ($29$ vs. $-31$, $169$ vs. $-181$, $97$ vs. $-98$), whereas for the palindromic Fibonacci and
  Pell forms ($f_0, f_1, f_2, f_3, f_5, f_6, f_9$) we have $c = -a$.

## Errata in the original

- **p. 382:** prints *des nombres rationelles* (for *rationnels*).
- **p. 387:** prints $(a_0), (a_1), a_2), (a_3), \ldots$ (missing the opening parenthesis before $a_2$).
- **p. 388:** writes "*chercher le minimum $\frac{2}{L}$ de la somme (17)*"; this should be the
  *maximum* (supremum) $\frac{2}{L}$, corresponding to the minimum (infimum) $L$ of $L_\kappa$.
  Also writes $a_\kappa = L_\kappa \sqrt{D}$ where $(a_\kappa) = L_\kappa \sqrt{D}$ is meant.
- **p. 389:** prints $\frac{x}{y} = \frac{\alpha \frac{x'}{y'} + \beta'}{\gamma \frac{x'}{y'} + \delta'}$
  with stray primes on $\beta', \delta'$.
- **p. 390:** prints $a' \xi'^2 + 2 b' \xi + c' = 0$ (missing the prime on the linear $\xi$);
  prints *compertible* (for *compatible*) and *an aura* (for *on aura*) in the footnote.
- **p. 394, Eq. (23):** the middle line prints $\xi_{\kappa-\mu'-1} > 2$ where
  $\eta_{\kappa-\mu'-1} > 2$ is intended.
- **p. 399, $(R')$ and p. 400, $(S')$:** prints $r_0$ once in place of $r^0$ in $(R')$, and $s_0$
  twice in place of $s^0$ in $(S')$.
- **p. 401:** prints $(I)$ instead of $(J)$, and labels both the sequence and its reversal $(J)$.
- **p. 402:** prints $> 1$ instead of $\ge 1$ on the first and last terms of the display
  $\alpha_{\kappa \mp 2} = \alpha_{\kappa \pm 3} > 1, \ldots$; and uses an ambiguous $\ge$/$>$
  symbol in $L_\kappa \ge l$.
- **p. 403, Eq. (28):** the first line prints $j_0 < j'$ instead of $j_0 \le j'$ (compare the line
  above (28) and Eq. (29)).
- **p. 404:** prints $j^0$ with a superscript instead of $j_0$.
- **p. 405:** prints the period as $\beta_0, \beta_1, \ldots, \beta_{q-1}, \beta_q$, although the
  continued fractions immediately above have period length $q$ ($\beta_0, \ldots, \beta_{q-1}$).
  Also prints *indéterminée* ("indeterminate") instead of *indéfinie* ("indefinite") in the closing
  theorem and in the table header on pp. 405–406.
- **p. 406, table row $f_7$:** the left column prints $f_0, f_1, f_2, f_2, f_4, f_5, f_6$, repeating
  $f_2$ in place of $f_3$.

## To check

- **Second-reader review of the translation** against the GDZ scan of *Mathematische Annalen* 15
  (1879), pp. 381–406 (`PPN235181684_0015`), especially the continued-fraction displays in
  Eqs. (19), (23), (26), and the table on pp. 405–406.
- **Existing translations:** No published full English translation of the 1879 memoir was found
  (a Russian translation appeared in Markov's *Selected Works*, 1948, and modern expositions such as
  Cassels, *An Introduction to Diophantine Approximation*, Ch. II, and Aigner, *Markov's Theorem
  and 100 Years of the Uniqueness Conjecture*, present the theory in modern form); this should be
  double-checked.
- **Full formalization of the continued-fraction classification (pp. 385–404):** Formalizing the
  bi-infinite continued-fraction expansion of reduced forms, the characterization
  $M(f) = \inf_\kappa L_\kappa \sqrt{D}$, and the finiteness theorem for $l > \frac{2}{3}$ (Eqs. (28)–(29)) remains an
  inviting follow-up.
