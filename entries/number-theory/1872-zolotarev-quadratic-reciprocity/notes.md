## Background

Yegor Ivanovich Zolotarev (1847–1878) was one of the foremost members of P. L. Chebyshev's
Saint Petersburg school of mathematics, known for his work on algebraic integers, quadratic forms,
elliptic integrals, and approximation theory before his premature death in a railway accident at
age 31. While serving as *Privatdozent* at the University of Saint Petersburg, he published this
short French note in *Nouvelles Annales de Mathématiques* (1872), giving an entirely new, purely
combinatorial proof of Legendre's law of quadratic reciprocity based on the sign of permutations.

Zolotarev's Theorem I — that the Legendre symbol $\left(\frac{k}{p}\right)$ is the sign of the
multiplication permutation $x \mapsto kx \pmod{p}$ — is now universally known as **Zolotarev's
lemma**. Later authors — notably Lerch (1896), Frobenius (1914), and Rousseau (1991) — extended
Zolotarev's characterization to composite odd moduli (identifying the sign of multiplication on
$\mathbb{Z}/n\mathbb{Z}$ with the Jacobi symbol) and streamlined the final comparison via the
Chinese Remainder Theorem.

## What the paper does

1. **Zolotarev's Lemma (Theorem I, pp. 354–355).** For an odd prime $p$ and an integer $k$ not
   divisible by $p$, let $\mu_{k, p}$ permute $(1) = (1, 2, \ldots, p - 1)$ by mapping each $x$ to
   the least positive residue of $kx \pmod{p}$. Picking a primitive root $a$ modulo $p$ and writing
   $k \equiv a^f \pmod{p}$, multiplication by $a$ permutes $(4) = (1, a, a^2, \ldots, a^{p-2})$ by
   a single $(p - 1)$-cycle, equivalent to $p - 2$ transpositions. Hence $\mu_{k, p}$ takes
   $(p - 2)f$ transpositions; since $p - 2$ is odd, its sign (*caractère*) is $(-1)^f =
   \left(\frac{k}{p}\right)$.
2. **Supplementary laws (remarked on p. 356).** Zolotarev notes without writing out the details
   that the quadratic characters of $-1$ and $2$ follow immediately from Theorem I.
3. **Fiber-wise modular shifts are even (Theorem II, pp. 356–357).** For distinct odd primes $p, q$,
   shifting every element of $(6) = (1, 2, \ldots, pq - 1)$ congruent to $r \pmod{p}$ ($r \ne 0$) by
   $\lambda_r p \pmod{pq}$ yields sequence $(7)$. Within each congruence class modulo $p$, this is a
   power of a circular substitution of odd length $q$ (equivalent to $q - 1$ transpositions), so
   $(7)$ has sign $+1$.
4. **Transpose inversion count (Theorem III, pp. 357–358).** Sorting the residue-class
   rearrangement $(8) = (q, 2q, \ldots, (p - 1)q, 1, 1 + q, \ldots, 1 + (p - 1)q, 2, 2 + q, \ldots)$
   back to $(6)$ by moving $1, 2, \ldots, q - 1$, then $1 + q, \ldots, 2q - 1$, etc., requires
   exactly $\frac{q(q - 1)}{2}\frac{p(p - 1)}{2}$ adjacent transpositions, whose parity matches
   $\frac{p - 1}{2}\frac{q - 1}{2}$. Thus $(8)$ has sign $(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$.
5. **Two evaluations of the mixed sequence $(9)$ (pp. 358–362).** Consider
   $$(9) = (q, 2q, \ldots, (p - 1)q,\; p, p + q, \ldots, p + (p - 1)q,\; 2p, 2p + q, \ldots) \pmod{pq}.$$
   - *First evaluation (pp. 358–360):* Applying the same $\sigma$ transpositions (with
     $(-1)^\sigma = \left(\frac{q}{p}\right)$ by Theorem I) to each of the $q$ blocks of length
     $p - 1$ reduces $(9)$ to a sequence of type $(7)$, which is even by Theorem II. Since $q$ is
     odd, $(9)$ has sign $(-1)^{\sigma q} = \left(\frac{q}{p}\right)$.
   - *Second evaluation (pp. 360–362):* Writing $jp = \rho_j q + \beta_j$ (Eq. (10)), cyclic shifts
     of odd length $p$ within each block congruent to $jp \pmod{q}$ reduce $(9)$ to $(11)$ without
     changing the sign. Applying the same $\delta$ transpositions (with $(-1)^\delta =
     \left(\frac{p}{q}\right)$) across the $p$ rows $\beta_j + iq$ takes $\delta p$ transpositions
     to reach $(8)$, which has sign $(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$ by Theorem III. Since $p$
     is odd, $(9)$ has sign $\left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$.
   Equating the two expressions yields Legendre's law of quadratic reciprocity (p. 362):
   $$\left(\frac{q}{p}\right) = \left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}}.$$

## What the Lean file proves

Every theorem is proved **directly by Zolotarev's permutation-sign method**, without invoking
Mathlib's `legendreSym.quadratic_reciprocity`, `jacobiSym.quadratic_reciprocity`, or Mathlib's
supplementary laws for $-1$ and $2$.

| Paper | Lean | Status |
|---|---|---|
| Sign homomorphism for $\mu_{a, n}$ | `sign_mulPerm_mul` | proved |
| Théorème I (pp. 354–355): $\operatorname{sign}(\mu_{a, p}) = \left(\frac{a}{p}\right)$ | `zolotarev_lemma` | proved |
| Restriction from $\mathbb{Z}/n\mathbb{Z}$ to $\{1, \ldots, n - 1\}$ preserves sign | `sign_mulPerm_nonzero` | proved |
| First supplementary law (p. 356): $\operatorname{sign}(\mu_{-1, n}) = (-1)^{(n-1)/2}$ | `sign_mulPerm_neg_one` | proved |
| Second supplementary law (p. 356): $\operatorname{sign}(\mu_{2, n}) = (-1)^{(n^2-1)/8}$ | `sign_mulPerm_two` | proved |
| Théorème II (pp. 356–357): fiber-shift permutations `(7)` are even | `theorem_II` | proved |
| p. 358: exact inversion count $\binom{p}{2}\binom{q}{2}$ of sequence `(8)` | `card_inversions_transpose` | proved |
| Théorème III (pp. 357–358): $\operatorname{sign}(\beta^{-1}\circ\alpha) = (-1)^{\frac{p-1}{2}\frac{q-1}{2}}$ | `theorem_III` | proved |
| pp. 358–360: first evaluation of `(9)`, $\operatorname{sign}(\gamma^{-1}\circ\beta) = \operatorname{sign}(\mu_{q, p})$ | `sign_seq9_first` | proved |
| pp. 360–362: second evaluation of `(9)`, $\operatorname{sign}(\gamma^{-1}\circ\alpha) = \operatorname{sign}(\mu_{p, q})$ | `sign_seq9_second` | proved |
| p. 362: $\operatorname{sign}(\mu_{q, p})\operatorname{sign}(\mu_{p, q}) = (-1)^{\frac{p-1}{2}\frac{q-1}{2}}$ | `zolotarev_sign_reciprocity` | proved |
| p. 362: $\left(\frac{q}{p}\right) = \left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$ | `quadratic_reciprocity` | proved |
| p. 362: $\left(\frac{q}{p}\right)\left(\frac{p}{q}\right) = (-1)^{\frac{p-1}{2}\frac{q-1}{2}}$ | `quadratic_reciprocity_mul` | proved |
| CRT sign product identity for coprime odd moduli $p, q$ | `sign_mulPerm_mul_coprime` | proved |
| Odd-modulus multiplicativity $\operatorname{sign}(\mu_{a, mn}) = \operatorname{sign}(\mu_{a, m})\operatorname{sign}(\mu_{a, n})$ | `sign_mulPerm_mul_modulus` | proved |
| Composite-modulus Zolotarev theorem: $\operatorname{sign}(\mu_{a, n}) = J(a \mid n)$ | `zolotarev_jacobi` | proved |
| Jacobi reciprocity via Zolotarev's permutation-sign proof | `jacobi_reciprocity` | proved |
| Supplementary laws for Legendre and Jacobi symbols | `legendre_at_neg_one`, `legendre_at_two`, `jacobi_at_neg_one`, `jacobi_at_two` | proved |

How the formal statements match the paper:

- **Adjoining $0$.** Zolotarev works with arrangements of $\{1, 2, \ldots, p - 1\}$ (Eq. (1)) and
  $\{1, 2, \ldots, pq - 1\}$ (Eq. (6)). Adjoining $0$ at the front yields `ZMod p` and `ZMod (p * q)`
  without changing any permutation sign (since $0$ is fixed in every multiplication permutation and
  participates in zero inversions of the transpose). To confirm this explicitly,
  `sign_mulPerm_nonzero` proves that restricting `mulPerm n a ha` to `{x : ZMod n // x ≠ 0}` leaves
  its sign unchanged.
- **Bijections $\alpha, \beta, \gamma$.** On `Fin p × Fin q`:
  - `rowMajorEquiv p q` is $\alpha(i, j) = qi + j$,
  - `colMajorEquiv p q` is $\beta(i, j) = pj + i$,
  - `mixedCRTEquiv p q` is $\gamma(i, j) = (qi + pj) \bmod pq$.
  Under this identification, $\beta^{-1} \circ \alpha$ (or $\alpha \circ \beta^{-1}$) is Zolotarev's
  sequence `(8)` (with $0$ prepended), and $\gamma \circ \beta^{-1}$ is Zolotarev's sequence `(9)`
  (with $0$ prepended). The algebraic identity
  $$\beta^{-1} \circ \alpha = (\gamma^{-1} \circ \beta)^{-1} \circ (\gamma^{-1} \circ \alpha)$$
  captures Zolotarev's double evaluation of `(9)` cleanly for *all* coprime odd positive integers
  $p, q$ (not only primes), yielding `zolotarev_sign_reciprocity`.
- **Theorem I (`zolotarev_lemma`).** Follows Zolotarev's p. 355 primitive-root proof step-by-step:
  `IsCyclic.exists_generator` supplies a primitive root $g \in (\mathbb{Z}/p\mathbb{Z})^\times$,
  `sign_mulPerm_generator` proves that multiplication by $g$ is a single $(p - 1)$-cycle of sign
  $-1$ via `Equiv.Perm.IsCycle.sign`, and writing $a \equiv g^f \pmod p$ matches $(-1)^f$ with
  `legendreSym p a` using only the definitional characterizations `legendreSym.eq_one_iff` and
  `legendreSym.eq_neg_one_iff` from `Mathlib.NumberTheory.LegendreSymbol.Basic`.
- **Supplementary laws (`sign_mulPerm_neg_one`, `sign_mulPerm_two`).** Proved directly by exact
  inversion counts (`card_inversions_neg_one` gives $\binom{n-1}{2}$ inversions for negation;
  `card_inversions_two` gives literally $\frac{n^2 - 1}{8} = \binom{(n+1)/2}{2}$ inversions for
  doubling modulo odd $n$).
- **Composite moduli and the Jacobi symbol.** Both the CRT product proof for coprime odd $p, q$
  (`sign_mulPerm_mul_coprime`) and the general odd-modulus multiplicativity
  (`sign_mulPerm_mul_modulus`, valid even when $\gcd(m, n) > 1$, proved via Theorem II on the
  division bijection $(x, y) \mapsto x + my$) are formalized, yielding `zolotarev_jacobi` and
  `jacobi_reciprocity` using only the definitional unfolding of `jacobiSym` (`one_right`,
  `mul_right'`, `legendreSym.to_jacobiSym`).

## Remarks on terminology

- ***Disposition* ("arrangement").** Zolotarev uses *disposition* for an ordered listing of a finite
  set (a permutation viewed in one-line notation) and *substitution circulaire* for a cyclic
  permutation.
- ***Caractère* ("character").** Zolotarev introduces the word *caractère* on p. 354 for the sign
  ($+1$ or $-1$) of a permutation, echoing Legendre's "quadratic character" (*caractère quadratique*,
  p. 356).

## Errata in the original

The following misprints were observed on the NUMDAM scan of the 1872 printing and are preserved with
translator's notes in `translation.md`:

1. **p. 354, byline:** Printed *Privatdoceht* for *Privatdocent*.
2. **p. 354, equation label (3):** Printed `3)` without the opening parenthesis.
3. **p. 357, Theorem III:** The text describes sequence `(8)` as containing "first $p - 1$ numbers
   congruent to $0 \pmod{q}$, then $p - 1$ numbers congruent to $1$, and so on". There are actually
   $p$ numbers congruent to each nonzero residue modulo $q$ (e.g. $1, 1 + q, \ldots, 1 + (p - 1)q$),
   as correctly displayed in `(8)` itself, used in the transposition count on pp. 357–358, and stated
   correctly for sequence `(9)` on p. 358.
4. **p. 359, first displayed equation:** Printed $q = \lambda_1 p + \alpha$ without the subscript
   $1$ on $\alpha_1$.
5. **p. 359, middle:** Printed $\mu_2 = \lambda'_i$ if $\alpha'_i = 2$, placing the prime on
   $\lambda$ and $\alpha$ rather than on the index $i'$.
6. **p. 360, line 1 and display:** Printed *Le même chose* (for *La même chose*) and omits the comma
   after $2p + 2q$ in $2p + 2q\ldots,$.
7. **p. 360, bottom:** States "Thus one may make circular substitutions of order $q$, since these
   substitutions are equivalent to $q - 1$ transpositions." In the step immediately following
   (pp. 360–361), each block $jp, jp + q, \ldots, jp + (p - 1)q$ has length $p$, so the circular
   substitutions performed are of order $p$, equivalent to $p - 1$ (still an even number of)
   transpositions.
8. **p. 361, middle and bottom:** Omits the comma between $2$ and $3$ in $1, 2\;\; 3, \ldots, q - 1$,
   and the final display on p. 361 prints
   $q, 2q, \ldots, (p - 1)q, 1 + q, 2 + q, \ldots, 1 + 2q, 2 + 2q, \ldots$ instead of sequence `(8)`
   ($q, 2q, \ldots, (p - 1)q, 1, 1 + q, \ldots, 1 + (p - 1)q, 2, 2 + q, \ldots$), even though p. 362
   immediately applies Theorem III to it.

## To check

- **Second reader for the French translation:** `translation.md` is an AI draft translated from the
  NUMDAM scan and has not yet been checked by a second human reader.
- **Historical references:** Exact citations for Lerch (1896) and Frobenius (1914) extensions of
  Zolotarev's lemma were not checked against primary scans in this entry.
- **Existing English translations:** No published full English translation of the 1872 French paper
  was found in a brief check; modern expositions (e.g. Rousseau 1991, Duke–Hopkins 2005) paraphrase
  the proof rather than translating the 1872 note.
