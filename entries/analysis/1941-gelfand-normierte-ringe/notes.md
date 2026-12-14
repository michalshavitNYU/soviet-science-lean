## Background

I. M. Gelfand's 1941 memoir *Normierte Ringe* (*Matematicheskii Sbornik* (N.S.) **9**(51),
3–24, written in German) founded the general theory of commutative Banach algebras—which
Gelfand called *normierte Ringe* ("normed rings"). Using the correspondence between maximal
ideals and complex-valued homomorphisms, Gelfand represented every commutative unital complex
Banach algebra $A$ as an algebra of continuous functions on a compact Hausdorff space,
unifying spectral theory, harmonic analysis, and ring theory and yielding a celebrated
conceptual proof of Norbert Wiener's $1/f$ theorem on absolutely convergent Fourier series.

## What the paper does

Let $A$ be a unital complex Banach algebra (a *normed ring* in Gelfand's terminology; Gelfand
assumes commutativity and $\|e\| = 1$, though the first group of results holds without
commutativity and almost all hold without $\|e\| = 1$).

1. **Spectral foundations.** Using complex-analytic properties of the resolvent
   $R(\lambda) = (\lambda e - x)^{-1}$, Gelfand shows that every element has nonempty spectrum,
   establishes the spectral radius formula
   $$r(x) = \max_{\lambda \in \sigma(x)} |\lambda| = \lim_{n \to \infty} \|x^n\|^{1/n},$$
   and proves the **Gelfand–Mazur theorem**: a complex Banach division algebra is isomorphic to
   $\mathbb C$.
2. **Maximal ideals and multiplicative linear functionals.** Every maximal ideal $\mathfrak M$
   of a commutative complex Banach algebra $A$ is closed, so $A / \mathfrak M$ is a complex
   Banach field and hence isomorphic to $\mathbb C$ by Gelfand–Mazur. This identifies maximal
   ideals bijectively with nonzero multiplicative linear functionals (characters)
   $\varphi : A \to \mathbb C$ via $\mathfrak M = \ker \varphi$, assigning to each $x \in A$
   the unique scalar $x(\mathfrak M) = \varphi(x) \in \mathbb C$ with
   $x - x(\mathfrak M) e \in \mathfrak M$. Moreover, every unital algebra homomorphism
   $A \to \mathbb C$ is automatically continuous with $|\varphi(x)| \le \|x\|$ (and operator
   norm $1$ when $\|e\| = 1$).
3. **The compact Hausdorff maximal ideal space and Gelfand representation.** Equipped with the
   weak-* topology (Gelfand's topology on maximal ideals), the character space $\mathfrak M(A)$
   is compact and Hausdorff (and nonempty whenever $A$ is nontrivial). The **Gelfand
   representation**
   $$x \longmapsto \hat x \in C(\mathfrak M(A), \mathbb C), \qquad \hat x(\varphi) = \varphi(x),$$
   is a norm-contractive algebra homomorphism whose range $\hat x(\mathfrak M(A))$ equals the
   spectrum $\sigma(x)$ and whose sup-norm satisfies
   $$\|\hat x\|_\infty = r(x) = \lim_{n \to \infty} \|x^n\|^{1/n}.$$
   In particular, **Gelfand's invertibility criterion** holds: $x \in A$ is invertible in $A$ if
   and only if $\hat x$ never vanishes on $\mathfrak M(A)$—equivalently, if and only if $\hat x$
   is invertible in $C(\mathfrak M(A), \mathbb C)$ (the abstract principle behind Wiener's
   theorem).
4. **The radical and semisimplicity.** The kernel of the Gelfand representation coincides with
   Gelfand's *Radikal* $\bigcap_{\mathfrak M} \mathfrak M$ (the intersection of all maximal
   ideals) and with the set of generalized nilpotent (quasinilpotent) elements satisfying
   $r(x) = \lim_{n \to \infty} \|x^n\|^{1/n} = 0$. Consequently, the Gelfand representation is
   injective if and only if $A$ is semisimple (has trivial radical).

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Nonempty spectrum | `SovietLean.Gelfand1941.spectrum_nonempty` | proved |
| Spectral radius formula | `SovietLean.Gelfand1941.spectral_radius_formula` | proved |
| Gelfand–Mazur theorem | `SovietLean.Gelfand1941.gelfand_mazur` | proved |
| Automatic continuity of characters | `SovietLean.Gelfand1941.algHom_continuous` | proved |
| Character values lie in spectrum | `SovietLean.Gelfand1941.character_apply_mem_spectrum` | proved |
| Pointwise bound $\|\varphi(a)\| \le \|a\|$ | `SovietLean.Gelfand1941.character_norm_apply_le` | proved |
| Operator norm bound $\|\varphi\| \le 1$ | `SovietLean.Gelfand1941.character_opNorm_le_one` | proved |
| Operator norm $\|\varphi\| = 1$ (when $\|1\| = 1$) | `SovietLean.Gelfand1941.character_opNorm_eq_one` | proved |
| Kernel of a character is maximal | `SovietLean.Gelfand1941.character_ker_isMaximal` | proved |
| Character space is compact Hausdorff | `SovietLean.Gelfand1941.characterSpace_compact_t2` | proved |
| Gelfand transform is norm-contractive | `SovietLean.Gelfand1941.gelfandTransform_norm_le` | proved |
| Every maximal ideal is closed | `SovietLean.Gelfand1941.maximal_ideal_isClosed` | proved |
| Quotient $A / M \cong \mathbb C$ | `SovietLean.Gelfand1941.quotient_maximal_ideal_equiv_complex` | proved |
| Maximal ideals $\leftrightarrow$ characters | `SovietLean.Gelfand1941.existsUnique_character_ker_eq` | proved |
| Codimension-1 characterization of $M$ | `SovietLean.Gelfand1941.existsUnique_sub_algebraMap_mem_maximal` | proved |
| Nonempty character space | `SovietLean.Gelfand1941.characterSpace_nonempty` | proved |
| Gelfand invertibility criterion | `SovietLean.Gelfand1941.isUnit_iff_gelfandTransform_ne_zero` | proved |
| Wiener-style invertibility corollary | `SovietLean.Gelfand1941.isUnit_iff_isUnit_gelfandTransform` | proved |
| Range of Gelfand transform equals spectrum | `SovietLean.Gelfand1941.range_gelfandTransform_eq_spectrum` | proved |
| Sup-norm equals spectral radius ($\mathbb R_{\ge 0}^\infty$) | `SovietLean.Gelfand1941.gelfandTransform_nnnorm_eq_spectralRadius` | proved |
| Sup-norm equals spectral radius ($\mathbb R$) | `SovietLean.Gelfand1941.gelfandTransform_norm_eq_spectralRadius` | proved |
| Sup-norm equals $\lim_{n\to\infty} \|a^n\|^{1/n}$ | `SovietLean.Gelfand1941.gelfandTransform_norm_eq_lim_pow_norm` | proved |
| Kernel of Gelfand transform = radical | `SovietLean.Gelfand1941.gelfandTransform_eq_zero_iff_mem_maximal` | proved |
| Kernel of Gelfand transform = $\{r(a) = 0\}$ | `SovietLean.Gelfand1941.gelfandTransform_eq_zero_iff_spectralRadius_zero` | proved |
| Radical = quasinilpotent elements | `SovietLean.Gelfand1941.gelfandTransform_eq_zero_iff_quasinilpotent` | proved |
| Semisimplicity $\leftrightarrow$ injectivity | `SovietLean.Gelfand1941.gelfandTransform_injective_iff` | proved |

## How the formal statements match the paper

- **Normed ring vs. Banach algebra.** Gelfand's commutative *normed ring* with unit becomes
  `[NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]`. The first 11 results hold without
  commutativity and are stated for `[NormedRing A]`.
- **Unit norm $\|e\| = 1$.** Gelfand assumes $\|e\| = 1$; in Mathlib this is the separate class
  `NormOneClass A`. Only `character_opNorm_eq_one` needs `[NormOneClass A]`. Passing through
  Mathlib's unitization (`quasispectrum.norm_le_norm_of_mem`) yields `‖φ a‖ ≤ ‖a‖`,
  `‖φ.toCLM‖ ≤ 1`, and `‖gelfandTransform ℂ A a‖ ≤ ‖a‖` even without `NormOneClass A`.
- **Maximal ideal space and Gelfand transform.** Mathlib models the maximal ideal space as
  `WeakDual.characterSpace ℂ A` (nonzero continuous multiplicative linear functionals in the
  weak-* topology) and defines the Gelfand representation as
  `WeakDual.gelfandTransform ℂ A : A →ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ)`. The theorem
  `existsUnique_character_ker_eq` establishes the exact one-to-one correspondence between
  `Ideal.IsMaximal` ideals of $A$ and elements of `WeakDual.characterSpace ℂ A`, while
  `algHom_continuous` confirms that continuity is automatic for every algebraic homomorphism
  `A →ₐ[ℂ] ℂ`.
- **Spectral radius.** Mathlib defines `spectralRadius ℂ a : ℝ≥0∞` as the supremum of `‖λ‖₊`
  over the quasispectrum (which coincides with the supremum over `spectrum ℂ a` in the unital
  case). We state the sup-norm identity in both `ℝ≥0∞` and `ℝ`, together with the real-valued
  limit `‖a ^ n‖ ^ (1 / n : ℝ) → ‖WeakDual.gelfandTransform ℂ A a‖`.
- **Mathlib credits.** The underlying Banach-algebra, character-space, and Gelfand-transform
  infrastructure is due to Mathlib contributors—especially Jireh Loreaux and Frédéric Dupuis—in
  `Mathlib.Analysis.Normed.Algebra.GelfandFormula`, `Mathlib.Analysis.Normed.Algebra.Spectrum`,
  `Mathlib.Analysis.Normed.Algebra.Basic`, `Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace`,
  and `Mathlib.Analysis.CStarAlgebra.GelfandDuality`.

## Idea of the proofs

- **Spectral foundations.** If $\sigma(a)$ were empty, the resolvent
  $R(\lambda) = (\lambda e - a)^{-1}$ would be a bounded entire function vanishing at infinity,
  hence $R \equiv 0$ by Liouville's theorem, contradicting invertibility. Comparing the Laurent
  series of $R(\lambda)$ at infinity with its maximal disc of analyticity yields the spectral
  radius formula. Gelfand–Mazur follows immediately: choose $\lambda \in \sigma(a)$; then
  $a - \lambda e$ is non-invertible and hence $0$.
- **Maximal ideals and characters.** Since the group of units is open (every element within
  distance $1$ of $e$ is invertible by Neumann series), the closure of a proper ideal remains
  proper; hence every maximal ideal $M$ is closed. The quotient $A / M$ is therefore a complex
  Banach field, so Gelfand–Mazur gives $A / M \cong \mathbb C$ and yields a character
  $\varphi : A \to \mathbb C$ with $\ker \varphi = M$, unique because $a - \varphi(a) e \in M$.
- **Compactness and Gelfand representation.** Every character satisfies $|\varphi(a)| \le \|a\|$
  because $\varphi(a) \in \sigma(a)$, so `characterSpace ℂ A` is a weak-*-closed subset of the
  dual ball of radius $\|1\|$, hence compact Hausdorff by Banach–Alaoglu. If $a$ is not a unit,
  the proper ideal $(a)$ extends by Zorn's lemma to a maximal ideal $M$, whose character
  vanishes at $a$; this proves the invertibility criterion and shows
  $\operatorname{range}(\hat a) = \sigma(a)$. Taking suprema over $\sigma(a)$ identifies
  $\|\hat a\|_\infty$ with the spectral radius $r(a) = \lim_{n \to \infty} \|a^n\|^{1/n}$, from
  which the characterizations of the radical and semisimplicity follow directly.

## To check

- Exact section and theorem (*Satz*) numbering in the original 1941 *Matematicheskii Sbornik*
  9(51), 3–24 text, so labels can cite Gelfand's own *Satz* numbers verbatim after checking a
  scan.
- Exact bibliographic details (volume and page numbers) of reprints and any published English
  translation (e.g., Gelfand's *Collected Papers*, Springer; AMS Translations).
