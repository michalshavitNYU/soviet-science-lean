## Background

Building directly on I. M. Gelfand's 1941 foundation of commutative Banach algebras
(*Normierte Ringe*, see `1941-gelfand-normierte-ringe`), Gelfand and M. A. Naimark published
this 1943 paper in *Matematicheskii Sbornik* (written in English with a Russian summary). It
created the abstract theory of $C^*$-algebras—called "normed rings with involution" in the
paper—by characterizing the norm-closed self-adjoint subalgebras of bounded linear operators
$\mathcal{B}(H)$ on a Hilbert space purely in terms of Banach algebra and involution axioms.

The paper's influence spans functional analysis, representation theory, harmonic analysis,
noncommutative geometry, and algebraic quantum field theory (where the GNS construction relates
algebraic states to Hilbert-space representations).

## What the paper does

Gelfand and Naimark consider a complex unital Banach algebra $R$ (with unit $e$, $\|e\| = 1$)
equipped with a conjugate-linear, anti-multiplicative involution $x \mapsto x^*$ satisfying six
axioms, of which the three metric/spectral ones are:

- **Axiom 4:** $\|x^* x\| = \|x^*\| \|x\|$,
- **Axiom 5:** $\|x^*\| = \|x\|$,
- **Axiom 6:** $e + x^* x$ has a two-sided inverse for every $x \in R$.

(In a famous conjecture in the paper, Gelfand and Naimark asked whether Axioms 5 and 6 are
consequences of the remaining axioms. From the modern $C^*$-identity $\|x^* x\| = \|x\|^2$,
Axiom 5 is immediate; Glimm–Kadison (1960) and Ono (1959) showed it even from
$\|x^* x\| = \|x^*\|\|x\|$. Axiom 6 was later shown redundant by Fukamiya (1952),
Kelley–Vaught (1953), and Kaplansky (1953).)

The paper establishes two main representation theorems:

1. **Theorem 2 (Commutative Gelfand–Naimark theorem).** Every commutative unital $C^*$-algebra
   $A$ is isometrically $*$-isomorphic to the algebra $C(X, \mathbb{C})$ of all continuous
   complex-valued functions on a compact Hausdorff space $X$ (the space of maximal ideals /
   characters of $A$). The key steps are showing that self-adjoint elements have real spectrum,
   every character preserves the involution, the spectral radius of normal elements equals the
   norm, and the Gelfand transform is an isometric $*$-homomorphism onto a point-separating
   self-adjoint closed subalgebra of $C(X, \mathbb{C})$ (hence surjective by Stone–Weierstrass).
   Via unitization, non-unital commutative $C^*$-algebras are isometrically $*$-isomorphic to
   $C_0(X, \mathbb{C})$ for a locally compact Hausdorff space $X$.
2. **Theorem 1 (Non-commutative Gelfand–Naimark theorem).** Every unital $C^*$-algebra $A$ is
   isometrically $*$-isomorphic to a norm-closed self-adjoint subalgebra of $\mathcal{B}(H)$ for
   some Hilbert space $H$. The proof introduces **positive linear functionals**
   $f(x^* x) \ge 0$, proves the Cauchy–Schwarz inequality for them, constructs for each positive
   functional $f$ a Hilbert space $H_f$ and $*$-representation $\pi_f : A \to \mathcal{B}(H_f)$
   (the **GNS construction**, later generalized by I. E. Segal in 1947), uses the commutative
   theorem on $C^*(1, a^* a)$ together with the Hahn–Banach extension theorem to produce a state
   $f_a$ with $f_a(a^* a) = \|a\|^2$, and forms the Hilbert direct sum
   $\bigoplus_a \pi_{f_a}$ to obtain a faithful isometric $*$-representation. Again, unitization
   extends the theorem to arbitrary non-unital $C^*$-algebras.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| Axiom 5 & $C^*$-identity ($\|x^*\| = \|x\|$, $\|x^* x\| = \|x\|^2$) | `norm_star_eq` | proved |
| Axiom 6 ($1 + x^* x$ invertible) as a theorem | `isUnit_one_add_star_mul_self` | proved |
| Self-adjoint elements have real spectrum | `spectrum_selfAdjoint_real` | proved |
| Spectral radius equals norm ($r(x) = \|x\|$ for normal $x$) | `spectralRadius_eq_norm_of_normal` | proved |
| Characters preserve the involution ($\varphi(x^*) = \overline{\varphi(x)}$) | `character_map_star` | proved |
| Theorem 2: Commutative Gelfand–Naimark (unital, $C(X,\mathbb{C})$) | `commutative_gelfand_naimark` | proved |
| Theorem 2 (non-unital, $C_0(X,\mathbb{C})$) | `commutative_gelfand_naimark_nonunital` | proved |
| Cauchy–Schwarz for positive linear functionals | `positive_functional_cauchy_schwarz` | proved |
| Positivity characterization ($\text{Monotone } f \iff \|f\| = f(1)$) | `positive_functional_iff_norm_eq_map_one` | proved |
| Existence of norm-attaining states ($f(1)=1$, $f(a^* a)=\|a\|^2$) | `exists_norm_attaining_state` | proved |
| GNS representation with cyclic vector | `gns_representation` | proved |
| Theorem 1: Non-commutative Gelfand–Naimark (unital) | `noncommutative_gelfand_naimark` | proved |
| Theorem 1 (non-unital): Faithful representation into $\mathcal{B}(H)$ | `noncommutative_gelfand_naimark_nonunital` | proved |

## How the formal statements match the paper

- **Abstract $C^*$-algebras.** Mathlib's `CStarAlgebra A` (and `NonUnitalCStarAlgebra A`,
  `CommCStarAlgebra A`, `NonUnitalCommCStarAlgebra A`) bundles a complex Banach algebra with a
  conjugate-linear involution satisfying the modern $C^*$-inequality $\|x\|^2 \le \|x^* x\|$
  (`CStarRing`). Both Axiom 5 (`norm_star_eq`) and Axiom 6 (`isUnit_one_add_star_mul_self`) are
  derived as theorems from this definition. Note that `CStarRing.norm_one` also automatically
  gives $\|1\| = 1$ for any nontrivial $C^*$-algebra.
- **Theorem 2 (commutative case).** `commutative_gelfand_naimark` states that for any unital
  commutative $C^*$-algebra `A`, the character space `WeakDual.characterSpace ℂ A` is compact
  Hausdorff and `gelfandStarTransform A : A ≃⋆ₐ[ℂ] C(WeakDual.characterSpace ℂ A, ℂ)` is a
  bijective isometric $*$-algebra isomorphism. `commutative_gelfand_naimark_nonunital` derives
  the non-unital isomorphism `A ≃⋆ₐ[ℂ] C₀(X, ℂ)` on the punctured compact Hausdorff space
  $X = \operatorname{characterSpace}(\mathbb{C}, A^{+1}) \setminus \{\chi_\infty\}$ (locally
  compact Hausdorff) by applying the unital theorem to the minimal unitization `Unitization ℂ A`.
- **Positive functionals and GNS.** Positivity is formalized via Mathlib's spectral order
  `CStarAlgebra.spectralOrder` / `StarOrderedRing` and `PositiveLinearMap` (`A →ₚ[ℂ] ℂ`).
  `exists_norm_attaining_state` proves Gelfand–Naimark's key separation lemma: for any element
  $a$ of a nontrivial unital $C^*$-algebra $A$, applying spectral permanence and character
  duality to the commutative $C^*$-subalgebra $C^*(1, a^* a) = \text{StarAlgebra.elemental } \mathbb{C}\,(a^* a)$
  gives a character attaining $\|a^* a\| = \|a\|^2$, which extends by Hahn–Banach
  (`exists_extension_norm_eq`) to a norm-$1$ functional $g$ with $g(1) = 1$, automatically
  positive by `ContinuousLinearMap.monotone_iff_opNorm_eq_map_one`. `gns_representation` packages
  Mathlib's GNS construction `f.gnsStarAlgHom` with its cyclic vector $\xi = [1] \in f.\text{GNS}$.
- **Theorem 1 (non-commutative case).** `noncommutative_gelfand_naimark` proves that every unital
  $C^*$-algebra $A$ admits a Hilbert space $H$ (constructed in the same universe as $A$ as the
  $\ell^2$-Hilbert direct sum `lp G 2` of the GNS Hilbert spaces $G_a = f_a.\text{GNS}$ over
  $a \in A$, or `PUnit` if $A$ is trivial) and an isometric unital $*$-algebra homomorphism
  $\pi : A \to_{\star} (H \toL[\mathbb{C}] H)$. Since $\pi$ is an isometry from a complete space,
  its range is automatically a norm-closed self-adjoint subalgebra of $\mathcal{B}(H)$.
  `noncommutative_gelfand_naimark_nonunital` extends this to arbitrary non-unital $C^*$-algebras
  via `Unitization.inrNonUnitalStarAlgHom`.
- **Mathlib credits.** The foundational results, Gelfand duality, positive functionals, GNS
  construction, Hahn–Banach extension, and Hilbert $\ell^2$-sums come from Mathlib modules
  authored by Frédéric Dupuis, Jireh Loreaux, Gregory Wickham, Monica Omar, Heather Macbeth, and
  Yury Kudryashov. The non-unital commutative theorem, the norm-attaining state existence lemma,
  GNS cyclicity, the Hilbert direct sum of representations, and both versions of the
  non-commutative Gelfand–Naimark theorem are proved directly in
  `SovietLean/Analysis/GelfandNaimark1943.lean`.

## To check

- Exact section and lemma numbering inside the 1943 *Mat. Sbornik* print (e.g., whether Theorem 1
  is stated in §1 and Theorem 2 in §2, and the exact numbering of the intermediate lemmas on
  positive functionals) should be verified against a physical scan of *Mat. Sbornik* (N.S.)
  12(54) (1943), no. 2, 197–217.
- Verify the exact wording of the Russian summary at the end of the 1943 paper (pp. 216–217).
