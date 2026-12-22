## Background

In 1930 Kurt Gödel proved the completeness theorem for first-order predicate logic and deduced the
compactness theorem for *countable* sets of first-order sentences. At the time, the Löwenheim–Skolem
theorem (1915, 1920) was known primarily in its *downward* direction: every satisfiable countable
theory has a countable model.

In this 1936 German paper in *Matematicheskii Sbornik*, the 26-year-old Anatoly Ivanovich Mal'cev
made two foundational breakthroughs that gave birth to modern model theory:

1. He removed the countability assumption from compactness, proving the **general compactness
   theorem** for first-order languages and theories of *arbitrary* (uncountable) cardinality.
2. He showed how uncountable languages — specifically, adjoining a constant symbol $c_a$ for every
   element $a$ of an arbitrary set $A$ — turn compactness into a general-purpose mathematical
   engine: it yields the **upward Löwenheim–Skolem theorem** (showing that infinite first-order
   theories have models of arbitrarily large cardinality and can never be categorical), and it
   inaugurates the **local method**, by which a global structure on an uncountable set is inferred
   from local structures on its finite subsets.

(Because the paper was published in Russian-hosted *Matematicheskii Sbornik* in German during the
late 1930s, its results were initially overlooked in the West and independently rediscovered a
decade later by Henkin (1949) and A. Robinson (1951); Tarski had also announced the upward
Löwenheim–Skolem theorem in 1934 for countable languages.)

## What the paper does

### § 1. Compactness for arbitrary cardinality

Mal'cev considers first-order languages and sets of axioms $T$ of *arbitrary* cardinality —
allowing uncountably many constant, function, and relation symbols. He proves that:

- $T$ is satisfiable (has a model) if and only if every finite subset $T_0 \subseteq T$ is
  satisfiable;
- equivalently, a sentence $\varphi$ is a semantic consequence of $T$ ($T \models \varphi$) if and
  only if $T_0 \models \varphi$ for some finite subset $T_0 \subseteq T$.

Whereas countable compactness follows from a sequential enumeration of sentences, arbitrary
cardinality requires transfinite methods (such as well-ordering / Zorn's lemma, or ultraproducts in
the modern Łoś proof).

### § 2. The generalized Skolem theorem (Upward Löwenheim–Skolem) and non-categoricity

Mal'cev's signature application of uncountable compactness is the **upward Löwenheim–Skolem
theorem** (which he calls the *generalized Skolem theorem*):

- **Arbitrarily large finite models:** If a theory $T$ has models of cardinality $\ge n$ for every
  $n \in \mathbb{N}$, then adjoining $\mathbb{N}$-many new constants $\{c_i : i \in \mathbb{N}\}$
  and the axioms $c_i \neq c_j$ ($i \neq j$) produces a finitely satisfiable theory; by
  compactness, $T$ has an infinite model.
- **Arbitrary infinite cardinalities:** More generally, if $T$ has an infinite model, then for any
  infinite cardinal $\kappa \ge \max(|L|, \aleph_0)$, adjoining $\kappa$-many pairwise distinct
  constants $\{c_\alpha : \alpha < \kappa\}$ gives a finitely satisfiable theory, hence a model of
  cardinality $\ge \kappa$; combining with downward Löwenheim–Skolem yields a model of exact
  cardinality $\kappa$.
- **Non-categoricity:** Consequently, no first-order theory with an infinite model can characterize
  its models up to isomorphism — it always admits non-isomorphic infinite models of distinct
  cardinalities.
- **Proper elementary extensions:** Applying the same constant-adjunction argument to the
  *elementary diagram* of an infinite structure $M$ produces proper elementary extensions of any
  strictly larger cardinality $\kappa > |M|$ (with $|L| \le \kappa$).

### § 3. The local method in algebra and combinatorics

Mal'cev observed that the technique of introducing one constant symbol $c_v$ for every element $v$
of an arbitrary (possibly uncountable) set $V$ converts "local" statements about finite subsets
into finite satisfiability of a first-order theory:

- If a global combinatorial or algebraic property on $V$ can be expressed by first-order sentences
  over constants $\{c_v : v \in V\}$ (with finitely many symbols per sentence), then the property
  holds globally on $V$ if and only if it holds on every finite subset $S \subseteq V$.
- Classic archetypes of this method include the **De Bruijn–Erdős local graph $k$-coloring theorem**
  (an arbitrary graph is $k$-colorable iff every finite subgraph is $k$-colorable) and
  **Mal'cev's local linear order theorem / Szpilrajn's extension theorem** (a relation on an
  arbitrary set extends to a strict linear order iff its restriction to every finite subset does;
  in particular every partial order extends to a linear order). Mal'cev later applied this exact
  paradigm to group theory (1941), proving local theorems for linear groups, solvable groups, and
  orderable groups.

## What the Lean file proves

The Lean file `SovietLean/Logic/Malcev1936Compactness.lean` formalizes Mal'cev's arbitrary-cardinality
compactness theorem, the arbitrarily large finite models criterion, the upward Löwenheim–Skolem
theorem and its non-categoricity / proper elementary extension corollaries, and two full
applications of Mal'cev's local method — all in Lean 4 without `sorry`, depending only on standard
axioms (`propext`, `Classical.choice`, `Quot.sound`).

It builds on Mathlib's `FirstOrder.Language` library (by Aaron Anderson, Jesse Michael Han, Floris
van Doorn, and Mathlib contributors), in particular its ultraproduct proof of compactness and
Skolem-hull Löwenheim–Skolem machinery.

| Paper | Lean | Status |
|---|---|---|
| § 1: general compactness theorem for arbitrary-cardinality languages & theories | `malcev_compactness` | proved |
| § 1: compactness of first-order semantic consequence ($T \models \varphi \iff \exists T_0 \subseteq T$ finite, $T_0 \models \varphi$) | `malcev_consequence_compactness` | proved |
| § 2: arbitrarily large finite models imply an infinite model (via $\mathbb{N}$-many distinct constants) | `satisfiable_infinite_of_arbitrarily_large_finite` | proved |
| § 2: generalized Skolem / upward Löwenheim–Skolem for every $\kappa \ge \max(|L|, \aleph_0)$ | `malcev_upward_lowenheim_skolem` | proved |
| § 2: upward Löwenheim–Skolem from arbitrarily large finite models | `malcev_upward_lowenheim_skolem_of_arbitrarily_large_finite` | proved |
| § 2: no first-order theory with an infinite model is categorical | `malcev_non_categorical_infinite` | proved |
| § 2: arbitrarily large elementary extensions via elementary diagram + compactness | `exists_elementaryEmbedding_card_ge_via_compactness` | proved |
| § 2: proper elementary extension of prescribed cardinality $\kappa > |M|$ | `malcev_elementary_extension_card_eq`, `malcev_proper_elementary_extension` | proved |
| Local method: De Bruijn–Erdős / Mal'cev local graph $k$-coloring theorem on arbitrary `V` | `local_graph_k_coloring` | proved |
| Local method: local-to-global strict linear order extension theorem on arbitrary `V` | `local_strict_linear_order` | proved |
| Local method: Szpilrajn's extension theorem (every partial order extends to a linear order) | `szpilrajn_extension`, `partialOrder_extends_to_linearOrder` | proved |
| Mal'cev's 1941 group-theoretic local theorems (linear / solvable / orderable groups) | — | open |

How the formal statements match the paper:

- **Arbitrary cardinality via universe polymorphism.** Every theorem is stated for an arbitrary
  Mathlib language `L : FirstOrder.Language.{u, v}` with no countability restriction on function
  or relation symbols (`L.card : Cardinal.{max u v}` can be arbitrarily large). `malcev_compactness`
  bridges Mathlib's `Finset`-based `Theory.isSatisfiable_iff_isFinitelySatisfiable` to the standard
  set-theoretic `∀ T₀ ⊆ T, T₀.Finite → T₀.IsSatisfiable` formulation, and
  `malcev_consequence_compactness` derives semantic consequence compactness from it via
  `T ⊨ᵇ φ ↔ ¬(T ∪ {∼φ}).IsSatisfiable`.
- **Direct constant-adjunction proofs.** Both `satisfiable_infinite_of_arbitrarily_large_finite`
  and `exists_elementaryEmbedding_card_ge_via_compactness` carry out Mal'cev's exact syntactic
  method: adjoining a type of new constants `L[[ℕ]]` or `L[[M]][[α]]`, adding the pairwise
  inequality axioms `distinctConstsTheory` (`c_a ≠ c_b`), verifying finite satisfiability by
  embedding the finitely many mentioned constants into a sufficiently large model, and invoking
  `malcev_compactness`.
- **Genuine compactness proofs of the local theorems.** Rather than proving graph coloring or
  Szpilrajn's theorem via Tychonoff's theorem or Zorn's lemma directly, both `local_graph_k_coloring`
  and `local_strict_linear_order` construct explicit first-order languages of cardinality $|V| + k$
  and $|V| + 1$ (`colorLang V k` and `orderLang V`) with one constant symbol per element of the
  arbitrary (possibly uncountable) type `V`, build finite local models on the always-nonempty
  carrier `Option V`, invoke `malcev_compactness`, and read off the global coloring or strict
  linear order directly from the resulting model. `szpilrajn_extension` and
  `partialOrder_extends_to_linearOrder` then follow by combining `local_strict_linear_order` with
  elementary finite induction on `S.card`.

## Legacy

Mal'cev's 1936 paper is widely regarded as one of the founding documents of modern model theory and
algebraic logic. The arbitrary-cardinality compactness theorem became the central tool of model
theory (elementary extensions, saturated models, nonstandard analysis, Robinson's model
completeness), and Mal'cev's local method opened an entire branch of infinite group theory and
universal algebra — later expanded in his landmark 1941 paper *On a general method for obtaining
local theorems in group theory* (*Ivanovo Ped. Inst. Uch. Zap.* 1, 3–9).

## To check

- Verify against a scan of *Matematicheskii Sbornik* (N.S.) 1(43) (1936), no. 3, 323–336 (and
  Wells's 1971 English translation, Chapter 1):
  - the exact section numbering and titles in the 1936 paper (in particular the split between
    propositional/first-order compactness in § 1 and the generalized Skolem theorem / applications
    in § 2–§ 3);
  - the exact page range of Chapter 1 in Wells (1971), *The Metamathematics of Algebraic Systems*.
