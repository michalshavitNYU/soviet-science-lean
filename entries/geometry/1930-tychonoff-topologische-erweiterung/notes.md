## Background

Andrey Nikolayevich Tychonoff (Tikhonov, 1906–1993) wrote *Über die topologische Erweiterung von Räumen* (*Mathematische Annalen* **102** (1930), pp. 544–561; received 25 June 1929) while a young student of P. S. Alexandroff in the Moscow topological school. Following Alexandroff and Urysohn's theory of *bicompact* (modern compact) spaces and Urysohn's 1925 metrization theorem (for which Tychonoff had already solved the closing problem in *Math. Ann.* **95** (1926), pp. 139–142), a central question of general topology was to characterize exactly which topological spaces can be embedded into a compact Hausdorff space—that is, which spaces admit a compact Hausdorff *topological extension* (*Erweiterung*, or compactification).

In this single eighteen-page paper, Tychonoff answered the question completely and introduced three tools that became permanent cornerstones of twentieth-century mathematics:

1. **The product topology and Tychonoff's compactness theorem (§1, *Satz I*)**: arbitrary Cartesian products of compact spaces—in particular the **Tychonoff cubes** $[0, 1]^I$ of arbitrary cardinality—are compact.
2. **Completely regular (Tychonoff) spaces (§2)**: the separation axiom $T_{3\frac{1}{2}}$ expressing that every point can be separated from every closed set not containing it by a continuous $[0, 1]$-valued function.
3. **The cube embedding and compactification construction (§2, *Satz II* and *Hauptsatz*)**: embedding $X$ via all continuous maps $X \to [0, 1]$ into $[0, 1]^{C(X, [0, 1])}$ and taking the closure—the construction later analyzed by Eduard Čech (1937) and Marshall Stone (1937) and known today as the **Stone–Čech compactification** $\beta X$.

## What the paper does

1. **§1 — Product spaces and Tychonoff's product theorem (*Satz I*).** Tychonoff defines the topological product of an arbitrary family of spaces (using finite-coordinate basic open neighborhoods—the modern product topology, generalizing the countable Hilbert cube $[0, 1]^{\mathbb N}$ of Urysohn) and proves that the cube $[0, 1]^I$ (and more generally an arbitrary product of bicompact spaces) is bicompact. In his 1930 proof, Tychonoff uses the Alexandroff–Urysohn characterization of bicompactness via complete accumulation points and centered families of closed sets (the finite intersection property, FIP), extending a centered family via transfinite recursion / well-ordering (later streamlined by Bourbaki and Cartan via ultrafilters).
2. **§2 — Completely regular spaces.** A ($T_1$) topological space $X$ is called **completely regular** (*vollständig regulär*) if for every closed set $F \subseteq X$ and every point $x \notin F$, there exists a continuous function $f : X \to [0, 1]$ such that $f(x) = 0$ and $f(y) = 1$ for all $y \in F$. By Urysohn's lemma, every normal $T_1$ space—and hence every compact Hausdorff space—is completely regular. Moreover, complete regularity is hereditary (preserved by subspaces and inducing maps) and preserved by arbitrary Cartesian products, and every completely regular $T_1$ space is automatically Hausdorff ($T_2$).
3. **§2 — Embedding into a Tychonoff cube (*Satz II*).** For a completely regular $T_1$ space $X$, let $\mathcal{F} = C(X, [0, 1])$ (or any separating family of cardinality at most the weight of $X$). The canonical evaluation map
   $$\Phi : X \longrightarrow [0, 1]^{\mathcal{F}}, \qquad \Phi(x)(f) = f(x),$$
   is continuous, injective (points are separated by $\mathcal{F}$), and a homeomorphism onto its image (for any open neighborhood $V \ni x$, a separating function $f \in \mathcal{F}$ with $f(x) = 0$ and $f|_{V^c} = 1$ witnesses $V \supseteq \Phi^{-1}(\{p \mid p(f) \neq 1\})$). Conversely, since $[0, 1]^I$ is completely regular and Hausdorff, any space embedding into some $[0, 1]^I$ is completely regular and $T_1$.
4. **§2 — Existence and characterization of compactifications (*Hauptsatz*).** Taking the closure
   $$K = \overline{\Phi(X)} \subseteq [0, 1]^{\mathcal{F}}$$
   inside the compact Hausdorff cube $[0, 1]^{\mathcal{F}}$ produces a compact Hausdorff space containing $X$ as a dense subspace. Combining this with the fact that every compact Hausdorff space is normal (hence completely regular and $T_1$) and that complete regularity and $T_1$ are hereditary yields **Tychonoff's characterization theorem**: a topological space embeds into a compact Hausdorff space (equivalently, admits a dense compact Hausdorff compactification) if and only if it is completely regular and $T_1$. Furthermore, every continuous map $f : X \to [0, 1]$ extends uniquely to a continuous map $F : K \to [0, 1]$—literally given by the coordinate projection $p \mapsto p(f)$ restricted to $K$—establishing the Stone–Čech extension property for $[0, 1]$-valued continuous functions.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| §1 — FIP characterization of compactness | `SovietLean.Tychonoff1930.compact_iff_fip` | proved |
| §1, Satz I — Tychonoff cube $[0, 1]^I$ is compact | `SovietLean.Tychonoff1930.tychonoff_cube_compact` | proved |
| §1, Satz I — arbitrary product of compact sets | `SovietLean.Tychonoff1930.tychonoff_isCompact_univ_pi` | proved |
| §1, Satz I — arbitrary product of compact spaces | `SovietLean.Tychonoff1930.tychonoff_product_compact` | proved |
| §1, Satz I — product compact $\iff$ all factors compact | `SovietLean.Tychonoff1930.tychonoff_product_compact_iff` | proved |
| §2 — normal $T_1$ space is completely regular | `SovietLean.Tychonoff1930.normal_t1_isCompletelyRegular` | proved |
| §2 — compact Hausdorff space is completely regular | `SovietLean.Tychonoff1930.compact_t2_isCompletelyRegular` | proved |
| §2 — complete regularity is hereditary (inducing maps) | `SovietLean.Tychonoff1930.isCompletelyRegular_inducing` | proved |
| §2 — subspaces of completely regular spaces | `SovietLean.Tychonoff1930.isCompletelyRegular_subtype` | proved |
| §2 — arbitrary products of completely regular spaces | `SovietLean.Tychonoff1930.isCompletelyRegular_pi` | proved |
| §2 — completely regular $T_1$ space is Hausdorff | `SovietLean.Tychonoff1930.isCompletelyRegular_t1_t2` | proved |
| §2, Satz II — Tychonoff embedding theorem | `SovietLean.Tychonoff1930.tychonoff_embedding` | proved |
| §2, Satz II — completely regular $T_1 \iff$ cube embedding | `SovietLean.Tychonoff1930.isCompletelyRegular_t1_iff_exists_cube_embedding` | proved |
| §2, Hauptsatz — `tychonoffCompactification X` is compact | `SovietLean.Tychonoff1930.tychonoffCompactification_compact` | proved |
| §2, Hauptsatz — `tychonoffCompactification X` is Hausdorff | `SovietLean.Tychonoff1930.tychonoffCompactification_t2` | proved |
| §2, Hauptsatz — image of $X$ is dense | `SovietLean.Tychonoff1930.tychonoffCompactificationMap_denseRange` | proved |
| §2, Hauptsatz — canonical map is an embedding | `SovietLean.Tychonoff1930.tychonoffCompactificationMap_isEmbedding` | proved |
| §2, Hauptsatz — existence of compactification | `SovietLean.Tychonoff1930.tychonoff_compactification_exists` | proved |
| §2, Hauptsatz — embedding into compact $T_2 \iff$ Tychonoff | `SovietLean.Tychonoff1930.isCompletelyRegular_t1_iff_compact_t2_extension` | proved |
| §2, Hauptsatz — dense compact $T_2$ ext. $\iff$ Tychonoff | `SovietLean.Tychonoff1930.isCompletelyRegular_t1_iff_dense_compact_t2_extension` | proved |
| §2 / Stone–Čech — unique extension of $f \in C(X, [0, 1])$ | `SovietLean.Tychonoff1930.tychonoffCompactification_extends_unique` | proved |

## How the formal statements match the paper

- **Historical *bikompakt* = modern `CompactSpace`.** In 1930 Moscow topology terminology, *bikompakt* (Alexandroff–Urysohn) means that every open cover has a finite subcover (equivalently, every centered family of closed sets has nonempty intersection), i.e., Mathlib's `CompactSpace`. Tychonoff states *Satz I* primarily for cubes $[0, 1]^I$ (formalized as `tychonoff_cube_compact`) and notes the general product of bicompact spaces (`tychonoff_product_compact`, `tychonoff_isCompact_univ_pi`, and the equivalence `tychonoff_product_compact_iff` when all factors are nonempty).
- **Separation of `IsCompletelyRegular` and `T1Space`.** Tychonoff's spaces satisfy the $T_1$ axiom (singletons are closed) as part of the ambient definition of a topological space. In Lean, we define `IsCompletelyRegular X` directly as the functional separation of closed sets from outside points by maps in `C(X, Set.Icc (0 : ℝ) 1)`. Separating `[T1Space X]` lets hereditary stability (`isCompletelyRegular_inducing`, `isCompletelyRegular_subtype`) and arbitrary product stability (`isCompletelyRegular_pi`) hold without separation hypotheses, while the Hausdorff, embedding, and compactification theorems state `[T1Space X]` explicitly.
- **Cardinality of the cube index set.** Tychonoff also refines the index set cardinality to the topological weight of $X$ (embedding a space of weight $\mathfrak m$ into $[0, 1]^{\mathfrak m}$). Using the full function space $\iota = C(X, [0, 1])$ yields the canonical evaluation map `tychonoffEval X` at the same universe level `u` as `X : Type u` and simultaneously makes the closure `tychonoffCompactification X` satisfy the exact Stone–Čech unique extension property `tychonoffCompactification_extends_unique` for all $f \in C(X, [0, 1])$.
- **FIP edge case for the empty space.** In `compact_iff_fip`, quantifying over all finite subsets `ℱ : Finset (Set X)` with `↑ℱ ⊆ 𝒞` (including `ℱ = ∅`, whose empty intersection is `Set.univ`) makes the equivalence hold unconditionally even when `X` is empty.
- **Mathlib credits.** Product compactness (`tychonoff_cube_compact`, `tychonoff_isCompact_univ_pi`, `tychonoff_product_compact`) builds on Mathlib's ultrafilter proof of Tychonoff's theorem (`isCompact_univ_pi` / `Pi.compactSpace` in `Mathlib.Topology.Compactness.Compact`, due to Johannes Hölzl, Patrick Massot, Yury Kudryashov, and Mathlib topology contributors). `normal_t1_isCompletelyRegular` invokes Mathlib's Urysohn's lemma (`exists_continuous_zero_one_of_isClosed` in `Mathlib.Topology.UrysohnsLemma`, by Yury Kudryashov), and `Set.Icc (0 : ℝ) 1` uses `Mathlib.Topology.UnitInterval`. The FIP equivalence, hereditary and product stability of complete regularity, Hausdorffness, the Tychonoff embedding theorem, the compactification construction, the characterization equivalences, and the unique continuous extension property are proved directly in `SovietLean/Geometry/Tychonoff1930Compactness.lean`.

## Idea of the proofs

- **FIP characterization (`compact_iff_fip`).** Taking complements turns a collection $\mathcal{C}$ of closed sets with empty intersection into an open cover $\{F^c \mid F \in \mathcal{C}\}$ of $X$, and a finite subcollection with empty intersection into a finite subcover.
- **Product stability of complete regularity (`isCompletelyRegular_pi`).** Given closed $F \subseteq \prod_{i} X_i$ and $x \notin F$, the open neighborhood $F^c \ni x$ contains a basic product neighborhood $\bigcap_{i \in s} \pi_i^{-1}(U_i)$ for a finite set $s$. Separating each $x_i$ from $U_i^c$ by $g_i : X_i \to [0, 1]$ and taking the finite pointwise maximum $y \mapsto \max_{i \in s} g_i(y_i)$ yields a continuous function vanishing at $x$ and identically $1$ on $F$.
- **Tychonoff embedding (`tychonoff_embedding`).** Continuity of $\Phi = \text{tychonoffEval}$ is coordinatewise continuity; injectivity separates $x \neq y$ using the closed singleton $\{y\}$; and the inducing property uses that for any open $V \ni x$, a separating $f \in C(X, [0, 1])$ satisfies $x \in \Phi^{-1}(\{p \mid p(f) \neq 1\}) \subseteq V$.
- **Compactification and unique extension (`tychonoff_compactification_exists`, `tychonoffCompactification_extends_unique`).** The closure $K = \overline{\Phi(X)}$ in $[0, 1]^{C(X, [0, 1])}$ is closed in a compact Hausdorff space, hence compact Hausdorff, and contains $\Phi(X)$ densely. For any $f \in C(X, [0, 1])$, the projection $p \mapsto p(f)$ is continuous on $K$ and restricts to $f$ on $X$; uniqueness follows because two continuous maps into the Hausdorff space $[0, 1]$ that agree on a dense subset are equal.

## To check

- Exact theorem numbering (*Satz I*, *Satz II*, *Hauptsatz*, and section subdivisions in §§1–3, including Tychonoff's weight bound $\mathfrak m$ and the normal/non-normal examples such as the Tychonoff plank) against a scan of *Mathematische Annalen* **102** (1930), pp. 544–561.
- Whether any published English translation of *Über die topologische Erweiterung von Räumen* exists.
