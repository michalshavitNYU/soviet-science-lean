## Background

Pavel Sergeyevich Alexandrov (Alexandroff, 1896–1982)—co-founder with P. S. Urysohn of the
Moscow school of topology—published *Untersuchungen über Gestalt und Lage abgeschlossener Mengen
beliebiger Dimension* (*Annals of Mathematics* (2) **30**, 1928–1929, pp. 101–187) as the
culmination of his program to synthesize point-set topology and combinatorial (algebraic) topology.

Prior to Alexandrov's 1928–1929 memoir, homology and combinatorial topology were largely confined
to finite polyhedra and triangulated manifolds (Poincaré, Brouwer, Alexander), while dimension
theory and compact metric spaces belonged to set-theoretic topology (Lebesgue, Brouwer, Urysohn,
Menger). Alexandrov bridged the two worlds with a single extraordinarily fruitful construction:
the **nerve of a covering** (*Nerv einer Überdeckung*). By replacing an arbitrary compact space
$X$ with an inverse ("projective") spectrum of nerves of progressively finer coverings, Alexandrov
extended homology, duality (generalizing Alexander duality to arbitrary closed subsets of $S^n$),
and homological dimension theory to arbitrary compact metric spaces—laying the direct foundation
for Čech homology and cohomology, sheaf cohomology, and modern topological data analysis.

Because Alexandrov died in 1982, the memoir remains under copyright in Russia (life + 70 years),
even though pre-1931 publications are in the public domain in the United States. Accordingly, this
entry hosts no translation or scan; it provides mathematical notes and a complete Lean 4
formalization of the core combinatorial, geometric, and metric nerve theorems of Chapters I–II.

## What the paper does

### 1. Abstract simplicial complexes, skeletons, simplicial maps, and contiguity (Ch. I)

An **abstract simplicial complex** $K$ on a vertex set $V$ is a family of nonempty finite subsets
(simplices) closed under taking nonempty faces. Its combinatorial dimension satisfies
$\dim K \le n$ if every simplex $\sigma \in K$ has $|\sigma| \le n + 1$, and its
**$k$-skeleton** $K^{(k)} = \{\sigma \in K \mid |\sigma| \le k + 1\}$ is again a simplicial
complex of dimension $\le k$.

A vertex map $f : V \to W$ is **simplicial** ($K \to L$) if $f(\sigma) \in L$ for all
$\sigma \in K$. Two simplicial maps $f, g : K \to L$ are **contiguous** (*benachbart*) if
$$f(\sigma) \cup g(\sigma) \in L \qquad \text{for every } \sigma \in K.$$
Contiguity is reflexive on simplicial maps, symmetric, and preserved by pre- and post-composition
with simplicial maps.

### 2. The nerve of a covering, order–dimension, and refinement contiguity (Ch. I)

For any covering (or arbitrary family of sets) $\mathcal{U} = \{U_i\}_{i \in I}$ of a space $X$,
Alexandrov defines the **nerve** $N(\mathcal{U})$ to be the abstract simplicial complex on the
index set $I$ whose simplices are the nonempty finite subsets $\sigma \subseteq I$ with
$$\bigcap_{i \in \sigma} U_i \neq \emptyset.$$
In particular, vertices $\{i\}$ correspond to nonempty sets $U_i$, and edges $\{i, j\}$ correspond
to nonempty intersections $U_i \cap U_j$.

- **Order–Dimension Theorem:** A covering $\mathcal{U}$ has **order** $\le k$ (*Ordnung $\le k$*)
  if every point $x \in X$ belongs to at most $k$ sets of $\mathcal{U}$. Alexandrov proves the
  exact correspondence
  $$\dim N(\mathcal{U}) \le n \iff \operatorname{ord}(\mathcal{U}) \le n + 1,$$
  directly linking Lebesgue–Brouwer covering dimension to the combinatorial dimension of nerves.
- **Refinement Projections & Contiguity Theorem:** If $\mathcal{V} = \{V_j\}_{j \in J}$ refines
  $\mathcal{U} = \{U_i\}_{i \in I}$, any choice function $\pi : J \to I$ satisfying
  $V_j \subseteq U_{\pi(j)}$ for all $j$ induces a simplicial map
  $\pi : N(\mathcal{V}) \to N(\mathcal{U})$. Although $\pi$ is highly non-unique, Alexandrov
  proves that **any two refinement projections $\pi_1, \pi_2 : J \to I$ are contiguous**, and
  that the composition of refinements $\mathcal{W} \to \mathcal{V} \to \mathcal{U}$ is contiguous
  to any direct refinement $\mathcal{W} \to \mathcal{U}$. This uniqueness up to contiguity is the
  reason projective spectra and Čech/Alexandrov homology groups are canonical invariants.

### 3. Geometric realization $|K|$, piecewise-linear maps, and linear homotopy (Ch. I–II)

For a finite vertex set $V$, the **geometric realization** $|K|$ embeds in the standard simplex
$\Delta^V = \{p : V \to \mathbb{R} \mid p_v \ge 0,\; \sum_v p_v = 1\}$ as the set of barycentric
combinations whose support $\operatorname{supp}(p) = \{v \mid p_v \neq 0\}$ lies in $K$:
$$|K| = \bigcup_{\sigma \in K} |\sigma| \subseteq \Delta^V.$$
As a finite union of closed subsets of the compact simplex $\Delta^V$, $|K|$ is both **closed**
and **compact** in $\mathbb{R}^V$.

Every simplicial map $f : K \to L$ extends canonically to the continuous piecewise-linear map
$$|f|(p)(w) = \sum_{f(v) = w} p(v),$$
which is strictly functorial ($|\mathrm{id}| = \mathrm{id}$, $|g \circ f| = |g| \circ |f|$).
Crucially, if $f, g : K \to L$ are **contiguous**, then for every $p \in |K|$ and every
$t \in [0, 1]$, the straight-line convex combination
$$H(t, p) = (1 - t)\,|f|(p) + t\,|g|(p)$$
has support contained in $f(\operatorname{supp}(p)) \cup g(\operatorname{supp}(p)) \in L$, so $H$
remains inside $|L|$ and gives a continuous linear homotopy from $|f|$ to $|g|$. Consequently, any
two refinement projections $\pi_1, \pi_2 : N(\mathcal{V}) \to N(\mathcal{U})$ induce homotopic
continuous maps $|N(\mathcal{V})| \to |N(\mathcal{U})|$.

### 4. Alexandrov's canonical barycentric nerve map and $\varepsilon$-mappings (Ch. I–II)

Given a finite covering $\mathcal{U} = \{U_i\}_{i \in I}$ of a topological space $X$ and a
subordinate continuous partition of unity $\varphi = \{\varphi_i : X \to \mathbb{R}\}_{i \in I}$
(with $\varphi_i \ge 0$, $\sum_i \varphi_i = 1$, and $\varphi_i(x) \neq 0 \implies x \in U_i$),
**Alexandrov's canonical nerve map**
$$\Phi : X \longrightarrow |N(\mathcal{U})|, \qquad \Phi(x)(i) = \varphi_i(x),$$
is continuous and lands in $|N(\mathcal{U})|$ (since $x \in \bigcap_{\varphi_i(x) \neq 0} U_i$).

- **Star-Preimage Theorem:** For every vertex $i$, the open vertex star
  $\operatorname{St}(i) = \{p \in |N(\mathcal{U})| \mid p(i) > 0\}$ satisfies
  $$\Phi^{-1}(\operatorname{St}(i)) \subseteq U_i.$$
- **$\varepsilon$-Mapping Theorem:** Every nonempty fiber $\Phi^{-1}(\{p\})$ is contained in some
  single cover set $U_i$ (pick any $i$ with $p(i) > 0$). Thus if every $U_i$ has diameter
  $< \varepsilon$, then every fiber of $\Phi$ has diameter $< \varepsilon$ ($\Phi$ is an
  **$\varepsilon$-mapping**, *$\varepsilon$-Überführung*).
- **Metric Nerve Approximation:** In any metric space $(X, d)$, every finite open cover
  $\mathcal{U}$ admits an explicit subordinate partition of unity built from the distances
  $\psi_i(x) = d(x, U_i^c)$ (with $\psi_i \equiv 1$ when $U_i = X$), normalized by
  $\varphi_i(x) = \psi_i(x) / \sum_j \psi_j(x)$. Combining this with the Order–Dimension Theorem
  and compactness of $|N(\mathcal{U})|$ yields Alexandrov's landmark approximation theorem: every
  finite open cover of a metric space by bounded sets of diameter $< \varepsilon$ and order
  $\le n + 1$ produces a continuous $\varepsilon$-mapping from $X$ into a compact $n$-dimensional
  polyhedron $|N(\mathcal{U})|$.

## What the Lean file proves

| Paper / Topic | Lean declaration | Status |
|---|---|---|
| Ch. I: `k`-skeleton is a complex of dimension $\le k$ | `skeleton_isComplex`, `skeleton_dimLe`, `skeleton_eq_self_of_dimLe` | proved |
| Ch. I: Simplicial maps (identity, composition, skeletons) | `simplicialMap_id`, `simplicialMap_comp`, `simplicialMap_skeleton` | proved |
| Ch. I: Contiguity properties (reflexive, symmetric, composition) | `contiguous_refl`, `contiguous_symm`, `contiguous_comp_left`, `contiguous_comp_right` | proved |
| Ch. I: Nerve `nerve U` and simplex/vertex/edge characterizations | `nerve`, `mem_nerve_iff`, `nerve_vertex_iff`, `nerve_edge_iff` | proved |
| Ch. I: Alexandrov's Order–Dimension Theorem | `nerve_dimLe_iff_orderLe` | proved |
| Ch. I: Refinement projections induce simplicial maps | `refinement_induces_simplicialMap` | proved |
| Ch. I: Alexandrov's Contiguity Theorem & functoriality | `refinement_maps_contiguous`, `refinement_comp_contiguous` | proved |
| Ch. I–II: Closed-simplex union characterization of `|K|` | `mem_geomRealization_iff_exists_simplex`, `geomRealization_eq_biUnion_closedSimplex` | proved |
| Ch. I–II: Closedness and compactness of `|K|` | `isClosed_geomRealization`, `isCompact_geomRealization` | proved |
| Ch. I–II: Piecewise-linear induced map `|f| : |K| → |L|` | `geomMap_mem_geomRealization`, `geomMap_continuous`, `geomMap_id`, `geomMap_comp` | proved |
| Ch. I–II: Straight-line homotopy of contiguous maps | `contiguous_homotopy`, `contiguous_homotopy_continuousMap` | proved |
| Ch. I–II: Homotopy invariance of refinement projections | `refinement_maps_homotopic` | proved |
| Ch. I–II: Canonical nerve map continuity and image in `|N(U)|` | `alexandrovMap_continuous`, `alexandrovMap_mem_geomRealization` | proved |
| Ch. II: Open vertex stars cover `|K|` and Star-Preimage Theorem | `isOpen_openStar_subtype`, `openStar_cover`, `alexandrovMap_preimage_openStar` | proved |
| Ch. II: Alexandrov's $\varepsilon$-Mapping Theorem (pointwise, `diam`, `ediam`) | `alexandrovMap_fiber_subset`, `alexandrovMap_fiber_dist_lt`, `alexandrovMap_is_eps_map`, `alexandrovMap_fiber_ediam_lt` | proved |
| Ch. II: Explicit metric partition of unity & $\varepsilon$-nerve map existence | `exists_metric_partitionOfUnity`, `alexandrov_exists_eps_nerve_map` | proved |

## How the formal statements match the paper

- **Abstract nerves without topological assumptions (Ch. I):** `nerve U`,
  `nerve_dimLe_iff_orderLe`, `refinement_induces_simplicialMap`, `refinement_maps_contiguous`,
  and `refinement_comp_contiguous` hold for an arbitrary index type `ι` and an arbitrary family
  of sets `U : ι → Set X`, requiring neither finiteness of `ι` nor openness/closedness of `U i`.
  (In Alexandrov's 1928 paper, closed coverings of compact metric spaces are used extensively, and
  open coverings appear equivalently via small thickenings.)
- **Geometric realization in barycentric coordinates `V → ℝ`:** For a finite vertex set `[Fintype V]`,
  embedding `|K|` directly inside the standard simplex `Δ^V ⊆ (V → ℝ)` avoids choosing general-position
  Euclidean vertices in `ℝ^{2n+1}` while giving exact closedness, compactness, functoriality of
  `geomMap`, and canonical straight-line homotopies `linearHomotopy` in `V → ℝ`.
- **Edge cases handled cleanly:** In `exists_metric_partitionOfUnity`, a cover member with
  `U i = Set.univ` has empty complement `(U i)ᶜ = ∅`, for which `Metric.infDist x ∅ = 0`; the
  piecewise definition `ψ i x := if (U i)ᶜ.Nonempty then Metric.infDist x (U i)ᶜ else 1` handles
  this edge case uniformly while keeping `ψ i` continuous and `0 < ψ i x ↔ x ∈ U i`. Similarly,
  `alexandrovMap_is_eps_map` and `alexandrovMap_fiber_ediam_lt` handle empty fibers cleanly using
  `Metric.diam ∅ = 0 < ε`.

## Idea of the proofs

- **Order–Dimension (`nerve_dimLe_iff_orderLe`):** Every simplex `σ ∈ nerve U` has a common point
  `x ∈ ⋂ i ∈ σ, U i`, bounding `σ.card ≤ n + 1` from `coverOrderLe U (n + 1)`; conversely, any
  nonempty finite set `σ` of cover members containing a point `x` forms a simplex of `nerve U`.
- **Contiguity (`refinement_maps_contiguous`):** Any common point `x` of `⋂ j ∈ σ, V j` satisfies
  both `x ∈ U (π₁ j)` and `x ∈ U (π₂ j)` for all `j ∈ σ`, so `x` lies in the intersection over
  `σ.image π₁ ∪ σ.image π₂`.
- **Compactness of `|K|` (`isCompact_geomRealization`):** Every `p ∈ Δ^V` lies in the compact
  unit cube `[0, 1]^V`, and `Δ^V` is closed, hence compact; each closed simplex `|σ|` is closed
  in `Δ^V`, hence compact; and `|K| = ⋃_{σ ∈ K} |σ|` is a finite union of compact closed simplices
  because `Finset V` is finite for `[Fintype V]`.
- **Linear homotopy (`contiguous_homotopy`):** For `p ∈ |K|` and `t ∈ [0, 1]`, the convex
  combination `(1 - t) • |f|(p) + t • |g|(p)` is nonnegative, sums to `1`, and vanishes outside
  `support (|f|(p)) ∪ support (|g|(p)) = (support p).image f ∪ (support p).image g ∈ L`.
- **$\varepsilon$-mapping (`alexandrovMap_fiber_subset`, `alexandrovMap_is_eps_map`):** For any
  point `x` in the fiber over `p`, `∑ i, φ i x = 1` gives some `i` with `p i = φ i x > 0`; then
  every `y` in the same fiber satisfies `φ i y = p i > 0`, placing the entire fiber inside `U i`.
