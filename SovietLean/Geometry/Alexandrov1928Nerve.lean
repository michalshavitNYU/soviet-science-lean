module

public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# P. S. Alexandrov (1928/1929), *Untersuchungen über Gestalt und Lage abgeschlossener Mengen*

Entry: `entries/geometry/1928-alexandrov-gestalt-und-lage/`.

Pavel Sergeyevich Alexandrov's foundational memoir *Untersuchungen über Gestalt und Lage
abgeschlossener Mengen beliebiger Dimension* in *Annals of Mathematics* (2) 30 (1928–1929),
pp. 101–187, bridged point-set topology and combinatorial/algebraic topology by introducing the
**nerve of a covering** (*Nerv einer Überdeckung*), **projective spectra** of simplicial
complexes, **refinement projections and contiguity**, the **order–dimension correspondence** for
covering dimension, and the **canonical barycentric nerve map** realizing compact spaces as
arbitrary-precision ε-approximations by finite polyhedra.

## Main results formalized

| Paper / Topic | Lean declaration | Status |
|---|---|---|
| Ch. I: Abstract simplicial complex | `AbstractSimplicialComplex` | def |
| Ch. I: Dimension bound `dim K ≤ n` | `dimLe`, `dimLe_mono` | proved |
| Ch. I: `k`-skeleton | `skeleton`, `skeleton_isComplex`, `skeleton_dimLe` | proved |
| Ch. I: Simplicial maps | `simplicialMap_id`, `simplicialMap_comp`, `simplicialMap_skeleton` | proved |
| Ch. I: Contiguity of simplicial maps | `contiguous_refl`, `contiguous_symm`, `contiguous_comp_left` | proved |
| Ch. I: Nerve of a covering `N(U)` | `nerve`, `mem_nerve_iff`, `nerve_vertex_iff`, `nerve_edge_iff` | proved |
| Ch. I: Order–Dimension Theorem | `coverOrderLe`, `nerve_dimLe_iff_orderLe` | proved |
| Ch. I: Refinement simplicial maps | `IsRefinementMap`, `refinement_induces_simplicialMap` | proved |
| Ch. I: Contiguity of refinements | `refinement_maps_contiguous`, `refinement_comp_contiguous` | proved |
| Ch. I–II: Geometric realization `|K|` | `geomRealization`, `mem_geomRealization_iff_exists_simplex` | proved |
| Ch. I–II: Closedness & compactness | `isClosed_geomRealization`, `isCompact_geomRealization` | proved |
| Ch. I–II: Induced PL map `|f|` | `geomMap_mem_geomRealization`, `geomMap_continuous`, `geomMap_comp` | proved |
| Ch. I–II: Linear homotopy | `contiguous_homotopy`, `contiguous_homotopy_continuousMap` | proved |
| Ch. I–II: Refinement homotopy | `refinement_maps_homotopic` | proved |
| Ch. I–II: Canonical nerve map | `alexandrovMap_continuous`, `alexandrovMap_mem_geomRealization` | proved |
| Ch. I–II: Open star preimages | `openStar`, `openStar_cover`, `alexandrovMap_preimage_openStar` | proved |
| Ch. II: ε-mapping theorem | `alexandrovMap_fiber_dist_lt`, `alexandrovMap_is_eps_map` | proved |
| Ch. II: Metric ε-nerve map | `exists_metric_partitionOfUnity`, `alexandrov_exists_eps_nerve_map` | proved |
-/

@[expose] public section

open Filter Set Topology

namespace SovietLean.Alexandrov1928

/-! ### Part 1. Abstract Simplicial Complexes, Dimension, Skeletons, and Contiguity (1928, Ch. I) -/

/-- An **abstract simplicial complex** on a vertex type `V`: a family of nonempty finite subsets
(simplices) closed under taking nonempty subsets (faces). -/
@[ext]
structure AbstractSimplicialComplex (V : Type*) where
  simplices : Set (Finset V)
  nonempty_of_mem : ∀ {σ : Finset V}, σ ∈ simplices → σ.Nonempty
  down_closed :
    ∀ {σ τ : Finset V}, σ ∈ simplices → τ ⊆ σ → τ.Nonempty → τ ∈ simplices

/-- `K.dimLe n` asserts that the combinatorial dimension of `K` is at most `n`, i.e., every
simplex `σ ∈ K.simplices` has at most `n + 1` vertices. -/
def dimLe {V : Type*} (K : AbstractSimplicialComplex V) (n : ℕ) : Prop :=
  ∀ σ ∈ K.simplices, σ.card ≤ n + 1

/-- Dimension upper bounds are monotone in `n`. -/
theorem dimLe_mono {V : Type*} {K : AbstractSimplicialComplex V} {m n : ℕ}
    (hmn : m ≤ n) (hK : dimLe K m) : dimLe K n :=
  fun σ hσ => (hK σ hσ).trans (Nat.add_le_add_right hmn 1)

/-- The `k`-**skeleton** of an abstract simplicial complex `K`, consisting of all simplices of
`K` of dimension at most `k` (i.e., cardinality at most `k + 1`). -/
def skeleton {V : Type*} (K : AbstractSimplicialComplex V) (k : ℕ) :
    AbstractSimplicialComplex V where
  simplices := { σ ∈ K.simplices | σ.card ≤ k + 1 }
  nonempty_of_mem hσ := K.nonempty_of_mem hσ.1
  down_closed hσ hτσ hτ :=
    ⟨K.down_closed hσ.1 hτσ hτ, (Finset.card_le_card hτσ).trans hσ.2⟩

/-- Membership characterization for the `k`-skeleton. -/
lemma mem_skeleton_iff {V : Type*} (K : AbstractSimplicialComplex V) (k : ℕ) (σ : Finset V) :
    σ ∈ (skeleton K k).simplices ↔ σ ∈ K.simplices ∧ σ.card ≤ k + 1 :=
  Iff.rfl

/-- The `k`-skeleton satisfies the abstract simplicial complex axioms (nonemptiness and downward
closure under nonempty faces). -/
theorem skeleton_isComplex {V : Type*} (K : AbstractSimplicialComplex V) (k : ℕ) :
    (∀ {σ : Finset V}, σ ∈ (skeleton K k).simplices → σ.Nonempty) ∧
    (∀ {σ τ : Finset V}, σ ∈ (skeleton K k).simplices → τ ⊆ σ → τ.Nonempty →
      τ ∈ (skeleton K k).simplices) :=
  ⟨fun hσ => (skeleton K k).nonempty_of_mem hσ,
   fun hσ hτσ hτ => (skeleton K k).down_closed hσ hτσ hτ⟩

/-- The `k`-skeleton of any complex has dimension at most `k`. -/
theorem skeleton_dimLe {V : Type*} (K : AbstractSimplicialComplex V) (k : ℕ) :
    dimLe (skeleton K k) k :=
  fun _ hσ => hσ.2

/-- If `K` already has dimension at most `k`, then its `k`-skeleton coincides with `K`. -/
theorem skeleton_eq_self_of_dimLe {V : Type*} {K : AbstractSimplicialComplex V} {k : ℕ}
    (hK : dimLe K k) : skeleton K k = K := by
  ext σ
  exact ⟨fun h => h.1, fun h => ⟨h, hK σ h⟩⟩

/-- A vertex map `f : V → W` is a **simplicial map** from `K` to `L` if the image of every
simplex of `K` is a simplex of `L`. -/
def IsSimplicialMap {V W : Type*} [DecidableEq W]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) (f : V → W) : Prop :=
  ∀ σ ∈ K.simplices, σ.image f ∈ L.simplices

/-- The identity map on vertices is a simplicial map. -/
theorem simplicialMap_id {V : Type*} [DecidableEq V] (K : AbstractSimplicialComplex V) :
    IsSimplicialMap K K id := by
  intro σ hσ
  simpa using hσ

/-- The composition of two simplicial maps is a simplicial map. -/
theorem simplicialMap_comp {V W Z : Type*} [DecidableEq W] [DecidableEq Z]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {M : AbstractSimplicialComplex Z} {f : V → W} {g : W → Z}
    (hf : IsSimplicialMap K L f) (hg : IsSimplicialMap L M g) :
    IsSimplicialMap K M (g ∘ f) := by
  intro σ hσ
  rw [← Finset.image_image]
  exact hg _ (hf σ hσ)

/-- Every simplicial map `K → L` restricts to a simplicial map between `k`-skeletons. -/
theorem simplicialMap_skeleton {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f : V → W}
    (hf : IsSimplicialMap K L f) (k : ℕ) :
    IsSimplicialMap (skeleton K k) (skeleton L k) f :=
  fun σ hσ => ⟨hf σ hσ.1, Finset.card_image_le.trans hσ.2⟩

/-- **Contiguity of simplicial maps (Alexandrov 1928, Ch. I):** two vertex maps `f, g : V → W`
are contiguous from `K` to `L` if for every simplex `σ` of `K`, the union `f(σ) ∪ g(σ)` is
contained in (hence is) a simplex of `L`. -/
def AreContiguous {V W : Type*} [DecidableEq W]
    (K : AbstractSimplicialComplex V) (L : AbstractSimplicialComplex W) (f g : V → W) : Prop :=
  ∀ σ ∈ K.simplices, σ.image f ∪ σ.image g ∈ L.simplices

/-- If `f` and `g` are contiguous, then `f` is a simplicial map. -/
theorem AreContiguous.isSimplicialMap_left {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f g : V → W}
    (h : AreContiguous K L f g) : IsSimplicialMap K L f :=
  fun σ hσ => L.down_closed (h σ hσ) Finset.subset_union_left ((K.nonempty_of_mem hσ).image f)

/-- If `f` and `g` are contiguous, then `g` is a simplicial map. -/
theorem AreContiguous.isSimplicialMap_right {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f g : V → W}
    (h : AreContiguous K L f g) : IsSimplicialMap K L g :=
  fun σ hσ => L.down_closed (h σ hσ) Finset.subset_union_right ((K.nonempty_of_mem hσ).image g)

/-- Contiguity is reflexive on simplicial maps. -/
theorem contiguous_refl {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f : V → W}
    (hf : IsSimplicialMap K L f) : AreContiguous K L f f := by
  intro σ hσ
  simpa using hf σ hσ

/-- Contiguity is symmetric. -/
theorem contiguous_symm {V W : Type*} [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f g : V → W}
    (h : AreContiguous K L f g) : AreContiguous K L g f := by
  intro σ hσ
  rw [Finset.union_comm]
  exact h σ hσ

/-- Post-composition with a simplicial map preserves contiguity. -/
theorem contiguous_comp_left {V W Z : Type*} [DecidableEq W] [DecidableEq Z]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {M : AbstractSimplicialComplex Z} {f g : V → W} {h : W → Z}
    (hh : IsSimplicialMap L M h) (hfg : AreContiguous K L f g) :
    AreContiguous K M (h ∘ f) (h ∘ g) := by
  intro σ hσ
  have himg := hh _ (hfg σ hσ)
  rw [Finset.image_union, Finset.image_image, Finset.image_image] at himg
  exact himg

/-- Pre-composition with a simplicial map preserves contiguity. -/
theorem contiguous_comp_right {V W Z : Type*} [DecidableEq W] [DecidableEq Z]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W}
    {M : AbstractSimplicialComplex Z} {h : V → W} {f g : W → Z}
    (hh : IsSimplicialMap K L h) (hfg : AreContiguous L M f g) :
    AreContiguous K M (f ∘ h) (g ∘ h) := by
  intro σ hσ
  have himg := hfg _ (hh σ hσ)
  rw [Finset.image_image, Finset.image_image] at himg
  exact himg

/-! ### Part 2. Alexandrov's Nerve, Order–Dimension, and Refinements (1928, Ch. I) -/

/-- **Alexandrov's nerve of a covering (`nerve U`, 1928, Ch. I):** given `U : ι → Set X`,
its nerve is the abstract simplicial complex on `ι` whose simplices are the nonempty finite sets
`σ : Finset ι` such that `⋂ i ∈ σ, U i` is nonempty. -/
def nerve {X ι : Type*} (U : ι → Set X) : AbstractSimplicialComplex ι where
  simplices := { σ : Finset ι | σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty }
  nonempty_of_mem hσ := hσ.1
  down_closed hσ hτσ hτ := by
    refine ⟨hτ, ?_⟩
    obtain ⟨x, hx⟩ := hσ.2
    refine ⟨x, Set.mem_iInter₂.mpr fun i hi => ?_⟩
    exact Set.mem_iInter₂.mp hx i (hτσ hi)

/-- Membership characterization for simplices of the nerve `nerve U`. -/
lemma mem_nerve_iff {X ι : Type*} (U : ι → Set X) (σ : Finset ι) :
    σ ∈ (nerve U).simplices ↔ σ.Nonempty ∧ (⋂ i ∈ σ, U i).Nonempty :=
  Iff.rfl

/-- A vertex `{i}` belongs to `nerve U` if and only if `U i` is nonempty. -/
theorem nerve_vertex_iff {X ι : Type*} (U : ι → Set X) (i : ι) :
    ({i} : Finset ι) ∈ (nerve U).simplices ↔ (U i).Nonempty := by
  simp [mem_nerve_iff]

/-- An edge `{i, j}` belongs to `nerve U` if and only if `U i ∩ U j` is nonempty. -/
theorem nerve_edge_iff {X ι : Type*} [DecidableEq ι] (U : ι → Set X) (i j : ι) :
    ({i, j} : Finset ι) ∈ (nerve U).simplices ↔ (U i ∩ U j).Nonempty := by
  simp only [mem_nerve_iff, Finset.insert_nonempty, true_and]
  constructor
  · rintro ⟨x, hx⟩
    have hx' := Set.mem_iInter₂.mp hx
    exact ⟨x, hx' i (by simp), hx' j (by simp)⟩
  · rintro ⟨x, hi, hj⟩
    refine ⟨x, Set.mem_iInter₂.mpr fun k hk => ?_⟩
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact hi
    · rw [Finset.mem_singleton.mp hk']
      exact hj

/-- A family `U : ι → Set X` has **order at most `k`** (*Ordnung ≤ k*) if every point `x : X`
belongs to at most `k` members of `U`. -/
def coverOrderLe {X ι : Type*} (U : ι → Set X) (k : ℕ) : Prop :=
  ∀ x : X, ∀ σ : Finset ι, (∀ i ∈ σ, x ∈ U i) → σ.card ≤ k

/-- **Alexandrov's Order–Dimension Theorem (1928, Ch. I):** the combinatorial dimension of the
nerve `nerve U` is at most `n` if and only if the covering `U` has order at most `n + 1`. -/
theorem nerve_dimLe_iff_orderLe {X ι : Type*} (U : ι → Set X) (n : ℕ) :
    dimLe (nerve U) n ↔ coverOrderLe U (n + 1) := by
  constructor
  · intro hdim x σ hσ
    rcases σ.eq_empty_or_nonempty with rfl | hne
    · simp
    · exact hdim σ ⟨hne, ⟨x, Set.mem_iInter₂.mpr hσ⟩⟩
  · intro hord σ hσ
    obtain ⟨x, hx⟩ := hσ.2
    exact hord x σ (Set.mem_iInter₂.mp hx)

/-- A **refinement map** (projection) `π : κ → ι` from a covering `V` to a covering `U` assigns
to each index `j` an index `π j` with `V j ⊆ U (π j)`. -/
def IsRefinementMap {X ι κ : Type*}
    (V : κ → Set X) (U : ι → Set X) (π : κ → ι) : Prop :=
  ∀ j : κ, V j ⊆ U (π j)

/-- Every refinement map `π` from `V` to `U` induces a simplicial map `nerve V → nerve U`. -/
theorem refinement_induces_simplicialMap {X ι κ : Type*} [DecidableEq ι]
    {V : κ → Set X} {U : ι → Set X} {π : κ → ι}
    (hπ : IsRefinementMap V U π) :
    IsSimplicialMap (nerve V) (nerve U) π := by
  intro σ hσ
  refine ⟨hσ.1.image π, ?_⟩
  obtain ⟨x, hx⟩ := hσ.2
  refine ⟨x, Set.mem_iInter₂.mpr fun i hi => ?_⟩
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact hπ j (Set.mem_iInter₂.mp hx j hj)

/-- **Alexandrov's Contiguity Theorem (1928, Ch. I):** any two refinement maps `π₁, π₂` from
`V` to `U` are **contiguous** as simplicial maps `nerve V → nerve U`. -/
theorem refinement_maps_contiguous {X ι κ : Type*} [DecidableEq ι]
    {V : κ → Set X} {U : ι → Set X} {π₁ π₂ : κ → ι}
    (h₁ : IsRefinementMap V U π₁) (h₂ : IsRefinementMap V U π₂) :
    AreContiguous (nerve V) (nerve U) π₁ π₂ := by
  intro σ hσ
  refine ⟨Finset.Nonempty.mono Finset.subset_union_left (hσ.1.image π₁), ?_⟩
  obtain ⟨x, hx⟩ := hσ.2
  refine ⟨x, Set.mem_iInter₂.mpr fun i hi => ?_⟩
  rcases Finset.mem_union.mp hi with hi₁ | hi₂
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi₁
    exact h₁ j (Set.mem_iInter₂.mp hx j hj)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi₂
    exact h₂ j (Set.mem_iInter₂.mp hx j hj)

/-- **Functoriality of nerve projections up to contiguity (1928, Ch. I):** the composition of
two refinement projections `W → V → U` is contiguous to any direct refinement projection
`W → U`. -/
theorem refinement_comp_contiguous {X ι κ μ : Type*} [DecidableEq ι]
    {W : μ → Set X} {V : κ → Set X} {U : ι → Set X}
    {ρ : μ → κ} {π : κ → ι} {τ : μ → ι}
    (hρ : IsRefinementMap W V ρ) (hπ : IsRefinementMap V U π) (hτ : IsRefinementMap W U τ) :
    AreContiguous (nerve W) (nerve U) (π ∘ ρ) τ :=
  refinement_maps_contiguous (fun k => (hρ k).trans (hπ (ρ k))) hτ

/-! ### Part 3. Geometric Realization `|K|`, PL Induced Maps, and Homotopy (1928, Ch. I–II) -/

/-- The **standard geometric simplex** `Δ^V` in `V → ℝ` on a finite vertex set `V`. -/
def stdSimplex (V : Type*) [Fintype V] : Set (V → ℝ) :=
  { p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 }

/-- The **barycentric support** of a point `p : V → ℝ`, consisting of all vertices with nonzero
barycentric coordinate. -/
noncomputable def support {V : Type*} [Fintype V] (p : V → ℝ) : Finset V :=
  @Finset.filter V (fun v => p v ≠ 0) (fun _ => Classical.propDecidable _) Finset.univ

/-- Membership characterization for `support p`. -/
lemma mem_support_iff {V : Type*} [Fintype V] (p : V → ℝ) (v : V) :
    v ∈ support p ↔ p v ≠ 0 := by
  simp [support]

/-- Every point of the standard simplex has nonempty barycentric support. -/
lemma support_nonempty_of_sum_eq_one {V : Type*} [Fintype V] {p : V → ℝ}
    (hsum : ∑ v, p v = 1) : (support p).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hzero : ∀ v, p v = 0 := by
    intro v
    by_contra hv
    have : v ∈ support p := (mem_support_iff p v).mpr hv
    rw [h] at this
    exact Finset.notMem_empty v this
  simp [hzero] at hsum

/-- The **geometric realization** `|K| ⊆ Δ^V` of a finite abstract simplicial complex `K`:
barycentric combinations whose support is a simplex of `K`. -/
def geomRealization {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) : Set (V → ℝ) :=
  { p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧ support p ∈ K.simplices }

/-- The **closed geometric simplex** `|σ| ⊆ Δ^V` spanned by a finite vertex set `σ`. -/
def closedSimplex {V : Type*} [Fintype V] (σ : Finset V) : Set (V → ℝ) :=
  { p : V → ℝ | (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧ ∀ v, p v ≠ 0 → v ∈ σ }

/-- A point `p : V → ℝ` lies in `geomRealization K` if and only if it lies in the closed
geometric simplex of some simplex `σ ∈ K.simplices`. -/
theorem mem_geomRealization_iff_exists_simplex {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) (p : V → ℝ) :
    p ∈ geomRealization K ↔
      (∀ v, 0 ≤ p v) ∧ ∑ v, p v = 1 ∧
        ∃ σ ∈ K.simplices, ∀ v, p v ≠ 0 → v ∈ σ := by
  constructor
  · rintro ⟨hnn, hsum, hsupp⟩
    exact ⟨hnn, hsum, support p, hsupp, fun v hv => (mem_support_iff p v).mpr hv⟩
  · rintro ⟨hnn, hsum, σ, hσ, hsub⟩
    refine ⟨hnn, hsum, K.down_closed hσ ?_ (support_nonempty_of_sum_eq_one hsum)⟩
    intro v hv
    exact hsub v ((mem_support_iff p v).mp hv)

/-- The geometric realization `|K|` is the union of the closed simplices `|σ|` over `σ ∈ K`. -/
theorem geomRealization_eq_biUnion_closedSimplex {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) :
    geomRealization K = ⋃ σ ∈ K.simplices, closedSimplex σ := by
  ext p
  rw [mem_geomRealization_iff_exists_simplex]
  simp only [Set.mem_iUnion, closedSimplex, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hnn, hsum, σ, hσ, hsub⟩
    exact ⟨σ, hσ, hnn, hsum, hsub⟩
  · rintro ⟨σ, hσ, hnn, hsum, hsub⟩
    exact ⟨hnn, hsum, σ, hσ, hsub⟩

/-- The standard simplex `Δ^V` is closed in `V → ℝ`. -/
theorem isClosed_stdSimplex (V : Type*) [Fintype V] : IsClosed (stdSimplex V) := by
  have heq : stdSimplex V =
      (⋂ v : V, { p : V → ℝ | 0 ≤ p v }) ∩ { p : V → ℝ | ∑ v, p v = 1 } := by
    ext p
    simp [stdSimplex]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun v => ?_) ?_
  · exact isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (continuous_finsetSum _ fun v _ => continuous_apply v) continuous_const

/-- The standard simplex `Δ^V` is compact in `V → ℝ`. -/
theorem isCompact_stdSimplex (V : Type*) [Fintype V] : IsCompact (stdSimplex V) := by
  have hsub : stdSimplex V ⊆ Set.univ.pi (fun _ : V => Set.Icc (0 : ℝ) 1) := by
    intro p ⟨hnn, hsum⟩ v _
    refine ⟨hnn v, ?_⟩
    calc
      p v ≤ ∑ w : V, p w :=
        Finset.single_le_sum (fun w _ => hnn w) (Finset.mem_univ v)
      _ = 1 := hsum
  exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
    (isClosed_stdSimplex V) hsub

/-- Every closed simplex `|σ|` is closed in `V → ℝ`. -/
theorem isClosed_closedSimplex {V : Type*} [Fintype V] (σ : Finset V) :
    IsClosed (closedSimplex σ) := by
  have heq : closedSimplex σ =
      stdSimplex V ∩ ⋂ v ∈ ({ v : V | v ∉ σ } : Set V), { p : V → ℝ | p v = 0 } := by
    ext p
    simp only [closedSimplex, stdSimplex, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hnn, hsum, hsub⟩
      refine ⟨⟨hnn, hsum⟩, fun v hv => ?_⟩
      by_contra hne
      exact hv (hsub v hne)
    · rintro ⟨⟨hnn, hsum⟩, hzero⟩
      refine ⟨hnn, hsum, fun v hv => ?_⟩
      by_contra hnot
      exact hv (hzero v hnot)
  rw [heq]
  refine (isClosed_stdSimplex V).inter (isClosed_biInter fun v _ => ?_)
  exact isClosed_eq (continuous_apply v) continuous_const

/-- Every closed simplex `|σ|` is compact in `V → ℝ`. -/
theorem isCompact_closedSimplex {V : Type*} [Fintype V] (σ : Finset V) :
    IsCompact (closedSimplex σ) :=
  (isCompact_stdSimplex V).of_isClosed_subset (isClosed_closedSimplex σ)
    (fun _ hp => ⟨hp.1, hp.2.1⟩)

/-- The geometric realization `|K|` of a finite simplicial complex is closed in `V → ℝ`. -/
theorem isClosed_geomRealization {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) :
    IsClosed (geomRealization K) := by
  rw [geomRealization_eq_biUnion_closedSimplex]
  exact Set.Finite.isClosed_biUnion (Set.toFinite K.simplices) fun σ _ => isClosed_closedSimplex σ

/-- The geometric realization `|K|` of a finite simplicial complex is compact in `V → ℝ`. -/
theorem isCompact_geomRealization {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) :
    IsCompact (geomRealization K) := by
  rw [geomRealization_eq_biUnion_closedSimplex]
  exact Set.Finite.isCompact_biUnion (Set.toFinite K.simplices) fun σ _ =>
    isCompact_closedSimplex σ

/-- The **piecewise-linear induced map** `|f| : (V → ℝ) → (W → ℝ)` for a vertex map
`f : V → W`, sending a barycentric combination `p` to `(w ↦ ∑_{f(v) = w} p v)`. -/
def geomMap {V W : Type*} [Fintype V] [DecidableEq W] (f : V → W) (p : V → ℝ) (w : W) : ℝ :=
  ∑ v ∈ Finset.univ.filter (fun v => f v = w), p v

/-- `geomMap f` preserves nonnegativity of barycentric coordinates. -/
lemma geomMap_nonneg {V W : Type*} [Fintype V] [DecidableEq W] (f : V → W) {p : V → ℝ}
    (hnn : ∀ v, 0 ≤ p v) (w : W) : 0 ≤ geomMap f p w :=
  Finset.sum_nonneg fun v _ => hnn v

/-- `geomMap f` preserves the sum of barycentric coordinates. -/
lemma geomMap_sum {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (f : V → W) (p : V → ℝ) :
    ∑ w : W, geomMap f p w = ∑ v : V, p v := by
  unfold geomMap
  exact Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) p

/-- For nonnegative `p`, the support of `geomMap f p` is exactly `(support p).image f`. -/
lemma support_geomMap {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (f : V → W) {p : V → ℝ} (hnn : ∀ v, 0 ≤ p v) :
    support (geomMap f p) = (support p).image f := by
  ext w
  rw [mem_support_iff, Finset.mem_image]
  unfold geomMap
  rw [ne_eq, Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hnn v)]
  push Not
  constructor
  · rintro ⟨v, hv, hpv⟩
    exact ⟨v, (mem_support_iff p v).mpr hpv, (Finset.mem_filter.mp hv).2⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩, (mem_support_iff p v).mp hv⟩

/-- Every simplicial map `f : K → L` induces a map `geomMap f` sending `|K|` into `|L|`. -/
theorem geomMap_mem_geomRealization {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f : V → W}
    (hf : IsSimplicialMap K L f) {p : V → ℝ} (hp : p ∈ geomRealization K) :
    geomMap f p ∈ geomRealization L := by
  refine ⟨geomMap_nonneg f hp.1, ?_, ?_⟩
  · rw [geomMap_sum, hp.2.1]
  · rw [support_geomMap f hp.1]
    exact hf _ hp.2.2

/-- The piecewise-linear map `geomMap f : (V → ℝ) → (W → ℝ)` is continuous. -/
theorem geomMap_continuous {V W : Type*} [Fintype V] [DecidableEq W] (f : V → W) :
    Continuous (geomMap f) :=
  continuous_pi fun _ => continuous_finsetSum _ fun v _ => continuous_apply v

/-- Functoriality (identity): `geomMap id = id`. -/
theorem geomMap_id {V : Type*} [Fintype V] [DecidableEq V] (p : V → ℝ) :
    geomMap id p = p := by
  ext v
  simp [geomMap, Finset.sum_filter]

/-- Functoriality (composition): `geomMap (g ∘ f) = geomMap g ∘ geomMap f`. -/
theorem geomMap_comp {V W Z : Type*} [Fintype V] [Fintype W] [DecidableEq W] [DecidableEq Z]
    (f : V → W) (g : W → Z) (p : V → ℝ) :
    geomMap (g ∘ f) p = geomMap g (geomMap f p) := by
  ext z
  unfold geomMap
  symm
  calc
    ∑ w ∈ Finset.univ.filter (fun w => g w = z),
        ∑ v ∈ Finset.univ.filter (fun v => f v = w), p v
      = ∑ w ∈ Finset.univ.filter (fun w => g w = z),
          ∑ v ∈ (Finset.univ.filter (fun v => g (f v) = z)).filter (fun v => f v = w), p v := by
            refine Finset.sum_congr rfl fun w hw => Finset.sum_congr ?_ (fun _ _ => rfl)
            ext v
            have hgw : g w = z := (Finset.mem_filter.mp hw).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun hfv => ⟨by rw [hfv, hgw], hfv⟩, fun h => h.2⟩
    _ = ∑ v ∈ Finset.univ.filter (fun v => g (f v) = z), p v := by
            refine Finset.sum_fiberwise_of_maps_to (fun v hv => ?_) p
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩

/-- The **straight-line homotopy** `H(t, p) = (1 - t) • |f|(p) + t • |g|(p)` between two
piecewise-linear maps `geomMap f` and `geomMap g`. -/
def linearHomotopy {V W : Type*} [Fintype V] [DecidableEq W]
    (f g : V → W) (t : ℝ) (p : V → ℝ) : W → ℝ :=
  (1 - t) • geomMap f p + t • geomMap g p

/-- At `t = 0`, the straight-line homotopy equals `geomMap f`. -/
lemma linearHomotopy_zero {V W : Type*} [Fintype V] [DecidableEq W]
    (f g : V → W) (p : V → ℝ) :
    linearHomotopy f g 0 p = geomMap f p := by
  ext w
  simp [linearHomotopy]

/-- At `t = 1`, the straight-line homotopy equals `geomMap g`. -/
lemma linearHomotopy_one {V W : Type*} [Fintype V] [DecidableEq W]
    (f g : V → W) (p : V → ℝ) :
    linearHomotopy f g 1 p = geomMap g p := by
  ext w
  simp [linearHomotopy]

/-- The straight-line homotopy is jointly continuous in `(t, p)`. -/
theorem linearHomotopy_continuous {V W : Type*} [Fintype V] [DecidableEq W]
    (f g : V → W) :
    Continuous (fun tp : ℝ × (V → ℝ) => linearHomotopy f g tp.1 tp.2) := by
  unfold linearHomotopy
  refine Continuous.add ?_ ?_
  · exact (continuous_const.sub continuous_fst).smul
      ((geomMap_continuous f).comp continuous_snd)
  · exact continuous_fst.smul ((geomMap_continuous g).comp continuous_snd)

/-- **Contiguous Simplicial Maps Are Linearly Homotopic (Alexandrov 1928, Ch. I–II):** if
`f, g : K → L` are contiguous, then for every `t ∈ [0, 1]` and `p ∈ |K|`, the linear homotopy
`(1 - t) • |f|(p) + t • |g|(p)` remains inside the geometric realization `|L|`. -/
theorem contiguous_homotopy {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f g : V → W}
    (hfg : AreContiguous K L f g) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    {p : V → ℝ} (hp : p ∈ geomRealization K) :
    linearHomotopy f g t p ∈ geomRealization L := by
  rw [mem_geomRealization_iff_exists_simplex]
  have ht0 : 0 ≤ t := ht.1
  have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  refine ⟨?_, ?_, (support p).image f ∪ (support p).image g, hfg _ hp.2.2, ?_⟩
  · intro w
    exact add_nonneg
      (mul_nonneg ht1 (geomMap_nonneg f hp.1 w))
      (mul_nonneg ht0 (geomMap_nonneg g hp.1 w))
  · simp only [linearHomotopy, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, geomMap_sum, hp.2.1]
    ring
  · intro w hw
    by_contra hnot
    rw [Finset.mem_union] at hnot
    push Not at hnot
    have hfw : geomMap f p w = 0 := by
      by_contra hne
      have : w ∈ support (geomMap f p) := (mem_support_iff _ w).mpr hne
      rw [support_geomMap f hp.1] at this
      exact hnot.1 this
    have hgw : geomMap g p w = 0 := by
      by_contra hne
      have : w ∈ support (geomMap g p) := (mem_support_iff _ w).mpr hne
      rw [support_geomMap g hp.1] at this
      exact hnot.2 this
    apply hw
    simp [linearHomotopy, hfw, hgw]

/-- Packaged continuous straight-line homotopy `H : [0, 1] × |K| → |L|` between the geometric
realizations of any two contiguous simplicial maps `f, g : K → L`. -/
theorem contiguous_homotopy_continuousMap {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {K : AbstractSimplicialComplex V} {L : AbstractSimplicialComplex W} {f g : V → W}
    (hfg : AreContiguous K L f g) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × geomRealization K, geomRealization L),
      (∀ p : geomRealization K, (H (⟨0, by simp⟩, p)).1 = geomMap f p.1) ∧
      (∀ p : geomRealization K, (H (⟨1, by simp⟩, p)).1 = geomMap g p.1) := by
  refine ⟨⟨fun tp => ⟨linearHomotopy f g tp.1.1 tp.2.1,
      contiguous_homotopy hfg tp.1.2 tp.2.2⟩, ?_⟩, ?_, ?_⟩
  · refine Continuous.subtype_mk ?_ _
    exact (linearHomotopy_continuous f g).comp
      (Continuous.prodMk (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd))
  · intro p
    exact linearHomotopy_zero f g p.1
  · intro p
    exact linearHomotopy_one f g p.1

/-- **Homotopy invariance of Alexandrov refinement projections:** any two refinement projections
`π₁, π₂` between finite coverings `V` and `U` induce continuously linearly homotopic maps
`|nerve V| → |nerve U|`. -/
theorem refinement_maps_homotopic {X ι κ : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    {V : κ → Set X} {U : ι → Set X} {π₁ π₂ : κ → ι}
    (h₁ : IsRefinementMap V U π₁) (h₂ : IsRefinementMap V U π₂) :
    ∃ H : C(Set.Icc (0 : ℝ) 1 × geomRealization (nerve V), geomRealization (nerve U)),
      (∀ p : geomRealization (nerve V), (H (⟨0, by simp⟩, p)).1 = geomMap π₁ p.1) ∧
      (∀ p : geomRealization (nerve V), (H (⟨1, by simp⟩, p)).1 = geomMap π₂ p.1) :=
  contiguous_homotopy_continuousMap (refinement_maps_contiguous h₁ h₂)

/-! ### Part 4. Alexandrov's Canonical Nerve Map and ε-Mappings (1928, Ch. I–II) -/

/-- A continuous **partition of unity subordinate to a finite covering** `U : ι → Set X`. -/
structure IsSubordinatePartitionOfUnity {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    (U : ι → Set X) (φ : ι → C(X, ℝ)) : Prop where
  nonneg : ∀ i x, 0 ≤ φ i x
  sum_eq_one : ∀ x, ∑ i : ι, φ i x = 1
  subordinate : ∀ i x, φ i x ≠ 0 → x ∈ U i

/-- **Alexandrov's canonical barycentric nerve map** `x ↦ (i ↦ φ i x)` associated with a
partition of unity `φ : ι → C(X, ℝ)`. -/
def alexandrovMap {X ι : Type*} [TopologicalSpace X]
    (φ : ι → C(X, ℝ)) (x : X) (i : ι) : ℝ :=
  φ i x

/-- Alexandrov's canonical nerve map is continuous. -/
theorem alexandrovMap_continuous {X ι : Type*} [TopologicalSpace X] (φ : ι → C(X, ℝ)) :
    Continuous (alexandrovMap φ) :=
  continuous_pi fun i => (φ i).continuous

/-- **Alexandrov's Nerve Map Theorem (1928, Ch. I–II):** for any partition of unity `φ`
subordinate to a finite covering `U`, `alexandrovMap φ` maps `X` into the geometric realization
`|nerve U|`. -/
theorem alexandrovMap_mem_geomRealization {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {U : ι → Set X} {φ : ι → C(X, ℝ)} (hφ : IsSubordinatePartitionOfUnity U φ) (x : X) :
    alexandrovMap φ x ∈ geomRealization (nerve U) := by
  refine ⟨fun i => hφ.nonneg i x, hφ.sum_eq_one x, ?_⟩
  refine ⟨support_nonempty_of_sum_eq_one (hφ.sum_eq_one x),
    ⟨x, Set.mem_iInter₂.mpr fun i hi => ?_⟩⟩
  exact hφ.subordinate i x ((mem_support_iff (alexandrovMap φ x) i).mp hi)

/-- The **open vertex star** `St(v) = { p ∈ |K| | p v > 0 }` of a vertex `v` in `|K|`. -/
def openStar {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) (v : V) : Set (V → ℝ) :=
  { p ∈ geomRealization K | 0 < p v }

/-- Every open vertex star is open in the subspace topology on `|K|`. -/
theorem isOpen_openStar_subtype {V : Type*} [Fintype V]
    (K : AbstractSimplicialComplex V) (v : V) :
    IsOpen { p : geomRealization K | 0 < p.1 v } :=
  isOpen_lt continuous_const ((continuous_apply v).comp continuous_subtype_val)

/-- The open vertex stars cover the entire geometric realization `|K|`. -/
theorem openStar_cover {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) :
    geomRealization K = ⋃ v : V, openStar K v := by
  ext p
  simp only [Set.mem_iUnion, openStar, Set.mem_ofPred_eq]
  constructor
  · intro hp
    obtain ⟨v, hv⟩ := support_nonempty_of_sum_eq_one hp.2.1
    have hne : p v ≠ 0 := (mem_support_iff p v).mp hv
    exact ⟨v, hp, lt_of_le_of_ne (hp.1 v) (Ne.symm hne)⟩
  · rintro ⟨_, hp, _⟩
    exact hp

/-- **Alexandrov's Star-Preimage Theorem (1928, Ch. II):** under `alexandrovMap φ`, the preimage
of the open vertex star `openStar (nerve U) i` is contained in the cover set `U i`. -/
theorem alexandrovMap_preimage_openStar {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {U : ι → Set X} {φ : ι → C(X, ℝ)} (hφ : IsSubordinatePartitionOfUnity U φ) (i : ι) :
    alexandrovMap φ ⁻¹' openStar (nerve U) i ⊆ U i := by
  intro x hx
  exact hφ.subordinate i x (ne_of_gt hx.2)

/-- Every nonempty fiber of `alexandrovMap φ` is contained in a single cover member `U i`. -/
theorem alexandrovMap_fiber_subset {X ι : Type*} [TopologicalSpace X] [Fintype ι]
    {U : ι → Set X} {φ : ι → C(X, ℝ)} (hφ : IsSubordinatePartitionOfUnity U φ)
    {p : ι → ℝ} (hp : (alexandrovMap φ ⁻¹' {p}).Nonempty) :
    ∃ i : ι, alexandrovMap φ ⁻¹' {p} ⊆ U i := by
  obtain ⟨x, hx⟩ := hp
  have hxp : alexandrovMap φ x = p := hx
  obtain ⟨i, hi⟩ := support_nonempty_of_sum_eq_one (hφ.sum_eq_one x)
  have hpi : 0 < p i := by
    have hne : φ i x ≠ 0 := (mem_support_iff (alexandrovMap φ x) i).mp hi
    rw [← hxp]
    exact lt_of_le_of_ne (hφ.nonneg i x) (Ne.symm hne)
  refine ⟨i, fun y hy => ?_⟩
  have hyp : alexandrovMap φ y = p := hy
  apply hφ.subordinate i y
  have : φ i y = p i := congrFun hyp i
  rw [this]
  exact ne_of_gt hpi

/-- **Alexandrov's ε-Mapping Theorem (pointwise distance form, 1928, Ch. II):** if every cover
member `U i` has all pairwise distances `< ε`, then any two points in the same fiber of
`alexandrovMap φ` have distance `< ε`. -/
theorem alexandrovMap_fiber_dist_lt {X ι : Type*} [MetricSpace X] [Fintype ι]
    {U : ι → Set X} {φ : ι → C(X, ℝ)} (hφ : IsSubordinatePartitionOfUnity U φ)
    {ε : ℝ} (hU : ∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε)
    {x y : X} (hxy : alexandrovMap φ x = alexandrovMap φ y) :
    dist x y < ε := by
  obtain ⟨i, hi⟩ := alexandrovMap_fiber_subset hφ ⟨x, rfl⟩
  exact hU i x (hi rfl) y (hi hxy.symm)

/-- **Alexandrov's ε-Mapping Theorem (metric diameter form, 1928, Ch. II):** if `0 < ε` and
every cover member `U i` is bounded with `Metric.diam (U i) < ε`, then every fiber
`(alexandrovMap φ)⁻¹({p})` has diameter `< ε`. -/
theorem alexandrovMap_is_eps_map {X ι : Type*} [MetricSpace X] [Fintype ι]
    {U : ι → Set X} {φ : ι → C(X, ℝ)} (hφ : IsSubordinatePartitionOfUnity U φ)
    {ε : ℝ} (hε : 0 < ε) (hbd : ∀ i, Bornology.IsBounded (U i))
    (hdiam : ∀ i, Metric.diam (U i) < ε) (p : ι → ℝ) :
    Metric.diam (alexandrovMap φ ⁻¹' {p}) < ε := by
  rcases Set.eq_empty_or_nonempty (alexandrovMap φ ⁻¹' {p}) with hempty | hne
  · simpa [hempty] using hε
  · obtain ⟨i, hi⟩ := alexandrovMap_fiber_subset hφ hne
    exact (Metric.diam_mono hi (hbd i)).trans_lt (hdiam i)

/-- **Alexandrov's ε-Mapping Theorem (extended diameter form):** without boundedness hypotheses,
if every `U i` has `Metric.ediam (U i) < ε` (`0 < ε`), then every fiber of `alexandrovMap φ`
has `Metric.ediam < ε`. -/
theorem alexandrovMap_fiber_ediam_lt {X ι : Type*} [MetricSpace X] [Fintype ι]
    {U : ι → Set X} {φ : ι → C(X, ℝ)} (hφ : IsSubordinatePartitionOfUnity U φ)
    {ε : ENNReal} (hε : 0 < ε) (hdiam : ∀ i, Metric.ediam (U i) < ε) (p : ι → ℝ) :
    Metric.ediam (alexandrovMap φ ⁻¹' {p}) < ε := by
  rcases Set.eq_empty_or_nonempty (alexandrovMap φ ⁻¹' {p}) with hempty | hne
  · simpa [hempty] using hε
  · obtain ⟨i, hi⟩ := alexandrovMap_fiber_subset hφ hne
    exact (Metric.ediam_mono hi).trans_lt (hdiam i)

/-- **Existence of a metric partition of unity (Alexandrov 1928, Ch. II):** every finite open
cover `U : ι → Set X` of a metric space admits a subordinate continuous partition of unity,
constructed explicitly from the distance to complements `x ↦ dist(x, (U i)ᶜ)`. -/
theorem exists_metric_partitionOfUnity {X ι : Type*} [MetricSpace X] [Fintype ι]
    {U : ι → Set X} (hopen : ∀ i, IsOpen (U i)) (hcover : (⋃ i : ι, U i) = Set.univ) :
    ∃ φ : ι → C(X, ℝ), IsSubordinatePartitionOfUnity U φ := by
  classical
  let ψ : ι → X → ℝ := fun i x => if (U i)ᶜ.Nonempty then Metric.infDist x (U i)ᶜ else 1
  have hψ_cont : ∀ i, Continuous (ψ i) := by
    intro i
    dsimp only [ψ]
    split_ifs
    · exact Metric.continuous_infDist_pt (U i)ᶜ
    · exact continuous_const
  have hψ_nn : ∀ i x, 0 ≤ ψ i x := by
    intro i x
    dsimp only [ψ]
    split_ifs
    · exact Metric.infDist_nonneg
    · exact zero_le_one
  have hψ_pos_iff : ∀ i x, 0 < ψ i x ↔ x ∈ U i := by
    intro i x
    dsimp only [ψ]
    split_ifs with hne
    · constructor
      · intro hpos
        by_contra hnot
        have hzero : Metric.infDist x (U i)ᶜ = 0 := Metric.infDist_zero_of_mem hnot
        linarith
      · intro hx
        have hne0 : Metric.infDist x (U i)ᶜ ≠ 0 := by
          intro hzero
          have hmem : x ∈ (U i)ᶜ :=
            ((hopen i).isClosed_compl.mem_iff_infDist_zero hne).mpr hzero
          exact hmem hx
        exact lt_of_le_of_ne Metric.infDist_nonneg (Ne.symm hne0)
    · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
      simp [hne]
  let S : X → ℝ := fun x => ∑ i : ι, ψ i x
  have hS_cont : Continuous S := continuous_finsetSum _ fun i _ => hψ_cont i
  have hS_pos : ∀ x, 0 < S x := by
    intro x
    have hx : x ∈ ⋃ i : ι, U i := by rw [hcover]; trivial
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Finset.sum_pos' (fun j _ => hψ_nn j x)
      ⟨i, Finset.mem_univ i, (hψ_pos_iff i x).mpr hi⟩
  refine ⟨fun i => ⟨fun x => ψ i x / S x,
    (hψ_cont i).div hS_cont (fun x => ne_of_gt (hS_pos x))⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i x
    exact div_nonneg (hψ_nn i x) (le_of_lt (hS_pos x))
  · intro x
    change ∑ i : ι, ψ i x / S x = 1
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul]
    exact mul_inv_cancel₀ (ne_of_gt (hS_pos x))
  · intro i x hne
    change ψ i x / S x ≠ 0 at hne
    have hψne : ψ i x ≠ 0 := by
      intro hz
      apply hne
      simp [hz]
    exact (hψ_pos_iff i x).mp (lt_of_le_of_ne (hψ_nn i x) (Ne.symm hψne))

/-- **Alexandrov's 1928 Metric Nerve / ε-Mapping Existence Theorem:** given any finite open
cover `U : ι → Set X` of a metric space `X` by bounded open sets of diameter `< ε` (`0 < ε`)
and order at most `n + 1`, the nerve `nerve U` has dimension at most `n`, its geometric
realization `|nerve U|` is compact, and there exists a continuous map `f : X → |nerve U|`
whose every fiber has diameter `< ε`. -/
theorem alexandrov_exists_eps_nerve_map {X ι : Type*} [MetricSpace X] [Fintype ι]
    {U : ι → Set X} {n : ℕ} {ε : ℝ}
    (hopen : ∀ i, IsOpen (U i)) (hcover : (⋃ i : ι, U i) = Set.univ)
    (hord : coverOrderLe U (n + 1)) (hε : 0 < ε)
    (hbd : ∀ i, Bornology.IsBounded (U i)) (hdiam : ∀ i, Metric.diam (U i) < ε) :
    dimLe (nerve U) n ∧ IsCompact (geomRealization (nerve U)) ∧
      ∃ f : C(X, geomRealization (nerve U)),
        ∀ p : geomRealization (nerve U), Metric.diam (f ⁻¹' {p}) < ε := by
  obtain ⟨φ, hφ⟩ := exists_metric_partitionOfUnity hopen hcover
  refine ⟨(nerve_dimLe_iff_orderLe U n).mpr hord, isCompact_geomRealization (nerve U), ?_⟩
  let f : C(X, geomRealization (nerve U)) :=
    ⟨fun x => ⟨alexandrovMap φ x, alexandrovMap_mem_geomRealization hφ x⟩,
      (alexandrovMap_continuous φ).subtype_mk _⟩
  refine ⟨f, fun p => ?_⟩
  have hpre : f ⁻¹' {p} = alexandrovMap φ ⁻¹' {p.1} := by
    ext x
    simp [f, Subtype.ext_iff]
  rw [hpre]
  exact alexandrovMap_is_eps_map hφ hε hbd hdiam p.1

end SovietLean.Alexandrov1928
