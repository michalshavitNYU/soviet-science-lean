module

public import Mathlib.Analysis.CStarAlgebra.GelfandDuality
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Gelfand (1941), *Normierte Ringe*

Entry: `entries/analysis/1941-gelfand-normierte-ringe/`.

Gelfand's 1941 paper *Normierte Ringe* (*Matematicheskii Sbornik* (N.S.) **9**(51), 3–24) founds
the theory of commutative Banach algebras ("normed rings"). This file formalizes both the
foundational spectral results (which hold without commutativity) and the central theory of
commutative complex Banach algebras: maximal ideals, multiplicative linear functionals
(characters), the compact Hausdorff maximal ideal space, the Gelfand representation, and the
characterization of the radical.

## Results formalized

### General complex Banach algebras (no commutativity assumed)
1. **Nonempty spectrum** (`spectrum_nonempty`): every element `a` has some `λ ∈ ℂ` with `a - λ·1`
   not invertible.
2. **Spectral radius formula** (`spectral_radius_formula`):
   `max {|λ| : λ ∈ σ(a)} = lim_{n → ∞} ‖aⁿ‖^{1/n}`.
3. **Gelfand–Mazur theorem** (`gelfand_mazur`): if every nonzero element of `A` is invertible,
   then `A = ℂ·1`.
4. **Automatic continuity and norm bounds for characters** (`algHom_continuous`,
   `character_apply_mem_spectrum`, `character_norm_apply_le`, `character_opNorm_le_one`,
   `character_opNorm_eq_one`, `character_ker_isMaximal`): every algebra homomorphism `φ : A →ₐ[ℂ] ℂ`
   is automatically continuous with `‖φ a‖ ≤ ‖a‖` (hence `‖φ‖ ≤ 1`, and `‖φ‖ = 1` when `‖1‖ = 1`),
   satisfies `φ a ∈ spectrum ℂ a`, and has maximal kernel.
5. **Compact Hausdorff character space and contractivity of the Gelfand transform**
   (`characterSpace_compact_t2`, `gelfandTransform_norm_le`): `WeakDual.characterSpace ℂ A` is
   compact Hausdorff in the weak-* topology, and `WeakDual.gelfandTransform ℂ A` is
   norm-contractive.

### Commutative complex Banach algebras
6. **Maximal ideals and characters** (`maximal_ideal_isClosed`,
   `quotient_maximal_ideal_equiv_complex`, `existsUnique_sub_algebraMap_mem_maximal`,
   `existsUnique_character_ker_eq`, `characterSpace_nonempty`): every maximal ideal `M` is closed,
   has quotient `A ⧸ M ≃ₐ[ℂ] ℂ` via Gelfand–Mazur (so every `a ∈ A` differs from a unique scalar
   `z·1` by an element of `M`), and is the kernel of a unique character `φ ∈ characterSpace ℂ A`.
   When `A` is nontrivial, `characterSpace ℂ A` is nonempty.
7. **Gelfand invertibility criterion and Wiener-style corollary**
   (`isUnit_iff_gelfandTransform_ne_zero`, `isUnit_iff_isUnit_gelfandTransform`): an element `a ∈ A`
   is invertible in `A` iff its Gelfand transform never vanishes on `characterSpace ℂ A`,
   equivalently iff `gelfandTransform ℂ A a` is invertible in `C(characterSpace ℂ A, ℂ)`.
8. **Range and sup-norm of the Gelfand transform** (`range_gelfandTransform_eq_spectrum`,
   `gelfandTransform_nnnorm_eq_spectralRadius`, `gelfandTransform_norm_eq_spectralRadius`,
   `gelfandTransform_norm_eq_lim_pow_norm`): the range of `gelfandTransform ℂ A a` is precisely
   `spectrum ℂ a`, and its sup-norm equals the spectral radius `lim_{n → ∞} ‖aⁿ‖^{1/n}`.
9. **The radical and semisimplicity** (`gelfandTransform_eq_zero_iff_mem_maximal`,
   `gelfandTransform_eq_zero_iff_spectralRadius_zero`,
   `gelfandTransform_eq_zero_iff_quasinilpotent`, `gelfandTransform_injective_iff`): the kernel of
   the Gelfand transform coincides with the intersection of all maximal ideals (Gelfand's *Radikal*)
   and with the set of quasinilpotent elements (`r(a) = 0`, i.e. `‖aⁿ‖^{1/n} → 0`). In particular,
   the Gelfand representation is injective iff `A` is semisimple (has trivial radical).

## Formal version and Mathlib credits

"Normed ring" becomes `[NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]` (and
`[NormedCommRing A]` for the commutative theory). Gelfand assumes `‖e‖ = 1` for the unit; Mathlib
tracks this separately as `[NormOneClass A]`, and only `character_opNorm_eq_one` requires it —
passing through the unitization (`quasispectrum.norm_le_norm_of_mem`) gives `‖φ a‖ ≤ ‖a‖` and
`‖gelfandTransform ℂ A a‖ ≤ ‖a‖` even without `NormOneClass A`.

The underlying Banach-algebra, character-space, and Gelfand-transform machinery is due to Mathlib
authors (notably Jireh Loreaux and Frédéric Dupuis in
`Mathlib.Analysis.Normed.Algebra.GelfandFormula`, `Mathlib.Analysis.Normed.Algebra.Spectrum`,
`Mathlib.Analysis.Normed.Algebra.Basic`, `Mathlib.Topology.Algebra.Module.Spaces.CharacterSpace`,
and `Mathlib.Analysis.CStarAlgebra.GelfandDuality`).
-/

@[expose] public section

open Filter Topology
open scoped NNReal ENNReal

namespace SovietLean.Gelfand1941

section General

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **The spectrum of every element of a nonzero complex Banach algebra is nonempty.** -/
theorem spectrum_nonempty [Nontrivial A] (a : A) : (spectrum ℂ a).Nonempty :=
  spectrum.nonempty a

/-- **Gelfand's spectral radius formula**: `r(a) = lim_{n→∞} ‖aⁿ‖^{1/n}`. -/
theorem spectral_radius_formula (a : A) :
    Tendsto (fun n : ℕ ↦ (‖a ^ n‖₊ : ℝ≥0∞) ^ (1 / n : ℝ)) atTop (𝓝 (spectralRadius ℂ a)) :=
  spectrum.pow_nnnorm_pow_one_div_tendsto_nhds_spectralRadius a

/-- **Gelfand–Mazur theorem**: a complex Banach algebra in which every nonzero element is
invertible is `ℂ` itself: every element is `z • 1` for exactly one complex number `z`. -/
theorem gelfand_mazur (hA : ∀ {a : A}, IsUnit a ↔ a ≠ 0) (a : A) :
    ∃! z : ℂ, algebraMap ℂ A z = a :=
  (NormedRing.algEquivComplexOfComplete hA).bijective.existsUnique a

/-- **Automatic continuity of multiplicative linear functionals**: every unital algebra homomorphism
`φ : A →ₐ[ℂ] ℂ` on a complex Banach algebra is automatically continuous. -/
theorem algHom_continuous (φ : A →ₐ[ℂ] ℂ) : Continuous φ :=
  map_continuous φ

omit [CompleteSpace A] in
/-- **Character values lie in the spectrum**: for every character `φ` and `a : A`,
`φ a ∈ spectrum ℂ a`. -/
theorem character_apply_mem_spectrum (φ : WeakDual.characterSpace ℂ A) (a : A) :
    φ a ∈ spectrum ℂ a :=
  WeakDual.CharacterSpace.apply_mem_spectrum φ a

/-- **Characters are pointwise contractive**: `‖φ a‖ ≤ ‖a‖` for every character `φ` and `a : A`
(even without assuming `‖1‖ = 1`). -/
theorem character_norm_apply_le (φ : WeakDual.characterSpace ℂ A) (a : A) :
    ‖φ a‖ ≤ ‖a‖ :=
  quasispectrum.norm_le_norm_of_mem <|
    (quasispectrum_eq_spectrum_union_zero ℂ a).symm ▸
      Set.mem_union_left _ (WeakDual.CharacterSpace.apply_mem_spectrum φ a)

/-- **Operator norm bound for characters**: every character has operator norm at most `1`. -/
theorem character_opNorm_le_one (φ : WeakDual.characterSpace ℂ A) :
    ‖WeakDual.CharacterSpace.toCLM φ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun a ↦ by
    simpa only [WeakDual.CharacterSpace.coe_toCLM, one_mul] using character_norm_apply_le φ a

/-- **Operator norm of characters when `‖1‖ = 1`**: under Gelfand's normalization `‖1‖ = 1`,
every character has operator norm equal to `1`. -/
theorem character_opNorm_eq_one [NormOneClass A] (φ : WeakDual.characterSpace ℂ A) :
    ‖WeakDual.CharacterSpace.toCLM φ‖ = 1 :=
  AlgHom.toContinuousLinearMap_norm (WeakDual.CharacterSpace.toAlgHom φ)

omit [CompleteSpace A] in
/-- **Kernels of characters are maximal ideals**. -/
theorem character_ker_isMaximal (φ : WeakDual.characterSpace ℂ A) :
    (RingHom.ker φ).IsMaximal :=
  WeakDual.ker_isMaximal φ

/-- **Compact Hausdorff maximal ideal / character space**: `WeakDual.characterSpace ℂ A` is a
compact Hausdorff space in the weak-* topology (by Banach–Alaoglu). -/
theorem characterSpace_compact_t2 :
    CompactSpace (WeakDual.characterSpace ℂ A) ∧ T2Space (WeakDual.characterSpace ℂ A) :=
  ⟨inferInstance, inferInstance⟩

/-- **The Gelfand transform is norm-contractive**: `‖gelfandTransform ℂ A a‖ ≤ ‖a‖` in the sup-norm
on `C(WeakDual.characterSpace ℂ A, ℂ)`. -/
theorem gelfandTransform_norm_le (a : A) :
    ‖WeakDual.gelfandTransform ℂ A a‖ ≤ ‖a‖ :=
  (ContinuousMap.norm_le _ (norm_nonneg a)).mpr fun φ ↦ character_norm_apply_le φ a

end General

section Commutative

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [NormedAlgebra ℂ A] in
/-- **Every maximal ideal of a commutative complex Banach algebra is closed.** -/
theorem maximal_ideal_isClosed (M : Ideal A) [M.IsMaximal] : IsClosed (M : Set A) :=
  Ideal.IsMaximal.isClosed

/-- **Quotient by a maximal ideal**: for every maximal ideal `M`, the quotient Banach algebra
`A ⧸ M` is isomorphic as a `ℂ`-algebra to `ℂ` (via Gelfand–Mazur). -/
theorem quotient_maximal_ideal_equiv_complex (M : Ideal A) [M.IsMaximal] :
    Nonempty ((A ⧸ M) ≃ₐ[ℂ] ℂ) :=
  ⟨(NormedRing.algEquivComplexOfComplete
    (letI := Ideal.Quotient.field M; isUnit_iff_ne_zero (G₀ := A ⧸ M))).symm⟩

/-- **Bijection between maximal ideals and characters**: every maximal ideal `M` is the kernel of a
unique character `φ : WeakDual.characterSpace ℂ A`. -/
theorem existsUnique_character_ker_eq (M : Ideal A) [M.IsMaximal] :
    ∃! φ : WeakDual.characterSpace ℂ A, RingHom.ker φ = M := by
  refine ⟨M.toCharacterSpace, ?_, ?_⟩
  · have hle : M ≤ RingHom.ker M.toCharacterSpace := fun a ha ↦
      M.toCharacterSpace_apply_eq_zero_of_mem ha
    exact (Ideal.IsMaximal.eq_of_le inferInstance (WeakDual.ker_isMaximal _).ne_top hle).symm
  · intro ψ hψ
    have hle : M ≤ RingHom.ker M.toCharacterSpace := fun a ha ↦
      M.toCharacterSpace_apply_eq_zero_of_mem ha
    have hker : RingHom.ker M.toCharacterSpace = M :=
      (Ideal.IsMaximal.eq_of_le inferInstance (WeakDual.ker_isMaximal _).ne_top hle).symm
    exact WeakDual.CharacterSpace.ext_ker (hψ.trans hker.symm)

/-- **Codimension-1 characterization of maximal ideals**: for every maximal ideal `M` and `a : A`,
there is a unique complex scalar `z` such that `a - z • 1 ∈ M` (namely `z = φ a` for the character
`φ` with kernel `M`). -/
theorem existsUnique_sub_algebraMap_mem_maximal (M : Ideal A) [M.IsMaximal] (a : A) :
    ∃! z : ℂ, a - algebraMap ℂ A z ∈ M := by
  obtain ⟨φ, hφ, -⟩ := existsUnique_character_ker_eq M
  refine ⟨φ a, ?_, ?_⟩
  · change a - algebraMap ℂ A (φ a) ∈ M
    simp [← hφ, AlgHomClass.commutes]
  · intro z hz
    simp only [← hφ, RingHom.mem_ker, map_sub, AlgHomClass.commutes,
      Algebra.algebraMap_self, RingHom.id_apply, sub_eq_zero] at hz
    exact hz.symm

/-- **The character space of a nontrivial commutative complex Banach algebra is nonempty.** -/
theorem characterSpace_nonempty [Nontrivial A] : Nonempty (WeakDual.characterSpace ℂ A) :=
  inferInstance

/-- **Gelfand's invertibility criterion**: an element `a` of a commutative complex Banach algebra is
invertible if and only if its Gelfand transform never vanishes on the character space. -/
theorem isUnit_iff_gelfandTransform_ne_zero (a : A) :
    IsUnit a ↔ ∀ φ : WeakDual.characterSpace ℂ A, WeakDual.gelfandTransform ℂ A a φ ≠ 0 := by
  constructor
  · intro ha φ
    exact (ha.map (WeakDual.CharacterSpace.toAlgHom φ)).ne_zero
  · intro h
    by_contra ha
    obtain ⟨φ, hφ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
    exact h φ hφ

/-- **Wiener-style invertibility corollary**: an element `a` is invertible in `A` if and only if its
Gelfand transform is invertible in `C(WeakDual.characterSpace ℂ A, ℂ)`. -/
theorem isUnit_iff_isUnit_gelfandTransform (a : A) :
    IsUnit a ↔ IsUnit (WeakDual.gelfandTransform ℂ A a) := by
  rw [isUnit_iff_gelfandTransform_ne_zero, ContinuousMap.isUnit_iff_forall_ne_zero]

/-- **The range of the Gelfand transform equals the spectrum**:
`Set.range (gelfandTransform ℂ A a) = spectrum ℂ a`. -/
theorem range_gelfandTransform_eq_spectrum (a : A) :
    Set.range (WeakDual.gelfandTransform ℂ A a) = spectrum ℂ a := by
  rw [← ContinuousMap.spectrum_eq_range, spectrum.gelfandTransform_eq]

/-- **The sup-norm of the Gelfand transform equals the spectral radius** (in `ℝ≥0∞`). -/
theorem gelfandTransform_nnnorm_eq_spectralRadius (a : A) :
    (‖WeakDual.gelfandTransform ℂ A a‖₊ : ℝ≥0∞) = spectralRadius ℂ a := by
  have hne : spectralRadius ℂ a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm a)
  apply le_antisymm
  · rw [← ENNReal.coe_toNNReal hne, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm]
    refine (ContinuousMap.norm_le _ (NNReal.coe_nonneg _)).mpr fun φ ↦ ?_
    rw [← coe_nnnorm, NNReal.coe_le_coe, ← ENNReal.coe_le_coe, ENNReal.coe_toNNReal hne,
      spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ a) ↦ (‖k‖₊ : ℝ≥0∞))
      (φ a) (WeakDual.CharacterSpace.apply_mem_spectrum φ a)
  · rw [spectralRadius_eq_of_unital]
    refine iSup₂_le fun z hz ↦ ?_
    obtain ⟨φ, rfl⟩ := WeakDual.CharacterSpace.mem_spectrum_iff_exists.mp hz
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, coe_nnnorm, coe_nnnorm]
    exact ContinuousMap.norm_coe_le_norm (WeakDual.gelfandTransform ℂ A a) φ

/-- **The sup-norm of the Gelfand transform equals the spectral radius** (in `ℝ`). -/
theorem gelfandTransform_norm_eq_spectralRadius (a : A) :
    ‖WeakDual.gelfandTransform ℂ A a‖ = (spectralRadius ℂ a).toReal := by
  rw [← gelfandTransform_nnnorm_eq_spectralRadius a, ENNReal.coe_toReal, coe_nnnorm]

/-- **Gelfand's sup-norm limit formula**:
`lim_{n → ∞} ‖aⁿ‖^{1/n} = ‖gelfandTransform ℂ A a‖` in `ℝ`. -/
theorem gelfandTransform_norm_eq_lim_pow_norm (a : A) :
    Tendsto (fun n : ℕ ↦ ‖a ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 ‖WeakDual.gelfandTransform ℂ A a‖) := by
  have hne : spectralRadius ℂ a ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.coe_ne_top (spectralRadius_le_nnnorm a)
  have hlim := (ENNReal.tendsto_toReal hne).comp
    (spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius a)
  rw [← gelfandTransform_norm_eq_spectralRadius a] at hlim
  refine hlim.congr fun n ↦ ?_
  simp only [Function.comp_apply, ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg _) _)]

/-- **Kernel of the Gelfand transform equals the radical (intersection of all maximal ideals)**:
`gelfandTransform ℂ A a = 0` iff `a` lies in every maximal ideal of `A`. -/
theorem gelfandTransform_eq_zero_iff_mem_maximal (a : A) :
    WeakDual.gelfandTransform ℂ A a = 0 ↔ ∀ M : Ideal A, M.IsMaximal → a ∈ M := by
  constructor
  · intro ha M hM
    obtain ⟨φ, hφ, -⟩ := existsUnique_character_ker_eq M
    rw [← hφ, RingHom.mem_ker]
    exact congr($ha φ)
  · intro h
    ext φ
    exact h (RingHom.ker φ) (WeakDual.ker_isMaximal φ)

/-- **Kernel of the Gelfand transform equals elements of zero spectral radius**:
`gelfandTransform ℂ A a = 0 ↔ spectralRadius ℂ a = 0`. -/
theorem gelfandTransform_eq_zero_iff_spectralRadius_zero (a : A) :
    WeakDual.gelfandTransform ℂ A a = 0 ↔ spectralRadius ℂ a = 0 := by
  rw [← gelfandTransform_nnnorm_eq_spectralRadius a, ENNReal.coe_eq_zero, nnnorm_eq_zero]

/-- **Gelfand's radical theorem (generalized nilpotents)**: `gelfandTransform ℂ A a = 0` if and only
if `a` is quasinilpotent (`‖aⁿ‖^{1/n} → 0`). -/
theorem gelfandTransform_eq_zero_iff_quasinilpotent (a : A) :
    WeakDual.gelfandTransform ℂ A a = 0 ↔
      Tendsto (fun n : ℕ ↦ ‖a ^ n‖ ^ (1 / n : ℝ)) atTop (𝓝 0) := by
  constructor
  · intro ha
    simpa only [ha, norm_zero] using gelfandTransform_norm_eq_lim_pow_norm a
  · intro h
    have hnorm : ‖WeakDual.gelfandTransform ℂ A a‖ = 0 :=
      tendsto_nhds_unique (gelfandTransform_norm_eq_lim_pow_norm a) h
    exact norm_eq_zero.mp hnorm

/-- **Semisimplicity criterion**: the Gelfand representation is injective if and only if `A` has
trivial radical (no nonzero quasinilpotent elements). -/
theorem gelfandTransform_injective_iff :
    Function.Injective (WeakDual.gelfandTransform ℂ A) ↔
      ∀ a : A, spectralRadius ℂ a = 0 → a = 0 := by
  rw [injective_iff_map_eq_zero]
  simp_rw [gelfandTransform_eq_zero_iff_spectralRadius_zero]

end Commutative

end SovietLean.Gelfand1941
