module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Ostrogradsky (1831), *Note sur la théorie de la chaleur*

Entry: `entries/analysis/1831-ostrogradsky-theorie-chaleur/`.

Mikhail Vasilyevich Ostrogradsky's memoir (read 5 November 1828; published in *Mémoires de
l'Académie Impériale des Sciences de Saint-Pétersbourg*, 6e série, Sciences mathématiques,
physiques et naturelles, Tome I (1831), pp. 129–138) establishes the three-dimensional divergence
theorem, develops a general symbolic integration-by-parts and adjoint-operator formalism for linear
partial differential equations, and applies it to the three-dimensional heat equation with Robin
(radiation) boundary conditions to derive eigenfunction orthogonality, eigenfunction expansions,
and the Fourier–Ostrogradsky coefficient formula.

## Paper results and formalization map

| Paper | Lean | Status |
|---|---|---|
| pp. 130–131 — Prism-slicing identities | `integral_partialX_eq_fluxX` (and `Y`, `Z`) | proved |
| Eq. (1), p. 131 — 3D divergence theorem | `ostrogradsky_divergence_box` | proved |
| Eq. (1), p. 131 — `n`D divergence theorem | `ostrogradsky_divergence_rn` | proved |
| Eq. (3), p. 132 — Symbolic ideal factoring | `ostrogradsky_symbol_factorization` | proved |
| Eq. (8), p. 133 — Adjoint symbol factoring | `ostrogradsky_adjoint_factorization` | proved |
| pp. 132–135 — Green's first identity | `green_first_identity` | proved |
| pp. 133, 135 — Green's second identity | `green_second_identity` | proved |
| Eqs. (10), (15)–(18) — Robin orthogonality | `robin_eigenfunction_orthogonal` | proved |
| p. 138 — Reality of Robin eigenvalues | `robin_eigenvalue_real` | proved |
| p. 138 — Energy & `ϑ² ≥ 0` | `robin_eigenvalue_energy_eq`, `robin_eigenvalue_pos` | proved |
| Eqs. (11)–(14) — Separated mode | `separated_mode_solves_heat` | proved |
| Eqs. (19)–(21) — Coefficients | `fourier_ostrogradsky_coeff` | proved |
| Eq. (20) — Superposition | `superposition_solves_heat`, `superposition_energy_antitone` | proved |
| Eqs. (11)–(13) — Uniqueness | `heat_energy_deriv_eq`, `heat_robin_unique` | proved |
| pp. 137–138 — 1D Robin | `robin_1d_orthogonal`, `dirichlet_mode_1d_eigenfunction` | proved |
| p. 137 — Dirichlet kernel | `dirichlet_kernel_identity`, `dirichlet_kernel_eq_div` | proved |
| Eq. (22), p. 138 — Fourier series | `ostrogradsky_fourier_series_eq22` | proved |

## How the formal statements match the original

* **Domain.** Ostrogradsky considers a general bounded 3D solid ("sphéroïde") with smooth surface
  and outward normal direction cosines `(cos λ, cos μ, cos ν)`. We formalize the 3D theory on an
  arbitrary axis-aligned box `B = [a₁, b₁] × [a₂, b₂] × [a₃, b₃]` (`Box3`), where the six faces
  have outward unit normals `(±1, 0, 0), (0, ±1, 0), (0, 0, ±1)`. The proof of
  `ostrogradsky_divergence_box` directly follows Ostrogradsky's prism-slicing method on pp. 130–131
  via Fubini's theorem and the Fundamental Theorem of Calculus. We also include
  `ostrogradsky_divergence_rn` on arbitrary `n`-dimensional boxes in `ℝⁿ` by invoking Mathlib's
  `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'` (by Yury Kudryashov).
* **Regularity.** Ostrogradsky assumes `p, q, r` remain finite inside the solid and manipulates
  partial derivatives freely. We make the regularity explicit via `IsC1OnBox` and `IsC2OnBox`
  (joint continuity of the function and its relevant partial derivatives on the closed box, plus
  differentiability along coordinate lines).
* **Symbolic operator calculus.** Eqs. (3) and (8) treat differential operators via commuting
  indeterminates `α, β, γ, α', β', γ'`. We formalize these directly in `MvPolynomial (Fin 6) ℝ`.
* **Eigenvalues and diffusivity.** Ostrogradsky writes the heat equation Eq. (11) with unit
  diffusivity (`a = 1`) and writes eigenvalues as `ϑ²`. We formulate the Helmholtz equation with a
  general scalar `lam` (`Δu + lam * u = 0`) so that reality (`robin_eigenvalue_real`),
  nonnegativity (`robin_eigenvalue_nonneg`), and strict positivity (`robin_eigenvalue_pos`) are
  genuinely proved rather than built into the notation, and we keep a general diffusivity constant
  `a` (setting `a = 1` recovers Eq. (11)).
* **Fourier series Eq. (22).** Ostrogradsky's p. 137–138 argument uses the Dirichlet kernel (with a
  printed misprint `n - 1/2` for `n + 1/2`) and a heuristic localization of the integral. We prove
  the exact Dirichlet kernel identity with `n + 1/2`, its unit integral normalization, and the
  rigorous pointwise convergence of Eq. (22) for continuous `2π`-periodic functions with summable
  Fourier coefficients via Mathlib's `has_pointwise_sum_fourier_series_of_summable` (in
  `Mathlib.Analysis.Fourier.AddCircle`, by David Loeffler and Heather Macbeth).
-/

@[expose] public section

open MeasureTheory Set Filter Finset Real
open scoped Topology

namespace SovietLean.Ostrogradsky1831

/-! ### Section 1: 3D Box Geometry, Partial Derivatives, and Ostrogradsky's Divergence Theorem -/

/-- An axis-aligned closed box `[a₁, b₁] × [a₂, b₂] × [a₃, b₃]` in `ℝ³`. -/
structure Box3 where
  a₁ : ℝ
  b₁ : ℝ
  a₂ : ℝ
  b₂ : ℝ
  a₃ : ℝ
  b₃ : ℝ
  h₁ : a₁ ≤ b₁
  h₂ : a₂ ≤ b₂
  h₃ : a₃ ≤ b₃

/-- Point membership `(x, y, z) ∈ B` (closed box). -/
def Box3.mem (B : Box3) (x y z : ℝ) : Prop :=
  x ∈ Icc B.a₁ B.b₁ ∧ y ∈ Icc B.a₂ B.b₂ ∧ z ∈ Icc B.a₃ B.b₃

/-- Interior point membership `(x, y, z) ∈ int(B)`. -/
def Box3.memInterior (B : Box3) (x y z : ℝ) : Prop :=
  x ∈ Ioo B.a₁ B.b₁ ∧ y ∈ Ioo B.a₂ B.b₂ ∧ z ∈ Ioo B.a₃ B.b₃

lemma Box3.memInterior.mem {B : Box3} {x y z : ℝ} (h : B.memInterior x y z) : B.mem x y z :=
  ⟨Ioo_subset_Icc_self h.1, Ioo_subset_Icc_self h.2.1, Ioo_subset_Icc_self h.2.2⟩

/-- The closed box `B` as a subset of `ℝ × ℝ × ℝ`. -/
def Box3.toSet (B : Box3) : Set (ℝ × ℝ × ℝ) :=
  Icc B.a₁ B.b₁ ×ˢ (Icc B.a₂ B.b₂ ×ˢ Icc B.a₃ B.b₃)

lemma Box3.isCompact_toSet (B : Box3) : IsCompact B.toSet :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- Partial derivative with respect to `x`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' y z) x

/-- Partial derivative with respect to `y`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (fun y' ↦ f x y' z) y

/-- Partial derivative with respect to `z`. -/
noncomputable def partialZ (f : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  deriv (fun z' ↦ f x y z') z

/-- Three-dimensional Laplacian `Δu = ∂²u/∂x² + ∂²u/∂y² + ∂²u/∂z²`. -/
noncomputable def laplacian (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  partialX (partialX u) x y z + partialY (partialY u) x y z + partialZ (partialZ u) x y z

/-- Squared Euclidean norm of the gradient `|∇u|² = (∂u/∂x)² + (∂u/∂y)² + (∂u/∂z)²`. -/
noncomputable def gradSq (u : ℝ → ℝ → ℝ → ℝ) (x y z : ℝ) : ℝ :=
  (partialX u x y z) ^ 2 + (partialY u x y z) ^ 2 + (partialZ u x y z) ^ 2

/-- Iterated triple integral `∭_B f(x, y, z) dx dy dz` over a 3D box. -/
noncomputable def boxIntegral (B : Box3) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in B.a₁..B.b₁, ∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃, f x y z

/-- Outward flux across the `x`-faces (`x = b₁` with `+1` and `x = a₁` with `-1`). -/
noncomputable def fluxX (B : Box3) (p : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃, (p B.b₁ y z - p B.a₁ y z)

/-- Outward flux across the `y`-faces (`y = b₂` with `+1` and `y = a₂` with `-1`). -/
noncomputable def fluxY (B : Box3) (q : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in B.a₁..B.b₁, ∫ z in B.a₃..B.b₃, (q x B.b₂ z - q x B.a₂ z)

/-- Outward flux across the `z`-faces (`z = b₃` with `+1` and `z = a₃` with `-1`). -/
noncomputable def fluxZ (B : Box3) (r : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  ∫ x in B.a₁..B.b₁, ∫ y in B.a₂..B.b₂, (r x y B.b₃ - r x y B.a₃)

/-- Total outward surface flux `∬_{∂B} (p cos λ + q cos μ + r cos ν) ds` across all six faces. -/
noncomputable def boundaryFlux (B : Box3) (p q r : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  fluxX B p + fluxY B q + fluxZ B r

/-- Surface integral `∬_{∂B} g ds` of a scalar function over all six faces of the box `B`. -/
noncomputable def boundaryIntegral (B : Box3) (g : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃, (g B.b₁ y z + g B.a₁ y z)) +
  (∫ x in B.a₁..B.b₁, ∫ z in B.a₃..B.b₃, (g x B.b₂ z + g x B.a₂ z)) +
  (∫ x in B.a₁..B.b₁, ∫ y in B.a₂..B.b₂, (g x y B.b₃ + g x y B.a₃))

/-- Surface integral `∬_{∂B} g (∂u/∂n) ds` of `g` times the outward normal derivative of `u`. -/
noncomputable def normalDerivFlux (B : Box3) (g u : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  boundaryFlux B
    (fun x y z ↦ g x y z * partialX u x y z)
    (fun x y z ↦ g x y z * partialY u x y z)
    (fun x y z ↦ g x y z * partialZ u x y z)

/-- Joint continuity on a closed 3D box. -/
def ContinuousOnBox (B : Box3) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) B.toSet

/-- `C¹`-regularity on a closed 3D box: `f` and its three partial derivatives are jointly continuous
on `B`, and `f` is differentiable along every coordinate line inside `B`. -/
structure IsC1OnBox (B : Box3) (f : ℝ → ℝ → ℝ → ℝ) : Prop where
  cont : ContinuousOnBox B f
  contX : ContinuousOnBox B (partialX f)
  contY : ContinuousOnBox B (partialY f)
  contZ : ContinuousOnBox B (partialZ f)
  diffX : ∀ x y z, B.mem x y z → DifferentiableAt ℝ (fun x' ↦ f x' y z) x
  diffY : ∀ x y z, B.mem x y z → DifferentiableAt ℝ (fun y' ↦ f x y' z) y
  diffZ : ∀ x y z, B.mem x y z → DifferentiableAt ℝ (fun z' ↦ f x y z') z

/-- `C²`-regularity on a closed 3D box: `u` and its first partial derivatives are `C¹` on `B`. -/
structure IsC2OnBox (B : Box3) (u : ℝ → ℝ → ℝ → ℝ) : Prop where
  c1 : IsC1OnBox B u
  c1X : IsC1OnBox B (partialX u)
  c1Y : IsC1OnBox B (partialY u)
  c1Z : IsC1OnBox B (partialZ u)

/-! #### Auxiliary continuity, integrability, and Fubini lemmas on `Box3` -/

lemma ContinuousOnBox.add {B : Box3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) (hg : ContinuousOnBox B g) :
    ContinuousOnBox B (fun x y z ↦ f x y z + g x y z) :=
  ContinuousOn.add hf hg

lemma ContinuousOnBox.sub {B : Box3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) (hg : ContinuousOnBox B g) :
    ContinuousOnBox B (fun x y z ↦ f x y z - g x y z) :=
  ContinuousOn.sub hf hg

lemma ContinuousOnBox.mul {B : Box3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) (hg : ContinuousOnBox B g) :
    ContinuousOnBox B (fun x y z ↦ f x y z * g x y z) :=
  ContinuousOn.mul hf hg

lemma ContinuousOnBox.const_mul {B : Box3} (c : ℝ) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) :
    ContinuousOnBox B (fun x y z ↦ c * f x y z) :=
  continuousOn_const.mul hf

lemma ContinuousOnBox.sq {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f) :
    ContinuousOnBox B (fun x y z ↦ (f x y z) ^ 2) :=
  hf.pow 2

lemma ContinuousOnBox.neg {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f) :
    ContinuousOnBox B (fun x y z ↦ -f x y z) :=
  ContinuousOn.neg hf

lemma ContinuousOnBox.cont_z {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f)
    {x y : ℝ} (hx : x ∈ Icc B.a₁ B.b₁) (hy : y ∈ Icc B.a₂ B.b₂) :
    ContinuousOn (fun z ↦ f x y z) (Icc B.a₃ B.b₃) :=
  hf.comp (continuousOn_const.prodMk (continuousOn_const.prodMk continuousOn_id))
    (fun _ hz ↦ ⟨hx, hy, hz⟩)

lemma ContinuousOnBox.cont_y {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f)
    {x z : ℝ} (hx : x ∈ Icc B.a₁ B.b₁) (hz : z ∈ Icc B.a₃ B.b₃) :
    ContinuousOn (fun y ↦ f x y z) (Icc B.a₂ B.b₂) :=
  hf.comp (continuousOn_const.prodMk (continuousOn_id.prodMk continuousOn_const))
    (fun _ hy ↦ ⟨hx, hy, hz⟩)

lemma ContinuousOnBox.cont_x {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f)
    {y z : ℝ} (hy : y ∈ Icc B.a₂ B.b₂) (hz : z ∈ Icc B.a₃ B.b₃) :
    ContinuousOn (fun x ↦ f x y z) (Icc B.a₁ B.b₁) :=
  hf.comp (continuousOn_id.prodMk (continuousOn_const.prodMk continuousOn_const))
    (fun _ hx ↦ ⟨hx, hy, hz⟩)

lemma ContinuousOnBox.cont_yz {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f)
    {x : ℝ} (hx : x ∈ Icc B.a₁ B.b₁) :
    ContinuousOn (fun q : ℝ × ℝ ↦ f x q.1 q.2) (Icc B.a₂ B.b₂ ×ˢ Icc B.a₃ B.b₃) :=
  hf.comp
    (continuousOn_const.prodMk (continuous_fst.continuousOn.prodMk continuous_snd.continuousOn))
    (fun _ hq ↦ ⟨hx, hq.1, hq.2⟩)

lemma ContinuousOnBox.integrableOn_Ioc_prod {B : Box3} {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) :
    Integrable (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      ((volume.restrict (Ioc B.a₁ B.b₁)).prod
        ((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃)))) := by
  rw [Measure.prod_restrict, Measure.prod_restrict]
  exact (hf.integrableOn_compact B.isCompact_toSet).mono_set
    (prod_mono Ioc_subset_Icc_self (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))

/-- The iterated triple integral `boxIntegral B f` equals the 3D Bochner set integral over
`B.toSet`. -/
lemma boxIntegral_eq_setIntegral {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f) :
    boxIntegral B f = ∫ p in B.toSet, f p.1 p.2.1 p.2.2 := by
  have hint := hf.integrableOn_Ioc_prod
  have h1 : (∫ p : ℝ × ℝ × ℝ, f p.1 p.2.1 p.2.2 ∂((volume.restrict (Ioc B.a₁ B.b₁)).prod
      ((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃))))) =
      ∫ x in Ioc B.a₁ B.b₁, ∫ q : ℝ × ℝ, f x q.1 q.2
        ∂((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃))) :=
    MeasureTheory.integral_prod _ hint
  have h2 : ∀ x ∈ Ioc B.a₁ B.b₁,
      (∫ q : ℝ × ℝ, f x q.1 q.2
        ∂((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃)))) =
      ∫ y in Ioc B.a₂ B.b₂, ∫ z in Ioc B.a₃ B.b₃, f x y z := by
    intro x hx
    have hcx : ContinuousOn (fun q : ℝ × ℝ ↦ f x q.1 q.2) (Icc B.a₂ B.b₂ ×ˢ Icc B.a₃ B.b₃) :=
      hf.cont_yz (Ioc_subset_Icc_self hx)
    have hix : Integrable (fun q : ℝ × ℝ ↦ f x q.1 q.2)
        ((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃))) := by
      rw [Measure.prod_restrict]
      exact (hcx.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_prod _ hix
  have hprod : (volume.restrict (Ioc B.a₁ B.b₁)).prod
      ((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃))) =
      volume.restrict (Ioc B.a₁ B.b₁ ×ˢ (Ioc B.a₂ B.b₂ ×ˢ Ioc B.a₃ B.b₃)) := by
    rw [Measure.prod_restrict, Measure.prod_restrict]
    simp only [Measure.volume_eq_prod]
  have hae : (Ioc B.a₁ B.b₁ ×ˢ (Ioc B.a₂ B.b₂ ×ˢ Ioc B.a₃ B.b₃) : Set (ℝ × ℝ × ℝ)) =ᵐ[volume]
      B.toSet := by
    rw [Measure.volume_eq_prod]
    exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc
      (by rw [Measure.volume_eq_prod]; exact Measure.set_prod_ae_eq Ioc_ae_eq_Icc Ioc_ae_eq_Icc)
  calc boxIntegral B f
      = ∫ x in Ioc B.a₁ B.b₁, ∫ y in Ioc B.a₂ B.b₂, ∫ z in Ioc B.a₃ B.b₃, f x y z := by
        simp_rw [boxIntegral, intervalIntegral.integral_of_le B.h₁,
          intervalIntegral.integral_of_le B.h₂, intervalIntegral.integral_of_le B.h₃]
    _ = ∫ x in Ioc B.a₁ B.b₁, ∫ q : ℝ × ℝ, f x q.1 q.2
          ∂((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃))) :=
        setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ (h2 x hx).symm)
    _ = ∫ p in Ioc B.a₁ B.b₁ ×ˢ (Ioc B.a₂ B.b₂ ×ˢ Ioc B.a₃ B.b₃), f p.1 p.2.1 p.2.2 := by
        rw [← hprod, ← h1]
    _ = ∫ p in B.toSet, f p.1 p.2.1 p.2.2 := setIntegral_congr_set hae

lemma boxIntegral_add {B : Box3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) (hg : ContinuousOnBox B g) :
    boxIntegral B (fun x y z ↦ f x y z + g x y z) = boxIntegral B f + boxIntegral B g := by
  rw [boxIntegral_eq_setIntegral (hf.add hg), boxIntegral_eq_setIntegral hf,
    boxIntegral_eq_setIntegral hg,
    integral_add (hf.integrableOn_compact B.isCompact_toSet)
      (hg.integrableOn_compact B.isCompact_toSet)]

lemma boxIntegral_sub {B : Box3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) (hg : ContinuousOnBox B g) :
    boxIntegral B (fun x y z ↦ f x y z - g x y z) = boxIntegral B f - boxIntegral B g := by
  rw [boxIntegral_eq_setIntegral (hf.sub hg), boxIntegral_eq_setIntegral hf,
    boxIntegral_eq_setIntegral hg,
    integral_sub (hf.integrableOn_compact B.isCompact_toSet)
      (hg.integrableOn_compact B.isCompact_toSet)]

lemma boxIntegral_const_mul {B : Box3} (c : ℝ) {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f) :
    boxIntegral B (fun x y z ↦ c * f x y z) = c * boxIntegral B f := by
  rw [boxIntegral_eq_setIntegral (hf.const_mul c), boxIntegral_eq_setIntegral hf,
    integral_const_mul]

lemma boxIntegral_congr {B : Box3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : ContinuousOnBox B f) (hg : ContinuousOnBox B g)
    (h : ∀ x y z, B.mem x y z → f x y z = g x y z) :
    boxIntegral B f = boxIntegral B g := by
  rw [boxIntegral_eq_setIntegral hf, boxIntegral_eq_setIntegral hg]
  exact setIntegral_congr_fun
    (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
    (fun p hp ↦ h p.1 p.2.1 p.2.2 hp)

lemma boxIntegral_nonneg {B : Box3} {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f)
    (h0 : ∀ x y z, B.mem x y z → 0 ≤ f x y z) :
    0 ≤ boxIntegral B f := by
  rw [boxIntegral_eq_setIntegral hf]
  exact setIntegral_nonneg
    (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))
    (fun p hp ↦ h0 p.1 p.2.1 p.2.2 hp)

lemma boxIntegral_finsetSum {ι : Type*} {B : Box3} (S : Finset ι)
    (F : ι → ℝ → ℝ → ℝ → ℝ) (hF : ∀ k ∈ S, ContinuousOnBox B (F k)) :
    boxIntegral B (fun x y z ↦ ∑ k ∈ S, F k x y z) = ∑ k ∈ S, boxIntegral B (F k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [boxIntegral]
  | @insert k T hk ih =>
    have hck : ContinuousOnBox B (F k) := hF k (mem_insert_self k T)
    have hcT : ContinuousOnBox B (fun x y z ↦ ∑ m ∈ T, F m x y z) :=
      continuousOn_finsetSum T fun m hm ↦ hF m (mem_insert_of_mem hm)
    have hcongr : boxIntegral B (fun x y z ↦ ∑ m ∈ insert k T, F m x y z) =
        boxIntegral B (fun x y z ↦ F k x y z + ∑ m ∈ T, F m x y z) := by
      refine boxIntegral_congr (continuousOn_finsetSum _ hF) (hck.add hcT) fun x y z _ ↦ ?_
      rw [Finset.sum_insert hk]
    rw [hcongr, boxIntegral_add hck hcT, Finset.sum_insert hk,
      ih (fun m hm ↦ hF m (mem_insert_of_mem hm))]

lemma boundaryIntegral_nonneg {B : Box3} {g : ℝ → ℝ → ℝ → ℝ}
    (h0 : ∀ x y z, B.mem x y z → 0 ≤ g x y z) :
    0 ≤ boundaryIntegral B g := by
  unfold boundaryIntegral
  have h1 : 0 ≤ ∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃, (g B.b₁ y z + g B.a₁ y z) :=
    intervalIntegral.integral_nonneg B.h₂ fun y hy ↦
      intervalIntegral.integral_nonneg B.h₃ fun z hz ↦
        add_nonneg (h0 B.b₁ y z ⟨right_mem_Icc.2 B.h₁, hy, hz⟩)
          (h0 B.a₁ y z ⟨left_mem_Icc.2 B.h₁, hy, hz⟩)
  have h2 : 0 ≤ ∫ x in B.a₁..B.b₁, ∫ z in B.a₃..B.b₃, (g x B.b₂ z + g x B.a₂ z) :=
    intervalIntegral.integral_nonneg B.h₁ fun x hx ↦
      intervalIntegral.integral_nonneg B.h₃ fun z hz ↦
        add_nonneg (h0 x B.b₂ z ⟨hx, right_mem_Icc.2 B.h₂, hz⟩)
          (h0 x B.a₂ z ⟨hx, left_mem_Icc.2 B.h₂, hz⟩)
  have h3 : 0 ≤ ∫ x in B.a₁..B.b₁, ∫ y in B.a₂..B.b₂, (g x y B.b₃ + g x y B.a₃) :=
    intervalIntegral.integral_nonneg B.h₁ fun x hx ↦
      intervalIntegral.integral_nonneg B.h₂ fun y hy ↦
        add_nonneg (h0 x y B.b₃ ⟨hx, hy, right_mem_Icc.2 B.h₃⟩)
          (h0 x y B.a₃ ⟨hx, hy, left_mem_Icc.2 B.h₃⟩)
  linarith

/-! #### Ostrogradsky's prism-slicing divergence theorem (pp. 130–131, Eq. (1)) -/

/-- **Ostrogradsky (1831), p. 130** (`∫ (dr/dz) ω = ∫ R cos ν s`): integrating `∂r/∂z` along
prisms parallel to the `z`-axis reduces the triple integral to the outward flux across the
top and bottom faces `z = b₃` and `z = a₃`. -/
theorem integral_partialZ_eq_fluxZ (B : Box3) (r : ℝ → ℝ → ℝ → ℝ) (hr : IsC1OnBox B r) :
    boxIntegral B (partialZ r) = fluxZ B r := by
  unfold boxIntegral fluxZ
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le B.h₁] at hx
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le B.h₂] at hy
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ (hr.diffZ x y z ⟨hx, hy, (uIcc_of_le B.h₃) ▸ hz⟩).hasDerivAt)
    ((hr.contZ.cont_z hx hy).intervalIntegrable_of_Icc B.h₃)

/-- **Ostrogradsky (1831), p. 131** (`∫ (dq/dy) ω = ∫ Q cos μ s`): integrating `∂q/∂y` along
prisms parallel to the `y`-axis reduces the triple integral to the outward flux across the
faces `y = b₂` and `y = a₂`. -/
theorem integral_partialY_eq_fluxY (B : Box3) (q : ℝ → ℝ → ℝ → ℝ) (hq : IsC1OnBox B q) :
    boxIntegral B (partialY q) = fluxY B q := by
  unfold boxIntegral fluxY
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le B.h₁] at hx
  have hswap : (∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃, partialY q x y z) =
      ∫ z in B.a₃..B.b₃, ∫ y in B.a₂..B.b₂, partialY q x y z := by
    simp_rw [intervalIntegral.integral_of_le B.h₂, intervalIntegral.integral_of_le B.h₃]
    have hiyz : Integrable (fun p : ℝ × ℝ ↦ partialY q x p.1 p.2)
        ((volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃))) := by
      rw [Measure.prod_restrict]
      exact ((hq.contY.cont_yz hx).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hiyz
  rw [hswap]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le B.h₃] at hz
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ (hq.diffY x y z ⟨hx, (uIcc_of_le B.h₂) ▸ hy, hz⟩).hasDerivAt)
    ((hq.contY.cont_y hx hz).intervalIntegrable_of_Icc B.h₂)

/-- **Ostrogradsky (1831), p. 131** (`∫ (dp/dx) ω = ∫ P cos λ s`): integrating `∂p/∂x` along
prisms parallel to the `x`-axis reduces the triple integral to the outward flux across the
faces `x = b₁` and `x = a₁`. -/
theorem integral_partialX_eq_fluxX (B : Box3) (p : ℝ → ℝ → ℝ → ℝ) (hp : IsC1OnBox B p) :
    boxIntegral B (partialX p) = fluxX B p := by
  let μ₁ := volume.restrict (Ioc B.a₁ B.b₁)
  let μ₂₃ := (volume.restrict (Ioc B.a₂ B.b₂)).prod (volume.restrict (Ioc B.a₃ B.b₃))
  have hint : Integrable (Function.uncurry fun x (q : ℝ × ℝ) ↦ partialX p x q.1 q.2)
      (μ₁.prod μ₂₃) := hp.contX.integrableOn_Ioc_prod
  have hswap1 : (∫ x, (∫ q : ℝ × ℝ, partialX p x q.1 q.2 ∂μ₂₃) ∂μ₁) =
      ∫ q : ℝ × ℝ, (∫ x, partialX p x q.1 q.2 ∂μ₁) ∂μ₂₃ :=
    MeasureTheory.integral_integral_swap hint
  have houter : (∫ x, (∫ q : ℝ × ℝ, partialX p x q.1 q.2 ∂μ₂₃) ∂μ₁) =
      boxIntegral B (partialX p) := by
    simp_rw [boxIntegral, intervalIntegral.integral_of_le B.h₁,
      intervalIntegral.integral_of_le B.h₂, intervalIntegral.integral_of_le B.h₃]
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx ↦ ?_
    have hiyz : Integrable (fun q : ℝ × ℝ ↦ partialX p x q.1 q.2) μ₂₃ := by
      dsimp only [μ₂₃]
      rw [Measure.prod_restrict]
      exact ((hp.contX.cont_yz (Ioc_subset_Icc_self hx)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_prod _ hiyz
  have hftc : ∀ q : ℝ × ℝ, q ∈ Ioc B.a₂ B.b₂ ×ˢ Ioc B.a₃ B.b₃ →
      (∫ x, partialX p x q.1 q.2 ∂μ₁) = p B.b₁ q.1 q.2 - p B.a₁ q.1 q.2 := by
    intro q hq
    dsimp only [μ₁]
    rw [← intervalIntegral.integral_of_le B.h₁]
    have hy : q.1 ∈ Icc B.a₂ B.b₂ := Ioc_subset_Icc_self hq.1
    have hz : q.2 ∈ Icc B.a₃ B.b₃ := Ioc_subset_Icc_self hq.2
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ (hp.diffX x q.1 q.2 ⟨(uIcc_of_le B.h₁) ▸ hx, hy, hz⟩).hasDerivAt)
      ((hp.contX.cont_x hy hz).intervalIntegrable_of_Icc B.h₁)
  have hflux_int : Integrable (fun q : ℝ × ℝ ↦ p B.b₁ q.1 q.2 - p B.a₁ q.1 q.2) μ₂₃ := by
    dsimp only [μ₂₃]
    rw [Measure.prod_restrict]
    have hc : ContinuousOn (fun q : ℝ × ℝ ↦ p B.b₁ q.1 q.2 - p B.a₁ q.1 q.2)
        (Icc B.a₂ B.b₂ ×ˢ Icc B.a₃ B.b₃) :=
      (hp.cont.cont_yz (right_mem_Icc.2 B.h₁)).sub (hp.cont.cont_yz (left_mem_Icc.2 B.h₁))
    exact (hc.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [← houter, hswap1]
  have hcongr : (∫ q : ℝ × ℝ, (∫ x, partialX p x q.1 q.2 ∂μ₁) ∂μ₂₃) =
      ∫ q : ℝ × ℝ, (p B.b₁ q.1 q.2 - p B.a₁ q.1 q.2) ∂μ₂₃ := by
    dsimp only [μ₂₃]
    rw [Measure.prod_restrict]
    exact setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioc) hftc
  rw [hcongr, MeasureTheory.integral_prod _ hflux_int]
  simp_rw [fluxX, intervalIntegral.integral_of_le B.h₂, intervalIntegral.integral_of_le B.h₃]

/-- **Ostrogradsky's Divergence Theorem (Eq. (1), p. 131)** on a 3D box:
`∭_B (∂p/∂x + ∂q/∂y + ∂r/∂z) dx dy dz = ∬_{∂B} (p cos λ + q cos μ + r cos ν) ds`. -/
theorem ostrogradsky_divergence_box (B : Box3) (p q r : ℝ → ℝ → ℝ → ℝ)
    (hp : IsC1OnBox B p) (hq : IsC1OnBox B q) (hr : IsC1OnBox B r) :
    boxIntegral B (fun x y z ↦ partialX p x y z + partialY q x y z + partialZ r x y z) =
      boundaryFlux B p q r := by
  rw [boxIntegral_add (hp.contX.add hq.contY) hr.contZ,
    boxIntegral_add hp.contX hq.contY,
    integral_partialX_eq_fluxX B p hp,
    integral_partialY_eq_fluxY B q hq,
    integral_partialZ_eq_fluxZ B r hr,
    boundaryFlux]

/-- **General `n`-dimensional Ostrogradsky Divergence Theorem** on a closed box `[a, b] ⊆ ℝⁿ⁺¹`,
via Mathlib's `MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable'`
(Yury Kudryashov). -/
theorem ostrogradsky_divergence_rn {n : ℕ} (a b : Fin (n + 1) → ℝ) (hle : a ≤ b)
    (f : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ)
    (f' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ)
    (hc : ∀ i, ContinuousOn (f i) (Icc a b))
    (hd : ∀ x ∈ Set.pi univ (fun i ↦ Ioo (a i) (b i)), ∀ i, HasFDerivAt (f i) (f' i x) x)
    (hi : IntegrableOn (fun x ↦ ∑ i, f' i x (Pi.single i 1)) (Icc a b)) :
    (∫ x in Icc a b, ∑ i, f' i x (Pi.single i 1)) =
      ∑ i : Fin (n + 1),
        ((∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (b i) x)) -
          ∫ x in Icc (a ∘ i.succAbove) (b ∘ i.succAbove), f i (i.insertNth (a i) x)) :=
  MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle f f' ∅ countable_empty hc
    (fun x hx ↦ hd x hx.1) hi

/-! ### Section 2: Symbolic Operator Ideal Factorization (Eqs. (3), (8)) & Green's Identities -/

/-- The substitution homomorphism `ℝ[α, β, γ, α', β', γ'] → ℝ[α, β, γ]` imposing
`α' = -α`, `β' = -β`, `γ' = -γ` (equivalently `α + α' = β + β' = γ + γ' = 0`). -/
noncomputable def symbolNegEval : MvPolynomial (Fin 6) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2,
    -MvPolynomial.X 0, -MvPolynomial.X 1, -MvPolynomial.X 2]

/-- **Ostrogradsky (1831), Eq. (3) (p. 132)**: any polynomial `f(α, β, γ, α', β', γ')` that
vanishes when `α + α' = 0`, `β + β' = 0`, `γ + γ' = 0` admits a polynomial decomposition
`f = (α + α') f₁ + (β + β') f₂ + (γ + γ') f₃`. -/
theorem ostrogradsky_symbol_factorization (P : MvPolynomial (Fin 6) ℝ)
    (hP : symbolNegEval P = 0) :
    ∃ f₁ f₂ f₃ : MvPolynomial (Fin 6) ℝ,
      P = (MvPolynomial.X 0 + MvPolynomial.X 3) * f₁ +
          (MvPolynomial.X 1 + MvPolynomial.X 4) * f₂ +
          (MvPolynomial.X 2 + MvPolynomial.X 5) * f₃ := by
  let g₁ : MvPolynomial (Fin 6) ℝ := MvPolynomial.X 0 + MvPolynomial.X 3
  let g₂ : MvPolynomial (Fin 6) ℝ := MvPolynomial.X 1 + MvPolynomial.X 4
  let g₃ : MvPolynomial (Fin 6) ℝ := MvPolynomial.X 2 + MvPolynomial.X 5
  let I : Ideal (MvPolynomial (Fin 6) ℝ) := Ideal.span {g₁, g₂, g₃}
  let emb : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 6) ℝ :=
    MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]
  have hmod : ∀ Q : MvPolynomial (Fin 6) ℝ,
      Ideal.Quotient.mk I Q = Ideal.Quotient.mk I (emb (symbolNegEval Q)) := by
    intro Q
    induction Q using MvPolynomial.induction_on with
    | C r => simp [symbolNegEval, emb]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp =>
      simp only [map_mul, hp]
      congr 1
      rw [Ideal.Quotient.eq]
      fin_cases i <;> dsimp only
      · simp [symbolNegEval, emb]
      · simp [symbolNegEval, emb]
      · simp [symbolNegEval, emb]
      · have h3 : MvPolynomial.X (3 : Fin 6) - emb (symbolNegEval (MvPolynomial.X 3)) = g₁ := by
          simp [symbolNegEval, emb, g₁, add_comm]
        change MvPolynomial.X (3 : Fin 6) - emb (symbolNegEval (MvPolynomial.X 3)) ∈ I
        rw [h3]; exact Ideal.subset_span (by simp)
      · have h4 : MvPolynomial.X (4 : Fin 6) - emb (symbolNegEval (MvPolynomial.X 4)) = g₂ := by
          simp [symbolNegEval, emb, g₂, add_comm]
        change MvPolynomial.X (4 : Fin 6) - emb (symbolNegEval (MvPolynomial.X 4)) ∈ I
        rw [h4]; exact Ideal.subset_span (by simp)
      · have h5 : MvPolynomial.X (5 : Fin 6) - emb (symbolNegEval (MvPolynomial.X 5)) = g₃ := by
          simp [symbolNegEval, emb, g₃, add_comm]
        change MvPolynomial.X (5 : Fin 6) - emb (symbolNegEval (MvPolynomial.X 5)) ∈ I
        rw [h5]; exact Ideal.subset_span (by simp)
  have hmem : P ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, hmod P, hP, map_zero, map_zero]
  rw [Ideal.mem_span_insert] at hmem
  obtain ⟨f₁, q, hq, rfl⟩ := hmem
  rw [Ideal.mem_span_insert] at hq
  obtain ⟨f₂, r, hr, rfl⟩ := hq
  rw [Ideal.mem_span_singleton] at hr
  obtain ⟨f₃, rfl⟩ := hr
  refine ⟨f₁, f₂, f₃, ?_⟩
  simp only [g₁, g₂, g₃]
  ring

/-- **Ostrogradsky (1831), Eq. (8) (p. 133)**: for any polynomial differential operator symbol
`f(α, β, γ)`, the difference between `f` and its formal adjoint symbol `f(-α', -β', -γ')`
factors as `(α + α') f₁ + (β + β') f₂ + (γ + γ') f₃`. -/
theorem ostrogradsky_adjoint_factorization (f : MvPolynomial (Fin 3) ℝ) :
    ∃ f₁ f₂ f₃ : MvPolynomial (Fin 6) ℝ,
      MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2] f -
        MvPolynomial.aeval ![-MvPolynomial.X 3, -MvPolynomial.X 4, -MvPolynomial.X 5] f =
      (MvPolynomial.X 0 + MvPolynomial.X 3) * f₁ +
      (MvPolynomial.X 1 + MvPolynomial.X 4) * f₂ +
      (MvPolynomial.X 2 + MvPolynomial.X 5) * f₃ := by
  apply ostrogradsky_symbol_factorization
  rw [map_sub, sub_eq_zero]
  induction f using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp]
    congr 1
    fin_cases i <;> simp [symbolNegEval]

/-! #### Product rule for `IsC1OnBox` and Green's first and second identities -/

lemma IsC1OnBox.mul {B : Box3} {f g : ℝ → ℝ → ℝ → ℝ}
    (hf : IsC1OnBox B f) (hg : IsC1OnBox B g) :
    IsC1OnBox B (fun x y z ↦ f x y z * g x y z) where
  cont := hf.cont.mul hg.cont
  contX := by
    have heq : EqOn
        (fun p : ℝ × ℝ × ℝ ↦ partialX (fun x y z ↦ f x y z * g x y z) p.1 p.2.1 p.2.2)
        (fun p : ℝ × ℝ × ℝ ↦
          partialX f p.1 p.2.1 p.2.2 * g p.1 p.2.1 p.2.2 +
            f p.1 p.2.1 p.2.2 * partialX g p.1 p.2.1 p.2.2) B.toSet := fun p hp ↦
      ((hf.diffX p.1 p.2.1 p.2.2 hp).hasDerivAt.mul
        (hg.diffX p.1 p.2.1 p.2.2 hp).hasDerivAt).deriv
    exact ((hf.contX.mul hg.cont).add (hf.cont.mul hg.contX)).congr heq
  contY := by
    have heq : EqOn
        (fun p : ℝ × ℝ × ℝ ↦ partialY (fun x y z ↦ f x y z * g x y z) p.1 p.2.1 p.2.2)
        (fun p : ℝ × ℝ × ℝ ↦
          partialY f p.1 p.2.1 p.2.2 * g p.1 p.2.1 p.2.2 +
            f p.1 p.2.1 p.2.2 * partialY g p.1 p.2.1 p.2.2) B.toSet := fun p hp ↦
      ((hf.diffY p.1 p.2.1 p.2.2 hp).hasDerivAt.mul
        (hg.diffY p.1 p.2.1 p.2.2 hp).hasDerivAt).deriv
    exact ((hf.contY.mul hg.cont).add (hf.cont.mul hg.contY)).congr heq
  contZ := by
    have heq : EqOn
        (fun p : ℝ × ℝ × ℝ ↦ partialZ (fun x y z ↦ f x y z * g x y z) p.1 p.2.1 p.2.2)
        (fun p : ℝ × ℝ × ℝ ↦
          partialZ f p.1 p.2.1 p.2.2 * g p.1 p.2.1 p.2.2 +
            f p.1 p.2.1 p.2.2 * partialZ g p.1 p.2.1 p.2.2) B.toSet := fun p hp ↦
      ((hf.diffZ p.1 p.2.1 p.2.2 hp).hasDerivAt.mul
        (hg.diffZ p.1 p.2.1 p.2.2 hp).hasDerivAt).deriv
    exact ((hf.contZ.mul hg.cont).add (hf.cont.mul hg.contZ)).congr heq
  diffX x y z h := (hf.diffX x y z h).mul (hg.diffX x y z h)
  diffY x y z h := (hf.diffY x y z h).mul (hg.diffY x y z h)
  diffZ x y z h := (hf.diffZ x y z h).mul (hg.diffZ x y z h)

lemma IsC2OnBox.cont_laplacian {B : Box3} {u : ℝ → ℝ → ℝ → ℝ} (hu : IsC2OnBox B u) :
    ContinuousOnBox B (laplacian u) :=
  (hu.c1X.contX.add hu.c1Y.contY).add hu.c1Z.contZ

lemma IsC2OnBox.cont_gradSq {B : Box3} {u : ℝ → ℝ → ℝ → ℝ} (hu : IsC2OnBox B u) :
    ContinuousOnBox B (gradSq u) :=
  (hu.c1.contX.sq.add hu.c1.contY.sq).add hu.c1.contZ.sq

/-- **Green's First Identity** on a 3D box, derived directly from Ostrogradsky's divergence
theorem `ostrogradsky_divergence_box` applied to `(u ∂v/∂x, u ∂v/∂y, u ∂v/∂z)`:
`∭_B u Δv dω + ∭_B (∇u · ∇v) dω = ∬_{∂B} u (∂v/∂n) ds`. -/
theorem green_first_identity (B : Box3) (u v : ℝ → ℝ → ℝ → ℝ)
    (hu : IsC2OnBox B u) (hv : IsC2OnBox B v) :
    boxIntegral B (fun x y z ↦ u x y z * laplacian v x y z) +
      boxIntegral B (fun x y z ↦
        partialX u x y z * partialX v x y z +
        partialY u x y z * partialY v x y z +
        partialZ u x y z * partialZ v x y z) =
      normalDerivFlux B u v := by
  have hdiv := ostrogradsky_divergence_box B
    (fun x y z ↦ u x y z * partialX v x y z)
    (fun x y z ↦ u x y z * partialY v x y z)
    (fun x y z ↦ u x y z * partialZ v x y z)
    (hu.c1.mul hv.c1X) (hu.c1.mul hv.c1Y) (hu.c1.mul hv.c1Z)
  have hcont_lhs : ContinuousOnBox B (fun x y z ↦
      u x y z * laplacian v x y z +
        (partialX u x y z * partialX v x y z +
         partialY u x y z * partialY v x y z +
         partialZ u x y z * partialZ v x y z)) :=
    (hu.c1.cont.mul hv.cont_laplacian).add
      (((hu.c1.contX.mul hv.c1.contX).add (hu.c1.contY.mul hv.c1.contY)).add
        (hu.c1.contZ.mul hv.c1.contZ))
  have hcont_div : ContinuousOnBox B (fun x y z ↦
      partialX (fun x y z ↦ u x y z * partialX v x y z) x y z +
      partialY (fun x y z ↦ u x y z * partialY v x y z) x y z +
      partialZ (fun x y z ↦ u x y z * partialZ v x y z) x y z) :=
    ((hu.c1.mul hv.c1X).contX.add (hu.c1.mul hv.c1Y).contY).add (hu.c1.mul hv.c1Z).contZ
  rw [← boxIntegral_add (hu.c1.cont.mul hv.cont_laplacian)
    (((hu.c1.contX.mul hv.c1.contX).add (hu.c1.contY.mul hv.c1.contY)).add
      (hu.c1.contZ.mul hv.c1.contZ))]
  rw [boxIntegral_congr hcont_lhs hcont_div]
  · exact hdiv
  · intro x y z hmem
    have hx : partialX (fun x y z ↦ u x y z * partialX v x y z) x y z =
        partialX u x y z * partialX v x y z + u x y z * partialX (partialX v) x y z :=
      ((hu.c1.diffX x y z hmem).hasDerivAt.mul (hv.c1X.diffX x y z hmem).hasDerivAt).deriv
    have hy : partialY (fun x y z ↦ u x y z * partialY v x y z) x y z =
        partialY u x y z * partialY v x y z + u x y z * partialY (partialY v) x y z :=
      ((hu.c1.diffY x y z hmem).hasDerivAt.mul (hv.c1Y.diffY x y z hmem).hasDerivAt).deriv
    have hz : partialZ (fun x y z ↦ u x y z * partialZ v x y z) x y z =
        partialZ u x y z * partialZ v x y z + u x y z * partialZ (partialZ v) x y z :=
      ((hu.c1.diffZ x y z hmem).hasDerivAt.mul (hv.c1Z.diffZ x y z hmem).hasDerivAt).deriv
    rw [hx, hy, hz, laplacian]
    ring

/-- **Green's First Identity (diagonal / energy form)**:
`∭_B u (−Δu) dω = ∭_B |∇u|² dω − ∬_{∂B} u (∂u/∂n) ds`. -/
theorem green_first_identity_self (B : Box3) (u : ℝ → ℝ → ℝ → ℝ) (hu : IsC2OnBox B u) :
    boxIntegral B (fun x y z ↦ u x y z * (-laplacian u x y z)) =
      boxIntegral B (gradSq u) - normalDerivFlux B u u := by
  have h1 := green_first_identity B u u hu hu
  have hgrad : boxIntegral B (fun x y z ↦
      partialX u x y z * partialX u x y z +
      partialY u x y z * partialY u x y z +
      partialZ u x y z * partialZ u x y z) = boxIntegral B (gradSq u) := by
    apply boxIntegral_congr
    · exact ((hu.c1.contX.mul hu.c1.contX).add (hu.c1.contY.mul hu.c1.contY)).add
        (hu.c1.contZ.mul hu.c1.contZ)
    · exact hu.cont_gradSq
    · intro x y z _; simp only [gradSq, sq]
  have hneg : boxIntegral B (fun x y z ↦ u x y z * (-laplacian u x y z)) =
      -boxIntegral B (fun x y z ↦ u x y z * laplacian u x y z) := by
    have hmul := boxIntegral_const_mul (-1 : ℝ) (hu.c1.cont.mul hu.cont_laplacian)
    rw [neg_one_mul] at hmul
    rw [← hmul]
    apply boxIntegral_congr
    · exact hu.c1.cont.mul hu.cont_laplacian.neg
    · exact (hu.c1.cont.mul hu.cont_laplacian).const_mul (-1)
    · intro x y z _; ring
  rw [hneg, ← hgrad]
  linarith

/-- **Green's Second Identity (Ostrogradsky 1831, pp. 133, 135)** on a 3D box:
`∭_B (u Δv − v Δu) dω = ∬_{∂B} (u ∂v/∂n − v ∂u/∂n) ds`. -/
theorem green_second_identity (B : Box3) (u v : ℝ → ℝ → ℝ → ℝ)
    (hu : IsC2OnBox B u) (hv : IsC2OnBox B v) :
    boxIntegral B (fun x y z ↦ u x y z * laplacian v x y z - v x y z * laplacian u x y z) =
      normalDerivFlux B u v - normalDerivFlux B v u := by
  have h1 := green_first_identity B u v hu hv
  have h2 := green_first_identity B v u hv hu
  have hsym : boxIntegral B (fun x y z ↦
      partialX u x y z * partialX v x y z +
      partialY u x y z * partialY v x y z +
      partialZ u x y z * partialZ v x y z) =
    boxIntegral B (fun x y z ↦
      partialX v x y z * partialX u x y z +
      partialY v x y z * partialY u x y z +
      partialZ v x y z * partialZ u x y z) := by
    apply boxIntegral_congr
    · exact ((hu.c1.contX.mul hv.c1.contX).add (hu.c1.contY.mul hv.c1.contY)).add
        (hu.c1.contZ.mul hv.c1.contZ)
    · exact ((hv.c1.contX.mul hu.c1.contX).add (hv.c1.contY.mul hu.c1.contY)).add
        (hv.c1.contZ.mul hu.c1.contZ)
    · intro x y z _; ring
  rw [boxIntegral_sub (hu.c1.cont.mul hv.cont_laplacian) (hv.c1.cont.mul hu.cont_laplacian)]
  linarith

/-! ### Section 3: Robin Eigenvalue Problem on a 3D Box (pp. 133–136, 138; Eqs. (10), (15)–(18)) -/

/-- The Robin (radiation) boundary condition `∂u/∂n + h u = 0` on all six faces of the box `B`
(Ostrogradsky 1831, Eqs. (12), (16), (18)). -/
structure SatisfiesRobinBC (B : Box3) (h : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop where
  faceX_hi : ∀ y ∈ Icc B.a₂ B.b₂, ∀ z ∈ Icc B.a₃ B.b₃,
    partialX u B.b₁ y z + h * u B.b₁ y z = 0
  faceX_lo : ∀ y ∈ Icc B.a₂ B.b₂, ∀ z ∈ Icc B.a₃ B.b₃,
    -partialX u B.a₁ y z + h * u B.a₁ y z = 0
  faceY_hi : ∀ x ∈ Icc B.a₁ B.b₁, ∀ z ∈ Icc B.a₃ B.b₃,
    partialY u x B.b₂ z + h * u x B.b₂ z = 0
  faceY_lo : ∀ x ∈ Icc B.a₁ B.b₁, ∀ z ∈ Icc B.a₃ B.b₃,
    -partialY u x B.a₂ z + h * u x B.a₂ z = 0
  faceZ_hi : ∀ x ∈ Icc B.a₁ B.b₁, ∀ y ∈ Icc B.a₂ B.b₂,
    partialZ u x y B.b₃ + h * u x y B.b₃ = 0
  faceZ_lo : ∀ x ∈ Icc B.a₁ B.b₁, ∀ y ∈ Icc B.a₂ B.b₂,
    -partialZ u x y B.a₃ + h * u x y B.a₃ = 0

/-- An eigenfunction of the Helmholtz–Robin problem on `B` (Eqs. (15)–(16)):
`Δu + lam * u = 0` in `B` and `∂u/∂n + h u = 0` on `∂B`. -/
structure IsHelmholtzEigenfunction (B : Box3) (h lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ) : Prop where
  c2 : IsC2OnBox B u
  pde : ∀ x y z, B.mem x y z → laplacian u x y z + lam * u x y z = 0
  bc : SatisfiesRobinBC B h u

/-- Under the Robin boundary condition `∂u/∂n + h u = 0`, the boundary flux
`∬_{∂B} g (∂u/∂n) ds` equals `-h ∬_{∂B} g u ds`. -/
theorem robin_normalDerivFlux_eq (B : Box3) (h : ℝ) (g u : ℝ → ℝ → ℝ → ℝ)
    (hbc : SatisfiesRobinBC B h u) :
    normalDerivFlux B g u = -h * boundaryIntegral B (fun x y z ↦ g x y z * u x y z) := by
  unfold normalDerivFlux boundaryFlux fluxX fluxY fluxZ boundaryIntegral
  have hx : (∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃,
      (g B.b₁ y z * partialX u B.b₁ y z - g B.a₁ y z * partialX u B.a₁ y z)) =
      -h * ∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃,
        (g B.b₁ y z * u B.b₁ y z + g B.a₁ y z * u B.a₁ y z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le B.h₂] at hy
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le B.h₃] at hz
    have h1 : partialX u B.b₁ y z = -h * u B.b₁ y z := by linarith [hbc.faceX_hi y hy z hz]
    have h2 : partialX u B.a₁ y z = h * u B.a₁ y z := by linarith [hbc.faceX_lo y hy z hz]
    rw [h1, h2]; ring
  have hy : (∫ x in B.a₁..B.b₁, ∫ z in B.a₃..B.b₃,
      (g x B.b₂ z * partialY u x B.b₂ z - g x B.a₂ z * partialY u x B.a₂ z)) =
      -h * ∫ x in B.a₁..B.b₁, ∫ z in B.a₃..B.b₃,
        (g x B.b₂ z * u x B.b₂ z + g x B.a₂ z * u x B.a₂ z) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le B.h₁] at hx
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le B.h₃] at hz
    have h1 : partialY u x B.b₂ z = -h * u x B.b₂ z := by linarith [hbc.faceY_hi x hx z hz]
    have h2 : partialY u x B.a₂ z = h * u x B.a₂ z := by linarith [hbc.faceY_lo x hx z hz]
    rw [h1, h2]; ring
  have hz : (∫ x in B.a₁..B.b₁, ∫ y in B.a₂..B.b₂,
      (g x y B.b₃ * partialZ u x y B.b₃ - g x y B.a₃ * partialZ u x y B.a₃)) =
      -h * ∫ x in B.a₁..B.b₁, ∫ y in B.a₂..B.b₂,
        (g x y B.b₃ * u x y B.b₃ + g x y B.a₃ * u x y B.a₃) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le B.h₁] at hx
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le B.h₂] at hy
    have h1 : partialZ u x y B.b₃ = -h * u x y B.b₃ := by linarith [hbc.faceZ_hi x hx y hy]
    have h2 : partialZ u x y B.a₃ = h * u x y B.a₃ := by linarith [hbc.faceZ_lo x hx y hy]
    rw [h1, h2]; ring
  rw [hx, hy, hz]; ring

/-- **Ostrogradsky's Orthogonality Theorem (Eqs. (10), (15)–(18), pp. 133–136)**:
two Robin eigenfunctions corresponding to distinct eigenvalues `lam ≠ lam'` are `L²`-orthogonal:
`∭_B u(x, y, z) u'(x, y, z) dω = 0`. -/
theorem robin_eigenfunction_orthogonal (B : Box3) (h lam lam' : ℝ)
    (u u' : ℝ → ℝ → ℝ → ℝ)
    (hu : IsHelmholtzEigenfunction B h lam u)
    (hu' : IsHelmholtzEigenfunction B h lam' u')
    (hne : lam ≠ lam') :
    boxIntegral B (fun x y z ↦ u x y z * u' x y z) = 0 := by
  have hg2 := green_second_identity B u u' hu.c2 hu'.c2
  have hbc1 := robin_normalDerivFlux_eq B h u u' hu'.bc
  have hbc2 := robin_normalDerivFlux_eq B h u' u hu.bc
  have hbdry_sym : boundaryIntegral B (fun x y z ↦ u x y z * u' x y z) =
      boundaryIntegral B (fun x y z ↦ u' x y z * u x y z) := by
    simp only [boundaryIntegral, mul_comm]
  have hrhs : normalDerivFlux B u u' - normalDerivFlux B u' u = 0 := by
    rw [hbc1, hbc2, hbdry_sym, sub_self]
  have hlhs : boxIntegral B
      (fun x y z ↦ u x y z * laplacian u' x y z - u' x y z * laplacian u x y z) =
      (lam - lam') * boxIntegral B (fun x y z ↦ u x y z * u' x y z) := by
    rw [← boxIntegral_const_mul (lam - lam') (hu.c2.c1.cont.mul hu'.c2.c1.cont)]
    refine boxIntegral_congr
      ((hu.c2.c1.cont.mul hu'.c2.cont_laplacian).sub (hu'.c2.c1.cont.mul hu.c2.cont_laplacian))
      ((hu.c2.c1.cont.mul hu'.c2.c1.cont).const_mul (lam - lam')) ?_
    intro x y z hmem
    have hp1 : laplacian u x y z = -lam * u x y z := by linarith [hu.pde x y z hmem]
    have hp2 : laplacian u' x y z = -lam' * u' x y z := by linarith [hu'.pde x y z hmem]
    rw [hp1, hp2]; ring
  have hprod : (lam - lam') * boxIntegral B (fun x y z ↦ u x y z * u' x y z) = 0 := by
    linarith
  exact (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hne)

/-- **Ostrogradsky (1831), p. 138 — Reality of Eigenvalues**:
if a complex function `u₁ + i u₂` satisfies the Helmholtz equation
`Δ(u₁ + i u₂) + (lam + i σ)(u₁ + i u₂) = 0` on `B` and the Robin boundary condition
with real `h` for both real and imaginary parts, and `∭_B (u₁² + u₂²) dω > 0`, then `σ = 0`. -/
theorem robin_eigenvalue_real (B : Box3) (h lam σ : ℝ) (u₁ u₂ : ℝ → ℝ → ℝ → ℝ)
    (hu₁ : IsC2OnBox B u₁) (hu₂ : IsC2OnBox B u₂)
    (hbc₁ : SatisfiesRobinBC B h u₁) (hbc₂ : SatisfiesRobinBC B h u₂)
    (hpde₁ : ∀ x y z, B.mem x y z →
      laplacian u₁ x y z + lam * u₁ x y z - σ * u₂ x y z = 0)
    (hpde₂ : ∀ x y z, B.mem x y z →
      laplacian u₂ x y z + σ * u₁ x y z + lam * u₂ x y z = 0)
    (hnorm : 0 < boxIntegral B (fun x y z ↦ (u₁ x y z) ^ 2 + (u₂ x y z) ^ 2)) :
    σ = 0 := by
  have hg2 := green_second_identity B u₁ u₂ hu₁ hu₂
  have hbdry_sym : boundaryIntegral B (fun x y z ↦ u₁ x y z * u₂ x y z) =
      boundaryIntegral B (fun x y z ↦ u₂ x y z * u₁ x y z) := by
    simp only [boundaryIntegral, mul_comm]
  have hrhs : normalDerivFlux B u₁ u₂ - normalDerivFlux B u₂ u₁ = 0 := by
    rw [robin_normalDerivFlux_eq B h u₁ u₂ hbc₂, robin_normalDerivFlux_eq B h u₂ u₁ hbc₁,
      hbdry_sym, sub_self]
  have hlhs : boxIntegral B
      (fun x y z ↦ u₁ x y z * laplacian u₂ x y z - u₂ x y z * laplacian u₁ x y z) =
      (-σ) * boxIntegral B (fun x y z ↦ (u₁ x y z) ^ 2 + (u₂ x y z) ^ 2) := by
    rw [← boxIntegral_const_mul (-σ) (hu₁.c1.cont.sq.add hu₂.c1.cont.sq)]
    refine boxIntegral_congr
      ((hu₁.c1.cont.mul hu₂.cont_laplacian).sub (hu₂.c1.cont.mul hu₁.cont_laplacian))
      ((hu₁.c1.cont.sq.add hu₂.c1.cont.sq).const_mul (-σ)) ?_
    intro x y z hmem
    have h1 : laplacian u₁ x y z = -lam * u₁ x y z + σ * u₂ x y z := by
      linarith [hpde₁ x y z hmem]
    have h2 : laplacian u₂ x y z = -σ * u₁ x y z - lam * u₂ x y z := by
      linarith [hpde₂ x y z hmem]
    rw [h1, h2]; ring
  have hprod : (-σ) * boxIntegral B (fun x y z ↦ (u₁ x y z) ^ 2 + (u₂ x y z) ^ 2) = 0 := by
    linarith
  have hneg : -σ = 0 := (mul_eq_zero.1 hprod).resolve_right hnorm.ne'
  linarith

/-- **Rayleigh–Robin Energy Identity**: for any Robin eigenfunction `Δu + lam * u = 0`,
`lam * ∭_B u² dω = ∭_B |∇u|² dω + h ∬_{∂B} u² ds`. -/
theorem robin_eigenvalue_energy_eq (B : Box3) (h lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hu : IsHelmholtzEigenfunction B h lam u) :
    lam * boxIntegral B (fun x y z ↦ (u x y z) ^ 2) =
      boxIntegral B (gradSq u) + h * boundaryIntegral B (fun x y z ↦ (u x y z) ^ 2) := by
  have hg1 := green_first_identity_self B u hu.c2
  have hbc := robin_normalDerivFlux_eq B h u u hu.bc
  have hlhs : boxIntegral B (fun x y z ↦ u x y z * (-laplacian u x y z)) =
      lam * boxIntegral B (fun x y z ↦ (u x y z) ^ 2) := by
    rw [← boxIntegral_const_mul lam hu.c2.c1.cont.sq]
    refine boxIntegral_congr (hu.c2.c1.cont.mul hu.c2.cont_laplacian.neg)
      (hu.c2.c1.cont.sq.const_mul lam) ?_
    intro x y z hmem
    have hp : -laplacian u x y z = lam * u x y z := by linarith [hu.pde x y z hmem]
    rw [hp]; ring
  have hsq : boundaryIntegral B (fun x y z ↦ u x y z * u x y z) =
      boundaryIntegral B (fun x y z ↦ (u x y z) ^ 2) := by
    simp only [sq]
  rw [hlhs, hbc, hsq] at hg1
  linarith

/-- **Nonnegativity of Robin Eigenvalues (`ϑ² ≥ 0`)**: when `h ≥ 0`, every eigenvalue with a
nontrivial eigenfunction (`∭_B u² dω > 0`) satisfies `lam ≥ 0`. -/
theorem robin_eigenvalue_nonneg (B : Box3) (h lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hu : IsHelmholtzEigenfunction B h lam u) (hh : 0 ≤ h)
    (hnorm : 0 < boxIntegral B (fun x y z ↦ (u x y z) ^ 2)) :
    0 ≤ lam := by
  have he := robin_eigenvalue_energy_eq B h lam u hu
  have hgrad : 0 ≤ boxIntegral B (gradSq u) :=
    boxIntegral_nonneg hu.c2.cont_gradSq (fun x y z _ ↦ by unfold gradSq; positivity)
  have hbdry : 0 ≤ boundaryIntegral B (fun x y z ↦ (u x y z) ^ 2) :=
    boundaryIntegral_nonneg (fun x y z _ ↦ sq_nonneg _)
  have hmul : 0 ≤ lam * boxIntegral B (fun x y z ↦ (u x y z) ^ 2) := by
    nlinarith
  exact nonneg_of_mul_nonneg_left hmul hnorm

/-! Auxiliary vanishing lemma for continuous nonnegative functions on nondegenerate boxes. -/

lemma eq_zero_of_boxIntegral_eq_zero {B : Box3} (h₁ : B.a₁ < B.b₁) (h₂ : B.a₂ < B.b₂)
    (h₃ : B.a₃ < B.b₃) {f : ℝ → ℝ → ℝ → ℝ} (hf : ContinuousOnBox B f)
    (hnonneg : ∀ x y z, B.mem x y z → 0 ≤ f x y z)
    (hzero : boxIntegral B f = 0) :
    ∀ x y z, B.mem x y z → f x y z = 0 := by
  intro x₀ y₀ z₀ hmem₀
  by_contra hne
  have hpos : 0 < f x₀ y₀ z₀ := lt_of_le_of_ne (hnonneg x₀ y₀ z₀ hmem₀) (Ne.symm hne)
  have hcont_at : ContinuousWithinAt (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2)
      B.toSet (x₀, y₀, z₀) := hf (x₀, y₀, z₀) hmem₀
  have hev : ∀ᶠ p in 𝓝[B.toSet] (x₀, y₀, z₀), f x₀ y₀ z₀ / 2 < f p.1 p.2.1 p.2.2 :=
    hcont_at.eventually (Ioi_mem_nhds (half_lt_self hpos))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  let r := δ / 2
  have hr : 0 < r := half_pos hδ
  let c₁ := max B.a₁ (x₀ - r)
  let d₁ := min B.b₁ (x₀ + r)
  let c₂ := max B.a₂ (y₀ - r)
  let d₂ := min B.b₂ (y₀ + r)
  let c₃ := max B.a₃ (z₀ - r)
  let d₃ := min B.b₃ (z₀ + r)
  have hc₁d₁ : c₁ < d₁ := by
    simp only [c₁, d₁, max_lt_iff, lt_min_iff]
    exact ⟨⟨h₁, by linarith [hmem₀.1.2]⟩, ⟨by linarith [hmem₀.1.1], by linarith⟩⟩
  have hc₂d₂ : c₂ < d₂ := by
    simp only [c₂, d₂, max_lt_iff, lt_min_iff]
    exact ⟨⟨h₂, by linarith [hmem₀.2.1.2]⟩, ⟨by linarith [hmem₀.2.1.1], by linarith⟩⟩
  have hc₃d₃ : c₃ < d₃ := by
    simp only [c₃, d₃, max_lt_iff, lt_min_iff]
    exact ⟨⟨h₃, by linarith [hmem₀.2.2.2]⟩, ⟨by linarith [hmem₀.2.2.1], by linarith⟩⟩
  let S : Set (ℝ × ℝ × ℝ) := Icc c₁ d₁ ×ˢ (Icc c₂ d₂ ×ˢ Icc c₃ d₃)
  have hSsub : S ⊆ B.toSet := by
    rintro ⟨x, y, z⟩ ⟨hx, hy, hz⟩
    refine ⟨⟨le_trans (le_max_left _ _) hx.1, le_trans hx.2 (min_le_left _ _)⟩,
      ⟨le_trans (le_max_left _ _) hy.1, le_trans hy.2 (min_le_left _ _)⟩,
      ⟨le_trans (le_max_left _ _) hz.1, le_trans hz.2 (min_le_left _ _)⟩⟩
  have hSlower : ∀ p ∈ S, f x₀ y₀ z₀ / 2 ≤ f p.1 p.2.1 p.2.2 := by
    rintro ⟨x, y, z⟩ hp
    have hd : dist (x, y, z) (x₀, y₀, z₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [Real.dist_eq, abs_lt]; dsimp only
        have hx1 : x₀ - δ / 2 ≤ x := le_trans (le_max_right _ _) hp.1.1
        have hx2 : x ≤ x₀ + δ / 2 := le_trans hp.1.2 (min_le_right _ _)
        constructor <;> linarith
      · rw [Real.dist_eq, abs_lt]; dsimp only
        have hy1 : y₀ - δ / 2 ≤ y := le_trans (le_max_right _ _) hp.2.1.1
        have hy2 : y ≤ y₀ + δ / 2 := le_trans hp.2.1.2 (min_le_right _ _)
        constructor <;> linarith
      · rw [Real.dist_eq, abs_lt]; dsimp only
        have hz1 : z₀ - δ / 2 ≤ z := le_trans (le_max_right _ _) hp.2.2.1
        have hz2 : z ≤ z₀ + δ / 2 := le_trans hp.2.2.2 (min_le_right _ _)
        constructor <;> linarith
    exact (hball hd (hSsub hp)).le
  have hSmeas : MeasurableSet S :=
    measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc)
  have hBint : IntegrableOn (fun p : ℝ × ℝ × ℝ ↦ f p.1 p.2.1 p.2.2) B.toSet volume :=
    hf.integrableOn_compact B.isCompact_toSet
  have hvolS : 0 < (volume S).toReal := by
    have hvol : volume S =
        ENNReal.ofReal (d₁ - c₁) * (ENNReal.ofReal (d₂ - c₂) * ENNReal.ofReal (d₃ - c₃)) := by
      simp only [S, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    rw [hvol, ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (sub_nonneg.2 hc₁d₁.le),
      ENNReal.toReal_ofReal (sub_nonneg.2 hc₂d₂.le),
      ENNReal.toReal_ofReal (sub_nonneg.2 hc₃d₃.le)]
    exact mul_pos (sub_pos.2 hc₁d₁) (mul_pos (sub_pos.2 hc₂d₂) (sub_pos.2 hc₃d₃))
  have hle1 : (f x₀ y₀ z₀ / 2) * (volume S).toReal ≤ ∫ p in S, f p.1 p.2.1 p.2.2 := by
    have hconst : (∫ _ in S, (f x₀ y₀ z₀ / 2 : ℝ)) = (f x₀ y₀ z₀ / 2) * (volume S).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_comm, Measure.real]
    rw [← hconst]
    exact setIntegral_mono_on
      (integrableOn_const (by
        have hcomp : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
        exact hcomp.measure_lt_top.ne))
      (hBint.mono_set hSsub) hSmeas hSlower
  have hle2 : (∫ p in S, f p.1 p.2.1 p.2.2) ≤ ∫ p in B.toSet, f p.1 p.2.1 p.2.2 :=
    setIntegral_mono_set hBint
      ((ae_restrict_iff' (measurableSet_Icc.prod (measurableSet_Icc.prod measurableSet_Icc))).2
        (ae_of_all _ fun p hp ↦ hnonneg p.1 p.2.1 p.2.2 hp))
      (Eventually.of_forall hSsub)
  rw [boxIntegral_eq_setIntegral hf] at hzero
  have hstrict : 0 < (f x₀ y₀ z₀ / 2) * (volume S).toReal := mul_pos (half_pos hpos) hvolS
  linarith

/-- **Strict Positivity of Robin Eigenvalues (`ϑ² > 0`)**: when `h > 0` on a nondegenerate box `B`,
every eigenvalue of a nontrivial eigenfunction (`∭_B u² dω > 0`) is strictly positive. -/
theorem robin_eigenvalue_pos (B : Box3) (h₁ : B.a₁ < B.b₁) (h₂ : B.a₂ < B.b₂) (h₃ : B.a₃ < B.b₃)
    (h lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hu : IsHelmholtzEigenfunction B h lam u) (hh : 0 < h)
    (hnorm : 0 < boxIntegral B (fun x y z ↦ (u x y z) ^ 2)) :
    0 < lam := by
  have hnn := robin_eigenvalue_nonneg B h lam u hu hh.le hnorm
  refine lt_of_le_of_ne hnn (fun hlam0 ↦ ?_)
  have he := robin_eigenvalue_energy_eq B h lam u hu
  rw [← hlam0, zero_mul] at he
  have hgrad_nn : 0 ≤ boxIntegral B (gradSq u) :=
    boxIntegral_nonneg hu.c2.cont_gradSq (fun x y z _ ↦ by unfold gradSq; positivity)
  have hbdry_nn : 0 ≤ boundaryIntegral B (fun x y z ↦ (u x y z) ^ 2) :=
    boundaryIntegral_nonneg (fun x y z _ ↦ sq_nonneg _)
  have hgrad0 : boxIntegral B (gradSq u) = 0 := by nlinarith
  have hbdry0 : boundaryIntegral B (fun x y z ↦ (u x y z) ^ 2) = 0 := by nlinarith
  have hgrad_pt : ∀ x y z, B.mem x y z → gradSq u x y z = 0 :=
    eq_zero_of_boxIntegral_eq_zero h₁ h₂ h₃ hu.c2.cont_gradSq
      (fun x y z _ ↦ by unfold gradSq; positivity) hgrad0
  have hconst : ∀ x y z, B.mem x y z → u x y z = u B.b₁ B.a₂ B.a₃ := by
    intro x y z hmem
    have hx_eq : u x y z = u B.b₁ y z := by
      have hftc : (∫ _ in x..B.b₁, (0 : ℝ)) = u B.b₁ y z - u x y z := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x' ↦ u x' y z) (f' := fun _ ↦ (0 : ℝ)) (fun x' hx' ↦ ?_)
          intervalIntegrable_const
        rw [uIcc_of_le hmem.1.2] at hx'
        have hx'B : x' ∈ Icc B.a₁ B.b₁ := ⟨le_trans hmem.1.1 hx'.1, hx'.2⟩
        have hg0 := hgrad_pt x' y z ⟨hx'B, hmem.2.1, hmem.2.2⟩
        unfold gradSq at hg0
        have hsq : (partialX u x' y z) ^ 2 = 0 := by
          nlinarith [sq_nonneg (partialY u x' y z), sq_nonneg (partialZ u x' y z)]
        have hd0 : partialX u x' y z = 0 := sq_eq_zero_iff.1 hsq
        rw [← hd0]
        exact (hu.c2.c1.diffX x' y z ⟨hx'B, hmem.2.1, hmem.2.2⟩).hasDerivAt
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    have hy_eq : u B.b₁ y z = u B.b₁ B.a₂ z := by
      have hftc : (∫ _ in B.a₂..y, (0 : ℝ)) = u B.b₁ y z - u B.b₁ B.a₂ z := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun y' ↦ u B.b₁ y' z) (f' := fun _ ↦ (0 : ℝ)) (fun y' hy' ↦ ?_)
          intervalIntegrable_const
        rw [uIcc_of_le hmem.2.1.1] at hy'
        have hy'B : y' ∈ Icc B.a₂ B.b₂ := ⟨hy'.1, le_trans hy'.2 hmem.2.1.2⟩
        have hg0 := hgrad_pt B.b₁ y' z ⟨right_mem_Icc.2 B.h₁, hy'B, hmem.2.2⟩
        unfold gradSq at hg0
        have hsq : (partialY u B.b₁ y' z) ^ 2 = 0 := by
          nlinarith [sq_nonneg (partialX u B.b₁ y' z), sq_nonneg (partialZ u B.b₁ y' z)]
        have hd0 : partialY u B.b₁ y' z = 0 := sq_eq_zero_iff.1 hsq
        rw [← hd0]
        exact (hu.c2.c1.diffY B.b₁ y' z ⟨right_mem_Icc.2 B.h₁, hy'B, hmem.2.2⟩).hasDerivAt
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    have hz_eq : u B.b₁ B.a₂ z = u B.b₁ B.a₂ B.a₃ := by
      have hftc : (∫ _ in B.a₃..z, (0 : ℝ)) = u B.b₁ B.a₂ z - u B.b₁ B.a₂ B.a₃ := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun z' ↦ u B.b₁ B.a₂ z') (f' := fun _ ↦ (0 : ℝ)) (fun z' hz' ↦ ?_)
          intervalIntegrable_const
        rw [uIcc_of_le hmem.2.2.1] at hz'
        have hz'B : z' ∈ Icc B.a₃ B.b₃ := ⟨hz'.1, le_trans hz'.2 hmem.2.2.2⟩
        have hg0 := hgrad_pt B.b₁ B.a₂ z' ⟨right_mem_Icc.2 B.h₁, left_mem_Icc.2 B.h₂, hz'B⟩
        unfold gradSq at hg0
        have hsq : (partialZ u B.b₁ B.a₂ z') ^ 2 = 0 := by
          nlinarith [sq_nonneg (partialX u B.b₁ B.a₂ z'), sq_nonneg (partialY u B.b₁ B.a₂ z')]
        have hd0 : partialZ u B.b₁ B.a₂ z' = 0 := sq_eq_zero_iff.1 hsq
        rw [← hd0]
        exact (hu.c2.c1.diffZ B.b₁ B.a₂ z'
          ⟨right_mem_Icc.2 B.h₁, left_mem_Icc.2 B.h₂, hz'B⟩).hasDerivAt
      rw [intervalIntegral.integral_zero] at hftc
      linarith
    linarith
  set c := u B.b₁ B.a₂ B.a₃
  have hface1 : (∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃,
      ((u B.b₁ y z) ^ 2 + (u B.a₁ y z) ^ 2)) =
      2 * c ^ 2 * (B.b₂ - B.a₂) * (B.b₃ - B.a₃) := by
    have hcongr : (∫ y in B.a₂..B.b₂, ∫ z in B.a₃..B.b₃,
        ((u B.b₁ y z) ^ 2 + (u B.a₁ y z) ^ 2)) =
        ∫ _ in B.a₂..B.b₂, ∫ _ in B.a₃..B.b₃, (2 * c ^ 2) := by
      refine intervalIntegral.integral_congr fun y hy ↦ ?_
      rw [uIcc_of_le B.h₂] at hy
      refine intervalIntegral.integral_congr fun z hz ↦ ?_
      rw [uIcc_of_le B.h₃] at hz
      rw [hconst B.b₁ y z ⟨right_mem_Icc.2 B.h₁, hy, hz⟩,
        hconst B.a₁ y z ⟨left_mem_Icc.2 B.h₁, hy, hz⟩]
      ring
    rw [hcongr]
    simp only [intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hface2_nn : 0 ≤ ∫ x in B.a₁..B.b₁, ∫ z in B.a₃..B.b₃,
      ((u x B.b₂ z) ^ 2 + (u x B.a₂ z) ^ 2) :=
    intervalIntegral.integral_nonneg B.h₁ fun _ _ ↦
      intervalIntegral.integral_nonneg B.h₃ fun _ _ ↦ by positivity
  have hface3_nn : 0 ≤ ∫ x in B.a₁..B.b₁, ∫ y in B.a₂..B.b₂,
      ((u x y B.b₃) ^ 2 + (u x y B.a₃) ^ 2) :=
    intervalIntegral.integral_nonneg B.h₁ fun _ _ ↦
      intervalIntegral.integral_nonneg B.h₂ fun _ _ ↦ by positivity
  have hc2 : c ^ 2 = 0 := by
    unfold boundaryIntegral at hbdry0
    rw [hface1] at hbdry0
    have harea : 0 < (B.b₂ - B.a₂) * (B.b₃ - B.a₃) := mul_pos (sub_pos.2 h₂) (sub_pos.2 h₃)
    nlinarith [sq_nonneg c]
  have hu0 : boxIntegral B (fun x y z ↦ (u x y z) ^ 2) = 0 := by
    have h0 : boxIntegral B (fun x y z ↦ (u x y z) ^ 2) = boxIntegral B (fun _ _ _ ↦ (0 : ℝ)) := by
      refine boxIntegral_congr hu.c2.c1.cont.sq continuousOn_const fun x y z hmem ↦ ?_
      rw [hconst x y z hmem, hc2]
    rw [h0]
    simp [boxIntegral]
  linarith

/-! ### Section 4: 3D Heat Equation — Separation of Variables, Coefficients, Decay & Uniqueness -/

/-- **Ostrogradsky (1831), Eqs. (11)–(16) (p. 134)**: a separated mode
`v(x, y, z, t) = exp(-a * lam * t) * u(x, y, z)` built from a Robin eigenfunction `u`
solves the 3D heat equation `∂v/∂t = a Δv` (setting `a = 1` gives Eq. (11)),
preserves the Robin boundary condition for all `t`, and equals `u` at `t = 0`. -/
theorem separated_mode_solves_heat (B : Box3) (a h lam : ℝ) (u : ℝ → ℝ → ℝ → ℝ)
    (hu : IsHelmholtzEigenfunction B h lam u) :
    (∀ x y z t, B.mem x y z →
      deriv (fun s ↦ Real.exp (-a * lam * s) * u x y z) t =
        a * laplacian (fun x' y' z' ↦ Real.exp (-a * lam * t) * u x' y' z') x y z) ∧
    (∀ t, SatisfiesRobinBC B h (fun x' y' z' ↦ Real.exp (-a * lam * t) * u x' y' z')) ∧
    (∀ x y z, Real.exp (-a * lam * 0) * u x y z = u x y z) := by
  have hpx : ∀ c : ℝ, partialX (fun x' y' z' ↦ c * u x' y' z') =
      fun x' y' z' ↦ c * partialX u x' y' z' := by
    intro c; ext x y z; unfold partialX; exact deriv_const_mul_field c
  have hpy : ∀ c : ℝ, partialY (fun x' y' z' ↦ c * u x' y' z') =
      fun x' y' z' ↦ c * partialY u x' y' z' := by
    intro c; ext x y z; unfold partialY; exact deriv_const_mul_field c
  have hpz : ∀ c : ℝ, partialZ (fun x' y' z' ↦ c * u x' y' z') =
      fun x' y' z' ↦ c * partialZ u x' y' z' := by
    intro c; ext x y z; unfold partialZ; exact deriv_const_mul_field c
  refine ⟨?_, ?_, ?_⟩
  · intro x y z t hmem
    have hdt : HasDerivAt (fun s ↦ Real.exp (-a * lam * s) * u x y z)
        ((-a * lam) * Real.exp (-a * lam * t) * u x y z) t := by
      have h1 : HasDerivAt (fun s ↦ -a * lam * s) (-a * lam) t := by
        simpa using (hasDerivAt_id t).const_mul (-a * lam)
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1.exp.mul_const (u x y z)
    rw [hdt.deriv]
    have hlap : laplacian (fun x' y' z' ↦ Real.exp (-a * lam * t) * u x' y' z') x y z =
        Real.exp (-a * lam * t) * laplacian u x y z := by
      unfold laplacian
      rw [hpx, hpy, hpz]
      simp only [partialX, partialY, partialZ, deriv_const_mul_field]
      ring
    rw [hlap]
    have hpde : laplacian u x y z = -lam * u x y z := by linarith [hu.pde x y z hmem]
    rw [hpde]; ring
  · intro t
    set c := Real.exp (-a * lam * t)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy z hz; rw [hpx]; linarith [mul_eq_zero_of_right c (hu.bc.faceX_hi y hy z hz)]
    · intro y hy z hz; rw [hpx]; linarith [mul_eq_zero_of_right c (hu.bc.faceX_lo y hy z hz)]
    · intro x hx z hz; rw [hpy]; linarith [mul_eq_zero_of_right c (hu.bc.faceY_hi x hx z hz)]
    · intro x hx z hz; rw [hpy]; linarith [mul_eq_zero_of_right c (hu.bc.faceY_lo x hx z hz)]
    · intro x hx y hy; rw [hpz]; linarith [mul_eq_zero_of_right c (hu.bc.faceZ_hi x hx y hy)]
    · intro x hx y hy; rw [hpz]; linarith [mul_eq_zero_of_right c (hu.bc.faceZ_lo x hx y hy)]
  · intro x y z; simp

/-- **Ostrogradsky's Fourier–Ostrogradsky Coefficient Formula (Eqs. (19)–(21), p. 136)**:
if `f = ∑_{k ∈ S} A_k u_k` on `B` where `{u_k}` are Robin eigenfunctions with pairwise distinct
eigenvalues `{lam_k}`, then orthogonality uniquely determines each coefficient as
`A_j = (∭_B f u_j dω) / (∭_B u_j² dω)`. -/
theorem fourier_ostrogradsky_coeff {ι : Type*} (B : Box3) (h : ℝ)
    (S : Finset ι) (lam A : ι → ℝ) (u : ι → ℝ → ℝ → ℝ → ℝ) (f : ℝ → ℝ → ℝ → ℝ)
    (hu : ∀ k ∈ S, IsHelmholtzEigenfunction B h (lam k) (u k))
    (hinj : Set.InjOn lam (S : Set ι))
    (hf : ∀ x y z, B.mem x y z → f x y z = ∑ k ∈ S, A k * u k x y z)
    (j : ι) (hj : j ∈ S)
    (hnorm : boxIntegral B (fun x y z ↦ (u j x y z) ^ 2) ≠ 0) :
    A j = boxIntegral B (fun x y z ↦ f x y z * u j x y z) /
      boxIntegral B (fun x y z ↦ (u j x y z) ^ 2) := by
  classical
  have hcont_f : ContinuousOnBox B f := by
    have hsum : ContinuousOnBox B (fun x y z ↦ ∑ k ∈ S, A k * u k x y z) :=
      continuousOn_finsetSum S fun k hk ↦ (hu k hk).c2.c1.cont.const_mul (A k)
    exact hsum.congr fun p hp ↦ hf p.1 p.2.1 p.2.2 hp
  have hnum : boxIntegral B (fun x y z ↦ f x y z * u j x y z) =
      A j * boxIntegral B (fun x y z ↦ (u j x y z) ^ 2) := by
    have h1 : boxIntegral B (fun x y z ↦ f x y z * u j x y z) =
        boxIntegral B (fun x y z ↦ ∑ k ∈ S, A k * u k x y z * u j x y z) := by
      refine boxIntegral_congr (hcont_f.mul (hu j hj).c2.c1.cont)
        (continuousOn_finsetSum S fun k hk ↦
          ((hu k hk).c2.c1.cont.const_mul (A k)).mul (hu j hj).c2.c1.cont)
        fun x y z hmem ↦ ?_
      rw [hf x y z hmem, Finset.sum_mul]
    rw [h1, boxIntegral_finsetSum S
      (fun k x y z ↦ A k * u k x y z * u j x y z)
      (fun k hk ↦ ((hu k hk).c2.c1.cont.const_mul (A k)).mul (hu j hj).c2.c1.cont)]
    have hterm : ∀ k ∈ S, boxIntegral B (fun x y z ↦ A k * u k x y z * u j x y z) =
        if k = j then A j * boxIntegral B (fun x y z ↦ (u j x y z) ^ 2) else 0 := by
      intro k hk
      have hcm : boxIntegral B (fun x y z ↦ A k * u k x y z * u j x y z) =
          A k * boxIntegral B (fun x y z ↦ u k x y z * u j x y z) := by
        rw [← boxIntegral_const_mul (A k) ((hu k hk).c2.c1.cont.mul (hu j hj).c2.c1.cont)]
        refine boxIntegral_congr
          (((hu k hk).c2.c1.cont.const_mul (A k)).mul (hu j hj).c2.c1.cont)
          (((hu k hk).c2.c1.cont.mul (hu j hj).c2.c1.cont).const_mul (A k))
          fun x y z _ ↦ by ring
      rw [hcm]
      split_ifs with hkj
      · subst hkj; simp only [sq]
      · have hne : lam k ≠ lam j := fun heq ↦ hkj (hinj hk hj heq)
        rw [robin_eigenfunction_orthogonal B h (lam k) (lam j) (u k) (u j)
          (hu k hk) (hu j hj) hne, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S j, ite_eq_left hj]
  rw [hnum, mul_div_cancel_right₀ _ hnorm]

/-- **Ostrogradsky (1831), Eq. (20) (p. 136)**: any finite eigenfunction superposition
`v(x, y, z, t) = ∑_{k ∈ S} A_k e^{-a λ_k t} u_k(x, y, z)` solves the 3D heat equation
`∂v/∂t = a Δv` at every interior point of `B` and satisfies the Robin boundary condition on `∂B`
for all `t`. -/
theorem superposition_solves_heat {ι : Type*} (B : Box3) (a h : ℝ)
    (S : Finset ι) (lam A : ι → ℝ) (u : ι → ℝ → ℝ → ℝ → ℝ)
    (hu : ∀ k ∈ S, IsHelmholtzEigenfunction B h (lam k) (u k)) :
    (∀ x y z t, B.memInterior x y z →
      deriv (fun s ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * s) * u k x y z) t =
        a * laplacian (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z')
          x y z) ∧
    (∀ t, SatisfiesRobinBC B h
      (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z')) := by
  have hdX : ∀ x y z t, B.mem x y z →
      partialX (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z') x y z =
        ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialX (u k) x y z := by
    intro x y z t hmem
    unfold partialX
    exact (HasDerivAt.fun_sum fun k hk ↦
      ((hu k hk).c2.c1.diffX x y z hmem).hasDerivAt.const_mul _).deriv
  have hdY : ∀ x y z t, B.mem x y z →
      partialY (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z') x y z =
        ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialY (u k) x y z := by
    intro x y z t hmem
    unfold partialY
    exact (HasDerivAt.fun_sum fun k hk ↦
      ((hu k hk).c2.c1.diffY x y z hmem).hasDerivAt.const_mul _).deriv
  have hdZ : ∀ x y z t, B.mem x y z →
      partialZ (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z') x y z =
        ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialZ (u k) x y z := by
    intro x y z t hmem
    unfold partialZ
    exact (HasDerivAt.fun_sum fun k hk ↦
      ((hu k hk).c2.c1.diffZ x y z hmem).hasDerivAt.const_mul _).deriv
  refine ⟨?_, ?_⟩
  · intro x y z t hint
    have hmem := hint.mem
    have hdt : deriv (fun s ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * s) * u k x y z) t =
        ∑ k ∈ S, A k * ((-a * lam k) * Real.exp (-a * lam k * t)) * u k x y z := by
      refine (HasDerivAt.fun_sum fun k _ ↦ ?_).deriv
      have h1 : HasDerivAt (fun s ↦ -a * lam k * s) (-a * lam k) t := by
        simpa using (hasDerivAt_id t).const_mul (-a * lam k)
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (h1.exp.const_mul (A k)).mul_const (u k x y z)
    have hxx : partialX (partialX
        (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z')) x y z =
        ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialX (partialX (u k)) x y z := by
      change deriv (fun x' ↦ partialX
          (fun x'' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x'' y' z') x' y z) x = _
      have hev : (fun x' ↦ partialX
          (fun x'' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x'' y' z') x' y z) =ᶠ[𝓝 x]
          (fun x' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialX (u k) x' y z) :=
        Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo B.a₁ B.b₁, Ioo_mem_nhds hint.1.1 hint.1.2,
          fun x' hx' ↦ hdX x' y z t ⟨Ioo_subset_Icc_self hx', hmem.2.1, hmem.2.2⟩⟩
      rw [hev.deriv_eq]
      exact (HasDerivAt.fun_sum fun k hk ↦
        ((hu k hk).c2.c1X.diffX x y z hmem).hasDerivAt.const_mul _).deriv
    have hyy : partialY (partialY
        (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z')) x y z =
        ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialY (partialY (u k)) x y z := by
      change deriv (fun y' ↦ partialY
          (fun x' y'' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y'' z') x y' z) y = _
      have hev : (fun y' ↦ partialY
          (fun x' y'' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y'' z') x y' z) =ᶠ[𝓝 y]
          (fun y' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialY (u k) x y' z) :=
        Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo B.a₂ B.b₂, Ioo_mem_nhds hint.2.1.1 hint.2.1.2,
          fun y' hy' ↦ hdY x y' z t ⟨hmem.1, Ioo_subset_Icc_self hy', hmem.2.2⟩⟩
      rw [hev.deriv_eq]
      exact (HasDerivAt.fun_sum fun k hk ↦
        ((hu k hk).c2.c1Y.diffY x y z hmem).hasDerivAt.const_mul _).deriv
    have hzz : partialZ (partialZ
        (fun x' y' z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z')) x y z =
        ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialZ (partialZ (u k)) x y z := by
      change deriv (fun z' ↦ partialZ
          (fun x' y' z'' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z'') x y z') z = _
      have hev : (fun z' ↦ partialZ
          (fun x' y' z'' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x' y' z'') x y z') =ᶠ[𝓝 z]
          (fun z' ↦ ∑ k ∈ S, A k * Real.exp (-a * lam k * t) * partialZ (u k) x y z') :=
        Filter.eventuallyEq_iff_exists_mem.2 ⟨Ioo B.a₃ B.b₃, Ioo_mem_nhds hint.2.2.1 hint.2.2.2,
          fun z' hz' ↦ hdZ x y z' t ⟨hmem.1, hmem.2.1, Ioo_subset_Icc_self hz'⟩⟩
      rw [hev.deriv_eq]
      exact (HasDerivAt.fun_sum fun k hk ↦
        ((hu k hk).c2.c1Z.diffZ x y z hmem).hasDerivAt.const_mul _).deriv
    rw [hdt, laplacian, hxx, hyy, hzz, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpde : partialX (partialX (u k)) x y z + partialY (partialY (u k)) x y z +
        partialZ (partialZ (u k)) x y z = -lam k * u k x y z := by
      have hp := (hu k hk).pde x y z hmem
      unfold laplacian at hp
      linarith
    have hlhs : a * (A k * Real.exp (-a * lam k * t) * partialX (partialX (u k)) x y z +
        A k * Real.exp (-a * lam k * t) * partialY (partialY (u k)) x y z +
        A k * Real.exp (-a * lam k * t) * partialZ (partialZ (u k)) x y z) =
        a * (A k * Real.exp (-a * lam k * t)) *
          (partialX (partialX (u k)) x y z + partialY (partialY (u k)) x y z +
            partialZ (partialZ (u k)) x y z) := by ring
    rw [hlhs, hpde]; ring
  · intro t
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y hy z hz
      rw [hdX B.b₁ y z t ⟨right_mem_Icc.2 B.h₁, hy, hz⟩, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have := (hu k hk).bc.faceX_hi y hy z hz
      linear_combination (A k * Real.exp (-a * lam k * t)) * this
    · intro y hy z hz
      rw [hdX B.a₁ y z t ⟨left_mem_Icc.2 B.h₁, hy, hz⟩, ← Finset.sum_neg_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have := (hu k hk).bc.faceX_lo y hy z hz
      linear_combination (A k * Real.exp (-a * lam k * t)) * this
    · intro x hx z hz
      rw [hdY x B.b₂ z t ⟨hx, right_mem_Icc.2 B.h₂, hz⟩, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have := (hu k hk).bc.faceY_hi x hx z hz
      linear_combination (A k * Real.exp (-a * lam k * t)) * this
    · intro x hx z hz
      rw [hdY x B.a₂ z t ⟨hx, left_mem_Icc.2 B.h₂, hz⟩, ← Finset.sum_neg_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have := (hu k hk).bc.faceY_lo x hx z hz
      linear_combination (A k * Real.exp (-a * lam k * t)) * this
    · intro x hx y hy
      rw [hdZ x y B.b₃ t ⟨hx, hy, right_mem_Icc.2 B.h₃⟩, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have := (hu k hk).bc.faceZ_hi x hx y hy
      linear_combination (A k * Real.exp (-a * lam k * t)) * this
    · intro x hx y hy
      rw [hdZ x y B.a₃ t ⟨hx, hy, left_mem_Icc.2 B.h₃⟩, ← Finset.sum_neg_distrib,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have := (hu k hk).bc.faceZ_lo x hx y hy
      linear_combination (A k * Real.exp (-a * lam k * t)) * this

/-- Parseval identity and monotone `L²` energy decay for finite eigenfunction superpositions
(Eq. (20)): when `a ≥ 0` and all `lam_k ≥ 0`, the `L²` energy
`t ↦ ∭_B (∑_{k ∈ S} A_k e^{-a λ_k t} u_k)² dω` is antitone in `t`. -/
theorem superposition_energy_antitone {ι : Type*} (B : Box3) (a h : ℝ)
    (S : Finset ι) (lam A : ι → ℝ) (u : ι → ℝ → ℝ → ℝ → ℝ)
    (hu : ∀ k ∈ S, IsHelmholtzEigenfunction B h (lam k) (u k))
    (hinj : Set.InjOn lam (S : Set ι))
    (ha : 0 ≤ a) (hlam : ∀ k ∈ S, 0 ≤ lam k) :
    Antitone (fun t ↦ boxIntegral B (fun x y z ↦
      (∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x y z) ^ 2)) := by
  classical
  have henergy : ∀ t : ℝ, boxIntegral B (fun x y z ↦
      (∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x y z) ^ 2) =
      ∑ k ∈ S, (A k * Real.exp (-a * lam k * t)) ^ 2 *
        boxIntegral B (fun x y z ↦ (u k x y z) ^ 2) := by
    intro t
    have hcont_c : ∀ k ∈ S, ContinuousOnBox B
        (fun x y z ↦ (A k * Real.exp (-a * lam k * t)) * u k x y z) :=
      fun k hk ↦ (hu k hk).c2.c1.cont.const_mul _
    have hsq_expand : boxIntegral B (fun x y z ↦
        (∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x y z) ^ 2) =
        boxIntegral B (fun x y z ↦ ∑ k ∈ S, ∑ m ∈ S,
          (A k * Real.exp (-a * lam k * t) * (A m * Real.exp (-a * lam m * t))) *
            (u k x y z * u m x y z)) := by
      have hcL : ContinuousOnBox B (fun x y z ↦
          (∑ k ∈ S, A k * Real.exp (-a * lam k * t) * u k x y z) ^ 2) :=
        (continuousOn_finsetSum S hcont_c).pow 2
      have hcR : ContinuousOnBox B (fun x y z ↦ ∑ k ∈ S, ∑ m ∈ S,
          (A k * Real.exp (-a * lam k * t) * (A m * Real.exp (-a * lam m * t))) *
            (u k x y z * u m x y z)) :=
        continuousOn_finsetSum S fun k hk ↦ continuousOn_finsetSum S fun m hm ↦
          ((hu k hk).c2.c1.cont.mul (hu m hm).c2.c1.cont).const_mul _
      refine boxIntegral_congr hcL hcR fun x y z _ ↦ ?_
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hsq_expand, boxIntegral_finsetSum S
      (fun k x y z ↦ ∑ m ∈ S,
        (A k * Real.exp (-a * lam k * t) * (A m * Real.exp (-a * lam m * t))) *
          (u k x y z * u m x y z))
      (fun k hk ↦ continuousOn_finsetSum S fun m hm ↦
        ((hu k hk).c2.c1.cont.mul (hu m hm).c2.c1.cont).const_mul _)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [boxIntegral_finsetSum S _ (fun m hm ↦
      ((hu k hk).c2.c1.cont.mul (hu m hm).c2.c1.cont).const_mul _)]
    have hterm : ∀ m ∈ S, boxIntegral B (fun x y z ↦
        (A k * Real.exp (-a * lam k * t) * (A m * Real.exp (-a * lam m * t))) *
          (u k x y z * u m x y z)) =
        if m = k then (A k * Real.exp (-a * lam k * t)) ^ 2 *
          boxIntegral B (fun x y z ↦ (u k x y z) ^ 2) else 0 := by
      intro m hm
      rw [boxIntegral_const_mul _ ((hu k hk).c2.c1.cont.mul (hu m hm).c2.c1.cont)]
      split_ifs with hmk
      · subst hmk; simp only [sq]
      · have hne : lam k ≠ lam m := fun heq ↦ hmk (hinj hk hm heq).symm
        rw [robin_eigenfunction_orthogonal B h (lam k) (lam m) (u k) (u m)
          (hu k hk) (hu m hm) hne, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' S k, ite_eq_left hk]
  intro t₁ t₂ ht
  dsimp only
  rw [henergy t₁, henergy t₂]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hnorm_nn : 0 ≤ boxIntegral B (fun x y z ↦ (u k x y z) ^ 2) :=
    boxIntegral_nonneg (hu k hk).c2.c1.cont.sq (fun _ _ _ _ ↦ sq_nonneg _)
  refine mul_le_mul_of_nonneg_right ?_ hnorm_nn
  have hexp : Real.exp (-a * lam k * t₂) ≤ Real.exp (-a * lam k * t₁) := by
    apply Real.exp_le_exp.2
    have hprod : 0 ≤ a * lam k := mul_nonneg ha (hlam k hk)
    nlinarith
  have hsq : (Real.exp (-a * lam k * t₂)) ^ 2 ≤ (Real.exp (-a * lam k * t₁)) ^ 2 := by
    nlinarith [Real.exp_pos (-a * lam k * t₂), Real.exp_pos (-a * lam k * t₁)]
  nlinarith [sq_nonneg (A k)]

/-- **Energy Dissipation Identity for the 3D Robin Heat Equation (Eqs. (11)–(12))**:
for a smooth solution `v(x, y, z, t)` of `∂v/∂t = a Δv` with Robin BC `∂v/∂n + h v = 0`,
if differentiation under the triple integral holds at `t₀`, then
`d/dt (1/2 ∭_B v² dω) = −a (∭_B |∇v|² dω + h ∬_{∂B} v² ds)`. -/
theorem heat_energy_deriv_eq (B : Box3) (a h t₀ : ℝ) (v : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hc2 : IsC2OnBox B (fun x y z ↦ v x y z t₀))
    (hbc : SatisfiesRobinBC B h (fun x y z ↦ v x y z t₀))
    (hpde : ∀ x y z, B.mem x y z →
      deriv (fun s ↦ v x y z s) t₀ = a * laplacian (fun x' y' z' ↦ v x' y' z' t₀) x y z)
    (hleibniz : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * boxIntegral B (fun x y z ↦ (v x y z s) ^ 2))
      (boxIntegral B (fun x y z ↦ v x y z t₀ * deriv (fun s ↦ v x y z s) t₀)) t₀) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * boxIntegral B (fun x y z ↦ (v x y z s) ^ 2))
      (-a * (boxIntegral B (gradSq (fun x y z ↦ v x y z t₀)) +
        h * boundaryIntegral B (fun x y z ↦ (v x y z t₀) ^ 2))) t₀ := by
  have hg1 := green_first_identity_self B (fun x y z ↦ v x y z t₀) hc2
  have hflux := robin_normalDerivFlux_eq B h (fun x y z ↦ v x y z t₀)
    (fun x y z ↦ v x y z t₀) hbc
  have hsq : boundaryIntegral B (fun x y z ↦ v x y z t₀ * v x y z t₀) =
      boundaryIntegral B (fun x y z ↦ (v x y z t₀) ^ 2) := by
    simp only [sq]
  have hderiv_eq : boxIntegral B (fun x y z ↦ v x y z t₀ * deriv (fun s ↦ v x y z s) t₀) =
      -a * (boxIntegral B (gradSq (fun x y z ↦ v x y z t₀)) +
        h * boundaryIntegral B (fun x y z ↦ (v x y z t₀) ^ 2)) := by
    have hcont_l : ContinuousOnBox B (fun x y z ↦ v x y z t₀ * deriv (fun s ↦ v x y z s) t₀) := by
      have hcont_r : ContinuousOnBox B
          (fun x y z ↦ (-a) * (v x y z t₀ * (-laplacian (fun x' y' z' ↦ v x' y' z' t₀) x y z))) :=
        (hc2.c1.cont.mul hc2.cont_laplacian.neg).const_mul (-a)
      refine hcont_r.congr fun p hp ↦ ?_
      dsimp only
      rw [hpde p.1 p.2.1 p.2.2 hp]; ring
    have hcongr : boxIntegral B (fun x y z ↦ v x y z t₀ * deriv (fun s ↦ v x y z s) t₀) =
        boxIntegral B (fun x y z ↦
          (-a) * (v x y z t₀ * (-laplacian (fun x' y' z' ↦ v x' y' z' t₀) x y z))) := by
      refine boxIntegral_congr hcont_l
        ((hc2.c1.cont.mul hc2.cont_laplacian.neg).const_mul (-a)) fun x y z hmem ↦ ?_
      rw [hpde x y z hmem]; ring
    rw [hcongr, boxIntegral_const_mul (-a) (hc2.c1.cont.mul hc2.cont_laplacian.neg),
      hg1, hflux, hsq]
    ring
  rwa [hderiv_eq] at hleibniz

/-- **Uniqueness of Smooth Solutions to the 3D Robin Heat IBVP (Eqs. (11)–(13))**:
if `w = v₁ − v₂` solves the homogeneous heat equation `∂w/∂t = a Δw` (`a ≥ 0`) with Robin BC
`∂w/∂n + h w = 0` (`h ≥ 0`) on a nondegenerate box `B` for `t ∈ [0, T]` and vanishes at `t = 0`,
then `w(x, y, z, t) = 0` everywhere on `B × [0, T]`. -/
theorem heat_robin_unique (B : Box3) (h₁ : B.a₁ < B.b₁) (h₂ : B.a₂ < B.b₂) (h₃ : B.a₃ < B.b₃)
    (a h T : ℝ) (ha : 0 ≤ a) (hh : 0 ≤ h) (hT : 0 ≤ T)
    (w : ℝ → ℝ → ℝ → ℝ → ℝ)
    (hc2 : ∀ t ∈ Icc 0 T, IsC2OnBox B (fun x y z ↦ w x y z t))
    (hbc : ∀ t ∈ Icc 0 T, SatisfiesRobinBC B h (fun x y z ↦ w x y z t))
    (hpde : ∀ t ∈ Icc 0 T, ∀ x y z, B.mem x y z →
      deriv (fun s ↦ w x y z s) t = a * laplacian (fun x' y' z' ↦ w x' y' z' t) x y z)
    (hleibniz : ∀ t ∈ Icc 0 T, HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * boxIntegral B (fun x y z ↦ (w x y z s) ^ 2))
      (boxIntegral B (fun x y z ↦ w x y z t * deriv (fun s ↦ w x y z s) t)) t)
    (hinit : ∀ x y z, B.mem x y z → w x y z 0 = 0) :
    ∀ t ∈ Icc 0 T, ∀ x y z, B.mem x y z → w x y z t = 0 := by
  let E : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * boxIntegral B (fun x y z ↦ (w x y z s) ^ 2)
  have hE_deriv : ∀ t ∈ Icc 0 T, HasDerivAt E
      (-a * (boxIntegral B (gradSq (fun x y z ↦ w x y z t)) +
        h * boundaryIntegral B (fun x y z ↦ (w x y z t) ^ 2))) t :=
    fun t ht ↦ heat_energy_deriv_eq B a h t w (hc2 t ht) (hbc t ht) (hpde t ht) (hleibniz t ht)
  have hE_anti : AntitoneOn E (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) ?_ ?_ ?_
    · exact fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : t ∈ Icc 0 T := interior_subset ht
      rw [(hE_deriv t ht').deriv]
      have hg_nn : 0 ≤ boxIntegral B (gradSq (fun x y z ↦ w x y z t)) :=
        boxIntegral_nonneg (hc2 t ht').cont_gradSq (fun _ _ _ _ ↦ by unfold gradSq; positivity)
      have hb_nn : 0 ≤ boundaryIntegral B (fun x y z ↦ (w x y z t) ^ 2) :=
        boundaryIntegral_nonneg (fun _ _ _ _ ↦ sq_nonneg _)
      have htot : 0 ≤ boxIntegral B (gradSq (fun x y z ↦ w x y z t)) +
          h * boundaryIntegral B (fun x y z ↦ (w x y z t) ^ 2) :=
        add_nonneg hg_nn (mul_nonneg hh hb_nn)
      nlinarith
  have hE0 : E 0 = 0 := by
    dsimp only [E]
    have h0 : boxIntegral B (fun x y z ↦ (w x y z 0) ^ 2) =
        boxIntegral B (fun _ _ _ ↦ (0 : ℝ)) := by
      refine boxIntegral_congr (hc2 0 (left_mem_Icc.2 hT)).c1.cont.sq continuousOn_const
        fun x y z hmem ↦ by rw [hinit x y z hmem]; ring
    rw [h0]; simp [boxIntegral]
  intro t ht x y z hmem
  have hle : E t ≤ E 0 := hE_anti (left_mem_Icc.2 hT) ht ht.1
  have hge : 0 ≤ boxIntegral B (fun x y z ↦ (w x y z t) ^ 2) :=
    boxIntegral_nonneg (hc2 t ht).c1.cont.sq (fun _ _ _ _ ↦ sq_nonneg _)
  have hint0 : boxIntegral B (fun x y z ↦ (w x y z t) ^ 2) = 0 := by
    dsimp only [E] at hle hE0; linarith
  have hsq0 : (w x y z t) ^ 2 = 0 :=
    eq_zero_of_boxIntegral_eq_zero h₁ h₂ h₃ (hc2 t ht).c1.cont.sq
      (fun _ _ _ _ ↦ sq_nonneg _) hint0 x y z hmem
  exact sq_eq_zero_iff.1 hsq0

/-! ### Section 5: 1D Specialization (`[0, L]`), Dirichlet Kernel & Fourier Series Eq. (22) -/

/-- **1D Green's First Identity** on `[0, L]`:
`∫₀ᴸ u v'' dx + ∫₀ᴸ u' v' dx = u(L) v'(L) − u(0) v'(0)`. -/
theorem green_first_1d (L : ℝ) (hL : 0 ≤ L) (u v : ℝ → ℝ)
    (hu : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ u x)
    (hv : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv v) x)
    (hcu : ContinuousOn u (Icc 0 L)) (hcu' : ContinuousOn (deriv u) (Icc 0 L))
    (hcv' : ContinuousOn (deriv v) (Icc 0 L)) (hcv'' : ContinuousOn (deriv (deriv v)) (Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, u x * deriv (deriv v) x) +
      (∫ x in (0 : ℝ)..L, deriv u x * deriv v x) =
      u L * deriv v L - u 0 * deriv v 0 := by
  have hint1 : IntervalIntegrable (fun x ↦ u x * deriv (deriv v) x) volume 0 L :=
    (hcu.mul hcv'').intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable (fun x ↦ deriv u x * deriv v x) volume 0 L :=
    (hcu'.mul hcv').intervalIntegrable_of_Icc hL
  rw [← intervalIntegral.integral_add hint1 hint2]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
    (f := fun x ↦ u x * deriv v x)
    (f' := fun x ↦ u x * deriv (deriv v) x + deriv u x * deriv v x)
    (fun x hx ↦ by
      rw [uIcc_of_le hL] at hx
      simpa [add_comm] using (hu x hx).hasDerivAt.fun_mul (hv x hx).hasDerivAt)
    (hint1.add hint2)

/-- **1D Green's Second Identity** on `[0, L]`:
`∫₀ᴸ (u v'' − v u'') dx = (u(L) v'(L) − v(L) u'(L)) − (u(0) v'(0) − v(0) u'(0))`. -/
theorem green_second_1d (L : ℝ) (hL : 0 ≤ L) (u v : ℝ → ℝ)
    (hu : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv v) x)
    (hcu : ContinuousOn u (Icc 0 L)) (hcu' : ContinuousOn (deriv u) (Icc 0 L))
    (hcu'' : ContinuousOn (deriv (deriv u)) (Icc 0 L))
    (hcv : ContinuousOn v (Icc 0 L)) (hcv' : ContinuousOn (deriv v) (Icc 0 L))
    (hcv'' : ContinuousOn (deriv (deriv v)) (Icc 0 L)) :
    (∫ x in (0 : ℝ)..L, (u x * deriv (deriv v) x - v x * deriv (deriv u) x)) =
      (u L * deriv v L - v L * deriv u L) - (u 0 * deriv v 0 - v 0 * deriv u 0) := by
  have h1 := green_first_1d L hL u v hu hv' hcu hcu' hcv' hcv''
  have h2 := green_first_1d L hL v u hv hu' hcv hcv' hcu' hcu''
  have hcomm : (∫ x in (0 : ℝ)..L, deriv u x * deriv v x) =
      ∫ x in (0 : ℝ)..L, deriv v x * deriv u x :=
    intervalIntegral.integral_congr fun x _ ↦ mul_comm _ _
  have hint1 : IntervalIntegrable (fun x ↦ u x * deriv (deriv v) x) volume 0 L :=
    (hcu.mul hcv'').intervalIntegrable_of_Icc hL
  have hint2 : IntervalIntegrable (fun x ↦ v x * deriv (deriv u) x) volume 0 L :=
    (hcv.mul hcu'').intervalIntegrable_of_Icc hL
  rw [intervalIntegral.integral_sub hint1 hint2]
  linarith

/-- **1D Robin Eigenfunction Orthogonality** on `[0, L]`:
if `u'' + lam u = 0` and `v'' + lam' v = 0` on `[0, L]` with Robin BCs
`-u'(0) + h₀ u(0) = 0`, `u'(L) + h_L u(L) = 0` (and likewise for `v`), and `lam ≠ lam'`,
then `∫₀ᴸ u(x) v(x) dx = 0`. -/
theorem robin_1d_orthogonal (L h₀ hL_bc lam lam' : ℝ) (hL : 0 ≤ L) (u v : ℝ → ℝ)
    (hu : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv u) x)
    (hv : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ v x)
    (hv' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv v) x)
    (hcu : ContinuousOn u (Icc 0 L)) (hcu' : ContinuousOn (deriv u) (Icc 0 L))
    (hcu'' : ContinuousOn (deriv (deriv u)) (Icc 0 L))
    (hcv : ContinuousOn v (Icc 0 L)) (hcv' : ContinuousOn (deriv v) (Icc 0 L))
    (hcv'' : ContinuousOn (deriv (deriv v)) (Icc 0 L))
    (hode_u : ∀ x ∈ Icc 0 L, deriv (deriv u) x + lam * u x = 0)
    (hode_v : ∀ x ∈ Icc 0 L, deriv (deriv v) x + lam' * v x = 0)
    (hbc_u0 : -deriv u 0 + h₀ * u 0 = 0) (hbc_uL : deriv u L + hL_bc * u L = 0)
    (hbc_v0 : -deriv v 0 + h₀ * v 0 = 0) (hbc_vL : deriv v L + hL_bc * v L = 0)
    (hne : lam ≠ lam') :
    (∫ x in (0 : ℝ)..L, u x * v x) = 0 := by
  have hg2 := green_second_1d L hL u v hu hu' hv hv' hcu hcu' hcu'' hcv hcv' hcv''
  have hbdry : (u L * deriv v L - v L * deriv u L) - (u 0 * deriv v 0 - v 0 * deriv u 0) = 0 := by
    have hdu0 : deriv u 0 = h₀ * u 0 := by linarith
    have hduL : deriv u L = -hL_bc * u L := by linarith
    have hdv0 : deriv v 0 = h₀ * v 0 := by linarith
    have hdvL : deriv v L = -hL_bc * v L := by linarith
    rw [hdu0, hduL, hdv0, hdvL]; ring
  have hlhs : (∫ x in (0 : ℝ)..L, (u x * deriv (deriv v) x - v x * deriv (deriv u) x)) =
      (lam - lam') * ∫ x in (0 : ℝ)..L, u x * v x := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL] at hx
    have h1 : deriv (deriv u) x = -lam * u x := by linarith [hode_u x hx]
    have h2 : deriv (deriv v) x = -lam' * v x := by linarith [hode_v x hx]
    rw [h1, h2]; ring
  have hprod : (lam - lam') * ∫ x in (0 : ℝ)..L, u x * v x = 0 := by linarith
  exact (mul_eq_zero.1 hprod).resolve_left (sub_ne_zero.2 hne)

/-- **1D Robin Eigenvalue Nonnegativity** on `[0, L]`:
if `u'' + lam u = 0` with Robin BCs `-u'(0) + h₀ u(0) = 0`, `u'(L) + h_L u(L) = 0` (`h₀, h_L ≥ 0`)
and `∫₀ᴸ u² dx > 0`, then `lam ≥ 0`. -/
theorem robin_1d_eigenvalue_nonneg (L h₀ hL_bc lam : ℝ) (hL : 0 ≤ L)
    (hh₀ : 0 ≤ h₀) (hhL : 0 ≤ hL_bc) (u : ℝ → ℝ)
    (hu : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ u x)
    (hu' : ∀ x ∈ Icc 0 L, DifferentiableAt ℝ (deriv u) x)
    (hcu : ContinuousOn u (Icc 0 L)) (hcu' : ContinuousOn (deriv u) (Icc 0 L))
    (hcu'' : ContinuousOn (deriv (deriv u)) (Icc 0 L))
    (hode : ∀ x ∈ Icc 0 L, deriv (deriv u) x + lam * u x = 0)
    (hbc0 : -deriv u 0 + h₀ * u 0 = 0) (hbcL : deriv u L + hL_bc * u L = 0)
    (hnorm : 0 < ∫ x in (0 : ℝ)..L, (u x) ^ 2) :
    0 ≤ lam := by
  have hg1 := green_first_1d L hL u u hu hu' hcu hcu' hcu' hcu''
  have hlhs : (∫ x in (0 : ℝ)..L, u x * deriv (deriv u) x) =
      -lam * ∫ x in (0 : ℝ)..L, (u x) ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hL] at hx
    have h1 : deriv (deriv u) x = -lam * u x := by linarith [hode x hx]
    rw [h1]; ring
  have hgrad_nn : 0 ≤ ∫ x in (0 : ℝ)..L, deriv u x * deriv u x :=
    intervalIntegral.integral_nonneg hL fun x _ ↦ mul_self_nonneg _
  have hdu0 : deriv u 0 = h₀ * u 0 := by linarith
  have hduL : deriv u L = -hL_bc * u L := by linarith
  have hmul : 0 ≤ lam * ∫ x in (0 : ℝ)..L, (u x) ^ 2 := by
    rw [hlhs, hdu0, hduL] at hg1
    nlinarith [sq_nonneg (u 0), sq_nonneg (u L)]
  exact nonneg_of_mul_nonneg_left hmul hnorm

/-- Concrete 1D Dirichlet eigenfunctions `u_k(x) = sin(k π x / L)` on `[0, L]` satisfy
`u_k'' + (k π / L)² u_k = 0` and `u_k(0) = u_k(L) = 0`. -/
theorem dirichlet_mode_1d_eigenfunction (L : ℝ) (hL : L ≠ 0) (k : ℕ) :
    (∀ x, deriv (deriv (fun t ↦ Real.sin (k * π * t / L))) x +
        (k * π / L) ^ 2 * Real.sin (k * π * x / L) = 0) ∧
    Real.sin (k * π * 0 / L) = 0 ∧
    Real.sin (k * π * L / L) = 0 := by
  have hd1 : deriv (fun t ↦ Real.sin (k * π * t / L)) =
      fun t ↦ (k * π / L) * Real.cos (k * π * t / L) := by
    ext t
    have hlin : HasDerivAt (fun s ↦ k * π * s / L) (k * π / L) t := by
      have := ((hasDerivAt_id t).const_mul (k * π)).div_const L
      simpa using this
    simpa [mul_comm] using hlin.sin.deriv
  have hd2 : ∀ x, deriv (deriv (fun t ↦ Real.sin (k * π * t / L))) x =
      -(k * π / L) ^ 2 * Real.sin (k * π * x / L) := by
    intro x
    rw [hd1]
    have hlin : HasDerivAt (fun s ↦ k * π * s / L) (k * π / L) x := by
      have := ((hasDerivAt_id x).const_mul (k * π)).div_const L
      simpa using this
    have hc := (hlin.cos.const_mul (k * π / L)).deriv
    rw [hc]; ring
  refine ⟨fun x ↦ by rw [hd2 x]; ring, ?_, ?_⟩
  · simp
  · rw [mul_div_cancel_right₀ _ hL, Real.sin_nat_mul_pi]

/-! #### Dirichlet kernel (pp. 137–138) and Fourier cosine series Eq. (22) -/

/-- **Dirichlet Kernel Identity (pp. 137–138, correcting Ostrogradsky's `n − 1/2` misprint to
`n + 1/2`)**: for every `n : ℕ` and `θ : ℝ`,
`2 sin(θ/2) (1/2 + ∑_{k=1}^n cos(k θ)) = sin((n + 1/2) θ)`. -/
theorem dirichlet_kernel_identity (n : ℕ) (θ : ℝ) :
    2 * Real.sin (θ / 2) * (1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (k * θ)) =
      Real.sin ((n + 1 / 2) * θ) := by
  induction n with
  | zero =>
    simp [div_eq_inv_mul, mul_comm]
  | succ m ih =>
    have hsplit : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hsplit, Finset.sum_insert hnotmem]
    have hstep : 2 * Real.sin (θ / 2) * Real.cos ((m + 1 : ℕ) * θ) =
        Real.sin (((m + 1 : ℕ) + 1 / 2) * θ) - Real.sin ((m + 1 / 2) * θ) := by
      have h1 : Real.sin (((m + 1 : ℕ) + 1 / 2) * θ) =
          Real.sin ((m + 1 : ℕ) * θ + θ / 2) := by congr 1; push_cast; ring
      have h2 : Real.sin ((m + 1 / 2) * θ) =
          Real.sin ((m + 1 : ℕ) * θ - θ / 2) := by congr 1; push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    linarith

/-- **Dirichlet Kernel Quotient Formula (p. 137)**: when `sin(θ/2) ≠ 0`,
`∑_{k=1}^n cos(k θ) = sin((n + 1/2) θ) / (2 sin(θ/2)) − 1/2`. -/
theorem dirichlet_kernel_eq_div (n : ℕ) {θ : ℝ} (hθ : Real.sin (θ / 2) ≠ 0) :
    (∑ k ∈ Finset.Icc 1 n, Real.cos (k * θ)) =
      Real.sin ((n + 1 / 2) * θ) / (2 * Real.sin (θ / 2)) - 1 / 2 := by
  have hid := dirichlet_kernel_identity n θ
  have h2 : 2 * Real.sin (θ / 2) ≠ 0 := mul_ne_zero two_ne_zero hθ
  have heq : (1 / 2 + ∑ k ∈ Finset.Icc 1 n, Real.cos (k * θ)) =
      Real.sin ((n + 1 / 2) * θ) / (2 * Real.sin (θ / 2)) :=
    (eq_div_iff h2).2 (by linarith)
  linarith

/-- **Dirichlet Kernel Unit Normalization (p. 138)**:
`(1 / (2π)) ∫₀^{2π} (1 + 2 ∑_{k=1}^n cos(k(x − a))) da = 1`. -/
theorem dirichlet_kernel_integral_eq_one (n : ℕ) (x : ℝ) :
    (1 / (2 * π)) * ∫ a in (0 : ℝ)..(2 * π),
      (1 + 2 * ∑ k ∈ Finset.Icc 1 n, Real.cos (k * (x - a))) = 1 := by
  have hcos_zero : ∀ k ∈ Finset.Icc 1 n,
      (∫ a in (0 : ℝ)..(2 * π), Real.cos (k * (x - a))) = 0 := by
    intro k hk
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hk).1; omega)
    have hftc : (∫ a in (0 : ℝ)..(2 * π), Real.cos (k * (x - a))) =
        (-Real.sin (k * (x - 2 * π)) / k) - (-Real.sin (k * (x - 0)) / k) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun a ↦ -Real.sin ((k : ℝ) * (x - a)) / (k : ℝ))
        (f' := fun a ↦ Real.cos ((k : ℝ) * (x - a))) (fun a _ ↦ ?_) ?_
      · have h1 : HasDerivAt (fun s ↦ (k : ℝ) * (x - s)) (-(k : ℝ)) a := by
          have := ((hasDerivAt_id a).const_sub x).const_mul (k : ℝ)
          simpa using this
        have h2 := (h1.sin.neg).div_const (k : ℝ)
        convert h2 using 1
        field_simp [hk0]
      · exact (continuous_cos.comp (continuous_const.mul
          (continuous_const.sub continuous_id))).intervalIntegrable _ _
    rw [hftc]
    have hper : Real.sin (k * (x - 2 * π)) = Real.sin (k * x) := by
      have : (k : ℝ) * (x - 2 * π) = (k : ℝ) * x + (-k : ℤ) * (2 * π) := by
        push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi]
    rw [hper, sub_zero, sub_self]
  have hsum_int : (∫ a in (0 : ℝ)..(2 * π),
      ∑ k ∈ Finset.Icc 1 n, Real.cos (k * (x - a))) = 0 := by
    rw [intervalIntegral.integral_finsetSum]
    · exact Finset.sum_eq_zero hcos_zero
    · intro k _
      exact (continuous_cos.comp (continuous_const.mul
        (continuous_const.sub continuous_id))).intervalIntegrable _ _
  have hcont_sum : IntervalIntegrable
      (fun a ↦ 2 * ∑ k ∈ Finset.Icc 1 n, Real.cos (k * (x - a))) volume 0 (2 * π) :=
    (continuous_const.mul (continuous_finsetSum _ fun k _ ↦
      continuous_cos.comp (continuous_const.mul
        (continuous_const.sub continuous_id)))).intervalIntegrable _ _
  rw [intervalIntegral.integral_add intervalIntegrable_const hcont_sum,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    hsum_int, mul_zero, add_zero, smul_eq_mul, mul_one, sub_zero]
  field_simp [Real.pi_ne_zero]

/-- Positivity fact `0 < 2π` for the circle `AddCircle (2 * π)`. -/
instance fact_two_pi_pos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **Ostrogradsky (1831), Eq. (22) (p. 138) — Pointwise Convergence of the Real Fourier Series**:
for any continuous `2π`-periodic function `f : C(AddCircle (2 * π), ℝ)` whose complex Fourier
coefficients are summable,
`f(x) = (1 / (2π)) ∫₀^{2π} f(a) da + ∑_{i=1}^∞ (1 / π) ∫₀^{2π} f(a) cos(i(x − a)) da`.
Proved via Mathlib's `has_pointwise_sum_fourier_series_of_summable` (David Loeffler &
Heather Macbeth). -/
theorem ostrogradsky_fourier_series_eq22 (f : C(AddCircle (2 * π), ℝ))
    (hsumm : Summable (fourierCoeff (fun z : AddCircle (2 * π) ↦ (f z : ℂ)))) (x : ℝ) :
    HasSum (fun k : ℕ ↦
      (1 / π) * ∫ a in (0 : ℝ)..(2 * π),
        f (a : AddCircle (2 * π)) * Real.cos ((k + 1 : ℕ) * (x - a)))
      (f (x : AddCircle (2 * π)) -
        (1 / (2 * π)) * ∫ a in (0 : ℝ)..(2 * π), f (a : AddCircle (2 * π))) := by
  let fc : C(AddCircle (2 * π), ℂ) :=
    ⟨fun z ↦ (f z : ℂ), Complex.continuous_ofReal.comp f.continuous⟩
  have hpoint := has_pointwise_sum_fourier_series_of_summable (f := fc) hsumm
    (x : AddCircle (2 * π))
  let term : ℤ → ℂ := fun n ↦ fourierCoeff (T := 2 * π) fc n • fourier (T := 2 * π) n x
  have hterm_re_zero : (term 0).re =
      (1 / (2 * π)) * ∫ a in (0 : ℝ)..(2 * π), f (a : AddCircle (2 * π)) := by
    have hint_real : (∫ a in (0 : ℝ)..(2 * π),
        (fourier (T := 2 * π) (-0) (a : AddCircle (2 * π)) * fc (a : AddCircle (2 * π)))) =
        ((∫ a in (0 : ℝ)..(2 * π), f (a : AddCircle (2 * π)) : ℝ) : ℂ) := by
      simp only [neg_zero, fourier_zero, one_mul, fc, ContinuousMap.coe_mk]
      exact intervalIntegral.integral_ofReal
    simp only [term, smul_eq_mul, fourier_zero, mul_one,
      fourierCoeff_eq_intervalIntegral (T := 2 * π) fc 0 0, zero_add]
    rw [hint_real, Complex.real_smul]
    simp [div_eq_inv_mul]
  have hpair : ∀ k : ℕ, (term (k + 1 : ℕ) + term (-(k + 1 : ℕ))).re =
      (1 / π) * ∫ a in (0 : ℝ)..(2 * π),
        f (a : AddCircle (2 * π)) * Real.cos ((k + 1 : ℕ) * (x - a)) := by
    intro k
    have h2pi : (2 * π : ℂ) ≠ 0 := by
      exact_mod_cast (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    have hcoeff : ∀ m : ℤ, fourierCoeff (T := 2 * π) fc m * fourier (T := 2 * π) m x =
        ((1 / (2 * π) : ℝ) : ℂ) * ∫ a in (0 : ℝ)..(2 * π),
          (f (a : AddCircle (2 * π)) : ℂ) *
            Complex.exp ((m : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I) := by
      intro m
      rw [fourierCoeff_eq_intervalIntegral (T := 2 * π) fc m 0, zero_add, Complex.real_smul,
        mul_assoc, ← intervalIntegral.integral_mul_const]
      congr 1
      refine intervalIntegral.integral_congr fun a _ ↦ ?_
      simp only [fc, ContinuousMap.coe_mk, smul_eq_mul, fourier_coe_apply]
      have hexp1 : (2 * π * Complex.I * (-m : ℤ) * a / ((2 * π : ℝ) : ℂ) : ℂ) =
          -(m : ℂ) * (a : ℂ) * Complex.I := by
        push_cast; field_simp [h2pi]
      have hexp2 : (2 * π * Complex.I * (m : ℤ) * x / ((2 * π : ℝ) : ℂ) : ℂ) =
          (m : ℂ) * (x : ℂ) * Complex.I := by
        push_cast; field_simp [h2pi]
      rw [hexp1, hexp2]
      calc Complex.exp (-(m : ℂ) * ↑a * Complex.I) * ↑(f ↑a) *
            Complex.exp (↑m * ↑x * Complex.I)
          = ↑(f ↑a) * (Complex.exp (↑m * ↑x * Complex.I) *
              Complex.exp (-(m : ℂ) * ↑a * Complex.I)) := by ring
        _ = ↑(f ↑a) * Complex.exp (↑m * ↑x * Complex.I + -(m : ℂ) * ↑a * Complex.I) := by
            rw [Complex.exp_add]
        _ = ↑(f ↑a) * Complex.exp (↑m * ↑(x - a) * Complex.I) := by
            congr 2; push_cast; ring
    have h1 := hcoeff ((k + 1 : ℕ) : ℤ)
    have h2 := hcoeff (-((k + 1 : ℕ) : ℤ))
    have hint1 : IntervalIntegrable (fun a ↦ (f (a : AddCircle (2 * π)) : ℂ) *
        Complex.exp ((((k + 1 : ℕ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I)) volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.comp (f.continuous.comp (QuotientAddGroup.continuous_mk))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).mul
          continuous_const))).intervalIntegrable _ _
    have hint2 : IntervalIntegrable (fun a ↦ (f (a : AddCircle (2 * π)) : ℂ) *
        Complex.exp (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I))
        volume 0 (2 * π) :=
      ((Complex.continuous_ofReal.comp (f.continuous.comp (QuotientAddGroup.continuous_mk))).mul
        (Complex.continuous_exp.comp ((continuous_const.mul
          (Complex.continuous_ofReal.comp (continuous_const.sub continuous_id))).mul
          continuous_const))).intervalIntegrable _ _
    have hsum_c : term ((k + 1 : ℕ) : ℤ) + term (-((k + 1 : ℕ) : ℤ)) =
        (((1 / π) * ∫ a in (0 : ℝ)..(2 * π),
          f (a : AddCircle (2 * π)) * Real.cos ((k + 1 : ℕ) * (x - a)) : ℝ) : ℂ) := by
      simp only [term, smul_eq_mul]
      rw [h1, h2, ← mul_add, ← intervalIntegral.integral_add hint1 hint2]
      have hcongr : (∫ a in (0 : ℝ)..(2 * π),
          ((f (a : AddCircle (2 * π)) : ℂ) *
              Complex.exp ((((k + 1 : ℕ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I) +
            (f (a : AddCircle (2 * π)) : ℂ) *
              Complex.exp (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I))) =
          ((∫ a in (0 : ℝ)..(2 * π),
            2 * (f (a : AddCircle (2 * π)) * Real.cos ((k + 1 : ℕ) * (x - a))) : ℝ) : ℂ) := by
        rw [← intervalIntegral.integral_ofReal]
        refine intervalIntegral.integral_congr fun a _ ↦ ?_
        have hcos : Complex.exp ((((k + 1 : ℕ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I) +
            Complex.exp (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I) =
            2 * (Real.cos ((k + 1 : ℕ) * (x - a)) : ℂ) := by
          rw [Complex.ofReal_cos, Complex.cos]
          have ha1 : ((((k + 1 : ℕ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I) =
              (((k + 1 : ℕ) * (x - a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          have ha2 : (((-((k + 1 : ℕ) : ℤ) : ℤ) : ℂ) * ((x - a : ℝ) : ℂ) * Complex.I) =
              -(((k + 1 : ℕ) * (x - a) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [ha1, ha2]
          ring
        rw [← mul_add, hcos, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [hcongr, intervalIntegral.integral_const_mul]
      push_cast
      ring
    rw [hsum_c, Complex.ofReal_re]
  have hre : HasSum (fun n : ℤ ↦ (term n).re) (f (x : AddCircle (2 * π))) := by
    have h := Complex.reCLM.hasSum hpoint
    change HasSum (fun n : ℤ ↦ (term n).re) (fc (x : AddCircle (2 * π))).re at h
    simpa only [fc, ContinuousMap.coe_mk, Complex.ofReal_re] using h
  have hpos_summ : Summable (fun k : ℕ ↦ (term ((k + 1 : ℕ) : ℤ)).re) :=
    hre.summable.comp_injective (i := fun k : ℕ ↦ ((k + 1 : ℕ) : ℤ))
      (fun _ _ h ↦ by dsimp only at h; omega)
  have hneg_summ : Summable (fun k : ℕ ↦ (term (-((k + 1 : ℕ) : ℤ))).re) :=
    hre.summable.comp_injective (i := fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ))
      (fun _ _ h ↦ by dsimp only at h; omega)
  have hnat : HasSum (fun k : ℕ ↦ (term ((k + 1 : ℕ) : ℤ)).re + (term (-((k + 1 : ℕ) : ℤ))).re)
      (f (x : AddCircle (2 * π)) - (term 0).re) := by
    have hnat_summ : Summable (fun n : ℕ ↦ (term (n : ℤ)).re) :=
      hre.summable.comp_injective (i := fun n : ℕ ↦ (n : ℤ))
        (fun _ _ h ↦ by dsimp only at h; omega)
    have hneg1_summ : Summable (fun n : ℕ ↦ (term (-((n : ℤ) + 1))).re) :=
      hre.summable.comp_injective (i := fun n : ℕ ↦ -((n : ℤ) + 1))
        (fun _ _ h ↦ by dsimp only at h; omega)
    have hsplit_eq : (∑' n : ℤ, (term n).re) =
        (term 0).re + (∑' k : ℕ, (term ((k + 1 : ℕ) : ℤ)).re) +
          (∑' k : ℕ, (term (-((k + 1 : ℕ) : ℤ))).re) := by
      have h1 := tsum_of_nat_of_neg_add_one (f := fun n : ℤ ↦ (term n).re) hnat_summ hneg1_summ
      have h2 := hnat_summ.tsum_eq_zero_add
      have hsum_neg : (∑' k : ℕ, (term (-((k + 1 : ℕ) : ℤ))).re) =
          ∑' k : ℕ, (term (-((k : ℤ) + 1))).re := rfl
      rw [hsum_neg, h1, h2]
      simp only [Nat.cast_zero]
    have hsum_val : (∑' n : ℤ, (term n).re) = f (x : AddCircle (2 * π)) := hre.tsum_eq
    have hadd := hpos_summ.hasSum.add hneg_summ.hasSum
    convert hadd using 1
    linarith
  have hcongr_fun : (fun k : ℕ ↦ (term ((k + 1 : ℕ) : ℤ)).re + (term (-((k + 1 : ℕ) : ℤ))).re) =
      fun k : ℕ ↦ (1 / π) * ∫ a in (0 : ℝ)..(2 * π),
        f (a : AddCircle (2 * π)) * Real.cos ((k + 1 : ℕ) * (x - a)) := by
    ext k
    rw [← Complex.add_re, hpair k]
  rw [hcongr_fun, hterm_re_zero] at hnat
  exact hnat

end SovietLean.Ostrogradsky1831
