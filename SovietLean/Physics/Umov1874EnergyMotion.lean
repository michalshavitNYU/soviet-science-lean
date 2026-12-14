module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Umov (1874), *Ableitung der Bewegungsgleichungen der Energie in continuirlichen Körpern*

Entry: `entries/physics/1874-umov-energy-motion-continua/`.

In this foundational paper (*Zeitschrift für Mathematik und Physik* **19** (1874), 418–431),
Nikolai Alekseevich Umov introduced the concept of localized energy density `J`, energy flux
vector `S = (J e_x, J e_y, J e_z)` (the *Umov vector*, preceding Poynting's electromagnetic energy
flux by a decade), and energy propagation velocity `e = (e_x, e_y, e_z)` in continuous media.

## What this file formalizes

| Paper | Lean | Status |
|---|---|---|
| §1, Eq. (I) & source balance: `∂_t J + ∇ · S = Q` | `energyBalance`, `energyContinuity` | proved |
| §1, Eq. (I bis): `(1/J) DJ/Dt + ∇ · e = 0` ⇔ Eq. (I) | `eqIbis_iff_eqI` | proved |
| Remark 1, Eq. (1) & Eq. (I): `v_E = S / J` | `energy_velocity_transport` | proved |
| §2, Eqs. (2)–(3): 3D box divergence theorem | `divergence_theorem_box` | proved |
| §2, Eqs. (2)–(3): integral energy balance on box | `integral_energy_balance_box` | proved |
| §2, Eqs. (2)–(3): total energy conservation on box | `total_energy_conservation_box` | proved |
| §3, Eqs. (7)–(10): Cauchy stress-power identity | `elastic_stress_power_identity` | proved |
| §3, Eqs. (9)–(10): elastic energy continuity | `elastic_energy_continuity` | proved |
| §4 (2nd), Eqs. (30)–(32): traction work = flux | `traction_power_flux_identity` | proved |
| §4 (1st), Eqs. (11)–(16): longitudinal wave speed | `longitudinal_wave_speed` | proved |
| §4 (1st): 1D elastic/acoustic wave conservation | `wave1d_energy_continuity` | proved |
| §4 (1st): 1D travelling wave speed `v_E = c` | `traveling_wave_energy_velocity` | proved |
| §4 (1st), Eqs. (23), (25)–(26): wavefront decay | `wavefront_energy_transport` | proved |
| §5, Eqs. (34)–(37): Euler fluid energy identity | `euler_mechanical_energy_identity` | proved |
| §5, Eqs. (34)–(37): barotropic conservation | `barotropic_fluid_energy_continuity` | proved |
| §5, Eqs. (37), (42): incompressible energy | `incompressible_fluid_energy_continuity` | proved |
| §5, Eqs. (40), (42)–(48): min speed `√(8p/ρ)` | `incompressible_energy_speed_bounds` | proved |
| §5, Eq. (52): irrotational Euler via `c i` | `irrotational_energy_speed_euler` | proved |
| Remark 2: stationary energy flow (`∇ · S = 0`) | `stationary_energy_flow_div_zero` | proved |
| Remark 2, Eqs. (4)–(6): curl gauge invariance | `solenoidal_flux_invariance` | proved |
| Linearity / superposition of Eq. (I) | `energy_continuity_superposition` | proved |

## Notes on matching the source

* Umov writes straight `d` for partial derivatives (and notes in Eq. (I bis) that `dJ/dt` there is
  the total/material derivative). We define `partialX`, `partialY`, `partialZ`, `partialT` using
  Mathlib's one-variable `deriv` along each coordinate axis, with explicit `DifferentiableAt`
  hypotheses.
* In §3, Umov writes `u', v', w'` for the particle velocity components `∂_t u, ∂_t v, ∂_t w` and
  `p_xx, p_yy, p_zz, p_xy, p_yz, p_xz` for the symmetric Cauchy stress tensor (tension positive).
  We preserve this notation, using `ux, uy, uz` for velocity components and `lam, mu` for Lamé's
  parameters (since `λ` is reserved in Lean).
* In §4, Eq. (13), the 1874 print has `(λ + 2μ)/Ω` instead of `(λ + 2μ)/Ω²` (corrected in Eq. (15));
  `longitudinal_wave_speed` proves the exact identity with `(λ + 2μ)/Ω²`.
* In §5, Eq. (44), the 1874 print omits `i` in the denominator (`c = i + 2p/ρ` instead of
  `c = i + 2p/(ρi)`), though Eqs. (43), (45), (46), (48) all use the correct quadratic (43).
  `incompressible_energy_speed_bounds` proves Eq. (43), the corrected Eq. (44), Eq. (46), Eq. (47),
  and Eq. (48).
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SovietLean.Umov1874

/-! ### Partial derivatives, divergence, and curl in `(x, y, z, t)` -/

/-- Partial derivative with respect to `x` of a space-time scalar field `f(x, y, z, t)`. -/
noncomputable def partialX (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun x' ↦ f x' y z t) x

/-- Partial derivative with respect to `y` of a space-time scalar field `f(x, y, z, t)`. -/
noncomputable def partialY (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun y' ↦ f x y' z t) y

/-- Partial derivative with respect to `z` of a space-time scalar field `f(x, y, z, t)`. -/
noncomputable def partialZ (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun z' ↦ f x y z' t) z

/-- Partial derivative with respect to `t` of a space-time scalar field `f(x, y, z, t)`. -/
noncomputable def partialT (f : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  deriv (fun t' ↦ f x y z t') t

/-- Spatial divergence `∇ · S = ∂_x S_x + ∂_y S_y + ∂_z S_z` of a 3D vector field at `(x,y,z,t)`. -/
noncomputable def div3 (Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialX Sx x y z t + partialY Sy x y z t + partialZ Sz x y z t

/-- First component of the spatial curl `(∇ × A)_x = ∂_y A_z - ∂_z A_y`. -/
noncomputable def curlX (Ay Az : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialY Az x y z t - partialZ Ay x y z t

/-- Second component of the spatial curl `(∇ × A)_y = ∂_z A_x - ∂_x A_z`. -/
noncomputable def curlY (Ax Az : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialZ Ax x y z t - partialX Az x y z t

/-- Third component of the spatial curl `(∇ × A)_z = ∂_x A_y - ∂_y A_x`. -/
noncomputable def curlZ (Ax Ay : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialX Ay x y z t - partialY Ax x y z t

/-! ### Section 1: Umov's Local Energy Continuity Equations (Eqs. I, I bis, Remark 1) -/

/-- Local energy balance with source/sink density `Q`:
`∂_t J + ∂_x S_x + ∂_y S_y + ∂_z S_z = Q`. -/
def energyBalance (J Sx Sy Sz Q : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  partialT J x y z t + div3 Sx Sy Sz x y z t = Q x y z t

/-- Umov's fundamental local energy continuity equation, §1, Eq. (I):
`∂_t J + ∂_x S_x + ∂_y S_y + ∂_z S_z = 0`. -/
def energyContinuity (J Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : Prop :=
  energyBalance J Sx Sy Sz (fun _ _ _ _ ↦ 0) x y z t

/-- Material derivative of `J` along the energy velocity `(ex, ey, ez)`:
`DJ/Dt = ∂_t J + e_x ∂_x J + e_y ∂_y J + e_z ∂_z J`. -/
noncomputable def materialDerivT (J ex ey ez : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  partialT J x y z t + ex x y z t * partialX J x y z t +
    ey x y z t * partialY J x y z t + ez x y z t * partialZ J x y z t

/-- §1, Eq. (I bis) (p. 419): where `J ≠ 0`, Umov's continuity equation (I)
`∂_t J + ∇ · (J e) = 0` is equivalent to `(1/J) DJ/Dt + ∇ · e = 0`. -/
theorem eqIbis_iff_eqI {J ex ey ez : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hJ : J x y z t ≠ 0)
    (hJx : DifferentiableAt ℝ (fun x' ↦ J x' y z t) x)
    (hJy : DifferentiableAt ℝ (fun y' ↦ J x y' z t) y)
    (hJz : DifferentiableAt ℝ (fun z' ↦ J x y z' t) z)
    (hex : DifferentiableAt ℝ (fun x' ↦ ex x' y z t) x)
    (hey : DifferentiableAt ℝ (fun y' ↦ ey x y' z t) y)
    (hez : DifferentiableAt ℝ (fun z' ↦ ez x y z' t) z) :
    energyContinuity J
      (fun x' y' z' t' ↦ J x' y' z' t' * ex x' y' z' t')
      (fun x' y' z' t' ↦ J x' y' z' t' * ey x' y' z' t')
      (fun x' y' z' t' ↦ J x' y' z' t' * ez x' y' z' t') x y z t ↔
    (1 / J x y z t) * materialDerivT J ex ey ez x y z t + div3 ex ey ez x y z t = 0 := by
  have hx : partialX (fun x' y' z' t' ↦ J x' y' z' t' * ex x' y' z' t') x y z t =
      partialX J x y z t * ex x y z t + J x y z t * partialX ex x y z t :=
    (hJx.hasDerivAt.mul hex.hasDerivAt).deriv
  have hy : partialY (fun x' y' z' t' ↦ J x' y' z' t' * ey x' y' z' t') x y z t =
      partialY J x y z t * ey x y z t + J x y z t * partialY ey x y z t :=
    (hJy.hasDerivAt.mul hey.hasDerivAt).deriv
  have hz : partialZ (fun x' y' z' t' ↦ J x' y' z' t' * ez x' y' z' t') x y z t =
      partialZ J x y z t * ez x y z t + J x y z t * partialZ ez x y z t :=
    (hJz.hasDerivAt.mul hez.hasDerivAt).deriv
  unfold energyContinuity energyBalance div3 materialDerivT
  rw [hx, hy, hz]
  constructor
  · intro h
    field_simp
    linear_combination h
  · intro h
    field_simp at h
    linear_combination h

/-- Remark 1, Eq. (1) (p. 430) & §1, Eq. (I): defining the Umov energy velocity
`v_E = S / J` on a neighborhood where `J ≠ 0`, the transport flux `J · v_E` satisfies the
continuity equation `∂_t J + ∇ · (J v_E) = 0` whenever `∂_t J + ∇ · S = 0`. -/
theorem energy_velocity_transport {J Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hJx : ∀ᶠ x' in 𝓝 x, J x' y z t ≠ 0)
    (hJy : ∀ᶠ y' in 𝓝 y, J x y' z t ≠ 0)
    (hJz : ∀ᶠ z' in 𝓝 z, J x y z' t ≠ 0)
    (hcont : energyContinuity J Sx Sy Sz x y z t) :
    energyContinuity J
      (fun x' y' z' t' ↦ J x' y' z' t' * (Sx x' y' z' t' / J x' y' z' t'))
      (fun x' y' z' t' ↦ J x' y' z' t' * (Sy x' y' z' t' / J x' y' z' t'))
      (fun x' y' z' t' ↦ J x' y' z' t' * (Sz x' y' z' t' / J x' y' z' t')) x y z t := by
  have hx : partialX (fun x' y' z' t' ↦ J x' y' z' t' * (Sx x' y' z' t' / J x' y' z' t')) x y z t =
      partialX Sx x y z t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hJx] with x' hne
    exact mul_div_cancel₀ _ hne
  have hy : partialY (fun x' y' z' t' ↦ J x' y' z' t' * (Sy x' y' z' t' / J x' y' z' t')) x y z t =
      partialY Sy x y z t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hJy] with y' hne
    exact mul_div_cancel₀ _ hne
  have hz : partialZ (fun x' y' z' t' ↦ J x' y' z' t' * (Sz x' y' z' t' / J x' y' z' t')) x y z t =
      partialZ Sz x y z t := by
    apply Filter.EventuallyEq.deriv_eq
    filter_upwards [hJz] with z' hne
    exact mul_div_cancel₀ _ hne
  unfold energyContinuity energyBalance div3 at hcont ⊢
  rw [hx, hy, hz]
  exact hcont

/-! ### Section 2: 3D Box Divergence Theorem and Integral Energy Balance (Eqs. 2–3) -/

/-- Total energy contained in the 3D box `[a₁, b₁] × [a₂, b₂] × [a₃, b₃]` at time `t`. -/
noncomputable def boxEnergy (J : ℝ → ℝ → ℝ → ℝ → ℝ)
    (a₁ b₁ a₂ b₂ a₃ b₃ t : ℝ) : ℝ :=
  ∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, J x y z t

/-- Outward normal energy flux `∬_{∂Ω} S · n dA` across the six faces of the box
`Ω = [a₁, b₁] × [a₂, b₂] × [a₃, b₃]` at time `t`. -/
noncomputable def boxSurfaceFlux (Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ)
    (a₁ b₁ a₂ b₂ a₃ b₃ t : ℝ) : ℝ :=
  (∫ y in a₂..b₂, ∫ z in a₃..b₃, (Sx b₁ y z t - Sx a₁ y z t)) +
  (∫ x in a₁..b₁, ∫ z in a₃..b₃, (Sy x b₂ z t - Sy x a₂ z t)) +
  (∫ x in a₁..b₁, ∫ y in a₂..b₂, (Sz x y b₃ t - Sz x y a₃ t))

private lemma continuousOn_box2_integrableOn {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hab : a ≤ b) (hcd : c ≤ d)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    IntegrableOn f.uncurry (uIoc a b ×ˢ uIoc c d) := by
  have hsub : uIoc a b ×ˢ uIoc c d ⊆ Icc a b ×ˢ Icc c d := by
    rw [uIoc_of_le hab, uIoc_of_le hcd]
    exact prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hsub

private lemma intervalIntegral_continuousOn_param {f : ℝ → ℝ → ℝ} {a b c d : ℝ}
    (hcd : c ≤ d)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc a b ×ˢ Icc c d)) :
    ContinuousOn (fun x ↦ ∫ y in c..d, f x y) (Icc a b) := by
  intro x hx
  refine ContinuousWithinAt.congr_of_eventuallyEq (f := fun x ↦ ∫ y in Icc c d, f x y) ?_ ?_ ?_
  · obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hf
    have hbound : ∀ x' ∈ Icc a b, ∀ᵐ y ∂(volume.restrict (Icc c d)), ‖f x' y‖ ≤ M := by
      intro x' hx'
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      exact hM (x', y) ⟨hx', hy⟩
    have hmeas : ∀ x' ∈ Icc a b,
        AEStronglyMeasurable (fun y ↦ f x' y) (volume.restrict (Icc c d)) := by
      intro x' hx'
      have hc' : ContinuousOn (fun y ↦ f x' y) (Icc c d) :=
        hf.comp ((continuousOn_const (c := x')).prodMk continuousOn_id) (fun y hy ↦ ⟨hx', hy⟩)
      exact hc'.aestronglyMeasurable measurableSet_Icc
    have hlim : ∀ᵐ y ∂(volume.restrict (Icc c d)),
        ContinuousWithinAt (fun x' ↦ f x' y) (Icc a b) x := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with y hy
      have hc' : ContinuousOn (fun x' ↦ f x' y) (Icc a b) :=
        hf.comp (continuousOn_id.prodMk (continuousOn_const (c := y))) (fun x' hx' ↦ ⟨hx', hy⟩)
      exact hc' x hx
    exact continuousWithinAt_of_dominated
      (Filter.eventually_of_mem self_mem_nhdsWithin hmeas)
      (Filter.eventually_of_mem self_mem_nhdsWithin hbound)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hlim
  · filter_upwards [self_mem_nhdsWithin] with x' _
    rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]
  · rw [intervalIntegral.integral_of_le hcd, integral_Icc_eq_integral_Ioc]

private lemma intervalIntegral_continuousOn_3d_z {f : ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₃ : a₃ ≤ b₃)
    (hf : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃)) :
    ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in a₃..b₃, f p.1 p.2 z) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := by
  intro p hp
  refine ContinuousWithinAt.congr_of_eventuallyEq
    (f := fun q : ℝ × ℝ ↦ ∫ z in Icc a₃ b₃, f q.1 q.2 z) ?_ ?_ ?_
  · obtain ⟨M, hM⟩ :=
      ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).exists_bound_of_continuousOn hf
    have hbound : ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
        ∀ᵐ z ∂(volume.restrict (Icc a₃ b₃)), ‖f q.1 q.2 z‖ ≤ M := by
      intro q hq
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      exact hM (q, z) ⟨hq, hz⟩
    have hmeas : ∀ q ∈ Icc a₁ b₁ ×ˢ Icc a₂ b₂,
        AEStronglyMeasurable (fun z ↦ f q.1 q.2 z) (volume.restrict (Icc a₃ b₃)) := by
      intro q hq
      have hc' : ContinuousOn (fun z ↦ f q.1 q.2 z) (Icc a₃ b₃) :=
        hf.comp ((continuousOn_const (c := q)).prodMk continuousOn_id) (fun z hz ↦ ⟨hq, hz⟩)
      exact hc'.aestronglyMeasurable measurableSet_Icc
    have hlim : ∀ᵐ z ∂(volume.restrict (Icc a₃ b₃)),
        ContinuousWithinAt (fun q : ℝ × ℝ ↦ f q.1 q.2 z) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) p := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with z hz
      have hc' : ContinuousOn (fun q : ℝ × ℝ ↦ f q.1 q.2 z) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
        hf.comp (continuousOn_id.prodMk (continuousOn_const (c := z))) (fun q hq ↦ ⟨hq, hz⟩)
      exact hc' p hp
    exact continuousWithinAt_of_dominated
      (Filter.eventually_of_mem self_mem_nhdsWithin hmeas)
      (Filter.eventually_of_mem self_mem_nhdsWithin hbound)
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hlim
  · filter_upwards [self_mem_nhdsWithin] with q _
    rw [intervalIntegral.integral_of_le h₃, integral_Icc_eq_integral_Ioc]
  · rw [intervalIntegral.integral_of_le h₃, integral_Icc_eq_integral_Ioc]

private lemma box_integral_deriv_z {Sz Sz' : ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (hSz' : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ Sz' p.1.1 p.1.2 p.2)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hderiv : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      HasDerivAt (fun z' ↦ Sz x y z') (Sz' x y z) z) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, Sz' x y z =
      ∫ x in a₁..b₁, ∫ y in a₂..b₂, (Sz x y b₃ - Sz x y a₃) := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le h₁] at hx
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le h₂] at hy
  have hc : ContinuousOn (fun z ↦ Sz' x y z) (Icc a₃ b₃) :=
    hSz'.comp ((continuousOn_const (c := (x, y))).prodMk continuousOn_id)
      (fun z hz ↦ ⟨⟨hx, hy⟩, hz⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z hz ↦ hderiv x hx y hy z (by rwa [uIcc_of_le h₃] at hz))
    (hc.intervalIntegrable_of_Icc h₃)

private lemma box_integral_deriv_y {Sy Sy' : ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (hSy' : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ Sy' p.1.1 p.1.2 p.2)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hderiv : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      HasDerivAt (fun y' ↦ Sy x y' z) (Sy' x y z) y) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, Sy' x y z =
      ∫ x in a₁..b₁, ∫ z in a₃..b₃, (Sy x b₂ z - Sy x a₂ z) := by
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le h₁] at hx
  have hcont_yz : ContinuousOn (fun p : ℝ × ℝ ↦ Sy' x p.1 p.2) (Icc a₂ b₂ ×ˢ Icc a₃ b₃) :=
    hSy'.comp (((continuousOn_const (c := x)).prodMk continuousOn_fst).prodMk continuousOn_snd)
      (fun p hp ↦ ⟨⟨hx, hp.1⟩, hp.2⟩)
  rw [intervalIntegral_intervalIntegral_swap (continuousOn_box2_integrableOn h₂ h₃ hcont_yz)]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le h₃] at hz
  have hc : ContinuousOn (fun y ↦ Sy' x y z) (Icc a₂ b₂) :=
    hcont_yz.comp (continuousOn_id.prodMk (continuousOn_const (c := z))) (fun y hy ↦ ⟨hy, hz⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y hy ↦ hderiv x hx y (by rwa [uIcc_of_le h₂] at hy) z hz)
    (hc.intervalIntegrable_of_Icc h₂)

private lemma box_integral_deriv_x {Sx Sx' : ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (hSx' : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ Sx' p.1.1 p.1.2 p.2)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hderiv : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      HasDerivAt (fun x' ↦ Sx x' y z) (Sx' x y z) x) :
    ∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, Sx' x y z =
      ∫ y in a₂..b₂, ∫ z in a₃..b₃, (Sx b₁ y z - Sx a₁ y z) := by
  have hcont_xy : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in a₃..b₃, Sx' p.1 p.2 z)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) :=
    intervalIntegral_continuousOn_3d_z h₃ hSx'
  rw [intervalIntegral_intervalIntegral_swap (continuousOn_box2_integrableOn h₁ h₂ hcont_xy)]
  refine intervalIntegral.integral_congr fun y hy ↦ ?_
  rw [uIcc_of_le h₂] at hy
  have hcont_xz : ContinuousOn (fun p : ℝ × ℝ ↦ Sx' p.1 y p.2) (Icc a₁ b₁ ×ˢ Icc a₃ b₃) :=
    hSx'.comp ((continuousOn_fst.prodMk (continuousOn_const (c := y))).prodMk continuousOn_snd)
      (fun p hp ↦ ⟨⟨hp.1, hy⟩, hp.2⟩)
  rw [intervalIntegral_intervalIntegral_swap (continuousOn_box2_integrableOn h₁ h₃ hcont_xz)]
  refine intervalIntegral.integral_congr fun z hz ↦ ?_
  rw [uIcc_of_le h₃] at hz
  have hc : ContinuousOn (fun x ↦ Sx' x y z) (Icc a₁ b₁) :=
    hcont_xz.comp (continuousOn_id.prodMk (continuousOn_const (c := z))) (fun x hx ↦ ⟨hx, hz⟩)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x hx ↦ hderiv x (by rwa [uIcc_of_le h₁] at hx) y hy z hz)
    (hc.intervalIntegrable_of_Icc h₁)

private lemma box_integral_add {f g : ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (hf : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ f p.1.1 p.1.2 p.2)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hg : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ g p.1.1 p.1.2 p.2)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃)) :
    (∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, (f x y z + g x y z)) =
      (∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, f x y z) +
      (∫ x in a₁..b₁, ∫ y in a₂..b₂, ∫ z in a₃..b₃, g x y z) := by
  have hf_xy : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in a₃..b₃, f p.1 p.2 z)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := intervalIntegral_continuousOn_3d_z h₃ hf
  have hg_xy : ContinuousOn (fun p : ℝ × ℝ ↦ ∫ z in a₃..b₃, g p.1 p.2 z)
      (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := intervalIntegral_continuousOn_3d_z h₃ hg
  have h1 : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      ∫ z in a₃..b₃, (f x y z + g x y z) =
        (∫ z in a₃..b₃, f x y z) + (∫ z in a₃..b₃, g x y z) := by
    intro x hx y hy
    have hfz : ContinuousOn (fun z ↦ f x y z) (Icc a₃ b₃) :=
      hf.comp ((continuousOn_const (c := (x, y))).prodMk continuousOn_id)
        (fun z hz ↦ ⟨⟨hx, hy⟩, hz⟩)
    have hgz : ContinuousOn (fun z ↦ g x y z) (Icc a₃ b₃) :=
      hg.comp ((continuousOn_const (c := (x, y))).prodMk continuousOn_id)
        (fun z hz ↦ ⟨⟨hx, hy⟩, hz⟩)
    exact intervalIntegral.integral_add
      (hfz.intervalIntegrable_of_Icc h₃) (hgz.intervalIntegrable_of_Icc h₃)
  have h2 : ∀ x ∈ Icc a₁ b₁,
      (∫ y in a₂..b₂, ∫ z in a₃..b₃, (f x y z + g x y z)) =
        (∫ y in a₂..b₂, ∫ z in a₃..b₃, f x y z) + (∫ y in a₂..b₂, ∫ z in a₃..b₃, g x y z) := by
    intro x hx
    rw [intervalIntegral.integral_congr fun y hy ↦ h1 x hx y (by rwa [uIcc_of_le h₂] at hy)]
    have hfy : ContinuousOn (fun y ↦ ∫ z in a₃..b₃, f x y z) (Icc a₂ b₂) :=
      hf_xy.comp ((continuousOn_const (c := x)).prodMk continuousOn_id) (fun y hy ↦ ⟨hx, hy⟩)
    have hgy : ContinuousOn (fun y ↦ ∫ z in a₃..b₃, g x y z) (Icc a₂ b₂) :=
      hg_xy.comp ((continuousOn_const (c := x)).prodMk continuousOn_id) (fun y hy ↦ ⟨hx, hy⟩)
    exact intervalIntegral.integral_add
      (hfy.intervalIntegrable_of_Icc h₂) (hgy.intervalIntegrable_of_Icc h₂)
  rw [intervalIntegral.integral_congr fun x hx ↦ h2 x (by rwa [uIcc_of_le h₁] at hx)]
  have hfx : ContinuousOn (fun x ↦ ∫ y in a₂..b₂, ∫ z in a₃..b₃, f x y z) (Icc a₁ b₁) :=
    intervalIntegral_continuousOn_param h₂ hf_xy
  have hgx : ContinuousOn (fun x ↦ ∫ y in a₂..b₂, ∫ z in a₃..b₃, g x y z) (Icc a₁ b₁) :=
    intervalIntegral_continuousOn_param h₂ hg_xy
  exact intervalIntegral.integral_add
    (hfx.intervalIntegrable_of_Icc h₁) (hgx.intervalIntegrable_of_Icc h₁)

/-- §2, Eqs. (2)–(3) (pp. 419–420): 3D divergence theorem on a rectangular box
`Ω = [a₁, b₁] × [a₂, b₂] × [a₃, b₃]`. The volume integral of `∇ · S` equals the outward
normal surface flux `∬_{∂Ω} S · n dA` across the six faces of `Ω`. -/
theorem divergence_theorem_box {Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ t : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃)
    (hSx : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialX Sx p.1.1 p.1.2 p.2 t)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hSy : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialY Sy p.1.1 p.1.2 p.2 t)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hSz : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialZ Sz p.1.1 p.1.2 p.2 t)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hdSx : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun x' ↦ Sx x' y z t) x)
    (hdSy : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun y' ↦ Sy x y' z t) y)
    (hdSz : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun z' ↦ Sz x y z' t) z) :
    boxEnergy (div3 Sx Sy Sz) a₁ b₁ a₂ b₂ a₃ b₃ t =
      boxSurfaceFlux Sx Sy Sz a₁ b₁ a₂ b₂ a₃ b₃ t := by
  unfold boxEnergy div3 boxSurfaceFlux
  rw [box_integral_add h₁ h₂ h₃ (hSx.add hSy) hSz]
  rw [box_integral_add h₁ h₂ h₃ hSx hSy]
  have hx := box_integral_deriv_x (Sx := fun x y z ↦ Sx x y z t)
    (Sx' := fun x y z ↦ partialX Sx x y z t) h₁ h₂ h₃ hSx
    (fun x hx y hy z hz ↦ (hdSx x hx y hy z hz).hasDerivAt)
  have hy := box_integral_deriv_y (Sy := fun x y z ↦ Sy x y z t)
    (Sy' := fun x y z ↦ partialY Sy x y z t) h₁ h₂ h₃ hSy
    (fun x hx y hy z hz ↦ (hdSy x hx y hy z hz).hasDerivAt)
  have hz := box_integral_deriv_z (Sz := fun x y z ↦ Sz x y z t)
    (Sz' := fun x y z ↦ partialZ Sz x y z t) h₁ h₂ h₃ hSz
    (fun x hx y hy z hz ↦ (hdSz x hx y hy z hz).hasDerivAt)
  rw [hx, hy, hz]

private lemma hasDerivAt_intervalIntegral_of_bound {F F' : ℝ → ℝ → ℝ} {a b t₀ δ M : ℝ}
    (hab : a ≤ b) (hδ : 0 < δ)
    (hF_cont : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ContinuousOn (F t) (Icc a b))
    (hF'_cont : ContinuousOn (F' t₀) (Icc a b))
    (hbound : ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), ∀ x ∈ Icc a b, ‖F' t x‖ ≤ M)
    (hdiff : ∀ x ∈ Icc a b, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ F s x) (F' t x) t) :
    HasDerivAt (fun t ↦ ∫ x in a..b, F t x) (∫ x in a..b, F' t₀ x) t₀ := by
  have ht₀ : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hs : Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hsub : uIoc a b ⊆ Icc a b := by
    rw [uIoc_of_le hab]; exact Ioc_subset_Icc_self
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun _ ↦ M) hs ?_ ?_ ?_ ?_ intervalIntegrable_const ?_).2
  · filter_upwards [hs] with t ht
    exact ((hF_cont t ht).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact (hF_cont t₀ ht₀).intervalIntegrable_of_Icc hab
  · exact (hF'_cont.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun x hx t ht ↦ hbound t ht x (hsub hx)
  · exact Eventually.of_forall fun x hx t ht ↦ hdiff x (hsub hx) t ht

private lemma hasDerivAt_boxEnergy {J : ℝ → ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ t₀ δ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (hδ : 0 < δ)
    (hJ : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ J p.1.1.1 p.1.1.2 p.1.2 p.2)
      (((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hJt : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ partialT J p.1.1.1 p.1.1.2 p.1.2 p.2)
      (((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hdiff : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), DifferentiableAt ℝ (fun s ↦ J x y z s) t) :
    HasDerivAt (boxEnergy J a₁ b₁ a₂ b₂ a₃ b₃)
      (boxEnergy (partialT J) a₁ b₁ a₂ b₂ a₃ b₃ t₀) t₀ := by
  have hcomp : IsCompact (((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hJt
  set M' := max M 0
  have hM' : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ‖partialT J x y z t‖ ≤ M' := fun x hx y hy z hz t ht ↦
    (hM (((x, y), z), t) ⟨⟨⟨hx, hy⟩, hz⟩, ht⟩).trans (le_max_left M 0)
  have hJ_slice : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ J p.1.1 p.1.2 p.2 t)
        ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) := fun t ht ↦
    hJ.comp (continuousOn_id.prodMk (continuousOn_const (c := t))) (fun p hp ↦ ⟨hp, ht⟩)
  have hJt_slice : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ),
      ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialT J p.1.1 p.1.2 p.2 t)
        ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) := fun t ht ↦
    hJt.comp (continuousOn_id.prodMk (continuousOn_const (c := t))) (fun p hp ↦ ⟨hp, ht⟩)
  -- Step 1: differentiate the innermost z-integral
  have hderiv_z : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ ∫ z in a₃..b₃, J x y z s) (∫ z in a₃..b₃, partialT J x y z t) t := by
    intro x hx y hy t ht
    have hδ' : 0 < min (t - (t₀ - δ)) ((t₀ + δ) - t) :=
      lt_min (by linarith [ht.1]) (by linarith [ht.2])
    set δ' := min (t - (t₀ - δ)) ((t₀ + δ) - t)
    have hsub_t : ∀ s ∈ Ioo (t - δ') (t + δ'), s ∈ Ioo (t₀ - δ) (t₀ + δ) := fun s hs ↦
      ⟨by linarith [hs.1, min_le_left (t - (t₀ - δ)) ((t₀ + δ) - t)],
       by linarith [hs.2, min_le_right (t - (t₀ - δ)) ((t₀ + δ) - t)]⟩
    refine hasDerivAt_intervalIntegral_of_bound
      (F := fun s z ↦ J x y z s) (F' := fun s z ↦ partialT J x y z s)
      (t₀ := t) (δ := δ') (M := M') h₃ hδ' ?_ ?_ ?_ ?_
    · intro s hs
      exact (hJ_slice s (Ioo_subset_Icc_self (hsub_t s hs))).comp
        ((continuousOn_const (c := (x, y))).prodMk continuousOn_id) (fun z hz ↦ ⟨⟨hx, hy⟩, hz⟩)
    · exact (hJt_slice t (Ioo_subset_Icc_self ht)).comp
        ((continuousOn_const (c := (x, y))).prodMk continuousOn_id) (fun z hz ↦ ⟨⟨hx, hy⟩, hz⟩)
    · intro s hs z hz
      exact hM' x hx y hy z hz s (Ioo_subset_Icc_self (hsub_t s hs))
    · intro z hz s hs
      exact (hdiff x hx y hy z hz s (hsub_t s hs)).hasDerivAt
  -- Step 2: differentiate the middle y-integral
  have hderiv_y : ∀ x ∈ Icc a₁ b₁, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ ∫ y in a₂..b₂, ∫ z in a₃..b₃, J x y z s)
        (∫ y in a₂..b₂, ∫ z in a₃..b₃, partialT J x y z t) t := by
    intro x hx t ht
    have hδ' : 0 < min (t - (t₀ - δ)) ((t₀ + δ) - t) :=
      lt_min (by linarith [ht.1]) (by linarith [ht.2])
    set δ' := min (t - (t₀ - δ)) ((t₀ + δ) - t)
    have hsub_t : ∀ s ∈ Ioo (t - δ') (t + δ'), s ∈ Ioo (t₀ - δ) (t₀ + δ) := fun s hs ↦
      ⟨by linarith [hs.1, min_le_left (t - (t₀ - δ)) ((t₀ + δ) - t)],
       by linarith [hs.2, min_le_right (t - (t₀ - δ)) ((t₀ + δ) - t)]⟩
    refine hasDerivAt_intervalIntegral_of_bound
      (F := fun s y ↦ ∫ z in a₃..b₃, J x y z s)
      (F' := fun s y ↦ ∫ z in a₃..b₃, partialT J x y z s)
      (t₀ := t) (δ := δ') (M := M' * |b₃ - a₃|) h₂ hδ' ?_ ?_ ?_ ?_
    · intro s hs
      exact (intervalIntegral_continuousOn_3d_z (f := fun x y z ↦ J x y z s) h₃
        (hJ_slice s (Ioo_subset_Icc_self (hsub_t s hs)))).comp
        ((continuousOn_const (c := x)).prodMk continuousOn_id) (fun y hy ↦ ⟨hx, hy⟩)
    · exact (intervalIntegral_continuousOn_3d_z (f := fun x y z ↦ partialT J x y z t) h₃
        (hJt_slice t (Ioo_subset_Icc_self ht))).comp
        ((continuousOn_const (c := x)).prodMk continuousOn_id) (fun y hy ↦ ⟨hx, hy⟩)
    · intro s hs y hy
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
      rw [uIoc_of_le h₃] at hz
      exact hM' x hx y hy z (Ioc_subset_Icc_self hz) s (Ioo_subset_Icc_self (hsub_t s hs))
    · intro y hy s hs
      exact hderiv_z x hx y hy s (hsub_t s hs)
  -- Step 3: differentiate the outer x-integral at t₀
  unfold boxEnergy
  refine hasDerivAt_intervalIntegral_of_bound
    (F := fun s x ↦ ∫ y in a₂..b₂, ∫ z in a₃..b₃, J x y z s)
    (F' := fun s x ↦ ∫ y in a₂..b₂, ∫ z in a₃..b₃, partialT J x y z s)
    (t₀ := t₀) (δ := δ) (M := M' * |b₃ - a₃| * |b₂ - a₂|) h₁ hδ ?_ ?_ ?_ ?_
  · intro s hs
    exact intervalIntegral_continuousOn_param h₂
      (intervalIntegral_continuousOn_3d_z (f := fun x y z ↦ J x y z s) h₃
        (hJ_slice s (Ioo_subset_Icc_self hs)))
  · exact intervalIntegral_continuousOn_param h₂
      (intervalIntegral_continuousOn_3d_z (f := fun x y z ↦ partialT J x y z t₀) h₃
        (hJt_slice t₀ ⟨by linarith, by linarith⟩))
  · intro s hs x hx
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
    rw [uIoc_of_le h₂] at hy
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun z hz ↦ ?_
    rw [uIoc_of_le h₃] at hz
    exact hM' x hx y (Ioc_subset_Icc_self hy) z (Ioc_subset_Icc_self hz) s (Ioo_subset_Icc_self hs)
  · intro x hx s hs
    exact hderiv_y x hx s hs

/-- §2, Eqs. (2)–(3) (pp. 419–420): Umov's integral energy balance law on a 3D box
`Ω = [a₁, b₁] × [a₂, b₂] × [a₃, b₃]`. If `∂_t J + ∇ · S = 0` on `Ω` at time `t₀`, then
`(d/dt) ∭_Ω J dx dy dz = -∬_{∂Ω} S · n dA`. -/
theorem integral_energy_balance_box {J Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ t₀ δ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (hδ : 0 < δ)
    (hJ : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ J p.1.1.1 p.1.1.2 p.1.2 p.2)
      (((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hJt : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ partialT J p.1.1.1 p.1.1.2 p.1.2 p.2)
      (((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hdiffJ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ), DifferentiableAt ℝ (fun s ↦ J x y z s) t)
    (hSx : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialX Sx p.1.1 p.1.2 p.2 t₀)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hSy : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialY Sy p.1.1 p.1.2 p.2 t₀)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hSz : ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialZ Sz p.1.1 p.1.2 p.2 t₀)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hdSx : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun x' ↦ Sx x' y z t₀) x)
    (hdSy : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun y' ↦ Sy x y' z t₀) y)
    (hdSz : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun z' ↦ Sz x y z' t₀) z)
    (hcont : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      energyContinuity J Sx Sy Sz x y z t₀) :
    HasDerivAt (boxEnergy J a₁ b₁ a₂ b₂ a₃ b₃)
      (-(boxSurfaceFlux Sx Sy Sz a₁ b₁ a₂ b₂ a₃ b₃ t₀)) t₀ := by
  have hdt := hasDerivAt_boxEnergy h₁ h₂ h₃ hδ hJ hJt hdiffJ
  have hdiv := divergence_theorem_box h₁ h₂ h₃ hSx hSy hSz hdSx hdSy hdSz
  have heq : boxEnergy (partialT J) a₁ b₁ a₂ b₂ a₃ b₃ t₀ =
      -(boxEnergy (div3 Sx Sy Sz) a₁ b₁ a₂ b₂ a₃ b₃ t₀) := by
    unfold boxEnergy
    simp_rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le h₁] at hx
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le h₂] at hy
    refine intervalIntegral.integral_congr fun z hz ↦ ?_
    rw [uIcc_of_le h₃] at hz
    have hc := hcont x hx y hy z hz
    unfold energyContinuity energyBalance at hc
    linarith
  rw [heq, hdiv] at hdt
  exact hdt

/-- §2, Eqs. (2)–(3) (pp. 419–420): Total energy conservation in a closed box `Ω`.
If `∂_t J + ∇ · S = 0` in `Ω` and the normal energy flux vanishes on all six faces of `∂Ω`
throughout `[t₀, t₁]`, then `∭_Ω J(x,y,z,t) dx dy dz` is constant for all `t ∈ [t₀, t₁]`. -/
theorem total_energy_conservation_box {J Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ}
    {a₁ b₁ a₂ b₂ a₃ b₃ t₀ t₁ δ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂) (h₃ : a₃ ≤ b₃) (hδ : 0 < δ)
    (hJ : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ J p.1.1.1 p.1.1.2 p.1.2 p.2)
      (((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) ×ˢ Icc (t₀ - δ) (t₁ + δ)))
    (hJt : ContinuousOn (fun p : ((ℝ × ℝ) × ℝ) × ℝ ↦ partialT J p.1.1.1 p.1.1.2 p.1.2 p.2)
      (((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃) ×ˢ Icc (t₀ - δ) (t₁ + δ)))
    (hdiffJ : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      ∀ t ∈ Ioo (t₀ - δ) (t₁ + δ), DifferentiableAt ℝ (fun s ↦ J x y z s) t)
    (hSx : ∀ t ∈ Icc t₀ t₁, ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialX Sx p.1.1 p.1.2 p.2 t)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hSy : ∀ t ∈ Icc t₀ t₁, ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialY Sy p.1.1 p.1.2 p.2 t)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hSz : ∀ t ∈ Icc t₀ t₁, ContinuousOn (fun p : (ℝ × ℝ) × ℝ ↦ partialZ Sz p.1.1 p.1.2 p.2 t)
      ((Icc a₁ b₁ ×ˢ Icc a₂ b₂) ×ˢ Icc a₃ b₃))
    (hdSx : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun x' ↦ Sx x' y z t) x)
    (hdSy : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun y' ↦ Sy x y' z t) y)
    (hdSz : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      DifferentiableAt ℝ (fun z' ↦ Sz x y z' t) z)
    (hcont : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      energyContinuity J Sx Sy Sz x y z t)
    (hbcX : ∀ t ∈ Icc t₀ t₁, ∀ y ∈ Icc a₂ b₂, ∀ z ∈ Icc a₃ b₃,
      Sx a₁ y z t = 0 ∧ Sx b₁ y z t = 0)
    (hbcY : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a₁ b₁, ∀ z ∈ Icc a₃ b₃,
      Sy x a₂ z t = 0 ∧ Sy x b₂ z t = 0)
    (hbcZ : ∀ t ∈ Icc t₀ t₁, ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂,
      Sz x y a₃ t = 0 ∧ Sz x y b₃ t = 0) :
    ∀ t ∈ Icc t₀ t₁, boxEnergy J a₁ b₁ a₂ b₂ a₃ b₃ t = boxEnergy J a₁ b₁ a₂ b₂ a₃ b₃ t₀ := by
  have hd : ∀ t ∈ Icc t₀ t₁, HasDerivAt (boxEnergy J a₁ b₁ a₂ b₂ a₃ b₃) 0 t := by
    intro t ht
    have hsub : Icc (t - δ) (t + δ) ⊆ Icc (t₀ - δ) (t₁ + δ) :=
      fun s hs ↦ ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have hsub_oo : ∀ s ∈ Ioo (t - δ) (t + δ), s ∈ Ioo (t₀ - δ) (t₁ + δ) :=
      fun s hs ↦ ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have hbal := integral_energy_balance_box h₁ h₂ h₃ hδ
      (hJ.mono (prod_mono Subset.rfl hsub))
      (hJt.mono (prod_mono Subset.rfl hsub))
      (fun x hx y hy z hz s hs ↦ hdiffJ x hx y hy z hz s (hsub_oo s hs))
      (hSx t ht) (hSy t ht) (hSz t ht)
      (hdSx t ht) (hdSy t ht) (hdSz t ht) (hcont t ht)
    have hflux0 : boxSurfaceFlux Sx Sy Sz a₁ b₁ a₂ b₂ a₃ b₃ t = 0 := by
      unfold boxSurfaceFlux
      have hfx : ∫ y in a₂..b₂, ∫ z in a₃..b₃, (Sx b₁ y z t - Sx a₁ y z t) = 0 := by
        calc ∫ y in a₂..b₂, ∫ z in a₃..b₃, (Sx b₁ y z t - Sx a₁ y z t)
            = ∫ _y in a₂..b₂, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun y hy ↦ ?_
              rw [uIcc_of_le h₂] at hy
              calc ∫ z in a₃..b₃, (Sx b₁ y z t - Sx a₁ y z t)
                  = ∫ _z in a₃..b₃, (0 : ℝ) := by
                    refine intervalIntegral.integral_congr fun z hz ↦ ?_
                    rw [uIcc_of_le h₃] at hz
                    rcases hbcX t ht y hy z hz with ⟨ha, hb⟩
                    rw [ha, hb, sub_self]
                _ = 0 := intervalIntegral.integral_zero
          _ = 0 := intervalIntegral.integral_zero
      have hfy : ∫ x in a₁..b₁, ∫ z in a₃..b₃, (Sy x b₂ z t - Sy x a₂ z t) = 0 := by
        calc ∫ x in a₁..b₁, ∫ z in a₃..b₃, (Sy x b₂ z t - Sy x a₂ z t)
            = ∫ _x in a₁..b₁, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun x hx ↦ ?_
              rw [uIcc_of_le h₁] at hx
              calc ∫ z in a₃..b₃, (Sy x b₂ z t - Sy x a₂ z t)
                  = ∫ _z in a₃..b₃, (0 : ℝ) := by
                    refine intervalIntegral.integral_congr fun z hz ↦ ?_
                    rw [uIcc_of_le h₃] at hz
                    rcases hbcY t ht x hx z hz with ⟨ha, hb⟩
                    rw [ha, hb, sub_self]
                _ = 0 := intervalIntegral.integral_zero
          _ = 0 := intervalIntegral.integral_zero
      have hfz : ∫ x in a₁..b₁, ∫ y in a₂..b₂, (Sz x y b₃ t - Sz x y a₃ t) = 0 := by
        calc ∫ x in a₁..b₁, ∫ y in a₂..b₂, (Sz x y b₃ t - Sz x y a₃ t)
            = ∫ _x in a₁..b₁, (0 : ℝ) := by
              refine intervalIntegral.integral_congr fun x hx ↦ ?_
              rw [uIcc_of_le h₁] at hx
              calc ∫ y in a₂..b₂, (Sz x y b₃ t - Sz x y a₃ t)
                  = ∫ _y in a₂..b₂, (0 : ℝ) := by
                    refine intervalIntegral.integral_congr fun y hy ↦ ?_
                    rw [uIcc_of_le h₂] at hy
                    rcases hbcZ t ht x hx y hy with ⟨ha, hb⟩
                    rw [ha, hb, sub_self]
                _ = 0 := intervalIntegral.integral_zero
          _ = 0 := intervalIntegral.integral_zero
      rw [hfx, hfy, hfz, add_zero, add_zero]
    rw [hflux0, neg_zero] at hbal
    exact hbal
  exact constant_of_has_deriv_right_zero
    (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

/-! ### Section 3: Elastic Continua — Cauchy Equations & Umov's Flux Vector (Eqs. 7–10, 30–32) -/

/-- Umov's elastic energy flux components, §3, Eq. (10) (p. 421):
`S_x = -(p_xx u' + p_xy v' + p_xz w')`, etc. -/
def elasticFluxX (pxx pxy pxz ux uy uz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  -(pxx x y z t * ux x y z t + pxy x y z t * uy x y z t + pxz x y z t * uz x y z t)

def elasticFluxY (pxy pyy pyz ux uy uz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  -(pxy x y z t * ux x y z t + pyy x y z t * uy x y z t + pyz x y z t * uz x y z t)

def elasticFluxZ (pxz pyz pzz ux uy uz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  -(pxz x y z t * ux x y z t + pyz x y z t * uy x y z t + pzz x y z t * uz x y z t)

/-- §3, Eqs. (7)–(10) (p. 421): Umov's Stress-Power Energy Identity in an elastic continuum.
From Cauchy's equations of motion `ρ ∂_t u' = ∂_x p_xx + ∂_y p_xy + ∂_z p_xz` (and cyclically
for `v', w'`, with symmetric stress tensor `p_ij = p_ji`), the kinetic-energy rate plus stress
power equals the divergence of `p · u'`, identifying the Umov energy flux `S = -p · u'`. -/
theorem elastic_stress_power_identity {ρ : ℝ}
    {ux uy uz pxx pyy pzz pxy pyz pxz : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hux_t : DifferentiableAt ℝ (fun t' ↦ ux x y z t') t)
    (huy_t : DifferentiableAt ℝ (fun t' ↦ uy x y z t') t)
    (huz_t : DifferentiableAt ℝ (fun t' ↦ uz x y z t') t)
    (hux_x : DifferentiableAt ℝ (fun x' ↦ ux x' y z t) x)
    (hux_y : DifferentiableAt ℝ (fun y' ↦ ux x y' z t) y)
    (hux_z : DifferentiableAt ℝ (fun z' ↦ ux x y z' t) z)
    (huy_x : DifferentiableAt ℝ (fun x' ↦ uy x' y z t) x)
    (huy_y : DifferentiableAt ℝ (fun y' ↦ uy x y' z t) y)
    (huy_z : DifferentiableAt ℝ (fun z' ↦ uy x y z' t) z)
    (huz_x : DifferentiableAt ℝ (fun x' ↦ uz x' y z t) x)
    (huz_y : DifferentiableAt ℝ (fun y' ↦ uz x y' z t) y)
    (huz_z : DifferentiableAt ℝ (fun z' ↦ uz x y z' t) z)
    (hpxx_x : DifferentiableAt ℝ (fun x' ↦ pxx x' y z t) x)
    (hpxy_x : DifferentiableAt ℝ (fun x' ↦ pxy x' y z t) x)
    (hpxz_x : DifferentiableAt ℝ (fun x' ↦ pxz x' y z t) x)
    (hpxy_y : DifferentiableAt ℝ (fun y' ↦ pxy x y' z t) y)
    (hpyy_y : DifferentiableAt ℝ (fun y' ↦ pyy x y' z t) y)
    (hpyz_y : DifferentiableAt ℝ (fun y' ↦ pyz x y' z t) y)
    (hpxz_z : DifferentiableAt ℝ (fun z' ↦ pxz x y z' t) z)
    (hpyz_z : DifferentiableAt ℝ (fun z' ↦ pyz x y z' t) z)
    (hpzz_z : DifferentiableAt ℝ (fun z' ↦ pzz x y z' t) z)
    (hcauchy_x : ρ * partialT ux x y z t =
      partialX pxx x y z t + partialY pxy x y z t + partialZ pxz x y z t)
    (hcauchy_y : ρ * partialT uy x y z t =
      partialX pxy x y z t + partialY pyy x y z t + partialZ pyz x y z t)
    (hcauchy_z : ρ * partialT uz x y z t =
      partialX pxz x y z t + partialY pyz x y z t + partialZ pzz x y z t) :
    partialT (fun x' y' z' t' ↦
        (ρ / 2) * (ux x' y' z' t' ^ 2 + uy x' y' z' t' ^ 2 + uz x' y' z' t' ^ 2)) x y z t +
      (pxx x y z t * partialX ux x y z t + pyy x y z t * partialY uy x y z t +
       pzz x y z t * partialZ uz x y z t +
       pyz x y z t * (partialZ uy x y z t + partialY uz x y z t) +
       pxz x y z t * (partialX uz x y z t + partialZ ux x y z t) +
       pxy x y z t * (partialY ux x y z t + partialX uy x y z t)) +
      div3 (elasticFluxX pxx pxy pxz ux uy uz)
           (elasticFluxY pxy pyy pyz ux uy uz)
           (elasticFluxZ pxz pyz pzz ux uy uz) x y z t = 0 := by
  have hkin : partialT (fun x' y' z' t' ↦
      (ρ / 2) * (ux x' y' z' t' ^ 2 + uy x' y' z' t' ^ 2 + uz x' y' z' t' ^ 2)) x y z t =
      ρ * (ux x y z t * partialT ux x y z t + uy x y z t * partialT uy x y z t +
        uz x y z t * partialT uz x y z t) := by
    have hd : HasDerivAt
        (fun t' ↦ (ρ / 2) * (ux x y z t' ^ 2 + uy x y z t' ^ 2 + uz x y z t' ^ 2)) _ t :=
      (((hux_t.hasDerivAt.pow 2).add (huy_t.hasDerivAt.pow 2)).add
        (huz_t.hasDerivAt.pow 2)).const_mul (ρ / 2)
    unfold partialT
    rw [hd.deriv]
    ring
  have hfx : partialX (elasticFluxX pxx pxy pxz ux uy uz) x y z t =
      -(partialX pxx x y z t * ux x y z t + pxx x y z t * partialX ux x y z t +
        partialX pxy x y z t * uy x y z t + pxy x y z t * partialX uy x y z t +
        partialX pxz x y z t * uz x y z t + pxz x y z t * partialX uz x y z t) := by
    have hd : HasDerivAt (fun x' ↦ elasticFluxX pxx pxy pxz ux uy uz x' y z t) _ x :=
      (((hpxx_x.hasDerivAt.mul hux_x.hasDerivAt).add
        (hpxy_x.hasDerivAt.mul huy_x.hasDerivAt)).add
        (hpxz_x.hasDerivAt.mul huz_x.hasDerivAt)).neg
    unfold partialX
    rw [hd.deriv]
    ring
  have hfy : partialY (elasticFluxY pxy pyy pyz ux uy uz) x y z t =
      -(partialY pxy x y z t * ux x y z t + pxy x y z t * partialY ux x y z t +
        partialY pyy x y z t * uy x y z t + pyy x y z t * partialY uy x y z t +
        partialY pyz x y z t * uz x y z t + pyz x y z t * partialY uz x y z t) := by
    have hd : HasDerivAt (fun y' ↦ elasticFluxY pxy pyy pyz ux uy uz x y' z t) _ y :=
      (((hpxy_y.hasDerivAt.mul hux_y.hasDerivAt).add
        (hpyy_y.hasDerivAt.mul huy_y.hasDerivAt)).add
        (hpyz_y.hasDerivAt.mul huz_y.hasDerivAt)).neg
    unfold partialY
    rw [hd.deriv]
    ring
  have hfz : partialZ (elasticFluxZ pxz pyz pzz ux uy uz) x y z t =
      -(partialZ pxz x y z t * ux x y z t + pxz x y z t * partialZ ux x y z t +
        partialZ pyz x y z t * uy x y z t + pyz x y z t * partialZ uy x y z t +
        partialZ pzz x y z t * uz x y z t + pzz x y z t * partialZ uz x y z t) := by
    have hd : HasDerivAt (fun z' ↦ elasticFluxZ pxz pyz pzz ux uy uz x y z' t) _ z :=
      (((hpxz_z.hasDerivAt.mul hux_z.hasDerivAt).add
        (hpyz_z.hasDerivAt.mul huy_z.hasDerivAt)).add
        (hpzz_z.hasDerivAt.mul huz_z.hasDerivAt)).neg
    unfold partialZ
    rw [hd.deriv]
    ring
  unfold div3
  rw [hkin, hfx, hfy, hfz]
  linear_combination ux x y z t * hcauchy_x + uy x y z t * hcauchy_y + uz x y z t * hcauchy_z

/-- Linear isotropic elastic strain energy density `W` for Lamé parameters `(lam, mu)` and
infinitesimal strain components `(exx, eyy, ezz, exy, eyz, exz)`. -/
noncomputable def linearElasticStrainEnergy (lam mu : ℝ)
    (exx eyy ezz exy eyz exz : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  (lam / 2) * (exx x y z t + eyy x y z t + ezz x y z t) ^ 2 +
    mu * (exx x y z t ^ 2 + eyy x y z t ^ 2 + ezz x y z t ^ 2 +
      2 * exy x y z t ^ 2 + 2 * eyz x y z t ^ 2 + 2 * exz x y z t ^ 2)

/-- §3, Eqs. (9)–(10) (p. 421): Exact local energy conservation `∂_t (T + W) + ∇ · (-p · u') = 0`
in a linear isotropic elastic solid satisfying Cauchy's equations and Lamé's constitutive law. -/
theorem elastic_energy_continuity {ρ lam mu : ℝ}
    {ux uy uz exx eyy ezz exy eyz exz pxx pyy pzz pxy pyz pxz : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x y z t : ℝ}
    (hux_t : DifferentiableAt ℝ (fun t' ↦ ux x y z t') t)
    (huy_t : DifferentiableAt ℝ (fun t' ↦ uy x y z t') t)
    (huz_t : DifferentiableAt ℝ (fun t' ↦ uz x y z t') t)
    (hexx_t : DifferentiableAt ℝ (fun t' ↦ exx x y z t') t)
    (heyy_t : DifferentiableAt ℝ (fun t' ↦ eyy x y z t') t)
    (hezz_t : DifferentiableAt ℝ (fun t' ↦ ezz x y z t') t)
    (hexy_t : DifferentiableAt ℝ (fun t' ↦ exy x y z t') t)
    (heyz_t : DifferentiableAt ℝ (fun t' ↦ eyz x y z t') t)
    (hexz_t : DifferentiableAt ℝ (fun t' ↦ exz x y z t') t)
    (hux_x : DifferentiableAt ℝ (fun x' ↦ ux x' y z t) x)
    (hux_y : DifferentiableAt ℝ (fun y' ↦ ux x y' z t) y)
    (hux_z : DifferentiableAt ℝ (fun z' ↦ ux x y z' t) z)
    (huy_x : DifferentiableAt ℝ (fun x' ↦ uy x' y z t) x)
    (huy_y : DifferentiableAt ℝ (fun y' ↦ uy x y' z t) y)
    (huy_z : DifferentiableAt ℝ (fun z' ↦ uy x y z' t) z)
    (huz_x : DifferentiableAt ℝ (fun x' ↦ uz x' y z t) x)
    (huz_y : DifferentiableAt ℝ (fun y' ↦ uz x y' z t) y)
    (huz_z : DifferentiableAt ℝ (fun z' ↦ uz x y z' t) z)
    (hpxx_x : DifferentiableAt ℝ (fun x' ↦ pxx x' y z t) x)
    (hpxy_x : DifferentiableAt ℝ (fun x' ↦ pxy x' y z t) x)
    (hpxz_x : DifferentiableAt ℝ (fun x' ↦ pxz x' y z t) x)
    (hpxy_y : DifferentiableAt ℝ (fun y' ↦ pxy x y' z t) y)
    (hpyy_y : DifferentiableAt ℝ (fun y' ↦ pyy x y' z t) y)
    (hpyz_y : DifferentiableAt ℝ (fun y' ↦ pyz x y' z t) y)
    (hpxz_z : DifferentiableAt ℝ (fun z' ↦ pxz x y z' t) z)
    (hpyz_z : DifferentiableAt ℝ (fun z' ↦ pyz x y z' t) z)
    (hpzz_z : DifferentiableAt ℝ (fun z' ↦ pzz x y z' t) z)
    (hcompat_xx : partialT exx x y z t = partialX ux x y z t)
    (hcompat_yy : partialT eyy x y z t = partialY uy x y z t)
    (hcompat_zz : partialT ezz x y z t = partialZ uz x y z t)
    (hcompat_xy : 2 * partialT exy x y z t = partialY ux x y z t + partialX uy x y z t)
    (hcompat_yz : 2 * partialT eyz x y z t = partialZ uy x y z t + partialY uz x y z t)
    (hcompat_xz : 2 * partialT exz x y z t = partialX uz x y z t + partialZ ux x y z t)
    (hlame_xx : pxx x y z t =
      lam * (exx x y z t + eyy x y z t + ezz x y z t) + 2 * mu * exx x y z t)
    (hlame_yy : pyy x y z t =
      lam * (exx x y z t + eyy x y z t + ezz x y z t) + 2 * mu * eyy x y z t)
    (hlame_zz : pzz x y z t =
      lam * (exx x y z t + eyy x y z t + ezz x y z t) + 2 * mu * ezz x y z t)
    (hlame_xy : pxy x y z t = 2 * mu * exy x y z t)
    (hlame_yz : pyz x y z t = 2 * mu * eyz x y z t)
    (hlame_xz : pxz x y z t = 2 * mu * exz x y z t)
    (hcauchy_x : ρ * partialT ux x y z t =
      partialX pxx x y z t + partialY pxy x y z t + partialZ pxz x y z t)
    (hcauchy_y : ρ * partialT uy x y z t =
      partialX pxy x y z t + partialY pyy x y z t + partialZ pyz x y z t)
    (hcauchy_z : ρ * partialT uz x y z t =
      partialX pxz x y z t + partialY pyz x y z t + partialZ pzz x y z t) :
    energyContinuity
      (fun x' y' z' t' ↦
        (ρ / 2) * (ux x' y' z' t' ^ 2 + uy x' y' z' t' ^ 2 + uz x' y' z' t' ^ 2) +
        linearElasticStrainEnergy lam mu exx eyy ezz exy eyz exz x' y' z' t')
      (elasticFluxX pxx pxy pxz ux uy uz)
      (elasticFluxY pxy pyy pyz ux uy uz)
      (elasticFluxZ pxz pyz pzz ux uy uz) x y z t := by
  have hkin_diff : DifferentiableAt ℝ (fun t' ↦
      (ρ / 2) * (ux x y z t' ^ 2 + uy x y z t' ^ 2 + uz x y z t' ^ 2)) t :=
    (((hux_t.pow 2).add (huy_t.pow 2)).add (huz_t.pow 2)).const_mul (ρ / 2)
  have hW_raw : HasDerivAt
      (fun t' ↦ linearElasticStrainEnergy lam mu exx eyy ezz exy eyz exz x y z t')
      (lam / 2 * (2 * (exx x y z t + eyy x y z t + ezz x y z t) ^ (2 - 1) *
        (partialT exx x y z t + partialT eyy x y z t + partialT ezz x y z t)) +
       mu * (2 * exx x y z t ^ (2 - 1) * partialT exx x y z t +
        2 * eyy x y z t ^ (2 - 1) * partialT eyy x y z t +
        2 * ezz x y z t ^ (2 - 1) * partialT ezz x y z t +
        2 * (2 * exy x y z t ^ (2 - 1) * partialT exy x y z t) +
        2 * (2 * eyz x y z t ^ (2 - 1) * partialT eyz x y z t) +
        2 * (2 * exz x y z t ^ (2 - 1) * partialT exz x y z t))) t := by
    have h1 := (((hexx_t.hasDerivAt.add heyy_t.hasDerivAt).add hezz_t.hasDerivAt).pow 2).const_mul
      (lam / 2)
    have h2 := ((((((hexx_t.hasDerivAt.pow 2).add (heyy_t.hasDerivAt.pow 2)).add
      (hezz_t.hasDerivAt.pow 2)).add ((hexy_t.hasDerivAt.pow 2).const_mul 2)).add
      ((heyz_t.hasDerivAt.pow 2).const_mul 2)).add
      ((hexz_t.hasDerivAt.pow 2).const_mul 2)).const_mul mu
    have h12 := h1.add h2
    refine (h12.congr_of_eventuallyEq (Eventually.of_forall fun t' ↦ ?_)).congr_deriv ?_
    · simp [linearElasticStrainEnergy]
    · simp [partialT]
  have hsum_raw := hkin_diff.hasDerivAt.add hW_raw
  have hsum_t : partialT (fun x' y' z' t' ↦
      (ρ / 2) * (ux x' y' z' t' ^ 2 + uy x' y' z' t' ^ 2 + uz x' y' z' t' ^ 2) +
      linearElasticStrainEnergy lam mu exx eyy ezz exy eyz exz x' y' z' t') x y z t =
      partialT (fun x' y' z' t' ↦
        (ρ / 2) * (ux x' y' z' t' ^ 2 + uy x' y' z' t' ^ 2 + uz x' y' z' t' ^ 2)) x y z t +
      (pxx x y z t * partialX ux x y z t + pyy x y z t * partialY uy x y z t +
       pzz x y z t * partialZ uz x y z t +
       pyz x y z t * (partialZ uy x y z t + partialY uz x y z t) +
       pxz x y z t * (partialX uz x y z t + partialZ ux x y z t) +
       pxy x y z t * (partialY ux x y z t + partialX uy x y z t)) := by
    have hd : partialT (fun x' y' z' t' ↦
        (ρ / 2) * (ux x' y' z' t' ^ 2 + uy x' y' z' t' ^ 2 + uz x' y' z' t' ^ 2) +
        linearElasticStrainEnergy lam mu exx eyy ezz exy eyz exz x' y' z' t') x y z t = _ :=
      hsum_raw.deriv
    rw [hd, hlame_xx, hlame_yy, hlame_zz, hlame_xy, hlame_yz, hlame_xz]
    rw [← hcompat_xx, ← hcompat_yy, ← hcompat_zz, ← hcompat_xy, ← hcompat_yz, ← hcompat_xz]
    unfold partialT
    norm_num
    ring
  have hsp := elastic_stress_power_identity hux_t huy_t huz_t hux_x hux_y hux_z huy_x huy_y huy_z
    huz_x huz_y huz_z hpxx_x hpxy_x hpxz_x hpxy_y hpyy_y hpyz_y hpxz_z hpyz_z hpzz_z
    hcauchy_x hcauchy_y hcauchy_z
  unfold energyContinuity energyBalance
  rw [hsum_t]
  exact hsp

/-- §4 (second), Eqs. (30)–(32) (pp. 424–425): Surface traction work equals minus the outward
Umov energy flux across a surface element with normal `(nx, ny, nz)`. -/
theorem traction_power_flux_identity
    {pxx pyy pzz pxy pyz pxz ux uy uz nx ny nz Tx Ty Tz Sx Sy Sz : ℝ}
    (hTx : Tx = pxx * nx + pxy * ny + pxz * nz)
    (hTy : Ty = pxy * nx + pyy * ny + pyz * nz)
    (hTz : Tz = pxz * nx + pyz * ny + pzz * nz)
    (hSx : -Sx = pxx * ux + pxy * uy + pxz * uz)
    (hSy : -Sy = pxy * ux + pyy * uy + pyz * uz)
    (hSz : -Sz = pxz * ux + pyz * uy + pzz * uz) :
    Tx * ux + Ty * uy + Tz * uz = -(Sx * nx + Sy * ny + Sz * nz) := by
  linear_combination ux * hTx + uy * hTy + uz * hTz - nx * hSx - ny * hSy - nz * hSz

/-! ### Section 4: Elastic Waves — Longitudinal Speed, 1D Wave, & Wavefront Decay (Eqs. 11–29) -/

/-- Umov's plane longitudinal elastic wave, §4, Eq. (11) (p. 422):
`u(x, t) = A cos((2π/T)(t - x/Ω))`. -/
noncomputable def longitudinalWave (A T Ω x t : ℝ) : ℝ :=
  A * cos (2 * π / T * (t - x / Ω))

/-- §4 (first), Eqs. (11)–(16) (p. 422): For Umov's plane longitudinal elastic wave
`u(x, t) = A cos((2π/T)(t - x/Ω))` with Lamé stress `p_xx = (λ + 2μ) ∂_x u`, the total energy
density `J` and Umov flux `S_x = -p_xx ∂_t u` satisfy `S_x = J Ω` (energy velocity equals wave
speed `Ω`) if and only if `Ω² = (λ + 2μ)/ρ` (Eq. 16). -/
theorem longitudinal_wave_speed {ρ lam mu A T Ω x t : ℝ}
    (hρ : ρ ≠ 0) (hA : A ≠ 0) (hT : T ≠ 0) (hΩ : Ω ≠ 0)
    (hsin : sin (2 * π / T * (t - x / Ω)) ≠ 0) :
    -((lam + 2 * mu) * deriv (fun x' ↦ longitudinalWave A T Ω x' t) x *
        deriv (fun t' ↦ longitudinalWave A T Ω x t') t) =
      ((ρ / 2) * deriv (fun t' ↦ longitudinalWave A T Ω x t') t ^ 2 +
        ((lam + 2 * mu) / 2) * deriv (fun x' ↦ longitudinalWave A T Ω x' t) x ^ 2) * Ω ↔
      Ω ^ 2 = (lam + 2 * mu) / ρ := by
  have hut : deriv (fun t' ↦ longitudinalWave A T Ω x t') t =
      -A * (2 * π / T) * sin (2 * π / T * (t - x / Ω)) := by
    have harg : HasDerivAt (fun t' ↦ 2 * π / T * (t' - x / Ω)) (2 * π / T) t := by
      simpa using ((hasDerivAt_id t).sub_const (x / Ω)).const_mul (2 * π / T)
    have hd : HasDerivAt (fun t' ↦ longitudinalWave A T Ω x t') _ t := (harg.cos).const_mul A
    rw [hd.deriv]
    ring
  have hux : deriv (fun x' ↦ longitudinalWave A T Ω x' t) x =
      A * (2 * π / (T * Ω)) * sin (2 * π / T * (t - x / Ω)) := by
    have harg : HasDerivAt (fun x' ↦ 2 * π / T * (t - x' / Ω)) (-(2 * π / (T * Ω))) x := by
      have h1 : HasDerivAt (fun x' ↦ t - x' / Ω) (-(1 / Ω)) x := by
        simpa using ((hasDerivAt_id x).div_const Ω).const_sub t
      convert h1.const_mul (2 * π / T) using 1
      ring
    have hd : HasDerivAt (fun x' ↦ longitudinalWave A T Ω x' t) _ x := (harg.cos).const_mul A
    rw [hd.deriv]
    ring
  have hJ : (ρ / 2) * deriv (fun t' ↦ longitudinalWave A T Ω x t') t ^ 2 +
      ((lam + 2 * mu) / 2) * deriv (fun x' ↦ longitudinalWave A T Ω x' t) x ^ 2 =
      (2 * π ^ 2 * A ^ 2 / T ^ 2) * (ρ + (lam + 2 * mu) / Ω ^ 2) *
      sin (2 * π / T * (t - x / Ω)) ^ 2 := by
    rw [hut, hux]
    field_simp
  have hSx : -((lam + 2 * mu) * deriv (fun x' ↦ longitudinalWave A T Ω x' t) x *
      deriv (fun t' ↦ longitudinalWave A T Ω x t') t) =
      (4 * π ^ 2 * A ^ 2 / (T ^ 2 * Ω)) * (lam + 2 * mu) *
      sin (2 * π / T * (t - x / Ω)) ^ 2 := by
    rw [hut, hux]
    field_simp
    ring
  have hfac_ne : (2 * π ^ 2 * A ^ 2 / T ^ 2) * sin (2 * π / T * (t - x / Ω)) ^ 2 ≠ 0 := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    positivity
  rw [hJ, hSx]
  constructor
  · intro h
    have h1 : (2 * π ^ 2 * A ^ 2 / T ^ 2) * sin (2 * π / T * (t - x / Ω)) ^ 2 *
        (2 * (lam + 2 * mu) / Ω - (ρ + (lam + 2 * mu) / Ω ^ 2) * Ω) = 0 := by
      linear_combination h
    have h2 : 2 * (lam + 2 * mu) / Ω - (ρ + (lam + 2 * mu) / Ω ^ 2) * Ω = 0 :=
      (mul_eq_zero.1 h1).resolve_left hfac_ne
    field_simp at h2 ⊢
    linear_combination -h2
  · intro h
    have hlam : lam + 2 * mu = ρ * Ω ^ 2 := by
      field_simp at h
      linear_combination -h
    rw [hlam]
    field_simp
    ring

/-- 1D elastic/acoustic wave local energy conservation: if `u(x, t)` satisfies `ρ u_tt = T u_xx`
with `u_tx = u_xt`, then `∂_t ((1/2) ρ u_t² + (1/2) T u_x²) + ∂_x (-T u_t u_x) = 0`. -/
theorem wave1d_energy_continuity {ρ T : ℝ} {ut ux : ℝ → ℝ → ℝ} {x t : ℝ}
    (hut_t : DifferentiableAt ℝ (fun t' ↦ ut x t') t)
    (hux_t : DifferentiableAt ℝ (fun t' ↦ ux x t') t)
    (hut_x : DifferentiableAt ℝ (fun x' ↦ ut x' t) x)
    (hux_x : DifferentiableAt ℝ (fun x' ↦ ux x' t) x)
    (hcomm : deriv (fun t' ↦ ux x t') t = deriv (fun x' ↦ ut x' t) x)
    (hwave : ρ * deriv (fun t' ↦ ut x t') t = T * deriv (fun x' ↦ ux x' t) x) :
    deriv (fun t' ↦ (ρ / 2) * ut x t' ^ 2 + (T / 2) * ux x t' ^ 2) t +
      deriv (fun x' ↦ -(T * ut x' t * ux x' t)) x = 0 := by
  have hd_t : deriv (fun t' ↦ (ρ / 2) * ut x t' ^ 2 + (T / 2) * ux x t' ^ 2) t =
      ρ * ut x t * deriv (fun t' ↦ ut x t') t + T * ux x t * deriv (fun t' ↦ ux x t') t := by
    have h : HasDerivAt (fun t' ↦ (ρ / 2) * ut x t' ^ 2 + (T / 2) * ux x t' ^ 2) _ t :=
      ((hut_t.hasDerivAt.pow 2).const_mul (ρ / 2)).add
        ((hux_t.hasDerivAt.pow 2).const_mul (T / 2))
    rw [h.deriv]
    ring
  have hd_x : deriv (fun x' ↦ -(T * ut x' t * ux x' t)) x =
      -(T * deriv (fun x' ↦ ut x' t) x * ux x t + T * ut x t * deriv (fun x' ↦ ux x' t) x) := by
    have h : HasDerivAt (fun x' ↦ -(T * ut x' t * ux x' t)) _ x :=
      ((hut_x.hasDerivAt.const_mul T).mul hux_x.hasDerivAt).neg
    exact h.deriv
  rw [hd_t, hd_x]
  linear_combination ut x t * hwave + T * ux x t * hcomm

/-- Travelling 1D wave energy velocity: for a wave `u(x, t) = f(x - c t)` in a medium with
tension `T = ρ c²`, the Umov energy density is `ε = ρ c² f'(x - ct)²`, the Umov energy flux is
`S = ρ c³ f'(x - ct)²`, and the Umov energy velocity `v_E = S / ε` equals the wave speed `c`. -/
theorem traveling_wave_energy_velocity {ρ c x t : ℝ} {f : ℝ → ℝ}
    (hρ : ρ ≠ 0) (hc : c ≠ 0)
    (hf : DifferentiableAt ℝ f (x - c * t)) (hf' : deriv f (x - c * t) ≠ 0) :
    (-(ρ * c ^ 2) * deriv (fun t' ↦ f (x - c * t')) t * deriv (fun x' ↦ f (x' - c * t)) x) /
      ((ρ / 2) * deriv (fun t' ↦ f (x - c * t')) t ^ 2 +
       (ρ * c ^ 2 / 2) * deriv (fun x' ↦ f (x' - c * t)) x ^ 2) = c := by
  have hut : deriv (fun t' ↦ f (x - c * t')) t = -c * deriv f (x - c * t) := by
    have harg : HasDerivAt (fun t' ↦ x - c * t') (-c) t := by
      simpa using ((hasDerivAt_id t).const_mul c).const_sub x
    have h : HasDerivAt (fun t' ↦ f (x - c * t')) _ t := hf.hasDerivAt.comp t harg
    rw [h.deriv]
    ring
  have hux : deriv (fun x' ↦ f (x' - c * t)) x = deriv f (x - c * t) := by
    have harg : HasDerivAt (fun x' ↦ x' - c * t) 1 x := by
      simpa using (hasDerivAt_id x).sub_const (c * t)
    have h : HasDerivAt (fun x' ↦ f (x' - c * t)) (deriv f (x - c * t) * 1) x :=
      hf.hasDerivAt.comp x harg
    rw [h.deriv, mul_one]
  rw [hut, hux]
  have hsimp : (ρ / 2) * (-c * deriv f (x - c * t)) ^ 2 +
      (ρ * c ^ 2 / 2) * deriv f (x - c * t) ^ 2 = ρ * c ^ 2 * deriv f (x - c * t) ^ 2 := by ring
  rw [hsimp]
  field_simp

/-- §4 (first), Eqs. (23), (25)–(26) (pp. 423–424): In orthogonal wavefront coordinates with
scale factor product `H(B) = h₁ h₂` and `Δ₂ B = -H'(B)/H(B)` (Eq. 25), Umov's general integral
`J(B, t) = H(B) f(c t - B)` (Eq. 26) solves the wavefront transport PDE (23):
`(1/c) ∂_t J + J Δ₂ B + ∂_B J = 0`. -/
theorem wavefront_energy_transport {c B t : ℝ} {H f : ℝ → ℝ}
    (hc : c ≠ 0) (hH_ne : H B ≠ 0)
    (hH : DifferentiableAt ℝ H B) (hf : DifferentiableAt ℝ f (c * t - B)) :
    (1 / c) * deriv (fun t' ↦ H B * f (c * t' - B)) t +
      (H B * f (c * t - B)) * (-(deriv H B / H B)) +
      deriv (fun B' ↦ H B' * f (c * t - B')) B = 0 := by
  have ht : deriv (fun t' ↦ H B * f (c * t' - B)) t = H B * (deriv f (c * t - B) * c) := by
    have harg : HasDerivAt (fun t' ↦ c * t' - B) c t := by
      simpa using ((hasDerivAt_id t).const_mul c).sub_const B
    have h : HasDerivAt (fun t' ↦ H B * f (c * t' - B)) _ t :=
      (hf.hasDerivAt.comp t harg).const_mul (H B)
    exact h.deriv
  have hB : deriv (fun B' ↦ H B' * f (c * t - B')) B =
      deriv H B * f (c * t - B) + H B * (deriv f (c * t - B) * (-1)) := by
    have harg : HasDerivAt (fun B' ↦ c * t - B') (-1) B := by
      simpa using (hasDerivAt_id B).const_sub (c * t)
    have h : HasDerivAt (fun B' ↦ H B' * f (c * t - B')) _ B :=
      hH.hasDerivAt.mul (hf.hasDerivAt.comp B harg)
    exact h.deriv
  rw [ht, hB]
  field_simp
  ring

/-! ### Section 5: Ideal Fluids — Euler Equations, Fluid Flux, & Minimum Speed (Eqs. 34–53) -/

/-- Umov's ideal-fluid energy flux, §5, Eq. (37) (p. 427):
`S_x = u (p + (1/2) ρ (u² + v² + w²))`, etc. -/
noncomputable def fluidFluxX (ρ p u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  u x y z t * (p x y z t + (ρ x y z t / 2) * (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2))

noncomputable def fluidFluxY (ρ p u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  v x y z t * (p x y z t + (ρ x y z t / 2) * (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2))

noncomputable def fluidFluxZ (ρ p u v w : ℝ → ℝ → ℝ → ℝ → ℝ) (x y z t : ℝ) : ℝ :=
  w x y z t * (p x y z t + (ρ x y z t / 2) * (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2))

/-- §5, Eqs. (34)–(37) (pp. 425–427): Mechanical energy identity for an ideal (inviscid) fluid.
From Euler's momentum equations (34) and mass continuity (35),
`∂_t ((1/2) ρ |u|²) - p (∇ · u) + ∇ · (((1/2) ρ |u|² + p) u) = 0`. -/
theorem euler_mechanical_energy_identity {ρ p u v w : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hρ_t : DifferentiableAt ℝ (fun t' ↦ ρ x y z t') t)
    (hρ_x : DifferentiableAt ℝ (fun x' ↦ ρ x' y z t) x)
    (hρ_y : DifferentiableAt ℝ (fun y' ↦ ρ x y' z t) y)
    (hρ_z : DifferentiableAt ℝ (fun z' ↦ ρ x y z' t) z)
    (hp_x : DifferentiableAt ℝ (fun x' ↦ p x' y z t) x)
    (hp_y : DifferentiableAt ℝ (fun y' ↦ p x y' z t) y)
    (hp_z : DifferentiableAt ℝ (fun z' ↦ p x y z' t) z)
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x y z t') t)
    (hv_t : DifferentiableAt ℝ (fun t' ↦ v x y z t') t)
    (hw_t : DifferentiableAt ℝ (fun t' ↦ w x y z t') t)
    (hu_x : DifferentiableAt ℝ (fun x' ↦ u x' y z t) x)
    (hu_y : DifferentiableAt ℝ (fun y' ↦ u x y' z t) y)
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u x y z' t) z)
    (hv_x : DifferentiableAt ℝ (fun x' ↦ v x' y z t) x)
    (hv_y : DifferentiableAt ℝ (fun y' ↦ v x y' z t) y)
    (hv_z : DifferentiableAt ℝ (fun z' ↦ v x y z' t) z)
    (hw_x : DifferentiableAt ℝ (fun x' ↦ w x' y z t) x)
    (hw_y : DifferentiableAt ℝ (fun y' ↦ w x y' z t) y)
    (hw_z : DifferentiableAt ℝ (fun z' ↦ w x y z' t) z)
    (hmass : partialT ρ x y z t +
      partialX (fun x' y' z' t' ↦ ρ x' y' z' t' * u x' y' z' t') x y z t +
      partialY (fun x' y' z' t' ↦ ρ x' y' z' t' * v x' y' z' t') x y z t +
      partialZ (fun x' y' z' t' ↦ ρ x' y' z' t' * w x' y' z' t') x y z t = 0)
    (heuler_x : ρ x y z t * (partialT u x y z t + u x y z t * partialX u x y z t +
      v x y z t * partialY u x y z t + w x y z t * partialZ u x y z t) = -partialX p x y z t)
    (heuler_y : ρ x y z t * (partialT v x y z t + u x y z t * partialX v x y z t +
      v x y z t * partialY v x y z t + w x y z t * partialZ v x y z t) = -partialY p x y z t)
    (heuler_z : ρ x y z t * (partialT w x y z t + u x y z t * partialX w x y z t +
      v x y z t * partialY w x y z t + w x y z t * partialZ w x y z t) = -partialZ p x y z t) :
    partialT (fun x' y' z' t' ↦
        (ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2)) x y z t -
      p x y z t * div3 u v w x y z t +
      div3 (fluidFluxX ρ p u v w) (fluidFluxY ρ p u v w) (fluidFluxZ ρ p u v w) x y z t = 0 := by
  have hmass_x : partialX (fun x' y' z' t' ↦ ρ x' y' z' t' * u x' y' z' t') x y z t =
      partialX ρ x y z t * u x y z t + ρ x y z t * partialX u x y z t :=
    (hρ_x.hasDerivAt.mul hu_x.hasDerivAt).deriv
  have hmass_y : partialY (fun x' y' z' t' ↦ ρ x' y' z' t' * v x' y' z' t') x y z t =
      partialY ρ x y z t * v x y z t + ρ x y z t * partialY v x y z t :=
    (hρ_y.hasDerivAt.mul hv_y.hasDerivAt).deriv
  have hmass_z : partialZ (fun x' y' z' t' ↦ ρ x' y' z' t' * w x' y' z' t') x y z t =
      partialZ ρ x y z t * w x y z t + ρ x y z t * partialZ w x y z t :=
    (hρ_z.hasDerivAt.mul hw_z.hasDerivAt).deriv
  rw [hmass_x, hmass_y, hmass_z] at hmass
  have hkin_t : partialT (fun x' y' z' t' ↦
      (ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2)) x y z t =
      (partialT ρ x y z t / 2) * (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2) +
      ρ x y z t * (u x y z t * partialT u x y z t + v x y z t * partialT v x y z t +
        w x y z t * partialT w x y z t) := by
    have hd : HasDerivAt (fun t' ↦
        (ρ x y z t' / 2) * (u x y z t' ^ 2 + v x y z t' ^ 2 + w x y z t' ^ 2)) _ t :=
      (hρ_t.hasDerivAt.div_const 2).mul
        (((hu_t.hasDerivAt.pow 2).add (hv_t.hasDerivAt.pow 2)).add (hw_t.hasDerivAt.pow 2))
    unfold partialT
    rw [hd.deriv]
    ring
  have hfx : partialX (fluidFluxX ρ p u v w) x y z t =
      partialX u x y z t * (p x y z t + (ρ x y z t / 2) *
        (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2)) +
      u x y z t * (partialX p x y z t + (partialX ρ x y z t / 2) *
        (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2) +
        ρ x y z t * (u x y z t * partialX u x y z t + v x y z t * partialX v x y z t +
          w x y z t * partialX w x y z t)) := by
    have hd : HasDerivAt (fun x' ↦ fluidFluxX ρ p u v w x' y z t) _ x :=
      hu_x.hasDerivAt.mul (hp_x.hasDerivAt.add
        ((hρ_x.hasDerivAt.div_const 2).mul
          (((hu_x.hasDerivAt.pow 2).add (hv_x.hasDerivAt.pow 2)).add (hw_x.hasDerivAt.pow 2))))
    unfold partialX
    rw [hd.deriv]
    ring
  have hfy : partialY (fluidFluxY ρ p u v w) x y z t =
      partialY v x y z t * (p x y z t + (ρ x y z t / 2) *
        (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2)) +
      v x y z t * (partialY p x y z t + (partialY ρ x y z t / 2) *
        (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2) +
        ρ x y z t * (u x y z t * partialY u x y z t + v x y z t * partialY v x y z t +
          w x y z t * partialY w x y z t)) := by
    have hd : HasDerivAt (fun y' ↦ fluidFluxY ρ p u v w x y' z t) _ y :=
      hv_y.hasDerivAt.mul (hp_y.hasDerivAt.add
        ((hρ_y.hasDerivAt.div_const 2).mul
          (((hu_y.hasDerivAt.pow 2).add (hv_y.hasDerivAt.pow 2)).add (hw_y.hasDerivAt.pow 2))))
    unfold partialY
    rw [hd.deriv]
    ring
  have hfz : partialZ (fluidFluxZ ρ p u v w) x y z t =
      partialZ w x y z t * (p x y z t + (ρ x y z t / 2) *
        (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2)) +
      w x y z t * (partialZ p x y z t + (partialZ ρ x y z t / 2) *
        (u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2) +
        ρ x y z t * (u x y z t * partialZ u x y z t + v x y z t * partialZ v x y z t +
          w x y z t * partialZ w x y z t)) := by
    have hd : HasDerivAt (fun z' ↦ fluidFluxZ ρ p u v w x y z' t) _ z :=
      hw_z.hasDerivAt.mul (hp_z.hasDerivAt.add
        ((hρ_z.hasDerivAt.div_const 2).mul
          (((hu_z.hasDerivAt.pow 2).add (hv_z.hasDerivAt.pow 2)).add (hw_z.hasDerivAt.pow 2))))
    unfold partialZ
    rw [hd.deriv]
    ring
  unfold div3
  rw [hkin_t, hfx, hfy, hfz]
  linear_combination ((u x y z t ^ 2 + v x y z t ^ 2 + w x y z t ^ 2) / 2) * hmass +
    u x y z t * heuler_x + v x y z t * heuler_y + w x y z t * heuler_z

/-- §5, Eqs. (34)–(37): Ideal compressible barotropic fluid local energy conservation.
With internal energy per unit mass `e(ρ)` satisfying the thermodynamic relation `ρ² e'(ρ) = p`,
the total energy density `E = (1/2) ρ |u|² + ρ e(ρ)` and flux `S = (E + p) u` satisfy
`∂_t E + ∇ · ((E + p) u) = 0`. -/
theorem barotropic_fluid_energy_continuity {ρ p u v w : ℝ → ℝ → ℝ → ℝ → ℝ} {e : ℝ → ℝ}
    {x y z t : ℝ}
    (hρ_t : DifferentiableAt ℝ (fun t' ↦ ρ x y z t') t)
    (hρ_x : DifferentiableAt ℝ (fun x' ↦ ρ x' y z t) x)
    (hρ_y : DifferentiableAt ℝ (fun y' ↦ ρ x y' z t) y)
    (hρ_z : DifferentiableAt ℝ (fun z' ↦ ρ x y z' t) z)
    (he_diff : DifferentiableAt ℝ e (ρ x y z t))
    (hthermo : ρ x y z t ^ 2 * deriv e (ρ x y z t) = p x y z t)
    (hp_x : DifferentiableAt ℝ (fun x' ↦ p x' y z t) x)
    (hp_y : DifferentiableAt ℝ (fun y' ↦ p x y' z t) y)
    (hp_z : DifferentiableAt ℝ (fun z' ↦ p x y z' t) z)
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x y z t') t)
    (hv_t : DifferentiableAt ℝ (fun t' ↦ v x y z t') t)
    (hw_t : DifferentiableAt ℝ (fun t' ↦ w x y z t') t)
    (hu_x : DifferentiableAt ℝ (fun x' ↦ u x' y z t) x)
    (hu_y : DifferentiableAt ℝ (fun y' ↦ u x y' z t) y)
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u x y z' t) z)
    (hv_x : DifferentiableAt ℝ (fun x' ↦ v x' y z t) x)
    (hv_y : DifferentiableAt ℝ (fun y' ↦ v x y' z t) y)
    (hv_z : DifferentiableAt ℝ (fun z' ↦ v x y z' t) z)
    (hw_x : DifferentiableAt ℝ (fun x' ↦ w x' y z t) x)
    (hw_y : DifferentiableAt ℝ (fun y' ↦ w x y' z t) y)
    (hw_z : DifferentiableAt ℝ (fun z' ↦ w x y z' t) z)
    (hmass : partialT ρ x y z t +
      partialX (fun x' y' z' t' ↦ ρ x' y' z' t' * u x' y' z' t') x y z t +
      partialY (fun x' y' z' t' ↦ ρ x' y' z' t' * v x' y' z' t') x y z t +
      partialZ (fun x' y' z' t' ↦ ρ x' y' z' t' * w x' y' z' t') x y z t = 0)
    (heuler_x : ρ x y z t * (partialT u x y z t + u x y z t * partialX u x y z t +
      v x y z t * partialY u x y z t + w x y z t * partialZ u x y z t) = -partialX p x y z t)
    (heuler_y : ρ x y z t * (partialT v x y z t + u x y z t * partialX v x y z t +
      v x y z t * partialY v x y z t + w x y z t * partialZ v x y z t) = -partialY p x y z t)
    (heuler_z : ρ x y z t * (partialT w x y z t + u x y z t * partialX w x y z t +
      v x y z t * partialY w x y z t + w x y z t * partialZ w x y z t) = -partialZ p x y z t) :
    energyContinuity
      (fun x' y' z' t' ↦
        (ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
        ρ x' y' z' t' * e (ρ x' y' z' t'))
      (fun x' y' z' t' ↦
        ((ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
          ρ x' y' z' t' * e (ρ x' y' z' t') + p x' y' z' t') * u x' y' z' t')
      (fun x' y' z' t' ↦
        ((ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
          ρ x' y' z' t' * e (ρ x' y' z' t') + p x' y' z' t') * v x' y' z' t')
      (fun x' y' z' t' ↦
        ((ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
          ρ x' y' z' t' * e (ρ x' y' z' t') + p x' y' z' t') * w x' y' z' t') x y z t := by
  have hmech := euler_mechanical_energy_identity hρ_t hρ_x hρ_y hρ_z hp_x hp_y hp_z
    hu_t hv_t hw_t hu_x hu_y hu_z hv_x hv_y hv_z hw_x hw_y hw_z
    hmass heuler_x heuler_y heuler_z
  have hmass_x : partialX (fun x' y' z' t' ↦ ρ x' y' z' t' * u x' y' z' t') x y z t =
      partialX ρ x y z t * u x y z t + ρ x y z t * partialX u x y z t :=
    (hρ_x.hasDerivAt.mul hu_x.hasDerivAt).deriv
  have hmass_y : partialY (fun x' y' z' t' ↦ ρ x' y' z' t' * v x' y' z' t') x y z t =
      partialY ρ x y z t * v x y z t + ρ x y z t * partialY v x y z t :=
    (hρ_y.hasDerivAt.mul hv_y.hasDerivAt).deriv
  have hmass_z : partialZ (fun x' y' z' t' ↦ ρ x' y' z' t' * w x' y' z' t') x y z t =
      partialZ ρ x y z t * w x y z t + ρ x y z t * partialZ w x y z t :=
    (hρ_z.hasDerivAt.mul hw_z.hasDerivAt).deriv
  rw [hmass_x, hmass_y, hmass_z] at hmass
  have hkin_t_diff : DifferentiableAt ℝ (fun t' ↦
      (ρ x y z t' / 2) * (u x y z t' ^ 2 + v x y z t' ^ 2 + w x y z t' ^ 2)) t :=
    (hρ_t.div_const 2).mul (((hu_t.pow 2).add (hv_t.pow 2)).add (hw_t.pow 2))
  have hint_t : HasDerivAt (fun t' ↦ ρ x y z t' * e (ρ x y z t'))
      (partialT ρ x y z t * e (ρ x y z t) +
        ρ x y z t * (deriv e (ρ x y z t) * partialT ρ x y z t)) t :=
    hρ_t.hasDerivAt.mul (he_diff.hasDerivAt.comp t hρ_t.hasDerivAt)
  have hE_t : partialT (fun x' y' z' t' ↦
      (ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
      ρ x' y' z' t' * e (ρ x' y' z' t')) x y z t =
      partialT (fun x' y' z' t' ↦
        (ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2)) x y z t +
      (partialT ρ x y z t * e (ρ x y z t) +
        ρ x y z t * (deriv e (ρ x y z t) * partialT ρ x y z t)) :=
    (hkin_t_diff.hasDerivAt.add hint_t).deriv
  have hflx_diff : DifferentiableAt ℝ (fun x' ↦ fluidFluxX ρ p u v w x' y z t) x :=
    hu_x.mul (hp_x.add ((hρ_x.div_const 2).mul (((hu_x.pow 2).add (hv_x.pow 2)).add (hw_x.pow 2))))
  have hfly_diff : DifferentiableAt ℝ (fun y' ↦ fluidFluxY ρ p u v w x y' z t) y :=
    hv_y.mul (hp_y.add ((hρ_y.div_const 2).mul (((hu_y.pow 2).add (hv_y.pow 2)).add (hw_y.pow 2))))
  have hflz_diff : DifferentiableAt ℝ (fun z' ↦ fluidFluxZ ρ p u v w x y z' t) z :=
    hw_z.mul (hp_z.add ((hρ_z.div_const 2).mul (((hu_z.pow 2).add (hv_z.pow 2)).add (hw_z.pow 2))))
  have hSx : partialX (fun x' y' z' t' ↦
      ((ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
        ρ x' y' z' t' * e (ρ x' y' z' t') + p x' y' z' t') * u x' y' z' t') x y z t =
      partialX (fluidFluxX ρ p u v w) x y z t +
      ((partialX ρ x y z t * e (ρ x y z t) +
        ρ x y z t * (deriv e (ρ x y z t) * partialX ρ x y z t)) * u x y z t +
        ρ x y z t * e (ρ x y z t) * partialX u x y z t) := by
    have hsplit : (fun x' ↦
        ((ρ x' y z t / 2) * (u x' y z t ^ 2 + v x' y z t ^ 2 + w x' y z t ^ 2) +
          ρ x' y z t * e (ρ x' y z t) + p x' y z t) * u x' y z t) =
        fun x' ↦ fluidFluxX ρ p u v w x' y z t +
          (ρ x' y z t * e (ρ x' y z t)) * u x' y z t := by
      ext x'; unfold fluidFluxX; ring
    have hd_sum : HasDerivAt
        (fun x' ↦ fluidFluxX ρ p u v w x' y z t + (ρ x' y z t * e (ρ x' y z t)) * u x' y z t)
        (partialX (fluidFluxX ρ p u v w) x y z t +
          ((partialX ρ x y z t * e (ρ x y z t) +
            ρ x y z t * (deriv e (ρ x y z t) * partialX ρ x y z t)) * u x y z t +
            ρ x y z t * e (ρ x y z t) * partialX u x y z t)) x :=
      hflx_diff.hasDerivAt.add
        ((hρ_x.hasDerivAt.mul (he_diff.hasDerivAt.comp x hρ_x.hasDerivAt)).mul hu_x.hasDerivAt)
    unfold partialX
    rw [hsplit]
    exact hd_sum.deriv
  have hSy : partialY (fun x' y' z' t' ↦
      ((ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
        ρ x' y' z' t' * e (ρ x' y' z' t') + p x' y' z' t') * v x' y' z' t') x y z t =
      partialY (fluidFluxY ρ p u v w) x y z t +
      ((partialY ρ x y z t * e (ρ x y z t) +
        ρ x y z t * (deriv e (ρ x y z t) * partialY ρ x y z t)) * v x y z t +
        ρ x y z t * e (ρ x y z t) * partialY v x y z t) := by
    have hsplit : (fun y' ↦
        ((ρ x y' z t / 2) * (u x y' z t ^ 2 + v x y' z t ^ 2 + w x y' z t ^ 2) +
          ρ x y' z t * e (ρ x y' z t) + p x y' z t) * v x y' z t) =
        fun y' ↦ fluidFluxY ρ p u v w x y' z t +
          (ρ x y' z t * e (ρ x y' z t)) * v x y' z t := by
      ext y'; unfold fluidFluxY; ring
    have hd_sum : HasDerivAt
        (fun y' ↦ fluidFluxY ρ p u v w x y' z t + (ρ x y' z t * e (ρ x y' z t)) * v x y' z t)
        (partialY (fluidFluxY ρ p u v w) x y z t +
          ((partialY ρ x y z t * e (ρ x y z t) +
            ρ x y z t * (deriv e (ρ x y z t) * partialY ρ x y z t)) * v x y z t +
            ρ x y z t * e (ρ x y z t) * partialY v x y z t)) y :=
      hfly_diff.hasDerivAt.add
        ((hρ_y.hasDerivAt.mul (he_diff.hasDerivAt.comp y hρ_y.hasDerivAt)).mul hv_y.hasDerivAt)
    unfold partialY
    rw [hsplit]
    exact hd_sum.deriv
  have hSz : partialZ (fun x' y' z' t' ↦
      ((ρ x' y' z' t' / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2) +
        ρ x' y' z' t' * e (ρ x' y' z' t') + p x' y' z' t') * w x' y' z' t') x y z t =
      partialZ (fluidFluxZ ρ p u v w) x y z t +
      ((partialZ ρ x y z t * e (ρ x y z t) +
        ρ x y z t * (deriv e (ρ x y z t) * partialZ ρ x y z t)) * w x y z t +
        ρ x y z t * e (ρ x y z t) * partialZ w x y z t) := by
    have hsplit : (fun z' ↦
        ((ρ x y z' t / 2) * (u x y z' t ^ 2 + v x y z' t ^ 2 + w x y z' t ^ 2) +
          ρ x y z' t * e (ρ x y z' t) + p x y z' t) * w x y z' t) =
        fun z' ↦ fluidFluxZ ρ p u v w x y z' t +
          (ρ x y z' t * e (ρ x y z' t)) * w x y z' t := by
      ext z'; unfold fluidFluxZ; ring
    have hd_sum : HasDerivAt
        (fun z' ↦ fluidFluxZ ρ p u v w x y z' t + (ρ x y z' t * e (ρ x y z' t)) * w x y z' t)
        (partialZ (fluidFluxZ ρ p u v w) x y z t +
          ((partialZ ρ x y z t * e (ρ x y z t) +
            ρ x y z t * (deriv e (ρ x y z t) * partialZ ρ x y z t)) * w x y z t +
            ρ x y z t * e (ρ x y z t) * partialZ w x y z t)) z :=
      hflz_diff.hasDerivAt.add
        ((hρ_z.hasDerivAt.mul (he_diff.hasDerivAt.comp z hρ_z.hasDerivAt)).mul hw_z.hasDerivAt)
    unfold partialZ
    rw [hsplit]
    exact hd_sum.deriv
  unfold energyContinuity energyBalance
  unfold div3 at hmech ⊢
  rw [hE_t, hSx, hSy, hSz]
  linear_combination hmech + (e (ρ x y z t) + ρ x y z t * deriv e (ρ x y z t)) * hmass -
    (partialX u x y z t + partialY v x y z t + partialZ w x y z t) * hthermo

/-- §5, Eqs. (37), (42) (p. 427): Exact local energy conservation for an incompressible ideal
fluid (`∇ · u = 0`, constant density `ρ`): `J = (1/2) ρ |u|²` and `S = (J + p) u` satisfy
`∂_t J + ∇ · S = 0`. -/
theorem incompressible_fluid_energy_continuity {ρ₀ : ℝ} {p u v w : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x y z t : ℝ}
    (hp_x : DifferentiableAt ℝ (fun x' ↦ p x' y z t) x)
    (hp_y : DifferentiableAt ℝ (fun y' ↦ p x y' z t) y)
    (hp_z : DifferentiableAt ℝ (fun z' ↦ p x y z' t) z)
    (hu_t : DifferentiableAt ℝ (fun t' ↦ u x y z t') t)
    (hv_t : DifferentiableAt ℝ (fun t' ↦ v x y z t') t)
    (hw_t : DifferentiableAt ℝ (fun t' ↦ w x y z t') t)
    (hu_x : DifferentiableAt ℝ (fun x' ↦ u x' y z t) x)
    (hu_y : DifferentiableAt ℝ (fun y' ↦ u x y' z t) y)
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u x y z' t) z)
    (hv_x : DifferentiableAt ℝ (fun x' ↦ v x' y z t) x)
    (hv_y : DifferentiableAt ℝ (fun y' ↦ v x y' z t) y)
    (hv_z : DifferentiableAt ℝ (fun z' ↦ v x y z' t) z)
    (hw_x : DifferentiableAt ℝ (fun x' ↦ w x' y z t) x)
    (hw_y : DifferentiableAt ℝ (fun y' ↦ w x y' z t) y)
    (hw_z : DifferentiableAt ℝ (fun z' ↦ w x y z' t) z)
    (hdiv0 : div3 u v w x y z t = 0)
    (heuler_x : ρ₀ * (partialT u x y z t + u x y z t * partialX u x y z t +
      v x y z t * partialY u x y z t + w x y z t * partialZ u x y z t) = -partialX p x y z t)
    (heuler_y : ρ₀ * (partialT v x y z t + u x y z t * partialX v x y z t +
      v x y z t * partialY v x y z t + w x y z t * partialZ v x y z t) = -partialY p x y z t)
    (heuler_z : ρ₀ * (partialT w x y z t + u x y z t * partialX w x y z t +
      v x y z t * partialY w x y z t + w x y z t * partialZ w x y z t) = -partialZ p x y z t) :
    energyContinuity
      (fun x' y' z' t' ↦
        (ρ₀ / 2) * (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2))
      (fluidFluxX (fun _ _ _ _ ↦ ρ₀) p u v w)
      (fluidFluxY (fun _ _ _ _ ↦ ρ₀) p u v w)
      (fluidFluxZ (fun _ _ _ _ ↦ ρ₀) p u v w) x y z t := by
  have hmass : partialT (fun _ _ _ _ ↦ ρ₀) x y z t +
      partialX (fun x' y' z' t' ↦ ρ₀ * u x' y' z' t') x y z t +
      partialY (fun x' y' z' t' ↦ ρ₀ * v x' y' z' t') x y z t +
      partialZ (fun x' y' z' t' ↦ ρ₀ * w x' y' z' t') x y z t = 0 := by
    have h0 : partialT (fun _ _ _ _ ↦ ρ₀) x y z t = 0 := by simp [partialT]
    have hx : partialX (fun x' y' z' t' ↦ ρ₀ * u x' y' z' t') x y z t = ρ₀ * partialX u x y z t :=
      (hu_x.hasDerivAt.const_mul ρ₀).deriv
    have hy : partialY (fun x' y' z' t' ↦ ρ₀ * v x' y' z' t') x y z t = ρ₀ * partialY v x y z t :=
      (hv_y.hasDerivAt.const_mul ρ₀).deriv
    have hz : partialZ (fun x' y' z' t' ↦ ρ₀ * w x' y' z' t') x y z t = ρ₀ * partialZ w x y z t :=
      (hw_z.hasDerivAt.const_mul ρ₀).deriv
    rw [h0, hx, hy, hz]
    unfold div3 at hdiv0
    linear_combination ρ₀ * hdiv0
  have hmech := euler_mechanical_energy_identity
    (ρ := fun _ _ _ _ ↦ ρ₀) (differentiableAt_const ρ₀) (differentiableAt_const ρ₀)
    (differentiableAt_const ρ₀) (differentiableAt_const ρ₀) hp_x hp_y hp_z
    hu_t hv_t hw_t hu_x hu_y hu_z hv_x hv_y hv_z hw_x hw_y hw_z
    hmass heuler_x heuler_y heuler_z
  unfold energyContinuity energyBalance
  rw [hdiv0, mul_zero, sub_zero] at hmech
  exact hmech

/-- §5, Eqs. (40), (42)–(48) (pp. 427–428): Umov's incompressible fluid energy-speed theorem.
When `J = (1/2) ρ i²` and `J c = i (p + (1/2) ρ i²)` with `ρ > 0`, `p > 0`, `i > 0`:
1. `i² - i c + 2p/ρ = 0` (Eq. 43),
2. `c = i + 2p/(ρ i)` (corrected Eq. 44),
3. `i < c` (Eq. 47),
4. `c² / 4 ≥ 2p/ρ` (Eq. 46), and
5. `c ≥ √(8p/ρ)` (Eq. 48, Umov's minimum energy propagation speed `c_m`). -/
theorem incompressible_energy_speed_bounds {ρ p i c J : ℝ}
    (hρ : 0 < ρ) (hp : 0 < p) (hi : 0 < i)
    (hJ : J = ρ * i ^ 2 / 2) (hflux : J * c = i * (p + ρ * i ^ 2 / 2)) :
    (i ^ 2 - i * c + 2 * p / ρ = 0) ∧
    (c = i + 2 * p / (ρ * i)) ∧
    (i < c) ∧
    (2 * p / ρ ≤ c ^ 2 / 4) ∧
    (Real.sqrt (8 * p / ρ) ≤ c) := by
  have hquad : i ^ 2 - i * c + 2 * p / ρ = 0 := by
    rw [hJ] at hflux
    have h1 : i * (ρ * (i ^ 2 - i * c) + 2 * p) = 0 := by linear_combination -2 * hflux
    have h2 : ρ * (i ^ 2 - i * c) + 2 * p = 0 := (mul_eq_zero.1 h1).resolve_left hi.ne'
    field_simp
    linear_combination h2
  have hc_eq : c = i + 2 * p / (ρ * i) := by
    have hne : ρ * i ≠ 0 := by positivity
    field_simp at hquad ⊢
    linear_combination -hquad
  have hic : i < c := by
    rw [hc_eq]
    have hpos : 0 < 2 * p / (ρ * i) := by positivity
    linarith
  have hc_pos : 0 < c := lt_trans hi hic
  have hdisc : 2 * p / ρ ≤ c ^ 2 / 4 := by
    have hsq : 0 ≤ (i - c / 2) ^ 2 := sq_nonneg _
    linarith
  have hmin : Real.sqrt (8 * p / ρ) ≤ c := by
    rw [Real.sqrt_le_left hc_pos.le]
    have h4 : 8 * p / ρ = 4 * (2 * p / ρ) := by ring
    linarith
  exact ⟨hquad, hc_eq, hic, hdisc, hmin⟩

/-- §5, Eq. (52) (p. 428): Irrotational incompressible Euler equations in terms of Umov's
energy speed `c` and particle speed `i`: when `∇ × u = 0` and `p/ρ = (c i - i²)/2` (Eq. 43),
`2 ∂_t u + ∂_x (c i) = 0` (and similarly for `v, w`). -/
theorem irrotational_energy_speed_euler {ρ₀ : ℝ} {p u v w ci : ℝ → ℝ → ℝ → ℝ → ℝ}
    {x y z t : ℝ} (hρ₀ : ρ₀ ≠ 0)
    (hu_x : DifferentiableAt ℝ (fun x' ↦ u x' y z t) x)
    (hu_y : DifferentiableAt ℝ (fun y' ↦ u x y' z t) y)
    (hu_z : DifferentiableAt ℝ (fun z' ↦ u x y z' t) z)
    (hv_x : DifferentiableAt ℝ (fun x' ↦ v x' y z t) x)
    (hv_y : DifferentiableAt ℝ (fun y' ↦ v x y' z t) y)
    (hv_z : DifferentiableAt ℝ (fun z' ↦ v x y z' t) z)
    (hw_x : DifferentiableAt ℝ (fun x' ↦ w x' y z t) x)
    (hw_y : DifferentiableAt ℝ (fun y' ↦ w x y' z t) y)
    (hw_z : DifferentiableAt ℝ (fun z' ↦ w x y z' t) z)
    (hci_x : DifferentiableAt ℝ (fun x' ↦ ci x' y z t) x)
    (hci_y : DifferentiableAt ℝ (fun y' ↦ ci x y' z t) y)
    (hci_z : DifferentiableAt ℝ (fun z' ↦ ci x y z' t) z)
    (hrel : ∀ x' y' z' t',
      p x' y' z' t' = (ρ₀ / 2) * (ci x' y' z' t' -
        (u x' y' z' t' ^ 2 + v x' y' z' t' ^ 2 + w x' y' z' t' ^ 2)))
    (hirrot_xy : partialY u x y z t = partialX v x y z t)
    (hirrot_xz : partialZ u x y z t = partialX w x y z t)
    (hirrot_yz : partialZ v x y z t = partialY w x y z t)
    (heuler_x : ρ₀ * (partialT u x y z t + u x y z t * partialX u x y z t +
      v x y z t * partialY u x y z t + w x y z t * partialZ u x y z t) = -partialX p x y z t)
    (heuler_y : ρ₀ * (partialT v x y z t + u x y z t * partialX v x y z t +
      v x y z t * partialY v x y z t + w x y z t * partialZ v x y z t) = -partialY p x y z t)
    (heuler_z : ρ₀ * (partialT w x y z t + u x y z t * partialX w x y z t +
      v x y z t * partialY w x y z t + w x y z t * partialZ w x y z t) = -partialZ p x y z t) :
    (2 * partialT u x y z t + partialX ci x y z t = 0) ∧
    (2 * partialT v x y z t + partialY ci x y z t = 0) ∧
    (2 * partialT w x y z t + partialZ ci x y z t = 0) := by
  have hpx : partialX p x y z t =
      (ρ₀ / 2) * (partialX ci x y z t - 2 * (u x y z t * partialX u x y z t +
        v x y z t * partialX v x y z t + w x y z t * partialX w x y z t)) := by
    have hfun : (fun x' ↦ p x' y z t) = fun x' ↦ (ρ₀ / 2) * (ci x' y z t -
        (u x' y z t ^ 2 + v x' y z t ^ 2 + w x' y z t ^ 2)) := by ext x'; exact hrel x' y z t
    have hd : HasDerivAt (fun x' ↦ (ρ₀ / 2) * (ci x' y z t -
        (u x' y z t ^ 2 + v x' y z t ^ 2 + w x' y z t ^ 2))) _ x :=
      (hci_x.hasDerivAt.sub
        (((hu_x.hasDerivAt.pow 2).add (hv_x.hasDerivAt.pow 2)).add
          (hw_x.hasDerivAt.pow 2))).const_mul (ρ₀ / 2)
    unfold partialX
    rw [hfun, hd.deriv]
    ring
  have hpy : partialY p x y z t =
      (ρ₀ / 2) * (partialY ci x y z t - 2 * (u x y z t * partialY u x y z t +
        v x y z t * partialY v x y z t + w x y z t * partialY w x y z t)) := by
    have hfun : (fun y' ↦ p x y' z t) = fun y' ↦ (ρ₀ / 2) * (ci x y' z t -
        (u x y' z t ^ 2 + v x y' z t ^ 2 + w x y' z t ^ 2)) := by ext y'; exact hrel x y' z t
    have hd : HasDerivAt (fun y' ↦ (ρ₀ / 2) * (ci x y' z t -
        (u x y' z t ^ 2 + v x y' z t ^ 2 + w x y' z t ^ 2))) _ y :=
      (hci_y.hasDerivAt.sub
        (((hu_y.hasDerivAt.pow 2).add (hv_y.hasDerivAt.pow 2)).add
          (hw_y.hasDerivAt.pow 2))).const_mul (ρ₀ / 2)
    unfold partialY
    rw [hfun, hd.deriv]
    ring
  have hpz : partialZ p x y z t =
      (ρ₀ / 2) * (partialZ ci x y z t - 2 * (u x y z t * partialZ u x y z t +
        v x y z t * partialZ v x y z t + w x y z t * partialZ w x y z t)) := by
    have hfun : (fun z' ↦ p x y z' t) = fun z' ↦ (ρ₀ / 2) * (ci x y z' t -
        (u x y z' t ^ 2 + v x y z' t ^ 2 + w x y z' t ^ 2)) := by ext z'; exact hrel x y z' t
    have hd : HasDerivAt (fun z' ↦ (ρ₀ / 2) * (ci x y z' t -
        (u x y z' t ^ 2 + v x y z' t ^ 2 + w x y z' t ^ 2))) _ z :=
      (hci_z.hasDerivAt.sub
        (((hu_z.hasDerivAt.pow 2).add (hv_z.hasDerivAt.pow 2)).add
          (hw_z.hasDerivAt.pow 2))).const_mul (ρ₀ / 2)
    unfold partialZ
    rw [hfun, hd.deriv]
    ring
  refine ⟨?_, ?_, ?_⟩
  · have h : ρ₀ * (2 * partialT u x y z t + partialX ci x y z t) = 0 := by
      linear_combination 2 * heuler_x - 2 * hpx -
        2 * ρ₀ * v x y z t * hirrot_xy - 2 * ρ₀ * w x y z t * hirrot_xz
    exact (mul_eq_zero.1 h).resolve_left hρ₀
  · have h : ρ₀ * (2 * partialT v x y z t + partialY ci x y z t) = 0 := by
      linear_combination 2 * heuler_y - 2 * hpy +
        2 * ρ₀ * u x y z t * hirrot_xy - 2 * ρ₀ * w x y z t * hirrot_yz
    exact (mul_eq_zero.1 h).resolve_left hρ₀
  · have h : ρ₀ * (2 * partialT w x y z t + partialZ ci x y z t) = 0 := by
      linear_combination 2 * heuler_z - 2 * hpz +
        2 * ρ₀ * u x y z t * hirrot_xz + 2 * ρ₀ * v x y z t * hirrot_yz
    exact (mul_eq_zero.1 h).resolve_left hρ₀

/-! ### Section 6: Stationary Flow, Solenoidal Gauge Invariance, & Superposition (Remark 2) -/

/-- Stationary energy flow: when `∂_t J = 0`, Umov's continuity equation (I) reduces to
`∇ · S = 0`. -/
theorem stationary_energy_flow_div_zero {J Sx Sy Sz : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hstat : partialT J x y z t = 0)
    (hcont : energyContinuity J Sx Sy Sz x y z t) :
    div3 Sx Sy Sz x y z t = 0 := by
  unfold energyContinuity energyBalance at hcont
  linarith

/-- Remark 2, Eqs. (4)–(6) (pp. 430–431): Solenoidal gauge invariance of Umov's continuity
equation. Adding a curl `∇ × A` (for a field `A = (Ax, Ay, Az)` whose mixed second partial
derivatives commute) leaves `∇ · S` unchanged, and therefore preserves Eq. (I). -/
theorem solenoidal_flux_invariance {J Sx Sy Sz Ax Ay Az : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hSx : DifferentiableAt ℝ (fun x' ↦ Sx x' y z t) x)
    (hSy : DifferentiableAt ℝ (fun y' ↦ Sy x y' z t) y)
    (hSz : DifferentiableAt ℝ (fun z' ↦ Sz x y z' t) z)
    (hAz_yx : DifferentiableAt ℝ (fun x' ↦ partialY Az x' y z t) x)
    (hAy_zx : DifferentiableAt ℝ (fun x' ↦ partialZ Ay x' y z t) x)
    (hAx_zy : DifferentiableAt ℝ (fun y' ↦ partialZ Ax x y' z t) y)
    (hAz_xy : DifferentiableAt ℝ (fun y' ↦ partialX Az x y' z t) y)
    (hAy_xz : DifferentiableAt ℝ (fun z' ↦ partialX Ay x y z' t) z)
    (hAx_yz : DifferentiableAt ℝ (fun z' ↦ partialY Ax x y z' t) z)
    (hcomm_xy : partialX (partialY Az) x y z t = partialY (partialX Az) x y z t)
    (hcomm_xz : partialX (partialZ Ay) x y z t = partialZ (partialX Ay) x y z t)
    (hcomm_yz : partialY (partialZ Ax) x y z t = partialZ (partialY Ax) x y z t)
    (hcont : energyContinuity J Sx Sy Sz x y z t) :
    energyContinuity J
      (fun x' y' z' t' ↦ Sx x' y' z' t' + curlX Ay Az x' y' z' t')
      (fun x' y' z' t' ↦ Sy x' y' z' t' + curlY Ax Az x' y' z' t')
      (fun x' y' z' t' ↦ Sz x' y' z' t' + curlZ Ax Ay x' y' z' t') x y z t := by
  have hx : partialX (fun x' y' z' t' ↦ Sx x' y' z' t' + curlX Ay Az x' y' z' t') x y z t =
      partialX Sx x y z t + (partialX (partialY Az) x y z t - partialX (partialZ Ay) x y z t) := by
    unfold curlX partialX
    exact (hSx.hasDerivAt.add (hAz_yx.hasDerivAt.sub hAy_zx.hasDerivAt)).deriv
  have hy : partialY (fun x' y' z' t' ↦ Sy x' y' z' t' + curlY Ax Az x' y' z' t') x y z t =
      partialY Sy x y z t + (partialY (partialZ Ax) x y z t - partialY (partialX Az) x y z t) := by
    unfold curlY partialY
    exact (hSy.hasDerivAt.add (hAx_zy.hasDerivAt.sub hAz_xy.hasDerivAt)).deriv
  have hz : partialZ (fun x' y' z' t' ↦ Sz x' y' z' t' + curlZ Ax Ay x' y' z' t') x y z t =
      partialZ Sz x y z t + (partialZ (partialX Ay) x y z t - partialZ (partialY Ax) x y z t) := by
    unfold curlZ partialZ
    exact (hSz.hasDerivAt.add (hAy_xz.hasDerivAt.sub hAx_yz.hasDerivAt)).deriv
  unfold energyContinuity energyBalance div3 at hcont ⊢
  rw [hx, hy, hz]
  linear_combination hcont + hcomm_xy - hcomm_xz + hcomm_yz

/-- Linearity / superposition of Umov's local energy continuity equation (I):
any linear combination `(a J₁ + b J₂, a S₁ + b S₂)` of two solutions is again a solution. -/
theorem energy_continuity_superposition {a b : ℝ}
    {J₁ Sx₁ Sy₁ Sz₁ J₂ Sx₂ Sy₂ Sz₂ : ℝ → ℝ → ℝ → ℝ → ℝ} {x y z t : ℝ}
    (hJ₁ : DifferentiableAt ℝ (fun t' ↦ J₁ x y z t') t)
    (hJ₂ : DifferentiableAt ℝ (fun t' ↦ J₂ x y z t') t)
    (hSx₁ : DifferentiableAt ℝ (fun x' ↦ Sx₁ x' y z t) x)
    (hSx₂ : DifferentiableAt ℝ (fun x' ↦ Sx₂ x' y z t) x)
    (hSy₁ : DifferentiableAt ℝ (fun y' ↦ Sy₁ x y' z t) y)
    (hSy₂ : DifferentiableAt ℝ (fun y' ↦ Sy₂ x y' z t) y)
    (hSz₁ : DifferentiableAt ℝ (fun z' ↦ Sz₁ x y z' t) z)
    (hSz₂ : DifferentiableAt ℝ (fun z' ↦ Sz₂ x y z' t) z)
    (h1 : energyContinuity J₁ Sx₁ Sy₁ Sz₁ x y z t)
    (h2 : energyContinuity J₂ Sx₂ Sy₂ Sz₂ x y z t) :
    energyContinuity
      (fun x' y' z' t' ↦ a * J₁ x' y' z' t' + b * J₂ x' y' z' t')
      (fun x' y' z' t' ↦ a * Sx₁ x' y' z' t' + b * Sx₂ x' y' z' t')
      (fun x' y' z' t' ↦ a * Sy₁ x' y' z' t' + b * Sy₂ x' y' z' t')
      (fun x' y' z' t' ↦ a * Sz₁ x' y' z' t' + b * Sz₂ x' y' z' t') x y z t := by
  have ht : partialT (fun x' y' z' t' ↦ a * J₁ x' y' z' t' + b * J₂ x' y' z' t') x y z t =
      a * partialT J₁ x y z t + b * partialT J₂ x y z t :=
    ((hJ₁.hasDerivAt.const_mul a).add (hJ₂.hasDerivAt.const_mul b)).deriv
  have hx : partialX (fun x' y' z' t' ↦ a * Sx₁ x' y' z' t' + b * Sx₂ x' y' z' t') x y z t =
      a * partialX Sx₁ x y z t + b * partialX Sx₂ x y z t :=
    ((hSx₁.hasDerivAt.const_mul a).add (hSx₂.hasDerivAt.const_mul b)).deriv
  have hy : partialY (fun x' y' z' t' ↦ a * Sy₁ x' y' z' t' + b * Sy₂ x' y' z' t') x y z t =
      a * partialY Sy₁ x y z t + b * partialY Sy₂ x y z t :=
    ((hSy₁.hasDerivAt.const_mul a).add (hSy₂.hasDerivAt.const_mul b)).deriv
  have hz : partialZ (fun x' y' z' t' ↦ a * Sz₁ x' y' z' t' + b * Sz₂ x' y' z' t') x y z t =
      a * partialZ Sz₁ x y z t + b * partialZ Sz₂ x y z t :=
    ((hSz₁.hasDerivAt.const_mul a).add (hSz₂.hasDerivAt.const_mul b)).deriv
  unfold energyContinuity energyBalance div3 at h1 h2 ⊢
  rw [ht, hx, hy, hz]
  linear_combination a * h1 + b * h2

end SovietLean.Umov1874
