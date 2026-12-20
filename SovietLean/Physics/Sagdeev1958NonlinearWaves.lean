module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sagdeev (1958), *On nonlinear motions of a rarefied plasma in a magnetic field*

Entry: `entries/physics/1958-sagdeev-nonlinear-plasma-waves/`.

This module formalizes the core mathematical results of R. Z. Sagdeev's foundational 1958 paper
«О нелинейных движениях разреженной плазмы в магнитном поле» (*Физика плазмы и проблема
управляемых термоядерных реакций*, т. 4, с. 384–390, Изд-во АН СССР, Москва, 1958; English
translation in *Plasma Physics and the Problem of Controlled Thermonuclear Reactions*, Vol. 4,
ed. M. A. Leontovich, pp. 454–460, Pergamon Press, 1960).

## Physical setting and equations

Consider a one-dimensional stationary nonlinear magnetosonic wave propagating perpendicular to
a uniform magnetic field `H₀` in a cold, collisionless, quasineutral plasma (`n_e = n_i = n`,
`m_e ≪ M_i`). Passing to the wave frame `ξ = (x - u t) / δ_e` normalized to the electron
inertial skin depth `δ_e = c / ω_pe`, with Alfvén–Mach number `M_A = u / v_A`, normalized
magnetic field `h(ξ) = H(ξ) / H₀`, normalized ion flow speed `w = v_x / u`, normalized density
`ν = n / n₀`, and normalized electrostatic potential `φ̃ = e φ / ((1/2) M_i u²)`:

1. **Steady-state conservation laws:** Continuity (`ν w = 1`), total `x`-momentum conservation
   (`M_A² (w - 1) + (h² - 1) / 2 = 0`), and ion energy conservation give
   ```
     w(h) = 1 - (h² - 1) / (2 M_A²),    ν(h) = w(h)⁻¹,    φ̃(h) = 1 - w(h)².
   ```
2. **Nonlinear wave ODE and Sagdeev pseudopotential:** Eliminating the transverse electron
   current via Ampère's law yields the dimensionless ODE
   ```
     d/dξ (w(h) dh/dξ) = h - 1 / w(h).
   ```
   Multiplying by `w(h) dh/dξ` produces the exact energy first integral
   ```
     (1/2) (w(h) dh/dξ)² + Φ_{M_A}(h) = 0,
     Φ_{M_A}(h) = (h² - 1)² / (8 M_A²) - (h - 1)² / 2
                = ((h - 1)² / 2) ((h + 1)² / (4 M_A²) - 1).
   ```
3. **Soliton amplitude and critical Alfvén–Mach number `M_A = 2`:**
   * For sub-Alfvénic speeds `0 < M_A ≤ 1`, `Φ_{M_A}(h) > 0` for all `h > 1`, so no compressive
     solitary wave exists.
   * For `M_A > 1`, `Φ_{M_A}` forms a negative potential well on `(1, 2 M_A - 1)` with exact
     maximum magnetic field `h_max = 2 M_A - 1`, crest velocity `w(h_max) = (2 - M_A) / M_A`,
     and crest potential `φ̃(h_max) = 4 (M_A - 1) / M_A²`.
   * Thus `w > 0` holds across the entire pulse if and only if `M_A < 2`. At the critical
     Alfvén–Mach number `M_A = 2`, `h_max = 3`, `w(3) = 0`, and `φ̃(3) = 1`
     (`e φ_max = (1/2) M_i u²`): ions stagnate and reflect at the crest (wave breaking / onset of
     multi-stream motion). For `M_A > 2`, wave breaking occurs at
     `h_break = √(1 + 2 M_A²) < 2 M_A - 1` strictly before the magnetic turning point.
4. **Exact arbitrary-amplitude closed-form soliton:** In the Lagrangian coordinate `τ` defined by
   `dξ/dτ = w(h(τ))`, the exact finite-amplitude solitary wave is
   ```
     h(τ) = 1 + 2 (M_A² - 1) / (M_A cosh(κ τ) + 1),   κ = √(M_A² - 1) / M_A,
     ξ(τ) = τ - 2 √(M_A² - 1) sinh(κ τ) / (M_A cosh(κ τ) + 1).
   ```
   For `1 < M_A < 2`, `ξ` is a smooth strictly increasing bijection `ℝ → ℝ`, yielding a global
   smooth Eulerian soliton solution of Sagdeev's ODE on `ℝ`. At `M_A = 2`, `ξ'(0) = 0`, and for
   `M_A > 2`, `ξ'(0) < 0` (overturning).
5. **Small-amplitude KdV limit:** Expanding `Φ_{M_A}(1 + δ)` yields the exact polynomial identity
   ```
     Φ_{M_A}(1 + δ) = -((M_A² - 1) / (2 M_A²)) δ² + (1 / (2 M_A²)) δ³ + (1 / (8 M_A²)) δ⁴,
   ```
   whose cubic truncation admits the explicit `sech²` KdV soliton
   `δ(ξ) = (M_A² - 1) sech²((√(M_A² - 1) / (2 M_A)) ξ)`.

## Formal version and match with the paper

| Paper | Lean | Status |
|---|---|---|
| Steady momentum & continuity | `momentum_conservation_iff`, `continuity_eq` | proved |
| Ion energy ⇒ `φ̃ = 1 - w²` | `electrostaticPotential_from_ion_energy` | proved |
| Positivity `w > 0 ⇔ h² < 1 + 2 M_A²` | `fluidVelocity_pos_iff` | proved |
| Factored Sagdeev potential `Φ_{M_A}` | `sagdeevPotential_factored` | proved |
| `Φ' = 1 - h w` & `Φ''(1) < 0 ⇔ M_A > 1` | `hasDerivAt_sagdeevPotential`, `..._neg_iff` | proved |
| Exact energy first integral | `sagdeev_first_integral` | proved |
| Sub-Alfvénic non-existence (`M_A ≤ 1`) | `no_compressive_soliton_of_subAlfvenic` | proved |
| Well `(1, 2 M_A - 1)` & bound | `sagdeevPotential_neg_iff_of_gt_one` | proved |
| Crest values `w`, `φ̃` | `crest_values_at_maxField` | proved |
| Critical `M_A = 2` (`h_max = 3`) | `critical_mach_two_breaking` | proved |
| Supercritical breaking (`M_A ≥ 2`) | `supercritical_wave_breaking` | proved |
| Closed-form Lagrangian soliton | `exactSolitonField_energy_eq`, `_second_ode` | proved |
| Global Eulerian soliton (`1 < M_A < 2`) | `exists_eulerian_soliton` | proved |
| Quartic expansion & `sech²` KdV | `sagdeevPotential_shift_one`, `kdvSoliton_energy_eq` | proved |
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.Sagdeev1958

/-! ## Section 1: Cold Quasineutral Two-Fluid Steady-State Reduction -/

/-- Normalized fluid velocity `w(h) = v_x / u = 1 - (h² - 1) / (2 M_A²)` obtained from
total longitudinal momentum conservation in the wave frame. -/
noncomputable def fluidVelocity (M h : ℝ) : ℝ :=
  1 - (h ^ 2 - 1) / (2 * M ^ 2)

/-- Normalized plasma density `ν(h) = n / n₀ = w(h)⁻¹` from steady continuity `ν w = 1`. -/
noncomputable def plasmaDensity (M h : ℝ) : ℝ :=
  (fluidVelocity M h)⁻¹

/-- Normalized electrostatic potential `φ̃(h) = e φ / ((1/2) M_i u²) = 1 - w(h)²` from
ion energy conservation `(1/2) M_i v_x² + e φ = (1/2) M_i u²`. -/
noncomputable def electrostaticPotential (M h : ℝ) : ℝ :=
  1 - (fluidVelocity M h) ^ 2

/-- Wave-breaking magnetic field `h_break = √(1 + 2 M_A²)` where `w(h)` vanishes and
the plasma density diverges. -/
noncomputable def breakingField (M : ℝ) : ℝ :=
  Real.sqrt (1 + 2 * M ^ 2)

/-- **Total longitudinal momentum conservation**: for `M_A ≠ 0`,
`M_A² (w - 1) + (h² - 1) / 2 = 0` holds if and only if `w = 1 - (h² - 1) / (2 M_A²)`. -/
theorem momentum_conservation_iff {M h w : ℝ} (hM : M ≠ 0) :
    M ^ 2 * (w - 1) + (h ^ 2 - 1) / 2 = 0 ↔ w = fluidVelocity M h := by
  unfold fluidVelocity
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  constructor
  · intro hmom
    field_simp
    linarith
  · intro hw
    rw [hw]
    field_simp
    ring

/-- **Steady-state continuity**: whenever `w(h) ≠ 0`, `ν(h) w(h) = 1`. -/
theorem continuity_eq {M h : ℝ} (hw : fluidVelocity M h ≠ 0) :
    plasmaDensity M h * fluidVelocity M h = 1 := by
  unfold plasmaDensity
  exact inv_mul_cancel₀ hw

theorem fluidVelocity_at_one (M : ℝ) : fluidVelocity M 1 = 1 := by
  unfold fluidVelocity
  ring

theorem plasmaDensity_at_one (M : ℝ) : plasmaDensity M 1 = 1 := by
  unfold plasmaDensity
  rw [fluidVelocity_at_one, inv_one]

theorem electrostaticPotential_at_one (M : ℝ) : electrostaticPotential M 1 = 0 := by
  unfold electrostaticPotential
  rw [fluidVelocity_at_one]
  ring

/-- **Ion energy conservation**: in the wave frame, `(1/2) m v² + e φ = (1/2) m u²` with
`v = u w` implies the normalized potential `e φ / ((1/2) m u²) = 1 - w²`. -/
theorem electrostaticPotential_from_ion_energy {m u v eφ w : ℝ}
    (hm : m ≠ 0) (hu : u ≠ 0) (hv : v = u * w)
    (hen : m * v ^ 2 / 2 + eφ = m * u ^ 2 / 2) :
    eφ / (m * u ^ 2 / 2) = 1 - w ^ 2 := by
  have hden : m * u ^ 2 / 2 ≠ 0 := by
    have : m * u ^ 2 ≠ 0 := mul_ne_zero hm (pow_ne_zero 2 hu)
    exact div_ne_zero this two_ne_zero
  have heφ : eφ = m * u ^ 2 / 2 * (1 - w ^ 2) := by
    rw [hv] at hen
    linarith
  rw [heφ, mul_div_cancel_left₀ _ hden]

/-- **Positivity of the fluid velocity**: for `M_A ≠ 0`, `w(h) > 0` if and only if
`h² < 1 + 2 M_A²`. -/
theorem fluidVelocity_pos_iff {M h : ℝ} (hM : M ≠ 0) :
    0 < fluidVelocity M h ↔ h ^ 2 < 1 + 2 * M ^ 2 := by
  unfold fluidVelocity
  have h2M2 : 0 < 2 * M ^ 2 := by positivity
  rw [sub_pos, div_lt_one h2M2]
  constructor <;> intro h' <;> linarith

/-- **Breaking-field characterization**: for `M_A ≠ 0` and `h ≥ 0`, `w(h) > 0` if and only if
`h < √(1 + 2 M_A²)`. -/
theorem fluidVelocity_pos_iff_lt_breakingField {M h : ℝ} (hM : M ≠ 0) (hh : 0 ≤ h) :
    0 < fluidVelocity M h ↔ h < breakingField M := by
  rw [fluidVelocity_pos_iff hM]
  unfold breakingField
  have hnonneg : 0 ≤ 1 + 2 * M ^ 2 := by positivity
  constructor
  · intro hsq
    have := Real.sqrt_lt_sqrt (sq_nonneg h) hsq
    rwa [Real.sqrt_sq hh] at this
  · intro hlt
    have := mul_self_lt_mul_self hh hlt
    rw [← sq, Real.mul_self_sqrt hnonneg] at this
    exact this

/-- **Stagnation at the breaking field**: at `h = √(1 + 2 M_A²)`, the fluid velocity vanishes
and the electrostatic potential equals the full upstream ion kinetic energy (`φ̃ = 1`). -/
theorem fluidVelocity_at_breakingField {M : ℝ} (hM : M ≠ 0) :
    fluidVelocity M (breakingField M) = 0 ∧ electrostaticPotential M (breakingField M) = 1 := by
  have hnonneg : 0 ≤ 1 + 2 * M ^ 2 := by positivity
  have hsq : (breakingField M) ^ 2 = 1 + 2 * M ^ 2 := Real.sq_sqrt hnonneg
  have hw : fluidVelocity M (breakingField M) = 0 := by
    unfold fluidVelocity
    rw [hsq]
    have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
    field_simp
    ring
  refine ⟨hw, ?_⟩
  unfold electrostaticPotential
  rw [hw]
  ring

/-- `w(h)` is strictly decreasing in `h` on `[0, ∞)`. -/
theorem fluidVelocity_strictAntiOn {M : ℝ} (hM : M ≠ 0) :
    StrictAntiOn (fluidVelocity M) (Set.Ici 0) := by
  intro h₁ hh₁ h₂ hh₂ hlt
  unfold fluidVelocity
  have h2M2 : 0 < 2 * M ^ 2 := by positivity
  have hsq : h₁ ^ 2 < h₂ ^ 2 := by nlinarith [mem_Ici.mp hh₁]
  have hdiv : (h₁ ^ 2 - 1) / (2 * M ^ 2) < (h₂ ^ 2 - 1) / (2 * M ^ 2) :=
    div_lt_div_of_pos_right (by linarith) h2M2
  linarith

/-! ## Section 2: The Sagdeev Potential and Exact Energy First Integral -/

/-- The **Sagdeev pseudopotential** for perpendicular cold magnetosonic waves:
`Φ_{M_A}(h) = (h² - 1)² / (8 M_A²) - (h - 1)² / 2`. -/
noncomputable def sagdeevPotential (M h : ℝ) : ℝ :=
  (h ^ 2 - 1) ^ 2 / (8 * M ^ 2) - (h - 1) ^ 2 / 2

/-- The effective mechanical energy `(1/2) (w(h) h')² + Φ_{M_A}(h)` of the stationary
nonlinear wave. -/
noncomputable def sagdeevEnergy (M : ℝ) (h h' : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (fluidVelocity M (h ξ) * h' ξ) ^ 2 / 2 + sagdeevPotential M (h ξ)

/-- **Factored form of the Sagdeev potential**:
`Φ_{M_A}(h) = ((h - 1)² / 2) ((h + 1)² / (4 M_A²) - 1)`. -/
theorem sagdeevPotential_factored {M h : ℝ} (hM : M ≠ 0) :
    sagdeevPotential M h = (h - 1) ^ 2 / 2 * ((h + 1) ^ 2 / (4 * M ^ 2) - 1) := by
  unfold sagdeevPotential
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp
  ring

theorem sagdeevPotential_at_one (M : ℝ) : sagdeevPotential M 1 = 0 := by
  unfold sagdeevPotential
  ring

/-- **Exact derivative of the Sagdeev potential**:
`Φ'_{M_A}(h) = 1 - h w(h)` for all `h ∈ ℝ` and `M_A ≠ 0`. -/
theorem hasDerivAt_sagdeevPotential {M : ℝ} (hM : M ≠ 0) (h : ℝ) :
    HasDerivAt (sagdeevPotential M) (1 - h * fluidVelocity M h) h := by
  unfold sagdeevPotential
  have h1 : HasDerivAt (fun x : ℝ => (x ^ 2 - 1) ^ 2 / (8 * M ^ 2))
      (2 * (h ^ 2 - 1) ^ (2 - 1) * (2 * h ^ (2 - 1)) / (8 * M ^ 2)) h := by
    have ha : HasDerivAt (fun x : ℝ => x ^ 2 - 1) (2 * h ^ (2 - 1)) h :=
      (hasDerivAt_pow 2 h).sub_const 1
    exact (ha.pow 2).div_const (8 * M ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => (x - 1) ^ 2 / 2)
      (2 * (h - 1) ^ (2 - 1) * 1 / 2) h := by
    have hb : HasDerivAt (fun x : ℝ => x - 1) 1 h := (hasDerivAt_id h).sub_const 1
    exact (hb.pow 2).div_const 2
  convert h1.sub h2 using 1
  unfold fluidVelocity
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp
  ring

/-- **Second derivative of the Sagdeev potential at equilibrium `h = 1`**:
`Φ''_{M_A}(1) = -(M_A² - 1) / M_A²`. -/
theorem sagdeevPotential_second_deriv_at_one {M : ℝ} (hM : M ≠ 0) :
    HasDerivAt (fun h => 1 - h * fluidVelocity M h) (-(M ^ 2 - 1) / M ^ 2) 1 := by
  have heq : (fun h : ℝ => 1 - h * fluidVelocity M h) =
      (fun h : ℝ => 1 - h + (h ^ 3 - h) / (2 * M ^ 2)) := by
    ext h
    unfold fluidVelocity
    have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
    field_simp
    ring
  rw [heq]
  have h1 : HasDerivAt (fun h : ℝ => 1 - h) (-1) (1 : ℝ) := by
    have hsub : HasDerivAt (fun h : ℝ => (1 : ℝ) - h) (0 - 1) (1 : ℝ) :=
      (hasDerivAt_const (1 : ℝ) (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))
    simpa using hsub
  have h2 : HasDerivAt (fun h : ℝ => (h ^ 3 - h) / (2 * M ^ 2))
      ((3 * (1 : ℝ) ^ (3 - 1) - 1) / (2 * M ^ 2)) (1 : ℝ) :=
    ((hasDerivAt_pow 3 (1 : ℝ)).sub (hasDerivAt_id (1 : ℝ))).div_const (2 * M ^ 2)
  convert h1.add h2 using 1
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp
  ring

/-- **Alfvén-supersonic instability of the equilibrium `h = 1`**: for `M_A > 0`,
`Φ''_{M_A}(1) < 0` if and only if `M_A > 1`. -/
theorem sagdeevPotential_second_deriv_at_one_neg_iff {M : ℝ} (hM : 0 < M) :
    -(M ^ 2 - 1) / M ^ 2 < 0 ↔ 1 < M := by
  have hM2 : 0 < M ^ 2 := by positivity
  rw [div_lt_iff₀ hM2, zero_mul]
  constructor <;> intro h <;> nlinarith

/-- **Conservation of the Sagdeev energy along solutions of the nonlinear wave ODE**:
if `d/dξ (w(h) h') = h - 1 / w(h)` at `ξ` (with `w(h(ξ)) ≠ 0`), then the derivative of
`(1/2) (w(h) h')² + Φ_{M_A}(h)` vanishes at `ξ`. -/
theorem sagdeev_energy_hasDerivAt_zero {M : ℝ} (hM : M ≠ 0) {h h' : ℝ → ℝ} {ξ : ℝ}
    (hh : HasDerivAt h (h' ξ) ξ)
    (hw : fluidVelocity M (h ξ) ≠ 0)
    (hode : HasDerivAt (fun x => fluidVelocity M (h x) * h' x)
      (h ξ - (fluidVelocity M (h ξ))⁻¹) ξ) :
    HasDerivAt (sagdeevEnergy M h h') 0 ξ := by
  unfold sagdeevEnergy
  have hkin : HasDerivAt (fun x => (fluidVelocity M (h x) * h' x) ^ 2 / 2)
      (2 * (fluidVelocity M (h ξ) * h' ξ) ^ (2 - 1) * (h ξ - (fluidVelocity M (h ξ))⁻¹) / 2) ξ :=
    (hode.pow 2).div_const 2
  have hpot : HasDerivAt (fun x => sagdeevPotential M (h x))
      ((1 - h ξ * fluidVelocity M (h ξ)) * h' ξ) ξ :=
    (hasDerivAt_sagdeevPotential hM (h ξ)).comp ξ hh
  convert hkin.add hpot using 1
  field_simp
  ring

/-- **Exact Sagdeev (1958) energy first integral**: any global solution of
`d/dξ (w(h) h') = h - 1 / w(h)` with `w(h) ≠ 0` satisfying solitary-wave boundary conditions
`h(ξ) → 1` and `h'(ξ) → 0` as `ξ → +∞` obeys
`(1/2) (w(h(ξ)) h'(ξ))² + Φ_{M_A}(h(ξ)) = 0` for every `ξ ∈ ℝ`. -/
theorem sagdeev_first_integral {M : ℝ} (hM : M ≠ 0) {h h' : ℝ → ℝ}
    (hh : ∀ ξ, HasDerivAt h (h' ξ) ξ)
    (hw : ∀ ξ, fluidVelocity M (h ξ) ≠ 0)
    (hode : ∀ ξ, HasDerivAt (fun x => fluidVelocity M (h x) * h' x)
      (h ξ - (fluidVelocity M (h ξ))⁻¹) ξ)
    (hlim : Tendsto h atTop (𝓝 1))
    (h'lim : Tendsto h' atTop (𝓝 0)) (ξ : ℝ) :
    (fluidVelocity M (h ξ) * h' ξ) ^ 2 / 2 + sagdeevPotential M (h ξ) = 0 := by
  have hconst : ∀ x, sagdeevEnergy M h h' x = sagdeevEnergy M h h' ξ := by
    intro x
    exact is_const_of_deriv_eq_zero
      (fun y => (sagdeev_energy_hasDerivAt_zero hM (hh y) (hw y) (hode y)).differentiableAt)
      (fun y => (sagdeev_energy_hasDerivAt_zero hM (hh y) (hw y) (hode y)).deriv) x ξ
  have hw_cont : Continuous (fluidVelocity M) := by
    unfold fluidVelocity
    fun_prop
  have hpot_cont : Continuous (sagdeevPotential M) := by
    unfold sagdeevPotential
    fun_prop
  have hlim_en : Tendsto (sagdeevEnergy M h h') atTop (𝓝 0) := by
    change Tendsto (fun x => (fluidVelocity M (h x) * h' x) ^ 2 / 2 + sagdeevPotential M (h x))
      atTop (𝓝 0)
    have h1 : Tendsto (fun x => fluidVelocity M (h x)) atTop (𝓝 1) := by
      have hc := hw_cont.continuousAt.tendsto.comp hlim
      simpa [Function.comp_def, fluidVelocity_at_one] using hc
    have h2 : Tendsto (fun x => (fluidVelocity M (h x) * h' x) ^ 2 / 2) atTop (𝓝 0) := by
      have hm := h1.mul h'lim
      simpa using (hm.pow 2).div_const 2
    have h3 : Tendsto (fun x => sagdeevPotential M (h x)) atTop (𝓝 0) := by
      have hc := hpot_cont.continuousAt.tendsto.comp hlim
      simpa [Function.comp_def, sagdeevPotential_at_one] using hc
    simpa using h2.add h3
  have hlim_const : Tendsto (sagdeevEnergy M h h') atTop (𝓝 (sagdeevEnergy M h h' ξ)) := by
    have heq : sagdeevEnergy M h h' = fun _ => sagdeevEnergy M h h' ξ := funext hconst
    rw [heq]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique hlim_const hlim_en

/-! ## Section 3: Soliton Amplitude, Potential Well, and Critical Alfvén–Mach Number `M_A = 2` -/

/-- The exact soliton peak magnetic field `h_max = 2 M_A - 1` (Sagdeev 1958). -/
def solitonMaxField (M : ℝ) : ℝ :=
  2 * M - 1

/-- The Sagdeev potential vanishes at the soliton peak `h_max = 2 M_A - 1`. -/
theorem sagdeevPotential_at_maxField {M : ℝ} (hM : M ≠ 0) :
    sagdeevPotential M (solitonMaxField M) = 0 := by
  rw [sagdeevPotential_factored hM]
  unfold solitonMaxField
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp
  ring

/-- **Potential well characterization**: for `M_A > 1` and `h > 1`, `Φ_{M_A}(h) < 0` if and only if
`h < 2 M_A - 1`. -/
theorem sagdeevPotential_neg_iff_of_gt_one {M h : ℝ} (hM : 1 < M) (hh : 1 < h) :
    sagdeevPotential M h < 0 ↔ h < solitonMaxField M := by
  have hM0 : M ≠ 0 := by linarith
  rw [sagdeevPotential_factored hM0]
  unfold solitonMaxField
  have hfac : 0 < (h - 1) ^ 2 / 2 := by
    have : 0 < h - 1 := by linarith
    positivity
  have h4M2 : 0 < 4 * M ^ 2 := by positivity
  rw [mul_neg_iff]
  constructor
  · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
    · rw [sub_neg, div_lt_one h4M2] at hneg
      nlinarith
    · linarith
  · intro hlt
    left
    refine ⟨hfac, ?_⟩
    rw [sub_neg, div_lt_one h4M2]
    nlinarith

/-- **Non-degenerate turning point**: at `h_max = 2 M_A - 1`, the restoring force
`Φ'_{M_A}(h_max) = 2 (M_A - 1)² / M_A` is strictly positive for `M_A > 1`. -/
theorem sagdeevPotential_deriv_at_maxField {M : ℝ} (hM : M ≠ 0) :
    1 - solitonMaxField M * fluidVelocity M (solitonMaxField M) = 2 * (M - 1) ^ 2 / M := by
  unfold solitonMaxField fluidVelocity
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp
  ring

/-- **Sub-Alfvénic non-existence of compressive solitary waves**: for `0 < M_A ≤ 1`,
`Φ_{M_A}(h) > 0` for every `h > 1`, so no zero-energy state can have `h > 1`. -/
theorem no_compressive_soliton_of_subAlfvenic {M h p : ℝ}
    (hM0 : 0 < M) (hM1 : M ≤ 1)
    (hen : p ^ 2 / 2 + sagdeevPotential M h = 0) :
    h ≤ 1 := by
  by_contra hgt
  push Not at hgt
  have hpot : 0 < sagdeevPotential M h := by
    rw [sagdeevPotential_factored hM0.ne']
    have h1 : 0 < (h - 1) ^ 2 / 2 := by
      have : 0 < h - 1 := by linarith
      positivity
    have h4M2 : 0 < 4 * M ^ 2 := by positivity
    have h2 : 0 < (h + 1) ^ 2 / (4 * M ^ 2) - 1 := by
      rw [sub_pos, one_lt_div h4M2]
      nlinarith
    exact mul_pos h1 h2
  have hp : 0 ≤ p ^ 2 / 2 := by positivity
  linarith

/-- **Exact soliton amplitude bound**: for `M_A > 1`, any zero-energy compressive state (`h ≥ 1`)
satisfies `h ≤ 2 M_A - 1`. -/
theorem soliton_amplitude_bound {M h p : ℝ} (hM : 1 < M) (hh : 1 ≤ h)
    (hen : p ^ 2 / 2 + sagdeevPotential M h = 0) :
    h ≤ solitonMaxField M := by
  by_contra hgt
  push Not at hgt
  have h1 : 1 < h := by
    unfold solitonMaxField at hgt
    linarith
  have hM0 : M ≠ 0 := by linarith
  have hpot : 0 < sagdeevPotential M h := by
    rw [sagdeevPotential_factored hM0]
    have ha : 0 < (h - 1) ^ 2 / 2 := by
      have : 0 < h - 1 := by linarith
      positivity
    have h4M2 : 0 < 4 * M ^ 2 := by positivity
    have hb : 0 < (h + 1) ^ 2 / (4 * M ^ 2) - 1 := by
      rw [sub_pos, one_lt_div h4M2]
      unfold solitonMaxField at hgt
      nlinarith
    exact mul_pos ha hb
  have hp : 0 ≤ p ^ 2 / 2 := by positivity
  linarith

/-- **Exact crest values at `h_max = 2 M_A - 1`**:
`w(h_max) = (2 - M_A) / M_A` and `φ̃(h_max) = 4 (M_A - 1) / M_A²`. -/
theorem crest_values_at_maxField {M : ℝ} (hM : M ≠ 0) :
    fluidVelocity M (solitonMaxField M) = (2 - M) / M ∧
    electrostaticPotential M (solitonMaxField M) = 4 * (M - 1) / M ^ 2 := by
  have hw : fluidVelocity M (solitonMaxField M) = (2 - M) / M := by
    unfold fluidVelocity solitonMaxField
    have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
    field_simp
    ring
  refine ⟨hw, ?_⟩
  unfold electrostaticPotential
  rw [hw]
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp
  ring

/-- **Sagdeev's critical Alfvén–Mach number `M_A = 2`**: for `M_A > 0`, the crest velocity
`w(2 M_A - 1)` is strictly positive if and only if `M_A < 2`. -/
theorem fluidVelocity_at_maxField_pos_iff {M : ℝ} (hM : 0 < M) :
    0 < fluidVelocity M (solitonMaxField M) ↔ M < 2 := by
  rw [(crest_values_at_maxField hM.ne').1, div_pos_iff_of_pos_right hM]
  constructor <;> intro h <;> linarith

/-- **Uniform positivity of `w` across subcritical solitons**: for `1 < M_A < 2` and every
`h ∈ [1, 2 M_A - 1]`, `w(h) ≥ (2 - M_A) / M_A > 0`. -/
theorem fluidVelocity_pos_on_soliton_range {M h : ℝ} (hM1 : 1 < M) (hM2 : M < 2)
    (hh1 : 1 ≤ h) (hh2 : h ≤ solitonMaxField M) :
    (2 - M) / M ≤ fluidVelocity M h ∧ 0 < fluidVelocity M h := by
  have hM0 : 0 < M := by linarith
  have hpos : 0 < (2 - M) / M := div_pos (by linarith) hM0
  have hmin : fluidVelocity M (solitonMaxField M) ≤ fluidVelocity M h := by
    rcases eq_or_lt_of_le hh2 with rfl | hlt
    · exact le_rfl
    · exact (fluidVelocity_strictAntiOn hM0.ne' (show (0 : ℝ) ≤ h by linarith)
        (show (0 : ℝ) ≤ solitonMaxField M by unfold solitonMaxField; linarith) hlt).le
  rw [(crest_values_at_maxField hM0.ne').1] at hmin
  exact ⟨hmin, lt_of_lt_of_le hpos hmin⟩

/-- **Exact critical state at `M_A = 2`**: `h_max = 3`, `h_break = 3`, `w(3) = 0` (ion stagnation),
and `φ̃(3) = 1` (`e φ_max = (1/2) M_i u²`). -/
theorem critical_mach_two_breaking :
    solitonMaxField 2 = 3 ∧
    breakingField 2 = 3 ∧
    fluidVelocity 2 3 = 0 ∧
    electrostaticPotential 2 3 = 1 := by
  have hmax : solitonMaxField 2 = 3 := by unfold solitonMaxField; norm_num
  have hbrk : breakingField 2 = 3 := by
    unfold breakingField
    rw [show (1 + 2 * (2 : ℝ) ^ 2 : ℝ) = 3 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)
  have hst := fluidVelocity_at_breakingField (show (2 : ℝ) ≠ 0 by norm_num)
  rw [hbrk] at hst
  exact ⟨hmax, hbrk, hst.1, hst.2⟩

/-- **Supercritical wave breaking (`M_A ≥ 2`)**: the breaking field `h_break = √(1 + 2 M_A²)`
satisfies `1 < h_break ≤ 2 M_A - 1`, `w(h_break) = 0`, and `Φ_{M_A}(h_break) ≤ 0`. -/
theorem supercritical_wave_breaking {M : ℝ} (hM : 2 ≤ M) :
    1 < breakingField M ∧
    breakingField M ≤ solitonMaxField M ∧
    fluidVelocity M (breakingField M) = 0 ∧
    sagdeevPotential M (breakingField M) ≤ 0 := by
  have hM0 : M ≠ 0 := by linarith
  have h1 : 1 < breakingField M := by
    unfold breakingField
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith
  have hle : breakingField M ≤ solitonMaxField M := by
    unfold breakingField solitonMaxField
    rw [Real.sqrt_le_left (by linarith)]
    nlinarith
  have hw := (fluidVelocity_at_breakingField hM0).1
  have hpot : sagdeevPotential M (breakingField M) ≤ 0 := by
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq, sagdeevPotential_at_maxField hM0]
    · exact ((sagdeevPotential_neg_iff_of_gt_one (by linarith) h1).2 hlt).le
  exact ⟨h1, hle, hw, hpot⟩

/-- **Strictly supercritical wave breaking (`M_A > 2`)**: wave breaking `w(h_break) = 0` occurs
strictly before the turning point `2 M_A - 1`, where `Φ_{M_A}(h_break) < 0` (forcing `|h'| → ∞`). -/
theorem strictly_supercritical_wave_breaking {M : ℝ} (hM : 2 < M) :
    breakingField M < solitonMaxField M ∧
    sagdeevPotential M (breakingField M) < 0 := by
  have h1 : 1 < breakingField M := (supercritical_wave_breaking hM.le).1
  have hlt : breakingField M < solitonMaxField M := by
    unfold breakingField solitonMaxField
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  exact ⟨hlt, (sagdeevPotential_neg_iff_of_gt_one (by linarith) h1).2 hlt⟩

/-! ## Section 4: Exact Arbitrary-Amplitude Closed-Form Soliton Solution -/

/-- Inverse soliton width `κ = √(M_A² - 1) / M_A` in the Lagrangian coordinate `τ`
(normalized to the electron skin depth `δ_e = c / ω_pe`). -/
noncomputable def solitonDecayRate (M : ℝ) : ℝ :=
  Real.sqrt (M ^ 2 - 1) / M

/-- Exact arbitrary-amplitude closed-form soliton magnetic field in the Lagrangian coordinate `τ`:
`h(τ) = 1 + 2 (M_A² - 1) / (M_A cosh(κ τ) + 1)`. -/
noncomputable def exactSolitonField (M τ : ℝ) : ℝ :=
  1 + 2 * (M ^ 2 - 1) / (M * Real.cosh (solitonDecayRate M * τ) + 1)

/-- Exact first derivative `dh/dτ` of the closed-form soliton field. -/
noncomputable def exactSolitonDeriv (M τ : ℝ) : ℝ :=
  -2 * (M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) * Real.sinh (solitonDecayRate M * τ) /
    (M * Real.cosh (solitonDecayRate M * τ) + 1) ^ 2

/-- Exact Eulerian spatial coordinate `ξ(τ) = ∫₀^τ w(h(s)) ds` associated with the closed-form
Lagrangian soliton:
`ξ(τ) = τ - 2 √(M_A² - 1) sinh(κ τ) / (M_A cosh(κ τ) + 1)`. -/
noncomputable def exactSolitonCoord (M τ : ℝ) : ℝ :=
  τ - 2 * Real.sqrt (M ^ 2 - 1) * Real.sinh (solitonDecayRate M * τ) /
    (M * Real.cosh (solitonDecayRate M * τ) + 1)

private theorem soliton_denom_pos {M : ℝ} (hM : 1 < M) (τ : ℝ) :
    0 < M * Real.cosh (solitonDecayRate M * τ) + 1 := by
  have hc : 1 ≤ Real.cosh (solitonDecayRate M * τ) := Real.one_le_cosh _
  nlinarith

/-- **Range bounds of the exact soliton**: for `M_A > 1`, `1 < h(τ) ≤ 2 M_A - 1` for all `τ`. -/
theorem exactSolitonField_bounds {M : ℝ} (hM : 1 < M) (τ : ℝ) :
    1 < exactSolitonField M τ ∧ exactSolitonField M τ ≤ solitonMaxField M := by
  unfold exactSolitonField solitonMaxField
  have hden : 0 < M * Real.cosh (solitonDecayRate M * τ) + 1 := soliton_denom_pos hM τ
  have hnum : 0 < 2 * (M ^ 2 - 1) := by nlinarith
  constructor
  · linarith [div_pos hnum hden]
  · have hc : 1 ≤ Real.cosh (solitonDecayRate M * τ) := Real.one_le_cosh _
    have hle : M + 1 ≤ M * Real.cosh (solitonDecayRate M * τ) + 1 := by nlinarith
    have hdiv : 2 * (M ^ 2 - 1) / (M * Real.cosh (solitonDecayRate M * τ) + 1) ≤
        2 * (M ^ 2 - 1) / (M + 1) :=
      div_le_div_of_nonneg_left hnum.le (by linarith) hle
    have hsimp : 2 * (M ^ 2 - 1) / (M + 1) = 2 * (M - 1) := by
      have hMp1 : M + 1 ≠ 0 := by linarith
      field_simp
      ring
    linarith

/-- At `τ = 0`, the exact soliton attains the exact peak field `h(0) = 2 M_A - 1`. -/
theorem exactSolitonField_at_zero {M : ℝ} (hM : 1 < M) :
    exactSolitonField M 0 = solitonMaxField M := by
  unfold exactSolitonField solitonMaxField
  rw [mul_zero, Real.cosh_zero, mul_one]
  have hMp1 : M + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- The exact soliton magnetic field is even: `h(-τ) = h(τ)`. -/
theorem exactSolitonField_even (M τ : ℝ) :
    exactSolitonField M (-τ) = exactSolitonField M τ := by
  unfold exactSolitonField
  rw [mul_neg, Real.cosh_neg]

/-- The exact Eulerian spatial coordinate `ξ(τ)` is odd: `ξ(-τ) = -ξ(τ)`. -/
theorem exactSolitonCoord_odd (M τ : ℝ) :
    exactSolitonCoord M (-τ) = -exactSolitonCoord M τ := by
  unfold exactSolitonCoord
  rw [mul_neg, Real.sinh_neg, Real.cosh_neg]
  ring

/-- **Exact derivative `dh/dτ`** of the closed-form soliton magnetic field. -/
theorem exactSolitonField_hasDerivAt {M : ℝ} (hM : 1 < M) (τ : ℝ) :
    HasDerivAt (exactSolitonField M) (exactSolitonDeriv M τ) τ := by
  unfold exactSolitonField exactSolitonDeriv
  have hM0 : M ≠ 0 := by linarith
  have hden : M * Real.cosh (solitonDecayRate M * τ) + 1 ≠ 0 := (soliton_denom_pos hM τ).ne'
  have hlin : HasDerivAt (fun t : ℝ => solitonDecayRate M * t) (solitonDecayRate M) τ := by
    simpa using (hasDerivAt_id τ).const_mul (solitonDecayRate M)
  have hD : HasDerivAt (fun t : ℝ => M * Real.cosh (solitonDecayRate M * t) + 1)
      (M * (Real.sinh (solitonDecayRate M * τ) * solitonDecayRate M)) τ := by
    have hc := (Real.hasDerivAt_cosh (solitonDecayRate M * τ)).comp τ hlin
    exact (hc.const_mul M).add_const 1
  have hquot := (hasDerivAt_const τ (2 * (M ^ 2 - 1))).div hD hden
  have hadd := (hasDerivAt_const τ (1 : ℝ)).add hquot
  convert hadd using 1
  unfold solitonDecayRate
  field_simp
  ring

/-- **Exact energy first integral in Lagrangian coordinates**: for all `M_A > 1` and `τ ∈ ℝ`,
`(1/2) (dh/dτ)² + Φ_{M_A}(h(τ)) = 0`. -/
theorem exactSolitonField_energy_eq {M : ℝ} (hM : 1 < M) (τ : ℝ) :
    (exactSolitonDeriv M τ) ^ 2 / 2 + sagdeevPotential M (exactSolitonField M τ) = 0 := by
  have hM0 : M ≠ 0 := by linarith
  have hden : M * Real.cosh (solitonDecayRate M * τ) + 1 ≠ 0 := (soliton_denom_pos hM τ).ne'
  have hsq_sqrt : (Real.sqrt (M ^ 2 - 1)) ^ 2 = M ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hhyp : (Real.sinh (solitonDecayRate M * τ)) ^ 2 =
      (Real.cosh (solitonDecayRate M * τ)) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (solitonDecayRate M * τ)]
  rw [sagdeevPotential_factored hM0]
  unfold exactSolitonDeriv exactSolitonField
  set c := Real.cosh (solitonDecayRate M * τ)
  set s := Real.sinh (solitonDecayRate M * τ)
  set r := Real.sqrt (M ^ 2 - 1)
  have hr2 : r ^ 2 = M ^ 2 - 1 := hsq_sqrt
  have hs2 : s ^ 2 = c ^ 2 - 1 := hhyp
  field_simp
  ring_nf
  rw [hr2, hs2]
  ring

/-- **Exact second-order Lagrangian ODE**: for all `M_A > 1` and `τ ∈ ℝ`,
`d²h/dτ² = h(τ) w(h(τ)) - 1 = -Φ'_{M_A}(h(τ))`. -/
theorem exactSolitonField_second_ode {M : ℝ} (hM : 1 < M) (τ : ℝ) :
    HasDerivAt (exactSolitonDeriv M)
      (exactSolitonField M τ * fluidVelocity M (exactSolitonField M τ) - 1) τ := by
  have hM0 : M ≠ 0 := by linarith
  have hden : M * Real.cosh (solitonDecayRate M * τ) + 1 ≠ 0 := (soliton_denom_pos hM τ).ne'
  have hden2 : (M * Real.cosh (solitonDecayRate M * τ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 hden
  have hlin : HasDerivAt (fun t : ℝ => solitonDecayRate M * t) (solitonDecayRate M) τ := by
    simpa using (hasDerivAt_id τ).const_mul (solitonDecayRate M)
  have hnum : HasDerivAt
      (fun t : ℝ => -2 * (M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) * Real.sinh (solitonDecayRate M * t))
      (-2 * (M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) *
        (Real.cosh (solitonDecayRate M * τ) * solitonDecayRate M)) τ := by
    have hs := (Real.hasDerivAt_sinh (solitonDecayRate M * τ)).comp τ hlin
    exact hs.const_mul (-2 * (M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1))
  have hD : HasDerivAt (fun t : ℝ => M * Real.cosh (solitonDecayRate M * t) + 1)
      (M * (Real.sinh (solitonDecayRate M * τ) * solitonDecayRate M)) τ := by
    have hc := (Real.hasDerivAt_cosh (solitonDecayRate M * τ)).comp τ hlin
    exact (hc.const_mul M).add_const 1
  have hD2 : HasDerivAt (fun t : ℝ => (M * Real.cosh (solitonDecayRate M * t) + 1) ^ 2)
      (2 * (M * Real.cosh (solitonDecayRate M * τ) + 1) ^ (2 - 1) *
        (M * (Real.sinh (solitonDecayRate M * τ) * solitonDecayRate M))) τ :=
    hD.pow 2
  unfold exactSolitonDeriv
  convert hnum.div hD2 hden2 using 1
  unfold exactSolitonField fluidVelocity solitonDecayRate
  have hsq_sqrt : (Real.sqrt (M ^ 2 - 1)) ^ 2 = M ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hhyp : (Real.sinh (solitonDecayRate M * τ)) ^ 2 =
      (Real.cosh (solitonDecayRate M * τ)) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (solitonDecayRate M * τ)]
  change _ = _
  set c := Real.cosh (Real.sqrt (M ^ 2 - 1) / M * τ)
  set s := Real.sinh (Real.sqrt (M ^ 2 - 1) / M * τ)
  set r := Real.sqrt (M ^ 2 - 1)
  have hr2 : r ^ 2 = M ^ 2 - 1 := hsq_sqrt
  have hs2 : s ^ 2 = c ^ 2 - 1 := by simpa [solitonDecayRate] using hhyp
  have hden' : M * c + 1 ≠ 0 := by simpa [solitonDecayRate] using hden
  field_simp
  ring_nf
  rw [hr2, hs2]
  ring

/-- **Exact Jacobian of the Lagrangian-to-Eulerian coordinate transformation**:
`dξ/dτ = w(h(τ))` for every `M_A > 1` and `τ ∈ ℝ`. -/
theorem exactSolitonCoord_hasDerivAt {M : ℝ} (hM : 1 < M) (τ : ℝ) :
    HasDerivAt (exactSolitonCoord M) (fluidVelocity M (exactSolitonField M τ)) τ := by
  have hM0 : M ≠ 0 := by linarith
  have hden : M * Real.cosh (solitonDecayRate M * τ) + 1 ≠ 0 := (soliton_denom_pos hM τ).ne'
  have hlin : HasDerivAt (fun t : ℝ => solitonDecayRate M * t) (solitonDecayRate M) τ := by
    simpa using (hasDerivAt_id τ).const_mul (solitonDecayRate M)
  have hnum : HasDerivAt
      (fun t : ℝ => 2 * Real.sqrt (M ^ 2 - 1) * Real.sinh (solitonDecayRate M * t))
      (2 * Real.sqrt (M ^ 2 - 1) *
        (Real.cosh (solitonDecayRate M * τ) * solitonDecayRate M)) τ := by
    have hs := (Real.hasDerivAt_sinh (solitonDecayRate M * τ)).comp τ hlin
    exact hs.const_mul (2 * Real.sqrt (M ^ 2 - 1))
  have hD : HasDerivAt (fun t : ℝ => M * Real.cosh (solitonDecayRate M * t) + 1)
      (M * (Real.sinh (solitonDecayRate M * τ) * solitonDecayRate M)) τ := by
    have hc := (Real.hasDerivAt_cosh (solitonDecayRate M * τ)).comp τ hlin
    exact (hc.const_mul M).add_const 1
  unfold exactSolitonCoord
  have hsub : HasDerivAt
      (fun t : ℝ => t - 2 * Real.sqrt (M ^ 2 - 1) * Real.sinh (solitonDecayRate M * t) /
        (M * Real.cosh (solitonDecayRate M * t) + 1))
      (1 - (2 * Real.sqrt (M ^ 2 - 1) * (Real.cosh (solitonDecayRate M * τ) * solitonDecayRate M) *
          (M * Real.cosh (solitonDecayRate M * τ) + 1) -
        2 * Real.sqrt (M ^ 2 - 1) * Real.sinh (solitonDecayRate M * τ) *
          (M * (Real.sinh (solitonDecayRate M * τ) * solitonDecayRate M))) /
        (M * Real.cosh (solitonDecayRate M * τ) + 1) ^ 2) τ :=
    (hasDerivAt_id τ).sub (hnum.div hD hden)
  convert hsub using 1
  unfold fluidVelocity exactSolitonField solitonDecayRate
  have hsq_sqrt : (Real.sqrt (M ^ 2 - 1)) ^ 2 = M ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hhyp : (Real.sinh (solitonDecayRate M * τ)) ^ 2 =
      (Real.cosh (solitonDecayRate M * τ)) ^ 2 - 1 := by
    linarith [Real.cosh_sq_sub_sinh_sq (solitonDecayRate M * τ)]
  set c := Real.cosh (Real.sqrt (M ^ 2 - 1) / M * τ)
  set s := Real.sinh (Real.sqrt (M ^ 2 - 1) / M * τ)
  set r := Real.sqrt (M ^ 2 - 1)
  have hr2 : r ^ 2 = M ^ 2 - 1 := hsq_sqrt
  have hs2 : s ^ 2 = c ^ 2 - 1 := by simpa [solitonDecayRate] using hhyp
  have hden' : M * c + 1 ≠ 0 := by simpa [solitonDecayRate] using hden
  field_simp
  ring_nf
  rw [hr2, hs2]
  ring

/-- **Wave-breaking / overturning Jacobian at the crest**: `ξ'(0) = (2 - M_A) / M_A`, which is
positive for `1 < M_A < 2`, vanishes at `M_A = 2`, and becomes negative for `M_A > 2`. -/
theorem exactSolitonCoord_deriv_at_zero {M : ℝ} (hM : 1 < M) :
    HasDerivAt (exactSolitonCoord M) ((2 - M) / M) 0 := by
  have h := exactSolitonCoord_hasDerivAt hM 0
  rw [exactSolitonField_at_zero hM, (crest_values_at_maxField (by linarith)).1] at h
  exact h

private theorem tendsto_cosh_atTop : Tendsto Real.cosh atTop atTop := by
  refine tendsto_atTop_mono (fun x => ?_)
    (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))
  rw [Real.cosh_eq]
  have : 0 ≤ Real.exp (-x) := (Real.exp_pos (-x)).le
  linarith

/-- **Asymptotic decay of the exact soliton**: `h(τ) → 1` as `τ → +∞`. -/
theorem exactSolitonField_tendsto_one_atTop {M : ℝ} (hM : 1 < M) :
    Tendsto (exactSolitonField M) atTop (𝓝 1) := by
  unfold exactSolitonField
  have hκ : 0 < solitonDecayRate M := by
    unfold solitonDecayRate
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith)
  have hmul : Tendsto (fun τ => solitonDecayRate M * τ) atTop atTop :=
    Tendsto.const_mul_atTop hκ tendsto_id
  have hcosh : Tendsto (fun τ => Real.cosh (solitonDecayRate M * τ)) atTop atTop :=
    tendsto_cosh_atTop.comp hmul
  have hden : Tendsto (fun τ => M * Real.cosh (solitonDecayRate M * τ) + 1) atTop atTop :=
    (Tendsto.const_mul_atTop (by linarith : 0 < M) hcosh).atTop_add tendsto_const_nhds
  have hdiv : Tendsto (fun τ => 2 * (M ^ 2 - 1) / (M * Real.cosh (solitonDecayRate M * τ) + 1))
      atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  simpa using tendsto_const_nhds.add hdiv

/-- **Asymptotic vanishing of the soliton slope**: `dh/dτ → 0` as `τ → +∞`. -/
theorem exactSolitonDeriv_tendsto_zero_atTop {M : ℝ} (hM : 1 < M) :
    Tendsto (exactSolitonDeriv M) atTop (𝓝 0) := by
  have hκ : 0 < solitonDecayRate M := by
    unfold solitonDecayRate
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) (by linarith)
  have hmul : Tendsto (fun τ => solitonDecayRate M * τ) atTop atTop :=
    Tendsto.const_mul_atTop hκ tendsto_id
  have hcosh : Tendsto (fun τ => Real.cosh (solitonDecayRate M * τ)) atTop atTop :=
    tendsto_cosh_atTop.comp hmul
  have hden : Tendsto (fun τ => M * Real.cosh (solitonDecayRate M * τ) + 1) atTop atTop :=
    (Tendsto.const_mul_atTop (by linarith : 0 < M) hcosh).atTop_add tendsto_const_nhds
  set C := 2 * (M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) / M
  have hbound : ∀ τ,
      |exactSolitonDeriv M τ| ≤ C / (M * Real.cosh (solitonDecayRate M * τ) + 1) := by
    intro τ
    unfold exactSolitonDeriv
    have hden_pos : 0 < M * Real.cosh (solitonDecayRate M * τ) + 1 := soliton_denom_pos hM τ
    have hsc : |Real.sinh (solitonDecayRate M * τ)| ≤
        Real.cosh (solitonDecayRate M * τ) := by
      have hsq : (Real.sinh (solitonDecayRate M * τ)) ^ 2 ≤
          (Real.cosh (solitonDecayRate M * τ)) ^ 2 := by
        linarith [Real.cosh_sq_sub_sinh_sq (solitonDecayRate M * τ)]
      have hc0 : 0 ≤ Real.cosh (solitonDecayRate M * τ) := (Real.cosh_pos _).le
      nlinarith [sq_abs (Real.sinh (solitonDecayRate M * τ))]
    have hMsc : M * |Real.sinh (solitonDecayRate M * τ)| ≤
        M * Real.cosh (solitonDecayRate M * τ) + 1 := by
      nlinarith
    have hfac : 0 ≤ 2 * (M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) := by
      have : 0 ≤ M ^ 2 - 1 := by nlinarith
      positivity
    rw [abs_div, abs_of_pos (pow_pos hden_pos 2), abs_mul, abs_mul, abs_mul,
      abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (by nlinarith : 0 ≤ M ^ 2 - 1),
      abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [div_le_div_iff₀ (pow_pos hden_pos 2) hden_pos]
    have hMpos : 0 < M := by linarith
    have hmul_le : 2 * (M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) * |Real.sinh (solitonDecayRate M * τ)| ≤
        C * (M * Real.cosh (solitonDecayRate M * τ) + 1) := by
      dsimp only [C]
      rw [div_mul_eq_mul_div, le_div_iff₀ hMpos]
      nlinarith
    nlinarith
  have hzero : Tendsto (fun τ => C / (M * Real.cosh (solitonDecayRate M * τ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  refine squeeze_zero_norm (fun τ => ?_) hzero
  simpa [Real.norm_eq_abs] using hbound τ

private theorem exactSolitonCoord_strictMono {M : ℝ} (hM1 : 1 < M) (hM2 : M < 2) :
    StrictMono (exactSolitonCoord M) := by
  apply strictMono_of_deriv_pos
  intro τ
  rw [(exactSolitonCoord_hasDerivAt hM1 τ).deriv]
  have hb := exactSolitonField_bounds hM1 τ
  exact (fluidVelocity_pos_on_soliton_range hM1 hM2 hb.1.le hb.2).2

private theorem exactSolitonCoord_tendsto_atTop {M : ℝ} (hM1 : 1 < M) (hM2 : M < 2) :
    Tendsto (exactSolitonCoord M) atTop atTop := by
  have hc_pos : 0 < (2 - M) / M := div_pos (by linarith) (by linarith)
  have hlin : Tendsto (fun τ : ℝ => ((2 - M) / M) * τ) atTop atTop :=
    Tendsto.const_mul_atTop hc_pos tendsto_id
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with τ hτ
  have h0 : exactSolitonCoord M 0 = 0 := by
    unfold exactSolitonCoord
    simp
  have hdiff : Differentiable ℝ (fun t => exactSolitonCoord M t - ((2 - M) / M) * t) := by
    intro t
    exact ((exactSolitonCoord_hasDerivAt hM1 t).sub
      (by simpa using (hasDerivAt_id t).const_mul ((2 - M) / M))).differentiableAt
  have hmono : Monotone (fun t => exactSolitonCoord M t - ((2 - M) / M) * t) := by
    apply monotone_of_deriv_nonneg hdiff
    intro t
    have hd : HasDerivAt (fun s => exactSolitonCoord M s - ((2 - M) / M) * s)
        (fluidVelocity M (exactSolitonField M t) - (2 - M) / M) t :=
      (exactSolitonCoord_hasDerivAt hM1 t).sub
        (by simpa using (hasDerivAt_id t).const_mul ((2 - M) / M))
    rw [hd.deriv]
    have hb := exactSolitonField_bounds hM1 t
    linarith [(fluidVelocity_pos_on_soliton_range hM1 hM2 hb.1.le hb.2).1]
  have := hmono hτ
  simp only [h0, mul_zero, sub_zero] at this
  linarith

private theorem exactSolitonCoord_tendsto_atBot {M : ℝ} (hM1 : 1 < M) (hM2 : M < 2) :
    Tendsto (exactSolitonCoord M) atBot atBot := by
  have heq : exactSolitonCoord M = fun τ => -exactSolitonCoord M (-τ) := by
    ext τ
    rw [exactSolitonCoord_odd, neg_neg]
  rw [heq]
  exact tendsto_neg_atTop_atBot.comp
    ((exactSolitonCoord_tendsto_atTop hM1 hM2).comp tendsto_neg_atBot_atTop)

/-- **Global existence of the exact Eulerian Sagdeev (1958) soliton**:
for every Alfvén-supersonic, subcritical Mach number `1 < M_A < 2`, there exists a global smooth
even compressive solitary wave `H : ℝ → ℝ` on all of `ℝ` solving the nonlinear wave ODE
`d/dξ (w(H(ξ)) H'(ξ)) = H(ξ) - 1 / w(H(ξ))`, achieving the exact peak `H(0) = 2 M_A - 1`,
preserving `w(H(ξ)) > 0` and `(1/2)(w(H) H')² + Φ_{M_A}(H) = 0` everywhere, and decaying to
`H(ξ) → 1`, `H'(ξ) → 0` as `ξ → +∞`. -/
theorem exists_eulerian_soliton {M : ℝ} (hM1 : 1 < M) (hM2 : M < 2) :
    ∃ H H' : ℝ → ℝ,
      (∀ ξ, 1 < H ξ ∧ H ξ ≤ solitonMaxField M) ∧
      H 0 = solitonMaxField M ∧
      (∀ ξ, H (-ξ) = H ξ) ∧
      (∀ ξ, 0 < fluidVelocity M (H ξ)) ∧
      (∀ ξ, HasDerivAt H (H' ξ) ξ) ∧
      (∀ ξ, HasDerivAt (fun x => fluidVelocity M (H x) * H' x)
        (H ξ - (fluidVelocity M (H ξ))⁻¹) ξ) ∧
      (∀ ξ, (fluidVelocity M (H ξ) * H' ξ) ^ 2 / 2 + sagdeevPotential M (H ξ) = 0) ∧
      Tendsto H atTop (𝓝 1) ∧
      Tendsto H' atTop (𝓝 0) := by
  have hξ_cont : Continuous (exactSolitonCoord M) :=
    continuous_iff_continuousAt.mpr (fun τ => (exactSolitonCoord_hasDerivAt hM1 τ).continuousAt)
  have hξ_mono : StrictMono (exactSolitonCoord M) := exactSolitonCoord_strictMono hM1 hM2
  have hξ_surj : Function.Surjective (exactSolitonCoord M) := by
    intro y
    have htop := exactSolitonCoord_tendsto_atTop hM1 hM2
    have hbot := exactSolitonCoord_tendsto_atBot hM1 hM2
    obtain ⟨b, hb⟩ := (tendsto_atTop.mp htop (y + 1)).exists
    obtain ⟨a, ha⟩ := (tendsto_atBot.mp hbot (y - 1)).exists
    have hab : a ≤ b := by
      by_contra hlt
      push Not at hlt
      have := hξ_mono hlt
      linarith
    have hy : y ∈ Icc (exactSolitonCoord M a) (exactSolitonCoord M b) := ⟨by linarith, by linarith⟩
    obtain ⟨τ, _, hτ⟩ := intermediate_value_Icc hab hξ_cont.continuousOn hy
    exact ⟨τ, hτ⟩
  have hξ_bij : Function.Bijective (exactSolitonCoord M) := ⟨hξ_mono.injective, hξ_surj⟩
  let e : ℝ ≃ₜ ℝ := hξ_mono.orderIsoOfSurjective (exactSolitonCoord M) hξ_surj |>.toHomeomorph
  let τ : ℝ → ℝ := e.symm
  have hτ_right : ∀ ξ, exactSolitonCoord M (τ ξ) = ξ := fun ξ => e.apply_symm_apply ξ
  have hτ_left : ∀ t, τ (exactSolitonCoord M t) = t := fun t => e.symm_apply_apply t
  have hτ_cont : Continuous τ := e.symm.continuous
  have hτ_zero : τ 0 = 0 := by
    have h0 : exactSolitonCoord M 0 = 0 := by unfold exactSolitonCoord; simp
    simpa [h0] using hτ_left 0
  have hτ_odd : ∀ ξ, τ (-ξ) = -τ ξ := by
    intro ξ
    apply hξ_mono.injective
    rw [hτ_right, exactSolitonCoord_odd, hτ_right]
  have hw_pos : ∀ t, 0 < fluidVelocity M (exactSolitonField M t) := fun t => by
    have hb := exactSolitonField_bounds hM1 t
    exact (fluidVelocity_pos_on_soliton_range hM1 hM2 hb.1.le hb.2).2
  have hτ_deriv : ∀ ξ, HasDerivAt τ (fluidVelocity M (exactSolitonField M (τ ξ)))⁻¹ ξ := by
    intro ξ
    have hf : HasDerivAt (exactSolitonCoord M)
        (fluidVelocity M (exactSolitonField M (τ ξ))) (τ ξ) :=
      exactSolitonCoord_hasDerivAt hM1 (τ ξ)
    have hne : fluidVelocity M (exactSolitonField M (τ ξ)) ≠ 0 := (hw_pos (τ ξ)).ne'
    have hinv : ∀ᶠ y in 𝓝 ξ, exactSolitonCoord M (τ y) = y :=
      Filter.Eventually.of_forall hτ_right
    exact hf.of_local_left_inverse hτ_cont.continuousAt hne hinv
  let H : ℝ → ℝ := fun ξ => exactSolitonField M (τ ξ)
  let H' : ℝ → ℝ := fun ξ => exactSolitonDeriv M (τ ξ) * (fluidVelocity M (H ξ))⁻¹
  refine ⟨H, H', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ξ
    exact exactSolitonField_bounds hM1 (τ ξ)
  · dsimp only [H]
    rw [hτ_zero]
    exact exactSolitonField_at_zero hM1
  · intro ξ
    dsimp only [H]
    rw [hτ_odd, exactSolitonField_even]
  · intro ξ
    exact hw_pos (τ ξ)
  · intro ξ
    exact (exactSolitonField_hasDerivAt hM1 (τ ξ)).comp ξ (hτ_deriv ξ)
  · intro ξ
    have heq : (fun x => fluidVelocity M (H x) * H' x) = (fun x => exactSolitonDeriv M (τ x)) := by
      ext x
      dsimp only [H']
      have hwne : fluidVelocity M (H x) ≠ 0 := (hw_pos (τ x)).ne'
      field_simp
    rw [heq]
    have hcomp : HasDerivAt (fun x => exactSolitonDeriv M (τ x))
        ((H ξ * fluidVelocity M (H ξ) - 1) * (fluidVelocity M (H ξ))⁻¹) ξ :=
      (exactSolitonField_second_ode hM1 (τ ξ)).comp ξ (hτ_deriv ξ)
    convert hcomp using 1
    have hwne : fluidVelocity M (H ξ) ≠ 0 := (hw_pos (τ ξ)).ne'
    field_simp
  · intro ξ
    have hprod : fluidVelocity M (H ξ) * H' ξ = exactSolitonDeriv M (τ ξ) := by
      dsimp only [H']
      have hwne : fluidVelocity M (H ξ) ≠ 0 := (hw_pos (τ ξ)).ne'
      field_simp
    rw [hprod]
    exact exactSolitonField_energy_eq hM1 (τ ξ)
  · have hτ_top : Tendsto τ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨exactSolitonCoord M b, fun ξ hξ => ?_⟩
      have : exactSolitonCoord M b ≤ exactSolitonCoord M (τ ξ) := by rwa [hτ_right]
      exact hξ_mono.le_iff_le.mp this
    exact (exactSolitonField_tendsto_one_atTop hM1).comp hτ_top
  · have hτ_top : Tendsto τ atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      refine ⟨exactSolitonCoord M b, fun ξ hξ => ?_⟩
      have : exactSolitonCoord M b ≤ exactSolitonCoord M (τ ξ) := by rwa [hτ_right]
      exact hξ_mono.le_iff_le.mp this
    have hH_lim : Tendsto H atTop (𝓝 1) := (exactSolitonField_tendsto_one_atTop hM1).comp hτ_top
    have hd_lim : Tendsto (fun ξ => exactSolitonDeriv M (τ ξ)) atTop (𝓝 0) :=
      (exactSolitonDeriv_tendsto_zero_atTop hM1).comp hτ_top
    have hw_cont : Continuous (fluidVelocity M) := by unfold fluidVelocity; fun_prop
    have hw_lim : Tendsto (fun ξ => (fluidVelocity M (H ξ))⁻¹) atTop (𝓝 1) := by
      have h1 : Tendsto (fun ξ => fluidVelocity M (H ξ)) atTop (𝓝 1) := by
        have hc := hw_cont.continuousAt.tendsto.comp hH_lim
        simpa [Function.comp_def, fluidVelocity_at_one] using hc
      simpa using h1.inv₀ one_ne_zero
    simpa [H'] using hd_lim.mul hw_lim

/-! ## Section 5: Small-Amplitude KdV Limit and Explicit `sech²` Soliton -/

/-- Cubic small-amplitude (KdV) truncation of the Sagdeev potential `Φ_{M_A}(1 + δ)`. -/
noncomputable def kdvPotential (M δ : ℝ) : ℝ :=
  -(M ^ 2 - 1) / (2 * M ^ 2) * δ ^ 2 + 1 / (2 * M ^ 2) * δ ^ 3

/-- Explicit small-amplitude KdV `sech²` soliton profile:
`δ(ξ) = (M_A² - 1) sech²((√(M_A² - 1) / (2 M_A)) ξ)`. -/
noncomputable def kdvSoliton (M ξ : ℝ) : ℝ :=
  (M ^ 2 - 1) / (Real.cosh (Real.sqrt (M ^ 2 - 1) / (2 * M) * ξ)) ^ 2

/-- Exact first derivative `dδ/dξ` of the small-amplitude KdV `sech²` soliton. -/
noncomputable def kdvSolitonDeriv (M ξ : ℝ) : ℝ :=
  -(M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) / M *
    Real.sinh (Real.sqrt (M ^ 2 - 1) / (2 * M) * ξ) /
    (Real.cosh (Real.sqrt (M ^ 2 - 1) / (2 * M) * ξ)) ^ 3

/-- **Exact quartic expansion of the Sagdeev potential around `h = 1`**:
`Φ_{M_A}(1 + δ) = -((M_A² - 1)/(2 M_A²)) δ² + (1/(2 M_A²)) δ³ + (1/(8 M_A²)) δ⁴`. -/
theorem sagdeevPotential_shift_one {M δ : ℝ} (hM : M ≠ 0) :
    sagdeevPotential M (1 + δ) = kdvPotential M δ + δ ^ 4 / (8 * M ^ 2) := by
  unfold sagdeevPotential kdvPotential
  have hM2 : M ^ 2 ≠ 0 := pow_ne_zero 2 hM
  field_simp
  ring

/-- The small-amplitude `sech²` soliton attains peak amplitude `δ(0) = M_A² - 1`. -/
theorem kdvSoliton_at_zero (M : ℝ) : kdvSoliton M 0 = M ^ 2 - 1 := by
  unfold kdvSoliton
  simp

/-- **Exact derivative** of the explicit `sech²` KdV soliton. -/
theorem kdvSoliton_hasDerivAt {M : ℝ} (hM : 1 < M) (ξ : ℝ) :
    HasDerivAt (kdvSoliton M) (kdvSolitonDeriv M ξ) ξ := by
  unfold kdvSoliton kdvSolitonDeriv
  set α := Real.sqrt (M ^ 2 - 1) / (2 * M)
  have hM0 : M ≠ 0 := by linarith
  have hc_pos : 0 < Real.cosh (α * ξ) := Real.cosh_pos _
  have hc2_ne : (Real.cosh (α * ξ)) ^ 2 ≠ 0 := pow_ne_zero 2 hc_pos.ne'
  have hlin : HasDerivAt (fun x : ℝ => α * x) α ξ := by
    simpa using (hasDerivAt_id ξ).const_mul α
  have hcosh : HasDerivAt (fun x : ℝ => Real.cosh (α * x)) (Real.sinh (α * ξ) * α) ξ :=
    (Real.hasDerivAt_cosh (α * ξ)).comp ξ hlin
  have hcosh2 : HasDerivAt (fun x : ℝ => (Real.cosh (α * x)) ^ 2)
      (2 * (Real.cosh (α * ξ)) ^ (2 - 1) * (Real.sinh (α * ξ) * α)) ξ :=
    hcosh.pow 2
  convert (hasDerivAt_const ξ (M ^ 2 - 1)).div hcosh2 hc2_ne using 1
  dsimp only [α]
  have hc_ne : Real.cosh (Real.sqrt (M ^ 2 - 1) / (2 * M) * ξ) ≠ 0 := hc_pos.ne'
  field_simp
  ring

/-- **Exact energy first integral of the KdV `sech²` soliton**:
`(1/2) (δ')² + Φ_KdV(δ) = 0` for all `M_A > 1` and `ξ ∈ ℝ`. -/
theorem kdvSoliton_energy_eq {M : ℝ} (hM : 1 < M) (ξ : ℝ) :
    (kdvSolitonDeriv M ξ) ^ 2 / 2 + kdvPotential M (kdvSoliton M ξ) = 0 := by
  unfold kdvSolitonDeriv kdvPotential kdvSoliton
  have hM0 : M ≠ 0 := by linarith
  set α := Real.sqrt (M ^ 2 - 1) / (2 * M)
  set c := Real.cosh (α * ξ)
  set s := Real.sinh (α * ξ)
  set r := Real.sqrt (M ^ 2 - 1)
  have hc_ne : c ≠ 0 := (Real.cosh_pos _).ne'
  have hr2 : r ^ 2 = M ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs2 : s ^ 2 = c ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (α * ξ)]
  field_simp
  ring_nf
  rw [hr2, hs2]
  ring

/-- **Exact second-order KdV soliton ODE**:
`δ''(ξ) = ((M_A² - 1) / M_A²) δ(ξ) - (3 / (2 M_A²)) δ(ξ)²`. -/
theorem kdvSoliton_second_ode {M : ℝ} (hM : 1 < M) (ξ : ℝ) :
    HasDerivAt (kdvSolitonDeriv M)
      ((M ^ 2 - 1) / M ^ 2 * kdvSoliton M ξ - 3 / (2 * M ^ 2) * (kdvSoliton M ξ) ^ 2) ξ := by
  unfold kdvSolitonDeriv
  set α := Real.sqrt (M ^ 2 - 1) / (2 * M)
  have hM0 : M ≠ 0 := by linarith
  have hc_pos : 0 < Real.cosh (α * ξ) := Real.cosh_pos _
  have hc3_ne : (Real.cosh (α * ξ)) ^ 3 ≠ 0 := pow_ne_zero 3 hc_pos.ne'
  have hlin : HasDerivAt (fun x : ℝ => α * x) α ξ := by
    simpa using (hasDerivAt_id ξ).const_mul α
  have hnum : HasDerivAt
      (fun x : ℝ => -(M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) / M * Real.sinh (α * x))
      (-(M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) / M * (Real.cosh (α * ξ) * α)) ξ :=
    ((Real.hasDerivAt_sinh (α * ξ)).comp ξ hlin).const_mul
      (-(M ^ 2 - 1) * Real.sqrt (M ^ 2 - 1) / M)
  have hden : HasDerivAt (fun x : ℝ => (Real.cosh (α * x)) ^ 3)
      (3 * (Real.cosh (α * ξ)) ^ (3 - 1) * (Real.sinh (α * ξ) * α)) ξ :=
    ((Real.hasDerivAt_cosh (α * ξ)).comp ξ hlin).pow 3
  convert hnum.div hden hc3_ne using 1
  unfold kdvSoliton
  dsimp only [α]
  set c := Real.cosh (Real.sqrt (M ^ 2 - 1) / (2 * M) * ξ)
  set s := Real.sinh (Real.sqrt (M ^ 2 - 1) / (2 * M) * ξ)
  set r := Real.sqrt (M ^ 2 - 1)
  have hc_ne : c ≠ 0 := hc_pos.ne'
  have hr2 : r ^ 2 = M ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hs2 : s ^ 2 = c ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq (α * ξ)]
  field_simp
  ring_nf
  rw [hr2, hs2]
  ring

/-- **Small-amplitude peak agreement**: the ratio of the exact soliton peak `h_max - 1 = 2(M_A - 1)`
to the KdV `sech²` peak `M_A² - 1` is `2 / (M_A + 1)` (approaching `1` as `M_A → 1⁺`). -/
theorem small_amplitude_peak_ratio {M : ℝ} (hM : 1 < M) :
    (solitonMaxField M - 1) / kdvSoliton M 0 = 2 / (M + 1) := by
  rw [kdvSoliton_at_zero]
  unfold solitonMaxField
  have h1 : M - 1 ≠ 0 := by linarith
  have h2 : M + 1 ≠ 0 := by linarith
  have h3 : M ^ 2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring

/-- **Soliton width–amplitude scaling**: the characteristic width `κ⁻¹ = M_A / √(M_A² - 1)`
(in units of `δ_e = c / ω_pe`) satisfies `κ⁻¹ √(h_max - 1) = M_A √(2 / (M_A + 1))`. -/
theorem small_amplitude_width_scaling {M : ℝ} (hM : 1 < M) :
    (solitonDecayRate M)⁻¹ * Real.sqrt (solitonMaxField M - 1) =
      M * Real.sqrt (2 / (M + 1)) := by
  unfold solitonDecayRate solitonMaxField
  have hM1 : 0 < M - 1 := by linarith
  have hMp1 : 0 < M + 1 := by linarith
  have hsq : M ^ 2 - 1 = (M - 1) * (M + 1) := by ring
  have h2 : 2 * M - 1 - 1 = 2 * (M - 1) := by ring
  rw [inv_div, hsq, h2, Real.sqrt_mul hM1.le, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
    Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
  have hne : Real.sqrt (M - 1) ≠ 0 := (Real.sqrt_pos.mpr hM1).ne'
  have hne2 : Real.sqrt (M + 1) ≠ 0 := (Real.sqrt_pos.mpr hMp1).ne'
  field_simp

end SovietLean.Sagdeev1958
