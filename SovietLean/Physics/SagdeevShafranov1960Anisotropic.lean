module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Sagdeev & Shafranov (1960), Kinetic Cyclotron Instability of an Anisotropic Magnetized Plasma

Entry: `entries/physics/1960-sagdeev-shafranov-anisotropic-instability/`.

Original Russian:
R. Z. Sagdeev and V. D. Shafranov, «О неустойчивости плазмы с анизотропным распределением
скоростей в магнитном поле», *Журнал экспериментальной и теоретической физики* (ЖЭТФ)
**39**, вып. 1 (7), с. 181–184 (1960).
English translation: *Soviet Physics JETP* **12** (1), 130–132 (1961).

This module formalizes the rigorous mathematical core of Sagdeev and Shafranov's discovery of
kinetic cyclotron-resonance microinstability for parallel-propagating ($\mathbf{k} \parallel
\mathbf{B}_0$) circularly polarized electromagnetic waves in a magnetized bi-Maxwellian plasma
with perpendicular temperature $T_\perp$, parallel temperature $T_\parallel$, cyclotron frequency
$\Omega > 0$, plasma frequency $\omega_p > 0$, and parallel thermal speed $v_{T\parallel} > 0$:

1. **Cyclotron resonance condition**:
   For a wave $(\omega, k)$ with $0 < \omega < \Omega$ and $k > 0$, the resonant parallel velocity
   `v_res = (ω - Ω) / k` satisfies `ω - k v_res = Ω`, is strictly negative (resonant particles
   move counter to the wave so the wave is Doppler-upshifted to the cyclotron frequency), and
   vanishes as `ω → Ω⁻`.
2. **Cold-plasma parallel dispersion branch and positive wave energy**:
   From `D(ω, k) = c² k² - ω² - ω_p² ω / (Ω - ω)`, for every `ω ∈ (0, Ω)` there is a unique
   positive wavenumber `k(ω) > 0`; `k(ω)` is strictly increasing on `(0, Ω)` with `k(ω) → 0⁺` as
   `ω → 0⁺` and `k(ω) → +∞` as `ω → Ω⁻`; its frequency derivative satisfies
   `∂_ω D = -(2ω + ω_p² Ω / (Ω - ω)²) < 0` (strictly positive wave energy factor `W(ω) = -∂_ω D`),
   and both phase velocity `v_φ = ω / k(ω)` and group velocity `v_g = (dk/dω)⁻¹` are strictly
   subluminal (`0 < v_φ, v_g < c`).
3. **Bi-Maxwellian pitch-angle operator and wave-frame energy diffusion**:
   Differentiating the bi-Maxwellian `f₀(v_z, v_⊥) = C exp(-v_z² / v_∥² - v_⊥² / v_⊥²)` via
   `HasDerivAt`, the kinetic pitch-angle gradient operator
   `(1 - k v_z / ω) ∂_{v_⊥} f₀ + (k v_⊥ / ω) ∂_{v_z} f₀` evaluated at `v_z = v_res` equals
   `(2 v_⊥ / (ω v_{T⊥}²)) f₀(v_res, v_⊥) · [(T_⊥ / T_∥ - 1)(Ω - ω) - ω]`.
   Geometrically, this operator differentiates along constant wave-frame energy circles
   `E_wf = ½((v_z - ω/k)² + v_⊥²)` in the direction of increasing lab-frame kinetic energy
   `E_lab = ½(v_z² + v_⊥²)`, so its positivity marks population inversion and free-energy release.
4. **Exact Sagdeev–Shafranov instability criterion and absence of threshold**:
   For the weak-growth Landau-pole rate `γ = -Im D / ∂_ω Re D`,
   `γ(ω) > 0 ↔ ω / Ω < 1 - T_∥ / T_⊥ = A / (A + 1)` (where `A = T_⊥ / T_∥ - 1`).
   Hence **there is no anisotropy threshold**: for *every* `T_⊥ > T_∥ > 0`, no matter how small,
   the open frequency band `(0, Ω(1 - T_∥ / T_⊥))` is nonempty and strictly unstable (`γ > 0`),
   whereas for `0 < T_⊥ ≤ T_∥` (including isotropic Maxwellian plasma) every `ω ∈ (0, Ω)` is
   strictly damped (`γ < 0`).
5. **Resonant energy exponent, whistler limit, and exponential smallness**:
   Along the cold dispersion branch, `ζ(ω) = (Ω - ω)² / (k(ω)² v_{T∥}²)` equals
   `c² (Ω - ω)³ / (ω (ω_p² + ω(Ω - ω)) v_{T∥}²)`, is strictly decreasing on `(0, Ω)`, and in the
   dense-plasma whistler limit (`β_∥ = ω_p² v_{T∥}² / (c² Ω²)`) evaluates at the marginal
   frequency `ω_max = Ω A / (A + 1)` to `ζ_whistler(ω_max) = 1 / (β_∥ A (A + 1)²)`.
   Across the entire unstable band, `exp(-ζ_whistler(ω)) < exp(-1 / (β_∥ A (A + 1)²))`, which
   vanishes faster than every power `A^n` as `A → 0⁺`, explaining why fluid approximations miss
   this tail-particle instability.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.SagdeevShafranov1960

/-! ## Section 1: Cyclotron Resonance Condition -/

/-- Resonant parallel velocity `v_res = (ω - Ω) / k` satisfying the Doppler-shifted cyclotron
resonance condition `ω - k v_∥ = Ω`. -/
noncomputable def resonantVelocity (ω k Ω : ℝ) : ℝ := (ω - Ω) / k

/-- **Cyclotron resonance identity**: for `k ≠ 0`, the resonant parallel velocity `v_res` satisfies
`ω - k v_res = Ω`. -/
theorem resonantVelocity_spec {ω k Ω : ℝ} (hk : k ≠ 0) :
    ω - k * resonantVelocity ω k Ω = Ω := by
  unfold resonantVelocity
  field_simp
  ring

/-- **Counter-propagating resonant particles**: for `0 < ω < Ω` and `k > 0`, resonant particles
move opposite to the wave (`v_res < 0`) so that the wave is Doppler-upshifted to `Ω`. -/
theorem resonantVelocity_neg {ω k Ω : ℝ} (hωΩ : ω < Ω) (hk : 0 < k) :
    resonantVelocity ω k Ω < 0 := by
  unfold resonantVelocity
  exact div_neg_of_neg_of_pos (sub_neg.mpr hωΩ) hk

/-- **Fixed-wavenumber resonance limit**: as `ω → Ω⁻` at fixed `k ≠ 0`, `v_res(ω, k, Ω) → 0`. -/
theorem resonantVelocity_tendsto_zero {k Ω : ℝ} :
    Tendsto (fun ω => resonantVelocity ω k Ω) (𝓝[<] Ω) (𝓝 0) := by
  have hcont : ContinuousAt (fun ω => resonantVelocity ω k Ω) Ω := by
    unfold resonantVelocity
    exact (continuous_id.sub continuous_const).div_const k |>.continuousAt
  have hval : resonantVelocity Ω k Ω = 0 := by
    unfold resonantVelocity; simp
  rw [← hval]
  exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Resonant speed vanishes at cyclotron cutoff**: as `ω → Ω⁻` at fixed `k`, `|v_res| → 0`. -/
theorem resonantVelocity_abs_tendsto_zero {k Ω : ℝ} :
    Tendsto (fun ω => |resonantVelocity ω k Ω|) (𝓝[<] Ω) (𝓝 0) := by
  simpa using resonantVelocity_tendsto_zero (k := k) (Ω := Ω) |>.abs

/-! ## Section 2: Cold-Plasma Parallel Dispersion Relation and Wave Energy -/

/-- Cold-plasma dispersion function for parallel-propagating circularly polarized waves
(`0 < ω < Ω`): `D(ω, k) = c² k² - ω² - ω_p² ω / (Ω - ω)`. -/
noncomputable def coldDispersion (c ωp Ω ω k : ℝ) : ℝ :=
  c ^ 2 * k ^ 2 - ω ^ 2 - ωp ^ 2 * ω / (Ω - ω)

/-- Squared cold-plasma wavenumber `k(ω)² = (ω² + ω_p² ω / (Ω - ω)) / c²`. -/
noncomputable def coldWavenumberSq (c ωp Ω ω : ℝ) : ℝ :=
  (ω ^ 2 + ωp ^ 2 * ω / (Ω - ω)) / c ^ 2

/-- Positive cold-plasma wavenumber `k(ω) = √((ω² + ω_p² ω / (Ω - ω)) / c²)`. -/
noncomputable def coldWavenumber (c ωp Ω ω : ℝ) : ℝ :=
  Real.sqrt (coldWavenumberSq c ωp Ω ω)

/-- Positive wave-energy factor `W(ω) = -∂_ω D(ω, k) = 2ω + ω_p² Ω / (Ω - ω)²`. -/
noncomputable def waveEnergyFactor (ωp Ω ω : ℝ) : ℝ :=
  2 * ω + ωp ^ 2 * Ω / (Ω - ω) ^ 2

/-- Cold-plasma phase velocity `v_φ(ω) = ω / k(ω)`. -/
noncomputable def coldPhaseVelocity (c ωp Ω ω : ℝ) : ℝ :=
  ω / coldWavenumber c ωp Ω ω

/-- Cold-plasma group velocity `v_g(ω) = 2 c² k(ω) / W(ω) = (dk/dω)⁻¹`. -/
noncomputable def coldGroupVelocity (c ωp Ω ω : ℝ) : ℝ :=
  2 * c ^ 2 * coldWavenumber c ωp Ω ω / waveEnergyFactor ωp Ω ω

theorem coldWavenumberSq_pos {c ωp Ω ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < coldWavenumberSq c ωp Ω ω := by
  unfold coldWavenumberSq
  have hsub : 0 < Ω - ω := sub_pos.mpr hωΩ
  positivity

theorem coldWavenumber_pos {c ωp Ω ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < coldWavenumber c ωp Ω ω :=
  Real.sqrt_pos.mpr (coldWavenumberSq_pos hc hωp hω0 hωΩ)

theorem coldWavenumber_sq {c ωp Ω ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    coldWavenumber c ωp Ω ω ^ 2 = coldWavenumberSq c ωp Ω ω :=
  Real.sq_sqrt (coldWavenumberSq_pos hc hωp hω0 hωΩ).le

/-- **Dispersion branch characterization**: for `c, ω_p > 0`, `0 < ω < Ω`, and `k > 0`,
`D(ω, k) = 0` holds if and only if `k = k(ω)`. -/
theorem coldDispersion_eq_zero_iff {c ωp Ω ω k : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) (hk : 0 < k) :
    coldDispersion c ωp Ω ω k = 0 ↔ k = coldWavenumber c ωp Ω ω := by
  have hk0 : 0 < coldWavenumber c ωp Ω ω := coldWavenumber_pos hc hωp hω0 hωΩ
  have hsq : coldWavenumber c ωp Ω ω ^ 2 = coldWavenumberSq c ωp Ω ω :=
    coldWavenumber_sq hc hωp hω0 hωΩ
  constructor
  · intro hD
    have hksq : k ^ 2 = coldWavenumber c ωp Ω ω ^ 2 := by
      rw [hsq]
      unfold coldDispersion at hD
      unfold coldWavenumberSq
      have hc2 : c ^ 2 ≠ 0 := by positivity
      have hsub : Ω - ω ≠ 0 := (sub_pos.mpr hωΩ).ne'
      field_simp [hc2, hsub] at hD ⊢
      linarith
    nlinarith
  · intro hk_eq
    subst hk_eq
    unfold coldDispersion
    rw [hsq]
    unfold coldWavenumberSq
    have hc2 : c ^ 2 ≠ 0 := by positivity
    field_simp [hc2]
    ring

/-- **Existence and uniqueness of the parallel dispersion branch**: for every `ω ∈ (0, Ω)` there
is a unique positive wavenumber `k > 0` solving `D(ω, k) = 0`. -/
theorem coldDispersion_existsUnique_pos {c ωp Ω ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    ∃! k : ℝ, 0 < k ∧ coldDispersion c ωp Ω ω k = 0 := by
  refine ⟨coldWavenumber c ωp Ω ω, ?_, ?_⟩
  · exact ⟨coldWavenumber_pos hc hωp hω0 hωΩ,
      (coldDispersion_eq_zero_iff hc hωp hω0 hωΩ (coldWavenumber_pos hc hωp hω0 hωΩ)).mpr rfl⟩
  · rintro k ⟨hk, hD⟩
    exact (coldDispersion_eq_zero_iff hc hωp hω0 hωΩ hk).mp hD

/-- **Exact frequency derivative of the cold dispersion function**:
`∂_ω D(ω, k) = -(2ω + ω_p² Ω / (Ω - ω)²) = -W(ω)` for `ω ≠ Ω`. -/
theorem coldDispersion_hasDerivAt {c ωp Ω ω k : ℝ} (hωΩ : ω ≠ Ω) :
    HasDerivAt (fun x => coldDispersion c ωp Ω x k) (-waveEnergyFactor ωp Ω ω) ω := by
  have hsub : Ω - ω ≠ 0 := sub_ne_zero.mpr hωΩ.symm
  have h1 : HasDerivAt (fun x : ℝ => c ^ 2 * k ^ 2 - x ^ 2) (-(2 * ω)) ω := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * ω) ω := by
      simpa using hasDerivAt_pow 2 ω
    exact hsq.const_sub (c ^ 2 * k ^ 2)
  have hnum : HasDerivAt (fun x : ℝ => ωp ^ 2 * x) (ωp ^ 2 * 1) ω :=
    (hasDerivAt_id ω).const_mul (ωp ^ 2)
  have hden : HasDerivAt (fun x : ℝ => Ω - x) (-1) ω :=
    (hasDerivAt_id ω).const_sub Ω
  have hfrac : HasDerivAt (fun x : ℝ => ωp ^ 2 * x / (Ω - x))
      (((ωp ^ 2 * 1) * (Ω - ω) - (ωp ^ 2 * ω) * (-1)) / (Ω - ω) ^ 2) ω :=
    hnum.fun_div hden hsub
  have htot : HasDerivAt (fun x : ℝ => coldDispersion c ωp Ω x k)
      (-(2 * ω) - (((ωp ^ 2 * 1) * (Ω - ω) - (ωp ^ 2 * ω) * (-1)) / (Ω - ω) ^ 2)) ω :=
    h1.fun_sub hfrac
  convert htot using 1
  unfold waveEnergyFactor
  field_simp [hsub]
  ring

/-- **Positive wave energy**: `W(ω) = -∂_ω D(ω, k) > 0` for all `ω ∈ (0, Ω)`. -/
theorem waveEnergyFactor_pos {ωp Ω ω : ℝ} (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < waveEnergyFactor ωp Ω ω := by
  unfold waveEnergyFactor
  have hΩ : 0 < Ω := hω0.trans hωΩ
  have hsub : 0 < Ω - ω := sub_pos.mpr hωΩ
  positivity

/-- **Exact derivative of `k(ω)` and group velocity identity**:
`dk/dω = W(ω) / (2 c² k(ω)) = 1 / v_g(ω)` on `(0, Ω)`. -/
theorem coldWavenumber_hasDerivAt {c ωp Ω ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    HasDerivAt (coldWavenumber c ωp Ω) (1 / coldGroupVelocity c ωp Ω ω) ω := by
  have hsub : Ω - ω ≠ 0 := (sub_pos.mpr hωΩ).ne'
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have hksq_pos : 0 < coldWavenumberSq c ωp Ω ω := coldWavenumberSq_pos hc hωp hω0 hωΩ
  have hD : HasDerivAt (fun x => coldDispersion c ωp Ω x 0) (-waveEnergyFactor ωp Ω ω) ω :=
    coldDispersion_hasDerivAt hωΩ.ne
  have hksq_eq : coldWavenumberSq c ωp Ω =
      (fun x => -coldDispersion c ωp Ω x 0 / c ^ 2) := by
    ext x
    unfold coldWavenumberSq coldDispersion
    ring
  have hksq_deriv : HasDerivAt (coldWavenumberSq c ωp Ω) (waveEnergyFactor ωp Ω ω / c ^ 2) ω := by
    rw [hksq_eq]
    simpa using (hD.fun_neg).div_const (c ^ 2)
  have hsqrt : HasDerivAt (coldWavenumber c ωp Ω)
      ((waveEnergyFactor ωp Ω ω / c ^ 2) / (2 * Real.sqrt (coldWavenumberSq c ωp Ω ω))) ω :=
    hksq_deriv.sqrt hksq_pos.ne'
  convert hsqrt using 1
  unfold coldGroupVelocity coldWavenumber
  have hk_pos : 0 < Real.sqrt (coldWavenumberSq c ωp Ω ω) := Real.sqrt_pos.mpr hksq_pos
  have hW_pos : 0 < waveEnergyFactor ωp Ω ω := waveEnergyFactor_pos hωp hω0 hωΩ
  field_simp [hc2, hk_pos.ne', hW_pos.ne']

/-- **Strict monotonicity of `k(ω)`**: the wavenumber `k(ω)` is strictly increasing on `(0, Ω)`. -/
theorem coldWavenumber_strictMonoOn {c ωp Ω : ℝ} (hc : 0 < c) (hωp : 0 < ωp) :
    StrictMonoOn (coldWavenumber c ωp Ω) (Ioo 0 Ω) := by
  intro ω₁ h₁ ω₂ h₂ hlt
  unfold coldWavenumber
  apply Real.sqrt_lt_sqrt (coldWavenumberSq_pos hc hωp h₁.1 h₁.2).le
  unfold coldWavenumberSq
  apply div_lt_div_of_pos_right _ (by positivity)
  have hsq : ω₁ ^ 2 < ω₂ ^ 2 := sq_lt_sq' (by linarith [h₁.1, h₂.1]) hlt
  have hsub1 : 0 < Ω - ω₁ := sub_pos.mpr h₁.2
  have hsub2 : 0 < Ω - ω₂ := sub_pos.mpr h₂.2
  have hfrac : ωp ^ 2 * ω₁ / (Ω - ω₁) < ωp ^ 2 * ω₂ / (Ω - ω₂) := by
    rw [div_lt_div_iff₀ hsub1 hsub2]
    have hΩ : 0 < Ω := h₁.1.trans h₁.2
    have hdiff : ωp ^ 2 * ω₂ * (Ω - ω₁) - ωp ^ 2 * ω₁ * (Ω - ω₂) =
        ωp ^ 2 * Ω * (ω₂ - ω₁) := by ring
    have hpos : 0 < ωp ^ 2 * Ω * (ω₂ - ω₁) := by
      have : 0 < ω₂ - ω₁ := sub_pos.mpr hlt
      positivity
    linarith
  linarith

/-- **Long-wavelength limit**: `k(ω) → 0` as `ω → 0⁺`. -/
theorem coldWavenumber_tendsto_zero {c ωp Ω : ℝ} (hΩ : 0 < Ω) :
    Tendsto (coldWavenumber c ωp Ω) (𝓝[>] 0) (𝓝 0) := by
  have hcont_sq : ContinuousAt (coldWavenumberSq c ωp Ω) 0 := by
    unfold coldWavenumberSq
    have h1 : ContinuousAt (fun x : ℝ => x ^ 2) 0 := (continuous_pow 2).continuousAt
    have h2 : ContinuousAt (fun x : ℝ => ωp ^ 2 * x / (Ω - x)) 0 :=
      ((continuous_const.mul continuous_id).continuousAt).div
        ((continuous_const.sub continuous_id).continuousAt) (by linarith)
    exact (h1.add h2).div_const (c ^ 2)
  have hcont : ContinuousAt (coldWavenumber c ωp Ω) 0 :=
    Real.continuous_sqrt.continuousAt.comp hcont_sq
  have hval : coldWavenumber c ωp Ω 0 = 0 := by
    unfold coldWavenumber coldWavenumberSq; simp
  simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- **Cyclotron resonance cutoff**: `k(ω) → +∞` as `ω → Ω⁻`. -/
theorem coldWavenumber_tendsto_atTop {c ωp Ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hΩ : 0 < Ω) :
    Tendsto (coldWavenumber c ωp Ω) (𝓝[<] Ω) atTop := by
  have hsub : Tendsto (fun ω => Ω - ω) (𝓝[<] Ω) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc0 : ContinuousAt (fun ω : ℝ => Ω - ω) Ω :=
        (continuous_const.sub continuous_id).continuousAt
      simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ω hω
      exact sub_pos.mpr hω
  have hinv : Tendsto (fun ω => (Ω - ω)⁻¹) (𝓝[<] Ω) atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hnum : Tendsto (fun ω => ωp ^ 2 * ω / c ^ 2) (𝓝[<] Ω) (𝓝 (ωp ^ 2 * Ω / c ^ 2)) := by
    have hc1 : ContinuousAt (fun ω : ℝ => ωp ^ 2 * ω / c ^ 2) Ω :=
      ((continuous_const.mul continuous_id).div_const (c ^ 2)).continuousAt
    exact hc1.tendsto.mono_left nhdsWithin_le_nhds
  have hterm : Tendsto (fun ω => (ωp ^ 2 * ω / c ^ 2) * (Ω - ω)⁻¹) (𝓝[<] Ω) atTop :=
    Filter.Tendsto.pos_mul_atTop (by positivity) hnum hinv
  have hksq : Tendsto (coldWavenumberSq c ωp Ω) (𝓝[<] Ω) atTop := by
    refine tendsto_atTop_mono (fun ω => ?_) hterm
    unfold coldWavenumberSq
    have : ω ^ 2 / c ^ 2 ≥ 0 := by positivity
    have hre : (ω ^ 2 + ωp ^ 2 * ω / (Ω - ω)) / c ^ 2 =
        ω ^ 2 / c ^ 2 + (ωp ^ 2 * ω / c ^ 2) * (Ω - ω)⁻¹ := by ring
    linarith
  exact Real.tendsto_sqrt_atTop.comp hksq

/-- **Dispersion-branch resonant velocity limit**: along the cold dispersion branch `k = k(ω)`,
the resonant velocity `v_res(ω, k(ω), Ω) → 0` as `ω → Ω⁻`. -/
theorem coldResonantVelocity_tendsto_zero {c ωp Ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hΩ : 0 < Ω) :
    Tendsto (fun ω => resonantVelocity ω (coldWavenumber c ωp Ω ω) Ω) (𝓝[<] Ω) (𝓝 0) := by
  have hnum : Tendsto (fun ω : ℝ => ω - Ω) (𝓝[<] Ω) (𝓝 0) := by
    have hcont : ContinuousAt (fun ω : ℝ => ω - Ω) Ω :=
      (continuous_id.sub continuous_const).continuousAt
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hden : Tendsto (fun ω => (coldWavenumber c ωp Ω ω)⁻¹) (𝓝[<] Ω) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (coldWavenumber_tendsto_atTop hc hωp hΩ)
  have hprod : Tendsto (fun ω => (ω - Ω) * (coldWavenumber c ωp Ω ω)⁻¹) (𝓝[<] Ω) (𝓝 (0 * 0)) :=
    hnum.mul hden
  simpa [resonantVelocity, div_eq_mul_inv] using hprod

/-- **Subluminal phase velocity**: for all `ω ∈ (0, Ω)`, `0 < v_φ(ω) < c`. -/
theorem coldPhaseVelocity_lt_c {c ωp Ω ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < coldPhaseVelocity c ωp Ω ω ∧ coldPhaseVelocity c ωp Ω ω < c := by
  have hk : 0 < coldWavenumber c ωp Ω ω := coldWavenumber_pos hc hωp hω0 hωΩ
  unfold coldPhaseVelocity
  refine ⟨div_pos hω0 hk, ?_⟩
  rw [div_lt_iff₀ hk]
  have hsub : 0 < Ω - ω := sub_pos.mpr hωΩ
  have hsq : ω ^ 2 < (c * coldWavenumber c ωp Ω ω) ^ 2 := by
    rw [mul_pow, coldWavenumber_sq hc hωp hω0 hωΩ]
    unfold coldWavenumberSq
    have hc2 : c ^ 2 ≠ 0 := by positivity
    have hterm : 0 < ωp ^ 2 * ω / (Ω - ω) := by positivity
    have hsimp : c ^ 2 * ((ω ^ 2 + ωp ^ 2 * ω / (Ω - ω)) / c ^ 2) =
        ω ^ 2 + ωp ^ 2 * ω / (Ω - ω) := by field_simp [hc2]
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-- **Subluminal group velocity**: for all `ω ∈ (0, Ω)`, `0 < v_g(ω) < c`. -/
theorem coldGroupVelocity_lt_c {c ωp Ω ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < coldGroupVelocity c ωp Ω ω ∧ coldGroupVelocity c ωp Ω ω < c := by
  have hk : 0 < coldWavenumber c ωp Ω ω := coldWavenumber_pos hc hωp hω0 hωΩ
  have hW : 0 < waveEnergyFactor ωp Ω ω := waveEnergyFactor_pos hωp hω0 hωΩ
  unfold coldGroupVelocity
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hW]
  have hsub : 0 < Ω - ω := sub_pos.mpr hωΩ
  have hc2 : c ^ 2 ≠ 0 := by positivity
  have hsq : (2 * c ^ 2 * coldWavenumber c ωp Ω ω) ^ 2 < (c * waveEnergyFactor ωp Ω ω) ^ 2 := by
    have hksq : coldWavenumber c ωp Ω ω ^ 2 = (ω ^ 2 + ωp ^ 2 * ω / (Ω - ω)) / c ^ 2 :=
      coldWavenumber_sq hc hωp hω0 hωΩ
    have hlhs : (2 * c ^ 2 * coldWavenumber c ωp Ω ω) ^ 2 =
        c ^ 2 * (4 * ω ^ 2 + 4 * ωp ^ 2 * ω / (Ω - ω)) := by
      calc (2 * c ^ 2 * coldWavenumber c ωp Ω ω) ^ 2
          = 4 * c ^ 4 * coldWavenumber c ωp Ω ω ^ 2 := by ring
        _ = 4 * c ^ 4 * ((ω ^ 2 + ωp ^ 2 * ω / (Ω - ω)) / c ^ 2) := by rw [hksq]
        _ = c ^ 2 * (4 * ω ^ 2 + 4 * ωp ^ 2 * ω / (Ω - ω)) := by field_simp [hc2]
    have hrhs : (c * waveEnergyFactor ωp Ω ω) ^ 2 =
        c ^ 2 * (4 * ω ^ 2 + 4 * ωp ^ 2 * ω * Ω / (Ω - ω) ^ 2 +
          ωp ^ 4 * Ω ^ 2 / (Ω - ω) ^ 4) := by
      unfold waveEnergyFactor
      field_simp [hsub.ne']
      ring
    rw [hlhs, hrhs]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    have hdiff : 4 * ωp ^ 2 * ω * Ω / (Ω - ω) ^ 2 - 4 * ωp ^ 2 * ω / (Ω - ω) =
        4 * ωp ^ 2 * ω ^ 2 / (Ω - ω) ^ 2 := by
      field_simp [hsub.ne']
      ring
    have h1 : 0 < 4 * ωp ^ 2 * ω ^ 2 / (Ω - ω) ^ 2 := by positivity
    have h2 : 0 < ωp ^ 4 * Ω ^ 2 / (Ω - ω) ^ 4 := by
      have hΩ : 0 < Ω := hω0.trans hωΩ
      positivity
    linarith
  exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq

/-! ## Section 3: Bi-Maxwellian Pitch-Angle Operator and Wave-Frame Energy Diffusion -/

/-- Bi-Maxwellian velocity distribution `f₀(v_z, v_⊥) = C exp(-v_z² / v_∥² - v_⊥² / v_⊥²)`. -/
noncomputable def biMaxwellian (C vPar vPerp vz vp : ℝ) : ℝ :=
  C * Real.exp (-(vz ^ 2 / vPar ^ 2) - vp ^ 2 / vPerp ^ 2)

/-- Temperature anisotropy parameter `A = T_⊥ / T_∥ - 1`. -/
noncomputable def anisotropy (Tperp Tpar : ℝ) : ℝ := Tperp / Tpar - 1

/-- Sagdeev–Shafranov instability sign factor `[(T_⊥ / T_∥ - 1)(Ω - ω) - ω]`. -/
noncomputable def anisotropyFactor (Tperp Tpar Ω ω : ℝ) : ℝ :=
  (Tperp / Tpar - 1) * (Ω - ω) - ω

/-- Marginal (upper cutoff) unstable frequency `ω_max = Ω (1 - T_∥ / T_⊥)`. -/
noncomputable def marginalFreq (Tperp Tpar Ω : ℝ) : ℝ :=
  Ω * (1 - Tpar / Tperp)

/-- **Algebraic equivalence of the Sagdeev–Shafranov sign factor**:
`(T_⊥ / T_∥ - 1)(Ω - ω) - ω = (T_⊥ / T_∥) · (Ω(1 - T_∥ / T_⊥) - ω)`. -/
theorem anisotropyFactor_eq_margin {Tperp Tpar Ω ω : ℝ} (hTperp : Tperp ≠ 0) (hTpar : Tpar ≠ 0) :
    anisotropyFactor Tperp Tpar Ω ω =
      (Tperp / Tpar) * (marginalFreq Tperp Tpar Ω - ω) := by
  unfold anisotropyFactor marginalFreq
  field_simp [hTperp, hTpar]
  ring

/-- **Anisotropy-parameter form**:
`anisotropyFactor T_⊥ T_∥ Ω ω = A Ω - (A + 1) ω` where `A = T_⊥ / T_∥ - 1`. -/
theorem anisotropyFactor_eq_A (Tperp Tpar Ω ω : ℝ) :
    anisotropyFactor Tperp Tpar Ω ω =
      anisotropy Tperp Tpar * Ω - (anisotropy Tperp Tpar + 1) * ω := by
  unfold anisotropyFactor anisotropy
  ring

/-- **Parallel velocity derivative of the bi-Maxwellian**:
`∂_{v_z} f₀ = -(2 v_z / v_{T∥}²) f₀`. -/
theorem biMaxwellian_hasDerivAt_vz (C vPar vPerp vz vp : ℝ) :
    HasDerivAt (fun x => biMaxwellian C vPar vPerp x vp)
      (-(2 * vz / vPar ^ 2) * biMaxwellian C vPar vPerp vz vp) vz := by
  unfold biMaxwellian
  have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2 / vPar ^ 2) - vp ^ 2 / vPerp ^ 2)
      (-(2 * vz / vPar ^ 2)) vz := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * vz) vz := by
      simpa using hasDerivAt_pow 2 vz
    exact ((hsq.div_const (vPar ^ 2)).fun_neg).sub_const (vp ^ 2 / vPerp ^ 2)
  have h2 := (h1.exp).const_mul C
  convert h2 using 1
  ring

/-- **Perpendicular velocity derivative of the bi-Maxwellian**:
`∂_{v_⊥} f₀ = -(2 v_⊥ / v_{T⊥}²) f₀`. -/
theorem biMaxwellian_hasDerivAt_vp (C vPar vPerp vz vp : ℝ) :
    HasDerivAt (fun y => biMaxwellian C vPar vPerp vz y)
      (-(2 * vp / vPerp ^ 2) * biMaxwellian C vPar vPerp vz vp) vp := by
  unfold biMaxwellian
  have h1 : HasDerivAt (fun y : ℝ => -(vz ^ 2 / vPar ^ 2) - y ^ 2 / vPerp ^ 2)
      (-(2 * vp / vPerp ^ 2)) vp := by
    have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * vp) vp := by
      simpa using hasDerivAt_pow 2 vp
    exact (hsq.div_const (vPerp ^ 2)).const_sub (-(vz ^ 2 / vPar ^ 2))
  have h2 := (h1.exp).const_mul C
  convert h2 using 1
  ring

/-- **First-principles kinetic pitch-angle resonance identity**:
Evaluating the Vlasov pitch-angle operator
`(1 - k v_z / ω) ∂_{v_⊥} f₀ + (k v_⊥ / ω) ∂_{v_z} f₀` on a bi-Maxwellian with temperature ratio
`T_⊥ / T_∥ = v_{T⊥}² / v_{T∥}²` at the cyclotron resonance velocity `v_z = v_res = (ω - Ω) / k`
produces the exact Sagdeev–Shafranov sign factor `[(T_⊥ / T_∥ - 1)(Ω - ω) - ω]`. -/
theorem biMaxwellian_pitchAngleOperator_at_resonance
    {C vPar vPerp Tperp Tpar ω k Ω vp : ℝ}
    (hvPar : vPar ≠ 0) (hvPerp : vPerp ≠ 0) (hω : ω ≠ 0) (hk : k ≠ 0)
    (hTemp : Tperp / Tpar = vPerp ^ 2 / vPar ^ 2) :
    (1 - k * resonantVelocity ω k Ω / ω) *
        deriv (fun y => biMaxwellian C vPar vPerp (resonantVelocity ω k Ω) y) vp +
      (k * vp / ω) *
        deriv (fun x => biMaxwellian C vPar vPerp x vp) (resonantVelocity ω k Ω) =
    (2 * vp / (ω * vPerp ^ 2)) *
      biMaxwellian C vPar vPerp (resonantVelocity ω k Ω) vp *
      anisotropyFactor Tperp Tpar Ω ω := by
  rw [(biMaxwellian_hasDerivAt_vp C vPar vPerp (resonantVelocity ω k Ω) vp).deriv,
      (biMaxwellian_hasDerivAt_vz C vPar vPerp (resonantVelocity ω k Ω) vp).deriv]
  unfold anisotropyFactor resonantVelocity
  rw [hTemp]
  field_simp [hvPar, hvPerp, hω, hk]
  ring

/-- Specific wave-frame kinetic energy `E_wf(v_z, v_⊥) = ½((v_z - ω/k)² + v_⊥²)`. -/
noncomputable def waveFrameEnergy (ω k vz vp : ℝ) : ℝ :=
  ((vz - ω / k) ^ 2 + vp ^ 2) / 2

/-- Specific lab-frame kinetic energy `E_lab(v_z, v_⊥) = ½(v_z² + v_⊥²)`. -/
noncomputable def labEnergy (vz vp : ℝ) : ℝ :=
  (vz ^ 2 + vp ^ 2) / 2

/-- **Wave-frame energy conservation and lab-frame energy increase along pitch-angle diffusion**:
Along the tangent ray `s ↦ (v_z + s v_⊥, v_⊥ + s (ω/k - v_z))` generated by the kinetic
pitch-angle operator, the directional derivative of wave-frame energy `E_wf` vanishes identically
while the directional derivative of lab-frame energy `E_lab` equals `(ω / k) v_⊥`.
Hence a positive pitch-angle derivative at resonance corresponds to population inversion along
constant-`E_wf` diffusion circles and net energy release from particles to the wave. -/
theorem waveFrameEnergy_tangent_identities (ω k vz vp : ℝ) :
    HasDerivAt (fun s => waveFrameEnergy ω k (vz + s * vp) (vp + s * (ω / k - vz))) 0 0 ∧
    HasDerivAt (fun s => labEnergy (vz + s * vp) (vp + s * (ω / k - vz))) (ω / k * vp) 0 := by
  have hz : HasDerivAt (fun s : ℝ => vz + s * vp) vp 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const vp).const_add vz
  have hp : HasDerivAt (fun s : ℝ => vp + s * (ω / k - vz)) (ω / k - vz) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (ω / k - vz)).const_add vp
  constructor
  · unfold waveFrameEnergy
    have h1 := ((hz.sub_const (ω / k)).pow 2).fun_add (hp.pow 2) |>.div_const 2
    convert h1 using 1
    ring
  · unfold labEnergy
    have h2 := ((hz.pow 2).fun_add (hp.pow 2)).div_const 2
    convert h2 using 1
    ring

/-! ## Section 4: Kinetic Cyclotron Growth Rate & Exact Sagdeev–Shafranov Criterion -/

/-- Anti-Hermitian (Landau-pole residue) part of the parallel-propagating transverse dispersion
function for a bi-Maxwellian plasma:
`Im D(ω, k) = (√π ω_p² / (k v_{T∥})) · [(T_⊥/T_∥ - 1)(Ω - ω) - ω]`
`· exp(-(ω - Ω)² / (k² v_{T∥}²))` (with Gaussian thermal speed `v_{T∥}`). -/
noncomputable def imDispersion (ωp Ω vPar Tperp Tpar ω k : ℝ) : ℝ :=
  (Real.sqrt Real.pi * ωp ^ 2 / (k * vPar)) *
    anisotropyFactor Tperp Tpar Ω ω *
    Real.exp (-((ω - Ω) ^ 2 / (k ^ 2 * vPar ^ 2)))

/-- Weak-growth kinetic cyclotron growth/damping rate `γ = -Im D / ∂_ω Re D = Im D / W(ω)`. -/
noncomputable def growthRate (ωp Ω vPar Tperp Tpar ω k : ℝ) : ℝ :=
  imDispersion ωp Ω vPar Tperp Tpar ω k / waveEnergyFactor ωp Ω ω

/-- Kinetic cyclotron growth rate evaluated along the cold dispersion branch `k = k(ω)`. -/
noncomputable def coldGrowthRate (c ωp Ω vPar Tperp Tpar ω : ℝ) : ℝ :=
  growthRate ωp Ω vPar Tperp Tpar ω (coldWavenumber c ωp Ω ω)

/-- **Landau perturbation formula**: `γ = -Im D / ∂_ω D_cold` (with `∂_ω D_cold = -W(ω)`). -/
theorem growthRate_eq_landau_perturbation {c ωp Ω vPar Tperp Tpar ω k : ℝ} (hωΩ : ω ≠ Ω) :
    growthRate ωp Ω vPar Tperp Tpar ω k =
      -imDispersion ωp Ω vPar Tperp Tpar ω k /
        deriv (fun x => coldDispersion c ωp Ω x k) ω := by
  rw [(coldDispersion_hasDerivAt hωΩ).deriv]
  unfold growthRate
  ring

private lemma growthRate_prefactor_pos {ωp Ω vPar ω k : ℝ}
    (hωp : 0 < ωp) (hvPar : 0 < vPar) (hk : 0 < k) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < (Real.sqrt Real.pi * ωp ^ 2 / (k * vPar)) *
      Real.exp (-((ω - Ω) ^ 2 / (k ^ 2 * vPar ^ 2))) / waveEnergyFactor ωp Ω ω := by
  have hpi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : 0 < Real.exp (-((ω - Ω) ^ 2 / (k ^ 2 * vPar ^ 2))) := Real.exp_pos _
  have hW : 0 < waveEnergyFactor ωp Ω ω := waveEnergyFactor_pos hωp hω0 hωΩ
  positivity

private lemma growthRate_factored (ωp Ω vPar Tperp Tpar ω k : ℝ) :
    growthRate ωp Ω vPar Tperp Tpar ω k =
      ((Real.sqrt Real.pi * ωp ^ 2 / (k * vPar)) *
        Real.exp (-((ω - Ω) ^ 2 / (k ^ 2 * vPar ^ 2))) / waveEnergyFactor ωp Ω ω) *
      anisotropyFactor Tperp Tpar Ω ω := by
  unfold growthRate imDispersion
  ring

/-- **Exact Sagdeev–Shafranov instability criterion**:
For `ω ∈ (0, Ω)` and `k > 0`, the kinetic cyclotron mode is unstable (`γ > 0`) if and only if
`ω / Ω < 1 - T_∥ / T_⊥`. -/
theorem sagdeev_shafranov_instability_iff {ωp Ω vPar Tperp Tpar ω k : ℝ}
    (hωp : 0 < ωp) (hvPar : 0 < vPar) (hTperp : 0 < Tperp) (hTpar : 0 < Tpar)
    (hk : 0 < k) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < growthRate ωp Ω vPar Tperp Tpar ω k ↔ ω / Ω < 1 - Tpar / Tperp := by
  have hΩ : 0 < Ω := hω0.trans hωΩ
  rw [growthRate_factored,
      mul_pos_iff_of_pos_left (growthRate_prefactor_pos hωp hvPar hk hω0 hωΩ),
      anisotropyFactor_eq_margin hTperp.ne' hTpar.ne',
      mul_pos_iff_of_pos_left (div_pos hTperp hTpar)]
  unfold marginalFreq
  rw [sub_pos, div_lt_iff₀ hΩ]
  constructor <;> intro h <;> linarith

/-- **Exact Sagdeev–Shafranov instability criterion (anisotropy-parameter form)**:
`γ > 0 ↔ ω / Ω < A / (A + 1)` where `A = T_⊥ / T_∥ - 1`. -/
theorem sagdeev_shafranov_instability_iff_anisotropy {ωp Ω vPar Tperp Tpar ω k : ℝ}
    (hωp : 0 < ωp) (hvPar : 0 < vPar) (hTperp : 0 < Tperp) (hTpar : 0 < Tpar)
    (hk : 0 < k) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    0 < growthRate ωp Ω vPar Tperp Tpar ω k ↔
      ω / Ω < anisotropy Tperp Tpar / (anisotropy Tperp Tpar + 1) := by
  rw [sagdeev_shafranov_instability_iff hωp hvPar hTperp hTpar hk hω0 hωΩ]
  have hA : anisotropy Tperp Tpar / (anisotropy Tperp Tpar + 1) = 1 - Tpar / Tperp := by
    unfold anisotropy
    field_simp [hTperp.ne', hTpar.ne']
    ring
  rw [hA]

/-- **Exact cyclotron damping criterion**:
For `ω ∈ (0, Ω)` and `k > 0`, the mode is damped (`γ < 0`) if and only if
`1 - T_∥ / T_⊥ < ω / Ω`. -/
theorem sagdeev_shafranov_damping_iff {ωp Ω vPar Tperp Tpar ω k : ℝ}
    (hωp : 0 < ωp) (hvPar : 0 < vPar) (hTperp : 0 < Tperp) (hTpar : 0 < Tpar)
    (hk : 0 < k) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    growthRate ωp Ω vPar Tperp Tpar ω k < 0 ↔ 1 - Tpar / Tperp < ω / Ω := by
  have hΩ : 0 < Ω := hω0.trans hωΩ
  have hpre : 0 < (Real.sqrt Real.pi * ωp ^ 2 / (k * vPar)) *
      Real.exp (-((ω - Ω) ^ 2 / (k ^ 2 * vPar ^ 2))) / waveEnergyFactor ωp Ω ω :=
    growthRate_prefactor_pos hωp hvPar hk hω0 hωΩ
  have hrat : 0 < Tperp / Tpar := div_pos hTperp hTpar
  rw [growthRate_factored, anisotropyFactor_eq_margin hTperp.ne' hTpar.ne']
  have hmul : ∀ a b : ℝ, 0 < a → (a * b < 0 ↔ b < 0) := fun a b ha =>
    ⟨fun h => neg_of_mul_neg_right h ha.le, fun h => mul_neg_of_pos_of_neg ha h⟩
  rw [hmul _ _ hpre, hmul _ _ hrat]
  unfold marginalFreq
  rw [sub_neg, lt_div_iff₀ hΩ]
  constructor <;> intro h <;> linarith

/-- **Exact marginal stability frequency**:
For `ω ∈ (0, Ω)` and `k > 0`, `γ = 0` if and only if `ω = Ω (1 - T_∥ / T_⊥)`. -/
theorem sagdeev_shafranov_marginal_iff {ωp Ω vPar Tperp Tpar ω k : ℝ}
    (hωp : 0 < ωp) (hvPar : 0 < vPar) (hTperp : 0 < Tperp) (hTpar : 0 < Tpar)
    (hk : 0 < k) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    growthRate ωp Ω vPar Tperp Tpar ω k = 0 ↔ ω = marginalFreq Tperp Tpar Ω := by
  have hpre := (growthRate_prefactor_pos hωp hvPar hk hω0 hωΩ).ne'
  rw [growthRate_factored, mul_eq_zero, or_iff_right hpre,
      anisotropyFactor_eq_margin hTperp.ne' hTpar.ne', mul_eq_zero,
      or_iff_right (div_pos hTperp hTpar).ne', sub_eq_zero]
  exact eq_comm

/-- **Absence of an anisotropy threshold (headline theorem of Sagdeev & Shafranov 1960)**:
For *every* `T_⊥ > T_∥ > 0`, no matter how tiny the temperature anisotropy `T_⊥ - T_∥ > 0`,
the marginal frequency `ω_max = Ω (1 - T_∥ / T_⊥)` lies strictly inside `(0, Ω)`, the open
frequency band `(0, ω_max)` is nonempty, and every parallel wave on the dispersion branch with
`ω ∈ (0, ω_max)` is strictly unstable (`γ(ω) > 0`). -/
theorem no_anisotropy_threshold {c ωp Ω vPar Tperp Tpar : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hΩ : 0 < Ω) (hvPar : 0 < vPar)
    (hTpar : 0 < Tpar) (hAniso : Tpar < Tperp) :
    0 < marginalFreq Tperp Tpar Ω ∧
    marginalFreq Tperp Tpar Ω < Ω ∧
    (Ioo 0 (marginalFreq Tperp Tpar Ω)).Nonempty ∧
    ∀ ω ∈ Ioo 0 (marginalFreq Tperp Tpar Ω),
      0 < coldGrowthRate c ωp Ω vPar Tperp Tpar ω := by
  have hTperp : 0 < Tperp := hTpar.trans hAniso
  have hratio_lt : Tpar / Tperp < 1 := (div_lt_one hTperp).mpr hAniso
  have hratio_pos : 0 < Tpar / Tperp := div_pos hTpar hTperp
  have hmax_pos : 0 < marginalFreq Tperp Tpar Ω := by
    unfold marginalFreq; nlinarith
  have hmax_lt : marginalFreq Tperp Tpar Ω < Ω := by
    unfold marginalFreq; nlinarith
  refine ⟨hmax_pos, hmax_lt, ⟨marginalFreq Tperp Tpar Ω / 2, by linarith, by linarith⟩, ?_⟩
  intro ω hω
  have hωΩ : ω < Ω := hω.2.trans hmax_lt
  have hk : 0 < coldWavenumber c ωp Ω ω := coldWavenumber_pos hc hωp hω.1 hωΩ
  unfold coldGrowthRate
  rw [sagdeev_shafranov_instability_iff hωp hvPar hTperp hTpar hk hω.1 hωΩ]
  rw [div_lt_iff₀ hΩ]
  have h2 := hω.2
  unfold marginalFreq at h2
  linarith

/-- **Universal cyclotron damping for `T_⊥ ≤ T_∥`**:
Whenever `0 < T_⊥ ≤ T_∥` (in particular for an isotropic Maxwellian `T_⊥ = T_∥`),
every parallel-propagating mode with `ω ∈ (0, Ω)` is strictly damped (`γ(ω) < 0`). -/
theorem universal_damping_of_Tperp_le_Tpar {c ωp Ω vPar Tperp Tpar : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hvPar : 0 < vPar)
    (hTperp : 0 < Tperp) (hle : Tperp ≤ Tpar) :
    ∀ ω ∈ Ioo 0 Ω, coldGrowthRate c ωp Ω vPar Tperp Tpar ω < 0 := by
  have hTpar : 0 < Tpar := hTperp.trans_le hle
  intro ω hω
  have hΩ : 0 < Ω := hω.1.trans hω.2
  have hk : 0 < coldWavenumber c ωp Ω ω := coldWavenumber_pos hc hωp hω.1 hω.2
  unfold coldGrowthRate
  rw [sagdeev_shafranov_damping_iff hωp hvPar hTperp hTpar hk hω.1 hω.2]
  have h1 : 1 ≤ Tpar / Tperp := (one_le_div hTperp).mpr hle
  have h2 : 0 < ω / Ω := div_pos hω.1 hΩ
  linarith

/-! ## Section 5: Resonant Energy Exponent, Whistler Limit, and Exponential Smallness -/

/-- Dimensionless resonant energy exponent `ζ = (Ω - ω)² / (k² v_{T∥}²) = (v_res / v_{T∥})²`. -/
noncomputable def resonanceExponent (vPar Ω ω k : ℝ) : ℝ :=
  (Ω - ω) ^ 2 / (k ^ 2 * vPar ^ 2)

/-- Resonant energy exponent along the cold parallel dispersion branch `k = k(ω)`. -/
noncomputable def coldResonanceExponent (c ωp Ω vPar ω : ℝ) : ℝ :=
  resonanceExponent vPar Ω ω (coldWavenumber c ωp Ω ω)

/-- Parallel plasma beta parameter `β_∥ = ω_p² v_{T∥}² / (c² Ω²)`. -/
noncomputable def parallelBeta (c ωp Ω vPar : ℝ) : ℝ :=
  ωp ^ 2 * vPar ^ 2 / (c ^ 2 * Ω ^ 2)

/-- Dense-plasma whistler-limit resonant energy exponent `ζ_whistler(ω) = (Ω - ω)³ / (β_∥ ω Ω²)`. -/
noncomputable def whistlerResonanceExponent (β Ω ω : ℝ) : ℝ :=
  (Ω - ω) ^ 3 / (β * ω * Ω ^ 2)

/-- **Exact resonant energy exponent along the cold dispersion branch**:
`ζ(ω) = c² (Ω - ω)³ / (ω (ω_p² + ω (Ω - ω)) v_{T∥}²)`. -/
theorem coldResonanceExponent_eq {c ωp Ω vPar ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hvPar : 0 < vPar) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    coldResonanceExponent c ωp Ω vPar ω =
      c ^ 2 * (Ω - ω) ^ 3 / (ω * (ωp ^ 2 + ω * (Ω - ω)) * vPar ^ 2) := by
  unfold coldResonanceExponent resonanceExponent
  rw [coldWavenumber_sq hc hωp hω0 hωΩ]
  unfold coldWavenumberSq
  have hsub : 0 < Ω - ω := sub_pos.mpr hωΩ
  have hdenom : 0 < ωp ^ 2 + ω * (Ω - ω) := by positivity
  field_simp [hc.ne', hvPar.ne', hω0.ne', hsub.ne', hdenom.ne']
  ring

/-- **Strict antitonicity of the resonant energy exponent**:
`ζ(ω)` is strictly decreasing on `(0, Ω)` (lower frequencies resonate farther out in the
Maxwellian tail). -/
theorem coldResonanceExponent_strictAntiOn {c ωp Ω vPar : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hvPar : 0 < vPar) :
    StrictAntiOn (coldResonanceExponent c ωp Ω vPar) (Ioo 0 Ω) := by
  intro ω₁ h₁ ω₂ h₂ hlt
  unfold coldResonanceExponent resonanceExponent
  have hk₁ : 0 < coldWavenumber c ωp Ω ω₁ := coldWavenumber_pos hc hωp h₁.1 h₁.2
  have hk₂ : 0 < coldWavenumber c ωp Ω ω₂ := coldWavenumber_pos hc hωp h₂.1 h₂.2
  have hk_lt : coldWavenumber c ωp Ω ω₁ < coldWavenumber c ωp Ω ω₂ :=
    coldWavenumber_strictMonoOn hc hωp h₁ h₂ hlt
  have hnum_lt : (Ω - ω₂) ^ 2 < (Ω - ω₁) ^ 2 := by
    have hsub1 : 0 < Ω - ω₁ := sub_pos.mpr h₁.2
    have hsub2 : 0 < Ω - ω₂ := sub_pos.mpr h₂.2
    nlinarith
  have hden1 : 0 < coldWavenumber c ωp Ω ω₁ ^ 2 * vPar ^ 2 := by positivity
  have hden2 : 0 < coldWavenumber c ωp Ω ω₂ ^ 2 * vPar ^ 2 := by positivity
  have hden_lt : coldWavenumber c ωp Ω ω₁ ^ 2 * vPar ^ 2 <
      coldWavenumber c ωp Ω ω₂ ^ 2 * vPar ^ 2 := by
    have hsq : coldWavenumber c ωp Ω ω₁ ^ 2 < coldWavenumber c ωp Ω ω₂ ^ 2 := by nlinarith
    exact mul_lt_mul_of_pos_right hsq (by positivity)
  rw [div_lt_div_iff₀ hden2 hden1]
  have hsub2_sq : 0 < (Ω - ω₂) ^ 2 := sq_pos_of_pos (sub_pos.mpr h₂.2)
  nlinarith

/-- **Relation between full cold and dense-plasma whistler exponents**:
`ζ(ω) = (ω_p² / (ω_p² + ω (Ω - ω))) · ζ_whistler(ω)`. -/
theorem coldResonanceExponent_eq_whistler_mul {c ωp Ω vPar ω : ℝ}
    (hc : 0 < c) (hωp : 0 < ωp) (hvPar : 0 < vPar) (hω0 : 0 < ω) (hωΩ : ω < Ω) :
    coldResonanceExponent c ωp Ω vPar ω =
      (ωp ^ 2 / (ωp ^ 2 + ω * (Ω - ω))) *
        whistlerResonanceExponent (parallelBeta c ωp Ω vPar) Ω ω := by
  rw [coldResonanceExponent_eq hc hωp hvPar hω0 hωΩ]
  unfold whistlerResonanceExponent parallelBeta
  have hΩ : 0 < Ω := hω0.trans hωΩ
  have hsub : 0 < Ω - ω := sub_pos.mpr hωΩ
  have hdenom : 0 < ωp ^ 2 + ω * (Ω - ω) := by positivity
  field_simp [hc.ne', hωp.ne', hΩ.ne', hvPar.ne', hω0.ne', hdenom.ne']

/-- **Threshold resonant exponent at the marginal frequency**:
At `ω_max = Ω (1 - T_∥ / T_⊥) = Ω A / (A + 1)`, the whistler-limit exponent equals
`ζ_whistler(ω_max) = 1 / (β_∥ A (A + 1)²)`. -/
theorem whistlerResonanceExponent_at_marginal {β Ω Tperp Tpar : ℝ}
    (hβ : 0 < β) (hΩ : 0 < Ω) (hTpar : 0 < Tpar) (hAniso : Tpar < Tperp) :
    whistlerResonanceExponent β Ω (marginalFreq Tperp Tpar Ω) =
      1 / (β * anisotropy Tperp Tpar * (anisotropy Tperp Tpar + 1) ^ 2) := by
  unfold whistlerResonanceExponent marginalFreq anisotropy
  have hTperp : 0 < Tperp := hTpar.trans hAniso
  have hA : 0 < Tperp / Tpar - 1 := sub_pos.mpr ((one_lt_div hTpar).mpr hAniso)
  have h1 : 0 < 1 - Tpar / Tperp := sub_pos.mpr ((div_lt_one hTperp).mpr hAniso)
  have hA1 : Tperp / Tpar - 1 + 1 ≠ 0 := by
    have : Tperp / Tpar - 1 + 1 = Tperp / Tpar := by ring
    rw [this]; positivity
  field_simp [hβ.ne', hΩ.ne', hTperp.ne', hTpar.ne', hA.ne', h1.ne', hA1]
  ring

/-- **Uniform exponential upper bound across the unstable band**:
For every unstable frequency `ω ∈ (0, ω_max)` in the dense-plasma whistler limit, the resonant
Boltzmann tail factor satisfies `exp(-ζ_whistler(ω)) < exp(-1 / (β_∥ A (A + 1)²))`. -/
theorem whistler_tail_exponential_bound_on_unstable_band {β Ω Tperp Tpar ω : ℝ}
    (hβ : 0 < β) (hΩ : 0 < Ω) (hTpar : 0 < Tpar) (hAniso : Tpar < Tperp)
    (hω0 : 0 < ω) (hωmax : ω < marginalFreq Tperp Tpar Ω) :
    Real.exp (-whistlerResonanceExponent β Ω ω) <
      Real.exp (-(1 / (β * anisotropy Tperp Tpar * (anisotropy Tperp Tpar + 1) ^ 2))) := by
  rw [← whistlerResonanceExponent_at_marginal hβ hΩ hTpar hAniso]
  apply Real.exp_lt_exp.mpr
  rw [neg_lt_neg_iff]
  have hTperp : 0 < Tperp := hTpar.trans hAniso
  have hmax_lt : marginalFreq Tperp Tpar Ω < Ω := by
    unfold marginalFreq
    have hpos : 0 < Tpar / Tperp := div_pos hTpar hTperp
    nlinarith
  have hmax_pos : 0 < marginalFreq Tperp Tpar Ω := hω0.trans hωmax
  unfold whistlerResonanceExponent
  have hden1 : 0 < β * marginalFreq Tperp Tpar Ω * Ω ^ 2 := by positivity
  have hden2 : 0 < β * ω * Ω ^ 2 := by positivity
  rw [div_lt_div_iff₀ hden1 hden2]
  have hsub1 : 0 < Ω - marginalFreq Tperp Tpar Ω := sub_pos.mpr hmax_lt
  have hsub2 : Ω - marginalFreq Tperp Tpar Ω < Ω - ω := by linarith
  have hcube : (Ω - marginalFreq Tperp Tpar Ω) ^ 3 < (Ω - ω) ^ 3 :=
    pow_lt_pow_left₀ hsub2 hsub1.le (by norm_num)
  have hden_lt : β * ω * Ω ^ 2 < β * marginalFreq Tperp Tpar Ω * Ω ^ 2 := by
    have : 0 < β * Ω ^ 2 := by positivity
    nlinarith
  have hcube_pos : 0 < (Ω - marginalFreq Tperp Tpar Ω) ^ 3 := pow_pos hsub1 3
  nlinarith

/-- **Super-polynomial (flat) vanishing at small anisotropy**:
For every `β_∥ > 0` and every `n : ℕ`,
`exp(-1 / (β_∥ A (A + 1)²)) / A^n → 0` as `A → 0⁺`.
Thus the Sagdeev–Shafranov tail-particle instability vanishes to all polynomial orders in the
anisotropy `A = T_⊥/T_∥ - 1`, explaining why fluid/MHD expansions fail to detect it. -/
theorem whistler_marginal_exp_flat_as_anisotropy_zero {β : ℝ} (hβ : 0 < β) (n : ℕ) :
    Tendsto (fun A => Real.exp (-(1 / (β * A * (A + 1) ^ 2))) / A ^ n) (𝓝[>] 0) (𝓝 0) := by
  let g : ℝ → ℝ := fun A =>
    ((n + 1).factorial : ℝ) * (β * (A + 1) ^ 2) ^ (n + 1) * A
  have hg : Tendsto g (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt g 0 := by
      dsimp [g]
      exact (continuous_const.mul
        ((continuous_const.mul ((continuous_id.add continuous_const).pow 2)).pow (n + 1))).mul
        continuous_id |>.continuousAt
    have hval : g 0 = 0 := by dsimp [g]; ring
    simpa [hval] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    positivity
  · filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A)
    set x : ℝ := 1 / (β * A * (A + 1) ^ 2) with hx_def
    have hx_pos : 0 < x := by positivity
    have hpow_le : x ^ (n + 1) / ((n + 1).factorial : ℝ) ≤ Real.exp x :=
      Real.pow_div_factorial_le_exp x hx_pos.le (n + 1)
    have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hexp_inv : Real.exp (-x) ≤ ((n + 1).factorial : ℝ) / x ^ (n + 1) := by
      rw [Real.exp_neg, inv_eq_one_div, div_le_div_iff₀ (Real.exp_pos x) (pow_pos hx_pos _)]
      have hmul : x ^ (n + 1) ≤ Real.exp x * ((n + 1).factorial : ℝ) := by
        rwa [div_le_iff₀ hfac_pos] at hpow_le
      linarith
    have hdiv : Real.exp (-x) / A ^ n ≤ ((n + 1).factorial : ℝ) / x ^ (n + 1) / A ^ n :=
      div_le_div_of_nonneg_right hexp_inv (by positivity)
    refine hdiv.trans_eq ?_
    dsimp [g]
    have hmul : β * A * (A + 1) ^ 2 = (β * (A + 1) ^ 2) * A := by ring
    rw [hx_def, hmul, one_div, inv_pow, div_inv_eq_mul, mul_pow, pow_succ]
    have hAn : A ^ n ≠ 0 := by positivity
    field_simp [hAn]
    ring

end SovietLean.SagdeevShafranov1960
