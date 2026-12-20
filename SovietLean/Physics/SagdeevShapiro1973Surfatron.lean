module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Sagdeev & Shapiro (1973), *Influence of a transverse magnetic field on Landau damping*

Entry: `entries/physics/1973-sagdeev-shapiro-magnetic-landau-damping/`.

This module formalizes the mathematical core of R. Z. Sagdeev and V. D. Shapiro's 1973 paper
(«Влияние поперечного магнитного поля на затухание Ландау», *Письма в ЖЭТФ* **17**, вып. 7,
389–394 (1973); English translation: *JETP Letters* **17** (7), 279–282 (1973)) on the nonlinear
dynamics of a charged particle in a longitudinal electrostatic plasma wave
`E = E₀ sin(k x - ω t) x̂` and a transverse magnetic field `B = B₀ ẑ`, together with its
relativistic extension to unlimited *surfatron* acceleration (Katsouleas & Dawson, 1983):

1. **Exact non-relativistic Lorentz dynamics & invariants**:
   - Exact conservation of canonical `y`-momentum `P_y/m = v_y + Ω x = const`.
   - Exact reduction of the wave-frame phase `ξ(t) = k x(t) - ω t` to the driven biased-pendulum
     equation `ξ'' + Ω² ξ = ω_B² sin ξ + k Ω (v_{y0} + Ω x₀) - Ω² ω t`.
   - Instantaneous kinetic energy balance `d/dt [½ m (v_x² + v_y²)] = q E₀ v_x sin ξ` (the
     magnetic field does zero work).
   - Exact wave-frame mechanical energy rate `d H_wf / dt = -m Ω v_φ v_y` and the **exact
     wave-frame Jacobi invariant**
     `K(t) = ½ m ((v_x - v_φ)² + v_y²) + (q E₀ / k) cos ξ + m Ω v_φ y`.

2. **Non-relativistic trapping, transverse acceleration & unconditional magnetic detrapping**:
   - Along any trapped trajectory, `v_y(t) = v_{y0} - Ω v_φ t - (Ω / k)(ξ(t) - ξ₀)`.
   - Force balance in the trough holds iff `|v_y| ≤ c E₀ / B₀ = q E₀ / (m Ω) = ω_B² / (k Ω)`.
   - **Unconditional non-relativistic detrapping** (`no_permanent_nonrelativistic_trapping`): for
     every `Ω > 0, ω > 0, E₀ > 0`, NO solution of the non-relativistic Lorentz equations can
     remain phase-bounded (`|ξ(t)| ≤ M`) for all `t ≥ 0`. Every trapped particle is eventually
     detrapped, carrying away kinetic energy `ΔE_y = ½ m (c E₀ / B₀)²` in time
     `t_detrap = ω_B² / (Ω² ω)` and preventing nonlinear saturation of Landau damping.

3. **Static effective potential & strong-field suppression of trapping (`Ω ≥ ω_B`)**:
   - For the autonomous potential `U_eff(ξ) = ½ Ω² ξ² + ω_B² cos ξ`, `U_eff''(ξ) = Ω² - ω_B² cos ξ`.
   - When `Ω > ω_B`, `U_eff` is strictly convex on `ℝ`; for all `Ω ≥ ω_B`, `U_eff'` is strictly
     increasing and `ξ = 0` is the unique critical point and strict global minimizer (no secondary
     trapping wells).
   - When `0 < Ω < ω_B`, `ξ = 0` is a local maximum (`U_eff''(0) < 0`) and there exists a unique
     symmetric pair of stable local minima `±ξ_*` with `ξ_* ∈ (0, π)`, `U_eff''(±ξ_*) > 0`, and
     `U_eff(±ξ_*) < U_eff(0)`.

4. **Relativistic surfatron acceleration & exact threshold `E₀ > γ_φ B₀`**:
   - Along a phase-locked trajectory `v_x = v_φ < c` with `p_y(t) = p_{y0} - q (v_φ / c) B₀ t`,
     `γ(t) = γ_φ √(1 + (p_y(t) / (m c))²)` satisfies the exact relativistic dispersion relation
     `γ² = 1 + (p_x² + p_y²) / (m c)²` and the exact Lorentz force residual identity
     `dp_x/dt - q (v_y / c) B₀ = -γ_φ² q (v_y / c) B₀`.
   - Because `|v_y(t)| < c / γ_φ` for all `t ∈ ℝ`, the required longitudinal wave force obeys the
     universal ceiling `|F_req(t)| < γ_φ q B₀`.
   - For `E₀ ≥ γ_φ B₀`, the wave force suffices for all `t ∈ ℝ` (unlimited relativistic surfatron
     trapping), the equilibrium phase converges to `arcsin(γ_φ B₀ / E₀)` (when `E₀ > γ_φ B₀`), and
     the relativistic energy grows linearly without bound at exact asymptotic rate
     `E(t) / t → γ_φ q v_φ B₀`.
   - Conversely, for `0 < E₀ < γ_φ B₀`, the required force exceeds `q E₀` in finite time and
     relativistic phase-locking still breaks down.

| Topic | Lean | Status |
|---|---|---|
| Canonical `y`-momentum conservation | `canonical_y_momentum_conserved` | proved |
| Reduced biased-pendulum phase ODE | `wave_phase_ode` | proved |
| Zero magnetic work / KE rate | `kinetic_energy_rate` | proved |
| Wave-frame Jacobi invariant | `wave_frame_jacobi_invariant` | proved |
| Force-balance `E × B` criterion | `force_balance_iff` | proved |
| Unconditional non-rel. detrapping | `no_permanent_nonrelativistic_trapping` | proved |
| Detrapping time, energy & bounce count | `detrap_time_and_energy_gain` | proved |
| Strong-field suppression (`Ω ≥ ω_B`) | `strong_field_unique_critical_point` | proved |
| Weak-field trapping wells (`Ω < ω_B`) | `weak_field_trapping_wells_exist` | proved |
| Relativistic surfatron force identity | `surfPx_lorentz_residual` | proved |
| Unlimited trapping (`E₀ ≥ γ_φ B₀`) | `surfatron_unlimited_trapping_sufficient` | proved |
| Linear energy growth `E(t)/t → γ_φ q v_φ B₀` | `surfEnergy_asymptotic_rate` | proved |
| Detrapping below threshold (`E₀ < γ_φ B₀`) | `surfatron_detrapping_below_threshold` | proved |
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace SovietLean.SagdeevShapiro1973

/-! ## Section 1: Non-Relativistic Lorentz Dynamics, Canonical Momentum & Wave-Frame Invariant -/

/-- Physical parameters (Gaussian CGS units) for a charged particle of charge `q > 0` and
mass `m > 0` in a longitudinal electrostatic wave `E = E₀ sin(k x - ω t) x̂` and a static
transverse magnetic field `B = B₀ ẑ`. -/
structure WaveParams where
  q : ℝ
  m : ℝ
  c : ℝ
  E₀ : ℝ
  B₀ : ℝ
  k : ℝ
  ω : ℝ
  hq : 0 < q
  hm : 0 < m
  hc : 0 < c
  hE : 0 < E₀
  hB : 0 < B₀
  hk : 0 < k
  hω : 0 < ω

namespace WaveParams

/-- Cyclotron frequency `Ω = q B₀ / (m c) > 0`. -/
noncomputable def cyclotronFreq (p : WaveParams) : ℝ := p.q * p.B₀ / (p.m * p.c)

/-- Squared wave bounce (trapping) frequency `ω_B² = q k E₀ / m > 0`. -/
noncomputable def bounceFreqSq (p : WaveParams) : ℝ := p.q * p.k * p.E₀ / p.m

/-- Wave bounce (trapping) frequency `ω_B = √(q k E₀ / m) > 0`. -/
noncomputable def bounceFreq (p : WaveParams) : ℝ := Real.sqrt p.bounceFreqSq

/-- Wave phase velocity `v_φ = ω / k > 0`. -/
noncomputable def phaseVel (p : WaveParams) : ℝ := p.ω / p.k

/-- `E × B` drift velocity `v_{E×B} = c E₀ / B₀ > 0`, the maximum transverse velocity
sustainable by the wave trough. -/
noncomputable def exbVel (p : WaveParams) : ℝ := p.c * p.E₀ / p.B₀

/-- Characteristic non-relativistic magnetic detrapping time `t_detrap = ω_B² / (Ω² ω)`. -/
noncomputable def detrapTime (p : WaveParams) : ℝ :=
  p.bounceFreqSq / (p.cyclotronFreq ^ 2 * p.ω)

theorem cyclotronFreq_pos (p : WaveParams) : 0 < p.cyclotronFreq := by
  unfold cyclotronFreq; exact div_pos (mul_pos p.hq p.hB) (mul_pos p.hm p.hc)

theorem bounceFreqSq_pos (p : WaveParams) : 0 < p.bounceFreqSq := by
  unfold bounceFreqSq; exact div_pos (mul_pos (mul_pos p.hq p.hk) p.hE) p.hm

theorem bounceFreq_pos (p : WaveParams) : 0 < p.bounceFreq :=
  Real.sqrt_pos.mpr p.bounceFreqSq_pos

theorem bounceFreq_sq (p : WaveParams) : p.bounceFreq ^ 2 = p.bounceFreqSq :=
  Real.sq_sqrt p.bounceFreqSq_pos.le

theorem phaseVel_pos (p : WaveParams) : 0 < p.phaseVel :=
  div_pos p.hω p.hk

theorem exbVel_pos (p : WaveParams) : 0 < p.exbVel :=
  div_pos (mul_pos p.hc p.hE) p.hB

theorem detrapTime_pos (p : WaveParams) : 0 < p.detrapTime :=
  div_pos p.bounceFreqSq_pos (mul_pos (sq_pos_of_pos p.cyclotronFreq_pos) p.hω)

end WaveParams

/-- A global classical solution `(x(t), y(t))` of the non-relativistic Lorentz equations
`x'' = (q E₀ / m) sin(k x - ω t) + Ω y'`, `y'' = -Ω x'`. -/
structure LorentzTrajectory (p : WaveParams) where
  x : ℝ → ℝ
  y : ℝ → ℝ
  vx : ℝ → ℝ
  vy : ℝ → ℝ
  hx : ∀ t, HasDerivAt x (vx t) t
  hy : ∀ t, HasDerivAt y (vy t) t
  hvx : ∀ t, HasDerivAt vx
    (p.q * p.E₀ / p.m * Real.sin (p.k * x t - p.ω * t) + p.cyclotronFreq * vy t) t
  hvy : ∀ t, HasDerivAt vy (-p.cyclotronFreq * vx t) t

namespace LorentzTrajectory

/-- Wave-frame phase `ξ(t) = k x(t) - ω t`. -/
noncomputable def phase {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) : ℝ :=
  p.k * traj.x t - p.ω * t

/-- Time derivative of the wave-frame phase `ξ'(t) = k v_x(t) - ω`. -/
noncomputable def phaseVel {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) : ℝ :=
  p.k * traj.vx t - p.ω

/-- Specific canonical `y`-momentum `P_y(t) / m = v_y(t) + Ω x(t)`. -/
noncomputable def canonicalPy {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) : ℝ :=
  traj.vy t + p.cyclotronFreq * traj.x t

/-- Non-relativistic kinetic energy `E_kin(t) = ½ m (v_x(t)² + v_y(t)²)`. -/
noncomputable def kineticEnergy {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.m * (traj.vx t ^ 2 + traj.vy t ^ 2)

/-- Wave-frame mechanical energy `H_wf(t) = ½ m ((v_x - v_φ)² + v_y²) + (q E₀ / k) cos ξ`. -/
noncomputable def waveFrameEnergy {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * p.m * ((traj.vx t - p.phaseVel) ^ 2 + traj.vy t ^ 2) +
    p.q * p.E₀ / p.k * Real.cos (traj.phase t)

/-- Exact wave-frame Jacobi invariant
`K(t) = ½ m ((v_x - v_φ)² + v_y²) + (q E₀ / k) cos ξ + m Ω v_φ y`,
which includes the potential energy `m Ω v_φ y = q (v_φ / c) B₀ y` of the motional electric
field `E_y' = -(v_φ / c) B₀` in the frame co-moving with the wave. -/
noncomputable def waveFrameJacobi {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) : ℝ :=
  traj.waveFrameEnergy t + p.m * p.cyclotronFreq * p.phaseVel * traj.y t

end LorentzTrajectory

/-- **Zero derivative of canonical `y`-momentum**: `d/dt (v_y + Ω x) = 0`. -/
theorem canonical_y_momentum_deriv {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) :
    HasDerivAt traj.canonicalPy 0 t := by
  unfold LorentzTrajectory.canonicalPy
  have h1 := (traj.hvy t).add ((traj.hx t).const_mul p.cyclotronFreq)
  convert h1 using 1
  ring

/-- **Exact conservation of canonical `y`-momentum**: for all `t ∈ ℝ`,
`v_y(t) + Ω x(t) = v_y(0) + Ω x(0)`. -/
theorem canonical_y_momentum_conserved {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) :
    traj.vy t + p.cyclotronFreq * traj.x t = traj.vy 0 + p.cyclotronFreq * traj.x 0 := by
  have hconst := is_const_of_deriv_eq_zero
    (fun s => (canonical_y_momentum_deriv traj s).differentiableAt)
    (fun s => (canonical_y_momentum_deriv traj s).deriv) t 0
  exact hconst

/-- **Exact reduced biased-pendulum phase ODE** (Sagdeev & Shapiro 1973):
the wave-frame phase `ξ(t) = k x(t) - ω t` satisfies
`ξ''(t) = ω_B² sin ξ(t) - Ω² ξ(t) + k Ω (v_y(0) + Ω x(0)) - Ω² ω t`. -/
theorem wave_phase_ode {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) :
    HasDerivAt traj.phase (traj.phaseVel t) t ∧
    HasDerivAt traj.phaseVel
      (p.bounceFreqSq * Real.sin (traj.phase t) - p.cyclotronFreq ^ 2 * traj.phase t +
        p.k * p.cyclotronFreq * traj.canonicalPy 0 - p.cyclotronFreq ^ 2 * p.ω * t) t := by
  constructor
  · unfold LorentzTrajectory.phase LorentzTrajectory.phaseVel
    have h1 : HasDerivAt (fun s => p.k * traj.x s - p.ω * s) (p.k * traj.vx t - p.ω * 1) t :=
      ((traj.hx t).const_mul p.k).sub ((hasDerivAt_id' t).const_mul p.ω)
    simpa only [mul_one] using h1
  · unfold LorentzTrajectory.phaseVel
    have h1 : HasDerivAt (fun s => p.k * traj.vx s - p.ω)
        (p.k * (p.q * p.E₀ / p.m * Real.sin (p.k * traj.x t - p.ω * t) +
          p.cyclotronFreq * traj.vy t)) t :=
      ((traj.hvx t).const_mul p.k).sub_const p.ω
    convert h1 using 1
    have hpy := canonical_y_momentum_conserved traj t
    have hvy_eq : traj.vy t = traj.canonicalPy 0 - p.cyclotronFreq * traj.x t := by
      unfold LorentzTrajectory.canonicalPy; linarith
    unfold LorentzTrajectory.phase WaveParams.bounceFreqSq
    rw [hvy_eq]
    have hm : p.m ≠ 0 := p.hm.ne'
    field_simp
    ring

/-- **Instantaneous kinetic energy balance** (magnetic field does zero work):
`d/dt [½ m (v_x² + v_y²)] = q E₀ v_x sin(k x - ω t)`. -/
theorem kinetic_energy_rate {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) :
    HasDerivAt traj.kineticEnergy (p.q * p.E₀ * traj.vx t * Real.sin (traj.phase t)) t := by
  unfold LorentzTrajectory.kineticEnergy LorentzTrajectory.phase
  have hvx2 := (traj.hvx t).pow 2
  have hvy2 := (traj.hvy t).pow 2
  have hsum := (hvx2.add hvy2).const_mul ((1 / 2 : ℝ) * p.m)
  convert hsum using 1
  have hm : p.m ≠ 0 := p.hm.ne'
  field_simp
  ring

/-- **Wave-frame mechanical energy rate**:
`d/dt [½ m ((v_x - v_φ)² + v_y²) + (q E₀ / k) cos ξ] = -m Ω v_φ v_y`.
The work of the electrostatic wave cancels identically in the wave frame, leaving only the power
of the motional transverse electric field `E_y' = -(v_φ / c) B₀`. -/
theorem wave_frame_energy_rate {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) :
    HasDerivAt traj.waveFrameEnergy (-p.m * p.cyclotronFreq * p.phaseVel * traj.vy t) t := by
  unfold LorentzTrajectory.waveFrameEnergy
  have h1 : HasDerivAt (fun s => traj.vx s - p.phaseVel)
      (p.q * p.E₀ / p.m * Real.sin (traj.phase t) + p.cyclotronFreq * traj.vy t) t :=
    (traj.hvx t).sub_const p.phaseVel
  have hkin : HasDerivAt
      (fun s => (1 / 2 : ℝ) * p.m * ((traj.vx s - p.phaseVel) ^ 2 + traj.vy s ^ 2))
      ((1 / 2 : ℝ) * p.m * (2 * (traj.vx t - p.phaseVel) ^ (2 - 1) *
        (p.q * p.E₀ / p.m * Real.sin (traj.phase t) + p.cyclotronFreq * traj.vy t) +
        2 * traj.vy t ^ (2 - 1) * (-p.cyclotronFreq * traj.vx t))) t :=
    ((h1.pow 2).add ((traj.hvy t).pow 2)).const_mul ((1 / 2 : ℝ) * p.m)
  have hphase : HasDerivAt traj.phase (traj.phaseVel t) t := (wave_phase_ode traj t).1
  have hpot : HasDerivAt (fun s => p.q * p.E₀ / p.k * Real.cos (traj.phase s))
      (p.q * p.E₀ / p.k * (-Real.sin (traj.phase t) * traj.phaseVel t)) t :=
    ((Real.hasDerivAt_cos (traj.phase t)).comp t hphase).const_mul (p.q * p.E₀ / p.k)
  convert hkin.add hpot using 1
  unfold LorentzTrajectory.phaseVel WaveParams.phaseVel
  have hm : p.m ≠ 0 := p.hm.ne'
  have hk : p.k ≠ 0 := p.hk.ne'
  simp only [Nat.reduceSub, pow_one]
  field_simp
  ring

/-- **Exact wave-frame Jacobi invariant**:
`K(t) = ½ m ((v_x - v_φ)² + v_y²) + (q E₀ / k) cos(k x - ω t) + m Ω v_φ y` is strictly constant
along every trajectory of the Lorentz equations. -/
theorem wave_frame_jacobi_invariant {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) :
    traj.waveFrameJacobi t = traj.waveFrameJacobi 0 := by
  have hderiv : ∀ s, HasDerivAt traj.waveFrameJacobi 0 s := by
    intro s
    unfold LorentzTrajectory.waveFrameJacobi
    have h := (wave_frame_energy_rate traj s).add
      ((traj.hy s).const_mul (p.m * p.cyclotronFreq * p.phaseVel))
    convert h using 1
    ring
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t 0

/-! ## Section 2: Non-Relativistic Trapping, Transverse Acceleration & Magnetic Detrapping -/

/-- **Transverse velocity growth in wave-frame phase coordinates**:
`v_y(t) = v_y(0) - Ω v_φ t - (Ω / k) (ξ(t) - ξ(0))`.
In particular, while a particle remains trapped in a wave trough (`ξ(t) = O(1)`), its transverse
velocity grows linearly at rate `-Ω v_φ`. -/
theorem trapped_transverse_velocity_growth {p : WaveParams} (traj : LorentzTrajectory p) (t : ℝ) :
    traj.vy t = traj.vy 0 - p.cyclotronFreq * p.phaseVel * t -
      p.cyclotronFreq / p.k * (traj.phase t - traj.phase 0) := by
  have hpy := canonical_y_momentum_conserved traj t
  unfold LorentzTrajectory.phase WaveParams.phaseVel
  have hk : p.k ≠ 0 := p.hk.ne'
  have hvy : traj.vy t = traj.vy 0 - p.cyclotronFreq * (traj.x t - traj.x 0) := by linarith
  rw [hvy]
  field_simp
  ring

/-- **Identities for the `E × B` trapping ceiling velocity**:
`c E₀ / B₀ = q E₀ / (m Ω) = ω_B² / (k Ω)`. -/
theorem exb_vel_identities (p : WaveParams) :
    p.exbVel = p.q * p.E₀ / (p.m * p.cyclotronFreq) ∧
    p.exbVel = p.bounceFreqSq / (p.k * p.cyclotronFreq) := by
  unfold WaveParams.exbVel WaveParams.cyclotronFreq WaveParams.bounceFreqSq
  have hq : p.q ≠ 0 := p.hq.ne'
  have hm : p.m ≠ 0 := p.hm.ne'
  have hc : p.c ≠ 0 := p.hc.ne'
  have hB : p.B₀ ≠ 0 := p.hB.ne'
  have hk : p.k ≠ 0 := p.hk.ne'
  constructor <;> field_simp

/-- **Force-balance trapping criterion**: a stationary wave phase (`x'' = 0`) exists at transverse
velocity `v_y` if and only if `|v_y| ≤ c E₀ / B₀`. -/
theorem force_balance_iff (p : WaveParams) (vy : ℝ) :
    (∃ ξ : ℝ, p.q * p.E₀ / p.m * Real.sin ξ + p.cyclotronFreq * vy = 0) ↔
      |vy| ≤ p.exbVel := by
  have hΩ : 0 < p.cyclotronFreq := p.cyclotronFreq_pos
  have hex : p.exbVel = p.q * p.E₀ / (p.m * p.cyclotronFreq) := (exb_vel_identities p).1
  have hA : 0 < p.q * p.E₀ / p.m := div_pos (mul_pos p.hq p.hE) p.hm
  constructor
  · rintro ⟨ξ, hξ⟩
    have hvy_eq : vy = -(p.q * p.E₀ / (p.m * p.cyclotronFreq)) * Real.sin ξ := by
      have hm : p.m ≠ 0 := p.hm.ne'
      have hΩne : p.cyclotronFreq ≠ 0 := hΩ.ne'
      field_simp at hξ ⊢
      linarith
    rw [hvy_eq, hex, abs_mul, abs_neg, abs_of_pos (div_pos (mul_pos p.hq p.hE) (mul_pos p.hm hΩ))]
    calc p.q * p.E₀ / (p.m * p.cyclotronFreq) * |Real.sin ξ|
        ≤ p.q * p.E₀ / (p.m * p.cyclotronFreq) * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ξ)
            (div_pos (mul_pos p.hq p.hE) (mul_pos p.hm hΩ)).le
      _ = p.q * p.E₀ / (p.m * p.cyclotronFreq) := mul_one _
  · intro hle
    rw [hex] at hle
    set u := -(p.cyclotronFreq * vy) / (p.q * p.E₀ / p.m) with hu_def
    have hu_abs : |u| ≤ 1 := by
      rw [hu_def, abs_div, abs_neg, abs_mul, abs_of_pos hΩ, abs_of_pos hA, div_le_one hA]
      have hmul := mul_le_mul_of_nonneg_left hle hΩ.le
      have hΩne : p.cyclotronFreq ≠ 0 := hΩ.ne'
      have hm : p.m ≠ 0 := p.hm.ne'
      have hsimp : p.cyclotronFreq * (p.q * p.E₀ / (p.m * p.cyclotronFreq)) = p.q * p.E₀ / p.m := by
        field_simp
      linarith
    have hu_mem : u ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp hu_abs
    refine ⟨Real.arcsin u, ?_⟩
    rw [Real.sin_arcsin hu_mem.1 hu_mem.2, hu_def]
    have hqne : p.q ≠ 0 := p.hq.ne'
    have hEne : p.E₀ ≠ 0 := p.hE.ne'
    have hmne : p.m ≠ 0 := p.hm.ne'
    field_simp
    ring

/-- **Finite-time exceedance of the `E × B` ceiling**: if a trajectory's wave phase remains
bounded on `[0, ∞)`, then its transverse speed `|v_y(t)|` exceeds `c E₀ / B₀` for all
sufficiently large `t`. -/
theorem trapped_exceeds_exb_velocity {p : WaveParams} (traj : LorentzTrajectory p)
    {M : ℝ} (hM : ∀ t, 0 ≤ t → |traj.phase t| ≤ M) :
    ∃ T : ℝ, 0 ≤ T ∧ ∀ t, T ≤ t → p.exbVel < |traj.vy t| := by
  have hΩ : 0 < p.cyclotronFreq := p.cyclotronFreq_pos
  have hvφ : 0 < p.phaseVel := p.phaseVel_pos
  have hk : 0 < p.k := p.hk
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 le_rfl)
  set C := |traj.vy 0| + p.cyclotronFreq / p.k * (M + |traj.phase 0|) + p.exbVel + 1
  have hC : 0 < C := by
    have : 0 ≤ p.cyclotronFreq / p.k * (M + |traj.phase 0|) := by positivity
    linarith [abs_nonneg (traj.vy 0), p.exbVel_pos]
  set T := C / (p.cyclotronFreq * p.phaseVel)
  have hT : 0 ≤ T := div_nonneg hC.le (mul_pos hΩ hvφ).le
  refine ⟨T, hT, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans hT ht
  have hvy := trapped_transverse_velocity_growth traj t
  have hph : |traj.phase t - traj.phase 0| ≤ M + |traj.phase 0| :=
    calc |traj.phase t - traj.phase 0|
        ≤ |traj.phase t| + |traj.phase 0| := abs_sub _ _
      _ ≤ M + |traj.phase 0| := by linarith [hM t ht0]
  have hterm : -(p.cyclotronFreq / p.k * (traj.phase t - traj.phase 0)) ≤
      p.cyclotronFreq / p.k * (M + |traj.phase 0|) := by
    have h1 : -(traj.phase t - traj.phase 0) ≤ |traj.phase t - traj.phase 0| := neg_le_abs _
    have h2 : p.cyclotronFreq / p.k * (-(traj.phase t - traj.phase 0)) ≤
        p.cyclotronFreq / p.k * (M + |traj.phase 0|) :=
      mul_le_mul_of_nonneg_left (le_trans h1 hph) (div_pos hΩ hk).le
    linarith
  have hmul : C ≤ p.cyclotronFreq * p.phaseVel * t := by
    have h := mul_le_mul_of_nonneg_left ht (mul_pos hΩ hvφ).le
    have hne : p.cyclotronFreq * p.phaseVel ≠ 0 := (mul_pos hΩ hvφ).ne'
    have hsimp : p.cyclotronFreq * p.phaseVel * T = C := by
      simp only [T]; field_simp
    linarith
  have hvy_neg : traj.vy t < -p.exbVel := by
    have hvy0 : traj.vy 0 ≤ |traj.vy 0| := le_abs_self _
    linarith
  have habs : -traj.vy t ≤ |traj.vy t| := neg_le_abs _
  linarith

/-- **Unconditional non-relativistic magnetic detrapping theorem** (Sagdeev & Shapiro 1973):
for any nonzero transverse magnetic field `B₀ > 0` and wave parameters `E₀, k, ω > 0`, NO solution
of the non-relativistic Lorentz equations can remain phase-trapped (`|k x(t) - ω t| ≤ M`) for all
`t ≥ 0`. Every trapped particle must eventually escape the wave trough, carrying away transverse
kinetic energy and restoring Landau damping against nonlinear saturation. -/
theorem no_permanent_nonrelativistic_trapping (p : WaveParams) (traj : LorentzTrajectory p) :
    ¬ ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → |traj.phase t| ≤ M := by
  rintro ⟨M, hM⟩
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 le_rfl)
  have hΩ2 : 0 < p.cyclotronFreq ^ 2 := sq_pos_of_pos p.cyclotronFreq_pos
  have hΩ2ω : 0 < p.cyclotronFreq ^ 2 * p.ω := mul_pos hΩ2 p.hω
  set K₀ := p.bounceFreqSq + p.cyclotronFreq ^ 2 * M + |p.k * p.cyclotronFreq * traj.canonicalPy 0|
  have hK₀ : 0 ≤ K₀ := by
    have : 0 ≤ p.bounceFreqSq := p.bounceFreqSq_pos.le
    have : 0 ≤ p.cyclotronFreq ^ 2 * M := mul_nonneg hΩ2.le hM0
    linarith [abs_nonneg (p.k * p.cyclotronFreq * traj.canonicalPy 0)]
  set T₀ := (K₀ + 1) / (p.cyclotronFreq ^ 2 * p.ω)
  have hT₀ : 0 ≤ T₀ := div_nonneg (by linarith) hΩ2ω.le
  -- Step 1: For all t ≥ T₀, ξ''(t) ≤ -1.
  have hacc : ∀ t, T₀ ≤ t →
      p.bounceFreqSq * Real.sin (traj.phase t) - p.cyclotronFreq ^ 2 * traj.phase t +
        p.k * p.cyclotronFreq * traj.canonicalPy 0 - p.cyclotronFreq ^ 2 * p.ω * t ≤ -1 := by
    intro t ht
    have ht0 : 0 ≤ t := le_trans hT₀ ht
    have h1 : p.bounceFreqSq * Real.sin (traj.phase t) ≤ p.bounceFreqSq := by
      calc p.bounceFreqSq * Real.sin (traj.phase t)
          ≤ p.bounceFreqSq * 1 :=
            mul_le_mul_of_nonneg_left (Real.sin_le_one _) p.bounceFreqSq_pos.le
        _ = p.bounceFreqSq := mul_one _
    have h2 : -(p.cyclotronFreq ^ 2 * traj.phase t) ≤ p.cyclotronFreq ^ 2 * M := by
      have hle : -traj.phase t ≤ M := le_trans (neg_le_abs _) (hM t ht0)
      nlinarith
    have h3 : p.k * p.cyclotronFreq * traj.canonicalPy 0 ≤
        |p.k * p.cyclotronFreq * traj.canonicalPy 0| := le_abs_self _
    have h4 : K₀ + 1 ≤ p.cyclotronFreq ^ 2 * p.ω * t := by
      have hmul := mul_le_mul_of_nonneg_left ht hΩ2ω.le
      have hne : p.cyclotronFreq ^ 2 * p.ω ≠ 0 := hΩ2ω.ne'
      have hsimp : p.cyclotronFreq ^ 2 * p.ω * T₀ = K₀ + 1 := mul_div_cancel₀ (K₀ + 1) hne
      linarith
    linarith
  -- Step 2: Integrate once on [T₀, ∞): ξ'(t) ≤ ξ'(T₀) - (t - T₀).
  set v₀ := traj.phaseVel T₀
  set ξ₀ := traj.phase T₀
  have hvel_le : ∀ t, T₀ ≤ t → traj.phaseVel t ≤ v₀ - (t - T₀) := by
    intro t ht
    let g : ℝ → ℝ := fun s => traj.phaseVel s + (s - T₀)
    have hg_deriv : ∀ s, HasDerivAt g
        ((p.bounceFreqSq * Real.sin (traj.phase s) - p.cyclotronFreq ^ 2 * traj.phase s +
          p.k * p.cyclotronFreq * traj.canonicalPy 0 - p.cyclotronFreq ^ 2 * p.ω * s) + 1) s := by
      intro s
      exact (wave_phase_ode traj s).2.add ((hasDerivAt_id' s).sub_const T₀)
    have hg_anti : AntitoneOn g (Set.Ici T₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      · exact (continuous_iff_continuousAt.mpr fun s => (hg_deriv s).continuousAt).continuousOn
      · exact fun s _ => (hg_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hg_deriv s).deriv]
        have hs' : T₀ ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        linarith [hacc s hs']
    have hle := hg_anti (le_rfl : T₀ ∈ Set.Ici T₀) ht ht
    simp only [g, sub_self, add_zero] at hle
    linarith
  -- Step 3: Integrate a second time on [T₀, ∞): ξ(t) ≤ ξ₀ + v₀(t - T₀) - ½(t - T₀)².
  have hpos_le : ∀ t, T₀ ≤ t → traj.phase t ≤ ξ₀ + v₀ * (t - T₀) - (1 / 2 : ℝ) * (t - T₀) ^ 2 := by
    intro t ht
    let h : ℝ → ℝ := fun s => traj.phase s - v₀ * (s - T₀) + (1 / 2 : ℝ) * (s - T₀) ^ 2
    have hh_deriv : ∀ s, HasDerivAt h (traj.phaseVel s - v₀ + (s - T₀)) s := by
      intro s
      have hs1 : HasDerivAt (fun u => u - T₀) 1 s := (hasDerivAt_id' s).sub_const T₀
      have hs2 : HasDerivAt (fun u => v₀ * (u - T₀)) (v₀ * 1) s := hs1.const_mul v₀
      have hs3 : HasDerivAt (fun u => (1 / 2 : ℝ) * (u - T₀) ^ 2)
          ((1 / 2 : ℝ) * (2 * (s - T₀) ^ (2 - 1) * 1)) s := (hs1.pow 2).const_mul (1 / 2 : ℝ)
      convert ((wave_phase_ode traj s).1.sub hs2).add hs3 using 1
      ring
    have hh_anti : AntitoneOn h (Set.Ici T₀) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ici T₀)
      · exact (continuous_iff_continuousAt.mpr fun s => (hh_deriv s).continuousAt).continuousOn
      · exact fun s _ => (hh_deriv s).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hh_deriv s).deriv]
        have hs' : T₀ ≤ s := le_of_lt (by simpa [interior_Ici] using hs)
        linarith [hvel_le s hs']
    have hle := hh_anti (le_rfl : T₀ ∈ Set.Ici T₀) ht ht
    simp only [h, sub_self, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, add_zero] at hle
    linarith
  -- Step 4: Evaluate at t = T₀ + s for sufficiently large s to contradict |ξ(t)| ≤ M.
  set s := 2 * |v₀| + 2 * |ξ₀| + 2 * M + 4
  have hs_pos : 1 ≤ s := by linarith [abs_nonneg v₀, abs_nonneg ξ₀]
  have ht_ge : T₀ ≤ T₀ + s := by linarith
  have ht0 : 0 ≤ T₀ + s := by linarith
  have hquad := hpos_le (T₀ + s) ht_ge
  have hsub : (T₀ + s) - T₀ = s := by ring
  rw [hsub] at hquad
  have hbd := (abs_le.mp (hM (T₀ + s) ht0)).1
  have hv0_le : v₀ ≤ |v₀| := le_abs_self v₀
  have hξ0_le : ξ₀ ≤ |ξ₀| := le_abs_self ξ₀
  have hvs : v₀ * s ≤ |v₀| * s := mul_le_mul_of_nonneg_right hv0_le (by linarith)
  have hdom : |v₀| * s - (1 / 2 : ℝ) * s ^ 2 ≤ -(|ξ₀| + M + 2) := by
    have hfac : |v₀| * s - (1 / 2 : ℝ) * s ^ 2 = -s * (|ξ₀| + M + 2) := by
      simp only [s]; ring
    rw [hfac]
    nlinarith [abs_nonneg ξ₀]
  linarith

/-- **Detrapping time, transverse kinetic energy gain, and weak-field multi-bounce criterion**
(Sagdeev & Shapiro 1973):
1. `t_detrap = c E₀ / (Ω B₀ v_φ) = v_{E×B} / (Ω v_φ)`.
2. At `t = t_detrap`, the linearly accelerated transverse speed reaches
   `Ω v_φ t_detrap = c E₀ / B₀`.
3. The transverse kinetic energy gained up to detrapping is
   `ΔE_y = ½ m (Ω v_φ t_detrap)² = ½ m (c E₀ / B₀)² = m ω_B⁴ / (2 k² Ω²)` (scaling as `B₀⁻²`).
4. The dimensionless bounce-to-detrapping parameter satisfies
   `ω_B t_detrap = ω_B³ / (Ω² ω) = (ω_B / Ω)² (ω_B / ω)`, and exceeds `1` (many bounce
   oscillations before detrapping) iff `Ω / ω_B < (ω_B / ω)^(1/2)`. -/
theorem detrap_time_and_energy_gain (p : WaveParams) :
    p.detrapTime = p.exbVel / (p.cyclotronFreq * p.phaseVel) ∧
    p.cyclotronFreq * p.phaseVel * p.detrapTime = p.exbVel ∧
    (1 / 2 : ℝ) * p.m * (p.cyclotronFreq * p.phaseVel * p.detrapTime) ^ 2 =
      (1 / 2 : ℝ) * p.m * p.exbVel ^ 2 ∧
    (1 / 2 : ℝ) * p.m * p.exbVel ^ 2 =
      p.m * p.bounceFreqSq ^ 2 / (2 * p.k ^ 2 * p.cyclotronFreq ^ 2) ∧
    p.bounceFreq * p.detrapTime = (p.bounceFreq / p.cyclotronFreq) ^ 2 * (p.bounceFreq / p.ω) ∧
    (1 < p.bounceFreq * p.detrapTime ↔
      p.cyclotronFreq / p.bounceFreq < Real.sqrt (p.bounceFreq / p.ω)) := by
  have hΩ : 0 < p.cyclotronFreq := p.cyclotronFreq_pos
  have hΩne : p.cyclotronFreq ≠ 0 := hΩ.ne'
  have hvφ : 0 < p.phaseVel := p.phaseVel_pos
  have hvφne : p.phaseVel ≠ 0 := hvφ.ne'
  have hk : 0 < p.k := p.hk
  have hkne : p.k ≠ 0 := hk.ne'
  have hω : 0 < p.ω := p.hω
  have hωne : p.ω ≠ 0 := hω.ne'
  have hωB : 0 < p.bounceFreq := p.bounceFreq_pos
  have hωBne : p.bounceFreq ≠ 0 := hωB.ne'
  have hdetrap : p.detrapTime = p.exbVel / (p.cyclotronFreq * p.phaseVel) := by
    unfold WaveParams.detrapTime WaveParams.phaseVel
    rw [(exb_vel_identities p).2]
    field_simp
  have hspeed : p.cyclotronFreq * p.phaseVel * p.detrapTime = p.exbVel := by
    rw [hdetrap]; field_simp
  have hE1 : (1 / 2 : ℝ) * p.m * (p.cyclotronFreq * p.phaseVel * p.detrapTime) ^ 2 =
      (1 / 2 : ℝ) * p.m * p.exbVel ^ 2 := by rw [hspeed]
  have hE2 : (1 / 2 : ℝ) * p.m * p.exbVel ^ 2 =
      p.m * p.bounceFreqSq ^ 2 / (2 * p.k ^ 2 * p.cyclotronFreq ^ 2) := by
    rw [(exb_vel_identities p).2]; ring
  have hNb : p.bounceFreq * p.detrapTime =
      (p.bounceFreq / p.cyclotronFreq) ^ 2 * (p.bounceFreq / p.ω) := by
    unfold WaveParams.detrapTime
    rw [← p.bounceFreq_sq]
    field_simp
  refine ⟨hdetrap, hspeed, hE1, hE2, hNb, ?_⟩
  rw [hNb]
  have hratio_pos : 0 < p.cyclotronFreq / p.bounceFreq := div_pos hΩ hωB
  have hsqrt_pos : 0 < Real.sqrt (p.bounceFreq / p.ω) := Real.sqrt_pos.mpr (div_pos hωB hω)
  constructor
  · intro hgt
    have hsq : (p.cyclotronFreq / p.bounceFreq) ^ 2 < p.bounceFreq / p.ω := by
      have hpos : 0 < (p.cyclotronFreq / p.bounceFreq) ^ 2 := sq_pos_of_pos hratio_pos
      have hmul := mul_lt_mul_of_pos_left hgt hpos
      have hsimp : (p.cyclotronFreq / p.bounceFreq) ^ 2 *
          ((p.bounceFreq / p.cyclotronFreq) ^ 2 * (p.bounceFreq / p.ω)) = p.bounceFreq / p.ω := by
        field_simp
      linarith
    have h := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    rwa [Real.sqrt_sq hratio_pos.le] at h
  · intro hlt
    have hsq : (p.cyclotronFreq / p.bounceFreq) ^ 2 < p.bounceFreq / p.ω := by
      have h := mul_self_lt_mul_self hratio_pos.le hlt
      rw [Real.mul_self_sqrt (div_pos hωB hω).le] at h
      simpa [sq] using h
    have hpos : 0 < (p.bounceFreq / p.cyclotronFreq) ^ 2 := sq_pos_of_pos (div_pos hωB hΩ)
    have hmul := mul_lt_mul_of_pos_left hsq hpos
    have hsimp : (p.bounceFreq / p.cyclotronFreq) ^ 2 *
        (p.cyclotronFreq / p.bounceFreq) ^ 2 = 1 := by
      field_simp
    linarith

/-! ## Section 3: Static Effective Potential & Strong-Field Suppression of Trapping (`Ω ≥ ω_B`) -/

/-- Autonomous static effective potential `U_eff(ξ) = ½ Ω² ξ² + ω_B² cos ξ` whose negative
gradient `-U_eff'(ξ) = ω_B² sin ξ - Ω² ξ` is the autonomous restoring force in `wave_phase_ode`. -/
noncomputable def effectivePotential (Ω ωBsq ξ : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Ω ^ 2 * ξ ^ 2 + ωBsq * Real.cos ξ

/-- First derivative `U_eff'(ξ) = Ω² ξ - ω_B² sin ξ` of the static effective potential. -/
noncomputable def effectivePotentialDeriv (Ω ωBsq ξ : ℝ) : ℝ :=
  Ω ^ 2 * ξ - ωBsq * Real.sin ξ

/-- **First derivative of the static effective potential**:
`d/dξ (½ Ω² ξ² + ω_B² cos ξ) = Ω² ξ - ω_B² sin ξ`. -/
theorem effectivePotential_hasDerivAt (Ω ωBsq ξ : ℝ) :
    HasDerivAt (effectivePotential Ω ωBsq) (effectivePotentialDeriv Ω ωBsq ξ) ξ := by
  unfold effectivePotential effectivePotentialDeriv
  have h1 : HasDerivAt (fun x : ℝ => (1 / 2 : ℝ) * Ω ^ 2 * x ^ 2)
      ((1 / 2 : ℝ) * Ω ^ 2 * (2 * ξ ^ (2 - 1) * 1)) ξ :=
    ((hasDerivAt_id' ξ).pow 2).const_mul ((1 / 2 : ℝ) * Ω ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => ωBsq * Real.cos x) (ωBsq * -Real.sin ξ) ξ :=
    (Real.hasDerivAt_cos ξ).const_mul ωBsq
  convert h1.add h2 using 1
  ring

/-- **Second derivative of the static effective potential**:
`U_eff''(ξ) = Ω² - ω_B² cos ξ`. -/
theorem effectivePotential_secondDeriv (Ω ωBsq ξ : ℝ) :
    HasDerivAt (effectivePotentialDeriv Ω ωBsq) (Ω ^ 2 - ωBsq * Real.cos ξ) ξ := by
  unfold effectivePotentialDeriv
  have h1 : HasDerivAt (fun x : ℝ => Ω ^ 2 * x) (Ω ^ 2 * 1) ξ :=
    (hasDerivAt_id' ξ).const_mul (Ω ^ 2)
  have h2 : HasDerivAt (fun x : ℝ => ωBsq * Real.sin x) (ωBsq * Real.cos ξ) ξ :=
    (Real.hasDerivAt_sin ξ).const_mul ωBsq
  convert h1.sub h2 using 1
  ring

/-- Helper: `sin b - sin a < b - a` whenever `a < b`. -/
private theorem sin_sub_sin_lt {a b : ℝ} (hab : a < b) :
    Real.sin b - Real.sin a < b - a := by
  have hu : 0 < (b - a) / 2 := by linarith
  have hsin_lt : |Real.sin ((b - a) / 2)| < (b - a) / 2 := by
    by_cases hle : (b - a) / 2 ≤ 1
    · have hpos : 0 < Real.sin ((b - a) / 2) :=
        Real.sin_pos_of_pos_of_lt_pi hu
          (lt_of_le_of_lt hle (lt_of_lt_of_le one_lt_two Real.two_le_pi))
      rw [abs_of_pos hpos]
      exact Real.sin_lt hu
    · push Not at hle
      exact lt_of_le_of_lt (Real.abs_sin_le_one _) hle
  have htrig : Real.sin b - Real.sin a =
      2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2) := Real.sin_sub_sin b a
  rw [htrig]
  calc 2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2)
      ≤ |2 * Real.sin ((b - a) / 2) * Real.cos ((b + a) / 2)| := le_abs_self _
    _ = 2 * |Real.sin ((b - a) / 2)| * |Real.cos ((b + a) / 2)| := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    _ ≤ 2 * |Real.sin ((b - a) / 2)| * 1 :=
        mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity)
    _ = 2 * |Real.sin ((b - a) / 2)| := mul_one _
    _ < 2 * ((b - a) / 2) := by linarith
    _ = b - a := by ring

/-- **Strict convexity of the static effective potential for `Ω > ω_B`**:
when `ω_B² < Ω²`, `U_eff''(ξ) = Ω² - ω_B² cos ξ > 0` everywhere on `ℝ` and `U_eff` is strictly
convex on `ℝ`. -/
theorem effectivePotential_strictConvex_of_gt {Ω ωBsq : ℝ}
    (hωB : 0 < ωBsq) (hgt : ωBsq < Ω ^ 2) :
    (∀ ξ : ℝ, 0 < Ω ^ 2 - ωBsq * Real.cos ξ) ∧
    StrictConvexOn ℝ Set.univ (effectivePotential Ω ωBsq) := by
  have hpos : ∀ ξ : ℝ, 0 < Ω ^ 2 - ωBsq * Real.cos ξ := by
    intro ξ
    have hcos : ωBsq * Real.cos ξ ≤ ωBsq := by
      calc ωBsq * Real.cos ξ ≤ ωBsq * 1 := mul_le_mul_of_nonneg_left (Real.cos_le_one ξ) hωB.le
        _ = ωBsq := mul_one _
    linarith
  refine ⟨hpos, ?_⟩
  have hmono : StrictMono (effectivePotentialDeriv Ω ωBsq) := by
    apply strictMono_of_deriv_pos
    intro ξ
    rw [(effectivePotential_secondDeriv Ω ωBsq ξ).deriv]
    exact hpos ξ
  have hmono_deriv : StrictMonoOn (deriv (effectivePotential Ω ωBsq)) (interior Set.univ) := by
    intro a _ b _ hab
    rw [(effectivePotential_hasDerivAt Ω ωBsq a).deriv,
        (effectivePotential_hasDerivAt Ω ωBsq b).deriv]
    exact hmono hab
  exact hmono_deriv.strictConvexOn_of_deriv convex_univ
    (continuous_iff_continuousAt.mpr fun ξ =>
      (effectivePotential_hasDerivAt Ω ωBsq ξ).continuousAt).continuousOn

/-- **Strong-magnetic-field suppression of wave trapping (`Ω ≥ ω_B`)**:
whenever `0 < ω_B² ≤ Ω²`, the derivative `U_eff'(ξ) = Ω² ξ - ω_B² sin ξ` is strictly increasing
on `ℝ`, so `ξ = 0` is the **unique** critical point (no secondary potential wells exist) and the
strict global minimizer of `U_eff`. -/
theorem strong_field_unique_critical_point {Ω ωBsq : ℝ}
    (hωB : 0 < ωBsq) (hle : ωBsq ≤ Ω ^ 2) :
    StrictMono (effectivePotentialDeriv Ω ωBsq) ∧
    (∀ ξ : ℝ, effectivePotentialDeriv Ω ωBsq ξ = 0 ↔ ξ = 0) ∧
    (∀ ξ : ℝ, ξ ≠ 0 → effectivePotential Ω ωBsq 0 < effectivePotential Ω ωBsq ξ) := by
  have hmono : StrictMono (effectivePotentialDeriv Ω ωBsq) := by
    intro a b hab
    unfold effectivePotentialDeriv
    have hsin := sin_sub_sin_lt hab
    have h1 : ωBsq * (Real.sin b - Real.sin a) < ωBsq * (b - a) :=
      mul_lt_mul_of_pos_left hsin hωB
    have h2 : ωBsq * (b - a) ≤ Ω ^ 2 * (b - a) :=
      mul_le_mul_of_nonneg_right hle (by linarith)
    linarith
  have hzero : effectivePotentialDeriv Ω ωBsq 0 = 0 := by
    simp [effectivePotentialDeriv]
  have hcrit : ∀ ξ : ℝ, effectivePotentialDeriv Ω ωBsq ξ = 0 ↔ ξ = 0 := by
    intro ξ
    constructor
    · intro h
      exact hmono.injective (h.trans hzero.symm)
    · rintro rfl; exact hzero
  have hmin : ∀ ξ : ℝ, ξ ≠ 0 → effectivePotential Ω ωBsq 0 < effectivePotential Ω ωBsq ξ := by
    intro ξ hξ
    rcases lt_or_gt_of_ne hξ with hneg | hpos
    · have hanti : StrictAntiOn (effectivePotential Ω ωBsq) (Set.Iic 0) := by
        apply strictAntiOn_of_deriv_neg (convex_Iic 0)
        · exact (continuous_iff_continuousAt.mpr fun s =>
            (effectivePotential_hasDerivAt Ω ωBsq s).continuousAt).continuousOn
        · intro s hs
          rw [(effectivePotential_hasDerivAt Ω ωBsq s).deriv]
          have hs' : s < 0 := by simpa [interior_Iic] using hs
          rw [← hzero]
          exact hmono hs'
      exact hanti (le_of_lt hneg) (le_rfl : (0 : ℝ) ∈ Set.Iic 0) hneg
    · have hinc : StrictMonoOn (effectivePotential Ω ωBsq) (Set.Ici 0) := by
        apply strictMonoOn_of_deriv_pos (convex_Ici 0)
        · exact (continuous_iff_continuousAt.mpr fun s =>
            (effectivePotential_hasDerivAt Ω ωBsq s).continuousAt).continuousOn
        · intro s hs
          rw [(effectivePotential_hasDerivAt Ω ωBsq s).deriv]
          have hs' : 0 < s := by simpa [interior_Ici] using hs
          rw [← hzero]
          exact hmono hs'
      exact hinc (le_rfl : (0 : ℝ) ∈ Set.Ici 0) (le_of_lt hpos) hpos
  exact ⟨hmono, hcrit, hmin⟩

/-- Helper: `x * cos x < sin x` for all `x ∈ (0, π)`. -/
private theorem mul_cos_lt_sin_on_Ioo {x : ℝ} (hx0 : 0 < x) (hxpi : x < Real.pi) :
    x * Real.cos x < Real.sin x := by
  let f : ℝ → ℝ := fun t => Real.sin t - t * Real.cos t
  have hf_deriv : ∀ t, HasDerivAt f (t * Real.sin t) t := by
    intro t
    have h1 : HasDerivAt (fun u : ℝ => Real.sin u) (Real.cos t) t := Real.hasDerivAt_sin t
    have h2 : HasDerivAt (fun u : ℝ => u * Real.cos u) (1 * Real.cos t + t * -Real.sin t) t :=
      (hasDerivAt_id' t).mul (Real.hasDerivAt_cos t)
    convert h1.sub h2 using 1
    ring
  have hf_mono : StrictMonoOn f (Set.Icc 0 Real.pi) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi)
    · exact (continuous_iff_continuousAt.mpr fun t => (hf_deriv t).continuousAt).continuousOn
    · intro t ht
      rw [(hf_deriv t).deriv]
      rw [interior_Icc] at ht
      exact mul_pos ht.1 (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2)
  have hlt := hf_mono (Set.left_mem_Icc.mpr Real.pi_pos.le) ⟨hx0.le, hxpi.le⟩ hx0
  simp only [f, Real.sin_zero, zero_mul, sub_zero] at hlt
  linarith

/-- **Existence and uniqueness of weak-field trapping wells (`0 < Ω < ω_B`)**:
when `0 < Ω² < ω_B²`, the origin `ξ = 0` is an unstable local maximum (`U_eff''(0) < 0`), and
there exists a unique `ξ_* ∈ (0, π)` yielding a symmetric pair of stable trapping wells `±ξ_*`
where:
1. `U_eff'(ξ_*) = 0` and `U_eff'(-ξ_*) = 0` (i.e. `sin ξ_* = (Ω² / ω_B²) ξ_*`),
2. `U_eff''(±ξ_*) = Ω² - ω_B² cos ξ_* > 0` (strictly positive curvature), and
3. `U_eff(±ξ_*) < U_eff(0)` (strictly deeper than the central potential barrier). -/
theorem weak_field_trapping_wells_exist {Ω ωBsq : ℝ}
    (hΩ : 0 < Ω) (hlt : Ω ^ 2 < ωBsq) :
    (Ω ^ 2 - ωBsq * Real.cos 0 < 0) ∧
    ∃! ξs : ℝ, ξs ∈ Set.Ioo 0 Real.pi ∧
      effectivePotentialDeriv Ω ωBsq ξs = 0 ∧
      effectivePotentialDeriv Ω ωBsq (-ξs) = 0 ∧
      0 < Ω ^ 2 - ωBsq * Real.cos ξs ∧
      effectivePotential Ω ωBsq ξs < effectivePotential Ω ωBsq 0 ∧
      effectivePotential Ω ωBsq (-ξs) = effectivePotential Ω ωBsq ξs := by
  have hΩ2 : 0 < Ω ^ 2 := sq_pos_of_pos hΩ
  have hωB : 0 < ωBsq := lt_trans hΩ2 hlt
  have hcurv0 : Ω ^ 2 - ωBsq * Real.cos 0 < 0 := by simp; linarith
  refine ⟨hcurv0, ?_⟩
  -- Auxiliary function q(ξ) = sin ξ / ξ is strictly decreasing on (0, π].
  have hq_anti : StrictAntiOn (fun ξ => Real.sin ξ / ξ) (Set.Ioc 0 Real.pi) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioc 0 Real.pi)
    · intro ξ hξ
      exact (Real.continuous_sin.continuousAt.div continuousAt_id
        (ne_of_gt hξ.1)).continuousWithinAt
    · intro ξ hξ
      rw [interior_Ioc] at hξ
      have hd : HasDerivAt (fun t => Real.sin t / t)
          ((Real.cos ξ * ξ - Real.sin ξ * 1) / ξ ^ 2) ξ :=
        (Real.hasDerivAt_sin ξ).div (hasDerivAt_id ξ) hξ.1.ne'
      rw [hd.deriv]
      apply div_neg_of_neg_of_pos _ (sq_pos_of_pos hξ.1)
      linarith [mul_cos_lt_sin_on_Ioo hξ.1 hξ.2]
  -- Existence of ξs ∈ (0, π) with U_eff'(ξs) = 0 via IVT.
  have hderiv0 : HasDerivAt (effectivePotentialDeriv Ω ωBsq) (Ω ^ 2 - ωBsq) 0 := by
    simpa [Real.cos_zero] using effectivePotential_secondDeriv Ω ωBsq 0
  have hneg_near : ∃ δ ∈ Set.Ioo 0 Real.pi, effectivePotentialDeriv Ω ωBsq δ < 0 := by
    have hslope := hderiv0.tendsto_slope_zero_right
    have hlt0 : Ω ^ 2 - ωBsq < 0 := by linarith
    have hev := hslope.eventually (gt_mem_nhds hlt0)
    have hpi : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 Real.pi :=
      Ioo_mem_nhdsGT Real.pi_pos
    obtain ⟨δ, hδ_lt, hδ_mem⟩ := (hev.and hpi).exists
    have hzero : effectivePotentialDeriv Ω ωBsq 0 = 0 := by simp [effectivePotentialDeriv]
    simp only [zero_add, smul_eq_mul, hzero, sub_zero] at hδ_lt
    have hδ_neg : effectivePotentialDeriv Ω ωBsq δ < 0 := by
      have hpos : 0 < δ⁻¹ := inv_pos.mpr hδ_mem.1
      nlinarith
    exact ⟨δ, hδ_mem, hδ_neg⟩
  obtain ⟨δ, hδ_mem, hδ_neg⟩ := hneg_near
  have hpi_pos : 0 < effectivePotentialDeriv Ω ωBsq Real.pi := by
    unfold effectivePotentialDeriv
    rw [Real.sin_pi, mul_zero, sub_zero]
    exact mul_pos hΩ2 Real.pi_pos
  have hcont : ContinuousOn (effectivePotentialDeriv Ω ωBsq) (Set.Icc δ Real.pi) :=
    (continuous_iff_continuousAt.mpr fun s =>
      (effectivePotential_secondDeriv Ω ωBsq s).continuousAt).continuousOn
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (effectivePotentialDeriv Ω ωBsq δ)
      (effectivePotentialDeriv Ω ωBsq Real.pi) := ⟨hδ_neg, hpi_pos⟩
  obtain ⟨ξs, hξs_Ioo, hξs_zero⟩ := intermediate_value_Ioo hδ_mem.2.le hcont hzero_mem
  have hξs_mem : ξs ∈ Set.Ioo 0 Real.pi := ⟨lt_trans hδ_mem.1 hξs_Ioo.1, hξs_Ioo.2⟩
  -- Uniqueness of zero of U_eff' in (0, π).
  have huniq : ∀ x ∈ Set.Ioo 0 Real.pi, effectivePotentialDeriv Ω ωBsq x = 0 → x = ξs := by
    intro x hx hxz
    have hratio : Real.sin x / x = Real.sin ξs / ξs := by
      unfold effectivePotentialDeriv at hxz hξs_zero
      have h1 : Real.sin x / x = Ω ^ 2 / ωBsq := by
        have hxne : x ≠ 0 := hx.1.ne'
        have hωBne : ωBsq ≠ 0 := hωB.ne'
        field_simp; linarith
      have h2 : Real.sin ξs / ξs = Ω ^ 2 / ωBsq := by
        have hξne : ξs ≠ 0 := hξs_mem.1.ne'
        have hωBne : ωBsq ≠ 0 := hωB.ne'
        field_simp; linarith
      rw [h1, h2]
    exact hq_anti.injOn ⟨hx.1, hx.2.le⟩ ⟨hξs_mem.1, hξs_mem.2.le⟩ hratio
  -- Sign of U_eff' on (0, ξs): strictly negative, hence U_eff(ξs) < U_eff(0).
  have hderiv_neg_on : ∀ t ∈ Set.Ioo 0 ξs, effectivePotentialDeriv Ω ωBsq t < 0 := by
    intro t ht
    have ht_mem : t ∈ Set.Ioc 0 Real.pi := ⟨ht.1, (lt_trans ht.2 hξs_mem.2).le⟩
    have hξs_Ioc : ξs ∈ Set.Ioc 0 Real.pi := ⟨hξs_mem.1, hξs_mem.2.le⟩
    have hgt := hq_anti ht_mem hξs_Ioc ht.2
    dsimp only at hgt
    have hξs_ratio : Real.sin ξs / ξs = Ω ^ 2 / ωBsq := by
      unfold effectivePotentialDeriv at hξs_zero
      have hξne : ξs ≠ 0 := hξs_mem.1.ne'
      have hωBne : ωBsq ≠ 0 := hωB.ne'
      field_simp; linarith
    rw [hξs_ratio] at hgt
    unfold effectivePotentialDeriv
    have hmul : Ω ^ 2 / ωBsq * t < Real.sin t := by
      rwa [lt_div_iff₀ ht.1] at hgt
    have hmul2 : Ω ^ 2 * t < ωBsq * Real.sin t := by
      have h := mul_lt_mul_of_pos_left hmul hωB
      have hωBne : ωBsq ≠ 0 := hωB.ne'
      have hsimp : ωBsq * (Ω ^ 2 / ωBsq * t) = Ω ^ 2 * t := by field_simp
      linarith
    linarith
  have hdeeper : effectivePotential Ω ωBsq ξs < effectivePotential Ω ωBsq 0 := by
    have hanti : StrictAntiOn (effectivePotential Ω ωBsq) (Set.Icc 0 ξs) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc 0 ξs)
      · exact (continuous_iff_continuousAt.mpr fun s =>
          (effectivePotential_hasDerivAt Ω ωBsq s).continuousAt).continuousOn
      · intro s hs
        rw [(effectivePotential_hasDerivAt Ω ωBsq s).deriv]
        rw [interior_Icc] at hs
        exact hderiv_neg_on s hs
    exact hanti (Set.left_mem_Icc.mpr hξs_mem.1.le) (Set.right_mem_Icc.mpr hξs_mem.1.le) hξs_mem.1
  -- Strictly positive curvature at ξs: Ω² - ω_B² cos ξs > 0.
  have hcurv_pos : 0 < Ω ^ 2 - ωBsq * Real.cos ξs := by
    have hsin_gt := mul_cos_lt_sin_on_Ioo hξs_mem.1 hξs_mem.2
    unfold effectivePotentialDeriv at hξs_zero
    have hmul : ωBsq * (ξs * Real.cos ξs) < ωBsq * Real.sin ξs :=
      mul_lt_mul_of_pos_left hsin_gt hωB
    have heq : ωBsq * Real.sin ξs = Ω ^ 2 * ξs := by linarith
    rw [heq] at hmul
    nlinarith [hξs_mem.1]
  have hodd : effectivePotentialDeriv Ω ωBsq (-ξs) = 0 := by
    unfold effectivePotentialDeriv at hξs_zero ⊢
    rw [Real.sin_neg]; linarith
  have heven : effectivePotential Ω ωBsq (-ξs) = effectivePotential Ω ωBsq ξs := by
    unfold effectivePotential
    rw [Real.cos_neg]; ring
  exact ⟨ξs, ⟨hξs_mem, hξs_zero, hodd, hcurv_pos, hdeeper, heven⟩,
    fun x hx => huniq x hx.1 hx.2.1⟩

/-! ## Section 4: Relativistic Surfatron Acceleration & Exact Threshold `E₀ > γ_φ B₀` -/

/-- Parameters for a relativistic charged particle interacting with a subluminal (`v_φ < c`)
longitudinal electrostatic wave `E = E₀ sin(k x - ω t) x̂` and transverse magnetic field
`B = B₀ ẑ`. -/
structure RelWaveParams extends WaveParams where
  hsub : ω / k < c

namespace RelWaveParams

/-- Dimensionless phase velocity `β_φ = v_φ / c ∈ (0, 1)`. -/
noncomputable def betaPhi (r : RelWaveParams) : ℝ := r.phaseVel / r.c

/-- Wave-frame Lorentz factor `γ_φ = (1 - β_φ²)^(-1/2) > 1`. -/
noncomputable def gammaPhi (r : RelWaveParams) : ℝ :=
  (Real.sqrt (1 - r.betaPhi ^ 2))⁻¹

theorem betaPhi_pos (r : RelWaveParams) : 0 < r.betaPhi :=
  div_pos r.phaseVel_pos r.hc

theorem betaPhi_lt_one (r : RelWaveParams) : r.betaPhi < 1 :=
  (div_lt_one r.hc).mpr r.hsub

theorem one_sub_betaPhi_sq_pos (r : RelWaveParams) : 0 < 1 - r.betaPhi ^ 2 := by
  have h1 : r.betaPhi ^ 2 < 1 := by
    have hlt := r.betaPhi_lt_one
    have hpos := r.betaPhi_pos
    nlinarith
  linarith

theorem gammaPhi_pos (r : RelWaveParams) : 0 < r.gammaPhi :=
  inv_pos.mpr (Real.sqrt_pos.mpr r.one_sub_betaPhi_sq_pos)

theorem gammaPhi_gt_one (r : RelWaveParams) : 1 < r.gammaPhi := by
  unfold gammaPhi
  rw [one_lt_inv₀ (Real.sqrt_pos.mpr r.one_sub_betaPhi_sq_pos)]
  have hlt : 1 - r.betaPhi ^ 2 < 1 := by linarith [sq_pos_of_pos r.betaPhi_pos]
  calc Real.sqrt (1 - r.betaPhi ^ 2) < Real.sqrt 1 :=
        Real.sqrt_lt_sqrt r.one_sub_betaPhi_sq_pos.le hlt
    _ = 1 := Real.sqrt_one

theorem gammaPhi_sq_mul_one_sub (r : RelWaveParams) :
    r.gammaPhi ^ 2 * (1 - r.betaPhi ^ 2) = 1 := by
  unfold gammaPhi
  rw [inv_pow, Real.sq_sqrt r.one_sub_betaPhi_sq_pos.le]
  exact inv_mul_cancel₀ r.one_sub_betaPhi_sq_pos.ne'

theorem one_add_gammaPhi_sq_betaPhi_sq (r : RelWaveParams) :
    1 + r.gammaPhi ^ 2 * r.betaPhi ^ 2 = r.gammaPhi ^ 2 := by
  linarith [r.gammaPhi_sq_mul_one_sub]

end RelWaveParams

/-- Transverse momentum `p_y(t) = p_{y0} - q (v_φ / c) B₀ t` of a relativistic particle locked
at longitudinal velocity `v_x ≡ v_φ`. -/
noncomputable def surfPy (r : RelWaveParams) (py0 t : ℝ) : ℝ :=
  py0 - r.q * r.betaPhi * r.B₀ * t

/-- Relativistic Lorentz factor `γ(t) = γ_φ √(1 + (p_y(t) / (m c))²)` along the phase-locked
surfatron trajectory `v_x ≡ v_φ`. -/
noncomputable def surfGamma (r : RelWaveParams) (py0 t : ℝ) : ℝ :=
  r.gammaPhi * Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2)

/-- Longitudinal relativistic momentum `p_x(t) = γ(t) m v_φ` along the phase-locked trajectory. -/
noncomputable def surfPx (r : RelWaveParams) (py0 t : ℝ) : ℝ :=
  surfGamma r py0 t * r.m * r.phaseVel

/-- Transverse velocity `v_y(t) = p_y(t) / (γ(t) m)` along the phase-locked trajectory. -/
noncomputable def surfVy (r : RelWaveParams) (py0 t : ℝ) : ℝ :=
  surfPy r py0 t / (surfGamma r py0 t * r.m)

/-- Relativistic total energy `E(t) = γ(t) m c²` along the phase-locked trajectory. -/
noncomputable def surfEnergy (r : RelWaveParams) (py0 t : ℝ) : ℝ :=
  surfGamma r py0 t * r.m * r.c ^ 2

theorem surfGamma_ge_gammaPhi (r : RelWaveParams) (py0 t : ℝ) :
    r.gammaPhi ≤ surfGamma r py0 t := by
  unfold surfGamma
  have h1 : (1 : ℝ) ≤ Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) :=
        Real.sqrt_le_sqrt (by linarith [sq_nonneg (surfPy r py0 t / (r.m * r.c))])
  calc r.gammaPhi = r.gammaPhi * 1 := (mul_one _).symm
    _ ≤ r.gammaPhi * Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) :=
      mul_le_mul_of_nonneg_left h1 r.gammaPhi_pos.le

theorem surfGamma_pos (r : RelWaveParams) (py0 t : ℝ) : 0 < surfGamma r py0 t :=
  lt_of_lt_of_le r.gammaPhi_pos (surfGamma_ge_gammaPhi r py0 t)

/-- **Exact relativistic dispersion relation** along the phase-locked surfatron trajectory:
`γ(t)² = 1 + (p_x(t)² + p_y(t)²) / (m c)²` and `v_x(t) = p_x(t) / (γ(t) m) = v_φ`. -/
theorem surfGamma_dispersion (r : RelWaveParams) (py0 t : ℝ) :
    surfGamma r py0 t ^ 2 =
      1 + (surfPx r py0 t ^ 2 + surfPy r py0 t ^ 2) / (r.m * r.c) ^ 2 ∧
    surfPx r py0 t / (surfGamma r py0 t * r.m) = r.phaseVel := by
  have hm : r.m ≠ 0 := r.hm.ne'
  have hc : r.c ≠ 0 := r.hc.ne'
  have hγ : surfGamma r py0 t ≠ 0 := (surfGamma_pos r py0 t).ne'
  constructor
  · have hsq : surfGamma r py0 t ^ 2 =
        r.gammaPhi ^ 2 * (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) := by
      unfold surfGamma
      rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hmul : surfGamma r py0 t ^ 2 * (1 - r.betaPhi ^ 2) =
        1 + (surfPy r py0 t / (r.m * r.c)) ^ 2 := by
      rw [hsq, mul_comm (r.gammaPhi ^ 2), mul_assoc, r.gammaPhi_sq_mul_one_sub, mul_one]
    have hpx_term : surfPx r py0 t ^ 2 / (r.m * r.c) ^ 2 =
        surfGamma r py0 t ^ 2 * r.betaPhi ^ 2 := by
      unfold surfPx RelWaveParams.betaPhi
      field_simp
    have hsplit : (surfPx r py0 t ^ 2 + surfPy r py0 t ^ 2) / (r.m * r.c) ^ 2 =
        surfPx r py0 t ^ 2 / (r.m * r.c) ^ 2 + (surfPy r py0 t / (r.m * r.c)) ^ 2 := by
      rw [add_div, div_pow]
    rw [hsplit, hpx_term]
    linarith
  · unfold surfPx
    field_simp

/-- **Exact relativistic `y`-Lorentz equation** along the phase-locked trajectory:
`dp_y/dt = -q (v_φ / c) B₀`. -/
theorem surfPy_hasDerivAt (r : RelWaveParams) (py0 t : ℝ) :
    HasDerivAt (surfPy r py0) (-r.q * (r.phaseVel / r.c) * r.B₀) t := by
  unfold surfPy RelWaveParams.betaPhi
  have h : HasDerivAt (fun s => py0 - r.q * (r.phaseVel / r.c) * r.B₀ * s)
      (0 - r.q * (r.phaseVel / r.c) * r.B₀ * 1) t :=
    (hasDerivAt_const t py0).sub ((hasDerivAt_id' t).const_mul (r.q * (r.phaseVel / r.c) * r.B₀))
  convert h using 1
  ring

/-- **Time derivative of the Lorentz factor** along the phase-locked trajectory:
`dγ/dt = -γ_φ² q β_φ B₀ v_y / (m c²)`. -/
theorem surfGamma_hasDerivAt (r : RelWaveParams) (py0 t : ℝ) :
    HasDerivAt (surfGamma r py0)
      (-r.gammaPhi ^ 2 * r.q * r.betaPhi * r.B₀ * surfVy r py0 t / (r.m * r.c ^ 2)) t := by
  unfold surfGamma
  set u : ℝ → ℝ := fun s => surfPy r py0 s / (r.m * r.c)
  have hu : HasDerivAt u (-r.q * r.betaPhi * r.B₀ / (r.m * r.c)) t := by
    have hpy := surfPy_hasDerivAt r py0 t
    have h := hpy.div_const (r.m * r.c)
    convert h using 1
    unfold RelWaveParams.betaPhi
    ring
  have hrad : HasDerivAt (fun s => 1 + u s ^ 2)
      (2 * u t * (-r.q * r.betaPhi * r.B₀ / (r.m * r.c))) t := by
    have h := (hasDerivAt_const t (1 : ℝ)).add (hu.pow 2)
    convert h using 1
    ring
  have hrad_ne : 1 + u t ^ 2 ≠ 0 := by positivity
  have hsqrt := (hrad.sqrt hrad_ne).const_mul r.gammaPhi
  convert hsqrt using 1
  unfold surfVy surfGamma
  have hm : r.m ≠ 0 := r.hm.ne'
  have hc : r.c ≠ 0 := r.hc.ne'
  have hγφ : r.gammaPhi ≠ 0 := r.gammaPhi_pos.ne'
  have hsq_ne : Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  simp only [u]
  field_simp

/-- **Exact relativistic surfatron force identity**:
along the phase-locked trajectory `v_x ≡ v_φ`, the longitudinal momentum rate satisfies
`dp_x/dt = F_req(t) + q (v_y(t) / c) B₀` with exact required wave electric force
`F_req(t) = -γ_φ² q (v_y(t) / c) B₀`. -/
theorem surfPx_lorentz_residual (r : RelWaveParams) (py0 t : ℝ) :
    HasDerivAt (surfPx r py0)
      (-r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀ +
        r.q * (surfVy r py0 t / r.c) * r.B₀) t := by
  unfold surfPx
  have h := ((surfGamma_hasDerivAt r py0 t).mul_const r.m).mul_const r.phaseVel
  convert h using 1
  have hm : r.m ≠ 0 := r.hm.ne'
  have hc : r.c ≠ 0 := r.hc.ne'
  have hrel : -r.gammaPhi ^ 2 * r.betaPhi ^ 2 = 1 - r.gammaPhi ^ 2 := by
    linarith [r.one_add_gammaPhi_sq_betaPhi_sq]
  have hbeta : r.phaseVel = r.betaPhi * r.c := by
    unfold RelWaveParams.betaPhi; field_simp
  rw [hbeta]
  field_simp
  linear_combination -(r.q * surfVy r py0 t * r.B₀) * hrel

/-- **Relativistic transverse velocity ceiling**: because `v_x = v_φ` consumes part of the light
cone, the transverse velocity satisfies the strict universal bound `|v_y(t)| < c / γ_φ` for all
`t ∈ ℝ`. -/
theorem surfVy_strict_bound (r : RelWaveParams) (py0 t : ℝ) :
    |surfVy r py0 t| < r.c / r.gammaPhi := by
  unfold surfVy surfGamma
  set u := surfPy r py0 t / (r.m * r.c)
  have hu_lt : |u| < Real.sqrt (1 + u ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs u]
    exact Real.sqrt_lt_sqrt (sq_nonneg u) (by linarith)
  have hmc : 0 < r.m * r.c := mul_pos r.hm r.hc
  have hγφ : 0 < r.gammaPhi := r.gammaPhi_pos
  have hsq : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hrew : |surfPy r py0 t / (r.gammaPhi * Real.sqrt (1 + u ^ 2) * r.m)| =
      (r.c / r.gammaPhi) * (|u| / Real.sqrt (1 + u ^ 2)) := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos hγφ, abs_of_pos hsq, abs_of_pos r.hm]
    simp only [u, abs_div, abs_of_pos hmc]
    have hm : r.m ≠ 0 := r.hm.ne'
    have hc : r.c ≠ 0 := r.hc.ne'
    have hγne : r.gammaPhi ≠ 0 := hγφ.ne'
    have hsqne : Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) ≠ 0 := hsq.ne'
    field_simp
  rw [hrew]
  have hfrac : |u| / Real.sqrt (1 + u ^ 2) < 1 := (div_lt_one hsq).mpr hu_lt
  calc (r.c / r.gammaPhi) * (|u| / Real.sqrt (1 + u ^ 2))
      < (r.c / r.gammaPhi) * 1 := mul_lt_mul_of_pos_left hfrac (div_pos r.hc hγφ)
    _ = r.c / r.gammaPhi := mul_one _

/-- **Universal relativistic surfatron force ceiling**: for every `t ∈ ℝ`, the longitudinal wave
force `F_req(t) = -γ_φ² q (v_y(t) / c) B₀` needed to maintain phase-locking obeys
`|F_req(t)| < γ_φ q B₀`. -/
theorem surfatron_required_force_bound (r : RelWaveParams) (py0 t : ℝ) :
    |-r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀| < r.gammaPhi * r.q * r.B₀ := by
  have hvy := surfVy_strict_bound r py0 t
  have hγφ : 0 < r.gammaPhi := r.gammaPhi_pos
  have hq : 0 < r.q := r.hq
  have hc : 0 < r.c := r.hc
  have hB : 0 < r.B₀ := r.hB
  have habs : |-r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀| =
      (r.gammaPhi ^ 2 * r.q * r.B₀ / r.c) * |surfVy r py0 t| := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hγφ),
      abs_of_pos hq, abs_of_pos hc, abs_of_pos hB]
    ring
  rw [habs]
  have hcoef : 0 < r.gammaPhi ^ 2 * r.q * r.B₀ / r.c := by positivity
  calc (r.gammaPhi ^ 2 * r.q * r.B₀ / r.c) * |surfVy r py0 t|
      < (r.gammaPhi ^ 2 * r.q * r.B₀ / r.c) * (r.c / r.gammaPhi) :=
        mul_lt_mul_of_pos_left hvy hcoef
    _ = r.gammaPhi * r.q * r.B₀ := by
        have hcne : r.c ≠ 0 := hc.ne'
        have hγne : r.gammaPhi ≠ 0 := hγφ.ne'
        field_simp

/-- **Relativistic surfatron unlimited-trapping criterion (`E₀ ≥ γ_φ B₀`)**:
whenever `γ_φ B₀ ≤ E₀`, for every `t ∈ ℝ` there exists a trapping phase `ξ ∈ (-π/2, π/2)` such
that the wave electric force `q E₀ sin ξ` exactly balances the relativistic surfatron force
requirement along `v_x ≡ v_φ`. -/
theorem surfatron_unlimited_trapping_sufficient (r : RelWaveParams)
    (hthresh : r.gammaPhi * r.B₀ ≤ r.E₀) (py0 t : ℝ) :
    ∃ ξ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2),
      HasDerivAt (surfPx r py0)
        (r.q * r.E₀ * Real.sin ξ + r.q * (surfVy r py0 t / r.c) * r.B₀) t := by
  set F := -r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀
  have hF : |F| < r.q * r.E₀ := by
    calc |F| < r.gammaPhi * r.q * r.B₀ := surfatron_required_force_bound r py0 t
      _ = r.q * (r.gammaPhi * r.B₀) := by ring
      _ ≤ r.q * r.E₀ := mul_le_mul_of_nonneg_left hthresh r.hq.le
  have hqE : 0 < r.q * r.E₀ := mul_pos r.hq r.hE
  set u := F / (r.q * r.E₀)
  have hu : |u| < 1 := by
    rw [show |u| = |F| / (r.q * r.E₀) by rw [abs_div, abs_of_pos hqE]]
    exact (div_lt_one hqE).mpr hF
  have hu_Ioo : u ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hu
  refine ⟨Real.arcsin u, ⟨?_, ?_⟩, ?_⟩
  · rw [← Real.arcsin_neg_one]
    exact Real.arcsin_lt_arcsin (by norm_num) hu_Ioo.1 hu_Ioo.2.le
  · rw [← Real.arcsin_one]
    exact Real.arcsin_lt_arcsin hu_Ioo.1.le hu_Ioo.2 (by norm_num)
  · rw [Real.sin_arcsin hu_Ioo.1.le hu_Ioo.2.le]
    have hsimp : r.q * r.E₀ * u = F := mul_div_cancel₀ F hqE.ne'
    rw [hsimp]
    exact surfPx_lorentz_residual r py0 t

/-- **Asymptotic convergence of the transverse velocity**:
as `t → +∞`, `v_y(t) → -c / γ_φ`. -/
theorem surfVy_tendsto_neg_limit (r : RelWaveParams) (py0 : ℝ) :
    Tendsto (surfVy r py0) atTop (𝓝 (-(r.c / r.gammaPhi))) := by
  have hmc : 0 < r.m * r.c := mul_pos r.hm r.hc
  have hrate : 0 < r.q * r.betaPhi * r.B₀ :=
    mul_pos (mul_pos r.hq r.betaPhi_pos) r.hB
  have hpy_div : Tendsto (fun t => surfPy r py0 t / t) atTop (𝓝 (-(r.q * r.betaPhi * r.B₀))) := by
    have h1 : Tendsto (fun t : ℝ => py0 / t - r.q * r.betaPhi * r.B₀) atTop
        (𝓝 (0 - r.q * r.betaPhi * r.B₀)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds
    rw [zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold surfPy
    have htne : t ≠ 0 := ht.ne'
    field_simp
  have hrad_div : Tendsto (fun t => Real.sqrt ((r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2))
      atTop (𝓝 (r.q * r.betaPhi * r.B₀)) := by
    have h0 : Tendsto (fun t : ℝ => (r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2) atTop
        (𝓝 (0 ^ 2 + (-(r.q * r.betaPhi * r.B₀)) ^ 2)) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).add (hpy_div.pow 2)
    have hsq := h0.sqrt
    have hval : Real.sqrt (0 ^ 2 + (-(r.q * r.betaPhi * r.B₀)) ^ 2) = r.q * r.betaPhi * r.B₀ := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, neg_sq]
      exact Real.sqrt_sq hrate.le
    rwa [hval] at hsq
  have hquot : Tendsto (fun t => (r.c / r.gammaPhi) *
      ((surfPy r py0 t / t) / Real.sqrt ((r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2)))
      atTop (𝓝 ((r.c / r.gammaPhi) * (-(r.q * r.betaPhi * r.B₀) / (r.q * r.betaPhi * r.B₀)))) :=
    tendsto_const_nhds.mul (hpy_div.div hrad_div hrate.ne')
  have hlim : (r.c / r.gammaPhi) * (-(r.q * r.betaPhi * r.B₀) / (r.q * r.betaPhi * r.B₀)) =
      -(r.c / r.gammaPhi) := by
    rw [neg_div, div_self hrate.ne', mul_neg_one]
  rw [hlim] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold surfVy surfGamma
  have htne : t ≠ 0 := ht.ne'
  have hm : r.m ≠ 0 := r.hm.ne'
  have hc : r.c ≠ 0 := r.hc.ne'
  have hγne : r.gammaPhi ≠ 0 := r.gammaPhi_pos.ne'
  have hsqrt_eq : Real.sqrt ((r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2) =
      (r.m * r.c / t) * Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) := by
    symm
    calc (r.m * r.c / t) * Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2)
        = Real.sqrt ((r.m * r.c / t) ^ 2) *
            Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) := by
          rw [Real.sqrt_sq (div_pos hmc ht).le]
      _ = Real.sqrt ((r.m * r.c / t) ^ 2 * (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2) := by
          congr 1; field_simp
  rw [hsqrt_eq]
  have hsq_ne : Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp

/-- **Asymptotic convergence of the surfatron equilibrium phase**:
for `E₀ > γ_φ B₀`, the equilibrium phase `ξ_eq(t) = arcsin(-γ_φ² (v_y(t) / c) B₀ / E₀)`
converges as `t → +∞` to the constant locking angle `arcsin(γ_φ B₀ / E₀) ∈ (0, π/2)`. -/
theorem surfatron_asymptotic_phase (r : RelWaveParams) (py0 : ℝ) :
    Tendsto (fun t => Real.arcsin (-r.gammaPhi ^ 2 * (surfVy r py0 t / r.c) * r.B₀ / r.E₀))
      atTop (𝓝 (Real.arcsin (r.gammaPhi * r.B₀ / r.E₀))) := by
  have harg : Tendsto (fun t => -r.gammaPhi ^ 2 * (surfVy r py0 t / r.c) * r.B₀ / r.E₀)
      atTop (𝓝 (-r.gammaPhi ^ 2 * (-(r.c / r.gammaPhi) / r.c) * r.B₀ / r.E₀)) :=
    (((tendsto_const_nhds.mul ((surfVy_tendsto_neg_limit r py0).div_const r.c)).mul_const
      r.B₀).div_const r.E₀)
  have hsimp : -r.gammaPhi ^ 2 * (-(r.c / r.gammaPhi) / r.c) * r.B₀ / r.E₀ =
      r.gammaPhi * r.B₀ / r.E₀ := by
    have hc : r.c ≠ 0 := r.hc.ne'
    have hγ : r.gammaPhi ≠ 0 := r.gammaPhi_pos.ne'
    have hE : r.E₀ ≠ 0 := r.hE.ne'
    field_simp
  rw [hsimp] at harg
  exact (Real.continuous_arcsin.tendsto _).comp harg

/-- **Unbounded linear relativistic energy growth in the surfatron**:
along the phase-locked surfatron trajectory, the relativistic energy `E(t) = γ(t) m c²` grows
linearly without bound at the exact asymptotic rate `E(t) / t → γ_φ q v_φ B₀`. -/
theorem surfEnergy_asymptotic_rate (r : RelWaveParams) (py0 : ℝ) :
    Tendsto (fun t => surfEnergy r py0 t / t) atTop (𝓝 (r.gammaPhi * r.q * r.phaseVel * r.B₀)) := by
  have hmc : 0 < r.m * r.c := mul_pos r.hm r.hc
  have hrate : 0 < r.q * r.betaPhi * r.B₀ :=
    mul_pos (mul_pos r.hq r.betaPhi_pos) r.hB
  have hpy_div : Tendsto (fun t => surfPy r py0 t / t) atTop (𝓝 (-(r.q * r.betaPhi * r.B₀))) := by
    have h1 : Tendsto (fun t : ℝ => py0 / t - r.q * r.betaPhi * r.B₀) atTop
        (𝓝 (0 - r.q * r.betaPhi * r.B₀)) :=
      (tendsto_const_nhds.div_atTop tendsto_id).sub tendsto_const_nhds
    rw [zero_sub] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    unfold surfPy
    have htne : t ≠ 0 := ht.ne'
    field_simp
  have hrad : Tendsto (fun t => r.gammaPhi * r.c *
      Real.sqrt ((r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2))
      atTop (𝓝 (r.gammaPhi * r.c * (r.q * r.betaPhi * r.B₀))) := by
    have h0 : Tendsto (fun t : ℝ => (r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2) atTop
        (𝓝 (0 ^ 2 + (-(r.q * r.betaPhi * r.B₀)) ^ 2)) :=
      ((tendsto_const_nhds.div_atTop tendsto_id).pow 2).add (hpy_div.pow 2)
    have hsq := h0.sqrt
    have hval : Real.sqrt (0 ^ 2 + (-(r.q * r.betaPhi * r.B₀)) ^ 2) = r.q * r.betaPhi * r.B₀ := by
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, neg_sq]
      exact Real.sqrt_sq hrate.le
    rw [hval] at hsq
    exact tendsto_const_nhds.mul hsq
  have hlim : r.gammaPhi * r.c * (r.q * r.betaPhi * r.B₀) =
      r.gammaPhi * r.q * r.phaseVel * r.B₀ := by
    unfold RelWaveParams.betaPhi
    have hc : r.c ≠ 0 := r.hc.ne'
    field_simp
  rw [hlim] at hrad
  refine hrad.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  unfold surfEnergy surfGamma
  have hsqrt_eq : Real.sqrt ((r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2) =
      (r.m * r.c / t) * Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) := by
    have htne : t ≠ 0 := ht.ne'
    have hm : r.m ≠ 0 := r.hm.ne'
    have hc : r.c ≠ 0 := r.hc.ne'
    symm
    calc (r.m * r.c / t) * Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2)
        = Real.sqrt ((r.m * r.c / t) ^ 2) *
            Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) := by
          rw [Real.sqrt_sq (div_pos hmc ht).le]
      _ = Real.sqrt ((r.m * r.c / t) ^ 2 * (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2)) :=
          (Real.sqrt_mul (sq_nonneg _) _).symm
      _ = Real.sqrt ((r.m * r.c / t) ^ 2 + (surfPy r py0 t / t) ^ 2) := by
          congr 1; field_simp
  rw [hsqrt_eq]
  ring

/-- **Breakdown of relativistic surfatron phase-locking below threshold (`E₀ < γ_φ B₀`)**:
when `E₀ < γ_φ B₀`, there exists a finite time `T` such that for all `t ≥ T`, the longitudinal
wave force required to maintain `v_x = v_φ` strictly exceeds the wave amplitude `q E₀`, so no
phase `ξ ∈ ℝ` can sustain the phase-locked trajectory and magnetic detrapping still occurs. -/
theorem surfatron_detrapping_below_threshold (r : RelWaveParams)
    (hbelow : r.E₀ < r.gammaPhi * r.B₀) (py0 : ℝ) :
    ∃ T : ℝ, ∀ t, T ≤ t →
      r.q * r.E₀ < |-r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀| ∧
      ¬ ∃ ξ : ℝ, r.q * r.E₀ * Real.sin ξ =
        -r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀ := by
  have hγφ : 0 < r.gammaPhi := r.gammaPhi_pos
  have hq : 0 < r.q := r.hq
  have hc : 0 < r.c := r.hc
  have hB : 0 < r.B₀ := r.hB
  have hE : 0 < r.E₀ := r.hE
  have hrate : 0 < r.q * r.betaPhi * r.B₀ :=
    mul_pos (mul_pos hq r.betaPhi_pos) hB
  -- Explicit threshold on |p_y(t)| so that |F_req(t)| > q E₀.
  have hdiff : 0 < (r.gammaPhi * r.B₀) ^ 2 - r.E₀ ^ 2 := by
    nlinarith [mul_pos hγφ hB]
  set pCrit := r.m * r.c * r.E₀ / Real.sqrt ((r.gammaPhi * r.B₀) ^ 2 - r.E₀ ^ 2)
  have hpCrit : 0 < pCrit := div_pos (mul_pos (mul_pos r.hm hc) hE) (Real.sqrt_pos.mpr hdiff)
  set T := (py0 + pCrit + 1) / (r.q * r.betaPhi * r.B₀)
  refine ⟨T, fun t ht => ?_⟩
  have hpy_neg : surfPy r py0 t < -pCrit := by
    unfold surfPy
    have hmul := mul_le_mul_of_nonneg_left ht hrate.le
    have hne : r.q * r.betaPhi * r.B₀ ≠ 0 := hrate.ne'
    have hsimp : r.q * r.betaPhi * r.B₀ * T = py0 + pCrit + 1 :=
      mul_div_cancel₀ (py0 + pCrit + 1) hne
    linarith
  have hpy_gt : pCrit < |surfPy r py0 t| := by
    have h1 : -surfPy r py0 t ≤ |surfPy r py0 t| := neg_le_abs _
    linarith
  set u := surfPy r py0 t / (r.m * r.c)
  have hmc : 0 < r.m * r.c := mul_pos r.hm hc
  have hu_sq : r.E₀ ^ 2 / ((r.gammaPhi * r.B₀) ^ 2 - r.E₀ ^ 2) < u ^ 2 := by
    have h1 : pCrit / (r.m * r.c) < |u| := by
      rw [show |u| = |surfPy r py0 t| / (r.m * r.c) by rw [abs_div, abs_of_pos hmc]]
      exact div_lt_div_of_pos_right hpy_gt hmc
    have h2 : (pCrit / (r.m * r.c)) ^ 2 < |u| ^ 2 :=
      sq_lt_sq' (by linarith [div_pos hpCrit hmc, abs_nonneg u]) h1
    rw [sq_abs] at h2
    have hsimp : (pCrit / (r.m * r.c)) ^ 2 = r.E₀ ^ 2 / ((r.gammaPhi * r.B₀) ^ 2 - r.E₀ ^ 2) := by
      simp only [pCrit]
      have hmcne : r.m * r.c ≠ 0 := hmc.ne'
      rw [div_div, mul_comm (Real.sqrt _), ← div_div, mul_div_cancel_left₀ _ hmcne,
        div_pow, Real.sq_sqrt hdiff.le]
    rwa [hsimp] at h2
  have hfrac_sq : (r.E₀ / (r.gammaPhi * r.B₀)) ^ 2 < u ^ 2 / (1 + u ^ 2) := by
    rw [div_pow, div_lt_div_iff₀ (sq_pos_of_pos (mul_pos hγφ hB)) (by positivity)]
    have hmul := (div_lt_iff₀ hdiff).mp hu_sq
    nlinarith
  have hfrac : r.E₀ / (r.gammaPhi * r.B₀) < |u| / Real.sqrt (1 + u ^ 2) := by
    have hrhs_sq : (|u| / Real.sqrt (1 + u ^ 2)) ^ 2 = u ^ 2 / (1 + u ^ 2) := by
      rw [div_pow, sq_abs, Real.sq_sqrt (by positivity)]
    rw [← hrhs_sq] at hfrac_sq
    have hlhs_pos : 0 ≤ r.E₀ / (r.gammaPhi * r.B₀) := by positivity
    have hrhs_pos : 0 ≤ |u| / Real.sqrt (1 + u ^ 2) := by positivity
    nlinarith
  have hF_eq : |-r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀| =
      r.gammaPhi * r.q * r.B₀ * (|u| / Real.sqrt (1 + u ^ 2)) := by
    unfold surfVy surfGamma
    have hsq : 0 < Real.sqrt (1 + u ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_div, abs_div, abs_mul, abs_mul,
      abs_of_pos (sq_pos_of_pos hγφ), abs_of_pos hq, abs_of_pos hc, abs_of_pos hB,
      abs_of_pos hγφ, abs_of_pos hsq, abs_of_pos r.hm]
    simp only [u, abs_div, abs_of_pos hmc]
    have hm : r.m ≠ 0 := r.hm.ne'
    have hcne : r.c ≠ 0 := hc.ne'
    have hγne : r.gammaPhi ≠ 0 := hγφ.ne'
    have hsqne : Real.sqrt (1 + (surfPy r py0 t / (r.m * r.c)) ^ 2) ≠ 0 := hsq.ne'
    field_simp
  have hgt : r.q * r.E₀ < |-r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀| := by
    rw [hF_eq]
    have hmul := mul_lt_mul_of_pos_left hfrac (mul_pos (mul_pos hγφ hq) hB)
    have hγB : r.gammaPhi * r.B₀ ≠ 0 := (mul_pos hγφ hB).ne'
    have hsimp : r.gammaPhi * r.q * r.B₀ * (r.E₀ / (r.gammaPhi * r.B₀)) = r.q * r.E₀ := by
      field_simp
    linarith
  refine ⟨hgt, ?_⟩
  rintro ⟨ξ, hξ⟩
  have hle : |-r.gammaPhi ^ 2 * r.q * (surfVy r py0 t / r.c) * r.B₀| ≤ r.q * r.E₀ := by
    rw [← hξ, abs_mul, abs_of_pos (mul_pos hq hE)]
    calc r.q * r.E₀ * |Real.sin ξ|
        ≤ r.q * r.E₀ * 1 := mul_le_mul_of_nonneg_left (Real.abs_sin_le_one ξ) (mul_pos hq hE).le
      _ = r.q * r.E₀ := mul_one _
  linarith

end SovietLean.SagdeevShapiro1973
