module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Vedenov, Velikhov & Sagdeev (1961–1962), Quasilinear Theory of Plasma Oscillations

Entry: `entries/turbulence/1961-vedenov-velikhov-sagdeev-quasilinear/`.

In three landmark 1961–1962 papers—*Nuclear Fusion* **1** (2), 82–100 (1961), *Uspekhi Fiz. Nauk*
**73** (4), 701–766 (1961; *Sov. Phys. Usp.* **4**, 332–369), and *Nuclear Fusion* 1962 Suppl.,
Pt. 2, 465–475 (presented at the 1961 Salzburg IAEA Conference)—A. A. Vedenov, E. P. Velikhov, and
R. Z. Sagdeev formulated the **quasilinear theory** of weakly turbulent collisionless plasmas
(independently developed by Drummond and Pines, 1962).

For one-dimensional electrostatic Langmuir waves resonant with electrons at phase velocity
`v = ω_p / k` (so `k = ω_p / v` and `|dk/dv| = ω_p / v²`), let `f(v, t)` denote the
space-averaged electron velocity distribution and `W(v, t) = ε_k(ω_p/v, t) · (ω_p / v²) ≥ 0`
denote the spectral wave energy density per unit phase velocity `dv` (so total wave energy is
`∫ W dv` and total wave momentum is `∫ (k / ω_p) W dv = ∫ (W / v) dv`). The coupled
Vedenov–Velikhov–Sagdeev quasilinear system on a resonant interval `[v₁, v₂] ⊂ (0, ∞)` is:

```
∂_t f = ∂_v (D · ∂_v f),        D(v, t) = (c₀ / m) · v · W(v, t),
∂_t W = 2 γ · W,                2 γ(v, t) = c₀ · v² · ∂_v f(v, t),
```

where `m > 0` is the electron mass and `c₀ = π ω_p / n₀ > 0` in CGS units (with
`ω_p² = 4π n₀ e² / m` and total Langmuir wave energy density `ε_k = |E_k|² / (4π)`).

## What this file formalizes

| Physics / Paper Result | Lean | Status |
|---|---|---|
| CGS Langmuir coupling (`D`, `2γ`) | `cgs_coupling_identities` | proved |
| Flux-rate `m v J = 2 γ W` | `quasilinear_flux_energy_identity`, `_eq_wave_rate` | proved |
| Pointwise invariant `∂_t I = 0` | `quasilinear_pointwise_invariant`, `_const_in_time` | proved |
| Particle number `∫ f dv` | `particle_number_conservation` | proved |
| Total momentum `∫ m v f + ∫ W/v` | `total_momentum_conservation` | proved |
| Total energy `∫ ½ m v² f + ∫ W` | `total_energy_conservation` | proved |
| `L²` enstrophy decay | `enstrophy_dissipation_identity`, `_nonincreasing` | proved |
| Stationarity iff plateau | `enstrophy_stationary_iff_plateau` | proved |
| Boltzmann `H`-theorem | `boltzmann_entropy_production_identity`, `_nondecreasing` | proved |
| Plateau stationarity | `plateau_is_stationary` | proved |
| Plateau construction & invariant | `plateau_particle_number_conservation`, `_invariant` | proved |
| Plateau momentum & energy | `plateau_momentum_conservation`, `_energy_conservation` | proved |
| Bump-on-tail `W_∞(v) > 0` | `plateau_wave_energy_pos_of_strictMono` | proved |
| Power-law beam & `v²` limit | `powerBeam_plateau_wave_energy`, `_wave_spectrum_limit` | proved |
| Linear ramp (`1/3` wave) | `linearRamp_energy_partition` | proved |
| Cold-beam `2/3` wave limit | `powerBeam_energy_fractions`, `coldBeam_two_thirds_...` | proved |
| Narrow-beam universal bounds | `narrowBeam_energy_partition_bounds` | proved |

## Remarks on formalization choices

* Working in phase-velocity spectral density `W(v, t) = ε_k(ω_p/v, t) · (ω_p / v²)` makes the
  simultaneous conservation of particle number, total momentum, and total energy completely
  transparent via a single integration-by-parts identity (`integral_weighted_flux_deriv`), and
  matches the standard CGS definitions via `cgs_coupling_identities`.
* In 1D Langmuir turbulence, the total wave energy density `ε_k = |E_k|² / (4π)` splits equally
  between electrostatic field energy `|E_k|² / (8π)` and coherent sloshing kinetic energy of
  non-resonant background electrons. Thus the `2/3` wave energy fraction in cold-beam relaxation
  corresponds to `1/3` electrostatic field energy, `1/3` background electron oscillation energy,
  and `1/3` remaining kinetic energy in the flattened beam particles.
-/

@[expose] public section

open Real Set Filter MeasureTheory
open scoped Topology

namespace SovietLean.VedenovVelikhovSagdeev1961

/-! ## Section 1: Quasilinear Coefficients, CGS Coupling, and PDE System -/

/-- Partial derivative with respect to velocity `v` of a phase-space function `g(v, t)`. -/
noncomputable def partialV (g : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  deriv (fun v' ↦ g v' t) v

/-- Partial derivative with respect to time `t` of a phase-space function `g(v, t)`. -/
noncomputable def partialT (g : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  deriv (fun t' ↦ g v t') t

/-- Quasilinear velocity-space diffusion coefficient `D(v, t) = (c₀ / m) · v · W(v, t)`. -/
noncomputable def qlDiffusion (c₀ m : ℝ) (W : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  (c₀ / m) * v * W v t

/-- Landau growth rate `γ(v, t) = (c₀ / 2) · v² · ∂_v f(v, t)` in phase-velocity coordinates. -/
noncomputable def landauGrowthRate (c₀ : ℝ) (f : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  (c₀ / 2) * v ^ 2 * partialV f v t

/-- Quasilinear velocity-space particle flux `J(v, t) = D(v, t) · ∂_v f(v, t)`. -/
noncomputable def qlFlux (c₀ m : ℝ) (f W : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  qlDiffusion c₀ m W v t * partialV f v t

/-- Pointwise Vedenov–Velikhov–Sagdeev quasilinear invariant
`I(v, t) = f(v, t) - ∂_v (W(v, t) / (m · v))`. -/
noncomputable def qlInvariant (m : ℝ) (f W : ℝ → ℝ → ℝ) (v t : ℝ) : ℝ :=
  f v t - partialV (fun v' t' ↦ W v' t' / (m * v')) v t

/-- The coupled 1D Vedenov–Velikhov–Sagdeev quasilinear PDE system at `(v, t)`:
1. `∂_t f = ∂_v (D · ∂_v f)`,
2. `∂_t W = 2 γ · W`. -/
def QuasilinearPDE (c₀ m : ℝ) (f W : ℝ → ℝ → ℝ) (v t : ℝ) : Prop :=
  partialT f v t = partialV (qlFlux c₀ m f W) v t ∧
  partialT W v t = 2 * landauGrowthRate c₀ f v t * W v t

/-- **CGS physical coupling identities** for 1D electrostatic Langmuir waves.
With plasma frequency `ω_p² = 4π n₀ e² / m`, resonant wavenumber `k = ω_p / v`, phase-velocity
wave energy density `W = (ω_p / v²) ε_k`, and coupling constant `c₀ = π ω_p / n₀`, the CGS
quasilinear diffusion coefficient `D_CGS = (4π² e² / (m² v)) ε_k` and Landau growth rate
`γ_CGS = (π ω_p³ / (2 n₀ k²)) f'` satisfy `D_CGS = (c₀ / m) v W`, `2 γ_CGS = c₀ v² f'`, and
the exact energy-flux coupling `m v D_CGS f' = 2 γ_CGS W`. -/
theorem cgs_coupling_identities {m n₀ e ω_p v ε_k f' : ℝ}
    (hm : m ≠ 0) (hn₀ : n₀ ≠ 0) (hω : ω_p ≠ 0) (hv : v ≠ 0)
    (hplasma : ω_p ^ 2 = 4 * Real.pi * n₀ * e ^ 2 / m) :
    let c₀ := Real.pi * ω_p / n₀
    let k := ω_p / v
    let W := (ω_p / v ^ 2) * ε_k
    let D_CGS := (4 * Real.pi ^ 2 * e ^ 2 / (m ^ 2 * v)) * ε_k
    let γ_CGS := (Real.pi * ω_p ^ 3 / (2 * n₀ * k ^ 2)) * f'
    D_CGS = (c₀ / m) * v * W ∧
    2 * γ_CGS = c₀ * v ^ 2 * f' ∧
    m * v * D_CGS * f' = 2 * γ_CGS * W := by
  dsimp only
  have h1 : (4 * Real.pi ^ 2 * e ^ 2 / (m ^ 2 * v)) * ε_k =
      (Real.pi * ω_p / n₀ / m) * v * ((ω_p / v ^ 2) * ε_k) := by
    have he : 4 * Real.pi * n₀ * e ^ 2 = m * ω_p ^ 2 := by
      have := congrArg (· * m) hplasma
      field_simp at this ⊢
      linarith
    field_simp
    linear_combination ε_k * he
  have h2 : 2 * (Real.pi * ω_p ^ 3 / (2 * n₀ * (ω_p / v) ^ 2) * f') =
      Real.pi * ω_p / n₀ * v ^ 2 * f' := by
    field_simp
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]
  field_simp

/-- **Pointwise energy-flux identity**: `m · v · J(v, t) = 2 γ(v, t) · W(v, t)`. -/
theorem quasilinear_flux_energy_identity {c₀ m : ℝ} (hm : m ≠ 0)
    (f W : ℝ → ℝ → ℝ) (v t : ℝ) :
    m * v * qlFlux c₀ m f W v t = 2 * landauGrowthRate c₀ f v t * W v t := by
  unfold qlFlux qlDiffusion landauGrowthRate
  field_simp

/-- **Quasilinear flux equals wave-momentum production rate**: along any solution of the wave
kinetic equation `∂_t W = 2 γ W`, the velocity-space particle flux satisfies
`J(v, t) = ∂_t W(v, t) / (m · v)`. -/
theorem quasilinear_flux_eq_wave_rate {c₀ m : ℝ} {f W : ℝ → ℝ → ℝ} {v t : ℝ}
    (hm : m ≠ 0) (hv : v ≠ 0)
    (hwave : partialT W v t = 2 * landauGrowthRate c₀ f v t * W v t) :
    qlFlux c₀ m f W v t = partialT W v t / (m * v) := by
  have h := quasilinear_flux_energy_identity (c₀ := c₀) hm f W v t
  rw [hwave]
  field_simp
  linarith

/-- **Pointwise Vedenov–Velikhov–Sagdeev quasilinear invariant**: along a smooth solution of the
coupled quasilinear system with commuting mixed partials of `W(v, t) / (m v)`,
`∂_t [f(v, t) - ∂_v (W(v, t) / (m v))] = 0`. -/
theorem quasilinear_pointwise_invariant {c₀ m : ℝ} {f W : ℝ → ℝ → ℝ} {v t : ℝ}
    (hm : m ≠ 0) (hv : v ≠ 0)
    (hpde_f : partialT f v t = partialV (qlFlux c₀ m f W) v t)
    (hwave_nbhd : ∀ᶠ v' in 𝓝 v,
      partialT W v' t = 2 * landauGrowthRate c₀ f v' t * W v' t)
    (hdiff_f : DifferentiableAt ℝ (fun t' ↦ f v t') t)
    (hdiff_q : DifferentiableAt ℝ
      (fun t' ↦ partialV (fun v' s ↦ W v' s / (m * v')) v t') t)
    (hdiff_Wt : ∀ᶠ v' in 𝓝 v, DifferentiableAt ℝ (fun t' ↦ W v' t') t)
    (hcomm : partialT (partialV (fun v' s ↦ W v' s / (m * v'))) v t =
      partialV (partialT (fun v' s ↦ W v' s / (m * v'))) v t) :
    partialT (qlInvariant m f W) v t = 0 := by
  have hv_ne : ∀ᶠ v' in 𝓝 v, v' ≠ 0 := eventually_ne_nhds hv
  have hflux_eq : (fun v' ↦ qlFlux c₀ m f W v' t) =ᶠ[𝓝 v]
      fun v' ↦ partialT (fun u s ↦ W u s / (m * u)) v' t := by
    filter_upwards [hwave_nbhd, hv_ne, hdiff_Wt] with v' hw' hv' hd'
    rw [quasilinear_flux_eq_wave_rate hm hv' hw']
    unfold partialT
    exact ((hd'.hasDerivAt.div_const (m * v')).deriv).symm
  have hflux_deriv : partialV (qlFlux c₀ m f W) v t =
      partialV (partialT (fun u s ↦ W u s / (m * u))) v t :=
    hflux_eq.deriv_eq
  have hsub : partialT (qlInvariant m f W) v t =
      partialT f v t - partialT (partialV (fun v' s ↦ W v' s / (m * v'))) v t :=
    (hdiff_f.hasDerivAt.sub hdiff_q.hasDerivAt).deriv
  rw [hsub, hcomm, ← hflux_deriv, hpde_f, sub_self]

/-- **Time constancy of the quasilinear invariant**: if `t ↦ I(v, t)` is differentiable with
vanishing time derivative on `[t₁, t₂]`, then `I(v, t₂) = I(v, t₁)`. -/
theorem quasilinear_invariant_const_in_time {m : ℝ} {f W : ℝ → ℝ → ℝ} {v t₁ t₂ : ℝ}
    (ht : t₁ ≤ t₂)
    (hdiff : ∀ t ∈ Icc t₁ t₂, DifferentiableAt ℝ (fun s ↦ qlInvariant m f W v s) t)
    (hzero : ∀ t ∈ Icc t₁ t₂, partialT (qlInvariant m f W) v t = 0) :
    qlInvariant m f W v t₂ = qlInvariant m f W v t₁ := by
  have hnorm : ‖qlInvariant m f W v t₂ - qlInvariant m f W v t₁‖ ≤ (0 : ℝ) * ‖t₂ - t₁‖ :=
    Convex.norm_image_sub_le_of_norm_deriv_le (f := fun s ↦ qlInvariant m f W v s)
      hdiff (fun t ht' ↦ by rw [show deriv (fun s ↦ qlInvariant m f W v s) t = 0 from hzero t ht',
        norm_zero])
      (convex_Icc t₁ t₂) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm
  exact hnorm

/-! ## Section 2: Macroscopic Observables and Exact Integral Conservation Laws -/

/-- Total resonant particle number `N(t) = ∫_{v₁}^{v₂} f(v, t) dv`. -/
noncomputable def particleNumber (f : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  ∫ v in v₁..v₂, f v t

/-- Resonant particle momentum `P_p(t) = ∫_{v₁}^{v₂} m · v · f(v, t) dv`. -/
noncomputable def particleMomentum (m : ℝ) (f : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  ∫ v in v₁..v₂, m * v * f v t

/-- Total Langmuir wave momentum `P_w(t) = ∫_{v₁}^{v₂} (W(v, t) / v) dv`. -/
noncomputable def waveMomentum (W : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  ∫ v in v₁..v₂, W v t / v

/-- Total momentum of particles and Langmuir waves `P_tot(t) = P_p(t) + P_w(t)`. -/
noncomputable def totalMomentum (m : ℝ) (f W : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  particleMomentum m f v₁ v₂ t + waveMomentum W v₁ v₂ t

/-- Resonant particle kinetic energy `E_p(t) = ∫_{v₁}^{v₂} (1/2) m v² f(v, t) dv`. -/
noncomputable def particleEnergy (m : ℝ) (f : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  ∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * f v t

/-- Total Langmuir wave energy `E_w(t) = ∫_{v₁}^{v₂} W(v, t) dv`. -/
noncomputable def waveEnergy (W : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  ∫ v in v₁..v₂, W v t

/-- Total energy of particles and Langmuir waves `E_tot(t) = E_p(t) + E_w(t)`. -/
noncomputable def totalEnergy (m : ℝ) (f W : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  particleEnergy m f v₁ v₂ t + waveEnergy W v₁ v₂ t

/-- Quasilinear `L²` enstrophy functional `Q(t) = ∫_{v₁}^{v₂} (1/2) f(v, t)² dv`. -/
noncomputable def enstrophy (f : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  ∫ v in v₁..v₂, (1 / 2) * (f v t) ^ 2

/-- Boltzmann velocity-space entropy `S(t) = ∫_{v₁}^{v₂} (-f(v, t) · ln f(v, t)) dv`. -/
noncomputable def boltzmannEntropy (f : ℝ → ℝ → ℝ) (v₁ v₂ t : ℝ) : ℝ :=
  ∫ v in v₁..v₂, -(f v t * Real.log (f v t))

/-- Regularity, PDE, and zero-boundary-wave-energy hypotheses for a 1D quasilinear solution
`(f, W)` on `[v₁, v₂] × [t₀ - δ, t₀ + δ]` around time `t₀`. -/
structure QuasilinearRegularAt (c₀ m v₁ v₂ t₀ δ : ℝ) (f W : ℝ → ℝ → ℝ) : Prop where
  hc₀ : 0 < c₀
  hm : 0 < m
  hv₁ : 0 < v₁
  hv : v₁ ≤ v₂
  hδ : 0 < δ
  hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ))
  hft_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialT f p.1 p.2) (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ))
  hW_cont : ContinuousOn (fun p : ℝ × ℝ ↦ W p.1 p.2) (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ))
  hWt_cont : ContinuousOn (fun p : ℝ × ℝ ↦ partialT W p.1 p.2) (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ))
  hfv_cont : ContinuousOn (fun v ↦ partialV f v t₀) (Icc v₁ v₂)
  hJv_cont : ContinuousOn (fun v ↦ partialV (qlFlux c₀ m f W) v t₀) (Icc v₁ v₂)
  hf_diffT : ∀ v ∈ Icc v₁ v₂, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
    DifferentiableAt ℝ (fun s ↦ f v s) t
  hW_diffT : ∀ v ∈ Icc v₁ v₂, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
    DifferentiableAt ℝ (fun s ↦ W v s) t
  hf_diffV : ∀ v ∈ Icc v₁ v₂, DifferentiableAt ℝ (fun v' ↦ f v' t₀) v
  hJ_diffV : ∀ v ∈ Icc v₁ v₂, DifferentiableAt ℝ (fun v' ↦ qlFlux c₀ m f W v' t₀) v
  hpde : ∀ v ∈ Icc v₁ v₂, QuasilinearPDE c₀ m f W v t₀
  hW_left : W v₁ t₀ = 0
  hW_right : W v₂ t₀ = 0

private lemma hasDerivAt_intervalIntegral_joint {F F' : ℝ → ℝ → ℝ} {v₁ v₂ t₀ δ : ℝ}
    (hv : v₁ ≤ v₂) (hδ : 0 < δ)
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hF' : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ)))
    (hdiff : ∀ v ∈ Icc v₁ v₂, ∀ t ∈ Ioo (t₀ - δ) (t₀ + δ),
      HasDerivAt (fun s ↦ F v s) (F' v t) t) :
    HasDerivAt (fun t ↦ ∫ v in v₁..v₂, F v t) (∫ v in v₁..v₂, F' v t₀) t₀ := by
  have hcomp : IsCompact (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hF'
  have ht₀ : t₀ ∈ Ioo (t₀ - δ) (t₀ + δ) := ⟨by linarith, by linarith⟩
  have hs : Ioo (t₀ - δ) (t₀ + δ) ∈ 𝓝 t₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hsub : uIoc v₁ v₂ ⊆ Icc v₁ v₂ := by
    rw [uIoc_of_le hv]; exact Ioc_subset_Icc_self
  have hF_slice : ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), ContinuousOn (fun v ↦ F v t) (Icc v₁ v₂) :=
    fun t ht ↦ hF.comp (continuousOn_id.prodMk (continuousOn_const (c := t)))
      (fun v hv' ↦ ⟨hv', ht⟩)
  have hF'_slice : ContinuousOn (fun v ↦ F' v t₀) (Icc v₁ v₂) :=
    hF'.comp (continuousOn_id.prodMk (continuousOn_const (c := t₀)))
      (fun v hv' ↦ ⟨hv', Ioo_subset_Icc_self ht₀⟩)
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun t v ↦ F v t) (F' := fun t v ↦ F' v t) (bound := fun _ ↦ M) hs ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · filter_upwards [hs] with t ht
    exact ((hF_slice t (Ioo_subset_Icc_self ht)).mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact (hF_slice t₀ (Ioo_subset_Icc_self ht₀)).intervalIntegrable_of_Icc hv
  · exact (hF'_slice.mono hsub).aestronglyMeasurable measurableSet_uIoc
  · exact Eventually.of_forall fun v hv' t ht ↦
      hM (v, t) ⟨hsub hv', Ioo_subset_Icc_self ht⟩
  · exact Eventually.of_forall fun v hv' t ht ↦ hdiff v (hsub hv') t ht

private lemma qlRegular_flux_cont {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W) :
    ContinuousOn (fun v ↦ qlFlux c₀ m f W v t₀) (Icc v₁ v₂) := by
  have hW₀ : ContinuousOn (fun v ↦ W v t₀) (Icc v₁ v₂) :=
    h.hW_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := t₀)))
      (fun v hv ↦ ⟨hv, by constructor <;> linarith [h.hδ]⟩)
  unfold qlFlux qlDiffusion
  exact (((continuousOn_const.mul continuousOn_id).mul hW₀).mul h.hfv_cont)

private lemma qlRegular_flux_boundary {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W) :
    qlFlux c₀ m f W v₁ t₀ = 0 ∧ qlFlux c₀ m f W v₂ t₀ = 0 := by
  unfold qlFlux qlDiffusion
  simp [h.hW_left, h.hW_right]

/-- Unified integration-by-parts lemma for the quasilinear diffusion operator:
for any `C¹` weight `φ` on `[v₁, v₂]`,
`∫_{v₁}^{v₂} φ(v) · ∂_v J(v, t₀) dv = - ∫_{v₁}^{v₂} φ'(v) · J(v, t₀) dv`
under zero boundary wave energy `W(v₁, t₀) = W(v₂, t₀) = 0`. -/
private lemma integral_weighted_flux_deriv {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W)
    {φ φ' : ℝ → ℝ}
    (hφ_cont : ContinuousOn φ (Icc v₁ v₂))
    (hφ'_cont : ContinuousOn φ' (Icc v₁ v₂))
    (hφ_deriv : ∀ v ∈ Icc v₁ v₂, HasDerivAt φ (φ' v) v) :
    ∫ v in v₁..v₂, φ v * partialV (qlFlux c₀ m f W) v t₀ =
      -(∫ v in v₁..v₂, φ' v * qlFlux c₀ m f W v t₀) := by
  have hJ_cont := qlRegular_flux_cont h
  have hbd := qlRegular_flux_boundary h
  have hprod_deriv : ∀ v ∈ uIcc v₁ v₂,
      HasDerivAt (fun v' ↦ φ v' * qlFlux c₀ m f W v' t₀)
        (φ' v * qlFlux c₀ m f W v t₀ + φ v * partialV (qlFlux c₀ m f W) v t₀) v := by
    intro v hv
    rw [uIcc_of_le h.hv] at hv
    exact (hφ_deriv v hv).mul (h.hJ_diffV v hv).hasDerivAt
  have hint1 : IntervalIntegrable (fun v ↦ φ' v * qlFlux c₀ m f W v t₀) volume v₁ v₂ :=
    (hφ'_cont.mul hJ_cont).intervalIntegrable_of_Icc h.hv
  have hint2 : IntervalIntegrable (fun v ↦ φ v * partialV (qlFlux c₀ m f W) v t₀) volume v₁ v₂ :=
    (hφ_cont.mul h.hJv_cont).intervalIntegrable_of_Icc h.hv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hprod_deriv (hint1.add hint2)
  rw [hbd.1, hbd.2, mul_zero, mul_zero, sub_self, intervalIntegral.integral_add hint1 hint2] at hftc
  linarith

/-- **Particle number conservation**: `d/dt ∫_{v₁}^{v₂} f(v, t) dv = 0`. -/
theorem particle_number_conservation {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W) :
    HasDerivAt (particleNumber f v₁ v₂) 0 t₀ := by
  have hd : HasDerivAt (particleNumber f v₁ v₂) (∫ v in v₁..v₂, partialT f v t₀) t₀ :=
    hasDerivAt_intervalIntegral_joint h.hv h.hδ h.hf_cont h.hft_cont
      (fun v hv t ht ↦ (h.hf_diffT v hv t ht).hasDerivAt)
  have hzero : ∫ v in v₁..v₂, partialT f v t₀ = 0 := by
    have hcongr : ∫ v in v₁..v₂, partialT f v t₀ =
        ∫ v in v₁..v₂, 1 * partialV (qlFlux c₀ m f W) v t₀ := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le h.hv] at hv
      rw [one_mul, (h.hpde v hv).1]
    rw [hcongr, integral_weighted_flux_deriv h continuousOn_const continuousOn_const
      (fun v _ ↦ hasDerivAt_const v (1 : ℝ))]
    simp
  rwa [hzero] at hd

/-- **Total momentum conservation** (particles + Langmuir waves):
`d/dt (∫_{v₁}^{v₂} m v f(v, t) dv + ∫_{v₁}^{v₂} (W(v, t) / v) dv) = 0`. -/
theorem total_momentum_conservation {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W) :
    HasDerivAt (totalMomentum m f W v₁ v₂) 0 t₀ := by
  have hv_ne : ∀ p ∈ Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ), p.1 ≠ 0 :=
    fun p hp ↦ ne_of_gt (lt_of_lt_of_le h.hv₁ hp.1.1)
  have hdp : HasDerivAt (particleMomentum m f v₁ v₂)
      (∫ v in v₁..v₂, m * v * partialT f v t₀) t₀ := by
    refine hasDerivAt_intervalIntegral_joint
      (F := fun v t ↦ m * v * f v t) (F' := fun v t ↦ m * v * partialT f v t) h.hv h.hδ
      ((continuousOn_const.mul continuousOn_fst).mul h.hf_cont)
      ((continuousOn_const.mul continuousOn_fst).mul h.hft_cont) ?_
    intro v hv t ht
    exact (h.hf_diffT v hv t ht).hasDerivAt.const_mul (m * v)
  have hdw : HasDerivAt (waveMomentum W v₁ v₂)
      (∫ v in v₁..v₂, partialT W v t₀ / v) t₀ := by
    refine hasDerivAt_intervalIntegral_joint
      (F := fun v t ↦ W v t / v) (F' := fun v t ↦ partialT W v t / v) h.hv h.hδ
      (h.hW_cont.div continuousOn_fst hv_ne)
      (h.hWt_cont.div continuousOn_fst hv_ne) ?_
    intro v hv t ht
    exact (h.hW_diffT v hv t ht).hasDerivAt.div_const v
  have hsum : HasDerivAt (totalMomentum m f W v₁ v₂)
      ((∫ v in v₁..v₂, m * v * partialT f v t₀) + (∫ v in v₁..v₂, partialT W v t₀ / v)) t₀ :=
    hdp.add hdw
  have hzero : (∫ v in v₁..v₂, m * v * partialT f v t₀) +
      (∫ v in v₁..v₂, partialT W v t₀ / v) = 0 := by
    have hp_eq : ∫ v in v₁..v₂, m * v * partialT f v t₀ =
        -(∫ v in v₁..v₂, m * qlFlux c₀ m f W v t₀) := by
      have hcongr : ∫ v in v₁..v₂, m * v * partialT f v t₀ =
          ∫ v in v₁..v₂, (m * v) * partialV (qlFlux c₀ m f W) v t₀ := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le h.hv] at hv
        rw [(h.hpde v hv).1]
      rw [hcongr]
      refine integral_weighted_flux_deriv h
        (continuousOn_const.mul continuousOn_id) continuousOn_const ?_
      intro v _
      simpa using (hasDerivAt_id v).const_mul m
    have hw_eq : ∫ v in v₁..v₂, partialT W v t₀ / v =
        ∫ v in v₁..v₂, m * qlFlux c₀ m f W v t₀ := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le h.hv] at hv
      have hv0 : v ≠ 0 := ne_of_gt (lt_of_lt_of_le h.hv₁ hv.1)
      have hflux := quasilinear_flux_eq_wave_rate (ne_of_gt h.hm) hv0 (h.hpde v hv).2
      rw [hflux]
      have hm0 : m ≠ 0 := ne_of_gt h.hm
      field_simp
    rw [hp_eq, hw_eq, neg_add_cancel]
  rwa [hzero] at hsum

/-- **Total energy conservation** (particles + Langmuir waves):
`d/dt (∫_{v₁}^{v₂} (1/2) m v² f(v, t) dv + ∫_{v₁}^{v₂} W(v, t) dv) = 0`. -/
theorem total_energy_conservation {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W) :
    HasDerivAt (totalEnergy m f W v₁ v₂) 0 t₀ := by
  have hdp : HasDerivAt (particleEnergy m f v₁ v₂)
      (∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * partialT f v t₀) t₀ := by
    refine hasDerivAt_intervalIntegral_joint
      (F := fun v t ↦ (1 / 2) * m * v ^ 2 * f v t)
      (F' := fun v t ↦ (1 / 2) * m * v ^ 2 * partialT f v t) h.hv h.hδ
      ((continuousOn_const.mul (continuousOn_fst.pow 2)).mul h.hf_cont)
      ((continuousOn_const.mul (continuousOn_fst.pow 2)).mul h.hft_cont) ?_
    intro v hv t ht
    exact (h.hf_diffT v hv t ht).hasDerivAt.const_mul ((1 / 2) * m * v ^ 2)
  have hdw : HasDerivAt (waveEnergy W v₁ v₂)
      (∫ v in v₁..v₂, partialT W v t₀) t₀ :=
    hasDerivAt_intervalIntegral_joint h.hv h.hδ h.hW_cont h.hWt_cont
      (fun v hv t ht ↦ (h.hW_diffT v hv t ht).hasDerivAt)
  have hsum : HasDerivAt (totalEnergy m f W v₁ v₂)
      ((∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * partialT f v t₀) +
        (∫ v in v₁..v₂, partialT W v t₀)) t₀ :=
    hdp.add hdw
  have hzero : (∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * partialT f v t₀) +
      (∫ v in v₁..v₂, partialT W v t₀) = 0 := by
    have hp_eq : ∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * partialT f v t₀ =
        -(∫ v in v₁..v₂, m * v * qlFlux c₀ m f W v t₀) := by
      have hcongr : ∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * partialT f v t₀ =
          ∫ v in v₁..v₂, ((1 / 2) * m * v ^ 2) * partialV (qlFlux c₀ m f W) v t₀ := by
        refine intervalIntegral.integral_congr fun v hv ↦ ?_
        rw [uIcc_of_le h.hv] at hv
        rw [(h.hpde v hv).1]
      rw [hcongr]
      refine integral_weighted_flux_deriv h
        (continuousOn_const.mul (continuousOn_id.pow 2))
        (continuousOn_const.mul continuousOn_id) ?_
      intro v _
      have hd := ((hasDerivAt_pow 2 v).const_mul ((1 / 2) * m))
      convert hd using 1
      ring
    have hw_eq : ∫ v in v₁..v₂, partialT W v t₀ =
        ∫ v in v₁..v₂, m * v * qlFlux c₀ m f W v t₀ := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le h.hv] at hv
      rw [(h.hpde v hv).2, quasilinear_flux_energy_identity (ne_of_gt h.hm)]
    rw [hp_eq, hw_eq, neg_add_cancel]
  rwa [hzero] at hsum

/-! ## Section 3: Quasilinear H-Theorem, Enstrophy Decay, and Plateau Equilibria -/

/-- **Quasilinear `L²` enstrophy dissipation identity**:
`d/dt ∫_{v₁}^{v₂} (1/2) f(v, t)² dv = - ∫_{v₁}^{v₂} D(v, t) (∂_v f(v, t))² dv`. -/
theorem enstrophy_dissipation_identity {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W) :
    HasDerivAt (enstrophy f v₁ v₂)
      (-(∫ v in v₁..v₂, qlDiffusion c₀ m W v t₀ * (partialV f v t₀) ^ 2)) t₀ := by
  have hd : HasDerivAt (enstrophy f v₁ v₂)
      (∫ v in v₁..v₂, f v t₀ * partialT f v t₀) t₀ := by
    refine hasDerivAt_intervalIntegral_joint
      (F := fun v t ↦ (1 / 2) * (f v t) ^ 2)
      (F' := fun v t ↦ f v t * partialT f v t) h.hv h.hδ
      (continuousOn_const.mul (h.hf_cont.pow 2))
      (h.hf_cont.mul h.hft_cont) ?_
    intro v hv t ht
    have hsq := ((h.hf_diffT v hv t ht).hasDerivAt.pow 2).const_mul (1 / 2 : ℝ)
    convert hsq using 1
    unfold partialT
    ring
  have hf₀_cont : ContinuousOn (fun v ↦ f v t₀) (Icc v₁ v₂) :=
    h.hf_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := t₀)))
      (fun v hv ↦ ⟨hv, by constructor <;> linarith [h.hδ]⟩)
  have heq : ∫ v in v₁..v₂, f v t₀ * partialT f v t₀ =
      -(∫ v in v₁..v₂, qlDiffusion c₀ m W v t₀ * (partialV f v t₀) ^ 2) := by
    have hcongr : ∫ v in v₁..v₂, f v t₀ * partialT f v t₀ =
        ∫ v in v₁..v₂, f v t₀ * partialV (qlFlux c₀ m f W) v t₀ := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le h.hv] at hv
      rw [(h.hpde v hv).1]
    rw [hcongr, integral_weighted_flux_deriv h hf₀_cont h.hfv_cont
      (fun v hv ↦ (h.hf_diffV v hv).hasDerivAt)]
    congr 1
    refine intervalIntegral.integral_congr fun v _ ↦ ?_
    unfold qlFlux
    ring
  rwa [heq] at hd

/-- **Enstrophy Lyapunov monotonicity**: whenever `W(v, t₀) ≥ 0` on `[v₁, v₂]`, the `L²` enstrophy
is nonincreasing: `d/dt ∫_{v₁}^{v₂} (1/2) f(v, t)² dv ≤ 0`. -/
theorem enstrophy_nonincreasing {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W)
    (hW_nonneg : ∀ v ∈ Icc v₁ v₂, 0 ≤ W v t₀) :
    deriv (enstrophy f v₁ v₂) t₀ ≤ 0 := by
  rw [(enstrophy_dissipation_identity h).deriv, neg_nonpos]
  refine intervalIntegral.integral_nonneg h.hv fun v hv ↦ ?_
  unfold qlDiffusion
  have hv_pos : 0 < v := lt_of_lt_of_le h.hv₁ hv.1
  have hW0 : 0 ≤ W v t₀ := hW_nonneg v hv
  have hc0 : 0 < c₀ / m := div_pos h.hc₀ h.hm
  positivity

/-- Helper: a continuous nonnegative function on `[a, b]` (`a < b`) has zero integral if and only
if it vanishes identically on `[a, b]`. -/
private lemma integral_eq_zero_iff_of_continuousOn_nonneg {g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hcont : ContinuousOn g (Icc a b)) (hnn : ∀ x ∈ Icc a b, 0 ≤ g x) :
    (∫ x in a..b, g x) = 0 ↔ ∀ x ∈ Icc a b, g x = 0 := by
  constructor
  · intro hint x hx
    by_contra hne
    have hpos : 0 < g x := lt_of_le_of_ne (hnn x hx) (Ne.symm hne)
    have hcont_m := Metric.continuousOn_iff.mp hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont_m x hx (g x / 2) (half_pos hpos)
    set l := max a (x - δ / 2)
    set r := min b (x + δ / 2)
    have hlr : l < r := by
      simp only [l, r, max_lt_iff, lt_min_iff]
      exact ⟨⟨hab, by linarith [hx.2]⟩, ⟨by linarith [hx.1], by linarith⟩⟩
    have hal : a ≤ l := le_max_left _ _
    have hrb : r ≤ b := min_le_left _ _
    have hsub : ∀ y ∈ Icc l r, y ∈ Icc a b ∧ g x / 2 ≤ g y := by
      intro y hy
      have hyab : y ∈ Icc a b := ⟨hal.trans hy.1, hy.2.trans hrb⟩
      refine ⟨hyab, ?_⟩
      have hdist : dist y x < δ := by
        rw [Real.dist_eq, abs_lt]
        have h1 : x - δ / 2 ≤ y := (le_max_right a (x - δ / 2)).trans hy.1
        have h2 : y ≤ x + δ / 2 := hy.2.trans (min_le_right b (x + δ / 2))
        constructor <;> linarith
      have hgy := hδ y hyab hdist
      rw [Real.dist_eq, abs_lt] at hgy
      linarith
    have hint_ab : IntervalIntegrable g volume a b := hcont.intervalIntegrable_of_Icc hab.le
    have hint_al : IntervalIntegrable g volume a l :=
      (hcont.mono (Icc_subset_Icc_right (hlr.le.trans hrb))).intervalIntegrable_of_Icc hal
    have hint_lr : IntervalIntegrable g volume l r :=
      (hcont.mono (Icc_subset_Icc hal hrb)).intervalIntegrable_of_Icc hlr.le
    have hint_rb : IntervalIntegrable g volume r b :=
      (hcont.mono (Icc_subset_Icc_left (hal.trans hlr.le))).intervalIntegrable_of_Icc hrb
    have hsplit : ∫ y in a..b, g y =
        (∫ y in a..l, g y) + (∫ y in l..r, g y) + (∫ y in r..b, g y) := by
      rw [intervalIntegral.integral_add_adjacent_intervals hint_al hint_lr,
        intervalIntegral.integral_add_adjacent_intervals
          ((hcont.mono (Icc_subset_Icc_right hrb)).intervalIntegrable_of_Icc (hal.trans hlr.le))
          hint_rb]
    have h1 : 0 ≤ ∫ y in a..l, g y :=
      intervalIntegral.integral_nonneg hal fun y hy ↦ hnn y ⟨hy.1, hy.2.trans (hlr.le.trans hrb)⟩
    have h3 : 0 ≤ ∫ y in r..b, g y :=
      intervalIntegral.integral_nonneg hrb fun y hy ↦ hnn y ⟨(hal.trans hlr.le).trans hy.1, hy.2⟩
    have h2 : (r - l) * (g x / 2) ≤ ∫ y in l..r, g y := by
      have hle := intervalIntegral.integral_mono_on hlr.le intervalIntegrable_const hint_lr
        (fun y hy ↦ (hsub y hy).2)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      exact hle
    have hpos_int : 0 < (r - l) * (g x / 2) := mul_pos (sub_pos.mpr hlr) (half_pos hpos)
    linarith
  · intro hz
    have hcongr : ∫ x in a..b, g x = ∫ _ in a..b, (0 : ℝ) :=
      intervalIntegral.integral_congr fun x hx ↦ hz x (by rwa [uIcc_of_le hab.le] at hx)
    rw [hcongr, intervalIntegral.integral_zero]

/-- **Plateau characterization of enstrophy stationarity**: on a nondegenerate resonant interval
`[v₁, v₂]` (`v₁ < v₂`) with `W ≥ 0`, enstrophy decay stops (`dQ/dt = 0`) if and only if
`W(v, t₀) · (∂_v f(v, t₀))² = 0` everywhere on `[v₁, v₂]`—i.e., `f` has formed a velocity-space
plateau (`∂_v f = 0`) wherever waves are present (`W > 0`). -/
theorem enstrophy_stationary_iff_plateau {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W)
    (hlt : v₁ < v₂)
    (hW_nonneg : ∀ v ∈ Icc v₁ v₂, 0 ≤ W v t₀) :
    deriv (enstrophy f v₁ v₂) t₀ = 0 ↔
      ∀ v ∈ Icc v₁ v₂, W v t₀ * (partialV f v t₀) ^ 2 = 0 := by
  rw [(enstrophy_dissipation_identity h).deriv, neg_eq_zero]
  have hW₀ : ContinuousOn (fun v ↦ W v t₀) (Icc v₁ v₂) :=
    h.hW_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := t₀)))
      (fun v hv ↦ ⟨hv, by constructor <;> linarith [h.hδ]⟩)
  have hcont : ContinuousOn (fun v ↦ qlDiffusion c₀ m W v t₀ * (partialV f v t₀) ^ 2)
      (Icc v₁ v₂) := by
    unfold qlDiffusion
    exact (((continuousOn_const.mul continuousOn_id).mul hW₀).mul (h.hfv_cont.pow 2))
  have hnn : ∀ v ∈ Icc v₁ v₂, 0 ≤ qlDiffusion c₀ m W v t₀ * (partialV f v t₀) ^ 2 := by
    intro v hv
    unfold qlDiffusion
    have hv_pos : 0 < v := lt_of_lt_of_le h.hv₁ hv.1
    have hW0 : 0 ≤ W v t₀ := hW_nonneg v hv
    have hc0 : 0 < c₀ / m := div_pos h.hc₀ h.hm
    positivity
  rw [integral_eq_zero_iff_of_continuousOn_nonneg hlt hcont hnn]
  constructor
  · intro hz v hv
    have hv_pos : 0 < v := lt_of_lt_of_le h.hv₁ hv.1
    have hcoef : (c₀ / m) * v ≠ 0 := mul_ne_zero (div_ne_zero h.hc₀.ne' h.hm.ne') hv_pos.ne'
    have h1 := hz v hv
    unfold qlDiffusion at h1
    have h2 : ((c₀ / m) * v) * (W v t₀ * (partialV f v t₀) ^ 2) = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left hcoef
  · intro hz v hv
    unfold qlDiffusion
    have h1 := hz v hv
    calc c₀ / m * v * W v t₀ * (partialV f v t₀) ^ 2
        = (c₀ / m * v) * (W v t₀ * (partialV f v t₀) ^ 2) := by ring
      _ = 0 := by rw [h1, mul_zero]

/-- **Quasilinear Boltzmann `H`-theorem (entropy production identity)**:
for strictly positive `f`,
`d/dt ∫_{v₁}^{v₂} (-f ln f) dv = ∫_{v₁}^{v₂} (D(v, t) / f(v, t)) (∂_v f(v, t))² dv`. -/
theorem boltzmann_entropy_production_identity {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W)
    (hf_pos : ∀ v ∈ Icc v₁ v₂, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < f v t) :
    HasDerivAt (boltzmannEntropy f v₁ v₂)
      (∫ v in v₁..v₂, qlDiffusion c₀ m W v t₀ / f v t₀ * (partialV f v t₀) ^ 2) t₀ := by
  have hf_ne_box : ∀ p ∈ Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ), f p.1 p.2 ≠ 0 :=
    fun p hp ↦ (hf_pos p.1 hp.1 p.2 hp.2).ne'
  have hlog_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Real.log (f p.1 p.2))
      (Icc v₁ v₂ ×ˢ Icc (t₀ - δ) (t₀ + δ)) :=
    h.hf_cont.log hf_ne_box
  have hd : HasDerivAt (boltzmannEntropy f v₁ v₂)
      (∫ v in v₁..v₂, -(Real.log (f v t₀) + 1) * partialT f v t₀) t₀ := by
    refine hasDerivAt_intervalIntegral_joint
      (F := fun v t ↦ -(f v t * Real.log (f v t)))
      (F' := fun v t ↦ -(Real.log (f v t) + 1) * partialT f v t) h.hv h.hδ
      (h.hf_cont.mul hlog_cont).neg
      (((hlog_cont.add continuousOn_const).neg).mul h.hft_cont) ?_
    intro v hv t ht
    have hpos : 0 < f v t := hf_pos v hv t (Ioo_subset_Icc_self ht)
    have hdf := (h.hf_diffT v hv t ht).hasDerivAt
    have hdl := hdf.log hpos.ne'
    have hmul := (hdf.mul hdl).neg
    convert hmul using 1
    unfold partialT
    field_simp [hpos.ne']
  have ht₀ : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith [h.hδ], by linarith [h.hδ]⟩
  have hf₀_cont : ContinuousOn (fun v ↦ f v t₀) (Icc v₁ v₂) :=
    h.hf_cont.comp (continuousOn_id.prodMk (continuousOn_const (c := t₀)))
      (fun v hv ↦ ⟨hv, ht₀⟩)
  have hf₀_ne : ∀ v ∈ Icc v₁ v₂, f v t₀ ≠ 0 := fun v hv ↦ (hf_pos v hv t₀ ht₀).ne'
  have heq : ∫ v in v₁..v₂, -(Real.log (f v t₀) + 1) * partialT f v t₀ =
      ∫ v in v₁..v₂, qlDiffusion c₀ m W v t₀ / f v t₀ * (partialV f v t₀) ^ 2 := by
    have hcongr : ∫ v in v₁..v₂, -(Real.log (f v t₀) + 1) * partialT f v t₀ =
        ∫ v in v₁..v₂, (-(Real.log (f v t₀) + 1)) * partialV (qlFlux c₀ m f W) v t₀ := by
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le h.hv] at hv
      rw [(h.hpde v hv).1]
    rw [hcongr, integral_weighted_flux_deriv h
      (φ := fun v ↦ -(Real.log (f v t₀) + 1))
      (φ' := fun v ↦ -(partialV f v t₀ / f v t₀))
      ((hf₀_cont.log hf₀_ne).add continuousOn_const).neg
      (h.hfv_cont.div hf₀_cont hf₀_ne).neg ?_]
    · rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun v hv ↦ ?_
      rw [uIcc_of_le h.hv] at hv
      unfold qlFlux
      have hne := hf₀_ne v hv
      field_simp
    · intro v hv
      have hdf := (h.hf_diffV v hv).hasDerivAt
      have hdl := (hdf.log (hf₀_ne v hv)).add_const (1 : ℝ)
      exact hdl.neg
  rwa [heq] at hd

/-- **Boltzmann entropy monotonicity (`H`-theorem)**: for strictly positive `f` and nonnegative
wave energy `W ≥ 0`, `d/dt ∫_{v₁}^{v₂} (-f ln f) dv ≥ 0`. -/
theorem boltzmann_entropy_nondecreasing {c₀ m v₁ v₂ t₀ δ : ℝ} {f W : ℝ → ℝ → ℝ}
    (h : QuasilinearRegularAt c₀ m v₁ v₂ t₀ δ f W)
    (hf_pos : ∀ v ∈ Icc v₁ v₂, ∀ t ∈ Icc (t₀ - δ) (t₀ + δ), 0 < f v t)
    (hW_nonneg : ∀ v ∈ Icc v₁ v₂, 0 ≤ W v t₀) :
    0 ≤ deriv (boltzmannEntropy f v₁ v₂) t₀ := by
  rw [(boltzmann_entropy_production_identity h hf_pos).deriv]
  have ht₀ : t₀ ∈ Icc (t₀ - δ) (t₀ + δ) := ⟨by linarith [h.hδ], by linarith [h.hδ]⟩
  refine intervalIntegral.integral_nonneg h.hv fun v hv ↦ ?_
  unfold qlDiffusion
  have hv_pos : 0 < v := lt_of_lt_of_le h.hv₁ hv.1
  have hW0 : 0 ≤ W v t₀ := hW_nonneg v hv
  have hf0 : 0 < f v t₀ := hf_pos v hv t₀ ht₀
  have hc0 : 0 < c₀ / m := div_pos h.hc₀ h.hm
  positivity

/-- **Stationarity of a velocity-space plateau**: if `f(·, t₀)` is constant on `(v₁, v₂)` and
`(f, W)` solves the quasilinear PDE at an interior point `v₀ ∈ (v₁, v₂)`, then both time
derivatives vanish: `∂_t f(v₀, t₀) = 0` and `∂_t W(v₀, t₀) = 0`. -/
theorem plateau_is_stationary {c₀ m v₁ v₂ v₀ t₀ f_c : ℝ} {f W : ℝ → ℝ → ℝ}
    (hv₀ : v₀ ∈ Ioo v₁ v₂)
    (hplateau : ∀ v ∈ Ioo v₁ v₂, f v t₀ = f_c)
    (hpde : QuasilinearPDE c₀ m f W v₀ t₀) :
    partialV f v₀ t₀ = 0 ∧
    landauGrowthRate c₀ f v₀ t₀ = 0 ∧
    partialT W v₀ t₀ = 0 ∧
    partialT f v₀ t₀ = 0 := by
  have hfv_zero : ∀ v ∈ Ioo v₁ v₂, partialV f v t₀ = 0 := by
    intro v hv
    have hEq : (fun v' ↦ f v' t₀) =ᶠ[𝓝 v] fun _ ↦ f_c := by
      filter_upwards [isOpen_Ioo.mem_nhds hv] with v' hv'
      exact hplateau v' hv'
    unfold partialV
    rw [hEq.deriv_eq, deriv_const]
  have hfv₀ : partialV f v₀ t₀ = 0 := hfv_zero v₀ hv₀
  have hγ : landauGrowthRate c₀ f v₀ t₀ = 0 := by
    unfold landauGrowthRate
    rw [hfv₀, mul_zero]
  have hWt : partialT W v₀ t₀ = 0 := by
    rw [hpde.2, hγ]
    ring
  have hft : partialT f v₀ t₀ = 0 := by
    rw [hpde.1]
    have hEq : (fun v' ↦ qlFlux c₀ m f W v' t₀) =ᶠ[𝓝 v₀] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hv₀] with v' hv'
      unfold qlFlux
      rw [hfv_zero v' hv', mul_zero]
    unfold partialV
    rw [hEq.deriv_eq, deriv_const]
  exact ⟨hfv₀, hγ, hWt, hft⟩

/-! ## Section 4: Exact Plateau Construction from the Quasilinear Invariant -/

/-- Plateau height `f_∞ = (v₂ - v₁)⁻¹ ∫_{v₁}^{v₂} f₀(u) du` determined by particle conservation. -/
noncomputable def plateauHeight (f₀ : ℝ → ℝ) (v₁ v₂ : ℝ) : ℝ :=
  (∫ u in v₁..v₂, f₀ u) / (v₂ - v₁)

/-- Final spectral wave momentum density `P_∞(v) = m ∫_{v₁}^v (f_∞ - f₀(u)) du` obtained by
integrating the quasilinear invariant from infinitesimal initial wave noise. -/
noncomputable def plateauWaveMomentum (m : ℝ) (f₀ : ℝ → ℝ) (v₁ v₂ v : ℝ) : ℝ :=
  m * ∫ u in v₁..v, (plateauHeight f₀ v₁ v₂ - f₀ u)

/-- Final spectral wave energy density `W_∞(v) = m · v · ∫_{v₁}^v (f_∞ - f₀(u)) du` per unit
phase velocity `dv`. -/
noncomputable def plateauWaveEnergy (m : ℝ) (f₀ : ℝ → ℝ) (v₁ v₂ v : ℝ) : ℝ :=
  v * plateauWaveMomentum m f₀ v₁ v₂ v

/-- **Plateau particle-number conservation**: `∫_{v₁}^{v₂} f_∞ dv = ∫_{v₁}^{v₂} f₀(v) dv`. -/
theorem plateau_particle_number_conservation {f₀ : ℝ → ℝ} {v₁ v₂ : ℝ} (hv : v₁ < v₂) :
    ∫ _ in v₁..v₂, plateauHeight f₀ v₁ v₂ = ∫ v in v₁..v₂, f₀ v := by
  rw [intervalIntegral.integral_const, smul_eq_mul]
  unfold plateauHeight
  have hne : v₂ - v₁ ≠ 0 := sub_ne_zero.mpr hv.ne'
  field_simp

/-- **Boundary vanishing of the plateau wave spectrum**: `W_∞(v₁) = 0` and `W_∞(v₂) = 0`
(and likewise for the wave momentum density `P_∞`). -/
theorem plateau_wave_energy_boundary {m : ℝ} {f₀ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv : v₁ < v₂) (hf₀ : ContinuousOn f₀ (Icc v₁ v₂)) :
    plateauWaveMomentum m f₀ v₁ v₂ v₁ = 0 ∧
    plateauWaveMomentum m f₀ v₁ v₂ v₂ = 0 ∧
    plateauWaveEnergy m f₀ v₁ v₂ v₁ = 0 ∧
    plateauWaveEnergy m f₀ v₁ v₂ v₂ = 0 := by
  have hp1 : plateauWaveMomentum m f₀ v₁ v₂ v₁ = 0 := by
    unfold plateauWaveMomentum
    simp
  have hp2 : plateauWaveMomentum m f₀ v₁ v₂ v₂ = 0 := by
    unfold plateauWaveMomentum
    have hint : IntervalIntegrable f₀ volume v₁ v₂ := hf₀.intervalIntegrable_of_Icc hv.le
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      plateau_particle_number_conservation hv, sub_self, mul_zero]
  refine ⟨hp1, hp2, ?_, ?_⟩
  · unfold plateauWaveEnergy; rw [hp1, mul_zero]
  · unfold plateauWaveEnergy; rw [hp2, mul_zero]

/-- **Plateau quasilinear invariant identity**: at every interior point `v ∈ (v₁, v₂)` with
`v ≠ 0` and `m ≠ 0`, the plateau state `(f_∞, W_∞)` satisfies the exact invariant relation
`f_∞ - d/dv (W_∞(v) / (m v)) = f₀(v)`. -/
theorem plateau_invariant_identity {m : ℝ} {f₀ : ℝ → ℝ} {v₁ v₂ v : ℝ}
    (hm : m ≠ 0) (hv_int : v ∈ Ioo v₁ v₂) (hv_ne : v ≠ 0)
    (hf₀ : ContinuousOn f₀ (Icc v₁ v₂)) :
    HasDerivAt (fun v' ↦ plateauWaveEnergy m f₀ v₁ v₂ v' / (m * v'))
      (plateauHeight f₀ v₁ v₂ - f₀ v) v ∧
    plateauHeight f₀ v₁ v₂ -
      deriv (fun v' ↦ plateauWaveEnergy m f₀ v₁ v₂ v' / (m * v')) v = f₀ v := by
  have hv₁₂ : v₁ ≤ v₂ := le_of_lt (lt_trans hv_int.1 hv_int.2)
  have hsub : ∀ᶠ v' in 𝓝 v,
      plateauWaveEnergy m f₀ v₁ v₂ v' / (m * v') =
        ∫ u in v₁..v', (plateauHeight f₀ v₁ v₂ - f₀ u) := by
    filter_upwards [eventually_ne_nhds hv_ne] with v' hv'
    unfold plateauWaveEnergy plateauWaveMomentum
    field_simp
  have hcont_g : ContinuousOn (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) (Icc v₁ v₂) :=
    continuousOn_const.sub hf₀
  have hIoo : Ioo v₁ v₂ ∈ 𝓝 v := isOpen_Ioo.mem_nhds hv_int
  have hmeas : StronglyMeasurableAtFilter (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) (𝓝 v) volume :=
    (hcont_g.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv_int
  have hint : IntervalIntegrable (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) volume v₁ v :=
    (hcont_g.mono (Icc_subset_Icc_right hv_int.2.le)).intervalIntegrable_of_Icc hv_int.1.le
  have hcontAt : ContinuousAt (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) v :=
    hcont_g.continuousAt (Icc_mem_nhds hv_int.1 hv_int.2)
  have hftc : HasDerivAt (fun v' ↦ ∫ u in v₁..v', (plateauHeight f₀ v₁ v₂ - f₀ u))
      (plateauHeight f₀ v₁ v₂ - f₀ v) v :=
    intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt
  have hd : HasDerivAt (fun v' ↦ plateauWaveEnergy m f₀ v₁ v₂ v' / (m * v'))
      (plateauHeight f₀ v₁ v₂ - f₀ v) v :=
    hftc.congr_of_eventuallyEq hsub
  refine ⟨hd, ?_⟩
  rw [hd.deriv]
  ring

private lemma plateau_integral_hasDerivWithinAt {f₀ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv : v₁ ≤ v₂) (hf₀ : ContinuousOn f₀ (Icc v₁ v₂)) :
    ContinuousOn (fun v ↦ ∫ u in v₁..v, (plateauHeight f₀ v₁ v₂ - f₀ u)) (Icc v₁ v₂) ∧
    ∀ v ∈ Ioo v₁ v₂, HasDerivAt (fun v' ↦ ∫ u in v₁..v', (plateauHeight f₀ v₁ v₂ - f₀ u))
      (plateauHeight f₀ v₁ v₂ - f₀ v) v := by
  have hcont_g : ContinuousOn (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) (Icc v₁ v₂) :=
    continuousOn_const.sub hf₀
  constructor
  · have hint : IntegrableOn (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) (uIcc v₁ v₂) volume := by
      rw [uIcc_of_le hv]
      exact hcont_g.integrableOn_Icc
    intro v hv'
    refine (intervalIntegral.continuousOn_primitive_interval (a := v₁) (b := v₂) hint).mono
      (by rw [uIcc_of_le hv]) v hv'
  · intro v hv'
    have hmeas : StronglyMeasurableAtFilter (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u)
        (𝓝 v) volume :=
      (hcont_g.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo v hv'
    have hint : IntervalIntegrable (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) volume v₁ v :=
      (hcont_g.mono (Icc_subset_Icc_right hv'.2.le)).intervalIntegrable_of_Icc hv'.1.le
    have hcontAt : ContinuousAt (fun u ↦ plateauHeight f₀ v₁ v₂ - f₀ u) v :=
      hcont_g.continuousAt (Icc_mem_nhds hv'.1 hv'.2)
    exact intervalIntegral.integral_hasDerivAt_right hint hmeas hcontAt

/-- **Exact momentum conservation of the plateau state**:
`∫_{v₁}^{v₂} m v f_∞ dv + ∫_{v₁}^{v₂} P_∞(v) dv = ∫_{v₁}^{v₂} m v f₀(v) dv`
(where `P_∞(v) = W_∞(v) / v` for `v ≠ 0`). -/
theorem plateau_momentum_conservation {m : ℝ} {f₀ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv : v₁ < v₂) (hf₀ : ContinuousOn f₀ (Icc v₁ v₂)) :
    (∫ v in v₁..v₂, m * v * plateauHeight f₀ v₁ v₂) +
      (∫ v in v₁..v₂, plateauWaveMomentum m f₀ v₁ v₂ v) =
    ∫ v in v₁..v₂, m * v * f₀ v := by
  set G : ℝ → ℝ := fun v ↦ ∫ u in v₁..v, (plateauHeight f₀ v₁ v₂ - f₀ u)
  obtain ⟨hG_cont, hG_deriv⟩ := plateau_integral_hasDerivWithinAt hv.le hf₀
  have hG1 : G v₁ = 0 := by simp [G]
  have hG2 : G v₂ = 0 := by
    have hint : IntervalIntegrable f₀ volume v₁ v₂ := hf₀.intervalIntegrable_of_Icc hv.le
    simp only [G]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      plateau_particle_number_conservation hv, sub_self]
  have hprod_cont : ContinuousOn (fun v ↦ m * v * G v) (Icc v₁ v₂) :=
    (continuousOn_const.mul continuousOn_id).mul hG_cont
  have hprod_deriv : ∀ v ∈ Ioo v₁ v₂,
      HasDerivAt (fun v' ↦ m * v' * G v')
        (m * G v + m * v * (plateauHeight f₀ v₁ v₂ - f₀ v)) v := by
    intro v hv'
    have h1 : HasDerivAt (fun v' ↦ m * v') m v := by
      simpa using (hasDerivAt_id v).const_mul m
    exact h1.mul (hG_deriv v hv')
  have hint_P : IntervalIntegrable (fun v ↦ m * G v) volume v₁ v₂ :=
    (continuousOn_const.mul hG_cont).intervalIntegrable_of_Icc hv.le
  have hint_df : IntervalIntegrable
      (fun v ↦ m * v * (plateauHeight f₀ v₁ v₂ - f₀ v)) volume v₁ v₂ :=
    ((continuousOn_const.mul continuousOn_id).mul
      (continuousOn_const.sub hf₀)).intervalIntegrable_of_Icc hv.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.le hprod_cont hprod_deriv
    (hint_P.add hint_df)
  rw [hG1, hG2, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint_P hint_df] at hftc
  have hsplit : ∫ v in v₁..v₂, m * v * (plateauHeight f₀ v₁ v₂ - f₀ v) =
      (∫ v in v₁..v₂, m * v * plateauHeight f₀ v₁ v₂) - (∫ v in v₁..v₂, m * v * f₀ v) := by
    have h1 : IntervalIntegrable (fun v ↦ m * v * plateauHeight f₀ v₁ v₂) volume v₁ v₂ :=
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const).intervalIntegrable_of_Icc
        hv.le
    have h2 : IntervalIntegrable (fun v ↦ m * v * f₀ v) volume v₁ v₂ :=
      ((continuousOn_const.mul continuousOn_id).mul hf₀).intervalIntegrable_of_Icc hv.le
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun v _ ↦ by ring
  rw [hsplit] at hftc
  have hP : ∫ v in v₁..v₂, plateauWaveMomentum m f₀ v₁ v₂ v = ∫ v in v₁..v₂, m * G v := rfl
  rw [hP]
  linarith

/-- **Exact momentum conservation in wave-energy form** on a strictly positive velocity interval
`0 < v₁ < v₂`:
`∫_{v₁}^{v₂} m v f_∞ dv + ∫_{v₁}^{v₂} (W_∞(v) / v) dv = ∫_{v₁}^{v₂} m v f₀(v) dv`. -/
theorem plateau_momentum_conservation_pos {m : ℝ} {f₀ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv₁ : 0 < v₁) (hv : v₁ < v₂) (hf₀ : ContinuousOn f₀ (Icc v₁ v₂)) :
    (∫ v in v₁..v₂, m * v * plateauHeight f₀ v₁ v₂) +
      (∫ v in v₁..v₂, plateauWaveEnergy m f₀ v₁ v₂ v / v) =
    ∫ v in v₁..v₂, m * v * f₀ v := by
  have heq : ∫ v in v₁..v₂, plateauWaveEnergy m f₀ v₁ v₂ v / v =
      ∫ v in v₁..v₂, plateauWaveMomentum m f₀ v₁ v₂ v := by
    refine intervalIntegral.integral_congr fun v hv' ↦ ?_
    rw [uIcc_of_le hv.le] at hv'
    have hv0 : v ≠ 0 := ne_of_gt (lt_of_lt_of_le hv₁ hv'.1)
    unfold plateauWaveEnergy
    field_simp
  rw [heq]
  exact plateau_momentum_conservation hv hf₀

/-- **Exact energy conservation of the plateau state**:
`∫_{v₁}^{v₂} (1/2) m v² f_∞ dv + ∫_{v₁}^{v₂} W_∞(v) dv = ∫_{v₁}^{v₂} (1/2) m v² f₀(v) dv`. -/
theorem plateau_energy_conservation {m : ℝ} {f₀ : ℝ → ℝ} {v₁ v₂ : ℝ}
    (hv : v₁ < v₂) (hf₀ : ContinuousOn f₀ (Icc v₁ v₂)) :
    (∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * plateauHeight f₀ v₁ v₂) +
      (∫ v in v₁..v₂, plateauWaveEnergy m f₀ v₁ v₂ v) =
    ∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * f₀ v := by
  set G : ℝ → ℝ := fun v ↦ ∫ u in v₁..v, (plateauHeight f₀ v₁ v₂ - f₀ u)
  obtain ⟨hG_cont, hG_deriv⟩ := plateau_integral_hasDerivWithinAt hv.le hf₀
  have hG1 : G v₁ = 0 := by simp [G]
  have hG2 : G v₂ = 0 := by
    have hint : IntervalIntegrable f₀ volume v₁ v₂ := hf₀.intervalIntegrable_of_Icc hv.le
    simp only [G]
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
      plateau_particle_number_conservation hv, sub_self]
  have hprod_cont : ContinuousOn (fun v ↦ (1 / 2) * m * v ^ 2 * G v) (Icc v₁ v₂) :=
    (continuousOn_const.mul (continuousOn_id.pow 2)).mul hG_cont
  have hprod_deriv : ∀ v ∈ Ioo v₁ v₂,
      HasDerivAt (fun v' ↦ (1 / 2) * m * v' ^ 2 * G v')
        (v * (m * G v) + (1 / 2) * m * v ^ 2 * (plateauHeight f₀ v₁ v₂ - f₀ v)) v := by
    intro v hv'
    have h1 : HasDerivAt (fun v' ↦ (1 / 2) * m * v' ^ 2) (m * v) v := by
      have hd := (hasDerivAt_pow 2 v).const_mul ((1 / 2) * m)
      convert hd using 1
      ring
    have hm := h1.mul (hG_deriv v hv')
    convert hm using 1
    ring
  have hint_W : IntervalIntegrable (fun v ↦ v * (m * G v)) volume v₁ v₂ :=
    (continuousOn_id.mul (continuousOn_const.mul hG_cont)).intervalIntegrable_of_Icc hv.le
  have hint_df : IntervalIntegrable
      (fun v ↦ (1 / 2) * m * v ^ 2 * (plateauHeight f₀ v₁ v₂ - f₀ v)) volume v₁ v₂ :=
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
      (continuousOn_const.sub hf₀)).intervalIntegrable_of_Icc hv.le
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hv.le hprod_cont hprod_deriv
    (hint_W.add hint_df)
  rw [hG1, hG2, mul_zero, mul_zero, sub_self,
    intervalIntegral.integral_add hint_W hint_df] at hftc
  have hsplit : ∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * (plateauHeight f₀ v₁ v₂ - f₀ v) =
      (∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * plateauHeight f₀ v₁ v₂) -
      (∫ v in v₁..v₂, (1 / 2) * m * v ^ 2 * f₀ v) := by
    have h1 : IntervalIntegrable
        (fun v ↦ (1 / 2) * m * v ^ 2 * plateauHeight f₀ v₁ v₂) volume v₁ v₂ :=
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul
        continuousOn_const).intervalIntegrable_of_Icc hv.le
    have h2 : IntervalIntegrable (fun v ↦ (1 / 2) * m * v ^ 2 * f₀ v) volume v₁ v₂ :=
      ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hf₀).intervalIntegrable_of_Icc hv.le
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun v _ ↦ by ring
  rw [hsplit] at hftc
  have hW : ∫ v in v₁..v₂, plateauWaveEnergy m f₀ v₁ v₂ v =
      ∫ v in v₁..v₂, v * (m * G v) := rfl
  rw [hW]
  linarith

/-- **Positivity of generated wave energy for a bump-on-tail instability**:
if `0 ≤ v₁ < v₂`, `m > 0`, and the initial distribution `f₀` is continuous and strictly increasing
on `[v₁, v₂]` (the bump-on-tail instability region `∂_v f₀ > 0`), then the final plateau spectral
wave energy is strictly positive at every interior velocity `v ∈ (v₁, v₂)`: `W_∞(v) > 0`. -/
theorem plateau_wave_energy_pos_of_strictMono {m : ℝ} {f₀ : ℝ → ℝ} {v₁ v₂ v : ℝ}
    (hm : 0 < m) (hv₁ : 0 ≤ v₁) (hv : v ∈ Ioo v₁ v₂)
    (hf₀_cont : ContinuousOn f₀ (Icc v₁ v₂))
    (hf₀_mono : StrictMonoOn f₀ (Icc v₁ v₂)) :
    0 < plateauWaveEnergy m f₀ v₁ v₂ v := by
  have hv₁₂ : v₁ < v₂ := lt_trans hv.1 hv.2
  have hv_pos : 0 < v := lt_of_le_of_lt hv₁ hv.1
  have hcont1 : ContinuousOn (fun u ↦ f₀ v - f₀ u) (Icc v₁ v) :=
    continuousOn_const.sub (hf₀_cont.mono (Icc_subset_Icc_right hv.2.le))
  have hnn1 : ∀ u ∈ Icc v₁ v, 0 ≤ f₀ v - f₀ u := fun u hu ↦
    sub_nonneg.mpr (hf₀_mono.monotoneOn ⟨hu.1, hu.2.trans hv.2.le⟩ ⟨hv.1.le, hv.2.le⟩ hu.2)
  have hpos1 : 0 < ∫ u in v₁..v, (f₀ v - f₀ u) := by
    have hge : 0 ≤ ∫ u in v₁..v, (f₀ v - f₀ u) := intervalIntegral.integral_nonneg hv.1.le hnn1
    refine lt_of_le_of_ne hge (Ne.symm ?_)
    intro hz
    have hall := (integral_eq_zero_iff_of_continuousOn_nonneg hv.1 hcont1 hnn1).mp hz
    have h1 := hall v₁ (left_mem_Icc.mpr hv.1.le)
    have hlt : f₀ v₁ < f₀ v := hf₀_mono (left_mem_Icc.mpr hv₁₂.le) ⟨hv.1.le, hv.2.le⟩ hv.1
    linarith
  have hcont2 : ContinuousOn (fun u ↦ f₀ u - f₀ v) (Icc v v₂) :=
    (hf₀_cont.mono (Icc_subset_Icc_left hv.1.le)).sub continuousOn_const
  have hnn2 : ∀ u ∈ Icc v v₂, 0 ≤ f₀ u - f₀ v := fun u hu ↦
    sub_nonneg.mpr (hf₀_mono.monotoneOn ⟨hv.1.le, hv.2.le⟩ ⟨hv.1.le.trans hu.1, hu.2⟩ hu.1)
  have hpos2 : 0 < ∫ u in v..v₂, (f₀ u - f₀ v) := by
    have hge : 0 ≤ ∫ u in v..v₂, (f₀ u - f₀ v) := intervalIntegral.integral_nonneg hv.2.le hnn2
    refine lt_of_le_of_ne hge (Ne.symm ?_)
    intro hz
    have hall := (integral_eq_zero_iff_of_continuousOn_nonneg hv.2 hcont2 hnn2).mp hz
    have h2 := hall v₂ (right_mem_Icc.mpr hv.2.le)
    have hlt : f₀ v < f₀ v₂ := hf₀_mono ⟨hv.1.le, hv.2.le⟩ (right_mem_Icc.mpr hv₁₂.le) hv.2
    linarith
  have hint1 : IntervalIntegrable f₀ volume v₁ v :=
    (hf₀_cont.mono (Icc_subset_Icc_right hv.2.le)).intervalIntegrable_of_Icc hv.1.le
  have hint2 : IntervalIntegrable f₀ volume v v₂ :=
    (hf₀_cont.mono (Icc_subset_Icc_left hv.1.le)).intervalIntegrable_of_Icc hv.2.le
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint1,
    intervalIntegral.integral_const, smul_eq_mul] at hpos1
  rw [intervalIntegral.integral_sub hint2 intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul] at hpos2
  have hA1 : (∫ u in v₁..v, f₀ u) / (v - v₁) < f₀ v := by
    rw [div_lt_iff₀ (sub_pos.mpr hv.1)]
    linarith
  have hA2 : f₀ v < (∫ u in v..v₂, f₀ u) / (v₂ - v) := by
    rw [lt_div_iff₀ (sub_pos.mpr hv.2)]
    linarith
  have hA12 : (∫ u in v₁..v, f₀ u) / (v - v₁) < (∫ u in v..v₂, f₀ u) / (v₂ - v) :=
    lt_trans hA1 hA2
  have htot : ∫ u in v₁..v₂, f₀ u = (∫ u in v₁..v, f₀ u) + (∫ u in v..v₂, f₀ u) :=
    (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
  have hG_pos : 0 < ∫ u in v₁..v, (plateauHeight f₀ v₁ v₂ - f₀ u) := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint1,
      intervalIntegral.integral_const, smul_eq_mul]
    unfold plateauHeight
    rw [htot]
    have hd1 : 0 < v - v₁ := sub_pos.mpr hv.1
    have hd2 : 0 < v₂ - v := sub_pos.mpr hv.2
    have hd12 : 0 < v₂ - v₁ := sub_pos.mpr hv₁₂
    have hdiff : (v - v₁) * (((∫ u in v₁..v, f₀ u) + (∫ u in v..v₂, f₀ u)) / (v₂ - v₁)) -
        (∫ u in v₁..v, f₀ u) =
        ((v - v₁) * (v₂ - v) / (v₂ - v₁)) *
          ((∫ u in v..v₂, f₀ u) / (v₂ - v) - (∫ u in v₁..v, f₀ u) / (v - v₁)) := by
      field_simp
      ring
    rw [hdiff]
    exact mul_pos (div_pos (mul_pos hd1 hd2) hd12) (sub_pos.mpr hA12)
  unfold plateauWaveEnergy plateauWaveMomentum
  exact mul_pos hv_pos (mul_pos hm hG_pos)

/-! ## Section 5: Exact Energy Partitions (Linear Ramp & Cold-Beam 2/3–1/3 Relaxation) -/

/-- Normalized power-law bump-on-tail distribution on `[0, v_b]`:
`f_n(v) = n_b · ((n + 1) / v_b^(n + 1)) · v^n`, which has total density `∫_0^{v_b} f_n = n_b`,
is strictly increasing for `n ≥ 1`, equals a linear ramp at `n = 1`, and concentrates into a
cold beam at `v = v_b` as `n → ∞`. -/
noncomputable def powerBeam (n_b v_b : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  n_b * ((n + 1 : ℝ) / v_b ^ (n + 1)) * v ^ n

private lemma integral_pow_zero_to (v : ℝ) (k : ℕ) :
    ∫ u in (0 : ℝ)..v, u ^ k = v ^ (k + 1) / (k + 1 : ℝ) := by
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hd : ∀ x ∈ uIcc (0 : ℝ) v, HasDerivAt (fun u ↦ u ^ (k + 1) / (k + 1 : ℝ)) (x ^ k) x := by
    intro x _
    have h1 := (hasDerivAt_pow (k + 1) x).div_const (k + 1 : ℝ)
    convert h1 using 1
    push_cast
    field_simp
  have hint : IntervalIntegrable (fun u : ℝ ↦ u ^ k) volume 0 v :=
    (continuous_pow k).intervalIntegrable 0 v
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, zero_pow (Nat.succ_ne_zero k),
    zero_div, sub_zero]

/-- Total particle number and plateau height of `powerBeam`:
`∫_0^{v_b} f_n(v) dv = n_b` and `f_∞ = n_b / v_b`. -/
theorem powerBeam_plateau_height {n_b v_b : ℝ} (hv : 0 < v_b) (n : ℕ) :
    (∫ u in (0 : ℝ)..v_b, powerBeam n_b v_b n u) = n_b ∧
    plateauHeight (powerBeam n_b v_b n) 0 v_b = n_b / v_b := by
  have hint : ∫ u in (0 : ℝ)..v_b, powerBeam n_b v_b n u = n_b := by
    unfold powerBeam
    rw [intervalIntegral.integral_const_mul, integral_pow_zero_to]
    have hvp : v_b ^ (n + 1) ≠ 0 := pow_ne_zero _ hv.ne'
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp
  refine ⟨hint, ?_⟩
  unfold plateauHeight
  rw [hint, sub_zero]

/-- **Exact plateau wave energy spectrum of a power-law beam**:
`W_∞(v) = m · n_b · (v² / v_b) · (1 - (v / v_b)^n)`. -/
theorem powerBeam_plateau_wave_energy {m n_b v_b : ℝ} (hv : 0 < v_b) (n : ℕ) (v : ℝ) :
    plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v =
      m * n_b * (v ^ 2 / v_b) * (1 - (v / v_b) ^ n) := by
  unfold plateauWaveEnergy plateauWaveMomentum
  rw [(powerBeam_plateau_height hv n).2]
  have hint : IntervalIntegrable (powerBeam n_b v_b n) volume 0 v :=
    (by unfold powerBeam; fun_prop : Continuous (powerBeam n_b v_b n)).intervalIntegrable 0 v
  rw [intervalIntegral.integral_sub intervalIntegrable_const hint,
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  unfold powerBeam
  rw [intervalIntegral.integral_const_mul, integral_pow_zero_to]
  have hvp : v_b ^ (n + 1) ≠ 0 := pow_ne_zero _ hv.ne'
  have hv0 : v_b ≠ 0 := hv.ne'
  have hn : (n + 1 : ℝ) ≠ 0 := by positivity
  rw [div_pow, pow_succ]
  field_simp
  ring

/-- **Cold-beam spectral limit (`W_∞(v) → m n_b v² / v_b`)**: for every `v ∈ [0, v_b)`, the
plateau spectral wave energy density converges to the quadratic Vedenov–Velikhov–Sagdeev
cold-beam spectrum `m n_b v² / v_b` (corresponding to `ε_k ∝ v⁴ ∝ k⁻⁴`) as `n → ∞`. -/
theorem powerBeam_wave_spectrum_limit {m n_b v_b v : ℝ}
    (hv_nonneg : 0 ≤ v) (hv_lt : v < v_b) :
    Tendsto (fun n : ℕ ↦ plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v)
      atTop (𝓝 (m * n_b * (v ^ 2 / v_b))) := by
  have hv_pos : 0 < v_b := lt_of_le_of_lt hv_nonneg hv_lt
  have hcongr : (fun n : ℕ ↦ plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v) =
      fun n : ℕ ↦ m * n_b * (v ^ 2 / v_b) * (1 - (v / v_b) ^ n) :=
    funext fun n ↦ powerBeam_plateau_wave_energy hv_pos n v
  rw [hcongr]
  have hr_nonneg : 0 ≤ v / v_b := div_nonneg hv_nonneg hv_pos.le
  have hr_lt : v / v_b < 1 := (div_lt_one hv_pos).mpr hv_lt
  have hpow : Tendsto (fun n : ℕ ↦ (v / v_b) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt
  have hlim : Tendsto (fun n : ℕ ↦ m * n_b * (v ^ 2 / v_b) * (1 - (v / v_b) ^ n))
      atTop (𝓝 (m * n_b * (v ^ 2 / v_b) * (1 - 0))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.sub hpow)
  simpa using hlim

/-- **Exact finite-`n` energy budget and wave/particle energy fractions** for `powerBeam`:
- Initial kinetic energy `E₀(n) = (1/2) m n_b v_b² · (n + 1) / (n + 3)`,
- Final plateau particle energy `E_p,∞ = (1/6) m n_b v_b²`,
- Total generated wave energy `E_w,∞(n) = (1/2) m n_b v_b² · (2n) / (3 (n + 3))`,
- Wave energy fraction `E_w,∞(n) / E₀(n) = 2n / (3 (n + 1))`,
- Remaining particle energy fraction `E_p,∞ / E₀(n) = (n + 3) / (3 (n + 1))`. -/
theorem powerBeam_energy_fractions {m n_b v_b : ℝ}
    (hm : 0 < m) (hn_b : 0 < n_b) (hv : 0 < v_b) (n : ℕ) :
    let E₀ := ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v
    let E_p := ∫ v in (0 : ℝ)..v_b,
      (1 / 2) * m * v ^ 2 * plateauHeight (powerBeam n_b v_b n) 0 v_b
    let E_w := ∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v
    E₀ = (1 / 2) * m * n_b * v_b ^ 2 * ((n + 1 : ℝ) / (n + 3 : ℝ)) ∧
    E_p = (1 / 6) * m * n_b * v_b ^ 2 ∧
    E_w = (1 / 2) * m * n_b * v_b ^ 2 * (2 * (n : ℝ) / (3 * (n + 3 : ℝ))) ∧
    E_w / E₀ = 2 * (n : ℝ) / (3 * (n + 1 : ℝ)) ∧
    E_p / E₀ = (n + 3 : ℝ) / (3 * (n + 1 : ℝ)) := by
  dsimp only
  have hE₀ : ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v =
      (1 / 2) * m * n_b * v_b ^ 2 * ((n + 1 : ℝ) / (n + 3 : ℝ)) := by
    have hrewrite : (fun v ↦ (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v) =
        fun v ↦ ((1 / 2) * m * n_b * ((n + 1 : ℝ) / v_b ^ (n + 1))) * v ^ (n + 2) := by
      ext v; unfold powerBeam; rw [pow_add]; ring
    rw [hrewrite, intervalIntegral.integral_const_mul, integral_pow_zero_to]
    have hvp : v_b ^ (n + 1) ≠ 0 := pow_ne_zero _ hv.ne'
    have hn3 : (n + 3 : ℝ) ≠ 0 := by positivity
    have hpow3 : v_b ^ (n + 2 + 1) = v_b ^ (n + 1) * v_b ^ 2 := by
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, pow_add]
    rw [hpow3]
    push_cast
    field_simp
    ring
  have hEp : ∫ v in (0 : ℝ)..v_b,
      (1 / 2) * m * v ^ 2 * plateauHeight (powerBeam n_b v_b n) 0 v_b =
      (1 / 6) * m * n_b * v_b ^ 2 := by
    rw [(powerBeam_plateau_height hv n).2]
    have hrewrite : (fun v ↦ (1 / 2) * m * v ^ 2 * (n_b / v_b)) =
        fun v ↦ ((1 / 2) * m * (n_b / v_b)) * v ^ 2 := by
      ext v; ring
    rw [hrewrite, intervalIntegral.integral_const_mul, integral_pow_zero_to]
    have hv0 : v_b ≠ 0 := hv.ne'
    field_simp
    ring
  have hcons := plateau_energy_conservation (m := m) (f₀ := powerBeam n_b v_b n) hv
    (by unfold powerBeam; fun_prop : Continuous (powerBeam n_b v_b n)).continuousOn
  have hEw : ∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v =
      (1 / 2) * m * n_b * v_b ^ 2 * (2 * (n : ℝ) / (3 * (n + 3 : ℝ))) := by
    have hsub : ∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v =
        (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v) -
        (∫ v in (0 : ℝ)..v_b,
          (1 / 2) * m * v ^ 2 * plateauHeight (powerBeam n_b v_b n) 0 v_b) := by linarith
    rw [hsub, hE₀, hEp]
    have hn3 : (n + 3 : ℝ) ≠ 0 := by positivity
    field_simp
    ring
  refine ⟨hE₀, hEp, hEw, ?_, ?_⟩
  · rw [hEw, hE₀]
    have hm0 : m ≠ 0 := hm.ne'
    have hnb0 : n_b ≠ 0 := hn_b.ne'
    have hv0 : v_b ≠ 0 := hv.ne'
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn3 : (n + 3 : ℝ) ≠ 0 := by positivity
    field_simp
  · rw [hEp, hE₀]
    have hm0 : m ≠ 0 := hm.ne'
    have hnb0 : n_b ≠ 0 := hn_b.ne'
    have hv0 : v_b ≠ 0 := hv.ne'
    have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
    have hn3 : (n + 3 : ℝ) ≠ 0 := by positivity
    field_simp
    ring

/-- **Linear ramp energy partition**: for `f₀(v) = a · v` on `[0, v₂]` (`a > 0, v₂ > 0, m > 0`),
the plateau wave spectrum is `W_∞(v) = (1/2) m a v² (v₂ - v)`, exactly `1/3` of the initial
kinetic energy goes into Langmuir waves, and `2/3` remains in the flattened particles. -/
theorem linearRamp_energy_partition {m a v₂ : ℝ} (hm : 0 < m) (ha : 0 < a) (hv : 0 < v₂) :
    let f₀ : ℝ → ℝ := fun v ↦ a * v
    let E₀ := ∫ v in (0 : ℝ)..v₂, (1 / 2) * m * v ^ 2 * f₀ v
    let E_p := ∫ v in (0 : ℝ)..v₂, (1 / 2) * m * v ^ 2 * plateauHeight f₀ 0 v₂
    let E_w := ∫ v in (0 : ℝ)..v₂, plateauWaveEnergy m f₀ 0 v₂ v
    (∀ v, plateauWaveEnergy m f₀ 0 v₂ v = (1 / 2) * m * a * v ^ 2 * (v₂ - v)) ∧
    E_w / E₀ = 1 / 3 ∧
    E_p / E₀ = 2 / 3 := by
  dsimp only
  set n_b := a * v₂ ^ 2 / 2
  have hn_b : 0 < n_b := by positivity
  have hfn : (fun v ↦ a * v) = powerBeam n_b v₂ 1 := by
    ext v
    unfold powerBeam
    simp only [n_b, Nat.cast_one, pow_one]
    have hv0 : v₂ ≠ 0 := hv.ne'
    field_simp
    ring
  have hfn_pt : ∀ v, a * v = powerBeam n_b v₂ 1 v := fun v ↦ congrFun hfn v
  have hfrac := powerBeam_energy_fractions hm hn_b hv 1
  refine ⟨fun v ↦ ?_, ?_, ?_⟩
  · rw [hfn, powerBeam_plateau_wave_energy hv 1 v]
    simp only [n_b, pow_one]
    have hv0 : v₂ ≠ 0 := hv.ne'
    field_simp
  · rw [hfn]
    simp_rw [hfn_pt]
    rw [hfrac.2.2.2.1]
    norm_num
  · rw [hfn]
    simp_rw [hfn_pt]
    rw [hfrac.2.2.2.2]
    norm_num

/-- **Cold-beam 2/3–1/3 energy partition limit** (Vedenov–Velikhov–Sagdeev):
as a bump-on-tail beam concentrates near `v_b` (`n → ∞`), the fraction of initial beam kinetic
energy converted into Langmuir waves tends to `2/3` and the fraction remaining in particles
tends to `1/3` (with `E₀(n) → (1/2) m n_b v_b²`, `E_w,∞(n) → (1/3) m n_b v_b²`, and
`E_p,∞ = (1/6) m n_b v_b²`). -/
theorem coldBeam_two_thirds_energy_limit {m n_b v_b : ℝ}
    (hm : 0 < m) (hn_b : 0 < n_b) (hv : 0 < v_b) :
    Tendsto
      (fun n : ℕ ↦
        (∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v) /
        (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v))
      atTop (𝓝 (2 / 3 : ℝ)) ∧
    Tendsto
      (fun n : ℕ ↦
        (∫ v in (0 : ℝ)..v_b,
          (1 / 2) * m * v ^ 2 * plateauHeight (powerBeam n_b v_b n) 0 v_b) /
        (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v))
      atTop (𝓝 (1 / 3 : ℝ)) := by
  have hinv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  constructor
  · have hEq : (fun n : ℕ ↦
        (∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m (powerBeam n_b v_b n) 0 v_b v) /
        (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v)) =
        fun n : ℕ ↦ (2 / 3 : ℝ) * (1 - 1 / ((n : ℝ) + 1)) := by
      ext n
      rw [(powerBeam_energy_fractions hm hn_b hv n).2.2.2.1]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hEq]
    have hlim : Tendsto (fun n : ℕ ↦ (2 / 3 : ℝ) * (1 - 1 / ((n : ℝ) + 1)))
        atTop (𝓝 ((2 / 3 : ℝ) * (1 - 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.sub hinv)
    simpa using hlim
  · have hEq : (fun n : ℕ ↦
        (∫ v in (0 : ℝ)..v_b,
          (1 / 2) * m * v ^ 2 * plateauHeight (powerBeam n_b v_b n) 0 v_b) /
        (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * powerBeam n_b v_b n v)) =
        fun n : ℕ ↦ (1 / 3 : ℝ) * (1 + 2 * (1 / ((n : ℝ) + 1))) := by
      ext n
      rw [(powerBeam_energy_fractions hm hn_b hv n).2.2.2.2]
      have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [hEq]
    have hlim : Tendsto (fun n : ℕ ↦ (1 / 3 : ℝ) * (1 + 2 * (1 / ((n : ℝ) + 1))))
        atTop (𝓝 ((1 / 3 : ℝ) * (1 + 2 * 0))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
    simpa using hlim

/-- **Shape-independent narrow-beam energy partition bounds**:
for *any* continuous nonnegative beam distribution `f₀` on `[0, v_b]` supported in
`[v_b - ε, v_b]` (`0 < ε < v_b`) with total density `n_b = ∫_0^{v_b} f₀ > 0`, the plateau
particle energy is `E_p,∞ = (1/6) m n_b v_b²`, and the wave energy fraction satisfies
`1 - v_b² / (3 (v_b - ε)²) ≤ E_w,∞ / E₀ ≤ 2/3`, pinching `E_w,∞ / E₀ → 2/3` as `ε → 0⁺`
independently of the beam shape. -/
theorem narrowBeam_energy_partition_bounds {m v_b ε : ℝ} {f₀ : ℝ → ℝ}
    (hm : 0 < m) (hε_pos : 0 < ε) (hε_lt : ε < v_b)
    (hf₀_cont : ContinuousOn f₀ (Icc 0 v_b))
    (hf₀_nn : ∀ v ∈ Icc 0 v_b, 0 ≤ f₀ v)
    (hsupp : ∀ v ∈ Icc 0 (v_b - ε), f₀ v = 0)
    (hnb_pos : 0 < ∫ v in (0 : ℝ)..v_b, f₀ v) :
    let E₀ := ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v
    let E_p := ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * plateauHeight f₀ 0 v_b
    let E_w := ∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m f₀ 0 v_b v
    1 - v_b ^ 2 / (3 * (v_b - ε) ^ 2) ≤ E_w / E₀ ∧
    E_w / E₀ ≤ 2 / 3 ∧
    1 / 3 ≤ E_p / E₀ ∧
    E_p / E₀ ≤ v_b ^ 2 / (3 * (v_b - ε) ^ 2) := by
  dsimp only
  set n_b := ∫ v in (0 : ℝ)..v_b, f₀ v
  have hv_pos : 0 < v_b := lt_trans hε_pos hε_lt
  have hve_pos : 0 < v_b - ε := sub_pos.mpr hε_lt
  have hint_f₀ : IntervalIntegrable f₀ volume 0 v_b := hf₀_cont.intervalIntegrable_of_Icc hv_pos.le
  have hint_E₀ : IntervalIntegrable (fun v ↦ (1 / 2) * m * v ^ 2 * f₀ v) volume 0 v_b :=
    ((continuousOn_const.mul (continuousOn_id.pow 2)).mul hf₀_cont).intervalIntegrable_of_Icc
      hv_pos.le
  have hE₀_lo : (1 / 2) * m * (v_b - ε) ^ 2 * n_b ≤
      ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v := by
    have hmul : (1 / 2) * m * (v_b - ε) ^ 2 * n_b =
        ∫ v in (0 : ℝ)..v_b, ((1 / 2) * m * (v_b - ε) ^ 2) * f₀ v :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [hmul]
    refine intervalIntegral.integral_mono_on hv_pos.le (hint_f₀.const_mul _) hint_E₀ fun v hv ↦ ?_
    by_cases hle : v ≤ v_b - ε
    · rw [hsupp v ⟨hv.1, hle⟩, mul_zero, mul_zero]
    · push Not at hle
      have hsq : (v_b - ε) ^ 2 ≤ v ^ 2 := by nlinarith
      have hf0 : 0 ≤ f₀ v := hf₀_nn v hv
      have hcoef : (1 / 2) * m * (v_b - ε) ^ 2 ≤ (1 / 2) * m * v ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_right hcoef hf0
  have hE₀_hi : ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v ≤
      (1 / 2) * m * v_b ^ 2 * n_b := by
    have hmul : (1 / 2) * m * v_b ^ 2 * n_b =
        ∫ v in (0 : ℝ)..v_b, ((1 / 2) * m * v_b ^ 2) * f₀ v :=
      (intervalIntegral.integral_const_mul _ _).symm
    rw [hmul]
    refine intervalIntegral.integral_mono_on hv_pos.le hint_E₀ (hint_f₀.const_mul _) fun v hv ↦ ?_
    have hsq : v ^ 2 ≤ v_b ^ 2 := by nlinarith [hv.1, hv.2]
    have hf0 : 0 ≤ f₀ v := hf₀_nn v hv
    have hcoef : (1 / 2) * m * v ^ 2 ≤ (1 / 2) * m * v_b ^ 2 := by nlinarith
    exact mul_le_mul_of_nonneg_right hcoef hf0
  have hE₀_pos : 0 < ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v :=
    lt_of_lt_of_le (by positivity) hE₀_lo
  have hEp : ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * plateauHeight f₀ 0 v_b =
      (1 / 6) * m * n_b * v_b ^ 2 := by
    unfold plateauHeight
    rw [sub_zero]
    have hrewrite : (fun v ↦ (1 / 2) * m * v ^ 2 * (n_b / v_b)) =
        fun v ↦ ((1 / 2) * m * (n_b / v_b)) * v ^ 2 := by ext v; ring
    change ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * (n_b / v_b) = (1 / 6) * m * n_b * v_b ^ 2
    rw [hrewrite, intervalIntegral.integral_const_mul, integral_pow_zero_to]
    have hv0 : v_b ≠ 0 := hv_pos.ne'
    field_simp
    ring
  have hcons := plateau_energy_conservation (m := m) (f₀ := f₀) hv_pos hf₀_cont
  have hEp_lo : 1 / 3 ≤
      (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * plateauHeight f₀ 0 v_b) /
      (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v) := by
    rw [hEp, le_div_iff₀ hE₀_pos]
    linarith
  have hEp_hi :
      (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * plateauHeight f₀ 0 v_b) /
      (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v) ≤
      v_b ^ 2 / (3 * (v_b - ε) ^ 2) := by
    rw [hEp, div_le_iff₀ hE₀_pos]
    have hmul := mul_le_mul_of_nonneg_left hE₀_lo
      (by positivity : 0 ≤ v_b ^ 2 / (3 * (v_b - ε) ^ 2))
    have hsimp : v_b ^ 2 / (3 * (v_b - ε) ^ 2) * ((1 / 2) * m * (v_b - ε) ^ 2 * n_b) =
        (1 / 6) * m * n_b * v_b ^ 2 := by
      have hne : v_b - ε ≠ 0 := hve_pos.ne'
      field_simp
      ring
    linarith
  have hsum_frac :
      (∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m f₀ 0 v_b v) /
        (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v) =
      1 - (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * plateauHeight f₀ 0 v_b) /
        (∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v) := by
    set E₀ := ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * f₀ v
    set E_p := ∫ v in (0 : ℝ)..v_b, (1 / 2) * m * v ^ 2 * plateauHeight f₀ 0 v_b
    set E_w := ∫ v in (0 : ℝ)..v_b, plateauWaveEnergy m f₀ 0 v_b v
    have hne : E₀ ≠ 0 := hE₀_pos.ne'
    field_simp
    linarith
  rw [hsum_frac]
  exact ⟨by linarith, by linarith, hEp_lo, hEp_hi⟩

end SovietLean.VedenovVelikhovSagdeev1961
