module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.OrderClosed

/-!
# Landau, Abrikosov, and Khalatnikov (1954), *An asymptotic expression for the photon Green function in quantum electrodynamics*

Entry: `entries/high-energy/1954-landau-abrikosov-khalatnikov-qed/`.

This module formalizes the mathematical core of the landmark 1954 *Doklady Akademii Nauk SSSR*
paper by L. D. Landau, A. A. Abrikosov, and I. M. Khalatnikov
(«Асимптотическое выражение для гриновской функции фотона в квантовой электродинамике»,
*Доклады АН СССР* **95** (1954), no. 6, 1177–1180 — the climax of their *Doklady* 95 trio,
pp. 497, 773, 1177; English translation in D. ter Haar, ed., *Collected Papers of L. D. Landau*,
Pergamon Press, 1965, pp. 621–625), which discovered the **QED running coupling**, the
**Landau pole**, and the **zero-charge ("Moscow zero") paradox**:

1. **One-Loop QED Renormalization-Group ODE & Exact Solution**:
   - One-loop QED beta coefficient `qedBeta N_f = N_f / (3 π)` in the logarithmic variable
     `t = log(Q² / μ²)`, with exact equivalence to the linear-log parameterization
     `u = log(Q / μ)` (`dα/du = (2 N_f / (3 π)) α²`) and the Callan–Symanzik energy equation
     `Q dα/dQ = (2 N_f / (3 π)) α²` (`runningCouplingScale_eq_logQ`,
     `runningCouplingLogQ_solves_rg`, `runningCouplingScale_callan_symanzik`).
   - Exact closed-form running coupling `runningCoupling β₀ α₀ t = α₀ / (1 - β₀ α₀ t)`,
     solving `dα/dt = β₀ α²` (`runningCoupling_solves_rg`), with global uniqueness for any
     nonvanishing solution on an interval containing `0` (`rg_ode_unique`) and exact
     renormalization-group flow / semigroup invariance (`runningCoupling_flow`,
     `runningCouplingScale_flow`).

2. **The Landau Pole (Finite-Scale Blow-Up & Obstruction)**:
   - Blow-up of `runningCoupling β₀ α₀ t` to `+∞` as `t → (1 / (β₀ α₀))⁻` (`landau_pole_blowup`)
     and sign flip to `-∞` on the right (`landau_pole_blowup_right`).
   - Non-existence of any positive differentiable solution of `α'(t) = β₀ α(t)²` on
     `[0, landauPole β₀ α₀]` (`no_global_positive_solution`) or on all of `ℝ`
     (`no_entire_positive_solution`).
   - RG-invariant Landau energy scale `landauScale β₀ μ α_μ = μ exp(1 / (2 β₀ α_μ))`, exact
     dimensional transmutation `α(Q) = 1 / (2 β₀ log(Λ_L / Q))`
     (`runningCouplingScale_eq_inv_log_landauScale`), and exact RG invariance
     `landauScale β₀ Q (α(Q)) = landauScale β₀ μ (α(μ))` (`landauScale_rg_invariant`).

3. **The Zero-Charge ("Moscow Zero") Theorem & Photon Propagator Dressing**:
   - Renormalized coupling `renormalizedCoupling β₀ μ Λ α_Λ = α_Λ / (1 + β₀ α_Λ log(Λ² / μ²))`
     satisfies the **uniform bare-coupling-independent bound**
     `0 < α_ren(μ; Λ, α_Λ) < 1 / (β₀ log(Λ² / μ²))` for every `α_Λ > 0`
     (`moscow_zero_uniform_bound`), saturating at `1 / (β₀ log(Λ² / μ²))` as `α_Λ → +∞`
     (`renormalizedCoupling_tendsto_max_as_bare_atTop`).
   - Removing the UV cutoff `Λ → +∞` forces `α_ren(μ; Λ, α_Λ(Λ)) → 0` for *every* positive
     bare coupling family `α_Λ(Λ) > 0` (`moscow_zero_limit`, `moscow_zero_theorem`).
   - Photon propagator dressing function `photonDressing β₀ m α₀ kSq = 1 / (1 - β₀ α₀ log(k² / m²))`:
     normalized at `k² = m²` (`photonDressing_at_mass`), strictly greater than `1` on
     `(m², Λ_L²)` (vacuum polarization / charge screening, `photonDressing_gt_one_screening`),
     strictly negative above `Λ_L²` (violating Källén–Lehmann positivity,
     `photonDressing_neg_above_pole`), with a ghost pole changing sign from `+∞` to `-∞` at
     `k² = Λ_L²` (`photonDressing_ghost_pole_left`, `photonDressing_ghost_pole_right`).

4. **Sharp Dichotomy with Asymptotic Freedom (`β₀ < 0`)**:
   - For `β₀ < 0` and `α₀ > 0`, the identical RG equation `α'(t) = β₀ α(t)²` admits a global
     positive strictly decreasing solution for all `t ≥ 0` (`asymptotic_freedom_global`,
     `asymptotic_freedom_strictAnti`) vanishing in the UV (`asymptotic_freedom_uv_limit`), with
     an **infrared** pole at `t_IR = 1 / (β₀ α₀) < 0` (`asymptotic_freedom_ir_pole`).

5. **Exact QED Numerical Scale Bounds**:
   - For one electron flavor (`N_f = 1`, `β₀ = 1 / (3 π)`) and `0 < α₀ < 1 / 137`,
     `landauPole (qedBeta 1) α₀ > 137 * 3 * π > 1290` (`qed_landau_pole_lower_bound`) and
     `landauScale (qedBeta 1) m_e α₀ / m_e > exp 645` (`qed_landau_scale_ratio_lower_bound`).

| Topic | Lean | Status |
|---|---|---|
| One-loop QED RG ODE & exact solution | `runningCoupling_solves_rg` | proved |
| Equivalence of `log(Q²/μ²)`, `log(Q/μ)`, and `Q dα/dQ` forms | `runningCouplingScale_callan_symanzik` | proved |
| Global uniqueness of RG ODE solutions | `rg_ode_unique` | proved |
| Renormalization-group flow / semigroup property | `runningCoupling_flow` | proved |
| Landau pole blow-up (`t → t_L⁻`) | `landau_pole_blowup` | proved |
| Finite-scale obstruction to global positive solutions | `no_global_positive_solution` | proved |
| RG invariance of the Landau energy scale `Λ_L` | `landauScale_rg_invariant` | proved |
| Uniform bare-coupling-independent upper bound | `moscow_zero_uniform_bound` | proved |
| Zero-charge ("Moscow zero") theorem (`Λ → ∞`) | `moscow_zero_theorem` | proved |
| Photon dressing screening & ghost pole | `photonDressing_gt_one_screening`, `photonDressing_ghost_pole_left` | proved |
| Asymptotic freedom dichotomy (`β₀ < 0`) | `asymptotic_freedom_global`, `asymptotic_freedom_uv_limit` | proved |
| QED numerical Landau pole scale bound | `qed_landau_pole_lower_bound`, `qed_landau_scale_ratio_lower_bound` | proved |
-/

@[expose] public section

namespace SovietLean.LandauAbrikosovKhalatnikov1954

open Filter Topology Set

/-!
## 1. QED One-Loop Renormalization-Group Running Coupling, ODE & Uniqueness
-/

/-- One-loop QED beta-function coefficient `β₀ = N_f / (3 π)` for `N_f` charged Dirac fermion
flavors (of unit electric charge) in the logarithmic squared-momentum variable
`t = log(Q² / μ²)`, where `dα/dt = β₀ α²`. -/
noncomputable def qedBeta (N_f : ℝ) : ℝ :=
  N_f / (3 * Real.pi)

/-- For a single Dirac electron flavor (`N_f = 1`), `β₀ = 1 / (3 π)`. -/
theorem qedBeta_one : qedBeta 1 = 1 / (3 * Real.pi) := rfl

/-- For any positive number of charged fermion flavors `N_f > 0`, the one-loop QED beta
coefficient is strictly positive. -/
theorem qedBeta_pos {N_f : ℝ} (hN : 0 < N_f) : 0 < qedBeta N_f := by
  unfold qedBeta
  positivity

/-- Closed-form one-loop running coupling `α(t) = α₀ / (1 - β₀ α₀ t)` solving `dα/dt = β₀ α²`
with initial value `α(0) = α₀`. -/
noncomputable def runningCoupling (β₀ α₀ t : ℝ) : ℝ :=
  α₀ / (1 - β₀ * α₀ * t)

/-- Logarithmic Landau pole scale `t_L = 1 / (β₀ α₀)` at which the denominator
`1 - β₀ α₀ t` of `runningCoupling β₀ α₀ t` vanishes. -/
noncomputable def landauPole (β₀ α₀ : ℝ) : ℝ :=
  1 / (β₀ * α₀)

/-- Running coupling as a function of physical momentum scale `Q`, given reference scale `μ`
and coupling `α_μ = α(μ)`, via `t = log(Q² / μ²)`. -/
noncomputable def runningCouplingScale (β₀ μ α_μ Q : ℝ) : ℝ :=
  runningCoupling β₀ α_μ (Real.log (Q ^ 2 / μ ^ 2))

/-- At `t = 0`, the running coupling equals the initial value `α₀`. -/
theorem runningCoupling_zero (β₀ α₀ : ℝ) :
    runningCoupling β₀ α₀ 0 = α₀ := by
  simp [runningCoupling]

/-- At `Q = μ ≠ 0`, `runningCouplingScale β₀ μ α_μ μ = α_μ`. -/
theorem runningCouplingScale_self (β₀ α_μ : ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    runningCouplingScale β₀ μ α_μ μ = α_μ := by
  have hsq : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  simp [runningCouplingScale, runningCoupling, div_self hsq]

/-- Equivalence between the squared-momentum log variable `t = log(Q² / μ²)` (with coefficient
`β₀`) and the linear-momentum log variable `u = log(Q / μ)` (with coefficient `2 β₀`).
In particular, for QED (`N_f = 1`), `dα/d(log Q²) = (1 / (3 π)) α²` is identical to
`dα/d(log Q) = (2 / (3 π)) α²`. -/
theorem runningCouplingScale_eq_logQ (β₀ α_μ μ Q : ℝ) :
    runningCouplingScale β₀ μ α_μ Q = runningCoupling (2 * β₀) α_μ (Real.log (Q / μ)) := by
  unfold runningCouplingScale runningCoupling
  have hdiv : Q ^ 2 / μ ^ 2 = (Q / μ) ^ 2 := by rw [div_pow]
  rw [hdiv, Real.log_pow]
  push_cast
  ring_nf

/-- For `β₀ > 0` and `α₀ > 0`, the denominator `1 - β₀ α₀ t` is strictly positive for all
`t < landauPole β₀ α₀`. -/
lemma one_sub_mul_pos_of_lt_landauPole {β₀ α₀ t : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀)
    (ht : t < landauPole β₀ α₀) : 0 < 1 - β₀ * α₀ * t := by
  have hβα : 0 < β₀ * α₀ := mul_pos hβ hα
  have hlt : β₀ * α₀ * t < 1 := by
    have := (lt_div_iff₀ hβα).mp ht
    linarith
  linarith

/-- For `β₀ > 0` and `α₀ > 0`, the denominator `1 - β₀ α₀ t` is strictly negative for all
`t > landauPole β₀ α₀`. -/
lemma one_sub_mul_neg_of_gt_landauPole {β₀ α₀ t : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀)
    (ht : landauPole β₀ α₀ < t) : 1 - β₀ * α₀ * t < 0 := by
  have hβα : 0 < β₀ * α₀ := mul_pos hβ hα
  have hgt : 1 < β₀ * α₀ * t := by
    have := (div_lt_iff₀ hβα).mp ht
    linarith
  linarith

/-- For `β₀ > 0` and `α₀ > 0`, the running coupling is strictly positive below the Landau pole. -/
theorem runningCoupling_pos {β₀ α₀ t : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀)
    (ht : t < landauPole β₀ α₀) : 0 < runningCoupling β₀ α₀ t :=
  div_pos hα (one_sub_mul_pos_of_lt_landauPole hβ hα ht)

/-- Reciprocal linearity of the one-loop running coupling:
`α(t)⁻¹ = α₀⁻¹ - β₀ t` for every `α₀ ≠ 0`. -/
theorem inv_runningCoupling {β₀ α₀ t : ℝ} (hα : α₀ ≠ 0) :
    (runningCoupling β₀ α₀ t)⁻¹ = α₀⁻¹ - β₀ * t := by
  unfold runningCoupling
  field_simp

/-- For `β₀ > 0` and `α₀ > 0`, the running coupling is strictly increasing below the Landau pole. -/
theorem runningCoupling_strictMono {β₀ α₀ : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀) :
    StrictMonoOn (runningCoupling β₀ α₀) (Iio (landauPole β₀ α₀)) := by
  intro s hs t ht hst
  unfold runningCoupling
  have hds : 0 < 1 - β₀ * α₀ * s := one_sub_mul_pos_of_lt_landauPole hβ hα hs
  have hdt : 0 < 1 - β₀ * α₀ * t := one_sub_mul_pos_of_lt_landauPole hβ hα ht
  have hβα : 0 < β₀ * α₀ := mul_pos hβ hα
  have hdl : 1 - β₀ * α₀ * t < 1 - β₀ * α₀ * s := by nlinarith
  exact div_lt_div_of_pos_left hα hdt hdl

/-- **Exact One-Loop RG Differential Equation:**
Whenever `1 - β₀ α₀ t ≠ 0`, the closed-form running coupling `runningCoupling β₀ α₀` satisfies
`dα/dt = β₀ α(t)²`. -/
theorem runningCoupling_solves_rg {β₀ α₀ t : ℝ} (hd : 1 - β₀ * α₀ * t ≠ 0) :
    HasDerivAt (runningCoupling β₀ α₀) (β₀ * (runningCoupling β₀ α₀ t) ^ 2) t := by
  have hden : HasDerivAt (fun s => 1 - β₀ * α₀ * s) (-(β₀ * α₀)) t := by
    have h1 : HasDerivAt (fun s => (β₀ * α₀) * s) (β₀ * α₀ * 1) t :=
      (hasDerivAt_id t).const_mul (β₀ * α₀)
    have h2 := (hasDerivAt_const t (1 : ℝ)).fun_sub h1
    convert h2 using 1
    ring
  have hdiv : HasDerivAt (fun s => α₀ / (1 - β₀ * α₀ * s))
      ((0 * (1 - β₀ * α₀ * t) - α₀ * -(β₀ * α₀)) / (1 - β₀ * α₀ * t) ^ 2) t :=
    (hasDerivAt_const t α₀).fun_div hden hd
  unfold runningCoupling
  convert hdiv using 1
  field_simp
  ring

/-- Corollary: for `β₀ > 0` and `α₀ > 0`, `runningCoupling β₀ α₀` solves the RG ODE
`dα/dt = β₀ α(t)²` at every `t < landauPole β₀ α₀`. -/
theorem runningCoupling_solves_rg_below_pole {β₀ α₀ t : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀)
    (ht : t < landauPole β₀ α₀) :
    HasDerivAt (runningCoupling β₀ α₀) (β₀ * (runningCoupling β₀ α₀ t) ^ 2) t :=
  runningCoupling_solves_rg (ne_of_gt (one_sub_mul_pos_of_lt_landauPole hβ hα ht))

/-- In the linear logarithmic variable `u = log(Q / μ)` (`t = 2 u`), the running coupling
satisfies `dα/du = (2 β₀) α(u)²` (for QED with `N_f = 1`, `dα/d(log Q) = (2 / (3 π)) α²`). -/
theorem runningCouplingLogQ_solves_rg {β₀ α₀ u : ℝ} (hd : 1 - 2 * β₀ * α₀ * u ≠ 0) :
    HasDerivAt (fun v => runningCoupling β₀ α₀ (2 * v))
      ((2 * β₀) * (runningCoupling β₀ α₀ (2 * u)) ^ 2) u := by
  have hd' : 1 - β₀ * α₀ * (2 * u) ≠ 0 := by
    convert hd using 1
    ring
  have h1 := runningCoupling_solves_rg (β₀ := β₀) (α₀ := α₀) (t := 2 * u) hd'
  have h2 : HasDerivAt (fun v : ℝ => 2 * v) 2 u := by
    simpa using (hasDerivAt_id u).const_mul (2 : ℝ)
  have hcomp := HasDerivAt.comp u h1 h2
  change HasDerivAt (fun v => runningCoupling β₀ α₀ (2 * v))
    (β₀ * (runningCoupling β₀ α₀ (2 * u)) ^ 2 * 2) u at hcomp
  convert hcomp using 1
  ring

/-- **Callan–Symanzik Energy-Scale Differential Equation:**
In physical momentum `Q > 0`, `runningCouplingScale β₀ μ α_μ` satisfies
`dα/dQ = (2 β₀ / Q) α(Q)²`, i.e. `Q dα/dQ = 2 β₀ α(Q)²` (for QED with `N_f` flavors,
`Q dα/dQ = (2 N_f / (3 π)) α(Q)²`). -/
theorem runningCouplingScale_callan_symanzik {β₀ μ α_μ Q : ℝ}
    (hμ : 0 < μ) (hQ : 0 < Q) (hd : 1 - β₀ * α_μ * Real.log (Q ^ 2 / μ ^ 2) ≠ 0) :
    HasDerivAt (runningCouplingScale β₀ μ α_μ)
      ((2 * β₀ / Q) * (runningCouplingScale β₀ μ α_μ Q) ^ 2) Q := by
  have hμsq : μ ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hμ)
  have hQsq : Q ^ 2 / μ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 (ne_of_gt hQ)) hμsq
  have hrat : HasDerivAt (fun x : ℝ => x ^ 2 / μ ^ 2) (2 * Q / μ ^ 2) Q := by
    have hpow : HasDerivAt (fun x : ℝ => x ^ 2) (2 * Q ^ 1) Q := hasDerivAt_pow 2 Q
    simpa [pow_one] using hpow.div_const (μ ^ 2)
  have hlog : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 / μ ^ 2)) (2 / Q) Q := by
    have := hrat.log hQsq
    convert this using 1
    field_simp
  have hrg := runningCoupling_solves_rg (β₀ := β₀) (α₀ := α_μ) (t := Real.log (Q ^ 2 / μ ^ 2)) hd
  have hcomp : HasDerivAt (runningCouplingScale β₀ μ α_μ)
      (β₀ * (runningCoupling β₀ α_μ (Real.log (Q ^ 2 / μ ^ 2))) ^ 2 * (2 / Q)) Q :=
    HasDerivAt.comp Q hrg hlog
  convert hcomp using 1
  unfold runningCouplingScale
  ring

/-- Along any nonvanishing solution of `α'(t) = β₀ α(t)²`, the reciprocal satisfies
`(d/dt)(α(t)⁻¹) = -β₀`. -/
lemma rg_ode_inv_deriv {β₀ t : ℝ} {α : ℝ → ℝ}
    (hα : α t ≠ 0) (hderiv : HasDerivAt α (β₀ * (α t) ^ 2) t) :
    HasDerivAt (fun s => (α s)⁻¹) (-β₀) t := by
  have hinv := hderiv.inv hα
  convert hinv using 1
  field_simp

/-- Auxiliary mean-value lemma: a function with zero derivative at every point of `uIcc a b`
takes the same value at `a` and `b`. -/
private lemma eq_of_hasDerivAt_zero_on_uIcc {g : ℝ → ℝ} {a b : ℝ}
    (hg : ∀ s ∈ uIcc a b, HasDerivAt g 0 s) : g b = g a := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · have hcont : ContinuousOn g (Icc a b) := fun s hs =>
      (hg s (by rwa [uIcc_of_le (le_of_lt hab)])).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Ioo a b, HasDerivAt g 0 s := fun s hs =>
      hg s (by rw [uIcc_of_le (le_of_lt hab)]; exact Ioo_subset_Icc_self hs)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hab hcont hderiv
    have hba_ne : b - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt hab)
    have hsub : g b - g a = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hba_ne
    linarith
  · rfl
  · have hcont : ContinuousOn g (Icc b a) := fun s hs =>
      (hg s (by rwa [uIcc_of_ge (le_of_lt hba)])).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Ioo b a, HasDerivAt g 0 s := fun s hs =>
      hg s (by rw [uIcc_of_ge (le_of_lt hba)]; exact Ioo_subset_Icc_self hs)
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope g (fun _ => 0) hba hcont hderiv
    have hab_ne : a - b ≠ 0 := sub_ne_zero.mpr (ne_of_gt hba)
    have hsub : g a - g b = 0 := (div_eq_zero_iff.mp hc.symm).resolve_right hab_ne
    linarith

/-- **Global Uniqueness of the One-Loop RG ODE:**
Let `α : ℝ → ℝ` be any solution of `α'(s) = β₀ α(s)²` that is nonvanishing on the closed
interval between `0` and `t` (`Set.uIcc 0 t`), with initial value `α 0 = α₀`.
Then `α(t)⁻¹ = α₀⁻¹ - β₀ t`, the denominator `1 - β₀ α₀ t` is nonzero, and
`α t = runningCoupling β₀ α₀ t`. -/
theorem rg_ode_unique {β₀ α₀ t : ℝ} {α : ℝ → ℝ}
    (h0 : α 0 = α₀)
    (hsol : ∀ s ∈ uIcc 0 t, α s ≠ 0 ∧ HasDerivAt α (β₀ * (α s) ^ 2) s) :
    (α t)⁻¹ = α₀⁻¹ - β₀ * t ∧ 1 - β₀ * α₀ * t ≠ 0 ∧ α t = runningCoupling β₀ α₀ t := by
  let g : ℝ → ℝ := fun s => (α s)⁻¹ + β₀ * s
  have hg_deriv : ∀ s ∈ uIcc 0 t, HasDerivAt g 0 s := by
    intro s hs
    have hinv := rg_ode_inv_deriv (hsol s hs).1 (hsol s hs).2
    have hlin : HasDerivAt (fun u : ℝ => β₀ * u) β₀ s := by
      simpa using (hasDerivAt_id s).const_mul β₀
    have hsum := hinv.fun_add hlin
    convert hsum using 1
    ring
  have hconst : g t = g 0 := eq_of_hasDerivAt_zero_on_uIcc hg_deriv
  have hinv_eq : (α t)⁻¹ = α₀⁻¹ - β₀ * t := by
    simp only [g, mul_zero, add_zero, h0] at hconst
    linarith
  have hα0 : α₀ ≠ 0 := by
    rw [← h0]
    exact (hsol 0 left_mem_uIcc).1
  have hαt : α t ≠ 0 := (hsol t right_mem_uIcc).1
  have hden : 1 - β₀ * α₀ * t ≠ 0 := by
    intro hzero
    have hinv0 : (α t)⁻¹ = 0 := by
      rw [hinv_eq]
      have : α₀⁻¹ - β₀ * t = (1 - β₀ * α₀ * t) / α₀ := by field_simp
      rw [this, hzero, zero_div]
    exact inv_ne_zero hαt hinv0
  have hval : α t = runningCoupling β₀ α₀ t := by
    unfold runningCoupling
    have hinv_eq' : (α t)⁻¹ = (1 - β₀ * α₀ * t) / α₀ := by
      rw [hinv_eq]
      field_simp
    calc
      α t = ((α t)⁻¹)⁻¹ := (inv_inv (α t)).symm
      _ = ((1 - β₀ * α₀ * t) / α₀)⁻¹ := by rw [hinv_eq']
      _ = α₀ / (1 - β₀ * α₀ * t) := by rw [inv_div]
  exact ⟨hinv_eq, hden, hval⟩

/-- **Renormalization-Group Flow (Semigroup) Property:**
Evolving the coupling from `0` to `s` and then from `s` by `t` equals evolving directly by
`s + t` (the Gell-Mann–Low / Landau–Abrikosov–Khalatnikov RG invariance). -/
theorem runningCoupling_flow {β₀ α₀ s t : ℝ}
    (hs : 1 - β₀ * α₀ * s ≠ 0) :
    runningCoupling β₀ (runningCoupling β₀ α₀ s) t = runningCoupling β₀ α₀ (s + t) := by
  unfold runningCoupling
  have hden_eq : 1 - β₀ * (α₀ / (1 - β₀ * α₀ * s)) * t =
      (1 - β₀ * α₀ * (s + t)) / (1 - β₀ * α₀ * s) := by
    field_simp
    ring
  rw [hden_eq, div_div_div_cancel_right₀ hs]

/-- Scale-variable form of the RG semigroup property: running from `μ₁` to `μ₂` and then from
`μ₂` to `Q` yields the same coupling as running directly from `μ₁` to `Q`. -/
theorem runningCouplingScale_flow {β₀ α₁ μ₁ μ₂ Q : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hQ : 0 < Q)
    (h12 : 1 - β₀ * α₁ * Real.log (μ₂ ^ 2 / μ₁ ^ 2) ≠ 0) :
    runningCouplingScale β₀ μ₂ (runningCouplingScale β₀ μ₁ α₁ μ₂) Q =
      runningCouplingScale β₀ μ₁ α₁ Q := by
  unfold runningCouplingScale
  have hlog_add :
      Real.log (μ₂ ^ 2 / μ₁ ^ 2) + Real.log (Q ^ 2 / μ₂ ^ 2) = Real.log (Q ^ 2 / μ₁ ^ 2) := by
    have h1 : μ₂ ^ 2 / μ₁ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 (ne_of_gt hμ₂))
      (pow_ne_zero 2 (ne_of_gt hμ₁))
    have h2 : Q ^ 2 / μ₂ ^ 2 ≠ 0 := div_ne_zero (pow_ne_zero 2 (ne_of_gt hQ))
      (pow_ne_zero 2 (ne_of_gt hμ₂))
    rw [← Real.log_mul h1 h2]
    congr 1
    field_simp
  rw [runningCoupling_flow h12, hlog_add]

/-!
## 2. The Landau Pole: Finite-Scale Blow-Up, Obstruction & RG-Invariant Energy Scale
-/

/-- **Landau Pole Blow-Up Theorem (Left Limit):**
For `β₀ > 0` and `α₀ > 0`, as `t` approaches `landauPole β₀ α₀ = 1 / (β₀ α₀)` from below,
`runningCoupling β₀ α₀ t → +∞`. -/
theorem landau_pole_blowup {β₀ α₀ : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀) :
    Tendsto (runningCoupling β₀ α₀)
      (nhdsWithin (landauPole β₀ α₀) (Iio (landauPole β₀ α₀))) atTop := by
  have hβne : β₀ ≠ 0 := ne_of_gt hβ
  have hαne : α₀ ≠ 0 := ne_of_gt hα
  have hden_lim : Tendsto (fun t => 1 - β₀ * α₀ * t)
      (nhdsWithin (landauPole β₀ α₀) (Iio (landauPole β₀ α₀))) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t => 1 - β₀ * α₀ * t) := by fun_prop
      have h0 : 1 - β₀ * α₀ * landauPole β₀ α₀ = 0 := by
        unfold landauPole
        field_simp
        ring
      rw [← h0]
      exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact one_sub_mul_pos_of_lt_landauPole hβ hα ht
  have hinv : Tendsto (fun t => (1 - β₀ * α₀ * t)⁻¹)
      (nhdsWithin (landauPole β₀ α₀) (Iio (landauPole β₀ α₀))) atTop :=
    tendsto_inv_nhdsGT_zero.comp hden_lim
  have hmul : Tendsto (fun t => α₀ * (1 - β₀ * α₀ * t)⁻¹)
      (nhdsWithin (landauPole β₀ α₀) (Iio (landauPole β₀ α₀))) atTop :=
    Filter.Tendsto.const_mul_atTop hα hinv
  refine hmul.congr (fun t => ?_)
  unfold runningCoupling
  rw [div_eq_mul_inv]

/-- **Landau Pole Sign-Flip (Right Limit / Ghost Regime):**
For `β₀ > 0` and `α₀ > 0`, as `t` approaches `landauPole β₀ α₀` from above,
`runningCoupling β₀ α₀ t → -∞`, exhibiting the unphysical negative-coupling ghost regime. -/
theorem landau_pole_blowup_right {β₀ α₀ : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀) :
    Tendsto (runningCoupling β₀ α₀)
      (nhdsWithin (landauPole β₀ α₀) (Ioi (landauPole β₀ α₀))) atBot := by
  have hβne : β₀ ≠ 0 := ne_of_gt hβ
  have hαne : α₀ ≠ 0 := ne_of_gt hα
  have hden_lim : Tendsto (fun t => 1 - β₀ * α₀ * t)
      (nhdsWithin (landauPole β₀ α₀) (Ioi (landauPole β₀ α₀))) (nhdsWithin 0 (Iio 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t => 1 - β₀ * α₀ * t) := by fun_prop
      have h0 : 1 - β₀ * α₀ * landauPole β₀ α₀ = 0 := by
        unfold landauPole
        field_simp
        ring
      rw [← h0]
      exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact one_sub_mul_neg_of_gt_landauPole hβ hα ht
  have hinv : Tendsto (fun t => (1 - β₀ * α₀ * t)⁻¹)
      (nhdsWithin (landauPole β₀ α₀) (Ioi (landauPole β₀ α₀))) atBot :=
    tendsto_inv_nhdsLT_zero.comp hden_lim
  have hmul : Tendsto (fun t => α₀ * (1 - β₀ * α₀ * t)⁻¹)
      (nhdsWithin (landauPole β₀ α₀) (Ioi (landauPole β₀ α₀))) atBot :=
    Filter.Tendsto.const_mul_atBot hα hinv
  refine hmul.congr (fun t => ?_)
  unfold runningCoupling
  rw [div_eq_mul_inv]

/-- **Finite-Scale Obstruction to Perturbative QED:**
For `β₀ > 0` and `α₀ > 0`, NO positive differentiable function `α : ℝ → ℝ` on
`[0, landauPole β₀ α₀]` can solve `α'(t) = β₀ α(t)²` with `α(0) = α₀`. -/
theorem no_global_positive_solution {β₀ α₀ : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀)
    (α : ℝ → ℝ) (h0 : α 0 = α₀)
    (hsol : ∀ t ∈ Icc 0 (landauPole β₀ α₀), 0 < α t ∧ HasDerivAt α (β₀ * (α t) ^ 2) t) :
    False := by
  have hL : 0 ≤ landauPole β₀ α₀ := by
    unfold landauPole
    positivity
  have hu : uIcc 0 (landauPole β₀ α₀) = Icc 0 (landauPole β₀ α₀) := uIcc_of_le hL
  have huniq := rg_ode_unique (β₀ := β₀) (α₀ := α₀) (t := landauPole β₀ α₀) h0 (fun s hs => by
    rw [hu] at hs
    exact ⟨ne_of_gt (hsol s hs).1, (hsol s hs).2⟩)
  have hden0 : 1 - β₀ * α₀ * landauPole β₀ α₀ = 0 := by
    unfold landauPole
    have hβne : β₀ ≠ 0 := ne_of_gt hβ
    have hαne : α₀ ≠ 0 := ne_of_gt hα
    field_simp
    ring
  exact huniq.2.1 hden0

/-- Corollary: for `β₀ > 0` and `α₀ > 0`, there is no entire positive solution of
`α'(t) = β₀ α(t)²` on `ℝ` with `α(0) = α₀`. -/
theorem no_entire_positive_solution {β₀ α₀ : ℝ} (hβ : 0 < β₀) (hα : 0 < α₀)
    (α : ℝ → ℝ) (h0 : α 0 = α₀)
    (hsol : ∀ t : ℝ, 0 < α t ∧ HasDerivAt α (β₀ * (α t) ^ 2) t) :
    False :=
  no_global_positive_solution hβ hα α h0 (fun t _ => hsol t)

/-- The RG-invariant Landau energy scale `Λ_L = μ exp(1 / (2 β₀ α_μ))`, where the factor of `2`
comes from `t = log(Q² / μ²) = 2 log(Q / μ)`. -/
noncomputable def landauScale (β₀ μ α_μ : ℝ) : ℝ :=
  μ * Real.exp (1 / (2 * β₀ * α_μ))

/-- For `μ > 0`, the Landau energy scale `Λ_L` is strictly positive. -/
theorem landauScale_pos (β₀ α_μ : ℝ) {μ : ℝ} (hμ : 0 < μ) :
    0 < landauScale β₀ μ α_μ := by
  unfold landauScale
  positivity

/-- For `β₀ > 0`, `μ > 0`, and `α_μ > 0`, the Landau energy scale strictly exceeds `μ`. -/
theorem landauScale_gt {β₀ μ α_μ : ℝ} (hβ : 0 < β₀) (hμ : 0 < μ) (hα : 0 < α_μ) :
    μ < landauScale β₀ μ α_μ := by
  unfold landauScale
  have hexp : 1 < Real.exp (1 / (2 * β₀ * α_μ)) :=
    Real.one_lt_exp_iff.mpr (by positivity)
  nlinarith

/-- Exact algebraic link between `1 - β₀ α_μ log(Q² / μ²)` and `log(Λ_L / Q)`. -/
lemma one_sub_log_sq_eq_log_landauScale {β₀ μ α_μ Q : ℝ}
    (hβ : β₀ ≠ 0) (hμ : 0 < μ) (hα : α_μ ≠ 0) (hQ : 0 < Q) :
    1 - β₀ * α_μ * Real.log (Q ^ 2 / μ ^ 2) =
      2 * β₀ * α_μ * Real.log (landauScale β₀ μ α_μ / Q) := by
  have hdiv : Q ^ 2 / μ ^ 2 = (Q / μ) ^ 2 := by rw [div_pow]
  rw [hdiv, Real.log_pow]
  push_cast
  have hlogL : Real.log (landauScale β₀ μ α_μ / Q) =
      Real.log (μ / Q) + 1 / (2 * β₀ * α_μ) := by
    unfold landauScale
    have hre : μ * Real.exp (1 / (2 * β₀ * α_μ)) / Q =
        (μ / Q) * Real.exp (1 / (2 * β₀ * α_μ)) := by ring
    rw [hre, Real.log_mul (ne_of_gt (div_pos hμ hQ)) (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  rw [hlogL, Real.log_div (ne_of_gt hμ) (ne_of_gt hQ), Real.log_div (ne_of_gt hQ) (ne_of_gt hμ)]
  field_simp
  ring

/-- **Dimensional Transmutation Formula:**
For all `Q > 0`, the running coupling depends on `(μ, α_μ)` exclusively through the single
RG-invariant scale `Λ_L = landauScale β₀ μ α_μ`:
`α(Q) = 1 / (2 β₀ log(Λ_L / Q))`. -/
theorem runningCouplingScale_eq_inv_log_landauScale {β₀ μ α_μ Q : ℝ}
    (hβ : β₀ ≠ 0) (hμ : 0 < μ) (hα : α_μ ≠ 0) (hQ : 0 < Q) :
    runningCouplingScale β₀ μ α_μ Q =
      1 / (2 * β₀ * Real.log (landauScale β₀ μ α_μ / Q)) := by
  unfold runningCouplingScale runningCoupling
  rw [one_sub_log_sq_eq_log_landauScale hβ hμ hα hQ]
  have hre : 2 * β₀ * α_μ * Real.log (landauScale β₀ μ α_μ / Q) =
      α_μ * (2 * β₀ * Real.log (landauScale β₀ μ α_μ / Q)) := by ring
  rw [hre, div_mul_eq_div_div, div_self hα]

/-- **RG Invariance of the Landau Energy Scale:**
For any `0 < Q < landauScale β₀ μ α_μ`, computing the Landau scale from `(Q, α(Q))` recovers
the exact same scale `Λ_L = landauScale β₀ μ α_μ`. -/
theorem landauScale_rg_invariant {β₀ μ α_μ Q : ℝ}
    (hβ : 0 < β₀) (hμ : 0 < μ) (hα : 0 < α_μ)
    (hQ : 0 < Q) (hQL : Q < landauScale β₀ μ α_μ) :
    landauScale β₀ Q (runningCouplingScale β₀ μ α_μ Q) = landauScale β₀ μ α_μ := by
  rw [runningCouplingScale_eq_inv_log_landauScale (ne_of_gt hβ) hμ (ne_of_gt hα) hQ]
  set L := landauScale β₀ μ α_μ
  have hLpos : 0 < L := landauScale_pos β₀ α_μ hμ
  have hβne : β₀ ≠ 0 := ne_of_gt hβ
  have hratio : 1 < L / Q := (one_lt_div hQ).mpr hQL
  have hlogpos : 0 < Real.log (L / Q) := Real.log_pos hratio
  have hlogne : Real.log (L / Q) ≠ 0 := ne_of_gt hlogpos
  have hexp_arg : 1 / (2 * β₀ * (1 / (2 * β₀ * Real.log (L / Q)))) = Real.log (L / Q) := by
    field_simp
  show Q * Real.exp (1 / (2 * β₀ * (1 / (2 * β₀ * Real.log (L / Q))))) = L
  rw [hexp_arg, Real.exp_log (div_pos hLpos hQ)]
  field_simp

/-- In physical energy units, `runningCouplingScale β₀ μ α_μ Q → +∞` as `Q → Λ_L⁻`. -/
theorem runningCouplingScale_blowup {β₀ μ α_μ : ℝ}
    (hβ : 0 < β₀) (hμ : 0 < μ) (hα : 0 < α_μ) :
    Tendsto (runningCouplingScale β₀ μ α_μ)
      (nhdsWithin (landauScale β₀ μ α_μ) (Iio (landauScale β₀ μ α_μ))) atTop := by
  have hLpos : 0 < landauScale β₀ μ α_μ := landauScale_pos β₀ α_μ hμ
  have hlog_eq : Real.log ((landauScale β₀ μ α_μ) ^ 2 / μ ^ 2) = landauPole β₀ α_μ := by
    have hdiv : (landauScale β₀ μ α_μ) ^ 2 / μ ^ 2 = (landauScale β₀ μ α_μ / μ) ^ 2 := by
      rw [div_pow]
    rw [hdiv, Real.log_pow]
    push_cast
    unfold landauScale landauPole
    have hμne : μ ≠ 0 := ne_of_gt hμ
    rw [mul_div_cancel_left₀ _ hμne, Real.log_exp]
    ring
  have hmap : Tendsto (fun Q => Real.log (Q ^ 2 / μ ^ 2))
      (nhdsWithin (landauScale β₀ μ α_μ) (Iio (landauScale β₀ μ α_μ)))
      (nhdsWithin (landauPole β₀ α_μ) (Iio (landauPole β₀ α_μ))) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · rw [← hlog_eq]
      have hne : (landauScale β₀ μ α_μ) ^ 2 / μ ^ 2 ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 (ne_of_gt hLpos)) (pow_ne_zero 2 (ne_of_gt hμ))
      have hrat : ContinuousAt (fun Q : ℝ => Q ^ 2 / μ ^ 2) (landauScale β₀ μ α_μ) :=
        (continuousAt_id.pow 2).div_const (μ ^ 2)
      have hcont : ContinuousAt (fun Q : ℝ => Real.log (Q ^ 2 / μ ^ 2)) (landauScale β₀ μ α_μ) :=
        hrat.log hne
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · have hpos_ev : ∀ᶠ Q in nhdsWithin (landauScale β₀ μ α_μ) (Iio (landauScale β₀ μ α_μ)),
          0 < Q :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hLpos)
      filter_upwards [self_mem_nhdsWithin, hpos_ev] with Q hQL hQpos
      have hQL' : Q < landauScale β₀ μ α_μ := mem_Iio.mp hQL
      rw [← hlog_eq]
      have hsq : Q ^ 2 / μ ^ 2 < (landauScale β₀ μ α_μ) ^ 2 / μ ^ 2 := by
        apply div_lt_div_of_pos_right _ (pow_pos hμ 2)
        nlinarith
      exact Real.log_lt_log (div_pos (pow_pos hQpos 2) (pow_pos hμ 2)) hsq
  exact (landau_pole_blowup hβ hα).comp hmap

/-!
## 3. The Zero-Charge ("Moscow Zero") Theorem & Photon Propagator Dressing
-/

/-- Renormalized coupling at low-energy scale `μ` expressed in terms of an ultraviolet cutoff
`Λ` and bare coupling `α_Λ` at scale `Λ`:
`α_ren(μ; Λ, α_Λ) = α_Λ / (1 + β₀ α_Λ log(Λ² / μ²))`. -/
noncomputable def renormalizedCoupling (β₀ μ Λ α_Λ : ℝ) : ℝ :=
  α_Λ / (1 + β₀ * α_Λ * Real.log (Λ ^ 2 / μ ^ 2))

/-- Exact consistency with the RG flow: `renormalizedCoupling β₀ μ Λ α_Λ` is the coupling
obtained by running down from `(Λ, α_Λ)` to `μ`. -/
theorem renormalizedCoupling_eq_runningCouplingScale (β₀ α_Λ μ Λ : ℝ) :
    renormalizedCoupling β₀ μ Λ α_Λ = runningCouplingScale β₀ Λ α_Λ μ := by
  unfold renormalizedCoupling runningCouplingScale runningCoupling
  have hlog : Real.log (μ ^ 2 / Λ ^ 2) = -Real.log (Λ ^ 2 / μ ^ 2) := by
    rw [← Real.log_inv, inv_div]
  rw [hlog]
  ring_nf

/-- Running the renormalized coupling `α_ren(μ; Λ, α_Λ)` back up from `μ` to the UV cutoff `Λ`
recovers the bare coupling `α_Λ` identically. -/
theorem runningCouplingScale_renormalizedCoupling {β₀ μ Λ α_Λ : ℝ}
    (hβ : 0 < β₀) (hμ : 0 < μ) (hμΛ : μ < Λ) (hα : 0 < α_Λ) :
    runningCouplingScale β₀ μ (renormalizedCoupling β₀ μ Λ α_Λ) Λ = α_Λ := by
  have hlog : 0 < Real.log (Λ ^ 2 / μ ^ 2) := by
    apply Real.log_pos
    rw [one_lt_div (pow_pos hμ 2)]
    nlinarith
  have hden : 0 < 1 + β₀ * α_Λ * Real.log (Λ ^ 2 / μ ^ 2) := by positivity
  have hden_ne : 1 + β₀ * α_Λ * Real.log (Λ ^ 2 / μ ^ 2) ≠ 0 := ne_of_gt hden
  unfold runningCouplingScale runningCoupling renormalizedCoupling
  field_simp
  ring

/-- **Uniform Upper Bound Independent of Bare Coupling (Moscow Zero Bound):**
For `β₀ > 0` and any UV cutoff `Λ > μ > 0`, EVERY positive bare coupling `α_Λ > 0` — no matter
how large — yields a renormalized coupling bounded strictly above by `1 / (β₀ log(Λ² / μ²))`:
`0 < α_ren(μ; Λ, α_Λ) < 1 / (β₀ log(Λ² / μ²))`. -/
theorem moscow_zero_uniform_bound {β₀ μ Λ α_Λ : ℝ}
    (hβ : 0 < β₀) (hμ : 0 < μ) (hμΛ : μ < Λ) (hα : 0 < α_Λ) :
    0 < renormalizedCoupling β₀ μ Λ α_Λ ∧
      renormalizedCoupling β₀ μ Λ α_Λ < 1 / (β₀ * Real.log (Λ ^ 2 / μ ^ 2)) := by
  have hlog : 0 < Real.log (Λ ^ 2 / μ ^ 2) := by
    apply Real.log_pos
    rw [one_lt_div (pow_pos hμ 2)]
    nlinarith
  have hβlog : 0 < β₀ * Real.log (Λ ^ 2 / μ ^ 2) := mul_pos hβ hlog
  have hden : 0 < 1 + β₀ * α_Λ * Real.log (Λ ^ 2 / μ ^ 2) := by positivity
  unfold renormalizedCoupling
  refine ⟨div_pos hα hden, ?_⟩
  rw [div_lt_div_iff₀ hden hβlog]
  nlinarith

/-- For a fixed UV cutoff `Λ > μ > 0`, letting the bare coupling `α_Λ → +∞` saturates the
renormalized coupling at the exact maximum `1 / (β₀ log(Λ² / μ²))`. -/
theorem renormalizedCoupling_tendsto_max_as_bare_atTop {β₀ μ Λ : ℝ}
    (hβ : 0 < β₀) (hμ : 0 < μ) (hμΛ : μ < Λ) :
    Tendsto (fun α_Λ => renormalizedCoupling β₀ μ Λ α_Λ) atTop
      (nhds (1 / (β₀ * Real.log (Λ ^ 2 / μ ^ 2)))) := by
  have hlog : 0 < Real.log (Λ ^ 2 / μ ^ 2) := by
    apply Real.log_pos
    rw [one_lt_div (pow_pos hμ 2)]
    nlinarith
  have hβlog : 0 < β₀ * Real.log (Λ ^ 2 / μ ^ 2) := mul_pos hβ hlog
  have heq : ∀ᶠ α_Λ in atTop,
      renormalizedCoupling β₀ μ Λ α_Λ =
        (α_Λ⁻¹ + β₀ * Real.log (Λ ^ 2 / μ ^ 2))⁻¹ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α_Λ hα
    unfold renormalizedCoupling
    have hαne : α_Λ ≠ 0 := ne_of_gt hα
    field_simp
  rw [tendsto_congr' heq]
  have hsum : Tendsto (fun α_Λ : ℝ => α_Λ⁻¹ + β₀ * Real.log (Λ ^ 2 / μ ^ 2)) atTop
      (nhds (0 + β₀ * Real.log (Λ ^ 2 / μ ^ 2))) :=
    tendsto_inv_atTop_zero.add tendsto_const_nhds
  rw [zero_add] at hsum
  simpa [one_div] using hsum.inv₀ (ne_of_gt hβlog)

/-- **The Zero-Charge ("Moscow Zero") Limit Theorem:**
For `β₀ > 0`, `μ > 0`, and ANY family of eventually positive bare couplings `α_bare : ℝ → ℝ`
(even if `α_bare Λ → +∞` arbitrarily fast), removing the UV cutoff `Λ → +∞` forces the
renormalized coupling at scale `μ` to vanish:
`lim_{Λ → ∞} α_ren(μ; Λ, α_bare Λ) = 0`. -/
theorem moscow_zero_limit {β₀ μ : ℝ} (hβ : 0 < β₀) (hμ : 0 < μ)
    (α_bare : ℝ → ℝ) (hα : ∀ᶠ Λ in atTop, 0 < α_bare Λ) :
    Tendsto (fun Λ => renormalizedCoupling β₀ μ Λ (α_bare Λ)) atTop (nhds 0) := by
  have hupper : Tendsto (fun Λ : ℝ => 1 / (β₀ * Real.log (Λ ^ 2 / μ ^ 2))) atTop (nhds 0) := by
    have hdiv_top : Tendsto (fun Λ : ℝ => Λ / μ) atTop atTop :=
      Filter.Tendsto.atTop_div_const hμ tendsto_id
    have hsq_top : Tendsto (fun Λ : ℝ => Λ ^ 2 / μ ^ 2) atTop atTop := by
      have h := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hdiv_top
      refine h.congr (fun Λ => ?_)
      simp [div_pow]
    have hlog_top : Tendsto (fun Λ : ℝ => Real.log (Λ ^ 2 / μ ^ 2)) atTop atTop :=
      Real.tendsto_log_atTop.comp hsq_top
    have hmul_top : Tendsto (fun Λ : ℝ => β₀ * Real.log (Λ ^ 2 / μ ^ 2)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hβ hlog_top
    exact (tendsto_inv_atTop_zero.comp hmul_top).congr (fun Λ => by simp [one_div])
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_gt_atTop μ, hα] with Λ hμΛ hαΛ
    exact le_of_lt (moscow_zero_uniform_bound hβ hμ hμΛ hαΛ).1
  · filter_upwards [eventually_gt_atTop μ, hα] with Λ hμΛ hαΛ
    exact le_of_lt (moscow_zero_uniform_bound hβ hμ hμΛ hαΛ).2

/-- **The Zero-Charge ("Moscow Zero") Theorem** (for any globally positive bare coupling family):
removing the UV cutoff `Λ → +∞` drives the renormalized charge to zero identically. -/
theorem moscow_zero_theorem {β₀ μ : ℝ} (hβ : 0 < β₀) (hμ : 0 < μ)
    (α_bare : ℝ → ℝ) (hα : ∀ Λ, 0 < α_bare Λ) :
    Tendsto (fun Λ => renormalizedCoupling β₀ μ Λ (α_bare Λ)) atTop (nhds 0) :=
  moscow_zero_limit hβ hμ α_bare (Eventually.of_forall hα)

/-- **Photon Propagator Dressing Function `d_l(k²)`** from Landau–Abrikosov–Khalatnikov (1954):
In the transverse photon Green function `D_{μν}(k) = (1 / k²) d_l(k²) (g_{μν} - k_μ k_ν / k²)`,
summing the leading logarithmic vacuum-polarization diagrams gives
`d_l(k²) = 1 / (1 - β₀ α₀ log(k² / m²))`, where `β₀ = 1 / (3 π)` for single-flavor QED. -/
noncomputable def photonDressing (β₀ m α₀ kSq : ℝ) : ℝ :=
  1 / (1 - β₀ * α₀ * Real.log (kSq / m ^ 2))

/-- Normalization of the photon dressing function at the mass shell `k² = m²`:
`d_l(m²) = 1`. -/
theorem photonDressing_at_mass (β₀ α₀ : ℝ) {m : ℝ} (hm : m ≠ 0) :
    photonDressing β₀ m α₀ (m ^ 2) = 1 := by
  have hsq : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
  simp [photonDressing, div_self hsq]

/-- Exact relation between the photon dressing function and the running coupling:
`α₀ d_l(Q²) = α(Q)`. -/
theorem photonDressing_mul_coupling (β₀ m α₀ Q : ℝ) :
    α₀ * photonDressing β₀ m α₀ (Q ^ 2) = runningCouplingScale β₀ m α₀ Q := by
  unfold photonDressing runningCouplingScale runningCoupling
  ring

/-- Auxiliary identity: `β₀ α₀ log((landauScale β₀ m α₀)² / m²) = 1`. -/
lemma beta_mul_log_landauScale_sq {β₀ m α₀ : ℝ}
    (hβ : β₀ ≠ 0) (hm : 0 < m) (hα : α₀ ≠ 0) :
    β₀ * α₀ * Real.log ((landauScale β₀ m α₀) ^ 2 / m ^ 2) = 1 := by
  have hdiv : (landauScale β₀ m α₀) ^ 2 / m ^ 2 = (landauScale β₀ m α₀ / m) ^ 2 := by
    rw [div_pow]
  rw [hdiv, Real.log_pow]
  push_cast
  unfold landauScale
  rw [mul_div_cancel_left₀ _ (ne_of_gt hm), Real.log_exp]
  field_simp

/-- **Vacuum Polarization / Charge Screening:**
For `m² < k² < Λ_L²`, the photon dressing function strictly exceeds `1` (`d_l(k²) > 1`),
reflecting electric charge screening by virtual electron–positron pairs (the effective charge
grows at higher momentum / shorter distances). -/
theorem photonDressing_gt_one_screening {β₀ m α₀ kSq : ℝ}
    (hβ : 0 < β₀) (hm : 0 < m) (hα : 0 < α₀)
    (hlo : m ^ 2 < kSq) (hhi : kSq < (landauScale β₀ m α₀) ^ 2) :
    1 < photonDressing β₀ m α₀ kSq := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hkpos : 0 < kSq := lt_trans hm2 hlo
  have hlog_pos : 0 < Real.log (kSq / m ^ 2) := Real.log_pos ((one_lt_div hm2).mpr hlo)
  have hlog_lt : Real.log (kSq / m ^ 2) < Real.log ((landauScale β₀ m α₀) ^ 2 / m ^ 2) :=
    Real.log_lt_log (div_pos hkpos hm2) (div_lt_div_of_pos_right hhi hm2)
  have hprod_lt : β₀ * α₀ * Real.log (kSq / m ^ 2) < 1 := by
    have h1 := beta_mul_log_landauScale_sq (ne_of_gt hβ) hm (ne_of_gt hα)
    have hβα : 0 < β₀ * α₀ := mul_pos hβ hα
    nlinarith
  have hprod_pos : 0 < β₀ * α₀ * Real.log (kSq / m ^ 2) := by positivity
  unfold photonDressing
  rw [one_lt_div (by linarith)]
  linarith

/-- **Violation of Källén–Lehmann Positivity (Ghost Regime):**
Above the Landau pole (`k² > Λ_L²`), the photon dressing function becomes strictly negative
(`d_l(k²) < 0`), indicating an unphysical ghost state of negative norm. -/
theorem photonDressing_neg_above_pole {β₀ m α₀ kSq : ℝ}
    (hβ : 0 < β₀) (hm : 0 < m) (hα : 0 < α₀)
    (hhi : (landauScale β₀ m α₀) ^ 2 < kSq) :
    photonDressing β₀ m α₀ kSq < 0 := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hL2 : 0 < (landauScale β₀ m α₀) ^ 2 := pow_pos (landauScale_pos β₀ α₀ hm) 2
  have hlog_gt : Real.log ((landauScale β₀ m α₀) ^ 2 / m ^ 2) < Real.log (kSq / m ^ 2) :=
    Real.log_lt_log (div_pos hL2 hm2) (div_lt_div_of_pos_right hhi hm2)
  have hprod_gt : 1 < β₀ * α₀ * Real.log (kSq / m ^ 2) := by
    have h1 := beta_mul_log_landauScale_sq (ne_of_gt hβ) hm (ne_of_gt hα)
    have hβα : 0 < β₀ * α₀ := mul_pos hβ hα
    nlinarith
  unfold photonDressing
  exact div_neg_of_pos_of_neg zero_lt_one (by linarith)

/-- **Unphysical Ghost Pole (Left Limit):**
As `k² → (Λ_L²)⁻`, `photonDressing β₀ m α₀ kSq → +∞`. -/
theorem photonDressing_ghost_pole_left {β₀ m α₀ : ℝ}
    (hβ : 0 < β₀) (hm : 0 < m) (hα : 0 < α₀) :
    Tendsto (photonDressing β₀ m α₀)
      (nhdsWithin ((landauScale β₀ m α₀) ^ 2) (Iio ((landauScale β₀ m α₀) ^ 2))) atTop := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hL2 : 0 < (landauScale β₀ m α₀) ^ 2 := pow_pos (landauScale_pos β₀ α₀ hm) 2
  have h1 := beta_mul_log_landauScale_sq (ne_of_gt hβ) hm (ne_of_gt hα)
  have hden_lim : Tendsto (fun kSq => 1 - β₀ * α₀ * Real.log (kSq / m ^ 2))
      (nhdsWithin ((landauScale β₀ m α₀) ^ 2) (Iio ((landauScale β₀ m α₀) ^ 2)))
      (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hne : (landauScale β₀ m α₀) ^ 2 / m ^ 2 ≠ 0 := ne_of_gt (div_pos hL2 hm2)
      have hrat : ContinuousAt (fun kSq : ℝ => kSq / m ^ 2) ((landauScale β₀ m α₀) ^ 2) :=
        continuousAt_id.div_const (m ^ 2)
      have hlogc : ContinuousAt (fun kSq : ℝ => Real.log (kSq / m ^ 2))
          ((landauScale β₀ m α₀) ^ 2) :=
        hrat.log hne
      have hcont : ContinuousAt (fun kSq : ℝ => 1 - β₀ * α₀ * Real.log (kSq / m ^ 2))
          ((landauScale β₀ m α₀) ^ 2) :=
        continuousAt_const.sub (continuousAt_const.mul hlogc)
      have h0 : 1 - β₀ * α₀ * Real.log ((landauScale β₀ m α₀) ^ 2 / m ^ 2) = 0 := by linarith
      rw [← h0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · have hpos_ev : ∀ᶠ kSq in
          nhdsWithin ((landauScale β₀ m α₀) ^ 2) (Iio ((landauScale β₀ m α₀) ^ 2)), 0 < kSq :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hL2)
      filter_upwards [self_mem_nhdsWithin, hpos_ev] with kSq hklt hkpos
      have hklt' : kSq < (landauScale β₀ m α₀) ^ 2 := mem_Iio.mp hklt
      have hlog_lt : Real.log (kSq / m ^ 2) < Real.log ((landauScale β₀ m α₀) ^ 2 / m ^ 2) :=
        Real.log_lt_log (div_pos hkpos hm2) (div_lt_div_of_pos_right hklt' hm2)
      have hβα : 0 < β₀ * α₀ := mul_pos hβ hα
      show 0 < 1 - β₀ * α₀ * Real.log (kSq / m ^ 2)
      nlinarith
  refine (tendsto_inv_nhdsGT_zero.comp hden_lim).congr (fun kSq => ?_)
  unfold photonDressing
  simp [one_div]

/-- **Unphysical Ghost Pole (Right Limit):**
As `k² → (Λ_L²)⁺`, `photonDressing β₀ m α₀ kSq → -∞`, confirming that the pole changes sign
from `+∞` to `-∞` (negative residue ghost pole). -/
theorem photonDressing_ghost_pole_right {β₀ m α₀ : ℝ}
    (hβ : 0 < β₀) (hm : 0 < m) (hα : 0 < α₀) :
    Tendsto (photonDressing β₀ m α₀)
      (nhdsWithin ((landauScale β₀ m α₀) ^ 2) (Ioi ((landauScale β₀ m α₀) ^ 2))) atBot := by
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hL2 : 0 < (landauScale β₀ m α₀) ^ 2 := pow_pos (landauScale_pos β₀ α₀ hm) 2
  have h1 := beta_mul_log_landauScale_sq (ne_of_gt hβ) hm (ne_of_gt hα)
  have hden_lim : Tendsto (fun kSq => 1 - β₀ * α₀ * Real.log (kSq / m ^ 2))
      (nhdsWithin ((landauScale β₀ m α₀) ^ 2) (Ioi ((landauScale β₀ m α₀) ^ 2)))
      (nhdsWithin 0 (Iio 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hne : (landauScale β₀ m α₀) ^ 2 / m ^ 2 ≠ 0 := ne_of_gt (div_pos hL2 hm2)
      have hrat : ContinuousAt (fun kSq : ℝ => kSq / m ^ 2) ((landauScale β₀ m α₀) ^ 2) :=
        continuousAt_id.div_const (m ^ 2)
      have hlogc : ContinuousAt (fun kSq : ℝ => Real.log (kSq / m ^ 2))
          ((landauScale β₀ m α₀) ^ 2) :=
        hrat.log hne
      have hcont : ContinuousAt (fun kSq : ℝ => 1 - β₀ * α₀ * Real.log (kSq / m ^ 2))
          ((landauScale β₀ m α₀) ^ 2) :=
        continuousAt_const.sub (continuousAt_const.mul hlogc)
      have h0 : 1 - β₀ * α₀ * Real.log ((landauScale β₀ m α₀) ^ 2 / m ^ 2) = 0 := by linarith
      rw [← h0]
      exact hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with kSq hkgt
      have hkgt' : (landauScale β₀ m α₀) ^ 2 < kSq := mem_Ioi.mp hkgt
      have hlog_gt : Real.log ((landauScale β₀ m α₀) ^ 2 / m ^ 2) < Real.log (kSq / m ^ 2) :=
        Real.log_lt_log (div_pos hL2 hm2) (div_lt_div_of_pos_right hkgt' hm2)
      have hβα : 0 < β₀ * α₀ := mul_pos hβ hα
      show 1 - β₀ * α₀ * Real.log (kSq / m ^ 2) < 0
      nlinarith
  refine (tendsto_inv_nhdsLT_zero.comp hden_lim).congr (fun kSq => ?_)
  unfold photonDressing
  simp [one_div]

/-!
## 4. Sharp Dichotomy with Asymptotic Freedom (`β₀ < 0`)
-/

/-- For `β₀ < 0` and `α₀ > 0`, the denominator `1 - β₀ α₀ t` is strictly positive for every
`t > landauPole β₀ α₀` (in particular for all `t ≥ 0`). -/
lemma one_sub_mul_pos_of_gt_ir_pole {β₀ α₀ t : ℝ} (hβ : β₀ < 0) (hα : 0 < α₀)
    (ht : landauPole β₀ α₀ < t) : 0 < 1 - β₀ * α₀ * t := by
  have hβα : β₀ * α₀ < 0 := mul_neg_of_neg_of_pos hβ hα
  have hlt : β₀ * α₀ * t < 1 := by
    have := (div_lt_iff_of_neg hβα).mp ht
    linarith
  linarith

/-- **Global Ultraviolet Existence under Asymptotic Freedom (`β₀ < 0`):**
When the one-loop beta coefficient has the opposite sign (`β₀ < 0`, as in non-Abelian
Yang–Mills / QCD discovered by Gross, Wilczek, and Politzer in 1973), the identical RG
equation `α'(t) = β₀ α(t)²` admits a global positive solution for ALL `t ≥ 0`, bounded above
by `α₀` and free of any UV Landau pole. -/
theorem asymptotic_freedom_global {β₀ α₀ : ℝ} (hβ : β₀ < 0) (hα : 0 < α₀) :
    ∀ t ≥ 0,
      0 < runningCoupling β₀ α₀ t ∧
      runningCoupling β₀ α₀ t ≤ α₀ ∧
      HasDerivAt (runningCoupling β₀ α₀) (β₀ * (runningCoupling β₀ α₀ t) ^ 2) t := by
  intro t ht
  have hden_ge : 1 ≤ 1 - β₀ * α₀ * t := by
    have : β₀ * α₀ * t ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (le_of_lt (mul_neg_of_neg_of_pos hβ hα)) ht
    linarith
  have hden_pos : 0 < 1 - β₀ * α₀ * t := lt_of_lt_of_le zero_lt_one hden_ge
  refine ⟨div_pos hα hden_pos, ?_, runningCoupling_solves_rg (ne_of_gt hden_pos)⟩
  unfold runningCoupling
  exact div_le_self (le_of_lt hα) hden_ge

/-- Under asymptotic freedom (`β₀ < 0`, `α₀ > 0`), the running coupling is strictly decreasing
on `(t_IR, +∞)` (and in particular for all `t ≥ 0`). -/
theorem asymptotic_freedom_strictAnti {β₀ α₀ : ℝ} (hβ : β₀ < 0) (hα : 0 < α₀) :
    StrictAntiOn (runningCoupling β₀ α₀) (Ioi (landauPole β₀ α₀)) := by
  intro s hs t ht hst
  unfold runningCoupling
  have hds : 0 < 1 - β₀ * α₀ * s := one_sub_mul_pos_of_gt_ir_pole hβ hα hs
  have hdt : 0 < 1 - β₀ * α₀ * t := one_sub_mul_pos_of_gt_ir_pole hβ hα ht
  have hβα : β₀ * α₀ < 0 := mul_neg_of_neg_of_pos hβ hα
  have hdl : 1 - β₀ * α₀ * s < 1 - β₀ * α₀ * t := by nlinarith
  exact div_lt_div_of_pos_left hα hds hdl

/-- **Ultraviolet Asymptotic Freedom (`lim_{t → +∞} α(t) = 0`):**
For `β₀ < 0` and `α₀ > 0`, the running coupling vanishes in the ultraviolet limit `t → +∞`. -/
theorem asymptotic_freedom_uv_limit {β₀ α₀ : ℝ} (hβ : β₀ < 0) (hα : 0 < α₀) :
    Tendsto (runningCoupling β₀ α₀) atTop (nhds 0) := by
  have hpos : 0 < (-β₀) * α₀ := mul_pos (neg_pos.mpr hβ) hα
  have hden : Tendsto (fun t : ℝ => 1 - β₀ * α₀ * t) atTop atTop := by
    have h1 : Tendsto (fun t : ℝ => ((-β₀) * α₀) * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hpos tendsto_id
    have h2 : Tendsto (fun t : ℝ => 1 + ((-β₀) * α₀) * t) atTop atTop :=
      Filter.tendsto_atTop_add_const_left atTop (1 : ℝ) h1
    refine h2.congr (fun t => ?_)
    ring
  have hinv : Tendsto (fun t : ℝ => (1 - β₀ * α₀ * t)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hmul : Tendsto (fun t : ℝ => α₀ * (1 - β₀ * α₀ * t)⁻¹) atTop (nhds 0) := by
    simpa using hinv.const_mul α₀
  refine hmul.congr (fun t => ?_)
  unfold runningCoupling
  rw [div_eq_mul_inv]

/-- **Infrared Landau Pole (Confinement Scale) under `β₀ < 0`:**
Instead of a UV Landau pole, an asymptotically free theory (`β₀ < 0`, `α₀ > 0`) has its pole
in the **infrared** at `t_IR = 1 / (β₀ α₀) < 0`, with `runningCoupling β₀ α₀ t → +∞` as
`t → t_IR⁺`. -/
theorem asymptotic_freedom_ir_pole {β₀ α₀ : ℝ} (hβ : β₀ < 0) (hα : 0 < α₀) :
    landauPole β₀ α₀ < 0 ∧
      Tendsto (runningCoupling β₀ α₀)
        (nhdsWithin (landauPole β₀ α₀) (Ioi (landauPole β₀ α₀))) atTop := by
  have hβα : β₀ * α₀ < 0 := mul_neg_of_neg_of_pos hβ hα
  have hβne : β₀ ≠ 0 := ne_of_lt hβ
  have hαne : α₀ ≠ 0 := ne_of_gt hα
  refine ⟨div_neg_of_pos_of_neg zero_lt_one hβα, ?_⟩
  have hden_lim : Tendsto (fun t => 1 - β₀ * α₀ * t)
      (nhdsWithin (landauPole β₀ α₀) (Ioi (landauPole β₀ α₀))) (nhdsWithin 0 (Ioi 0)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hcont : Continuous (fun t => 1 - β₀ * α₀ * t) := by fun_prop
      have h0 : 1 - β₀ * α₀ * landauPole β₀ α₀ = 0 := by
        unfold landauPole
        field_simp
        ring
      rw [← h0]
      exact (hcont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact one_sub_mul_pos_of_gt_ir_pole hβ hα ht
  have hinv := tendsto_inv_nhdsGT_zero.comp hden_lim
  have hmul := Filter.Tendsto.const_mul_atTop hα hinv
  refine hmul.congr (fun t => ?_)
  unfold runningCoupling
  simp [div_eq_mul_inv]

/-!
## 5. Exact Physical QED Numerical Scale Bounds
-/

/-- **Exact QED Landau Pole Scale Lower Bound (`N_f = 1`, `α₀ < 1 / 137`):**
For single-flavor QED (`β₀ = 1 / (3 π)`) with fine-structure constant `0 < α₀ < 1 / 137`,
the logarithmic Landau pole satisfies `landauPole (qedBeta 1) α₀ > 137 * 3 * π > 1290`. -/
theorem qed_landau_pole_lower_bound {α₀ : ℝ} (hα : 0 < α₀) (hα_lt : α₀ < 1 / 137) :
    1290 < 137 * 3 * Real.pi ∧ 137 * 3 * Real.pi < landauPole (qedBeta 1) α₀ := by
  have hpi : (3.1415 : ℝ) < Real.pi := Real.pi_gt_d4
  refine ⟨by linarith, ?_⟩
  unfold landauPole qedBeta
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hrew : 1 / (1 / (3 * Real.pi) * α₀) = 3 * Real.pi / α₀ := by
    field_simp
  rw [hrew, lt_div_iff₀ hα]
  nlinarith

/-- **QED Landau Energy Ratio Lower Bound:**
For `N_f = 1` (`β₀ = 1 / (3 π)`), electron mass `m_e > 0`, and `0 < α₀ < 1 / 137`,
the Landau energy scale satisfies `Λ_L / m_e = exp(3 π / (2 α₀)) > exp 645`
(more than `10^280`, far above the Planck scale). -/
theorem qed_landau_scale_ratio_lower_bound {m_e α₀ : ℝ}
    (hm : 0 < m_e) (hα : 0 < α₀) (hα_lt : α₀ < 1 / 137) :
    Real.exp 645 < landauScale (qedBeta 1) m_e α₀ / m_e := by
  have hbound := qed_landau_pole_lower_bound hα hα_lt
  unfold landauScale
  rw [mul_div_cancel_left₀ _ (ne_of_gt hm)]
  apply Real.exp_lt_exp.mpr
  have hrew : 1 / (2 * qedBeta 1 * α₀) = landauPole (qedBeta 1) α₀ / 2 := by
    unfold landauPole
    ring
  rw [hrew]
  linarith

end SovietLean.LandauAbrikosovKhalatnikov1954
