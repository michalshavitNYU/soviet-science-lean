## Background

In spring 1954, L. D. Landau, A. A. Abrikosov, and I. M. Khalatnikov published a rapid-fire
trio of notes in *Doklady Akademii Nauk SSSR*, vol. 95 (pp. 497–500, 773–776, and 1177–1180),
followed by a fourth note on the electron mass (vol. 96, pp. 261–264). Working in the Landau
gauge and summing the entire leading-logarithmic ("parquet" / chain-of-bubbles) series of
Dyson–Schwinger equations at momenta $k^2 \gg m^2$, they derived in this third paper (p. 1177)
the asymptotic form of the transverse photon Green function $D_{\mu\nu}(k) = \frac{1}{k^2} d_l(k^2)
\bigl(g_{\mu\nu} - \frac{k_\mu k_\nu}{k^2}\bigr)$ and the effective fine-structure constant
$\alpha(k^2)$.

Their formula revealed a profound, entirely unexpected crisis in perturbative quantum
electrodynamics (independently approached from the renormalization-group side by Gell-Mann and
Low in the same year, 1954):

1. **Running coupling & vacuum polarization:** Virtual electron–positron pairs screen electric
   charge at long distances, so the effective fine-structure constant $\alpha(Q^2)$ increases
   with momentum transfer $Q^2$:
   $$\alpha(Q^2) = \frac{\alpha(\mu^2)}{1 - \dfrac{\alpha(\mu^2)}{3\pi}\ln\!\left(\dfrac{Q^2}{\mu^2}\right)}.$$
2. **The Landau pole:** At a finite (though exponentially huge) momentum scale
   $\Lambda_L = \mu \exp\!\bigl(\frac{3\pi}{2\alpha(\mu^2)}\bigr)$, the denominator vanishes and
   $\alpha(Q^2)$ blows up to $+\infty$, crossing over to $-\infty$ above $\Lambda_L$ and
   producing an unphysical **ghost pole** in the photon propagator violating Källén–Lehmann
   spectral positivity.
3. **The "zero-charge" (Moscow zero) paradox:** Introducing a finite ultraviolet cutoff
   $\Lambda > \mu$ and a bare coupling $\alpha_\Lambda > 0$, the renormalized coupling at scale
   $\mu$ satisfies
   $$\alpha_{\mathrm{ren}}(\mu; \Lambda, \alpha_\Lambda)
     = \frac{\alpha_\Lambda}{1 + \dfrac{\alpha_\Lambda}{3\pi}\ln\!\left(\dfrac{\Lambda^2}{\mu^2}\right)}
     < \frac{3\pi}{\ln(\Lambda^2 / \mu^2)},$$
   independently of how large $\alpha_\Lambda$ is taken. Removing the cutoff $\Lambda \to \infty$
   forces $\alpha_{\mathrm{ren}} \to 0$: a strictly local, non-trivial continuum QED appears
   impossible in the leading-logarithmic approximation.

This "Moscow zero" led Landau and Pomeranchuk (1955) to question the consistency of local
quantum field theory altogether—an impasse resolved nearly two decades later by the 1973
discovery of **asymptotic freedom** in non-Abelian Yang–Mills theories (Gross, Wilczek,
Politzer), where reversing the sign of the one-loop beta coefficient ($\beta_0 < 0$) eliminates
the UV Landau pole, sends $\alpha(Q^2) \to 0$ as $Q \to \infty$, and moves the pole into the
infrared (the QCD confinement scale $\Lambda_{\mathrm{QCD}}$).

Because the 1954 paper is still in copyright, this entry hosts no translation or scan; it
provides mathematical notes and a complete Lean 4 formalization of the one-loop RG equation,
Landau pole blow-up, RG-invariant scale, zero-charge theorem, photon propagator screening and
ghost pole, asymptotic-freedom dichotomy, and numerical QED scale bounds.

## Mathematical summary

### 1. One-loop QED renormalization-group ODE, uniqueness, and flow

For $N_f$ charged Dirac fermion flavors of unit charge, the one-loop QED beta coefficient in the
logarithmic squared-momentum variable $t = \ln(Q^2 / \mu^2)$ is
$$\beta_0 = \frac{N_f}{3\pi} > 0 \qquad \bigl(\beta_0 = \tfrac{1}{3\pi} \text{ for } N_f = 1\bigr).$$
The one-loop running coupling $\alpha(t)$ satisfies the Riccati/Bernoulli RG equation
$$\frac{d\alpha}{dt} = \beta_0 \alpha^2, \qquad \alpha(0) = \alpha_0,$$
equivalently $\dfrac{d\alpha}{du} = 2\beta_0 \alpha^2$ in $u = \ln(Q/\mu)$ (since $t = 2u$),
and equivalently the Callan–Symanzik energy-scale ODE
$$Q \frac{d\alpha}{dQ} = 2\beta_0 \alpha(Q)^2 = \frac{2 N_f}{3\pi}\alpha(Q)^2.$$

Its closed-form solution is
$$\alpha(t) = \frac{\alpha_0}{1 - \beta_0 \alpha_0 t},$$
which is strictly positive and strictly increasing on $(-\infty, t_L)$, where
$t_L = \dfrac{1}{\beta_0 \alpha_0}$ is the logarithmic Landau pole. Along any nonvanishing
solution of $\alpha' = \beta_0 \alpha^2$, differentiating the reciprocal gives
$\frac{d}{dt}\bigl(\alpha(t)^{-1}\bigr) = -\beta_0$, whence $\alpha(t)^{-1} = \alpha_0^{-1} - \beta_0 t$
on any closed interval containing $0$. This establishes both **global uniqueness** and exact
**RG semigroup (flow) invariance**:
$$\alpha\bigl(\alpha(\alpha_0, s), t\bigr) = \alpha(\alpha_0, s + t).$$

### 2. The Landau pole and RG-invariant energy scale

For $\beta_0 > 0$ and $\alpha_0 > 0$:

- **Blow-up and sign flip:** $\lim_{t \to t_L^-} \alpha(t) = +\infty$ and
  $\lim_{t \to t_L^+} \alpha(t) = -\infty$.
- **Finite-scale obstruction:** No positive differentiable function $\alpha : \mathbb{R} \to \mathbb{R}$
  on $[0, t_L]$ can solve $\alpha'(t) = \beta_0 \alpha(t)^2$ with $\alpha(0) = \alpha_0$,
  because reciprocal linearity forces $\alpha(t_L)^{-1} = \alpha_0^{-1} - \beta_0 t_L = 0$,
  contradicting $\alpha(t_L) \neq 0$.
- **Dimensional transmutation & RG invariance:** Defining the Landau energy scale
  $$\Lambda_L(\mu, \alpha_\mu) = \mu \exp\!\left(\frac{1}{2\beta_0 \alpha_\mu}\right),$$
  the running coupling collapses to a single-parameter function of $Q / \Lambda_L$:
  $$\alpha(Q) = \frac{1}{2\beta_0 \ln(\Lambda_L / Q)},$$
  and $\Lambda_L\bigl(Q, \alpha(Q)\bigr) = \Lambda_L(\mu, \alpha_\mu)$ identically for all
  $0 < Q < \Lambda_L$.

### 3. The zero-charge ("Moscow zero") theorem and photon propagator dressing

Writing the renormalized coupling at scale $\mu$ in terms of an ultraviolet cutoff $\Lambda > \mu$
and bare coupling $\alpha_\Lambda > 0$,
$$\alpha_{\mathrm{ren}}(\mu; \Lambda, \alpha_\Lambda)
  = \frac{\alpha_\Lambda}{1 + \beta_0 \alpha_\Lambda \ln(\Lambda^2 / \mu^2)},$$
running $\alpha_{\mathrm{ren}}$ back up from $\mu$ to $\Lambda$ recovers $\alpha_\Lambda$. For
every $\beta_0 > 0$, $\Lambda > \mu > 0$, and **every** $\alpha_\Lambda > 0$ (no matter how large),
$$0 < \alpha_{\mathrm{ren}}(\mu; \Lambda, \alpha_\Lambda) < \frac{1}{\beta_0 \ln(\Lambda^2 / \mu^2)},$$
with $\lim_{\alpha_\Lambda \to +\infty} \alpha_{\mathrm{ren}}(\mu; \Lambda, \alpha_\Lambda)
= \dfrac{1}{\beta_0 \ln(\Lambda^2 / \mu^2)}$. By the squeeze theorem, for **any** positive
bare-coupling family $\alpha_{\mathrm{bare}}(\Lambda) > 0$ (even diverging arbitrarily fast),
$$\lim_{\Lambda \to +\infty} \alpha_{\mathrm{ren}}\bigl(\mu; \Lambda, \alpha_{\mathrm{bare}}(\Lambda)\bigr) = 0.$$

The photon propagator dressing function
$$d_l(k^2) = \frac{1}{1 - \beta_0 \alpha_0 \ln(k^2 / m^2)}$$
satisfies $d_l(m^2) = 1$, $\alpha_0 d_l(Q^2) = \alpha(Q)$, $d_l(k^2) > 1$ for
$m^2 < k^2 < \Lambda_L^2$ (vacuum polarization / charge screening), and $d_l(k^2) < 0$ for
$k^2 > \Lambda_L^2$ (violating Källén–Lehmann positivity), with $d_l(k^2) \to +\infty$ as
$k^2 \to (\Lambda_L^2)^-$ and $d_l(k^2) \to -\infty$ as $k^2 \to (\Lambda_L^2)^+$ (an unphysical
ghost pole of negative residue).

### 4. Sharp dichotomy with asymptotic freedom ($\beta_0 < 0$)

When $\beta_0 < 0$ and $\alpha_0 > 0$, the exact same differential equation
$\alpha'(t) = \beta_0 \alpha(t)^2$ has completely reversed ultraviolet/infrared behavior:

- **Global UV solution:** $0 < \alpha(t) \le \alpha_0$ for all $t \ge 0$, strictly decreasing on
  $(t_{\mathrm{IR}}, +\infty)$, with $\lim_{t \to +\infty} \alpha(t) = 0$.
- **Infrared pole:** The singularity moves to $t_{\mathrm{IR}} = \dfrac{1}{\beta_0 \alpha_0} < 0$,
  with $\lim_{t \to t_{\mathrm{IR}}^+} \alpha(t) = +\infty$ (the strong-coupling confinement scale).

### 5. Exact physical QED numerical scale bound

For single-flavor QED ($N_f = 1$, $\beta_0 = \frac{1}{3\pi}$) and fine-structure constant
$0 < \alpha_0 < \frac{1}{137}$, using $\pi > 3.1415$ yields
$$t_L = \frac{3\pi}{\alpha_0} > 137 \cdot 3\pi > 1290, \qquad
  \frac{\Lambda_L}{m_e} = \exp\!\left(\frac{3\pi}{2\alpha_0}\right) > e^{645} > 10^{280},$$
vastly above the Planck scale ($M_{\mathrm{Pl}} / m_e \approx 2.4 \times 10^{22}$), explaining
why perturbative QED remains empirically valid over all accessible laboratory energies despite
its formal ultraviolet inconsistency.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Equivalence of $\ln(Q^2/\mu^2)$ and $\ln(Q/\mu)$ running couplings | `runningCouplingScale_eq_logQ` | proved |
| One-loop RG ODE solution $d\alpha/dt = \beta_0 \alpha^2$ | `runningCoupling_solves_rg` | proved |
| Linear-log & Callan–Symanzik energy ODE ($Q\,d\alpha/dQ = 2\beta_0 \alpha^2$) | `runningCouplingLogQ_solves_rg`, `runningCouplingScale_callan_symanzik` | proved |
| Global uniqueness of RG ODE solutions | `rg_ode_unique` | proved |
| RG semigroup / flow invariance (log & scale variables) | `runningCoupling_flow`, `runningCouplingScale_flow` | proved |
| Landau pole blow-up ($t \to t_L^-$) & ghost sign flip ($t \to t_L^+$) | `landau_pole_blowup`, `landau_pole_blowup_right` | proved |
| Finite-scale obstruction to positive solutions on $[0, t_L]$ | `no_global_positive_solution` | proved |
| Dimensional transmutation & RG invariance of $\Lambda_L$ | `runningCouplingScale_eq_inv_log_landauScale`, `landauScale_rg_invariant` | proved |
| Energy-scale blow-up as $Q \to \Lambda_L^-$ | `runningCouplingScale_blowup` | proved |
| Uniform bare-coupling-independent upper bound | `moscow_zero_uniform_bound` | proved |
| Infinite-bare-coupling saturation limit at fixed $\Lambda$ | `renormalizedCoupling_tendsto_max_as_bare_atTop` | proved |
| Zero-charge ("Moscow zero") limit theorem ($\Lambda \to \infty$) | `moscow_zero_limit`, `moscow_zero_theorem` | proved |
| Photon dressing screening ($d_l > 1$) & negativity above $\Lambda_L^2$ | `photonDressing_gt_one_screening`, `photonDressing_neg_above_pole` | proved |
| Photon propagator ghost pole ($+\infty$ / $-\infty$ limits at $\Lambda_L^2$) | `photonDressing_ghost_pole_left`, `photonDressing_ghost_pole_right` | proved |
| Asymptotic freedom global UV existence & $\alpha(t) \to 0$ ($\beta_0 < 0$) | `asymptotic_freedom_global`, `asymptotic_freedom_uv_limit` | proved |
| Infrared Landau pole ($t_{\mathrm{IR}} < 0$) for $\beta_0 < 0$ | `asymptotic_freedom_ir_pole` | proved |
| QED numerical Landau scale bounds ($t_L > 1290$, $\Lambda_L / m_e > e^{645}$) | `qed_landau_pole_lower_bound`, `qed_landau_scale_ratio_lower_bound` | proved |

## How the formal statements match the paper

- **Leading-logarithmic resummation as an RG ODE:** Landau, Abrikosov, and Khalatnikov (1954)
  summed the leading-logarithmic Dyson–Schwinger integral equation for the transverse photon
  polarization operator to arrive directly at $d_l(k^2) = \bigl[1 - \frac{e^2}{3\pi} \ln(k^2/m^2)\bigr]^{-1}$
  (in Heaviside–Lorentz units with $\alpha = e^2/(4\pi)$ replaced by $e^2$ in their Gaussian-like
  conventions, i.e. $\alpha_0 / (3\pi)$ in modern fine-structure units). Section 1 formalizes
  this formula as the unique solution of the one-loop renormalization-group ODE in both
  $t = \ln(Q^2/\mu^2)$, $u = \ln(Q/\mu)$, and physical momentum $Q$.
- **Moscow zero without assuming bounded bare coupling:** A subtle point emphasized by Landau,
  Abrikosov, and Khalatnikov (and later Landau–Pomeranchuk) is that the zero-charge limit does
  not merely occur for fixed bare charge $e_1$; even if the bare coupling $\alpha_\Lambda$ is
  allowed to diverge arbitrarily rapidly as $\Lambda \to \infty$, the uniform bound
  `moscow_zero_uniform_bound` forces `moscow_zero_limit` / `moscow_zero_theorem` unconditionally.
- **Ghost pole and Källén–Lehmann breakdown:** The sign change of `photonDressing` from $+\infty$
  to $-\infty$ across $k^2 = \Lambda_L^2$ (`photonDressing_ghost_pole_left`,
  `photonDressing_ghost_pole_right`, `photonDressing_neg_above_pole`) formalizes the exact
  analytic pathology that violates spectral positivity of the photon propagator.
