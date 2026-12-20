## Background

In 1970, V. E. Zakharov and R. Z. Sagdeev published a short, landmark note in *Doklady
Akademii Nauk SSSR* (vol. 192, no. 2, pp. 297–300; English translation in *Soviet Physics –
Doklady* **15**, 439–441) deriving the exact Kolmogorov-like stationary power-law spectrum
of **three-dimensional weak acoustic turbulence**:
$$E(k) \propto (\rho \, P \, c)^{1/2} \, k^{-3/2}, \qquad n(k) \propto k^{-9/2}.$$
Building on Zakharov's conformal-transformation method for wave kinetic equations (originally
introduced for capillary and gravity waves in the mid-1960s), this paper became one of the
cornerstones of modern **weak wave turbulence** theory—providing an explicit, analytically
solvable cascade spectrum in compressible fluid dynamics and plasma physics that stands in
sharp contrast to Kolmogorov's incompressible $k^{-5/3}$ law (1941) and to Kadomtsev–Petviashvili's
shock-dominated $k^{-2}$ acoustic spectrum (1973).

Because the paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the kinetic-equation, conformal-folding,
locality, flux-sign, conservation, and dimensional-analysis theorems.

## What the paper does

### 1. Isotropic 3D acoustic wave kinetic equation

Consider weakly nonlinear isotropic acoustic waves in three dimensions with linear dispersion
relation $\omega_k = c k$ (strictly speaking, the weakly dispersive limit $\omega_k = c k(1 + \beta k^2)$
as $\beta \to 0^+$ that permits near-collinear three-wave resonances $\mathbf{k} = \mathbf{k}_1 + \mathbf{k}_2$,
$\omega_k = \omega_{k_1} + \omega_{k_2}$). The squared three-wave interaction matrix element is
$$|V_{k, k_1, k_2}|^2 = \gamma \, k k_1 k_2 \qquad (\text{homogeneous of degree } 3),$$
where $\gamma > 0$ depends on the equilibrium fluid density $\rho$, sound speed $c$, and adiabatic
nonlinearity index. Integrating the resonant delta functions $\delta^3(\mathbf{k} - \mathbf{k}_1 - \mathbf{k}_2)
\delta(c k - c k_1 - c k_2)$ over solid angles yields a phase-space factor proportional to
$k_1 k_2 / k$, which multiplies $|V_{k, k_1, k_2}|^2 \propto k k_1 k_2$ to produce the
angle-integrated isotropic collision kernel
$$K(k_1, k_2) = k_1^2 k_2^2 \qquad (\text{homogeneous of degree } 4).$$
With the three-wave distribution bracket
$$\Delta_n(k, k_1, k_2) = n(k_1) n(k_2) - n(k)\bigl(n(k_1) + n(k_2)\bigr),$$
the isotropic wave kinetic equation takes the form $\partial_t n(k) = \operatorname{St}[n](k)$
(absorbing the positive overall prefactor into the time unit), where
$$\operatorname{St}[n](k)
  = \int_0^k I_{\mathrm{dec}}(n, k, k_1)\,dk_1
  - 2 \int_k^\infty I_{\mathrm{mrg}}(n, k, k_1)\,dk_1,$$
with decay integrand $I_{\mathrm{dec}}(n, k, k_1) = k_1^2 (k - k_1)^2 \Delta_n(k, k_1, k - k_1)$
and merging integrand $I_{\mathrm{mrg}}(n, k, k_1) = k_1^2 (k_1 - k)^2 \Delta_n(k_1, k, k_1 - k)$.
The 1D energy spectrum per unit wavenumber is $E(k) = 4\pi k^2 (c k) n(k) = 4\pi c k^3 n(k)$.

### 2. Rayleigh–Jeans thermodynamic equilibrium

For the thermal equipartition distribution $n(k) = A k^{-1}$ (with $A = T / c > 0$), the
three-wave bracket vanishes identically on both resonant manifolds:
$$\Delta_{A r^{-1}}(k, k_1, k - k_1) = A^2 \left(\frac{1}{k_1(k - k_1)} - \frac{1}{k}\left(\frac{1}{k_1} + \frac{1}{k - k_1}\right)\right) = 0,$$
and identically for merging ($k_1 = k + (k_1 - k)$). Hence $\operatorname{St}[A r^{-1}](k) = 0$
for all $k > 0$, giving the Rayleigh–Jeans energy spectrum $E(k) = 4\pi c A k^2$.

### 3. Zakharov conformal transformation and the exact $k^{-9/2}$ ($E_k \propto k^{-3/2}$) spectrum

For a power-law wave-action spectrum $n_\nu(r) = C r^{-\nu}$, Zakharov and Sagdeev fold the two
copies of the merging integral on $(k, \infty)$ onto $(0, k)$ using the two conformal bijections
$$\phi_1(k, q) = \frac{k^2}{q}, \qquad \phi_2(k, q) = \frac{k^2}{k - q} \qquad (0 < q < k).$$
Under $k_1 = \phi_1(k, q)$, the resonant triple scales homogeneously as
$(k_1, k, k_1 - k) = \frac{k}{q}(k, q, k - q)$. Combining the kernel scaling $(k/q)^6$, the
bracket scaling $(k/q)^{-2\nu}$, and the Jacobian $|dk_1/dq| = k^2/q^2 = (k/q)^2$ gives the
exact pointwise identities
$$I_{\mathrm{mrg}}(n_\nu, k, k^2/q) \cdot \frac{k^2}{q^2}
  = \left(\frac{k}{q}\right)^{8 - 2\nu} I_{\mathrm{dec}}(n_\nu, k, q),$$
$$I_{\mathrm{mrg}}(n_\nu, k, k^2/(k - q)) \cdot \frac{k^2}{(k - q)^2}
  = \left(\frac{k}{k - q}\right)^{8 - 2\nu} I_{\mathrm{dec}}(n_\nu, k, q).$$
Critically, for any matched cutoff $\varepsilon \in (0, k/2)$, **both** maps send $(\varepsilon, k - \varepsilon)$
onto the exact same interval $(k^2/(k - \varepsilon), k^2/\varepsilon) \subset (k, \infty)$. Thus
the matched-cutoff collision integral satisfies, for **every** $\nu \in \mathbb{R}$,
$$\operatorname{St}_\varepsilon[n_\nu](k)
  := \int_\varepsilon^{k - \varepsilon} I_{\mathrm{dec}}(n_\nu, k, q)\,dq
  - 2 \int_{k^2/(k - \varepsilon)}^{k^2/\varepsilon} I_{\mathrm{mrg}}(n_\nu, k, k_1)\,dk_1
  = \int_\varepsilon^{k - \varepsilon} J_\nu(k, q)\,dq,$$
where the Zakharov-folded integrand is
$$J_\nu(k, q) = I_{\mathrm{dec}}(n_\nu, k, q)
  \left[1 - \left(\frac{k}{q}\right)^{8 - 2\nu} - \left(\frac{k}{k - q}\right)^{8 - 2\nu}\right].$$
For any fixed $0 < q < k$, the function $y \mapsto (k/q)^y + (k/(k - q))^y$ is strictly increasing
in $y$ and equals $q/k + (k - q)/k = 1$ at $y = -1$. Consequently, the Zakharov factor vanishes
**if and only if** $8 - 2\nu = -1$, i.e. $\nu = 9/2$. This yields the exact **Zakharov–Sagdeev
stationary spectrum**:
$$n(k) = C k^{-9/2}, \qquad E(k) = 4\pi c k^3 n(k) = 4\pi c C k^{-3/2}.$$
Because $\Delta_{n_\nu}(k, q, k - q) = 0 \iff \nu = 1$, this gives a complete classification:
$\nu = 1$ (Rayleigh–Jeans) and $\nu = 9/2$ (Zakharov–Sagdeev) are the **only** exact power-law
zeros of $J_\nu$.

### 4. Exact locality window $\nu \in (4, 5)$ and positive forward energy flux

Unlike the separate decay and merging integrals (which diverge individually at $\nu = 9/2$), the
combined Zakharov-folded integrand $J_\nu(k, q)$ cancels the leading infrared and ultraviolet
divergences. Setting $x = q/k \in (0, 1)$, as $x \to 0^+$ (and symmetrically $x \to 1^-$),
$$I_{\mathrm{dec}}(n_\nu, k, k x) \sim C^2 k^{4 - 2\nu} \nu x^{3 - \nu}, \qquad
  1 - x^{2\nu - 8} - (1 - x)^{2\nu - 8} = (2\nu - 8) x - x^{2\nu - 8} + O(x^2),$$
giving leading terms proportional to $x^{4 - \nu}$ and $x^{\nu - 5}$. For $\nu \ne 1$, $J_\nu(k, \cdot)$
is therefore Lebesgue integrable on $(0, k)$ **if and only if** $4 < \nu < 5$, placing $\nu = 9/2$
at the exact midpoint of the locality window. On $(4, 5)$, the matched-cutoff integral converges
as $\varepsilon \to 0^+$ to $\operatorname{St}_{\mathrm{Zak}}[n_\nu](k) = C^2 k^{5 - 2\nu} I(\nu)$.

Since $\Delta_{n_\nu} > 0$ for $\nu > 1$ while the Zakharov factor is strictly negative for
$\nu < 9/2$ and strictly positive for $\nu > 9/2$, $I(\nu)$ changes sign strictly across $\nu = 9/2$.
Consequently, the energy flux across wavenumber $k$,
$$P_k(\nu) = -\int_0^k 4\pi c \tilde{k}^3 \operatorname{St}_{\mathrm{Zak}}[n_\nu](\tilde{k})\,d\tilde{k}
  = -4\pi c C^2 \frac{I(\nu)}{9 - 2\nu} k^{9 - 2\nu},$$
is **strictly positive** for all $\nu \in (4, 9/2)$ and converges as $\nu \to (9/2)^-$ to the
$k$-independent, strictly positive stationary energy flux constant
$$P_{\mathrm{ZS}} = 4\pi c C^2 \int_0^1 I_{\mathrm{dec}}(r^{-9/2}, 1, x)
  \bigl(-x \ln x - (1 - x)\ln(1 - x)\bigr)\,dx > 0,$$
confirming that the Zakharov–Sagdeev spectrum carries a **direct (forward) energy cascade** from
large scales to small scales.

### 5. Exact conservation of acoustic wave energy

Multiplying $\operatorname{St}[n](k)$ by $4\pi c k^3$ and integrating over $k \in (0, \infty)$,
Fubini's theorem on the triangle $T = \{(k, k_1) \mid 0 < k_1 < k\}$ maps the merging contribution
onto $T$ with weight $2 k_1^3 k^2 (k - k_1)^2 \Delta_n(k, k_1, k - k_1)$. Symmetrizing under the
reflection $k_1 \mapsto k - k_1$ yields $(k_1 + (k - k_1)) k^2 k_1^2 (k - k_1)^2 = k^3 k_1^2 (k - k_1)^2$,
matching the decay contribution identically and giving
$$\int_0^\infty 4\pi c k^3 \operatorname{St}[n](k)\,dk = 0.$$

### 6. Dimensional analysis and contrast with Kolmogorov K41

For the 1D energy spectrum per unit volume $E(\rho, P, c, k)$ (with $[\rho] = M L^{-3}$,
energy flux per unit volume $[P] = M L^{-1} T^{-3}$, sound speed $[c] = L T^{-1}$,
wavenumber $[k] = L^{-1}$, and $[E] = M T^{-2}$), $(M, L, T)$-scale covariance reduces $E$ to the
Buckingham-$\Pi$ similarity form
$$E(\rho, P, c, k) = \frac{\rho c^2}{k}\,\Phi\!\left(\frac{P}{\rho c^3 k}\right).$$
Because the three-wave collision operator is quadratic in $n$ (and hence $P \propto E^2$), weak
acoustic turbulence obeys $E \propto P^{1/2}$, forcing $\Phi(\Pi) = C \Pi^{1/2}$ and uniquely
yielding the Zakharov–Sagdeev dimensional law
$$E(\rho, P, c, k) = C \, (\rho \, P \, c)^{1/2} \, k^{-3/2}$$
(or per unit mass, with $\varepsilon_m = P / \rho$ having $[\varepsilon_m] = L^2 T^{-3}$ and
$E_m = E / \rho$ having $[E_m] = L^3 T^{-2}$: $E_m(\varepsilon_m, c, k) = C (\varepsilon_m c)^{1/2} k^{-3/2}$).
Replacing weak three-wave scaling by sound-speed independence in the same $(L, T)$-covariant
framework recovers Kolmogorov's incompressible spectrum $E_m(\varepsilon_m, k) = C_K \varepsilon_m^{2/3} k^{-5/3}$.

## What the Lean file proves

| Paper result | Lean declaration | Status |
|---|---|---|
| Matrix element & kernel homogeneity (degrees 3 and 4) | `matrixElemSq_homogeneous`, `collisionKernel_homogeneous` | proved |
| 3-wave bracket homogeneity on power laws (degree $-2\nu$) | `collisionBracket_powerSpectrum_homogeneous` | proved |
| Rayleigh–Jeans equilibrium $\operatorname{St}[A r^{-1}](k) = 0$ & $E_k = 4\pi c A k^2$ | `rayleighJeans_collisionIntegral_zero`, `rayleighJeans_energySpectrum` | proved |
| Zakharov bijections $\phi_1, \phi_2 : (0, k) \to (k, \infty)$ | `zakharovMap1_bijOn`, `zakharovMap2_bijOn` | proved |
| Exact pointwise Zakharov identities for $\phi_1$ and $\phi_2$ | `zakharovMap1_merging_eq`, `zakharovMap2_merging_eq` | proved |
| Exact matched-cutoff Zakharov integral transformation (all $\nu \in \mathbb{R}$) | `cutoff_zakharov_transformation` | proved |
| Uniqueness of Zakharov–Sagdeev exponent ($\nu = 9/2$) and Rayleigh–Jeans ($\nu = 1$) | `zakharovFactor_eq_zero_iff`, `powerBracket_eq_zero_iff` | proved |
| Exact stationary spectrum at $\nu = 9/2$ and $E(k) = 4\pi c C k^{-3/2}$ | `zakharovSagdeev_stationary`, `zakharovSagdeev_energySpectrum` | proved |
| Complete classification of power-law stationary spectra ($\nu \in \{1, 9/2\}$) | `powerLaw_stationary_classification` | proved |
| Exact locality window ($J_\nu(k, \cdot) \in L^1(0, k) \iff \nu \in (4, 5)$ for $\nu \ne 1$) | `zakharov_locality_window_iff` | proved |
| Convergence of matched-cutoff integral on $(4, 5)$ | `cutoffCollisionIntegral_tendsto` | proved |
| Strict sign change across $\nu = 9/2$ and positive forward flux $P_k(\nu) > 0$ | `zakharovCollisionIntegral_neg_of_lt`, `_pos_of_gt`, `powerEnergyFlux_pos` | proved |
| Exact stationary flux limit $P_k(\nu) \to P_{\mathrm{ZS}} > 0$ as $\nu \to (9/2)^-$ | `zakharovFluxConst_pos`, `powerEnergyFlux_tendsto_zakharovFluxConst` | proved |
| Exact conservation of acoustic energy $\int_0^\infty 4\pi c k^3 \operatorname{St}[n](k)\,dk = 0$ | `acoustic_energy_decay_eq_merging`, `acoustic_energy_conservation` | proved |
| Dimensional analysis: $E = C(\rho P c)^{1/2} k^{-3/2}$, $E_m = C(\varepsilon_m c)^{1/2} k^{-3/2}$, K41 contrast | `zakharov_sagdeev_dimensional_law`, `_per_mass`, `kolmogorov_vs_zakharov_sagdeev_dimensional` | proved |

## How the formal statements match the paper

- **Matched-cutoff regularization of the Zakharov transformation:** For $\nu \in (4, 5)$ (including
  $\nu = 9/2$), the decay integral on $(0, k)$ and the merging integral on $(k, \infty)$ diverge
  individually; only their difference converges after folding via $\phi_1$ and $\phi_2$. The
  formalization makes this completely rigorous by proving `cutoff_zakharov_transformation` on the
  matched cutoffs $[\varepsilon, k - \varepsilon]$ and $[k^2/(k - \varepsilon), k^2/\varepsilon]$
  for **every** $\nu \in \mathbb{R}$, and then proving `cutoffCollisionIntegral_tendsto` on the
  exact locality window $(4, 5)$.
- **Single integrability hypothesis for energy conservation:** On the triangle $T = \{0 < k_1 < k\}$,
  the merging energy weight satisfies $|k_1^3 I_{\mathrm{mrg}}(n, k_1, k)| = (k_1 / k)|k^3 I_{\mathrm{dec}}(n, k, k_1)| \le |k^3 I_{\mathrm{dec}}(n, k, k_1)|$,
  so `acoustic_energy_conservation` requires only a single integrability condition on $T$.
- **Volume vs. mass conventions in dimensional analysis:** Zakharov and Sagdeev write the energy
  dissipation/flux rate per unit volume ($[P] = M L^{-1} T^{-3}$), giving
  $E_{\mathrm{vol}}(k) = C (\rho P c)^{1/2} k^{-3/2}$. In per-unit-mass units ($\varepsilon_m = P/\rho$,
  $[\varepsilon_m] = L^2 T^{-3}$, directly matching Kolmogorov's K41 convention),
  $E_{\mathrm{mass}}(k) = C (\varepsilon_m c)^{1/2} k^{-3/2}$ and $E_{\mathrm{vol}} = \rho E_{\mathrm{mass}}$.
  Both forms are proved explicitly, together with the direct comparison to Kolmogorov's $k^{-5/3}$ law.
- **Physical subtlety of non-dispersive collinear acoustics:** As discussed in Zakharov & Sagdeev (1970)
  and later works (L'vov, L'vov, Newell & Zakharov 1997), strictly non-dispersive 3D sound waves
  interact collinearly and require weak positive dispersion $\omega_k = c k (1 + \beta k^2)$ ($\beta \to 0^+$)
  to justify the random-phase kinetic equation rigorously; the formalization takes the angle-integrated
  isotropic 3D kinetic equation as its starting point.

## To check

- Exact equation numbering in the original 1970 Russian print (*Doklady* **192**:2, pp. 297–300)
  and exact numerical value of the dimensionless constant $C$ relating $E(k)$ to $(\rho P c)^{1/2} k^{-3/2}$
  via the exact flux integral `zakharovFluxConst`.
