## Background

Nikolai Alekseevich Umov (1846–1915) was a Russian theoretical physicist, then Docent at the
Imperial Novorossiya University in Odessa and later professor at Moscow University. His 1874
doctoral dissertation (*Uravneniya dvizheniya energii v telakh*, Odessa, 1874) and this companion
German paper in *Zeitschrift für Mathematik und Physik* introduced, for the first time in physics,
the concept of **localized energy flow**: an energy density $J(\mathbf{x}, t)$, an energy flux
vector $\mathbf{S} = J\mathbf{e}$ (today called the **Umov vector**, or **Umov–Poynting vector**
together with J. H. Poynting's 1884 electromagnetic counterpart), and a local energy propagation
velocity $\mathbf{e} = (e_x, e_y, e_z)$ governed by a continuity equation analogous to mass
conservation.

## What the paper does

Assuming no external body forces act in the interior of a continuous medium:

1. **§1 (pp. 418–419) — Local continuity equations for energy.** By analogy with the hydrodynamic
   mass continuity equation (1), Umov postulates that energy in a volume element obeys the local
   conservation law (I),
   $$\frac{\partial J}{\partial t} + \frac{\partial (Je_x)}{\partial x} + \frac{\partial (Je_y)}{\partial y} + \frac{\partial (Je_z)}{\partial z} = 0,$$
   and its equivalent material-derivative form (I bis),
   $$\frac{1}{J}\frac{DJ}{Dt} + \frac{\partial e_x}{\partial x} + \frac{\partial e_y}{\partial y} + \frac{\partial e_z}{\partial z} = 0.$$
2. **§2 (pp. 419–420) — Integral balance law.** Integrating (I) over the body and applying the
   divergence theorem ("integration by parts") yields the integral balance equations (2)–(3),
   relating the time rate of change of total energy to the outward surface flux
   $\iint J e_n\,d\sigma$. Comparing this with the global mechanical energy balance (5) provides a
   method for identifying $(Je_x, Je_y, Je_z)$ in any continuum.
3. **§3 (pp. 420–421) — Solid elastic bodies.** Writing the global energy balance (7) in terms of
   Cauchy stresses $p_{ij}$ and particle velocities $(u', v', w')$ and converting the boundary work
   integral into a volume divergence (8), Umov obtains the elastic energy-flux equations (10):
   $$-Je_x = p_{xx}u' + p_{xy}v' + p_{xz}w', \quad -Je_y = p_{xy}u' + p_{yy}v' + p_{yz}w', \quad -Je_z = p_{xz}u' + p_{yz}v' + p_{zz}w',$$
   i.e., $\mathbf{S} = -\mathbf{p}\cdot\mathbf{u}'$.
4. **§4 [first] (pp. 421–424) — Wave propagation.** For a plane longitudinal elastic wave (11) with
   Lamé constitutive law (12), demanding that the energy velocity $e_x$ equal the wave speed
   $\Omega$ yields the dispersion relation $\Omega^2 = (\lambda + 2\mu)/\varrho$ (16). For general
   progressive wavefronts parametrized by an eikonal coordinate $B$ with $|\nabla B| = 1$ (19),
   Eq. (I) transforms in orthogonal wavefront coordinates into the transport equation (23),
   $$\frac{1}{c}\frac{\partial J}{\partial t} + J\Delta_2 B + \frac{\partial J}{\partial B} = 0,$$
   whose general integral (26) $J = h_1 h_2 f(ct - B, \varrho_1, \varrho_2)$ immediately yields the
   $1/r^2$ spherical and $1/r$ cylindrical geometric decay laws and conservation of an energy
   quantum riding along a ray tube (28)–(29).
5. **§4 [second] (pp. 424–425) — Surface traction and energy flux.** Combining Cauchy's traction
   formula (30) with (10) yields $P i \cos(i, P) = -J e \cos(e, n)$ (31), i.e. $P i_p = J e_n$
   (32): the energy entering through a surface element equals the work rate of the surface
   traction, independently of the elastic constants of the material.
6. **§5 (pp. 425–429) — Ideal and viscous fluids.** From Euler's equations (34) and mass continuity
   (35), Umov derives the ideal-fluid energy flux (37):
   $$Je_x = u\left(p + \frac{\varrho i^2}{2}\right), \quad Je_y = v\left(p + \frac{\varrho i^2}{2}\right), \quad Je_z = w\left(p + \frac{\varrho i^2}{2}\right),$$
   showing that energy flows parallel to particle velocity (41), so inviscid fluids cannot support
   transverse waves. For an incompressible fluid ($J = \frac{1}{2}\varrho i^2$, Eq. 42), Eq. (40)
   yields the quadratic $i^2 - ic + 2p/\varrho = 0$ (43), implying $i < c$ (47) and a strictly
   positive minimum energy propagation speed $c_m = \sqrt{8p/\varrho}$ (48). Substituting $p/\varrho$
   from (43) into Euler's equations gives the vorticity form (50) and, for irrotational flow,
   $2\partial_t \mathbf{u} + \nabla(ci) = 0$ (52) and $\partial_t \varphi = -ci/2$ (53). For
   viscous fluids, he states the generalized flux (54).
7. **Remarks 1–3 (pp. 429–431).** Remark 1 justifies $c = q/J$ as the physical propagation speed
   of energy via an infinitesimal cylinder argument. Remark 2 addresses the non-uniqueness of
   solving $-\partial_t J = \nabla\cdot\mathbf{S}$ (adding divergence-free/solenoidal fields) and
   argues that physical locality and boundary-flux matching single out the derived flux. Remark 3
   notes that prescribing the energy flux vector yields an inverse problem for the particle motion.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| §1, Eq. (I bis): `(1/J) DJ/Dt + ∇ · e = 0` ⇔ Eq. (I) | `eqIbis_iff_eqI` | proved |
| Remark 1, Eq. (1) & Eq. (I): energy velocity `v_E = S / J` | `energy_velocity_transport` | proved |
| §2, Eqs. (2)–(3): 3D box divergence theorem | `divergence_theorem_box` | proved |
| §2, Eqs. (2)–(3): integral energy balance on a 3D box | `integral_energy_balance_box` | proved |
| §2, Eqs. (2)–(3): total energy conservation under zero boundary flux | `total_energy_conservation_box` | proved |
| §3, Eqs. (7)–(10): Cauchy stress-power identity (`S = -p · u'`) | `elastic_stress_power_identity` | proved |
| §3, Eqs. (9)–(10): linear isotropic elastic energy continuity | `elastic_energy_continuity` | proved |
| §4 (second), Eqs. (30)–(32): traction work equals inward flux | `traction_power_flux_identity` | proved |
| §4 (first), Eqs. (11)–(16): longitudinal wave speed `Ω² = (λ + 2μ)/ρ` | `longitudinal_wave_speed` | proved |
| §4 (first): 1D elastic/acoustic wave local energy conservation | `wave1d_energy_continuity` | proved |
| §4 (first): 1D travelling wave energy velocity `v_E = S / ε = c` | `traveling_wave_energy_velocity` | proved |
| §4 (first), Eqs. (23), (25)–(26): wavefront transport PDE solution | `wavefront_energy_transport` | proved |
| §5, Eqs. (34)–(37): Euler fluid mechanical energy identity | `euler_mechanical_energy_identity` | proved |
| §5, Eqs. (34)–(37): ideal barotropic fluid energy conservation | `barotropic_fluid_energy_continuity` | proved |
| §5, Eqs. (37), (42): incompressible fluid energy conservation | `incompressible_fluid_energy_continuity` | proved |
| §5, Eqs. (40), (42)–(48): incompressible energy speed `i < c`, `c ≥ √(8p/ρ)` | `incompressible_energy_speed_bounds` | proved |
| §5, Eq. (52): irrotational incompressible Euler equations via `c i` | `irrotational_energy_speed_euler` | proved |
| Remark 2: stationary energy flow (`∇ · S = 0`) | `stationary_energy_flow_div_zero` | proved |
| Remark 2, Eqs. (4)–(6): solenoidal gauge invariance (`S ↦ S + ∇ × A`) | `solenoidal_flux_invariance` | proved |
| Linearity / superposition of local energy continuity | `energy_continuity_superposition` | proved |

### How the formal statements match the paper

- **Partial derivatives.** Umov uses straight $d$ for partial derivatives throughout (distinguishing
  in prose when $\frac{dJ}{dt}$ or $\frac{d\varrho}{dt}$ is the total/material derivative, as in
  Eqs. (I bis) and (35)). In Lean, `partialX`, `partialY`, `partialZ`, `partialT` are defined via
  Mathlib's one-variable `deriv` along each coordinate axis, with explicit `DifferentiableAt`
  hypotheses.
- **Integral balance law on a 3D box.** Umov integrates over a general 3D body $\Omega$ and uses
  Gauss's divergence theorem ("partielle Integration"). We formalize this rigorously for any
  rectangular box $\Omega = [a_1, b_1] \times [a_2, b_2] \times [a_3, b_3]$ using Mathlib's
  iterated `intervalIntegral`, proving `divergence_theorem_box` via Fubini
  (`MeasureTheory.intervalIntegral_intervalIntegral_swap`) and the Fundamental Theorem of Calculus
  (`intervalIntegral.integral_eq_sub_of_hasDerivAt`), and proving differentiation under the triple
  integral sign via three nested applications of
  `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
- **Elastic continuum (§3).** `elastic_stress_power_identity` formalizes Umov's pointwise remark
  after Eq. (8) directly from Cauchy's momentum equations and symmetric stress tensor
  $(p_{xx}, p_{yy}, p_{zz}, p_{xy}, p_{yz}, p_{xz})$. `elastic_energy_continuity` specializes to a
  linear isotropic elastic solid with Lamé parameters $(\lambda, \mu)$ (written `lam`, `mu` in Lean)
  and elastic strain energy $W$, giving exact local conservation $\partial_t(T + W) + \nabla\cdot(-\mathbf{p}\cdot\mathbf{u}') = 0$.
- **Ideal fluids (§5).** In Eq. (36), Umov writes $\frac{d}{dt}(-p\Theta)$ loosely for the
  pressure-dilatation rate $-p(\nabla\cdot\mathbf{u})$. We prove both Umov's exact mechanical
  energy identity (`euler_mechanical_energy_identity`), the full compressible barotropic fluid
  conservation law with internal energy $e(\varrho)$ satisfying $\varrho^2 e'(\varrho) = p$ and
  flux $\mathbf{S} = (E + p)\mathbf{u}$ (`barotropic_fluid_energy_continuity`), and the exact
  incompressible specialization (`incompressible_fluid_energy_continuity`).
- **Solenoidal gauge invariance (Remark 2).** Umov remarks that $-\partial_t J = \nabla\cdot\mathbf{A} = \nabla\cdot(J\mathbf{e})$
  does not uniquely determine $\mathbf{S}$ without additional physical conditions. We formalize the
  exact gauge freedom $\mathbf{S} \mapsto \mathbf{S} + \nabla\times\mathbf{A}$ for any $C^2$ vector
  potential $\mathbf{A}$ (`solenoidal_flux_invariance`).

## Remarks and errata in the 1874 original

Reading the 1874 GDZ scan closely reveals the following misprints and quirks, all preserved and
annotated in `translation.md`:

- **p. 418 (§1):** Printed *kynetischer Energie* (for *kinetischer*).
- **p. 419 (Eq. 2):** The second triple integral omits the volume element $dx\,dy\,dz$.
- **p. 420 (§2, Eq. 5):** $\delta J$ is momentarily overloaded for the increment of kinetic energy
  alone (elsewhere $J$ is total energy density). Also, $+\iint \delta L\,d\sigma$ in (5) has the
  opposite sign from the surface traction work integral $-\iint \{\dots\}\,d\sigma$ in (7).
- **p. 421 (Eq. 7):** The first line of the surface integral prints $d_{xz}\cos nz$ instead of
  $p_{xz}\cos nz$ (an inverted `p`).
- **pp. 421 & 424 (Section numbering):** Two distinct sections are numbered **4.** — the wave
  propagation section on p. 421 and the surface-traction section on p. 424.
- **p. 422 (Eq. 13):** Prints $\frac{\lambda + 2\mu}{\Omega}$ instead of
  $\frac{\lambda + 2\mu}{\Omega^2}$; Umov uses the correct $\Omega^2$ in Eq. (15) immediately
  below.
- **p. 423 (Eq. 24):** Prints $\Delta_1 B_1$ with a spurious subscript $1$ on $B_1$ (should be
  $\Delta_1 B$). On the same page before Eq. (23), *unddie* is printed without a space.
- **p. 424 (Eqs. 26–27):** Uses the symbol $A$ for $ct$ without explicitly introducing it.
- **p. 426 (Eq. 35, first line):** Prints $\frac{d(\varrho u)}{dx} + \frac{d(\varrho u)}{dy} + \frac{d(\varrho u)}{dz}$
  with $u$ in all three terms instead of $u, v, w$. On the same page, *prartielle* appears for
  *partielle* and *mit denjenigen* for *mit demjenigen*.
- **pp. 426–427 (Equation numbering):** Equation number **37)** is used twice (for the volume
  integral on p. 426 and for the three fluid flux equations on p. 427).
- **p. 427 (Eq. 44):** Prints $c = i + \frac{2p}{\varrho}$ instead of $c = i + \frac{2p}{\varrho i}$
  (missing $i$ in the denominator). Equations (43), (45), (46), (48), and (50) all use the correct
  quadratic (43).
- **p. 428 (Eq. 49):** Umov gives $c_m = 28.752\sqrt{n/d}\text{ m/s}$ for water at $1\text{ atm} = 10334\text{ kgf/m}^2$.
  Note that $\sqrt{8 \cdot 10334 / 100} \approx 28.7527\text{ m/s}$ (corresponding to $g = 10\text{ m/s}^2$),
  whereas with $g = 9.80665\text{ m/s}^2$ one obtains $\sqrt{8 \cdot 10334 \cdot 9.80665 / 1000} \approx 28.474\text{ m/s}$.
- **p. 428 (Eqs. 50–51):**
  - In Eq. (51), the third equation prints $2\xi = \frac{du}{dy} - \frac{dv}{dx}$ instead of
    $2\zeta = \frac{du}{dy} - \frac{dv}{dx}$.
  - In Eq. (50), line 1 prints $+v\xi - w\eta$ instead of $+v\zeta - w\eta$.
  - Furthermore, substituting $p/\varrho = \frac{1}{2}(ci - i^2)$ from (43) into Euler's equations
    (34) gives $2\partial_t u + 2v(\partial_y u - \partial_x v) - 2w(\partial_x w - \partial_z u) + \partial_x(ci) = 0$.
    With the factor $2$ on the left of Eq. (51) ($2\zeta = \partial_y u - \partial_x v$, etc.),
    the vorticity terms in (50) should be $4v\zeta - 4w\eta$ (or $2v\zeta - 2w\eta$ if the $2$ on
    the left of (51) is omitted so that $\xi, \eta, \zeta$ are indeed the "double rotational
    velocities" as stated in the text). Equations (52) and (53) for irrotational flow are exact.
- **pp. 429–430 (Remarks 1–2):** Minor typesetting slips: *der früheren Bewegungszustandes* (p. 429)
  and *Verschiebungen ihrer Differentialquotienten* without a comma (p. 430).

## To check

- **Second-reader review** of the German-to-English translation (`translation.md`) against the GDZ
  scan (`PPN599415665_0019`, pp. 418–431).
- **Viscous fluid flux (Eq. 54, p. 429):** Not yet formalized in Lean; could be added by including
  the viscous dissipation term $\sum_{i,j} \tau_{ij}\partial_j u_i$ alongside the Navier–Stokes
  momentum equation.
- **Comparison with Umov's Russian dissertation (1874):** Whether any of the 1874 German printing
  errata (such as Eqs. 13, 35, 44, 50–51) already appeared in the Russian Odessa edition was not
  checked.
