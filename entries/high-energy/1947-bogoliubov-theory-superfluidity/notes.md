## Background

In 1941, L. D. Landau explained the superfluidity of liquid helium-II phenomenologically by
positing a macroscopic critical velocity
$$v_c = \inf_{p > 0} \frac{E(p)}{p}$$
and showing that an elementary excitation spectrum $E(p)$ starting linearly as acoustic phonons
($E(p) \approx c p$ as $p \to 0$) yields $v_c > 0$, preventing energy dissipation below $v_c$.
However, the **ideal (non-interacting) Bose gas** undergoing Bose–Einstein condensation has pure
quadratic excitations $E(p) = p^2 / (2m)$, for which $E(p) / p = p / (2m) \to 0$ and therefore
$v_c = 0$: Bose–Einstein condensation alone does not produce superfluidity.

In his landmark 1947 paper («К теории сверхтекучести», *Izv. AN SSSR, Ser. Fiz.* **11** (1947),
no. 1, 77–90; published simultaneously in English in *J. Phys. USSR* **11** (1947), no. 1, 23–32),
N. N. Bogoliubov provided the first **microscopic derivation** of superfluidity from a many-body
quantum Hamiltonian. Treating a weakly repulsive Bose gas with a macroscopic condensate
($a_0, a_0^\dagger \approx \sqrt{N_0}$) and truncating the Hamiltonian to terms quadratic in the
excited-mode operators $(a_{\mathbf{k}}, a_{-\mathbf{k}})$, Bogoliubov introduced the canonical
linear transformation mixing creation and annihilation operators—now universally known as the
**Bogoliubov transformation**. This transformation diagonalizes the pairing Hamiltonian into free
bosonic quasiparticles whose dispersion law continuously interpolates between linear sound waves
(phonons) at small momentum and shifted free particles at large momentum, yielding a strictly
positive Landau critical velocity equal to the Bogoliubov speed of sound $c = \sqrt{g / m}$.

Beyond superfluidity and ultracold atomic Bose–Einstein condensates, the Bogoliubov transformation
became one of the most pervasive mathematical tools of modern theoretical physics, reappearing in
BCS superconductivity (Bogoliubov–Valatin quasiparticles, 1958), quantum optics (two-mode squeezing),
and quantum field theory in curved spacetime (Hawking radiation and the Unruh effect).

Because the 1947 paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete Lean 4 formalization of the Bogoliubov canonical transformation,
exact quadratic Hamiltonian diagonalization, ground-state energy shift and quantum depletion, and
the Bogoliubov excitation spectrum with Landau's critical velocity theorem.

## Mathematical summary

### 1. Bosonic CCR and the Bogoliubov canonical transformation (§2)

Consider a pair of opposite-momentum bosonic modes $(\mathbf{k}, -\mathbf{k})$ modeled in any
nontrivial associative $\mathbb{R}$-algebra (or $\mathbb{C}$-algebra) $\mathcal{A}$ by elements
$a_1, a_1^\dagger, a_2, a_2^\dagger$ satisfying the bosonic canonical commutation relations (CCR):
$$[a_1, a_1^\dagger] = 1, \qquad [a_2, a_2^\dagger] = 1, \qquad
  [a_1, a_2] = [a_1, a_2^\dagger] = [a_1^\dagger, a_2] = [a_1^\dagger, a_2^\dagger] = 0.$$
Define the Bogoliubov linear transformation with real parameters $u, v \in \mathbb{R}$:
$$b_1 = u a_1 + v a_2^\dagger, \qquad b_1^\dagger = u a_1^\dagger + v a_2, \qquad
  b_2 = u a_2 + v a_1^\dagger, \qquad b_2^\dagger = u a_2^\dagger + v a_1.$$

1. **Exact CCR preservation:** Computing the commutators gives
   $[b_1, b_1^\dagger] = [b_2, b_2^\dagger] = (u^2 - v^2)\cdot 1$ while all cross-commutators
   vanish identically. Hence $(b_1, b_1^\dagger, b_2, b_2^\dagger)$ satisfies the bosonic CCR
   **if and only if**
   $$u^2 - v^2 = 1.$$
   In the complex setting ($b_1 = u a_1 + v a_2^\dagger$, $b_1^\dagger = u^* a_1^\dagger + v^* a_2$,
   etc.), CCR preservation holds if and only if $|u|^2 - |v|^2 = 1$.
2. **Para-unitary $\mathrm{SU}(1,1)$ matrix representation:** Writing the transformation in Nambu
   form with
   $$B(u, v) = \begin{pmatrix} u & v \\ v & u \end{pmatrix}, \qquad
     J = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix},$$
   the symplectic / para-unitary identity $B(u, v)^{\mathsf{T}} J B(u, v) = J$ holds if and only if
   $u^2 - v^2 = 1$ (equivalently $\det B(u, v) = 1$).
3. **Group structure, hyperbolic parameterization, and inverse:**
   The locus $u^2 - v^2 = 1$ is closed under composition
   $B(u_1, v_1) B(u_2, v_2) = B(u_1 u_2 + v_1 v_2, u_1 v_2 + v_1 u_2)$, parameterized by the
   one-parameter hyperbolic group $(u, v) = (\cosh\theta, \sinh\theta)$ with
   $B(\cosh\theta_1, \sinh\theta_1) B(\cosh\theta_2, \sinh\theta_2) =
   B(\cosh(\theta_1+\theta_2), \sinh(\theta_1+\theta_2))$, and inverted explicitly by $B(u, -v)$
   both as a matrix and on the mode operators.

### 2. Exact diagonalization of the quadratic Hamiltonian, zero-point shift, and quantum depletion (§2)

For each mode pair $(\mathbf{k}, -\mathbf{k})$ with kinetic energy $\varepsilon > 0$ and condensate
interaction $g = n U_0 \ge 0$, set $A = \varepsilon + g$ and $B = g$ (more generally, any
$0 \le B < A$). Define the Bogoliubov quasiparticle energy and canonical coefficients:
$$E = \sqrt{A^2 - B^2} = \sqrt{\varepsilon^2 + 2 g \varepsilon}, \qquad
  u = \sqrt{\frac{A/E + 1}{2}}, \qquad
  v = \sqrt{\frac{A/E - 1}{2}}.$$
Then $u^2 - v^2 = 1$, $u^2 + v^2 = A / E$, and $2 u v = B / E$.

1. **Exact operator diagonalization:** In any associative $\mathbb{R}$-algebra satisfying the
   bosonic CCR, expanding $b_1^\dagger b_1 + b_2^\dagger b_2$ and using
   $a_i a_i^\dagger = a_i^\dagger a_i + 1$ yields the exact identity
   $$A\bigl(a_1^\dagger a_1 + a_2^\dagger a_2\bigr) + B\bigl(a_1^\dagger a_2^\dagger + a_2 a_1\bigr)
     = E\bigl(b_1^\dagger b_1 + b_2^\dagger b_2\bigr) + (E - A)\cdot 1.$$
   Equivalently, in $2 \times 2$ matrix form,
   $$B(u, -v)^{\mathsf{T}} \begin{pmatrix} A & B \\ B & A \end{pmatrix} B(u, -v)
     = \begin{pmatrix} E & 0 \\ 0 & E \end{pmatrix}.$$
2. **Ground-state zero-point energy shift and UV renormalization:**
   The constant shift per mode pair is
   $$\Delta E_0(\varepsilon, g) = E - (\varepsilon + g)
     = \sqrt{\varepsilon^2 + 2 g \varepsilon} - (\varepsilon + g)
     = -\frac{g^2}{\sqrt{\varepsilon^2 + 2 g \varepsilon} + \varepsilon + g}.$$
   For $\varepsilon > 0$ and $g > 0$:
   - $\Delta E_0(\varepsilon, g) < 0$ (repulsive interactions strictly lower the zero-point energy
     relative to the naive condensate energy),
   - $-\dfrac{g^2}{2\varepsilon} < \Delta E_0(\varepsilon, g)$,
   - adding the second-order Born counterterm $g^2 / (2\varepsilon)$ gives the sharp UV bound
     $$0 < \Delta E_0(\varepsilon, g) + \frac{g^2}{2\varepsilon} < \frac{g^3}{2\varepsilon^2},
       \qquad \lim_{\varepsilon \to \infty} \varepsilon^2 \left(\Delta E_0(\varepsilon, g) + \frac{g^2}{2\varepsilon}\right) = \frac{g^3}{2},$$
     explaining why the naive sum $\sum_{\mathbf{k}} (E_k - \varepsilon_k - g)$ diverges in 3D
     ($\int k^2 \, dk / k^2$) and becomes convergent once renormalized to the $s$-wave scattering
     length (the Lee–Huang–Yang correction).
3. **Zero-temperature quantum depletion:**
   In the Bogoliubov quasiparticle vacuum ($b_k |0\rangle = 0$), the occupation of momentum mode
   $\mathbf{k} \neq 0$ is
   $$v_k^2 = \frac{A - E}{2 E}
     = \frac{g^2}{2\sqrt{\varepsilon^2 + 2 g \varepsilon}\bigl(\sqrt{\varepsilon^2 + 2 g \varepsilon} + \varepsilon + g\bigr)}.$$
   Whenever $g > 0$, every nonzero mode has strictly positive depletion $v_k^2 > 0$ (whereas
   $v_k^2 = 0$ identically at $g = 0$). At high energy ($\varepsilon \to \infty$),
   $v_k^2 < g^2 / (4\varepsilon^2)$ with $\varepsilon^2 v_k^2 \to g^2 / 4$ and $v_k^2 \to 0$; at
   low energy ($\varepsilon \to 0^+$), $\sqrt{\varepsilon}\, v_k^2 \to g / (2\sqrt{2 g})$ and
   $v_k^2 \to +\infty$ (an integrable $1/k$ infrared singularity in 3D momentum space).

### 3. Bogoliubov excitation spectrum and Landau's critical velocity (§3)

Setting $\varepsilon(p) = p^2 / (2m)$ for particle mass $m > 0$ and momentum $p \ge 0$ gives the
**Bogoliubov dispersion relation** and **speed of sound**:
$$E(p) = \sqrt{\left(\frac{p^2}{2m}\right)^2 + \frac{g}{m} p^2}
       = p \sqrt{\frac{p^2}{4m^2} + \frac{g}{m}}, \qquad
  c = \sqrt{\frac{g}{m}}.$$

1. **Gapless phonon branch ($p \to 0^+$):** $E(0) = 0$ and
   $$\lim_{p \to 0^+} \frac{E(p)}{p} = \sqrt{\frac{g}{m}} = c.$$
2. **Free-particle branch ($p \to \infty$):**
   $$\lim_{p \to \infty} \left(E(p) - \frac{p^2}{2m}\right) = g, \qquad
     \lim_{p \to \infty} \frac{E(p)}{p^2 / (2m)} = 1.$$
3. **Monotonicity and strict convexity:** For $m > 0$ and $g \ge 0$, $p \mapsto E(p)$ is strictly
   increasing and strictly convex on $[0, \infty)$ (with
   $E''(p) = a p (2 a p^2 + 3 b) / ((a p^2 + b)^{3/2}) > 0$ for $p > 0$, where $a = 1/(4m^2)$ and
   $b = g/m$), and $p \mapsto E(p) / p$ is strictly increasing on $(0, \infty)$.
4. **Landau's critical velocity theorem:** For $m > 0$ and $g > 0$, every excitation satisfies
   $c < E(p)/p$ and
   $$v_c = \inf_{p > 0} \frac{E(p)}{p} = \sqrt{\frac{g}{m}} > 0.$$
   By contrast, for the non-interacting Bose gas ($g = 0$), $\inf_{p > 0} E(p) / p = 0$. Combining
   the two cases yields Bogoliubov's central physical conclusion:
   $$v_c > 0 \iff g > 0,$$
   proving that **repulsive interparticle interaction is essential for superfluidity**.

## What the Lean file proves

| Result | Lean declaration | Status |
|---|---|---|
| Bosonic CCR preservation iff $u^2 - v^2 = 1$ | `bogoliubov_preserves_ccr` | proved |
| Complex $\mathrm{SU}(1,1)$ CCR preservation iff $\|u\|^2 - \|v\|^2 = 1$ | `bogoliubov_preserves_ccr_complex` | proved |
| $2\times 2$ para-unitary matrix $B^{\mathsf{T}} J B = J \iff u^2 - v^2 = 1$ | `bogMatrix_paraunitary_iff` | proved |
| Bogoliubov group closure & hyperbolic parameterization | `bogoliubov_group_closure`, `bogoliubov_hyperbolic_ccr`, `bogoliubov_hyperbolic_mul` | proved |
| Explicit two-sided matrix and operator inverse $B(u, -v)$ | `bogoliubov_inverse`, `bogoliubov_operator_inverse` | proved |
| Bogoliubov coefficient identities ($u^2 - v^2 = 1$, $u^2 + v^2 = A/E$, $2uv = B/E$) | `bogUV_ccr`, `bogUV_sum_sq`, `bogUV_two_mul` | proved |
| Exact algebraic diagonalization of the quadratic Hamiltonian | `bogoliubov_diagonalization_algebra`, `bogoliubov_diagonalization_bose` | proved |
| Concrete $2\times 2$ matrix symplectic congruence diagonalization | `bogoliubov_diagonalization_matrix` | proved |
| Negative ground-state energy shift & lower bound $-g^2/(2\varepsilon) < E - A < 0$ | `ground_state_shift_neg`, `ground_state_shift_gt` | proved |
| UV renormalized bound & exact $\varepsilon^2 \to g^3 / 2$ asymptotic | `ground_state_shift_renormalized_bound`, `ground_state_shift_renormalized_asymptotics` | proved |
| Strictly positive quantum depletion & zero-interaction vanishing | `quantum_depletion_pos`, `quantum_depletion_zero_interaction` | proved |
| Quantum depletion UV decay & IR divergence asymptotics | `quantum_depletion_high_energy`, `quantum_depletion_low_energy`, `quantum_depletion_low_energy_diverges` | proved |
| Low-momentum linear phonon branch $E(p)/p \to \sqrt{g/m}$ | `phonon_asymptotics` | proved |
| High-momentum free-particle branch $E(p) - p^2/(2m) \to g$ | `free_particle_asymptotics`, `free_particle_ratio_asymptotics` | proved |
| Strict monotonicity & strict convexity of $E(p)$ and monotonicity of $E(p)/p$ | `bogoliubovSpectrum_strictMono`, `bogoliubovSpectrum_strictConvex`, `bogoliubovSpectrum_div_strictMono` | proved |
| Landau's critical velocity theorem $v_c = \sqrt{g/m} > 0$ | `landau_critical_velocity` | proved |
| Non-interacting Bose gas ($g = 0$) has $v_c = 0$ | `ideal_bose_gas_zero_critical_velocity` | proved |
| Superfluidity requires repulsion ($v_c > 0 \iff g > 0$) | `superfluidity_requires_repulsion` | proved |

## How the formal statements match the paper

- **Abstract CCR algebra without Fock-space truncation:** Section 1 and Section 2 formalize the
  bosonic mode algebra over any associative $\mathbb{R}$-algebra (and $\mathbb{C}$-algebra)
  satisfying the CCR (`SatisfiesCCR`), avoiding artificial finite-dimensional cutoffs (where
  $[a, a^\dagger] = 1$ has no matrix solutions because $\operatorname{Tr}([a, a^\dagger]) = 0$).
  In parallel, the concrete $2\times 2$ Bogoliubov matrices `bogMatrix u v` formalize the Nambu /
  $\mathrm{SU}(1,1)$ symplectic representation directly.
- **Exact algebraic diagonalization with zero-point shift:** `bogoliubov_diagonalization_algebra`
  and `bogoliubov_diagonalization_bose` capture Bogoliubov's exact reduction of each
  $(\mathbf{k}, -\mathbf{k})$ pair Hamiltonian, keeping track of the non-commuting normal-ordering
  term $(E - A) \cdot 1$ that produces the negative ground-state energy shift.
- **UV renormalization and IR depletion:** Both the $-g^2 / (2\varepsilon)$ divergence of the bare
  zero-point shift (whose subtraction leaves a $g^3 / (2\varepsilon^2)$ tail, anticipating the
  Lee–Huang–Yang formula) and the $1/\sqrt{\varepsilon}$ infrared divergence of $v_k^2$ are proved
  with exact constants.
- **Microscopic derivation of Landau's criterion:** Section 3 derives both asymptotic regimes,
  global strict convexity of $E(p)$ (confirming the absence of a roton minimum in the dilute
  weak-coupling regime), and the sharp equivalence `superfluidity_requires_repulsion` contrasting
  the weakly repulsive Bose gas ($v_c = \sqrt{g/m} > 0$) with the ideal Bose gas ($v_c = 0$).
