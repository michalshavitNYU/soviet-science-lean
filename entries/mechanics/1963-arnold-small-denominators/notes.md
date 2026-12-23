## Background

In 1963, Vladimir Igorevich Arnold (1937–2010) published in *Uspekhi Matematicheskikh Nauk* his
landmark 102-page memoir *"Small denominators and problems of stability of motion in classical
and celestial mechanics"* (*Russian Mathematical Surveys* **18** (1963), no. 6, 85–191).
Building on A. N. Kolmogorov's 1954 announcement, Arnold established the persistence of
quasi-periodic invariant tori under small Hamiltonian perturbations (**KAM theory**), applied it
to the stability of the planetary $N$-body problem, and formulated the complete geometric theory
of **Liouville–Arnold integrability** and **action–angle variables** that later anchored
Chapter 10 (§§49–50) of his classic monograph *Mathematical Methods of Classical Mechanics*.

In an integrable Hamiltonian system with $n$ degrees of freedom—possessing $n$ independent first
integrals $F_1, \dots, F_n$ in pairwise involution $\{F_i, F_j\} = 0$—every compact connected
regular level set $M_c = \{F_1 = c_1, \dots, F_n = c_n\}$ carries $n$ commuting, linearly
independent Hamiltonian vector fields $X_{F_1}, \dots, X_{F_n}$ spanning an $n$-dimensional
Lagrangian tangent space at every point. Their flows define a transitive action of the abelian
group $\mathbb{R}^n$ on $M_c$, so $M_c \cong \mathbb{R}^n / \Gamma$ for a discrete stationary
subgroup $\Gamma \le \mathbb{R}^n$. Arnold's topological classification lemma proves that every
compact quotient $\mathbb{R}^n / \Gamma$ by a discrete subgroup is isomorphic to the standard
$n$-torus $\mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n$, on which Hamilton's equations linearize in
canonical **action–angle coordinates** $(I, \theta)$ to quasi-periodic motion
$\dot{I} = 0$, $\dot{\theta} = \omega(I)$.

Because the 1963 paper is still in copyright, this entry hosts no translation or scan; it provides
mathematical notes and a complete, `sorry`-free Lean 4 formalization of the geometric, algebraic,
topological, and ergodic foundations of Liouville–Arnold integrability.

## Mathematical summary

### 1. Canonical symplectic geometry, $\mathrm{Sp}(2n)$, and the Poisson algebra

On canonical phase space $\mathbb{R}^{2n}$ with coordinates $z = (q, p) \in \mathbb{R}^n \times
\mathbb{R}^n$ (modeled as `Phase n := Fin n ⊕ Fin n → ℝ`), the standard symplectic matrix
$$J = \begin{pmatrix} 0 & I_n \\ -I_n & 0 \end{pmatrix}$$
satisfies $J^T = -J$, $J^2 = -I_{2n}$, and $\det J = 1$. It defines the canonical symplectic
bilinear form
$$\omega(u, v) = u^T J v = \sum_{i=1}^n (u_{q_i} v_{p_i} - u_{p_i} v_{q_i}),$$
which is antisymmetric ($\omega(u, v) = -\omega(v, u)$) and nondegenerate. A matrix $M \in
\mathrm{Mat}_{2n}(\mathbb{R})$ is **symplectic** ($M \in \mathrm{Sp}(2n)$) if $M^T J M = J$,
equivalently $\omega(Mu, Mv) = \omega(u, v)$. The set $\mathrm{Sp}(2n)$ is closed under
multiplication, transposition, and inversion, and satisfies **Liouville's orientation and volume
preservation theorem**:
$$\det M = 1 \qquad \forall M \in \mathrm{Sp}(2n).$$
In the Lean file, this is proved for **all** $n \in \mathbb{N}$ by induction on $n$ using
**symplectic transvections** $T_{v, c}(x) = x + c\,\omega(v, x)\,v$, each of which has
$\det T_{v, c} = 1$ by continuity of $t \mapsto \det T_{v, t} \in \{-1, 1\}$ and the Intermediate
Value Theorem.

For differentiable observables $F, G : \mathbb{R}^{2n} \to \mathbb{R}$, the **Hamiltonian vector
field** and **Poisson bracket** are
$$X_F(x) = J \nabla F(x) = \left(\frac{\partial F}{\partial p}, -\frac{\partial F}{\partial q}\right),
\qquad
\{F, G\}(x) = \omega(\nabla F(x), \nabla G(x)) = \sum_{i=1}^n \left(\frac{\partial F}{\partial q_i}\frac{\partial G}{\partial p_i} - \frac{\partial F}{\partial p_i}\frac{\partial G}{\partial q_i}\right).$$
The Poisson bracket satisfies antisymmetry, bilinearity, the **Leibniz rule**
$\{F, GH\} = G\{F, H\} + \{F, G\}H$, and for $C^2$ observables the **Jacobi identity**
$$\{F, \{G, H\}\} + \{G, \{H, F\}\} + \{H, \{F, G\}\} = 0$$
(proved from skew-symmetry $J_{ba} = -J_{ab}$ and Schwarz symmetry of second Fréchet derivatives
$D^2 F(e_a, e_b) = D^2 F(e_b, e_a)$). Along any Hamiltonian trajectory $\dot{z} = X_H(z)$,
$$\frac{d}{dt} F(z(t)) = \{F, H\}(z(t)),$$
giving conservation of energy $H(z(t)) = H(z(0))$, the first-integral criterion ($\{F, H\} = 0$),
and **Liouville's theorem** $\operatorname{div}(X_H) = 0$ for every $C^2$ Hamiltonian $H$.

### 2. Lagrangian subspaces and the Liouville–Arnold involutivity theorem

For any subspace $W \le \mathbb{R}^{2n}$, its symplectic orthogonal complement
$W^\omega = \{u \in \mathbb{R}^{2n} \mid \forall v \in W,\ \omega(u, v) = 0\}$ satisfies
$$\dim W + \dim W^\omega = 2n.$$
Consequently every **isotropic** subspace ($W \le W^\omega$) has $\dim W \le n$, and a subspace
is **Lagrangian** (isotropic of dimension $n$) if and only if $W^\omega = W$.

Given $n$ functions $F_1, \dots, F_n$ at $x \in \mathbb{R}^{2n}$ whose gradients
$\nabla F_1(x), \dots, \nabla F_n(x)$ are linearly independent and pairwise in involution
($\{F_i, F_j\}(x) = 0$):
1. The Hamiltonian vector fields $X_i = J \nabla F_i(x)$ are linearly independent;
2. Every $X_i$ is tangent to the joint level set ($\nabla F_j(x) \cdot X_i = \{F_j, F_i\}(x) = 0$);
3. Their span $W = \operatorname{span}_{\mathbb{R}}\{X_1, \dots, X_n\}$ is an $n$-dimensional
   **Lagrangian subspace** of $(\mathbb{R}^{2n}, \omega)$;
4. Since $\omega(J \nabla F_j(x), v) = \nabla F_j(x) \cdot v = dF_j(x)(v)$, the joint kernel
   $K = \bigcap_{j=1}^n \ker dF_j(x)$ equals $W^\omega$, hence $W = K$.

### 3. Arnold's discrete-subgroup lemma, invariant tori, and non-resonant ergodicity

The topological core of the Liouville–Arnold theorem classifies compact quotients of
$\mathbb{R}^n$ by discrete subgroups:
- **Discrete-subgroup lattice lemma:** Every discrete additive subgroup $\Gamma \le \mathbb{R}^n$
  is a free abelian lattice of rank $k \le n$ generated over $\mathbb{Z}$ by $k$
  $\mathbb{R}$-linearly independent vectors $v_1, \dots, v_k \in \mathbb{R}^n$.
- **Compact quotient $\Rightarrow$ full rank ($k = n$):** If $\mathbb{R}^n / \Gamma$ is compact,
  then $\operatorname{span}_{\mathbb{R}}(\Gamma) = \mathbb{R}^n$; otherwise a nonzero linear
  functional vanishing on $\operatorname{span}_{\mathbb{R}}(\Gamma)$ descends to a continuous
  surjection $\mathbb{R}^n / \Gamma \twoheadrightarrow \mathbb{R}$, contradicting compactness.
- **Invariant-torus classification:** The basis coordinate map induces a topological group
  isomorphism (homeomorphism and additive group isomorphism)
  $$\mathbb{R}^n / \Gamma \;\xrightarrow{\;\sim\;}\; \mathbb{T}^n = (\mathbb{R}/\mathbb{Z})^n.$$
  Conversely, any full-rank lattice $\Gamma = \mathbb{Z}b_1 + \dots + \mathbb{Z}b_n$ has compact
  quotient $\mathbb{R}^n / \Gamma$ (covered by the unit cube $[0, 1]^n$).

On $\mathbb{T}^n$, a constant frequency vector $\omega \in \mathbb{R}^n$ generates the linear
quasi-periodic flow $\theta(t) = \theta_0 + t\omega \pmod{\mathbb{Z}^n}$. When $\omega$ is
**non-resonant** ($k \cdot \omega \neq 0$ for all $k \in \mathbb{Z}^n \setminus \{0\}$), every
nonzero Fourier mode $e_k(\theta) = e^{2\pi i k \cdot \theta}$ satisfies
$$\left|\frac{1}{T}\int_0^T e_k(\theta_0 + t\omega)\,dt\right|
  = \left|\frac{e^{2\pi i (k \cdot \omega) T} - 1}{2\pi i (k \cdot \omega) T}\right|
  \le \frac{2}{2\pi |k \cdot \omega|\,T} \longrightarrow 0 \quad (T \to \infty),$$
so for every trigonometric polynomial $f(\theta) = \sum_{k \in S} c_k e_k(\theta)$ on
$\mathbb{T}^n$, the Birkhoff time average converges to the constant Fourier mode (space average)
$c_0$ (**Kronecker–Weyl ergodicity**).

### 4. Canonical action–angle coordinates for $n$-DOF harmonic oscillators

For an $n$-degree-of-freedom harmonic oscillator with positive frequencies $\omega_1, \dots,
\omega_n > 0$ and Hamiltonian
$$H(q, p) = \sum_{i=1}^n H_i(q, p), \qquad H_i(q, p) = \frac{p_i^2}{2} + \frac{\omega_i^2 q_i^2}{2},$$
the $n$ mode energies satisfy $\{H_i, H_j\} = 0$. On the positive-action domain $I_i > 0$, the
**action–angle transformation** $\Phi(\theta, I) = (q, p)$ given by
$$q_i = \sqrt{\frac{2 I_i}{\omega_i}}\,\sin\theta_i, \qquad
  p_i = \sqrt{2 I_i \omega_i}\,\cos\theta_i$$
has an explicitly computed block-diagonal Jacobian $D\Phi(\theta, I)$ that is strictly symplectic
($D\Phi^T J D\Phi = J$, hence $\det D\Phi = 1$ and $dp \wedge dq = dI \wedge d\theta$). Under
$\Phi$, the Hamiltonian depends solely on the actions,
$$H(\Phi(\theta, I)) = \sum_{i=1}^n \omega_i I_i,$$
and Hamilton's equations reduce to $\dot{\theta}_i = \omega_i$, $\dot{I}_i = 0$, whose linear
torus trajectories $(\theta_0 + t\omega, I_0)$ push forward under $\Phi$ to exact trajectories
of $H(q, p)$ on $\mathbb{R}^{2n}$.

## What the Lean file proves

| Topic | Lean declaration | Status |
|---|---|---|
| Symplectic matrix $J^T = -J$, $J^2 = -I$, $\det J = 1$ | `sympJ_transpose`, `sympJ_sq`, `sympJ_det` | proved |
| Symplectic form antisymmetry & nondegeneracy | `sympForm_antisymm`, `sympForm_nondegenerate` | proved |
| $\mathrm{Sp}(2n)$ group closure (`1`, `*`, `ᵀ`, `⁻¹`) | `isSymplecticMatrix_mul`, `isSymplecticMatrix_transpose`, `isSymplecticMatrix_inv` | proved |
| Liouville determinant preservation $\det M = 1$ ($\forall n$) | `isSymplecticMatrix_det_eq_one` | proved |
| Poisson bracket antisymmetry & Leibniz rule | `poissonBracket_antisymm`, `poissonBracket_mul` | proved |
| Jacobi identity for $C^2$ observables | `poissonBracket_jacobi` | proved |
| Hamiltonian flow $\dot{F} = \{F, H\}$, energy & first integrals | `hamFlow_deriv_eq_poisson`, `hamFlow_energy_conserved`, `firstIntegral_iff_poisson_zero` | proved |
| Liouville's divergence-free theorem $\operatorname{div}(X_H) = 0$ | `hamVec_div_zero` | proved |
| Symplectic orthogonal dimension & Lagrangian characterization | `finrank_sympOrthogonal`, `isIsotropic_finrank_le`, `isLagrangian_iff_eq_sympOrthogonal` | proved |
| Liouville–Arnold tangent-space involutivity theorem | `involution_spans_lagrangian` | proved |
| Arnold's discrete-subgroup lattice lemma ($k \le n$) | `discrete_addSubgroup_free_basis` | proved |
| Compact quotient $\Rightarrow$ full-rank lattice ($k = n$) | `compact_quotient_full_rank` | proved |
| Topological group isomorphism $\mathbb{R}^n / \Gamma \simeq_t \mathbb{T}^n$ | `arnold_torus_homeomorph`, `full_rank_lattice_compact_quotient` | proved |
| Quasi-periodic linear torus flow & non-resonant ergodicity | `torus_quasiperiodic_flow`, `nonresonant_time_average_eq_space_average` | proved |
| $n$-DOF harmonic oscillator involutivity & action–angle map | `harmonicModeH_involution`, `actionAngleMap_hasFDerivAt` | proved |
| Symplecticity & volume preservation of action–angle Jacobian | `actionAngle_isSymplecticMatrix`, `actionAngle_jacobian_det_eq_one` | proved |
| Hamiltonian reduction $H = \sum \omega_i I_i$ & canonical torus flow | `actionAngle_hamiltonian`, `action_angle_canonical` | proved |

## How the formal statements match the paper

- **Full-generality $\det M = 1$ for $\mathrm{Sp}(2n)$:** Rather than stopping at $|\det M| = 1$
  or $n = 1$, `isSymplecticMatrix_det_eq_one` proves $\det M = 1$ for arbitrary $n \in \mathbb{N}$
  by decomposing any symplectic matrix via symplectic transvections $T_{v, c}$ (each shown to
  have determinant $+1$ by continuity along $t \mapsto T_{v, t}$ and the Intermediate Value
  Theorem) to reduce block-diagonally to $\mathrm{Sp}(2(n - 1))$.
- **Coordinate convention for action–angle variables:** On `Phase n := Fin n ⊕ Fin n → ℝ`,
  canonical coordinates pair `Sum.inl i` with position/angle (`q_i` / `θ_i`) and `Sum.inr i` with
  conjugate momentum/action (`p_i` / `I_i`). With `q_i = √(2 I_i / ω_i) sin θ_i` and
  `p_i = √(2 I_i ω_i) cos θ_i`, the Jacobian $D\Phi(\theta, I)$ satisfies $D\Phi^T J D\Phi = +J$
  and $\det D\Phi = +1$, and Hamilton's equations for $\tilde{H}(\theta, I) = \sum_i \omega_i I_i$
  give $\dot{\theta}_i = +\omega_i$ and $\dot{I}_i = 0$ with exact canonical signs.
- **Discrete subgroups via Mathlib's `IsZLattice`:** Arnold's discrete-subgroup lemma restricts
  $\Gamma \le \mathbb{R}^n$ to its real linear span $W = \operatorname{span}_{\mathbb{R}}(\Gamma)$,
  where $\Gamma$ becomes a full-rank `IsZLattice ℝ` in the finite-dimensional proper normed space
  $W$; this directly supplies freeness, finiteness, and $\operatorname{rank}_{\mathbb{Z}}(\Gamma)
  = \dim_{\mathbb{R}} W \le n$ without repeating geometry-of-numbers boilerplate.
- **What is not yet formalized:** The global manifold-level construction of the $\mathbb{R}^n$
  flow action on a compact connected regular level set $M_c$ inside a general $2n$-dimensional
  symplectic manifold, the local Poincaré-lemma construction of canonical action–angle charts
  around $M_c$, and the quantitative KAM small-denominator iteration for perturbed near-integrable
  Hamiltonians are left for future formalization.
