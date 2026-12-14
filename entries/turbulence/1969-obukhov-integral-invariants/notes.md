## About the translation

The translation follows the original's equation numbering, so the Lean labels and these notes
can cite equations by number. The final part of the paper (from the Friedmann–Keller chain to
the end, p. 312) and equations (25)–(28) were drafted with AI assistance from the scanned
original and are awaiting a check against it.

## The setting

Obukhov looks for the common structure of two classical systems: the Euler equations of an
ideal incompressible fluid and Euler's equations for a free rigid body. Both are quadratic in
the unknowns and both conserve a positive quadratic energy. He calls a system
$\dot u^i = \Gamma^i_{\lambda\mu} u^\lambda u^\mu$ on $\mathbb R^n$ a **system of hydrodynamic
type** when

1. $\Gamma^i_{jk} = \Gamma^i_{kj}$ (this costs nothing: only the symmetric part enters);
2. phase volume is preserved, which for a quadratic field means $V_j = \Gamma^\lambda_{j\lambda} = 0$;
3. the energy $2E = g_{\mu\nu}u^\mu u^\nu$ is conserved, which follows from the cyclic identity
   $\Gamma_{i,jk} + \Gamma_{j,ki} + \Gamma_{k,ij} = 0$.

Galerkin truncations of ideal hydrodynamics in a periodic box are examples, as T. D. Lee
observed in 1952, and so are the finite-difference schemes used in numerical weather forecasting.

## Why it matters for turbulence

Because volume is preserved, the phase density obeys the Liouville equation, and any function
of the integrals of motion is a stationary density. Energy alone gives the Boltzmann (Gaussian,
"white-noise") distribution. A *non-trivial* stationary Gaussian requires a second quadratic
integral, and Obukhov argues these are exceptional. He gives two examples:

- **$n = 3$:** every such system is equivalent to the free rigid body. In canonical form
  $\dot u_1 = p u_2 u_3$, $\dot u_2 = q u_3 u_1$, $\dot u_3 = r u_1 u_2$ with $p + q + r = 0$,
  and the second integral is $I = (q-r)u_1^2 + (r-p)u_2^2 + (p-q)u_3^2$.
- **Two-dimensional ideal flow:** energy and enstrophy are both conserved, which gives a
  two-parameter family of Gaussian measures. In the Laplacian eigenbasis the modal variances
  have the form $C^2 / [k^2(1 + L_0^2 k^2)]$, with $C$ an intensity and $L_0$ a length scale of
  the "two-dimensional turbulence". These are the absolute equilibria that Kraichnan (1967) had
  also used for two-dimensional turbulence.

The paper ends with the **Friedmann–Keller moment chain** for these systems: the equations
linking the second moments $B^{ij} = \langle u^i u^j\rangle$ to the third moments, and the
third moments to the fourth. Close the chain with **Millionshchikov's hypothesis**, which
expresses fourth moments through second moments as for a Gaussian. Obukhov states that any
stationary solution of the closed system is then an *exact* Gaussian solution of the whole chain.
All odd moments vanish, and the quadratic form built from the inverse of $B$ is an exact
integral of motion. So again, non-trivial solutions need a second quadratic integral besides
the energy.

He also counts the free parameters: for a fixed energy form, $\Gamma$ has
$N = n(n+2)(n-2)/3$ independent components, so $N = 5$ when $n = 3$.

## What the Lean file proves

All statements are in Obukhov's "Cartesian" coordinates $g_{ik} = \delta_{ik}$.

| Paper | Lean | Status |
|---|---|---|
| cyclic identity ⇒ energy conserved | `energy_identity`, `energy_conserved` | proved |
| volume preservation ⇔ $V_j = 0$ | `divergence_free_iff` | proved |
| Boltzmann distribution is stationary | `boltzmann_stationary` | proved |
| canonical $n=3$ form is admissible iff $p+q+r=0$ | `canonical_cyclic` | proved |
| $E$ and $I$ conserved for $n = 3$ | `rigid_body_integrals` | proved |
| $N = n(n+2)(n-2)/3$ for $n \ge 2$ | `finrank_shtSpace` | proved |
| Dikii's matrix $A$ is symmetric, traceless, pseudotensor under $O(3)$ | `dikiiMatrix_isHermitian`, `dikiiMatrix_transformTensor` | proved |
| every $n = 3$ S.H.T. rotates into canonical form (eqs. (13)–(14), fn. 1) | `dikii_canonical_form` | proved |
| every $n = 3$ S.H.T. has a second independent quadratic integral (eq. (15)) | `sht3_second_integral` | proved |
| Millionshchikov closure (28) reduces eq. (27) under (25) | `fk3_millionshchikov_eq` | proved |
| stationary closure ⇒ $\sigma = B^{-1}$ is an exact integral & stationary Gaussian | `millionshchikov_stationary_integral`, `sht_integral_gives_millionshchikov_stationary` | proved |
| stationary closure ⇒ exact Gaussian solution of the full Friedmann–Keller chain | `millionshchikov_exact_gaussian_chain` | proved |
| non-trivial stationary solution ⇒ second independent quadratic integral | `millionshchikov_nontrivial_second_integral` | proved |

## Notes on the source

- **Factor of 2.** With a symmetric $\Gamma$, $\dot u^1 = 2\Gamma_{1,23}u^2u^3$, so the canonical
  equations $\dot u_1 = p u_2 u_3$ correspond to $\Gamma_{1,23} = p/2$, not $p$. This is a
  normalization and does not affect $p + q + r = 0$.
- **$n = 1$.** The formula for $N$ gives $-1$, but the space is $\{0\}$; the count holds for
  $n \ge 2$.

## How the count is proved

Tensors $\Gamma_{i,jk}$ symmetric in $j,k$ form a space of dimension $n\binom{n+1}{2}$. The cyclic
sum $\Gamma_{i,jk}+\Gamma_{j,ki}+\Gamma_{k,ij}$ of such a tensor is *totally* symmetric, and every
totally symmetric $T$ arises (from $\Gamma = T/3$). So the cyclic sum maps onto a space of
dimension $\binom{n+2}{3}$, the number of multisets of size 3. The trace $V_j$ then maps onto
$\mathbb R^n$: for each $j$, pick $l \ne j$ (this is where $n \ge 2$ is needed) and take
$\Gamma_{l,jl}=\Gamma_{l,lj}=1$, $\Gamma_{j,ll}=-2$, which has zero cyclic sum and trace $e_j$.
Rank–nullity gives
$$N = n\binom{n+1}{2} - \binom{n+2}{3} - n = \frac{n(n+2)(n-2)}{3}.$$
- **The second integral needs nothing.** $I$ is conserved for *any* $p, q, r$:
  $(q-r)p + (r-p)q + (p-q)r = 0$ identically. The condition $p + q + r = 0$ is needed only for
  the energy.
- **A slip in the original.** The paper says the symmetry condition (5) is easy to check in the periodic
  case via Fourier modes. The argument given, that each $\Gamma^j_{ij}$ vanishes, actually proves
  the volume condition (7).

## How Dikii's canonical form theorem is proved

Following footnote 1 of the paper, associate to any $\Gamma \in \mathrm{shtSpace}(3)$ L. A. Dikii's
$3 \times 3$ matrix $A_{ik} = \sum_{\lambda,\mu} \Gamma_{\lambda, k\mu}\varepsilon_{i\lambda\mu}$
(`dikiiMatrix`).

1. **Symmetry and tracelessness.** Symmetry of $\Gamma$ in its lower indices makes $\mathrm{tr}(A) = 0$
   (`dikiiMatrix_trace_zero`), while combining symmetry, the cyclic identity (11), and $V_j = 0$
   shows $A = A^T$ (`dikiiMatrix_isHermitian`).
2. **Reconstruction.** The map $\Gamma \mapsto A$ is a linear isomorphism from the 5-dimensional
   space $\mathrm{shtSpace}(3)$ onto the 5-dimensional space of traceless symmetric $3 \times 3$
   matrices, with explicit inverse (`sht3_eq_from_dikiiMatrix`)
   $$\Gamma_{i,jk} = \frac{1}{3}\sum_m \bigl(\varepsilon_{ijm} A_{mk} + \varepsilon_{ikm} A_{mj}\bigr).$$
   Equivalently, every 3-dimensional S.H.T. takes the vector-product form
   $\dot u = \tfrac{2}{3}(u \times A u)$.
3. **Orthogonal transformation and diagonalization.** Under $u = Q v$ with $Q \in O(3)$
   (`Qᵀ * Q = 1`), the pulled-back tensor $\tilde\Gamma$ stays in $\mathrm{shtSpace}(3)$
   (`transformTensor_mem_shtSpace`), and Dikii's matrix transforms as a pseudotensor:
   $A(\tilde\Gamma) = (\det Q)\, Q^T A(\Gamma) Q$ (`dikiiMatrix_transformTensor`). Applying
   Mathlib's finite-dimensional spectral theorem (`Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary`,
   by Alexander Bentkamp) yields $U \in O(3)$ diagonalizing $A$; replacing $U$ by $-U$ when
   $\det U = -1$ gives a proper rotation $Q \in SO(3)$ (`Q.det = 1`) such that
   $A(\tilde\Gamma) = \mathrm{diag}(d_0, d_1, d_2)$. The reconstruction formula then gives
   $\tilde\Gamma = \mathrm{canonical}(p, q, r)$ with
   $p = \tfrac{2}{3}(d_2 - d_1)$, $q = \tfrac{2}{3}(d_0 - d_2)$, $r = \tfrac{2}{3}(d_1 - d_0)$,
   satisfying $p + q + r = 0$ (`dikii_canonical_form`).
4. **Second independent integral.** The quadratic form $I_A(u) = \sum_{i,k} A_{ik} u_i u_k$
   (`dikiiIntegral`, which equals $\tfrac{1}{2}I$ of eq. (15) in canonical coordinates) is conserved
   along every solution of $\dot u = \mathrm{field}\,\Gamma\,u$; because $\mathrm{tr}(A) = 0$ while
   $\mathrm{tr}(I_3) = 3$, whenever $\Gamma \neq 0$ (hence $A \neq 0$), $A$ and $I_3$ are linearly
   independent (`sht3_second_integral`).

## How the Friedmann–Keller / Millionshchikov theorem is proved

1. **Reduction of eq. (27).** Substituting Millionshchikov's closure (28) into eq. (27) and using
   eq. (25) together with symmetry (5) cancels the $B^{\lambda\mu} B^{jk}$ terms and doubles the
   remaining ones (`fk3_millionshchikov_eq`):
   $$\mathrm{fk3}(\Gamma, B_4)_{ijk} = 2\Bigl(\Gamma^i_{\lambda\mu} B^{\lambda j} B^{\mu k} +
   \Gamma^j_{\lambda\mu} B^{\lambda k} B^{\mu i} + \Gamma^k_{\lambda\mu} B^{\lambda i} B^{\mu j}\Bigr).$$
2. **Exact quadratic integral and stationary Gaussian.** When this vanishes and $B$ is symmetric
   with symmetric inverse $\sigma$ ($\sigma B = I$), contracting with $\sigma_{ai}\sigma_{bj}\sigma_{ck}$
   yields Obukhov's generalized cyclic condition (10):
   $\sigma_{a\lambda}\Gamma^\lambda_{bc} + \sigma_{b\lambda}\Gamma^\lambda_{ca} + \sigma_{c\lambda}\Gamma^\lambda_{ab} = 0$
   (`isCyclicFor_of_fk3_millionshchikov`). Consequently $Q_\sigma(u) = \sigma_{ij} u^i u^j$ is an
   exact integral of motion and the Gaussian log-density satisfies the Liouville equation (17)
   (`millionshchikov_stationary_integral`). Conversely, for any S.H.T. ($\Gamma \in \mathrm{shtSpace}(n)$),
   any symmetric invertible $B$ whose inverse $\sigma$ satisfies (10) automatically solves eqs. (25)
   and (27)–(28) (`sht_integral_gives_millionshchikov_stationary`), where $V_j = 0$ is what kills the
   extra trace terms in (25).
3. **Exact solution of the entire infinite chain.** Centered Gaussian moments of all orders are
   defined by the Wick/Isserlis pairing recurrence (`gaussianMoment B`), which reproduces $B$ at
   order 2, vanishes at all odd orders (including $B^{ijk} = 0$), satisfies Millionshchikov's
   relation (28) at order 4, and is totally symmetric under permutations (`gaussianMoment_perm`).
   Expanding the $(m+1)$-th Friedmann–Keller right-hand side (`fkChainRHS`) along its two contracted
   indices splits into the pairing of those two indices (which vanishes by eq. (25)) plus a sum over
   ordered distinct triples $(p, q, w)$, whose average over cyclic shifts vanishes term-by-term by the
   stationary eq. (27) (`millionshchikov_exact_gaussian_chain`).
4. **Non-triviality.** If $B$ is not a scalar multiple of the identity (the Boltzmann white-noise
   covariance), then $\sigma = B^{-1}$ is linearly independent of $I_n$, so $Q_\sigma$ is a second
   quadratic integral independent of the energy (`millionshchikov_nontrivial_second_integral`).
