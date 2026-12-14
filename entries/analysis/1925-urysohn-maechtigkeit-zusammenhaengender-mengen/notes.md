## Background

Pavel Samuilovich Urysohn (1898–1924), a student of Nikolai Luzin and close collaborator of Pavel
Alexandroff, was one of the founders of modern point-set topology and dimension theory. He finished
this memoir at Batz-sur-Mer (*Le Batz, Loire Inférieure*) in Brittany on **14 August 1924**,
dedicating it to his friend Paul Alexandroff; three days later, on **17 August 1924**, he drowned
while swimming off the Breton coast at the age of twenty-six. Alexandroff submitted the manuscript
to *Mathematische Annalen* on 23 August 1924 and saw it through publication in volume 94 (1925),
pp. 262–295.

Though the paper's title asks a seemingly specialized question—what is the smallest possible
cardinality of a connected set in a general topological space?—it became one of the foundational
documents of twentieth-century topology. In the course of answering Hausdorff's and Alexandroff's
questions, Urysohn:

1. Systematized the separation axioms ($\alpha, \overline{\alpha}, \beta, \gamma, \delta$, i.e.
   Hausdorff, Urysohn/$T_{2\frac12}$, regular, normal, completely normal), building on Vietoris,
   Tietze, and Alexandroff.
2. Introduced the inductive construction of a dyadic and real-indexed scale $\{G_t\}_{0 \le t \le 1}$
   of open sets with $\overline{G}_{t_1} \subset G_{t_2}$ for $t_1 < t_2$ (§ 10), which yields
   both his cardinality theorem for normal spaces (Chapter II) and **Urysohn's Lemma** (§ 25).
3. Constructed a countable connected second-countable Hausdorff space $R$ (Chapter III) on which
   every continuous real-valued function is constant (§ 26), answering a problem of Fréchet.
4. Proved the **Tietze–Urysohn Extension Theorem** for arbitrary normal spaces and showed that
   Urysohn's Lemma characterizes normality (§ 28), while announcing his celebrated metrization
   theorem (*Zum Metrisationsproblem*, Math. Ann. 94 (1925), 309–315).

## What the paper does

Following Hausdorff's *Grundzüge der Mengenlehre* (1914), every "topological space" in Urysohn's
paper is Hausdorff ($T_2$), and *Gebiet* denotes an arbitrary open set (not necessarily connected).
Disregarding singletons (Footnote 22), the paper is organized into an Introduction, three Chapters,
and three Appendices:

- **Introduction (§ 1, pp. 262–264).** Recalls Hausdorff's definition of connectedness via
  separated sets ($H(A, B) = A\overline{B} + B\overline{A} = 0$, Eq. (1)) and Hausdorff's theorem
  that every nontrivial connected subset of a metric space has cardinality at least $\mathfrak{c} = 2^{\aleph_0}$.
  Poses the problem of determining the most general class of topological spaces in which this
  theorem holds.
- **Chapter I: Auxiliary concepts. Separation (§§ 2–8, pp. 264–270).** Defines regularity (§ 2),
  the separation hierarchy $\alpha$ (Hausdorff), $\beta$ (regular), $\gamma$ (normal), $\delta$
  (completely normal) (§ 3), and their closure-separated analogues $\overline{\alpha}, \overline{\beta}, \overline{\gamma}, \overline{\delta}$
  (§ 5), observing $\overline{\beta} = \beta$ and $\overline{\gamma} = \gamma$, while
  $\overline{\alpha}$ ("spaces without inseparable points", now called *Urysohn spaces*) lies
  strictly between $\alpha$ and $\beta$. Proves (§ 4, extending an argument of Alexandroff) that
  countable separated sets in a regular space can be separated by disjoint open sets, so every
  countable regular space is completely normal. Constructs a countable Hausdorff space $E$ with an
  inseparable pair of points (§ 6), defines connectedness between two points (§ 7, showing
  inseparable points make a space connected between them), and defines inductive dimension $0$ and
  positive dimension ($\dim C > 0$, § 8).
- **Chapter II: Cardinality theorems for connected sets (§§ 9–11, pp. 271–273).** States **Satz I**
  (in a normal space, every set of positive dimension has cardinality $\ge 2^{\aleph_0}$) and
  **Satz II** (in a regular space, every set of positive dimension is uncountable). Deduces Satz II
  immediately from Satz I and § 4 (a countable regular subspace is normal). Proves Satz I by
  constructing in § 10 (Hilfssätze 1–4) a real-indexed scale $\{G_t\}_{0 \le t \le 1}$ of open
  sets between a closed set $F$ and an open set $G_1 \supset F$ with $\overline{G}_{t_1} \subset G_{t_2}$
  for $t_1 < t_2$, whose boundaries $\Phi_t = \overline{G}_t - G_t$ are pairwise disjoint (Zusatz).
  In § 11, if $\#C < 2^{\aleph_0}$, then for any $x \in C$ and neighborhood $U_x$ one picks
  $t_0 < 1$ with $C \cap \Phi_{t_0} = \emptyset$, splitting $C$ into separated sets
  $A = C \cap G_{t_0}$ and $B = C - A$ with $x \in A \subset U_x$, so $\dim C = 0$.
- **Chapter III (§§ 12–17, pp. 274–283; not yet translated).** Glues countably many copies
  $E^\lambda$ of the space $E$ from § 6 to build a countable second-countable Hausdorff space $R$
  in which every pair of points is inseparable, hence $R$ is connected by § 7.
- **Appendix I (§§ 18–21, pp. 283–288; not yet translated).** Studies heredity ("transitivity")
  of separation axioms: proves that all subspaces of a normal space are normal iff the space is
  completely normal (§ 18), and that every second-countable normal space (more generally, every
  normal space in which every open set is an $F_\sigma$) is completely normal (§§ 19–21).
- **Appendix II (§§ 22–23, pp. 288–290; not yet translated).** Constructs a countable Hausdorff
  space on $\mathbb{N} \cup \{0\}$ (via rapidly growing sequences $a_n/n \to \infty$) that fails
  the first countability axiom at $0$.
- **Appendix III: On a problem of Mr. M. Fréchet (§§ 24–28, pp. 290–295).** Solves Fréchet's
  problem on the existence of non-constant continuous real-valued functions:
  - **§ 25 (Urysohn's Lemma):** Given disjoint closed sets $A, B$ in a normal space $E$, extends
    the scale $\{G_t\}$ of § 10 (for $F = A$, $G_1 = E - B$) to all $t \in \mathbb{R}$ by
    $G_t = \emptyset$ ($t < 0$) and $G_t = E$ ($t > 1$), and sets $f(x) = \tau_x = \sup\{t : x \notin G_t\}$,
    proving $f$ is continuous, $f = 0$ on $A$, $f = 1$ on $B$, and $0 \le f \le 1$.
  - **§ 26:** Shows every continuous real-valued function on the countable connected Hausdorff
    space $R$ of Chapter III is constant.
  - **§ 27:** Connects Fréchet's problem back to cardinality: disconnected spaces admit
    non-constant continuous functions; conversely, if continuous functions separate points (resp.
    points from closed sets), then every set connected between two points (resp. every set of
    positive dimension) has cardinality $\ge 2^{\aleph_0}$.
  - **§ 28:** Announces Urysohn's metrization theorem, proves the **Tietze–Urysohn Extension
    Theorem** for bounded continuous functions on closed subsets of normal spaces via a uniformly
    convergent series with geometric ratio $2/3$, and proves the **converse of Urysohn's Lemma**:
    functional separation of disjoint closed sets (even without $0 \le f \le 1$) is equivalent to
    normality.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| § 25, Satz: Urysohn's Lemma (continuous $f : X \to [0, 1]$ separating disjoint closed sets) | `urysohn_lemma` | proved |
| § 28 (p. 293): General $[\alpha, \beta]$ form of Urysohn's Lemma | `urysohn_lemma_Icc` | proved |
| § 28 (p. 295): Converse of Urysohn's Lemma (characterization of normality) | `normalSpace_iff_urysohn` | proved |
| § 25, Vorbemerkung: Point separation in normal $T_1$ spaces | `exists_continuous_ne_of_normal` | proved |
| § 25, Vorbemerkung: Complete regularity of normal $T_1$ spaces | `exists_continuous_zero_one_of_mem_isOpen` | proved |
| § 5: Equivalence of normality ($\gamma$) and closed-neighborhood separation ($\overline{\gamma}$) | `normalSpace_iff_closure_disjoint` | proved |
| § 10, Hilfssatz 1: $F \subset G_0 \subset \overline{G}_0 \subset G_1$ | `hilfssatz_1` | proved |
| § 10, Hilfssatz 4 & Zusatz: Real-indexed scale $\{G_t\}$ with pairwise disjoint boundaries $\Phi_t$ | `hilfssatz_4_real_scale` | proved |
| § 9, Satz I (§ 11): Every set of positive dimension in a normal $T_1$ space has cardinality $\ge \mathfrak{c}$ | `satz_I_posDim` | proved |
| § 9, Satz I (connected sets & spaces): Every nontrivial connected normal $T_1$ space has cardinality $\ge \mathfrak{c}$ | `continuum_le_card_of_isConnected`, `continuum_le_card_of_connectedSpace` | proved |
| § 9, Corollary: No countable nontrivial space is connected and normal $T_1$ | `not_countable_of_connected_normal` | proved |
| § 4, Satz: Countable separated sets in a regular space are separable by open sets | `separated_countable_of_regular` | proved |
| § 4, Folgerung: Every countable regular space is completely normal | `completelyNormalSpace_of_countable_regular` | proved |
| § 9, Satz II: Every set of positive dimension (and nontrivial connected set) in a regular $T_1$ space is uncountable | `uncountable_of_posDim_regular`, `uncountable_of_connected_regular` | proved |
| § 7, Satz & Folgerung: Inseparable points imply connectedness | `connectedBetween_of_inseparable`, `connectedSpace_of_inseparable` | proved |
| § 26: All pairs inseparable implies every continuous $f : X \to \mathbb{R}$ is constant | `continuous_const_of_inseparable` | proved |
| § 27: Point-separating continuous functions imply sets connected between two points have cardinality $\ge \mathfrak{c}$ | `continuum_le_card_of_separatesPoints`, `exists_nonconstant_continuous_of_not_connected` | proved |
| § 28 (pp. 293–294): Tietze–Urysohn Extension Theorem for bounded continuous functions | `tietze_urysohn_extension` | proved |

### How the formal statements match the paper

- **Separation axioms (`NormalSpace` vs. `T4Space`, `RegularSpace` vs. `T3Space`).** In 1925,
  following Hausdorff, Urysohn builds the Hausdorff axiom ($T_2$, hence $T_1$) into the definition
  of a "topological space". In Mathlib, `NormalSpace` and `RegularSpace` do *not* include
  `T1Space`. In `SovietLean/Analysis/Urysohn1925Connected.lean`, we state each theorem with the
  exact separation axioms it actually uses: `urysohn_lemma`, `urysohn_lemma_Icc`,
  `normalSpace_iff_urysohn`, `normalSpace_iff_closure_disjoint`, `hilfssatz_1`,
  `hilfssatz_4_real_scale`, and `tietze_urysohn_extension` require only `[NormalSpace X]`, while
  point separation (`exists_continuous_ne_of_normal`, `exists_continuous_zero_one_of_mem_isOpen`)
  and the cardinality theorems (`satz_I_posDim`, `continuum_le_card_of_connectedSpace`,
  `uncountable_of_posDim_regular`) additionally assume `[T1Space X]` (so singletons $\{x\}$ are
  closed; full Hausdorffness is not needed).
- **Separated sets, connectedness between points, and dimension 0.** `IsSeparated`, `Inseparable`,
  `ConnectedBetween`, `HasDimZero`, and `HasPosDim` translate Urysohn's Eq. (1), Eq. (5*), § 7,
  and § 8 (Eq. (6)) literally. Urysohn's convention excluding singletons (§ 1, p. 263 and Footnote
  22) is made explicit via `[Nontrivial X]` or `a ≠ b`.
- **Comparison with Mathlib (`Mathlib/Topology/UrysohnsLemma.lean` and `TietzeExtension.lean`).**
  - `urysohn_lemma` cites Mathlib's `exists_continuous_zero_one_of_isClosed` (by Yury Kudryashov).
    As Kudryashov explains in Mathlib's module docstring, Mathlib avoids formalizing dyadic
    induction directly by recursively bisecting closed-open pairs `Urysohns.CU` and taking the
    supremum of dyadic midpoint approximations `approx n`, proving continuity with a $(3/4)^n$
    contraction bound.
  - `tietze_urysohn_extension` cites Mathlib's
    `BoundedContinuousFunction.exists_extension_norm_eq_of_isClosedEmbedding'` (by Yury Kudryashov),
    whose proof follows the exact geometric-series $2/3$ iteration in Urysohn's § 28 (with explicit
    handling of the $\mu_0 = 0$ case).
  - Our proof of `hilfssatz_4_real_scale` reverses the order of the paper: it defines the real
    scale $G_t = \{x : f(x) < (t + 1)/3\}$ ($0 \le t < 1$), $G_1 = U$, from a Urysohn function
    $f$, whereas Urysohn builds $\{G_t\}$ first in § 10 via dyadic induction and obtains $f$ from
    it in § 25.
  - All other proofs (`separated_countable_of_regular`, `satz_I_posDim` via § 11's disjoint
    boundaries $\Phi_t$, `uncountable_of_posDim_regular` via § 9's reduction to Satz I + § 4,
    `connectedSpace_of_inseparable`, `continuous_const_of_inseparable`,
    `continuum_le_card_of_separatesPoints` via § 27's level sets $C_t$, and the converse
    `normalSpace_iff_urysohn`) follow Urysohn's own proofs directly.

## Remarks and errata in the original

- **Offprint pagination in the Table of Contents (p. 262).** The *Inhaltsübersicht* lists page
  numbers `1, 3, 10, 13, 22, 27, 29`, which are offprint/manuscript page numbers shifted by 261
  from the *Mathematische Annalen* pages `262, 264, 271, 274, 283, 288, 290`.
- **Terminology: *Gebiet* = open set.** Following Hausdorff's *Grundzüge* (1914, p. 215; cited in
  Footnote 14), Urysohn uses *Gebiet* for any open set, without assuming connectedness.
- **Footnote 6 (p. 263).** Prints `[01]` without a comma for the unit interval $[0, 1]$, and
  prints "Punkte $x$ und $y = \overline{ax} + \overline{ay}$" (meaning the distance between $x$ and
  $y$ is $\overline{ax} + \overline{ay}$).
- **§ 4 (pp. 266–267).** Prints $B = \{b_1, \ldots, b_2, \ldots, b_n, \ldots\}$ with an extra
  ellipsis; numbers equation $(4')$ before $(4)$; and on p. 267 omits `= 0` after
  $\overline{W}_{b_{n+1}} \cdot P_n$ (printing a comma instead).
- **§ 6 (pp. 268–269).** Prints $c_i$ without braces in $E = a + b + \{a_{ik}\} + \{b_{ik}\} + c_i$,
  and prints $\overline{V}_b^{n+m}$ without parentheses around the superscript $n+m$ on p. 269.
- **§ 10, Hilfssatz 4 (p. 273).** Prints "(für $i < j$)" where "(für $r_i < r_j$)" is meant, and
  contains the typographical error `uud` for `und`.
- **Appendix II heading (p. 288).** The printed heading of Anhang II reads "Ein abzählbarer Raum,
  in dem das **II.** Abzählbarkeitsaxiom nicht erfüllt ist", a misprint for "**I.**
  Abzählbarkeitsaxiom" (as correctly printed in the Table of Contents on p. 262, Footnote 30 on
  p. 274, and the proof in § 23 on p. 290). Note that in a countable space, failing the first
  countability axiom also implies failing the second, though Urysohn specifically aimed to refute
  the first countability axiom.
- **§ 28, Tietze–Urysohn proof edge case (pp. 293–294).** When $\mu_0 = \sup_{x \in F} |\varphi(x)| = 0$
  (or $\mu_n = 0$ at some step $n$), the sets $A_n = \{\varphi_n \le -\mu_n/3\}$ and
  $B_n = \{\varphi_n \ge \mu_n/3\}$ both equal $F$ and are not disjoint. The edge case is trivial:
  if $\mu_n = 0$ then $\varphi_n \equiv 0$ and one simply takes $f_n \equiv 0$ (or equivalently
  replaces $\mu_n$ by $(2/3)^n \mu_0$ once $\mu_0 > 0$). Mathlib's `tietze_extension_step`
  explicitly handles `f = 0` separately for the same reason.

## To check

- **Second-reader review of `translation.md`** against the GDZ scan (`PPN235181684_0094`).
- **Missing scan page p. 283.** In the local scan batch (`p01.jpg`–`p34.jpg`), `p22.jpg` (journal
  p. 283, end of § 17 and opening of Appendix I § 18) was absent; none of the translated sections
  depend on p. 283, but it will be needed when translating Chapter III and Appendix I.
- **Remaining sections.** Chapter III (§§ 12–17), Appendix I (§§ 18–21), and Appendix II
  (§§ 22–23) are not yet translated.
- **Historical references in footnotes** (Hausdorff 1914; Vietoris 1921; Tietze 1923; Fréchet
  1921; Sierpiński *Fund. Math.* 2; Alexandroff–Urysohn *Mém. sur les espaces topologiques
  compacts*; Lebesgue, Brouwer, de la Vallée Poussin, Bohr/Carathéodory, Tietze, Hausdorff in
  Footnote 51) are transcribed verbatim from the scan and have not been independently cross-checked.
- **Published English translations.** No full published English translation of the 1925 paper was
  found, though this was not searched exhaustively.
