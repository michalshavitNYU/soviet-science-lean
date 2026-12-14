## Background

Pavel Samuilovich Urysohn (1898–1924) was a leading young topologist of the Moscow school (Luzin's student and Pavel Sergeyevich Alexandroff's closest collaborator). In April 1924 he presented the results of this paper to the Moscow Mathematical Society, and on 8 July 1924 to the Göttingen Mathematical Society during his European summer trip with Alexandroff. Five weeks later, on 17 August 1924, Urysohn drowned while swimming off Batz-sur-Mer in Brittany, aged 26.

As Alexandroff's opening editorial footnote `*`) explains, Urysohn had written up only §1 himself; Alexandroff drafted §§2–4 and the closing paragraph from his detailed knowledge of Urysohn's proofs and submitted the paper to *Mathematische Annalen* on 28 September 1924. It appeared in volume 94 (1925), pp. 309–315, immediately following Urysohn's longer paper *Über die Mächtigkeit der zusammenhängenden Mengen* (*Math. Ann.* 94, pp. 262–295), in whose Appendix III Urysohn's lemma had been proved.

A notable historical point revealed by reading the original paper is that **Urysohn's 1925 theorem assumes normality, not regularity**. At the very end of the paper (p. 315), Alexandroff/Urysohn explicitly posed as an **open problem** whether regularity alone suffices for second-countable topological spaces. That question was answered affirmatively the very next year by Andrey Nikolayevich Tychonoff (*Über einen Metrisationssatz von P. Urysohn*, *Math. Ann.* 95 (1926), pp. 139–142), who showed that every regular second-countable space is normal — giving the form of "Urysohn's metrization theorem" now standard in textbooks.

## What the paper does

Throughout the paper, a "topological space" (*topologischer Raum*) is a **Hausdorff space** in the sense of Hausdorff's *Grundzüge der Mengenlehre* (1914, p. 213), and *Gebiet* means simply an open set (Footnote 7).

1. **§1 (pp. 309–310)** introduces the metrization problem, recalls the second axiom of countability (Footnote 4) and normality (Tietze's "third separation axiom": disjoint closed sets can be separated by disjoint open sets), and announces that for second-countable spaces normality is necessary and sufficient for metrizability.
2. **§2 (pp. 310–311)** states the **Main Theorem** (*Hauptsatz*): *every normal topological space satisfying the second axiom of countability is metrizable*, and reformulates it as a necessary and sufficient condition for a topological space to be homeomorphic to a separable metric space. To make the paper self-contained, §2 states and proves the **Lemma** (*Hilfssatz* — Urysohn's lemma) via a dyadic family of open sets $G_{m/2^n}$ extended to all real $t$ by $G_t = \bigcup_{r_k < t} G_{r_k}$.
3. **§3 (pp. 312–313)** proves the Main Theorem directly — without embedding into $\ell^2$ or $\ell^\infty$ — by constructing an explicit weighted $\ell^1$ metric:
   - Fix a countable neighborhood basis $\{U_1, U_2, \ldots\}$ (Eq. (1)) and enumerate all pairs $\pi_n = (U_i, U_k)$ with $\overline{U}_i \subset U_k$ (Eq. (2)).
   - For each $\pi_n$, choose a Urysohn function $f_n : E \to [0, 1]$ with $f_n = 0$ on $\overline{U}_i$ and $f_n = 1$ on $E - U_k$, and set
     $$\varrho(x, y) = \sum_{n=1}^{\infty} \frac{1}{2^n} |f_n(x) - f_n(y)|. \tag{3}$$
   - Using Hausdorff's axiom (D) and normality, show that every open neighborhood of $x$ contains the closure of a smaller open neighborhood (Footnote 11: every normal Hausdorff space is regular), whence $\varrho(x, y) \ge 2^{-n} > 0$ for distinct $x \neq y$.
   - Verify **Fact I** (each $x \mapsto \varrho(a, x)$ is continuous by uniform convergence of (3), so every $\varrho$-ball contains a basic neighborhood) and **Fact II** (every basic neighborhood $U_k \ni a$ contains a $\varrho$-ball $S(a, 2^{-N})$). Thus $\varrho$ induces the original topology of $E$.
4. **§4 (pp. 313–314)** deduces the **Corollary** (*Korollar*): a compact (*kompakt*) Hausdorff space is metrizable if and only if it satisfies the second axiom of countability. Necessity follows from Hausdorff (1914, pp. 273–274); sufficiency follows from the Main Theorem once normality is established by a double Heine–Borel covering argument. Footnote 14 observes that the same argument proves normality for all *bicompact* (modern compact) Hausdorff spaces.
5. **Closing problem (p. 315)** notes that normal $\Rightarrow$ regular (Footnote 11) while the converse fails in general, and asks whether the converse holds for second-countable spaces, i.e., whether regularity alone suffices for metrizability of second-countable spaces.

## What the Lean file proves

| Paper | Lean | Status |
|---|---|---|
| §2, Hilfssatz (Urysohn's lemma) | `hilfssatz` | proved |
| §3, Footnote 11: open neighborhood contains closed neighborhood | `exists_open_closure_subset_of_normal` | proved |
| §3, Footnote 11: normal Hausdorff space is regular | `normal_t2_regular` | proved |
| §3, Fact I: continuity of $x \mapsto \varrho(a, x)$ | `rho_continuous_right` | proved |
| §3, Eqs. (1)–(3) & Facts I–II: explicit metric $\varrho$ generating the topology | `exists_urysohn_metric` | proved |
| §2, Hauptsatz: normal + 2nd countable Hausdorff $\Rightarrow$ metrizable | `hauptsatz` | proved |
| §2, p. 310: for 2nd countable Hausdorff spaces, metrizable $\Leftrightarrow$ normal | `metrizable_iff_normal_of_secondCountable` | proved |
| §2, p. 310: homeomorphic to separable metric space $\Leftrightarrow$ normal + 2nd countable | `homeomorph_separable_metric_iff` | proved |
| §4, Footnote 14: bicompact (compact) Hausdorff $\Rightarrow$ normal | `normal_of_compact_t2` | proved |
| §4, pp. 313–314: countably compact + 2nd countable Hausdorff $\Rightarrow$ normal | `normal_of_countablyCompact_secondCountable_t2` | proved |
| §4, Korollar (historical *kompakt* = countably compact) | `korollar_countablyCompact` | proved |
| §4, Korollar (*bikompakt* = modern compact) | `korollar_compact` | proved |
| p. 315 closing problem (Tychonoff 1926): regular + 2nd countable $\Rightarrow$ normal | `closing_problem_regular_secondCountable_normal` | proved |
| p. 315 closing problem (Tychonoff 1926): regular + Hausdorff + 2nd countable $\Rightarrow$ metrizable | `closing_problem_regular_secondCountable_metrizable` | proved |

### How the formal statements match the paper

- **Hausdorff axiom.** Urysohn's "topological space" is Hausdorff's (1914, p. 213), which includes the separation axiom (D) explicitly used in §3 (p. 312, fn. 10a) and §4 (p. 314). Accordingly, all theorems about topological spaces take `[TopologicalSpace E] [T2Space E]`. In Mathlib, `NormalSpace` does not include `T1Space`, whereas Urysohn's normal spaces are already Hausdorff (hence $T_1$, so singletons $\{x\}$ are closed and Footnote 11's normal $\Rightarrow$ regular holds).
- **Direct formalization of Urysohn's §3 metric.** Mathlib already contains Urysohn's metrization theorem in `Mathlib.Topology.Metrizable.Urysohn` (`TopologicalSpace.metrizableSpace_of_t3_secondCountable`, by Yury Kudryashov), which proves Tychonoff's regular version by constructing an embedding into $\ell^\infty = \mathbb{N} \to_b \mathbb{R}$. Rather than merely wrapping that theorem, `exists_urysohn_metric` and `hauptsatz` formalize **Urysohn's own §3 construction**: the explicit weighted $\ell^1$ series `rho f x y = ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) * |f n x - f n y|` (using 0-based Lean indexing for the 1-based Eq. (3)), proving continuity of `x ↦ rho f a x` by the Weierstrass $M$-test (`continuous_tsum`, Fact I), verifying separation of distinct points and Fact II, and building the compatible `MetricSpace E` directly via `MetricSpace.ofDistTopology`.
- **Empty / finite base edge case.** Urysohn writes Eq. (2) as an infinite sequence $\pi_1, \pi_2, \ldots$. When $E$ is empty, the family of pairs is empty and `exists_urysohn_metric` handles this separately; when $E$ is nonempty (even finite, where the set of pairs is finite), `Set.Countable.exists_eq_range` enumerates the nonempty countable set of pairs as a surjection $\mathbb{N} \to P$ (allowing repetitions), so the series (3) and all arguments of §3 go through without modification.
- **Separable metric space characterization.** In `homeomorph_separable_metric_iff`, "a metric space with a countable everywhere dense subset" is formalized literally as `∃ (M : Type u) (_ : MetricSpace M), SeparableSpace M ∧ Nonempty (E ≃ₜ M)` (Mathlib's `SeparableSpace` is defined as the existence of a countable dense set).
- **Historical *kompakt* vs. *bikompakt* in §4.** In 1924–1925 Alexandroff–Urysohn terminology, *kompakt* means countably compact (every infinite set has an accumulation point — Fréchet/Hausdorff compactness, equivalent in $T_1$ spaces to Mathlib's `CountablyCompactSpace` via `isCountablyCompact_iff_infinite_subset_has_accPt`), whereas *bikompakt* (Footnote 14) means modern compact (`CompactSpace`). We formalize **both** versions of the §4 Corollary: `korollar_countablyCompact` (using `Mathlib.Topology.Compactness.CountablyCompact` by Michał Świętek and Yongxi Lin, together with `LindelofSpace.compactSpace` and `compactSpace_iff_seqCompactSpace`) and `korollar_compact`.
- **Mathlib citations.** `hilfssatz` invokes Mathlib's `exists_continuous_zero_one_of_isClosed` (`Mathlib.Topology.UrysohnsLemma`, by Yury Kudryashov, which proves Urysohn's lemma by a midpoint recursion rather than dyadic open sets). The closing-problem theorems cite `NormalSpace.of_regularSpace_secondCountableTopology` (`Mathlib.Topology.Separation.Regular`) and deduce metrizability via `hauptsatz`.

## Remarks on terminology and the proof

- **Hausdorff's set notation.** The paper uses Hausdorff's 1914 conventions: $+$ for union, $\cdot$ for intersection, $-$ for set difference, $0$ for the empty set $\emptyset$, $\overline{M} = M + M'$ for closure, and $\subset$ for both set inclusion ($\subseteq$) and point membership ($\in$, as in $a \subset E$ and $x \subset U_a$).
- ***Gebiet* = open set.** Unlike modern German usage (where *Gebiet* means a connected open set / domain), Hausdorff (1914, p. 215) and Urysohn use *Gebiet* simply for "open set", as Footnote 7 explicitly reminds the reader.
- ***Sphäre* = open ball.** Footnote 12 defines *Sphäre* $S(a, \varepsilon)$ as the open ball $\{x \mid \varrho(a, x) < \varepsilon\}$.
- **Endpoint indexing of $G_t$ in the proof of the Lemma (p. 311).** Urysohn extends $\{G_{r_i}\}$ to $t \in [0, 1]$ by $G_t = \sum_{r_k < t} G_{r_k}$ and sets $G_t = 0$ for $t < 0$, $G_t = E$ for $t > 1$. Strictly speaking, for $t = 0$ the sum $\sum_{r_k < 0} G_{r_k}$ is empty (whereas the initial $G_0 \supset A$), and for $t = 1$ the sum $\sum_{r_k < 1} G_{r_k}$ is a subset of the initial $G_1 = E - B$; in either convention (keeping the initial $G_0, G_1$ or using the union formula for all $t \in [0, 1]$), the nesting condition $t_1 < t_2 \Rightarrow \overline{G}_{t_1} \subset G_{t_2}$ holds for all real $t_1 < t_2$, and $f(x) = 0$ on $G_0^{\text{orig}} \supset A$ while $f(x) = 1$ outside $G_1^{\text{orig}}$, i.e., on $B$.
- **Strict vs. weak inequality in continuity of $f$ (p. 311).** At the bottom of p. 311, from $x \in G_{\tau_a + \varepsilon} - \overline{G}_{\tau_a - \varepsilon}$ the paper concludes $\tau_a - \varepsilon < \tau_x < \tau_a + \varepsilon$. In fact, $x \notin \overline{G}_{\tau_a - \varepsilon}$ only guarantees $x \notin G_{\tau_a - \varepsilon}$, hence $\tau_a - \varepsilon \le \tau_x$ (equality is possible if $x \in G_t$ for all $t > \tau_a - \varepsilon$ while $x \notin \overline{G}_{\tau_a - \varepsilon}$). Using $\varepsilon / 2$ instead of $\varepsilon$ gives the strict inequality $|f(x) - f(a)| < \varepsilon$ immediately.

## Errata in the original

- **p. 309, Footnote `*`):** prints `red giert` (missing `i` in `redigiert`).
- **p. 310, §1:** prints `das Tietzesche⁶) III. Trennungsaxiom“)` without the opening quotation mark `„` before `III.`.
- **p. 312, Footnote 11:** prints `P Urysohn` without a period after `P`.
- **p. 313, §3:** Fact II is stated for a neighborhood $U_i$, while its proof immediately relabels it $U_k$ so that $U_i$ can denote the smaller neighborhood with $\overline{U}_i \subset U_k$.
- **p. 313, Footnote 13:** cites Urysohn's paper *Über die Metrisation der kompakten topologischen Räume* as `Math. Annalen 92, S. 294 f.`; that page number belongs to Alexandroff's companion paper on locally compact spaces, whereas Urysohn's paper is pp. 275–293 (as correctly cited in Footnote 3 on p. 309).
- **p. 314, §4:** prints `U_{k_{xy)}}` and `U_{j_{xy)}}` (missing opening parenthesis in the double subscript) on lines 12–13, `G_{x. F_2}` (period instead of comma) on lines 19 and 21, and `G_{2, F}` for `G_{2, F_2}` in the second term of the final display.

## To check

- **Second-reader review of the translation.** The German text was read directly from the 7 GDZ scan pages (`PPN235181684_0094`, pp. 309–315) and translated by AI; it has not yet been checked by a second human reader.
- **Existing English translations.** No standalone published English translation of *Zum Metrisationsproblem* was found, though excerpts and modern reworkings of the proof appear widely in topology textbooks; this was not searched exhaustively.
- **Cross-referenced citations.** Footnote references to Hausdorff (1914, pp. 211, 213, 215, 263, 273, 274), Tietze (*Math. Ann.* 88, pp. 290, 310), Alexandroff & Urysohn (*C. R. Paris* 177, p. 1274; *Math. Ann.* 92, p. 263), Urysohn (*Math. Ann.* 92, pp. 275–293; *Math. Ann.* 94, pp. 262–295), and Alexandroff (*Math. Ann.* 92, p. 294 ff.) are transcribed as printed (with the Footnote 13 page misprint flagged); their internal section/page citations were not individually verified against the cited volumes.
