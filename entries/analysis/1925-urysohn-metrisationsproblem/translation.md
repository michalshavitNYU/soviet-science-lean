<!-- AI-drafted translation from the German; section, equation, and footnote numbers follow the original. -->

*Translated from the German original in* Mathematische Annalen*, Band 94 (1925), pp. 309–315, read from the digitized page scans at the [Göttinger Digitalisierungszentrum (GDZ)](http://resolver.sub.uni-goettingen.de/purl?PPN235181684_0094) (also indexed at [EuDML](http://eudml.org/doc/159113)). Draft translation by Gemini (AI), not yet checked by a second reader. Apparent misprints in the original are kept as printed and flagged in [square-bracketed translator's notes]. Page breaks are indicated in brackets as `[p. 310]`.*

---

[p. 309]

# On the metrization problem\*).

By **Paul Urysohn $\dagger$.**

**1.** The *metrization problem*, i.e., the problem of establishing the conditions under which a topological space¹) is homeomorphic to a metric space²), has recently found both a general, though rather complicated, solution, as well as a completely satisfactory solution in several important special cases³). In this paper I wish to show how one can solve the metrization problem in a very simple way for all *spaces with the second axiom of countability*⁴): namely, here the [p. 310] *normality*⁵) of the space appears as a necessary and sufficient condition for metrizability. I recall that a topological space is called *normal* if the following property (Tietze's⁶) "third separation axiom" [*Translator's note: the opening quotation mark before `III.` is omitted in the original*]) holds in it: whenever $A$ and $B$ are two disjoint closed sets, they are separable by open sets (*Gebiete*)⁷), i.e., two disjoint open sets $G_A$ and $G_B$ can be found which contain these sets respectively: $G_A \supset A$, $G_B \supset B$.

**2.** We therefore wish to prove the following theorem:

**Main Theorem** (*Hauptsatz*). *Every normal topological space satisfying the second axiom of countability is metrizable (i.e., homeomorphic to a metric space).*

Since a metric space, as one easily sees, is always normal⁸), the condition of normality is not only a sufficient, but also a necessary condition for the metrizability of topological spaces with the second axiom of countability.

Since, finally, in metric spaces the second axiom of countability is equivalent to the requirement of the existence of a countable, everywhere dense subset, one can also formulate the theorem just stated as follows:

*In order that a topological space $E$ be homeomorphic to a metric space with a countable everywhere dense subset, it is necessary and sufficient that both hypotheses of normality and of the second axiom of countability be fulfilled in $E$*⁹).

In the proof we rely upon the following lemma, proved in the paper *"Über die Mächtigkeit der zusammenhängenden Mengen"*, Appendix III:

**Lemma** (*Hilfssatz*). Let $A$ and $B$ be two disjoint closed sets lying in the normal space $E$. One can then define on $E$ a continuous function $f(x)$ such that

$$f(x) = 0 \quad \text{on } A,$$
$$f(x) = 1 \quad \text{on } B,$$
$$0 \leqq f(x) \leqq 1 \quad \text{at all remaining points of } E.$$

[p. 311]

In order to make the reading of the present article independent of the paper just cited, we briefly reproduce here the proof of the Lemma.

Let $G_1 = E - B$ be the open set complementary to the set $B$; we have $A \subset G_1$; $A$ and $B$ are disjoint, hence separable by open sets $G_0 \supset A$, $G^* \supset B$. From $G_0 \cdot G^* = 0$ it follows immediately that $\overline{G}_0 \cdot G^* = 0$ (where $\overline{M}$ always denotes the closed hull $\overline{M} = M + M'$ of the set $M$), i.e., $A \subset G_0 \subset \overline{G}_0 \subset G_1$.

Suppose now that all open sets $G_{\frac{m}{2^n}}$ ($n \geqq 0$ a fixed integer, $0 \leqq m \leqq 2^n$) have already been defined in such a way that from $\frac{m_1}{2^n} < \frac{m_2}{2^n}$ the inclusion $\overline{G}_{\frac{m_1}{2^n}} \subset G_{\frac{m_2}{2^n}}$ follows (for the case $n = 0$ we have indeed succeeded in doing this). $\overline{G}_{\frac{m}{2^n}}$ and $E - G_{\frac{m+1}{2^n}}$ are disjoint closed sets. One can therefore separate them by open sets $G_{\frac{2m+1}{2^{n+1}}} \supset \overline{G}_{\frac{m}{2^n}}$ and $G^\dagger \supset E - G_{\frac{m+1}{2^n}}$, and since also $\overline{G}_{\frac{2m+1}{2^{n+1}}} \cdot G^\dagger = 0$, we have

$$\overline{G}_{\frac{m}{2^n}} \subset G_{\frac{2m+1}{2^{n+1}}} \subset \overline{G}_{\frac{2m+1}{2^{n+1}}} \subset G_{\frac{m+1}{2^n}}.$$

Proceeding in this way one obtains a system $G_{r_i}$ (where $r_i = \frac{m}{2^n}$, $0 \leqq r_i \leqq 1$, $n = 1, 2, \ldots$) of open sets corresponding to all dyadic fractions lying between $0$ and $1$ and constituted in such a way that

1. $A \subset G_0$,
2. from $r_i < r_j$ follows the inclusion $\overline{G}_{r_i} \subset G_{r_j}$.

One can extend this system $\{G_{r_i}\}$ to a system $\{G_t\}$, where $t$ assumes all values between $0$ and $1$, by setting

$$G_t = \sum_{r_k < t} G_{r_k}.$$

From $t_1 < t_2$ then follows $\overline{G}_{t_1} \subset G_{t_2}$ (since, if $t_1 < r_i < r_j < t_2$, then $G_{t_1} \subset G_{r_i}$, hence $\overline{G}_{t_1} \subset \overline{G}_{r_i} \subset G_{r_j} \subset G_{t_2}$). Finally we set $G_t = 0$ ($0$ is here the symbol for the empty set) for $t < 0$ and $G_t = E$ for $t > 1$; then the condition

$$\text{from } t_1 < t_2 \text{ follows } \overline{G}_{t_1} \subset G_{t_2}$$

is satisfied for arbitrary real $t_1$ and $t_2$. If now $x$ is any point of $E$, it follows from this condition that the indices $t$ of those open sets $G_t$ which do *not* contain the point $x$ form a half-line $-\infty < t \leqq \tau_x$, or $-\infty < t < \tau_x$; and we shall set $f(x) = \tau_x$.

For a point $x$ belonging to $G_0$ (hence in particular to $A$) we then have $f(x) = 0$; outside $G_1$ (i.e., on $B$) we have $f(x) = 1$; at the remaining points of the space $f(x)$ is nonnegative and $\leqq 1$. The function $f(x)$ is continuous. Indeed, let a point $a \subset E$ and an $\varepsilon > 0$ be given arbitrarily. Clearly $a \subset G_{\tau_a + \varepsilon} - \overline{G}_{\tau_a - \varepsilon}$; there therefore exists a neighborhood $U_a$ of $a$ which lies in this same open set $G_{\tau_a + \varepsilon} - \overline{G}_{\tau_a - \varepsilon}$; for all points $x \subset U_a$ we therefore have $\tau_a - \varepsilon < \tau_x < \tau_a + \varepsilon$, i.e., $|f(x) - f(a)| < \varepsilon$. [*Translator's note: strictly speaking, $x \notin \overline{G}_{\tau_a - \varepsilon}$ yields $\tau_a - \varepsilon \leqq \tau_x$, so replacing $\varepsilon$ by $\varepsilon/2$ yields the strict inequality $|f(x) - f(a)| < \varepsilon$; see `notes.md`.*] The Lemma is hereby proved.

[p. 312]

**3.** Let now

$$\{U_1, U_2, \ldots, U_n, \ldots\} \tag{1}$$

be a *countable* system of neighborhoods which defines the given space $E$ as a topological space¹⁰).

Let

$$\pi_1, \pi_2, \ldots, \pi_n, \ldots \tag{2}$$

be all pairs of neighborhoods, $\pi_n = (U_i, U_k)$, with the property $\overline{U}_i \subset U_k$. Finally, for any integer $n > 0$, let $f_n(x)$ be the continuous function corresponding to the pair $\pi_n = (U_i, U_k)$, existing according to the Lemma, defined at all points of the space $E$ with the properties:

$$f_n(x) = 0 \quad \text{on } \overline{U}_i,$$
$$f_n(x) = 1 \quad \text{on } E - U_k,$$
$$0 \leqq f_n(x) \leqq 1 \quad \text{at all points of } E.$$

We set, for any two points $x, y$ of the space $E$,

$$\varrho(x, y) = \sum_{n=1}^{\infty} \frac{1}{2^n} |f_n(x) - f_n(y)|. \tag{3}$$

Clearly

$$\varrho(x, x) = 0, \qquad \varrho(x, y) = \varrho(y, x), \qquad \varrho(x, y) + \varrho(y, z) \geqq \varrho(x, z).$$

We prove further that for two *distinct* points $x \neq y$ it is impossible that $\varrho(x, y) = 0$. Indeed, by Hausdorff's axiom (D)¹⁰ᵃ) there exist two neighborhoods $U_k$ and $U_j$ from (1) such that $U_k \supset x$, $U_j \supset y$, $U_k \cdot U_j = 0$. Now the two closed sets $x$ and $E - U_k$ are separable by open sets $G_1 \supset x$, $G_2 \supset E - U_k$, so that $G_1 \cdot G_2 = \overline{G}_1 \cdot G_2 = 0$ and consequently $x \subset G_1 \subset U_k$. Since $G_1$ is an open set, there exists a neighborhood $U_i$ of the point $x$ which is contained in $G_1$, and thus *a fortiori* $x \subset U_i \subset \overline{U}_i \subset \overline{G}_1 \subset U_k$.¹¹) The pair of neighborhoods $(U_i, U_k)$ is therefore a certain $\pi_n$ of the sequence (2). Since $x \subset \overline{U}_i$, we have $f_n(x) = 0$; since however $y \subset E - U_k$, we have $f_n(y) = 1$, hence $|f_n(x) - f_n(y)| = 1$ and $\varrho(x, y) \geqq \frac{1}{2^n}$.

By regarding the function $\varrho(x, y)$ defined by (3) as the distance between the two points $x$ and $y$, we therefore obtain a metric [p. 313] space $M$ whose set of points is the same as that of the topological space $E$; it thus remains for us only to prove that the limit formations (*Limesbildungen*) in the two spaces are also the same, i.e., that $E$ and $M$ are homeomorphic. For this we need only verify the following facts I and II:

**I.** For an arbitrary point $a \subset E$ and an arbitrary $\varepsilon > 0$ there exists a neighborhood $U_n$ of the point $a$ which is contained in the sphere¹²) $S(a, \varepsilon)$ defined on the basis of the distance definition just given.

**II.** For every neighborhood $U_i$ of the arbitrary point $a \subset E$ there exists a certain sphere $S(a, \varepsilon)$ contained in this neighborhood.

*Proof of I.* The function $\varphi(x) = \varrho(a, x)$ is continuous (in consequence of the uniform convergence of the series (3)); thus for every $\varepsilon$ there exists a neighborhood $U_n$ of the point $x = a$ such that

$$|\varphi(x) - \varphi(a)| = \varphi(x) = \varrho(a, x) < \varepsilon$$

for all $x \subset U_n$, i.e., $U_n \subset S(a, \varepsilon)$.

*Proof of II.* Let $U_k$ be an arbitrary neighborhood of the point $a$. Suppose there were no $\varepsilon$ with the property that $S(a, \varepsilon) \subset U_k$. Then for every $m$ there exists a point $x_m$ satisfying the conditions $\varrho(a, x_m) < \frac{1}{2^m}$, $x_m \subset E - U_k$. Now there exists¹¹) a neighborhood $U_i$ of the point $a$ such that $\overline{U}_i \subset U_k$. Let $\pi_N$ be the pair $(U_i, U_k)$; since, for arbitrary $m$, $x_m \subset E - U_k$ and $a \subset \overline{U}_i$, we have $f_N(a) = 0$, $f_N(x_m) = 1$, hence $\varrho(a, x_m) \geqq \frac{1}{2^N}$, which for $m \geqq N$ leads to a contradiction with the definition of the point $x_m$.

Our Main Theorem is hereby proved.

**4. Corollary.** *The second axiom of countability is a necessary and sufficient condition for a compact topological space to be homeomorphic to a metric space*¹³).

The necessity of the condition just stated is already contained in Hausdorff, p. 274, X and p. 273; in order to see that this condition is also sufficient, we now need only prove the normality of compact spaces with the second axiom of countability, which is done very simply, as follows.

Let $F_1$ and $F_2$ be two disjoint closed sets lying [p. 314] in a compact topological space $E$ satisfying the second axiom of countability. Let

$$\{U_1, U_2, \ldots, U_n, \ldots\} \tag{4}$$

be the countable system of neighborhoods of the space $E$. We pick some point $x$ from the set $F_1$, to be regarded as fixed at first; by Hausdorff's axiom (D), for every pair of points $(x, y)$, where $x$ is the already chosen point of the set $F_1$ and $y$ is an arbitrary point of the second set $F_2$, there is a pair of neighborhoods $U_{j_{(xy)}}, U_{k_{(xy)}}$ with the property $U_{j_{(xy)}} \supset x$, $U_{k_{(xy)}} \supset y$, $U_{j_{(xy)}} \cdot U_{k_{(xy)}} = 0$. As $y$ runs through all points of the set $F_2$ (while $x$ remains fixed), we obtain a certain subset of the set of neighborhoods (4), consisting of all $U_{k_{(xy)}}$, which covers the set $F_2$; by the Heine–Borel theorem (valid because of the compactness of the space $E$), one can therefore select from the $U_{k_{(xy)}}$ a finite set, say $\{U_{k_1}, U_{k_2}, \ldots, U_{k_\lambda}\}$, such that $G_{x, F_2} = U_{k_1} + U_{k_2} + \ldots + U_{k_\lambda}$ contains the set $F_2$. Let the $U_{j_{(xy)}}$ corresponding to the neighborhoods $U_{k_1}, U_{k_2}, \ldots, U_{k_\lambda}$ thus selected among the $U_{k_{(xy)}}$ [*Translator's note: the opening parenthesis in the subscripts $U_{k_{xy)}}$ and $U_{j_{xy)}}$ is omitted in print here*] be $U_{j_1}, U_{j_2}, \ldots, U_{j_\lambda}$. The intersection $U_{j_1} \cdot U_{j_2} \cdots U_{j_\lambda}$ is an open set $G_x$ containing the point $x$, so there exists a definite neighborhood $U_{i_x}$ (from the system (4), e.g. the one with the smallest possible index) of the point $x$ which is contained in $G_x$. We have the relation

$$\begin{aligned}
U_{i_x} \cdot G_{x, F_2} &\subset G_x \cdot G_{x, F_2} = U_{j_1} \cdot U_{j_2} \cdots U_{j_\lambda} \cdot (U_{k_1} + U_{k_2} + \ldots + U_{k_\lambda}) \\
&\subset U_{j_1} \cdot U_{k_1} + U_{j_2} \cdot U_{k_2} + \ldots + U_{j_\lambda} \cdot U_{k_\lambda} = 0.
\end{aligned}$$

We now determine for every point $x \subset F_1$ the neighborhood $U_{i_x}$ and the open set $G_{x, F_2}$ [*Translator's note: printed $G_{x. F_2}$ here and in the next sentence*] just defined. An application of Borel's theorem again allows us to select finitely many $U_{i_x}$, say $U_{i_1}, U_{i_2}, \ldots, U_{i_\mu}$, such that $G_1 = U_{i_1} + U_{i_2} + \ldots + U_{i_\mu} \supset F_1$. Let the open sets $G_{x, F_2}$ corresponding to these neighborhoods $U_{i_1}, U_{i_2}, \ldots, U_{i_\mu}$ selected among the $U_{i_x}$ be $G_{1, F_2}, G_{2, F_2}, \ldots, G_{\mu, F_2}$. The intersection $G_{1, F_2} \cdot G_{2, F_2} \cdot \ldots \cdot G_{\mu, F_2}$ is again an open set $G_2$ containing the set $F_2$. Since

$$\begin{aligned}
G_1 \cdot G_2 &= (U_{i_1} + U_{i_2} + \ldots + U_{i_\mu}) \cdot G_{1, F_2} \cdot G_{2, F_2} \cdot \ldots \cdot G_{\mu, F_2} \\
&\subset U_{i_1} \cdot G_{1, F_2} + U_{i_2} \cdot G_{2, F} + \ldots + U_{i_\mu} \cdot G_{\mu, F_2} = 0,
\end{aligned}$$

[*Translator's note: the second term prints $G_{2, F}$ for $G_{2, F_2}$.*] the normality of $E$, and consequently the metrization theorem for compact spaces, is proved¹⁴).

[p. 315]

In conclusion, let attention be drawn to the following problem. In footnote ¹¹) it has already been remarked that every normal space is also regular. The converse of the latter assertion, on the other hand, is false. Now the question arises whether this converse does not after all remain true if one restricts oneself solely to topological spaces with the second axiom of countability, i.e., *whether regularity alone does not already suffice for the metrizability of spaces satisfying the second axiom of countability.*

(Received on 28 September 1924.)

---

### Footnotes

\*) The content of this article was presented by Paul Urysohn in April 1924 to the Moscow Mathematical Society and on 8 July 1924 to the Göttingen Mathematical Society. Of the present text only the first paragraph was drafted by him himself [*Translator's note: printed `red giert` for `redigiert`*]; the remainder was written after his death by the undersigned, to whom, on the basis of oral communications, both the entire plan of the paper and all details of the proof were precisely known. — *Paul Alexandroff.*

¹) Hausdorff, *Grundzüge der Mengenlehre*, Leipzig 1914 (cited simply as "Hausdorff" in what follows), p. 213.

²) Hausdorff, p. 211.

³) See P. Alexandroff et P. Urysohn, *Une condition nécessaire et suffisante …*, Comptes Rendus Paris 177, p. 1274; P. Urysohn, *Über die Metrisation der kompakten topologischen Räume*, Math. Annalen 92, pp. 275–293; P. Alexandroff, *Über die Metrisation der im Kleinen kompakten topologischen Räume*, ibid., p. 294 ff. Further bibliographic references will also be found in these papers. Compare also the paper P. Urysohn, *Über die Mächtigkeit der zusammenhängenden Mengen*, Math. Annalen 94, pp. 262–295, especially footnote ⁷) and § 28.

⁴) Hausdorff, p. 263; cf. moreover *"Über die Mächtigkeit der zusammenhängenden Mengen"*, footnote ⁸). One can (as one easily sees) also formulate the second axiom of countability as follows: *There exists in the space a countable system of open sets* (*Gebiete*) ⁷) *such that every open set is the union of certain open sets of this system.*

⁵) P. Alexandroff and P. Urysohn, *Zur Theorie der topologischen Räume*, Math. Annalen 92, p. 263, § 4.

⁶) Tietze, *Beiträge zur allgemeinen Topologie I*, Math. Annalen 88, p. 290.

⁷) *Gebiet* = open set (*offene Menge*). Cf. Hausdorff, p. 215.

⁸) See Tietze, loc. cit. ⁶), p. 310. Cf. also P. Urysohn, loc. cit. ⁴), § 3.

⁹) On the other hand (as can be shown by examples), the existence of a countable everywhere dense subset in a normal space is by no means sufficient for the metrizability of this space; cf. on this P. Alexandroff, loc. cit. ³), § 3.

¹⁰) Cf. on this P. Urysohn, loc. cit. ⁴), footnote ⁸).

¹⁰ᵃ) Hausdorff, p. 213.

¹¹) We have thus proved that *in a normal space every neighborhood $U_x$ of an arbitrary point $x$ contains the closed hull $\overline{V}_x$ of a certain neighborhood $V_x$ of the same point $x$, i.e., that a normal space is always regular.* Cf. P. Alexandroff u. P. Urysohn [*Translator's note: printed `P Urysohn` without period*], *Zur Theorie der topologischen Räume*, loc. cit. ⁵), as well as P. Urysohn, loc. cit. ⁴), §§ 2, 3.

¹²) The sphere $S(a, \varepsilon)$ in a metric space is by definition the set of all points whose distance from the "center" $a$ is less than $\varepsilon$ ("the radius").

¹³) The first proof of this theorem forms the content of the paper P. Urysohn, *Über die Metrisation der kompakten topologischen Räume*, Math. Annalen 92, p. 294 f. [*Translator's note: misprint for pp. 275–293; p. 294 ff. is Alexandroff's paper on locally compact spaces, correctly cited in footnote 3.*]

¹⁴) The proof presented here of the normality of compact spaces satisfying the second axiom of countability evidently contains the proof of the normality of a much broader class of spaces, namely the so-called *bicompact* spaces. Cf. on this P. Alexandroff and P. Urysohn, *Zur Theorie der topologischen Räume* ⁵), where reference is also made to other works of the same authors.
