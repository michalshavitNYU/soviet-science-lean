<!-- AI-drafted partial translation from the German; section, theorem, equation, and footnote numbers follow the original. -->

*Partial translation from the German original in* Mathematische Annalen *94 (1925), 262–295
(posthumous; prepared for publication by P. Alexandroff), read from the page images of the
[Göttinger Digitalisierungszentrum (GDZ)](http://resolver.sub.uni-goettingen.de/purl?PPN235181684_0094)
scan (also indexed at [EuDML](http://eudml.org/doc/159111)). Draft translation by Gemini (AI),
not yet checked by a second reader. Translated sections: Title and Table of Contents (p. 262),
Introduction (§ 1, pp. 262–264), Chapter I (§§ 2–8, pp. 264–270), Chapter II (§§ 9–11,
pp. 271–273), and Appendix III (§§ 24–28, pp. 290–295). Chapter III (§§ 12–17), Appendix I
(§§ 18–21), and Appendix II (§§ 22–23) are not yet translated and are summarized in brackets.
Apparent misprints are kept as printed and flagged in [square-bracketed translator's notes].*

[p. 262]

# On the Cardinality of Connected Sets

**By**
**Paul Urysohn $\dagger$.**

**Dedicated to my friend Paul Alexandroff.**

---

### Table of Contents [*Inhaltsübersicht*]

| | Page [Translator's note: offprint pagination; add 261 for journal pages 262–295] |
|---|---|
| Introduction. § 1 | 1 |
| Chapter I. Auxiliary concepts. Separation. §§ 2–8 | 3 |
| Chapter II. Cardinality theorems for connected sets. §§ 9–11 | 10 |
| Chapter III. A connected countable topological space. §§ 12–17 | 13 |
| Appendix I. Separation requirements, transitive properties, and countability axioms. §§ 18–21 | 22 |
| Appendix II. A countable space in which the first countability axiom is not satisfied. §§ 22–23 | 27 |
| Appendix III. On a problem of Mr. M. Fréchet. §§ 24–28 | 29 |

---

### Introduction

**1. Statement of the problem.** A set situated in a topological space (¹) is called *connected* (²),
according to Hausdorff's definition, if it cannot be split into two nonempty separated subsets.
Here we call two sets $A$ and $B$ *separated* [*abgesondert*] if they are disjoint from each other
and if, moreover, neither of them contains an accumulation point of the other, i.e., if

$$A\overline{B} + B\overline{A} = 0 \tag{1}$$

holds (³). For brevity we shall denote the set $A\overline{B} + B\overline{A}$ by $H(A, B)$.

[p. 263]

A set consisting of a single point is evidently connected. However, we shall disregard this case
and in the following consider only such connected sets as contain more than one point. Then the
following theorem (proved by Mr. Hausdorff (⁴)) holds:

**Theorem.** *A connected set situated in a metric space (⁵) has at least the cardinality of the
continuum (⁶).*

Proceeding from the conviction that every topological result can be proved on a purely topological
basis—i.e., with topological hypotheses (replacement of the metric space by a suitably chosen
topological space!) and purely topological tools (⁷)—I have sought to determine as comprehensive
a class of *topological* spaces as possible

[p. 264]

in which the aforementioned theorem still holds; in particular, it was necessary to decide whether
this is not the case for *all* topological spaces, or at least for all topological spaces
satisfying the second countability axiom (⁸) (⁹).

I intend to communicate here the—perhaps rather unexpected (¹⁰)—results which I have obtained
along this path (¹¹).

---

### Chapter I. Auxiliary Concepts. Separation (¹²).

**2. Regularity.** A topological space is called *regular* at the point $a$ if condition **$R$**
(or the condition **$R'$** equivalent to it) is satisfied:

**$R$.** *In every neighborhood $U_a$ of the point $a$ one can find a neighborhood $V_a$
satisfying the condition*

$$\overline{V}_a \subset U_a. \tag{2}$$

**$R'$.** *In every neighborhood $U_a$ one can find a neighborhood $V_a$ such that every point $x$
situated outside $U_a$ possesses at least one neighborhood $U_x$ disjoint from $V_a$.*

A topological space that is regular at every point is called simply *regular* (¹³).

[p. 265]

Let $F$ be a closed set in a regular space and $x$ a point situated outside $F$. Then one can find
two disjoint open sets [*Gebiete*] (¹⁴) [Translator's note: Urysohn uses Hausdorff's term
*Gebiet* for an arbitrary open set, not necessarily connected] $G_F$ and $G_x$ containing $F$
and $x$ respectively: $G_F \supset F$, $G_x \supset x$. Conversely, if this is the case for
arbitrary $F$ and $x$ ($F$ disjoint from $x$), then the space is regular (¹⁵).

**3. Separation.** The latter result invites the following definition:

We shall say that the sets $A$ and $B$ are *separable by open sets* [*durch Gebiete trennbar*] if
there exist two disjoint open sets $G_A \supset A$ and $G_B \supset B$. Of course this can only
be the case if $A \cdot B = 0$.

This definition gives rise to the introduction of the following categories of spaces (¹⁶):

$\alpha$) Spaces in which any pair of points is separable by open sets. This property belongs to
all topological spaces; namely, it distinguishes topological spaces within the more general
category of Fréchet $(H)$-classes (¹⁷).

$\beta$) Spaces in which every closed set is separable by open sets from every point (not
contained in this set): these are the regular spaces.

$\gamma$) Spaces in which any two disjoint closed sets are separable by open sets. We shall call
them *normal spaces*.

$\delta$) Spaces in which any two separated sets are separable by open sets. These spaces we shall
call *completely normal* [*vollständig normal*].

Every space belonging to one of these categories also belongs to the preceding ones, but not
conversely, as can be shown by examples (¹⁶). Metric spaces are completely normal (¹⁸), and thus
belong to all four categories.

**4. Theorem.** *In a regular space $E$, two separated sets $A$ and $B$ are always separable by
open sets whenever they are both at most countable (¹⁹).*

[p. 266]

*Proof.* Let

$$A = \{a_1, a_2, \ldots, a_n, \ldots\}, \qquad B = \{b_1, \ldots, b_2, \ldots, b_n, \ldots\};$$

[Translator's note: printed with an extraneous ellipsis between $b_1$ and $b_2$.] in order not to
exclude the case of finite sets, we do not assume that $a_n \neq a_m$ and $b_n \neq b_m$ for
$n \neq m$. Because $H(A, B) = 0$, every $a_n$ is disjoint from $\overline{B}$ and every $b_n$ is
disjoint from $\overline{A}$.

Now let $U_{a_1}$ and $U_{b_1}$ be two disjoint neighborhoods. Since $E - \overline{B}$, and hence
also $U_{a_1}(E - \overline{B}) = U_{a_1} - \overline{B}$, is an open set containing the point
$a_1$, there exists a neighborhood $V_{a_1} \subset U_{a_1} - \overline{B}$; consequently, by
regularity, there is also a neighborhood $W_{a_1}$ that is contained in $U_{a_1} - \overline{B}$
together with its boundary:

$$\overline{W}_{a_1} \subset V_{a_1} \subset U_{a_1} - \overline{B}.$$

In the same way we can infer the existence of a neighborhood $W_{b_1}$ satisfying the condition

$$\overline{W}_{b_1} \subset U_{b_1} - \overline{A}.$$

In consequence of $U_{a_1} \cdot U_{b_1} = 0$, the following set equations are thus satisfied:

$$\left\{\begin{aligned}
\overline{W}_{a_1} \cdot \overline{B} = 0, &\qquad \overline{W}_{b_1} \cdot \overline{A} = 0, \\
\overline{W}_{a_1} &\cdot \overline{W}_{b_1} = 0.
\end{aligned}\right. \tag{$3_1$}$$

We proceed further by induction. We assume that neighborhoods $W_{a_1}, W_{a_2}, \ldots, W_{a_n}$
and $W_{b_1}, W_{b_2}, \ldots, W_{b_n}$ have been found which satisfy the conditions

$$\left\{\begin{aligned}
\overline{W}_{a_i} \cdot \overline{B} = 0, &\qquad \overline{W}_{b_k} \cdot \overline{A} = 0 \\
\overline{W}_{a_i} &\cdot \overline{W}_{b_k} = 0
\end{aligned}\right\} \qquad (i, k = 1, 2, \ldots, n). \tag{$3_n$}$$

We shall show that then $W_{a_{n+1}}$ and $W_{b_{n+1}}$ can also be found in the same way.
Indeed, let $U_{a_{n+1}}$ and $U_{b_{n+1}}$ be two disjoint neighborhoods. Since
$a_{n+1} \subset A \subset \overline{A}$, it follows from ($3_n$) that $a_{n+1}$ is disjoint from
the closed set (¹⁹ᵃ)

$$Q_n = \overline{B} + \sum_{k=1}^{n} \overline{W}_{b_k} \tag{$4'$}$$

and therefore belongs to the open set $E - Q_n$. Likewise, $b_{n+1}$ is disjoint from the set

$$P_n = \overline{A} + \sum_{i=1}^{n} \overline{W}_{a_i}. \tag{4}$$

[Translator's note: the original numbers equation ($4'$) before equation (4).]

[p. 267]

From $a_{n+1} \subset U_{a_{n+1}} \cdot (E - Q_n) = U_{a_{n+1}} - Q_n$, where the latter set is an
open set, we infer, as before, the existence of a $W_{a_{n+1}}$ for which

$$\overline{W}_{a_{n+1}} \subset U_{a_{n+1}} - Q_n.$$

Similarly we obtain

$$\overline{W}_{b_{n+1}} \subset U_{b_{n+1}} - P_n.$$

In the equations that follow from these,

$$\overline{W}_{a_{n+1}} \cdot Q_n = 0, \qquad \overline{W}_{b_{n+1}} \cdot P_n = 0,$$
$$\overline{W}_{a_{n+1}} \cdot \overline{W}_{b_{n+1}} = 0$$

[Translator's note: the `= 0` after $\overline{W}_{b_{n+1}} \cdot P_n$ is omitted in print, with
a comma printed instead], there are contained, as becomes evident from (4) and ($4'$), those
equations which supplement ($3_n$) to the analogous equations ($3_{n+1}$).

Thus the existence of neighborhoods $W_{a_i}$ and $W_{b_k}$ is assured such that

$$\overline{W}_{a_i} \cdot \overline{W}_{b_k} = 0 \qquad (i, k = 1, 2, \ldots, n, \ldots). \tag{$3_\omega$}$$

We now set

$$G_A = \sum_{i=1}^{\infty} W_{a_i}, \qquad G_B = \sum_{k=1}^{\infty} W_{b_k}.$$

$G_A$ and $G_B$ are evidently open sets which, because of ($3_\omega$), are disjoint from each
other. Now, however,

$$A = \sum_{i=1}^{\infty} a_i \subset \sum_{i=1}^{\infty} W_{a_i} = G_A \quad \text{and} \quad B \subset G_B,$$

i.e., $A$ and $B$ are separable by open sets, Q.E.D.

**Corollary.** *Every countable (i.e., consisting of countably many points) regular space is
completely normal.*

For countable spaces, therefore, the categories $\beta$, $\gamma$, and $\delta$ coincide. There
exist, moreover, as we shall soon see, irregular countable spaces.

**5. Separation by closed open-set closures** [*Trennung durch abgeschlossene Gebiete*]. We shall
say that the sets $A$ and $B$ are *separable by closed neighborhoods* [*durch abgeschlossene
Gebiete trennbar*] if two open sets $G_A \supset A$ and $G_B \supset B$ can be found such that

$$\overline{G}_A \cdot \overline{G}_B = 0. \tag{5}$$

This definition enables us to introduce four new categories $\overline{\alpha}$,
$\overline{\beta}$, $\overline{\gamma}$, $\overline{\delta}$ of spaces, which arise from
$\alpha$, $\beta$, $\gamma$, $\delta$ by replacing "open sets" [*Gebiete*] in the corresponding
requirements by "closed neighborhoods" [*abgeschlossene Gebiete*, i.e., closures of open sets].
Now it is easy to show (¹⁵) that the requirement $\overline{\beta}$ is equivalent to $\beta$ and
$\overline{\gamma}$ is equivalent to $\gamma$. As for the requirement $\overline{\delta}$,
however, it is far too restrictive: it excludes, for example, all

[p. 268]

those spaces in which even a single convergent sequence exists.

Only in $\overline{\alpha}$ have we obtained an important new category, which fits between
$\alpha$ and $\beta$ (for the requirement $\overline{\alpha}$ follows from
$\overline{\beta} = \beta$), but coincides with neither of them, as is evident from the examples
given in the next section (²⁰).

If we call two points that cannot be separated by closed neighborhoods *inseparable points*
[*untrennbare Punkte*], then we can designate the spaces satisfying requirement $\overline{\alpha}$
as *spaces without inseparable points*.

It should further be remarked that an inseparable pair of points $a, b$ can also be characterized
by the fact that any pair of neighborhoods $U_a, U_b$ satisfies the inequality

$$\overline{U}_a \cdot \overline{U}_b \neq 0 \tag{5*}$$

(¹⁵).

**6. A countable space $E$ with an inseparable pair of points.** Let

$$E = a + b + \{a_{ik}\} + \{b_{ik}\} + c_i \qquad (i, k = 1, 2, \ldots, n, \ldots);$$

[Translator's note: printed $c_i$ without braces, meaning $\{c_i\}$.] we shall refer to the points
of $E$, according to their number of indices, as points of order 0, 1, and 2.

We define the neighborhoods as follows:

$$V_{a_{ik}} = a_{ik}, \qquad V_{b_{ik}} = b_{ik}$$

(i.e., the points of order 2 are isolated);

$$\left.\begin{aligned}
V_{c_i}^{(n)} &= c_i + \sum_{k=n}^{\infty} (a_{ik} + b_{ik}); \\
V_a^{(n)} &= a + \sum_{k=1}^{\infty} \sum_{i=n}^{\infty} a_{ik}, \\
V_b^{(n)} &= b + \sum_{k=1}^{\infty} \sum_{i=n}^{\infty} b_{ik}.
\end{aligned}\right\} \qquad (n = 1, 2, \ldots). \text{ (¹⁹ᵃ)}$$

Hausdorff's neighborhood axioms (²¹) are satisfied:

Axiom **A** is evident;

Axiom **B** follows from the relation (valid for every point $x$)

$$V_x^{(n)} \cdot V_x^{(n+h)} = V_x^{(n+h)}.$$

Axiom **C** follows from the fact that only the points of order 2—which coincide with their
neighborhoods—can be contained in a neighborhood of another point.

[p. 269]

Axiom **D** is evidently satisfied for two points of the same order (arbitrary neighborhoods of
these points are disjoint); that this is also the case for all other pairs of points is seen from
the equations:

1. (a point of order 2 and a point of order 1):
$$V_{a_{pq}} \cdot V_{c_i}^{(q+1)} = 0, \qquad V_{b_{pq}} \cdot V_{c_i}^{(q+1)} = 0;$$
2. (order 2 and order 0):
$$V_{a_{pq}} \cdot V_a^{(p+1)} = 0, \qquad V_{b_{pq}} \cdot V_b^{(p+1)} = 0,$$
$$V_{a_{pq}} \cdot V_b^{(1)} = 0, \qquad V_{b_{pq}} \cdot V_a^{(1)} = 0;$$
3. (order 1 and order 0):
$$V_{c_p}^{(1)} \cdot V_a^{(p+1)} = 0, \qquad V_{c_p}^{(1)} \cdot V_b^{(p+1)} = 0.$$

*In the space $E$ thus defined, the pair of points of order 0 is inseparable.* Indeed, for
arbitrary $n$ and $m$ (cf. the concluding remark of the preceding section),

$$\overline{V}_a^{(n)} \cdot \overline{V}_b^{(m)} \supset \overline{V}_a^{(n+m)} \cdot \overline{V}_b^{n+m} \supset \overline{\left(\sum_{k=1}^{\infty} \sum_{i=n+m}^{\infty} a_{ik}\right)} \cdot \overline{\left(\sum_{k=1}^{\infty} \sum_{i=n+m}^{\infty} b_{ik}\right)}$$
$$\supset \overline{\left(\sum_{k=1}^{\infty} a_{(n+m)k}\right)} \cdot \overline{\left(\sum_{k=1}^{\infty} b_{(n+m)k}\right)} \supset c_{n+m}.$$

[Translator's note: the superscript $n+m$ on $\overline{V}_b^{n+m}$ is printed without
parentheses.]

If we exclude from $E$ the point $b$ and all $b_{ik}$, we obtain a simple example of an irregular
space without inseparable points.

**7. Generalization of the concept of connectedness.** We shall say that the set $C$ is
*connected between $a$ and $b$* ($a$ and $b$ being points of $C$) if $C$ cannot be split into two
separated subsets $A$ and $B$ containing $a$ and $b$ respectively: $A \supset a$, $B \supset b$.

A set is evidently simply connected (²²) if and only if it is connected between every two points
(belonging to it); moreover, it suffices to assume that the set is connected between one fixed
point and an arbitrarily varying point. From the mere existence of *one* pair of points between
which $C$ is connected, however, it does not at all follow (even for planar sets) that $C$
contains connected subsets, let alone is itself connected (²³).

**Theorem.** *If $a, b$ are inseparable points of a space $E$, then $E$ is connected between $a$
and $b$.*

[p. 270]

Otherwise one could namely write $E = A + B$, where

$$A \supset a, \qquad B \supset b, \qquad H(A, B) = 0.$$

From this, however, it would follow that $A$ and $B$ are simultaneously closed sets and open sets,
and hence that $a$ and $b$ are separable by closed neighborhoods.

**Corollary.** *A space in which a fixed point $a$ is inseparable from every other point is
connected. All the more does this assertion hold for a space in which every pair of points is
inseparable.*

**8. Dimension 0.** A further generalization of the concept of connectedness can be supplied by
considering the *dimension* of sets (²⁴).

A (nonempty) set $C$ is called *of dimension 0* (in symbols $\dim C = 0$) if for every point $x$
of $C$ and every neighborhood $U_x$ of $x$ a splitting

$$C = A + B$$

can be found which satisfies the conditions

$$\left\{\begin{aligned}
H(A, B) &= 0, \\
x \subset A &\subset U_x.
\end{aligned}\right. \tag{6}$$

(NB. It is not assumed that $B \neq 0$.)

If neither $C = 0$ nor $\dim C = 0$, we write

$$\dim C > 0$$

and say that $C$ is *of positive dimension*.

Sets of positive dimension provide us with an even wider (and—if one considers only topologically
invariant concepts—definitive) generalization of the concept of connectedness (²²): for it is
clear that every set connected between two points is of positive dimension, whereas Mr. Sierpiński
has shown (²⁵) that the converse of this theorem is not true—there even exist *planar* sets of
positive dimension that are not connected between any pair of points.

---

[p. 271]

### Chapter II. Cardinality Theorems for Connected Sets.

**9. Formulation of the theorems.** I shall prove in this chapter two theorems on the cardinality
of sets of positive dimension, which are therefore immediately applicable in particular to
connected sets or sets connected between a pair of points (²²). By these theorems, the problem
posed in the Introduction is completely solved in the *positive* sense for normal spaces, and to a
certain degree for regular spaces. For irregular spaces we shall obtain a *negative* solution in
the following chapter.

The two theorems read as follows:

**Theorem I.** *In a normal space, every set of positive dimension has at least the cardinality of
the continuum.*

**Theorem II.** *In a regular space, every set of positive dimension is uncountable.*

The second theorem was formulated (for connected sets) by Mr. P. Alexandroff and proved by means
of a method closely linked to the method set forth in § 4. However, it is simpler to use not the
method, but the results of § 4, in order to deduce Theorem II from Theorem I with their help.

The latter proceeds as follows: If Theorem II were false, there would exist a *countable* set $C$
of positive dimension situated in a regular space $E$ (²⁶). If we now disregard the points of the
complementary set $E - C$, i.e., consider $C$ as a *relative space* [subspace] (²⁷), then $C$ is
likewise a *regular* space (²⁸).

The Corollary of § 4 therefore tells us that $C$ is a *normal* countable space, i.e., that the
truth of the assumption $\dim C > 0$ would entail the falsity of Theorem I.

This shows that *Theorem II follows from Theorem I*; and it only remains for us to prove the
latter theorem.

**10. Proof of Theorem I.** Let $E$ be a normal space. We first prove the following lemmas (²⁹):

[p. 272]

**Lemma 1.** *Let $F \subset G_1$. Then there exists a $G_0$ satisfying the condition*

$$F \subset G_0 \subset \overline{G}_0 \subset G_1.$$

*Proof.* The closed sets $F$ and $E - G_1$ are disjoint; thus they can be separated by open sets
$G_0$ and $G^*$:

$$F \subset G_0, \qquad E - G_1 \subset G^*,$$
$$G_0 \cdot G^* = 0.$$

Since $G_0$ and $G^*$ are open sets, it follows from this that

$$\overline{G}_0 \cdot G^* = 0,$$

and hence

$$\overline{G}_0 \cdot (E - G_1) = 0, \qquad \overline{G}_0 \subset G_1,$$

Q.E.D.

**Lemma 2.** *If $\overline{G}_0 \subset G_1$, then there exists a $G_{1/2}$ satisfying the
condition*

$$\overline{G}_0 \subset G_{1/2} \subset \overline{G}_{1/2} \subset G_1.$$

*Proof.* It suffices to replace $F$ by $\overline{G}_0$ and $G_0$ by $G_{1/2}$ in the preceding
lemma.

**Lemma 3.** *Let $F \subset G_1$. One can then find a system $\{G_{r_i}\}$ of open sets
corresponding to all dyadic fractions situated between $0$ and $1$,*

$$r_i = \frac{m}{2^n}, \qquad 0 \leqq r_i \leqq 1,$$

*and having the property that*

1. $F \subset G_0$,
2. *from $r_i < r_j$ follows the inclusion $\overline{G}_{r_i} \subset G_{r_j}$.*

*Proof.* The open set $G_0$ is supplied by Lemma 1; it then suffices to apply Lemma 2 successively
in order to pass in general from $G_{\frac{m}{2^n}}$ and $G_{\frac{m+1}{2^n}}$ to the open set
$G_{\frac{2m+1}{2^{n+1}}}$.

**Lemma 4.** *Under the same hypotheses one can also find a system $\{G_t\}$ of open sets with
analogous properties in which, however, $t$ takes all real values between $0$ and $1$
($0 \leqq t \leqq 1$).*

*Proof.* We define the $G_{r_i}$ as before; when $t$ is not a dyadic fraction, however, we set

$$G_t = \sum_{r_k < t} G_{r_k}.$$

[p. 273]

Because of $G_{r_i} \subset \overline{G}_{r_i} \subset G_{r_j}$ (for $i < j$) [Translator's note:
printed "für $i < j$", meaning "for $r_i < r_j$"], we can thus set for *every* $t$

$$G_t = \sum_{r_k \leqq t} G_{r_k}.$$

From this it already follows that from $t_1 < t_2$ the inclusion $G_{t_1} \subset G_{t_2}$ can be
inferred; in order to show, however, that $\overline{G}_{t_1} \subset G_{t_2}$ also holds, we
insert two dyadic fractions $r_i$ and $r_j$ between $t_1$ and $t_2$ ($t_1 < r_i < r_j < t_2$) and
[Translator's note: printed "uud" for "und"] take into account the inclusion
$\overline{G}_{r_i} \subset G_{r_j}$; then we obtain $G_{t_1} \subset G_{r_i}$, hence
$\overline{G}_{t_1} \subset \overline{G}_{r_i} \subset G_{r_j} \subset G_{t_2}$, Q.E.D.

**Addendum** [*Zusatz*]. *Let*

$$\Phi_t = \overline{G}_t - G_t$$

*be the boundary of $G_t$. Then for $t_1 \neq t_2$, $\Phi_{t_1}$ and $\Phi_{t_2}$ are disjoint.*

Indeed, [for $t_1 < t_2$] $\Phi_{t_1} \subset \overline{G}_{t_1} \subset G_{t_2}$, while
$\Phi_{t_2}$ is disjoint from $G_{t_2}$.

**11.** Now let $C$ be any set situated in $E$ whose cardinality is $< 2^{\aleph_0}$. Let $x$,
furthermore, be any point of $C$, and $U_x$ an arbitrary neighborhood of this point.

We set $F = x$, $G_1 = U_x$ and define the $G_t$ and $\Phi_t$ according to Lemma 4 and its
Addendum. Since the $2^{\aleph_0}$ sets $\Phi_t$ (we consider here only those for which
$0 \leqq t \leqq 1$) are pairwise disjoint, $C$ certainly cannot have points in common with every
$\Phi_t$. Let therefore

$$C \cdot \Phi_{t_0} = 0 \qquad (t_0 < 1); \tag{7}$$

we then set

$$A = C \cdot G_{t_0}, \qquad B = C - A.$$

By (7), $B$ is disjoint from $G_{t_0} + \Phi_{t_0} = \overline{G}_{t_0}$, hence contained in the
open set $E - \overline{G}_{t_0}$; i.e., $A$ and $B$ are contained in the disjoint open sets
$G_{t_0}$ and $E - \overline{G}_{t_0}$ respectively. From this it follows that

$$H(A, B) = 0.$$

On the other hand,

$$C = A + B,$$

and from Lemma 4 it follows that

$$A \subset G_{t_0} \subset \overline{G}_{t_0} \subset G_1 \subset U_x,$$

and that

$$G_{t_0} \supset G_0 \supset F = x,$$

hence (because $C \supset x$)

$$A \supset x.$$

Now, however, $x$ and $U_x$ were chosen *arbitrarily*; we therefore see (§ 8) that

$$\dim C = 0.$$

It is thus shown that in the normal space $E$ every set of positive dimension has at least the
cardinality $2^{\aleph_0}$, Q.E.D.

---

*[Sections omitted in this partial translation:*

- ***Chapter III. A connected countable topological space (§§ 12–17, pp. 274–283):** Constructs a
  countable Hausdorff space $R$ satisfying the second countability axiom in which every pair of
  points is inseparable (hence $R$ is connected by § 7, Corollary), by inductively gluing
  countably many copies $E^\lambda$ of the space $E$ of § 6.*
- ***Appendix I. Separation requirements, transitive properties, and countability axioms
  (§§ 18–21, pp. 283–288):** Investigates heredity ("transitivity") of the separation axioms
  $\alpha, \overline{\alpha}, \beta, \gamma, \delta$; proves that all subspaces of a normal space
  $E$ are normal if and only if $E$ is completely normal (§ 18), and that every normal space
  satisfying the second countability axiom (more generally, every normal space in which every open
  set is an $F_\sigma$) is completely normal (§§ 19–21).*
- ***Appendix II. A countable space in which the first countability axiom is not satisfied
  (§§ 22–23, pp. 288–290):** [Translator's note: the printed heading on p. 288 erroneously reads
  "das II. Abzählbarkeitsaxiom" instead of "das I. Abzählbarkeitsaxiom", contrary to the Table of
  Contents, Footnote 30, and the proof in § 23.] Constructs a countable Hausdorff space on
  $\mathbb{N} \cup \{0\}$ using rapidly growing sequences ($a_n / n \to \infty$) in which $0$ is
  an accumulation point with no sequence converging to it, hence the first countability axiom
  fails.]*

---

[p. 290]

### Appendix III. On a Problem of Mr. M. Fréchet.

**24.** Mr. M. Fréchet has posed the problem (⁴⁶) of seeking out the most general categories of
spaces in which *non-constant continuous functions* exist (⁴⁷).

The preceding considerations (Chapters II and III) allow us to settle this problem almost
completely. Namely, we shall see that such functions exist in all normal spaces, but that this is
not the case in all topological spaces, indeed not even in all spaces satisfying the second
countability axiom. I have only not succeeded in deciding whether there also exist *regular*
spaces in which all continuous functions are constant.

**25.** As already stated, we can conclude from the considerations of Chapter II that *in every
normal space there exist non-constant continuous functions* (⁴⁸). Even more! In fact, the
following theorem holds:

**Theorem.** *Let $A$ and $B$ be two disjoint closed sets situated in the normal space $E$. One
can then define in $E$ a continuous function $f(x)$ such that*

[p. 291]

$$\begin{aligned}
f(x) &= 0 && \text{on } A, \\
f(x) &= 1 && \text{on } B, \\
0 \leqq f(x) &\leqq 1 && \text{at all remaining points of } E.
\end{aligned}$$

*Preliminary remark* [*Vorbemerkung*]. From this it follows in particular that (in a normal space)
there exist continuous functions $f(x)$ that take *different* values at any two arbitrarily
prescribed points $a$ and $b$: $f(a) \neq f(b)$.

Or somewhat more generally: For every $a$ and every open set $G \supset a$, a continuous function
can be found which equals $0$ at $a$ and is identically equal to $1$ outside $G$ (⁴⁹).

*Proof.* We set $F = A$, $G_1 = E - B$—which indeed leads to the inclusion $F \subset G_1$—and
define the open sets $G_t$ ($0 \leqq t \leqq 1$) according to Lemma 4, § 10. We furthermore set
$G_t = 0$ for $t < 0$ and $G_t = E$ for $t > 1$; then the condition

$$\text{from } t_1 < t_2 \text{ follows } \overline{G}_{t_1} \subset G_{t_2}$$

is satisfied for arbitrary real $t_1$ and $t_2$. Now if $x$ is any point of $E$, it follows from
this condition that the indices $t$ of those open sets $G_t$ that do *not* contain the point $x$
fill a *half-line*

$$-\infty < t \leqq \tau_x \qquad \text{or} \qquad -\infty < t < \tau_x;$$

and we set $f(x) = \tau_x$.

For a point belonging to $G_0$ (hence in particular to $A$) we then have $f(x) = 0$; outside
$G_1$ (i.e., on $B$) we evidently have $f(x) = 1$. One easily sees further that $f(x)$ is
everywhere nonnegative and $\leqq 1$. That this function is also continuous, however, can be seen
as follows:

Let the point $a$ of $E$ and the positive number $\varepsilon$ be arbitrarily given. Since $a$
belongs to the open set $G_{\tau_a + \varepsilon}$ but not to the open set
$G_{\tau_a - \frac{\varepsilon}{2}}$, it follows from this, because
$\overline{G}_{\tau_a - \varepsilon} \subset G_{\tau_a - \frac{\varepsilon}{2}}$, that $a$ lies
in the open set $G_{\tau_a + \varepsilon} - \overline{G}_{\tau_a - \varepsilon}$. Consequently we
can find a neighborhood $U_a$ lying in this open set:

$$U_a \subset G_{\tau_a + \varepsilon} - \overline{G}_{\tau_a - \varepsilon} \subset G_{\tau_a + \varepsilon} - G_{\tau_a - \varepsilon}.$$

Since every point $x$ of $U_a$ lies in $G_{\tau_a + \varepsilon}$ but not in
$G_{\tau_a - \varepsilon}$, throughout $U_a$ we have
$\tau_a - \varepsilon \leqq \tau_x \leqq \tau_a + \varepsilon$, i.e.,

$$|f(x) - f(a)| \leqq \varepsilon,$$

which signifies the continuity of $f(x)$ at the (arbitrary) point $a$.

**26. A topological space with the second countability axiom in which every continuous function is
constant.** This is the space $R$ constructed in Chapter III.

[p. 292]

Indeed, let $f(x)$ be a continuous function in $R$, $a$ and $b$ two arbitrary points of this
space, and $\varepsilon$ an arbitrary number $> 0$. We can then define two neighborhoods $U_a$
and $U_b$ such that for $x \subset U_a$ and $x \subset U_b$, respectively,

$$|f(x) - f(a)| < \varepsilon \qquad \text{and} \qquad |f(x) - f(b)| < \varepsilon$$

hold. On $\overline{U}_a$ and $\overline{U}_b$ we then have

$$|f(x) - f(a)| \leqq \varepsilon \qquad \text{and} \qquad |f(x) - f(b)| \leqq \varepsilon;$$

since, however, in $R$ every pair of points is inseparable, so that $\overline{U}_a$ and
$\overline{U}_b$ possess at least one point $x$ in common, it follows from this that

$$|f(b) - f(a)| \leqq 2\varepsilon,$$

and thus—since $a$, $b$, and $\varepsilon$ were arbitrary—that $f(x)$ is constant, Q.E.D.

**27.** It should be remarked, moreover, that Fréchet's problem is closely linked not only to my
proof of the cardinality theorems for connected sets, but also to these theorems themselves.

On the one hand, in every disconnected space $E$ there exist non-constant continuous functions:
namely, if $E = A + B$ is a splitting into two separated sets, it suffices to set $f(x) = 0$ on
$A$ and $= 1$ on $B$; on the other hand, the following two easily proved theorems hold:

*In a space in which for every pair of points $a, b$ a continuous function $f(x)$ can be found
for which $f(a) \neq f(b)$, every set connected between two points has at least the cardinality of
the continuum.*

*In a space in which for every $a$ and every open set $G \supset a$ there exists a continuous
function equal to $0$ at $a$ and everywhere $\geqq 1$ outside $G$, every set of positive
dimension has at least the cardinality of the continuum.*

We content ourselves with proving the first assertion. Let $C$ be a set connected between the
points $a$ and $b$. We consider a continuous function $f(x)$—existing by hypothesis—for which
$f(a) < f(b)$, and denote by $A_t, C_t, B_t$ those subsets of $C$ on which $f(x)$ is less than,
equal to, or greater than $t$, respectively; here $t$ is any real number satisfying the condition

$$f(a) < t < f(b).$$

We have

$$C = A_t + C_t + B_t,$$
$$A_t \supset a, \qquad B_t \supset b;$$

[p. 293]

since now $f(x) \leqq t$ on $\overline{A}_t$ and $f(x) \geqq t$ on $\overline{B}_t$, we see that

$$H(A_t, B_t) = A_t \cdot \overline{B}_t + B_t \cdot \overline{A}_t = 0,$$

and hence that $C_t$ cannot be empty: otherwise $C$ would not be connected between $a$ and $b$.
On the other hand, $C_{t_1}$ and $C_{t_2}$ are disjoint for $t_1 \neq t_2$; consequently $C$
contains $2^{\aleph_0}$ pairwise disjoint [nonempty] subsets $C_t$, and thus has cardinality at
least $2^{\aleph_0}$, Q.E.D.

The second assertion is proved quite analogously.

**28. Subsequent remarks** [*Nachträgliche Bemerkungen*]. The theorem of § 25 is of great
importance for the metrization problem (⁷): I intend soon to publish a paper in which I shall
show, by means of this theorem, that *every normal topological space with the second countability
axiom is homeomorphic to a metric space* (⁵⁰).

The same theorem is also capable of many other applications; for example, it allows us to extend
to all normal spaces the *theorem on the possibility of extending the domain of definition of a
continuous function*, with whose proof for the case of ordinary $n$-dimensional spaces as well as
metric spaces many authors have occupied themselves (⁵¹). Namely, I shall prove here the following
theorem:

*If $F$ is a closed set of the normal space $E$ and $\varphi(x)$ is a bounded function defined on
$F$ and continuous there, then one can find a bounded function $f(x)$ continuous on the entire
space which coincides with $\varphi(x)$ on $F$ (⁵²).*

*Proof.* We first remark that the theorem of § 25 remains true even if, for example, the set $A$
is empty, and that in its formulation the numbers $0$ and $1$ can be replaced by any two numbers
$\alpha$ and $\beta$ ($\alpha < \beta$). We now set $\varphi_0(x) = \varphi(x)$ and denote by
$\mu_0$ the least upper bound of $|\varphi_0(x)|$; we furthermore denote by $A_0$ and $B_0$ those
(closed) subsets of $F$ on which

[p. 294]

$\varphi_0(x) \leqq -\frac{\mu_0}{3}$ and $\geqq \frac{\mu_0}{3}$, respectively, [Translator's
note: assuming $\mu_0 > 0$; if $\mu_0 = 0$ then $\varphi \equiv 0$ and the extension $f \equiv 0$
is trivial, and similarly at any step where $\mu_n = 0$] and determine in $E$, according to the
theorem of § 25, a continuous function $f_0(x)$ which equals $-\frac{\mu_0}{3}$ on $A_0$,
$\frac{\mu_0}{3}$ on $B_0$, and satisfies the condition $|f_0(x)| \leqq \frac{\mu_0}{3}$ at all
remaining points of $E$. If we now set on $F$

$$\varphi_1(x) = \varphi_0(x) - f_0(x),$$

then $\varphi_1(x)$ is a continuous function on $F$, and the least upper bound $\mu_1$ of
$|\varphi_1(x)|$ evidently satisfies the inequality $\mu_1 \leqq \frac{2}{3}\mu_0$.

The passage from $\varphi_1(x)$ to $\varphi_2(x)$ proceeds in exactly the same way: $A_1$ and
$B_1$ are those subsets of $F$ on which $\varphi_1(x) \leqq -\frac{\mu_1}{3}$ and
$\geqq \frac{\mu_1}{3}$, respectively, $f_1(x)$ is a function continuous in $E$ which equals
$-\frac{\mu_1}{3}$ and $\frac{\mu_1}{3}$ on these sets respectively and otherwise satisfies the
inequality $|f_1(x)| \leqq \frac{\mu_1}{3}$, and $\varphi_2(x) = \varphi_1(x) - f_1(x)$.

Continuing in this manner, we obtain two sequences

$$\varphi_0(x), \varphi_1(x), \ldots, \varphi_n(x), \ldots \qquad \text{and} \qquad f_0(x), f_1(x), \ldots, f_n(x), \ldots$$

of continuous functions defined on $F$ and in $E$ respectively, which, as is easily seen, satisfy
there the inequalities

$$|\varphi_n(x)| \leqq \left(\frac{2}{3}\right)^n \mu_0, \qquad |f_n(x)| \leqq \left(\frac{2}{3}\right)^n \cdot \frac{\mu_0}{3}; \tag{59}$$

moreover, on $F$,

$$\varphi_{n+1}(x) = \varphi_n(x) - f_n(x). \tag{60}$$

If we now set

$$f(x) = \sum_{n=0}^{\infty} f_n(x),$$

it follows from (59) that this series is uniformly convergent, hence that the function $f(x)$
defined on the entire space is continuous; $f(x)$ is also bounded, since by (59),

$$|f(x)| \leqq \sum_{n=0}^{\infty} \left(\frac{2}{3}\right)^n \cdot \frac{\mu_0}{3} = \mu_0.$$

On $F$, however, as is evident from (60) and (59),

$$f(x) = \sum_{n=0}^{\infty} (\varphi_n(x) - \varphi_{n+1}(x)) = \varphi_0(x) = \varphi(x),$$

whereby everything is proved (⁵³).

[p. 295]

In conclusion I would like to remark that the theorem of § 25 expresses a property of normal
spaces *which is equivalent to normality*, i.e., that a space in which this property—or even only
the weaker property obtained by deleting the additional condition "$0 \leqq f(x) \leqq 1$ at all
remaining points of $E$"—is satisfied is *eo ipso* normal. Indeed, let $E$ be a space in which the
weaker property is satisfied, and let $A$ and $B$ be two disjoint closed sets of this space; by
forming a continuous function $f(x)$ equal to $0$ and $1$ on these sets respectively, and then
denoting by $G_A$ and $G_B$ those sets on which $f(x) < \frac{1}{2}$ and $> \frac{1}{2}$
respectively, we evidently obtain the open sets required in the definition of normality.

Le Batz (Loire Inférieure), 14 August 1924.

*(Received 23 August 1924.)*

---

### Footnotes (for translated sections)

(¹) Hausdorff, *Grundzüge der Mengenlehre*, Leipzig 1914, p. 213.

(²) loc. cit., p. 244. The definition given here is identical in content to Hausdorff's, though
different from it in wording.

(³) By $\overline{A}$ I always denote the "closed hull" [closure] of $A$, i.e., the set arising
from $A$ by adjoining all of its accumulation points; $A \cdot B$ is [p. 263] the intersection
(common part) of $A$ and $B$, $A + B$ their union, $A - B$ their difference (the set of points of
$A$ not contained in $B$; it is *not* assumed here that $B \subset A$). Finally, $B \subset A$ means
that $B$ is a (*proper or improper*) subset of $A$.

(⁴) loc. cit., p. 248.

(⁵) loc. cit., p. 211.

(⁶) That higher cardinalities can also occur is easily seen. Thus, for instance, the space whose
"points" are the *bounded* functions $f(x)$ defined on $[01]$ [Translator's note: printed $[01]$
without comma, meaning $[0, 1]$] is connected when one defines the distance $\varrho(f, g)$ as the
*least upper bound* of $|f(x) - g(x)|$: the "points" $f(x)$ and $g(x)$ can namely be joined by the
"line segment" $(1 - t) f(x) + t g(x)$, $0 \leqq t \leqq 1$. One can also obtain a connected space
of arbitrary cardinality $\aleph_\tau > 2^{\aleph_0}$ by identifying, in a system of (abstractly
given) unit intervals $J_\gamma = [a_\gamma, b_\gamma]$ (where $\{\gamma\}$ is an index system of
cardinality $\aleph_\tau$), all $a_\gamma$ with one another and setting the distance of two points
$x$ and $y$ belonging to two *different* $J_\gamma$ equal to $\overline{ax} + \overline{ay}$
[Translator's note: printed "Punkte $x$ und $y = \overline{ax} + \overline{ay}$", where $a$ is the
identified common endpoint].

(⁷) While the second demand (the tools) is only of methodological interest, the first (the
hypotheses) is also very important in principle. The investigations connected with this question
culminate in the solution of the so-called *"metrization problem"*: to establish the (purely
topological) conditions under which a topological space may be regarded as a metric space (i.e.,
is homeomorphic to a metric space).

In the note "P. Alexandroff et P. Urysohn, *Une condition nécessaire et suffisante …*", C. R.
Paris **177** (1923), p. 1274, this problem found a complete resolution, though in a scarcely
usable form. A completely satisfactory solution of the metrization problem is known so far only in
the following two (moreover extremely important) cases:

1. For compact spaces: here Hausdorff's second countability axiom (cf. Footnote ⁸) is the
necessary and sufficient condition. Cf. P. Urysohn, "Über die Metrisation der kompakten
topologischen Räume", Math. Ann. 92, p. 275, as well as the paper by the same author soon to
appear in these *Annalen*, "Zum Metrisationsproblem", where among other things a very simple proof
of this theorem is given.
2. For *locally* [*im kleinen*] compact spaces. Cf. P. Alexandroff, "Über die Metrisation der im
kleinen kompakten topologischen Räume", Math. Ann. 92, p. 274 (where references to further papers
by the same author are also found).

(⁸) Hausdorff, loc. cit., p. 263. It would be better to formulate this axiom as follows: "There
exists at least one system *equivalent* (loc. cit., p. 260) to the given system of neighborhoods
which consists of countably many distinct neighborhoods"; for only under this convention does the
expression "topological space in which the second countability axiom is not satisfied" have a
precise topological meaning. The same applies to the first countability axiom.

In my opinion it would also be expedient to omit the word "distinct" in the above formulation,
i.e., to regard spaces consisting of finitely many points as satisfying the second countability
axiom. In this paper *both* modifications are adopted.

(⁹) The latter problem was communicated to me by Mr. P. Alexandroff.

(¹⁰) Cf. Chapter III.

(¹¹) I presented the main result of this treatise to the Moscow Mathematical Society in March 1922.

(¹²) The content of this chapter (apart from §§ 4 and 7) is not new. I shall give here a brief
overview of those concepts which will be of use to us in the following. For the proof of those
theorems which I state here without proof, cf. the treatise "P. Alexandroff et P. Urysohn,
*Mémoire sur les espaces topologiques compacts*", which will soon appear in *Fund. Math.*

(¹³) The requirement of regularity of the space appears for the first time in Mr. Vietoris
("Stetige Mengen", Monatsh. f. Math. u. Phys. 1921, p. 173) as an additional axiom which all
spaces considered by him must satisfy. Incidentally, this additional axiom is superfluous insofar
as in the *bicompact* (in his terminology "gapless" [*lückenlosen*]) spaces considered exclusively
by Mr. Vietoris [p. 265] this axiom is satisfied *automatically* (cf. the treatise cited in
Footnote ¹²). The designation "regular", as well as regularity *at a point*, was introduced by
Mr. P. Alexandroff.

(¹⁴) In Hausdorff's sense: loc. cit., p. 215.

(¹⁵) Cf. Footnote ¹².

(¹⁶) Cf. H. Tietze, Beiträge …, Math. Ann. 88, p. 290, further the papers cited in ¹²), as well as
other papers by P. Alexandroff and the author.

(¹⁷) See, e.g., M. Fréchet, *Sur les ensembles abstraits*, Annales Ec. Norm. (3) **38** (1921),
pp. 365–366.

(¹⁸) See Tietze, loc. cit. ¹⁶), p. 310.

(¹⁹) The formulation and proof of this theorem for the case of two disjoint [p. 266] closed sets
were communicated to me by Mr. P. Alexandroff; the same holds for the following corollary. Also,
the proof of the general case reproduced here runs entirely parallel to Alexandroff's proof.

(¹⁹ᵃ) The summation sign $\Sigma$ (applied to sets or points) always denotes union.

(²⁰) Cf. also the papers cited in Footnote ¹²).

(²¹) loc. cit., p. 213.

(²²) I recall that we have left connected sets consisting of only one point out of consideration.

(²³) The latter assertion is trivial; for the first, Mr. Sierpiński has given an example
(Fund. Math. 2, pp. 81–95).

(²⁴) Cf. my note "*Sur les multiplicités cantoriennes*" (C. R. Paris **175** (1922), p. 440),
where the dimension of sets is defined in general for metric spaces, as well as my "*Mémoire sur
les multiplicités cantoriennes*", the first part of which will appear in vol. 7 of *Fund. Math.*
Incidentally, dimension 0, which alone matters to us here, was already *implicitly* introduced by
Mr. Sierpiński (loc. cit. ²³)).

(²⁵) loc. cit. ²³).

(²⁶) That a *finite* set—even in an irregular space—cannot be of positive dimension is indeed
self-evident: it suffices to set $A = x$, $B = C - x$ in (6).

(²⁷) Hausdorff, loc. cit., pp. 241–242.

(²⁸) As "relative neighborhoods" in $C$ count namely the sets $U_a \cdot C$ (where $a \subset C$
and $U_a$ is an arbitrary neighborhood of this point in $E$); one thus sees immediately that
requirement **$R'$** (§ 2), if satisfied for $E$, is also satisfied for $C$.

(²⁹) To eliminate repetitions, we make the convention once and for all that $G$ (with any indices)
shall always denote an open set [*Gebiet*], $F$ a closed set, and lowercase Latin letters always
points (or numbers).

*(Footnotes 30–45 belong to Chapter III and Appendices I–II.)*

(⁴⁶) See, e.g., his "Esquisse", p. 377.

(⁴⁷) The functions $f(x)$ of which we speak here shall be defined on the space in question and
*real-valued* (i.e., $f(x)$ is a real number). On continuity see, e.g., Hausdorff, loc. cit.,
Ch. IX, § 1.

(⁴⁸) Naturally spaces consisting of a single point are to be left out of consideration.

(⁴⁹) Cf. the theorems in § 27.

(⁵⁰) An immediate consequence of the aforementioned metrization theorem is the theorem proved in
§ 19 (though not its generalization in Footnote ⁴¹)).

(⁵¹) Cf. Lebesgue, Palermo Rendic. **24** (for the plane); Brouwer, Math. Ann. **71**, p. 309
(*implicite*) and **79**, p. 209 (*explicite*); de la Vallée Poussin, *Intégrales de Lebesgue,
fonctions d'ensemble, classes de Baire*, § 125; Bohr (communicated in Carathéodory, *Vorlesungen
über reelle Funktionen*, §§ 541, 542) (all for $\mathbb{R}_n$); Tietze, Journ. f. Math. **145**,
p. 14; Hausdorff, Math. Zeitschr. **5**, p. 296 (both for metric spaces).

(⁵²) In non-normal spaces this theorem need not hold: it suffices to consider the space $R$
mentioned in § 26, choose in it a set $F$ consisting of two points $a$ and $b$, and then set
$\varphi(a) = 0$, $\varphi(b) = 1$; the function $\varphi(x)$ is evidently continuous on the closed
set $F$, but cannot be continuously extended to the whole space.

(⁵³) In the case of an (arbitrary) *metric* space, the proof given here becomes especially simple,
since the theorem of § 25 then becomes trivial: namely, it suffices to set
$f(x) = \frac{\varrho(x, A)}{\varrho(x, A) + \varrho(x, B)}$, where $\varrho(x, A)$ is the
distance from $x$ to $A$ (i.e., the greatest lower bound of the distance between $x$ and a variable
point of $A$).
