<!-- AI-drafted translation from the French; section, theorem, and footnote numbers follow the original. -->

*Translated from the French original in* Comptes rendus hebdomadaires des séances de l'Académie
des sciences *164 (1917), 88–91, read from the page images of the scan of issue no. 2 (séance du
8 janvier 1917) on the [Internet Archive](https://archive.org/details/comptes-rendus-hebdomadaires-academie-des-sciences_1917-01-08_164_2)
(pages 24–27 of the PDF). Draft translation by Gemini (AI), not yet checked by a second reader.
Apparent misprints are kept as printed and flagged in [square-bracketed translator's notes].*

**THEORY OF FUNCTIONS. — *On a definition of B-measurable sets without transfinite numbers.***
**Note by M. M. Souslin, presented by M. J. Hadamard.**

I propose here to obtain a characteristic property for B-measurable sets that is independent of
transfinite numbers. It is M. N. Lusin who guided me in my research, and it is to him first of all
that I owe the idea of the results below. [Translator's note: the printed French reads *"que je
dois des résultats l'idée ci-dessous"*, an apparent transposition for *"l'idée des résultats
ci-dessous"*.]

**1. *General theory.*** — Consider a system $S$ of closed intervals denoted by the general
notation $\delta_{n_1 n_2 \dots n_k}$, where the integers $k, n_1, n_2, \dots, n_k$ take all
positive integer values:

$$S = \{\delta_{n_1 n_2 \dots n_k}\}.$$

The intervals of the system $S$ evidently form a countable [*énumérable*] infinity.

We now lay down the following definitions. We shall say that *a point $x$ belongs to the system*
$S$ if there exists a sequence of positive integers $\alpha_1, \alpha_2, \dots, \alpha_k, \dots$
such that the point $x$ is contained in all the intervals $\delta_{\alpha_1}$,
$\delta_{\alpha_1 \alpha_2}$, $\dots$, $\delta_{\alpha_1 \alpha_2 \dots \alpha_k}$, $\dots$. The
union of *all* points $x$ belonging to the system $S$ constitutes the set $E$ which is completely
determined by the system $S$. We shall say that $E$ *belongs to the system* $S$; the system $S$
will be called a *determining system* [*système déterminant*] of the set $E$.

We shall call a *set* $(\mathrm{A})$ [*ensemble* $(\mathrm{A})$] any set of points that admits a
determining system.

Every determining system $S$ is determined by a countable infinity of conditions; consequently,
the set of all sets $(\mathrm{A})$ has the cardinality *of the continuum*.

**2.** One finds immediately, for sets $(\mathrm{A})$, the following three lemmas:

LEMMA 1. — *Every interval $(a, b)$ is a set* $(\mathrm{A})$.

LEMMA 2. — *Let $E_1, E_2, \dots$ be a countable infinity of sets* $(\mathrm{A})$; *their sum set
$E = E_1 + E_2 + \dots$ is a set* $(\mathrm{A})$.

LEMMA 3. — *Let $E_1, E_2, \dots$ be a countable infinity of sets* $(\mathrm{A})$; *their common
part $E = E_1 \cdot E_2 \cdot \dots$ is a set* $(\mathrm{A})$.

From this follows the fundamental theorem:

THEOREM I. — *Every B-measurable set is a set* $(\mathrm{A})$.

We therefore have a regular and uniform method allowing us to define, without transfinite
numbers, every B-measurable set of points.

**3.** A first question arises before all others:

*Is every set* $(\mathrm{A})$ *a B-measurable set?*

One verifies immediately that the question is delicate: if there exists an example of a set
$(\mathrm{A})$ that is not a B-measurable set, it must be found without the axiom of M. Zermelo
(the *Principle of Arbitrary Choice*), for every application of this axiom to the search for any
example always leads to a class of examples whose cardinality $(= c^c)$ is greater than that of
the continuum; whereas the class of all sets $(\mathrm{A})$ has the cardinality $(= c)$ of the
continuum.

The question posed admits a precise and *negative* solution: we have found, without using the
axiom of M. Zermelo and transfinite numbers, a set $(\mathrm{A})$ such that its complement
relative to the interval $(0, 1)$ is not a set $(\mathrm{A})$. This set cannot be B-measurable,
for the complementary set would be as well, which would lead to a contradiction with Theorem I.
Hence the following theorem:

THEOREM II. — *There exists a well-defined set* (in the logical and precise sense of the word
*defined*) *which is not a B-measurable set.*

Finally, one can prove the following theorem which characterizes B-measurable sets:

THEOREM III. — *If the set $E$ and its complement $\mathrm{C}E$ are both sets* $(\mathrm{A})$,
*they are B-measurable.*

**4. *Geometric applications.*** — Let $E$ be a set $(\mathrm{A})$ situated on the $x$-axis,
having a determining system $S = \{\delta_{n_1 n_2 \dots n_k}\}$. Take on the $y$-axis the
intervals $d_{n_1 n_2 \dots n_k}$ defined by the inequalities

$$d_{n_1 n_2 \dots n_k} = \left[\sum_{i=1}^{i=k} \frac{1}{3^{n_1 + n_2 + \dots + n_i}} \leqq y \leqq \frac{1}{3^{n_1 + n_2 + \dots + n_k}} + \sum_{i=1}^{i=k} \frac{1}{3^{n_1 + n_2 + \dots + n_i}}\right].$$

Let $D_{n_1 n_2 \dots n_k}$ be the rectangle having its sides parallel to the coordinate axes and
whose projections onto the $x$- and $y$-axes are respectively $\delta_{n_1 n_2 \dots n_k}$ and
$d_{n_1 n_2 \dots n_k}$. We shall call the rectangle $D_{n_1 n_2 \dots n_k}$ with $k$ indices a
*rectangle of rank $k$*. All the rectangles of rank $k$ form a countable infinity and are pairwise
without common points; the rectangle $D_{n_1 n_2 \dots n_k n_{k+1}}$ is contained in the rectangle
$D_{n_1 n_2 \dots n_k}$. [Translator's note: the inclusion
$D_{n_1 n_2 \dots n_k n_{k+1}} \subseteq D_{n_1 n_2 \dots n_k}$ requires that the determining
system $S$ be nested, $\delta_{n_1 n_2 \dots n_k n_{k+1}} \subseteq \delta_{n_1 n_2 \dots n_k}$,
which can always be arranged without changing $E$; see `notes.md`. In the scan, the subscript `2`
in the first occurrence of $D_{n_1 n_2 \dots n_k n_{k+1}}$ is faintly printed or absent.]

Let $Q_k$ denote the set of points formed by the union of all rectangles of rank $k$; the set
$Q_{k+1}$ is contained in $Q_k$, hence

$$Q_1 > Q_2 > \dots > Q_k > \dots.$$

Let $Q$ denote the common part of all the sets $Q_k$,

$$Q = Q_1 Q_2 \dots Q_k \dots.$$

It is quite evident that $Q$ is a B-measurable set of class $\leqq 1$. The given set $E$ is
evidently the orthogonal projection of $Q$ onto the $x$-axis. Therefore:

THEOREM IV. — *Every set* $(\mathrm{A})$ *is the orthogonal projection of a B-measurable set of
class $\leqq 1$.*

By virtue of Theorem I, we have:

THEOREM IV'. — *Every linear B-measurable set is an orthogonal projection of a B-measurable set of
class $\leqq 1$.*

Likewise, by Theorem II, we have:

THEOREM V. — *There exists, in the plane, a B-measurable set of class $1$, such that its
orthogonal projection onto the $x$-axis is a non-B-measurable set.*

The projection of a B-measurable set is therefore not always B-measurable, contrary to what
M. Lebesgue (¹) assumes in the proof of his theorem on implicit functions; this proof must,
consequently, be modified.

All the definitions of this Note are valid for sets in $n$-dimensional space, which amounts to the

THEOREM. — *If $E$ is a set* $(\mathrm{A})$, *its projection is also one.*

---

(¹) *Sur les fonctions représentables analytiquement* (*Journal de Mathématiques*, 5th series,
vol. 10, 1905, pp. 191–192, 195–196).
