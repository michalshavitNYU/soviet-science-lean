<!-- AI-drafted translation from the French; equation numbers and page markers follow the original. -->

*Translated from the French original in* Nouvelles Annales de Mathématiques, *2e série, tome 11
(1872), pp. 354–362, read page by page from the [NUMDAM](https://www.numdam.org/item/NAM_1872_2_11__354_0/)
scan (pages 2–10 of the PDF); every formula was read from the scan. Draft translation by
Antigravity (AI), not yet checked by a second reader. Page numbers of the original are given as
[p. 354] etc. Apparent misprints are kept as printed and flagged in [square-bracketed translator's
notes].*

[p. 354]

**NEW PROOF OF LEGENDRE'S LAW OF RECIPROCITY;**

**BY M. ZOLOTAREFF,**
*Privatdoceht* [Translator's note: misprinted for *Privatdocent*.] *at the University of Saint Petersburg.*

---

Let $p$ be an odd prime number. Given a sequence of numbers

$$1,\; 2,\; 3,\; \ldots,\; p - 1, \tag{1}$$

if one permutes its elements in any manner whatsoever, one will obtain another arrangement

$$\mu,\; \mu',\; \mu'',\; \ldots . \tag{2}$$

It is known that all $1 \cdot 2 \cdot 3 \cdots (p - 1)$ possible arrangements split into two classes, each containing $\frac{1 \cdot 2 \cdot 3 \cdots (p - 1)}{2}$ arrangements. The arrangements that form the first class are deduced from (1) by means of an even number of transpositions, and those that form the second class are deduced from (1) by means of an odd number of transpositions. We shall say, for brevity, that the *character* of the arrangement is equal to $+1$ or to $-1$, according as this arrangement belongs to the first or to the second class.

This being laid down, we are going to prove the following proposition:

**THEOREM I.** — *Let $k$ be any integer not divisible by $p$. The character of the sequence*

$$k,\; 2k,\; 3k,\; \ldots,\; (p - 1)k, \tag{3}$$

[Translator's note: the equation label is printed `3)` without the opening parenthesis.] *if one replaces its elements by their residues with* [p. 355] *respect to the modulus $p$ which are found in the series (1), is equal to $\left(\frac{k}{p}\right)$.*

*Proof.* — Let $a$ be one of the primitive roots of the number $p$. The sequence of numbers

$$1,\; a,\; a^2,\; \ldots,\; a^{p-2}, \tag{4}$$

if one replaces each number by its positive residue less than $p$, will have the same elements as the sequence (1).

Let us set

$$k \equiv a^f \pmod{p},$$

and let us consider the sequence of numbers

$$a^f,\; a^{f+1},\; a^{f+2},\; \ldots,\; a^{f+p-2}, \tag{5}$$

to which the remark just made with respect to the sequence (4) also applies.

One can evidently pass from the arrangement (4) to this one (5) by means of $f$ circular substitutions of order $p - 1$. Observing that every circular substitution of order $p - 1$ is equivalent to $p - 2$ transpositions, one sees that one passes from the sequence (4) to the sequence (5) by means of $(p - 2)f$ transpositions. It follows that by making the same transpositions in the arrangement (1), that is to say by permuting circularly $f$ times the numbers of this sequence congruent to $1, a, a^2, \ldots, a^{p-2}$, one will arrive at the arrangement (3). Indeed, after these permutations, each number will be replaced by another equal to the first multiplied by $a^f \equiv k \pmod{p}$, that is to say that the arrangement (1) will be replaced by the arrangement (3). Observing that $p - 2$ is an odd number, one concludes that the number $(p - 2)f$ will be even or odd according as $f$ is even or odd, that is to say according as $k$ is a quadratic residue or non-residue of $p$. Q.E.D.

[p. 356]

Leaving aside the consequences that follow from the preceding theorem concerning the quadratic character of the numbers $-1$ and $2$, let us pass to the law of reciprocity.

Let $q$ be another odd prime number. Suppose that one deduces from the arrangement

$$1,\; 2,\; 3,\; \ldots,\; p,\; p + 1,\; \ldots,\; qp - 1 \tag{6}$$

a new arrangement

$$\begin{cases} \lambda_1 p + 1,\; \lambda_2 p + 2,\; \lambda_3 p + 3,\; \ldots,\; p,\; (\lambda_1 + 1)p + 1, \\ (\lambda_2 + 1)p + 2,\; \ldots,\; 2p,\; \ldots, \end{cases} \tag{7}$$

by the following procedure.

One adds to the elements of the series (6) that are congruent to $1$ with respect to the modulus $p$ the number $\lambda_1 p$; to the elements congruent to $2$ one adds $\lambda_2 p$, and so on. $\lambda_1, \lambda_2, \ldots$ are arbitrary integers; finally the elements of the sequence (6) that are multiples of $p$ undergo no change. After this, one replaces the elements of the sequence (7) by their positive residues with respect to the modulus $pq$, less than $pq$. This replacement having been made, it is easy to see that the series (7) will have the same elements as the series (6), but arranged in a different order.

With respect to this arrangement one has:

**THEOREM II.** — *The series (7) is deduced from the sequence (6) by means of an even number of transpositions.*

Indeed, considering first only the numbers of the series (7) congruent to $1$ with respect to the modulus $p$,

$$\lambda_1 p + 1,\quad (\lambda_1 + 1)p + 1,\quad \ldots,\quad (\lambda_1 + q - 1)p + 1,$$

one sees that by means of circular substitutions of order $q$, one can bring this arrangement back to the following one:

$$1,\quad p + 1,\quad 2p + 1,\quad \ldots,\quad (q - 1)p + 1.$$

[p. 357]

Every circular substitution of order $q$ being equivalent to $q - 1$ transpositions, that is to say to an even number of transpositions, it follows that the number of all the transpositions relating to the elements congruent to $1$ will be even. The same conclusion will hold for the elements congruent to $2, 3, \ldots$, and consequently the number of transpositions by means of which one passes from the arrangement (6) to the arrangement (7) will be even.

**THEOREM III.** — *The character of the sequence*

$$\begin{cases} q,\; 2q,\; \ldots,\; (p - 1)q,\; 1,\; 1 + q,\; 1 + 2q,\; \ldots, \\ 1 + (p - 1)q,\; 2,\; 2 + q,\; \ldots, \end{cases} \tag{8}$$

*which differs from the sequence (6) by the arrangement of its elements, in that one finds in it first $p - 1$ numbers congruent to $0 \pmod{q}$, then $p - 1$* [Translator's note: as printed; there are actually $p$ numbers congruent to $1 \pmod{q}$, namely $1, 1 + q, \ldots, 1 + (p - 1)q$, as displayed in (8) and used in the counting argument below.] *numbers congruent to $1$, and so on, is equal to $(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$.*

To prove this theorem, one must count the number of transpositions by means of which one passes from the arrangement (8) to the arrangement (6).

For this purpose, in the arrangement (8), one brings $1$ to the first place by means of $p - 1$ transpositions, then $2$ to the second place by means of $2(p - 1)$ transpositions, and so on, finally $q - 1$ to the $(q - 1)$th place by means of $(q - 1)(p - 1)$ transpositions. Thus, by making

$$p - 1 + 2(p - 1) + \ldots + (q - 1)(p - 1) = \frac{q(q - 1)}{2}(p - 1)$$

transpositions, one passes from the sequence (8) to the following one:

$$\begin{gathered} 1,\; 2,\; 3,\; \ldots,\; q - 1,\; q,\; 2q,\; \ldots,\; (p - 1)q, \\ 1 + q,\; 1 + 2q,\; \ldots. \end{gathered}$$

[p. 358]

After this, by making another $\frac{q(q - 1)}{2}(p - 2)$ transpositions, one will arrive at the arrangement

$$\begin{gathered} 1,\; 2,\; 3,\; \ldots,\; q - 1,\; q,\; 1 + q,\; 2 + q,\; \ldots, \\ 2q - 1,\; 2q,\; 3q,\; \ldots,\; (p - 1)q,\; \ldots. \end{gathered}$$

Therefore, continuing in the same manner, one will see that after having made

$$\frac{q(q - 1)}{2}(p - 1 + p - 2 + \ldots + 1) = \frac{q(q - 1)}{2}\frac{p(p - 1)}{2}$$

transpositions, one will arrive at the arrangement (6).

The number

$$\frac{q(q - 1)}{2}\frac{p(p - 1)}{2}$$

will be even or odd according as $\frac{q - 1}{2}\frac{p - 1}{2}$ is even or odd; consequently the theorem is proved.

Let us now consider a sequence of numbers

$$\begin{cases} q,\; 2q,\; \ldots,\; (p - 1)q,\; p,\; p + q,\; \ldots, \\ p + (p - 1)q,\; 2p,\; 2p + q,\; \ldots, \end{cases} \tag{9}$$

containing first $p - 1$ numbers divisible by $q$, then $p$ numbers congruent to $p \pmod{q}$, $p$ numbers congruent to $2p$, and so on, finally $p$ numbers congruent to $(q - 1)p$. If, in place of these numbers, one takes their positive residues with respect to the modulus $pq$, less than $pq$, one will have all the elements of the sequence (6).

This being laid down, we are going to prove that the character of the arrangement (9) is equal to $\left(\frac{q}{p}\right)$.

[p. 359]

Indeed, the numbers

$$q,\; 2q,\; \ldots,\; (p - 1)q$$

can be represented as follows:

$$\begin{aligned} q &= \lambda_1 p + \alpha, \\ 2q &= \lambda_2 p + \alpha_2, \\ &\ldots\ldots\ldots\ldots, \\ (p - 1)q &= \lambda_{p-1} p + \alpha_{p-1}, \end{aligned}$$

[Translator's note: in the first equation $\alpha$ is printed without the subscript $1$, i.e. $\alpha_1$.] where $\lambda_1, \lambda_2, \ldots, \lambda_{p-1}$ are integers, and where the sequence of numbers $\alpha_1, \alpha_2, \ldots, \alpha_{p-1}$ is the same as the sequence

$$1,\; 2,\; 3,\; \ldots,\; p - 1;$$

one merely finds the elements there in a different arrangement. The character of this arrangement, by virtue of Theorem I, is equal to $\left(\frac{q}{p}\right)$.

Let us denote by $\sigma$ the number of transpositions by which one passes from the arrangement

$$q,\; 2q,\; \ldots,\; (p - 1)q$$

to the following one:

$$\mu_1 p + 1,\quad \mu_2 p + 2,\quad \ldots,\quad \mu_{p-1} p + p - 1,$$

where $\mu_1 = \lambda_i$ if $\alpha_i = 1$, where $\mu_2 = \lambda'_i$ if $\alpha'_i = 2$, $\ldots$ [Translator's note: printed $\lambda'_i$, $\alpha'_i$, denoting a second index $i'$ such that $\alpha_{i'} = 2$.]. It follows from the foregoing that $\sigma$ will be an even or odd number according as $\left(\frac{q}{p}\right) = 1$ or $\left(\frac{q}{p}\right) = -1$.

Making the same transpositions again in the sequence

$$p + q,\quad p + 2q,\quad \ldots,\quad p + (p - 1)q,$$

we shall arrive at the sequence

$$(\mu_1 + 1)p + 1,\quad (\mu_2 + 1)p + 2,\quad \ldots,\quad (\mu_{p-1} + 1)p + p - 1.$$

[p. 360]

The same thing [Translator's note: printed *Le même chose* for *La même chose*.] applies to the arrangement

$$2p + q,\quad 2p + 2q\ldots,\quad 2p + (p - 1)q$$

[Translator's note: comma omitted after $2p + 2q$ in the original.] and to the other sequences.

We therefore have to make $\sigma q$ transpositions to pass to the arrangement (7), which will bring us back to the arrangement (6) by means of an even number of transpositions (Th. II).

It follows that the character of the sequence (9) depends on the parity of the number $\sigma$. It is therefore equal to $\left(\frac{q}{p}\right)$.

One can find another expression for the character of the sequence (9). Let

$$\begin{cases} p = \rho_1 q + \beta_1, \\ 2p = \rho_2 q + \beta_2, \\ \ldots\ldots\ldots\ldots, \\ (q - 1)p = \rho_{q-1} q + \beta_{q-1}. \end{cases} \tag{10}$$

The series of numbers

$$\beta_1,\; \beta_2,\; \ldots,\; \beta_{q-1}$$

contains the same elements as the series

$$1,\; 2,\; 3,\; \ldots,\; q - 1,$$

but in a different order.

From the foregoing, one sees that the character of this order is equal to $\left(\frac{p}{q}\right)$. Let us remark that, without changing the character of the sequence, it is permissible to make transpositions among its elements, provided that the number of these transpositions is even. Thus one may make circular substitutions of order $q$, since these substitutions are equivalent to $q - 1$ transpositions. [Translator's note: as printed. In the application that immediately follows, each block $jp, jp + q, \ldots, jp + (p - 1)q$ consists of $p$ elements, so the circular substitutions performed are of order $p$, equivalent to $p - 1$ (an even number of) transpositions.]

Accordingly, considering first the numbers of the sequence (9) congruent to $p$ with respect to the modulus $q$, and [p. 361] replacing $p$ by its expression (10), one sees that they can be arranged, by means of a few circular substitutions, as follows:

$$\beta_1,\; \beta_1 + q,\; \beta_1 + 2q,\; \ldots,\; \beta_1 + (p - 1)q,$$

without changing the character of the sequence (9). Similarly, the numbers congruent to $2p$ can be written thus:

$$\beta_2,\; \beta_2 + q,\; \beta_2 + 2q,\; \ldots,\; \beta_2 + (p - 1)q.$$

So that in place of the arrangement (9), one may consider the arrangement

$$\begin{cases} q,\; 2q,\; \ldots,\; (p - 1)q,\; \beta_1,\; \beta_1 + q,\; \ldots,\; \beta_1 + (p - 1)q, \\ \beta_2,\; \beta_2 + q,\; \ldots,\; \beta_2 + (p - 1)q,\; \ldots. \end{cases} \tag{11}$$

In order to determine the character of this last sequence, let us permute the numbers

$$\beta_1,\; \beta_2,\; \ldots,\; \beta_{q-1},$$

leaving the others in their places. Suppose that by means of $\delta$ transpositions this arrangement becomes

$$1,\; 2\;\; 3,\; \ldots,\; q - 1.$$

[Translator's note: comma omitted between $2$ and $3$ in the original.]

By making the corresponding transpositions among the numbers

$$\beta_1 + q,\; \beta_2 + q,\; \ldots,\; \beta_{q-1} + q,$$

we shall arrive at the arrangement

$$1 + q,\; 2 + q,\; \ldots,\; q - 1 + q,$$

and so on. So that, after the $\delta p$ transpositions, one will have, in place of the sequence (11), the following one:

$$q,\; 2q,\; \ldots,\; (p - 1)q,\; 1 + q,\; 2 + q,\; \ldots,\; 1 + 2q,\; 2 + 2q,\; \ldots.$$

[Translator's note: as printed, a typographical error. Applying the $\delta p$ transpositions to (11) produces sequence (8), namely $q, 2q, \ldots, (p - 1)q, 1, 1 + q, \ldots, 1 + (p - 1)q, 2, 2 + q, \ldots$, as confirmed by the reference to Theorem III on the next page.]

[p. 362]

We saw above that the character of this series is equal to $(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$ (Th. III).

Observing that $\delta$ is even or odd according as $\left(\frac{p}{q}\right) = 1$ or $\left(\frac{p}{q}\right) = -1$, one will conclude that the character of the series (11) or, what amounts to the same thing, of the series (9) is equal to $\left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$. Now we proved above that the character of the same series is equal to $\left(\frac{q}{p}\right)$; one will therefore have

$$\left(\frac{q}{p}\right) = \left(\frac{p}{q}\right)(-1)^{\frac{p-1}{2}\frac{q-1}{2}}$$
