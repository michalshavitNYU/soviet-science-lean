<!-- AI-drafted translation from the French; equation numbers and page numbers follow the original. -->

*Translated from the French text in* Journal de mathématiques pures et appliquées, *2e série,
tome 12 (1867), pp. 177–184 (June 1867), read from the page images of the
[NUMDAM / Gallica scan](https://www.numdam.org/item?id=JMPA_1867_2_12__177_0)
([PDF](https://www.numdam.org/item/JMPA_1867_2_12__177_0.pdf), PDF pages 2–9). This 1867 French
text is itself N. de Khanikof's contemporaneous translation from the Russian original in*
Matematicheskii Sbornik *(cited on p. 177 as* Recueil des Sciences mathématiques, *t. II).
Draft translation by Gemini (AI), not yet checked by a second reader. Printed page numbers are
given as **[p. 177]** etc., and apparent misprints in the printed text are kept as printed and
flagged in [square-bracketed translator's notes].*

---

**[p. 177]**

## ON MEAN VALUES;
### BY M. P.-L. DE TCHÉBYCHEF.

*TRANSLATION FROM THE RUSSIAN, BY M. N. DE KHANIKOF.*
*Extracted from the* Recueil des Sciences mathématiques, *vol. II.*

If we agree to call the *mathematical expectation* of any quantity the sum of all the values it is
capable of taking, multiplied by their respective probabilities, it will be easy for us to
establish a very simple theorem on the limits between which a sum of arbitrary quantities will
remain enclosed.

THEOREM. — *If one denotes by $a, b, c\ldots$, the mathematical expectations of the quantities
$x, y, z\ldots$, and by $a_1, b_1, c_1, \ldots$ the mathematical expectations of their squares
$x^2, y^2, z^2, \ldots$, the probability that the sum $x + y + z\ldots$ is enclosed between the
limits*

$$a + b + c + \ldots + \alpha\sqrt{a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots},$$

*and*

$$a + b + c + \ldots - \alpha\sqrt{a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots}$$

*will always be greater than $1 - \dfrac{1}{\alpha^2}$, whatever $\alpha$ may be.*

*Proof.* — Let

$$\begin{matrix}
x_1, & x_2, & x_3, \ldots, & x_l, \\
y_1, & y_2, & y_3, \ldots, & y_m, \\
z_1, & z_2, & z_3, \ldots, & z_n, \\
\cdot & \cdot & \cdot \quad \cdot & \cdot
\end{matrix}$$

**[p. 178]** be all the conceivable values of the quantities $x, y, z, \ldots$, and let

$$\begin{matrix}
p_1, & p_2, & p_3, \ldots, & p_l, \\
q_1, & q_2, & q_3, \ldots, & q_m, \\
r_1, & r_2, & r_3, \ldots, & r_n, \\
\cdot & \cdot & \cdot \quad \cdot & \cdot
\end{matrix}$$

be the respective probabilities of these values, or else the probabilities of the hypotheses

$$\begin{aligned}
x &= x_1, & x_2, && x_3, \ldots, && x_l, \\
y &= y_1, & y_2, && y_3, \ldots, && y_m, \\
z &= z_1, & z_2, && z_3, \ldots, && z_n, \\
&\cdot \quad \cdot & \cdot && \cdot \quad \cdot && \cdot
\end{aligned}$$

In accordance with these notations, the mathematical expectations of the quantities
$x, y, z, \ldots$, and of $x^2, y^2, z^2, \ldots$ will be expressed thus:

$$\begin{cases}
a = p_1 x_1 + p_2 x_2 + p_3 x_3 + \ldots + p_l x_l, \\
b = q_1 y_1 + q_2 y_2 + q_3 y_3 + \ldots + q_m y_m, \\
c = r_1 z_1 + r_2 z_2 + r_3 z_3 + \ldots + r_n z_n, \\
\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots
\end{cases} \tag{1}$$

$$\begin{cases}
a_1 = p_1 x_1^2 + p_2 x_2^2 + p_3 x_3^2 + \ldots + p_l x_l^2, \\
b_1 = q_1 y_1^2 + q_2 y_2^2 + q_3 y_3^2 + \ldots + q_m y_m^2, \\
c_1 = r_1 z_1^2 + r_2 z_2^2 + r_3 z_3^2 + \ldots + r_n z_n^2, \\
\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots
\end{cases} \tag{2}$$

Now, since the hypotheses we have just made on the quantities $x, y, z, \ldots$ are the only
possible ones, their probabilities will satisfy the following equations:

$$\begin{cases}
p_1 + p_2 + p_3 + \ldots + p_l = 1, \\
q_1 + q_2 + q_3 + \ldots + q_m = 1, \\
r_1 + r_2 + r_3 + \ldots + r_n = 1, \\
\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots
\end{cases} \tag{3}$$

**[p. 179]** It will be easy for us to find, with the help of equations (1), (2) and (3), to what
the sum of all the values of the expression

$$(x_\lambda + y_\mu + z_\nu + \ldots - a - b - c - \ldots)^2 p_\lambda q_\mu r_\nu \ldots$$

reduces, if one successively sets therein

$$\lambda = 1, 2, 3, \ldots, l, \quad \mu = 1, 2, 3, \ldots, m, \quad \nu + 1, 2, 3, \ldots, n\ldots$$

[Translator's note: printed $\nu + 1, 2, 3, \ldots, n\ldots$; it should read
$\nu = 1, 2, 3, \ldots, n, \ldots$, as on p. 181.]

Indeed, this expression when expanded gives us

$$\begin{aligned}
&p_\lambda q_\mu r_\nu \ldots x_\lambda^2 + p_\lambda q_\mu r_\nu \ldots y_\mu^2 + p_\lambda q_\mu r_\nu \ldots z_\nu^2 + \ldots \\
&\quad + 2 p_\lambda q_\mu r_\nu \ldots x_\lambda y_\mu + 2 p_\lambda q_\mu r_\nu \ldots x_\lambda z_\nu + 2 p_\lambda q_\mu r_\nu \ldots y_\mu z_\nu + \ldots \\
&\quad - 2(a + b + c + \ldots) p_\lambda q_\mu r_\nu \ldots x_\lambda - 2(a + b + c + \ldots) p_\lambda q_\mu r_\nu \ldots y_\mu \\
&\quad - 2(a + b + c + \ldots) p_\lambda q_\mu r_\nu \ldots z_\nu - \ldots \\
&\quad + (a + b + c + \ldots)^2 p_\lambda q_\mu r_\nu \ldots.
\end{aligned}$$

Giving $\lambda$ in this expression all values from $\lambda = 1$ up to $\lambda = l$, and summing
the results of these substitutions, we obtain the following sum:

$$\begin{aligned}
&q_\mu r_\nu \ldots (p_1 x_1^2 + p_2 x_2^2 + p_3 x_3^2 + \ldots + p_l x_l^2) \\
&\quad + (p_1 + p_2 + p_3 + \ldots + p_l) q_\mu r_\nu \ldots y_\mu^2 \\
&\quad + (p_1 + p_2 + p_3 + \ldots + p_l) q_\mu r_\nu \ldots z_\nu^2 \\
&\quad + 2(p_1 x_1 + p_2 x_2 + p_3 x_3 + \ldots + p_l x_l) q_\mu r_\nu \ldots y_\mu \\
&\quad + 2(p_1 x_1 + p_2 x_2 + p_3 x_3 + \ldots + p_l x_l) q_\mu r_\nu \ldots z_\nu \\
&\quad + 2(p_1 + p_2 + p_3 + \ldots + p_l) q_\mu r_\nu \ldots y_\mu z_\nu \\
&\quad + \ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots\ldots \\
&\quad - 2(a + b + c + \ldots)(p_1 x_1 + p_2 x_2 + p_3 x_3 + \ldots + p_l x_l) q_\mu r_\nu \ldots \\
&\quad - 2(a + b + c + \ldots)(p_1 + p_2 + p_3 + \ldots + p_l) q_\mu r_\nu \ldots y_\mu \\
&\quad - 2(a + b + c + \ldots)(p_1 + p_2 + p_3 + \ldots + p_l) q_\mu r_\nu \ldots z_\nu - \ldots \\
&\quad + (a + b + c + \ldots)^2 (p_1 + p_2 + p_3 + \ldots + p_l) q_\mu r_\nu \ldots.
\end{aligned}$$

If, by virtue of equations (1), (2) and (3), we put in place **[p. 180]** of the sums

$$\begin{aligned}
&p_1 x_1 + p_2 x_2 + p_3 x_3 + \ldots + p_l x_l, \\
&p_1 x_1^2 + p_2 x_2^2 + p_3 x_3^2 + \ldots + p_l x_l^2,
\end{aligned}$$

and

$$p_1 + p_2 + p_3 + \ldots + p_l,$$

their values $a$, $a_1$ and $1$, we shall obtain the following formula:

$$\begin{aligned}
&a_1 q_\mu r_\nu \ldots + q_\mu r_\nu \ldots y_\mu^2 + q_\mu r_\nu \ldots z_\nu^2 + \ldots \\
&\quad + 2 a q_\mu r_\nu \ldots y_\mu + 2 a q_\mu r_\nu \ldots z_\nu + 2 q_\mu r_\nu \ldots y_\mu z_\nu + \ldots \\
&\quad - 2(a + b + c \ldots) a q_\mu r_\nu \ldots - 2(a + b + c \ldots) q_\mu r_\nu \ldots z_\nu - \ldots \\
&\quad + (a + b + c \ldots)^2 q_\mu r_\nu \ldots.
\end{aligned}$$

[Translator's note: the term $-2(a + b + c + \ldots) q_\mu r_\nu \ldots y_\mu$ is omitted in line 3
of the printed formula; its summed counterpart $-2(a + b + c + \ldots) b r_\nu \ldots$ reappears in
the next display.]

Let us give $\mu$ in this formula the values

$$\mu = 1, 2, 3, \ldots, m,$$

then sum the expressions resulting from these substitutions, and replace the sums

$$\begin{aligned}
&q_1 y_1 + q_2 y_2 + q_3 y_3 + \ldots + q_m y_m, \\
&q_1 y_1^2 + q_2 y_2^2 + q_3 y_3^2 + \ldots + q_m y_m^2, \\
&q_1 + q_2 + q_3 + \ldots + q_m,
\end{aligned}$$

by their values $b$, $b_1$ and $1$ drawn from equations (1), (2) and (3); we shall obtain the
following expression:

$$\begin{aligned}
&a_1 r_\nu \ldots + b_1 r_\nu \ldots + r_\nu \ldots z_\nu^2 + \ldots \\
&\quad + 2 a b r_\nu \ldots + 2 a r_\nu \ldots z_\nu + 2 b r_\nu \ldots z_\nu + \ldots \\
&\quad - 2(a + b + c + \ldots) a r_\nu \ldots - 2(a + b + c + \ldots) b r_\nu \ldots \\
&\quad - 2(a + b + c + \ldots) r_\nu \ldots z_\nu - \ldots + (a + b + c \ldots)^2 r_\nu \ldots.
\end{aligned}$$

Treating $\nu \ldots$ in the same manner, we shall see that the sum of all the values of the
expression

$$(x_\lambda + y_\mu + z_\nu + \ldots - a - b - c - \ldots)^2 p_\lambda q_\mu r_\nu \ldots,$$

**[p. 181]** which one obtains by setting

$$\lambda = 1, 2, 3, \ldots, l, \quad \mu = 1, 2, 3, \ldots, m, \quad \nu = 1, 2, 3, \ldots, n, \ldots,$$

will be equal to

$$\begin{aligned}
&a_1 + b_1 + c_1 + \ldots + 2ab + 2ac + 2bc + \ldots - 2(a + b + c \ldots) a \\
&\quad - 2(a + b + c \ldots) b - 2(a + b + c \ldots) c - \ldots + (a + b + c \ldots)^2.
\end{aligned}$$

This expression when expanded reduces to

$$a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 \ldots.$$

Whence we conclude that the sum of the values of the expression

$$\frac{(x_\lambda + y_\mu + z_\nu + \ldots - a - b - c - \ldots)^2}{\alpha^2(a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots)} p_\lambda q_\mu r_\nu \ldots,$$

which one obtains by setting

$$\lambda = 1, 2, 3, \ldots, l, \quad \mu = 1, 2, 3, \ldots, m, \quad \nu = 1, 2, 3, \ldots, n, \ldots,$$

will be equal to $\dfrac{1}{\alpha^2}$. Now, it is evident that by discarding from this sum all the
terms in which the factor

$$\frac{(x_\lambda + y_\mu + z_\nu + \ldots - a - b - c - \ldots)^2}{\alpha^2(a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots)}$$

is less than $1$, and replacing it by unity wherever it is greater than $1$, we diminish this sum,
and it will be less than $\dfrac{1}{\alpha^2}$. But this sum, thus reduced, will be formed only of
the products $p_\lambda q_\mu r_\nu \ldots$, corresponding to the values of
$x_\lambda, y_\mu, z_\nu, \ldots$, for which the expression

$$\frac{(x_\lambda + y_\mu + z_\nu + \ldots - a - b - c - \ldots)^2}{\alpha^2(a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots)} > 1, \tag{4}$$

**[p. 182]** and it will evidently represent the probability that $x, y, z \ldots$ have values
which satisfy condition (4).

This same probability may be replaced by the difference $1 - P$, if we denote by $P$ the
probability that the values of $x, y, z \ldots$ do not satisfy condition (4), or, what is the same
thing, that these quantities have values for which the ratio

$$\frac{(x + y + z + \ldots - a - b - c - \ldots)^2}{\alpha^2(a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots)}$$

is not $> 1$; and consequently, that the sum $x + y + z \ldots$ remains comprised between the
limits

$$a + b + c + \ldots + \alpha\sqrt{a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots}$$

and

$$a + b + c + \ldots - a\sqrt{a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots}.$$

[Translator's note: the coefficient before the square root in the second limit is printed as italic
$a$ rather than $\alpha$; it should read $\alpha$, as in the theorem statement on p. 177 and the
display below.]

Whence it is evident that the probability $P$ must satisfy the inequality

$$1 - P < \frac{1}{\alpha^2},$$

which gives us

$$P > 1 - \frac{1}{\alpha^2},$$

which was to be proved.

Let $N$ be the number of quantities $x, y, z, \ldots$; if in the theorem just proved one sets

$$\alpha = \frac{\sqrt{N}}{t},$$

and divides by $N$ the sum $x + y + z + \ldots$ and its limits

$$a + b + c + \ldots + \alpha\sqrt{a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots},$$

and

$$a + b + c + \ldots - \alpha\sqrt{a_1 + b_1 + c_1 + \ldots - a^2 - b^2 - c^2 - \ldots},$$

one obtains the following theorem concerning mean values.

**[p. 183]**

THEOREM. — *If the mathematical expectations of the quantities $x, y, z, \ldots$ and
$x^2, y^2, z^2, \ldots$ are respectively $a, b, c, \ldots, a_1, b_1, c_1, \ldots$, the probability
that the difference between the arithmetic mean of the $N$ quantities $x, y, z \ldots$, and the
arithmetic mean of the mathematical expectations of these quantities will not exceed
$\dfrac{1}{t}\sqrt{\dfrac{a_1 + b_1 + c_1 + \ldots}{N} - \dfrac{a^2 + b^2 + c^2 + \ldots}{N}}$
will always be greater than $1 - \dfrac{t^2}{N}$ whatever $t$ may be.*

Since the fractions $\dfrac{a_1 + b_1 + c_1 + \ldots}{N}$ and
$\dfrac{a^2 + b^2 + c^2 + \ldots}{N}$ express the means of the quantities $a_1, b_1, c_1, \ldots$
and $a_1^2, b_1^2, c_1^2 \ldots$ [Translator's note: printed $a_1^2, b_1^2, c_1^2 \ldots$; it
should read $a^2, b^2, c^2, \ldots$.], whenever the mathematical expectations
$a, b, c, \ldots, a_1, b_1, c_1, \ldots$ do not exceed a certain finite limit, the expression

$$\sqrt{\frac{a_1 + b_1 + c_1 + \ldots}{N} - \frac{a^2 + b^2 + c^2 + \ldots}{N}}$$

will also have a finite value, however large the number $N$ may be, and consequently it lies in
our power to make the value of

$$\frac{1}{t}\sqrt{\frac{a_1 + b_1 + c_1 + \ldots}{N} - \frac{a^2 + b^2 + c^2 + \ldots}{N}},$$

as small as one wishes, by assigning to $t$ a sufficiently large value. Now, since, whatever $t$
may be, increasing the number $N$ to infinity makes the fraction $\dfrac{t^2}{N}$ zero, we
conclude, by virtue of the preceding theorem:

THEOREM. — *If the mathematical expectations of the quantities $U_1, U_2, U_3, \ldots$ and of
their squares $U_1^2, U_2^2, U_3^2, \ldots$, do not exceed some finite limit, the probability that
the difference between the arithmetic mean of a number $N$ of these quantities, and the arithmetic
mean of their mathematical expectations, will be less than a given quantity, reduces to unity when
$N$ becomes infinite.*

In the particular hypothesis that the quantities $U_1, U_2, U_3, \ldots$ reduce to unity or to
zero, according as an event $E$ does or does not take place in the $1\text{st}, 2\text{nd},
3\text{rd}, \ldots, N\text{th}$ trial, we shall remark that the **[p. 184]** sum
$U_1 + U_2 + U_3 + \ldots + U_N$ will give the number of repetitions of the event $E$ in $N$
trials, and the arithmetic mean

$$\frac{U_1 + U_2 + U_3 + \ldots + U_N}{N}$$

will represent the ratio of the number of *repetitions* of the event $E$ to the number of
*trials*. To apply our last theorem to this case, let us denote by $P_1, P_2, P_3, \ldots, P_N$
the probabilities of the event $E$, in the $1\text{st}, 2\text{nd}, 3\text{rd}, \ldots, N\text{th}$
trial; the mathematical expectations of the quantities $U_1 + U_2 + U_3 + \ldots + U_N$
[Translator's note: printed with plus signs; it should read $U_1, U_2, U_3, \ldots, U_N$.] and of
their squares

$$U_1^2, \quad U_2^2, \quad U_3^2 \ldots, \quad U_N^2$$

will be expressed, according to our notation, by

$$\begin{aligned}
&P_1 1 + (1 - P_1) 0, \quad P_2 1 + (1 - P_2) 0, \quad P_3 1 + (1 - P_3) 0, \ldots, \\
&P_1 1^2 + (1 - P_1) 0^2, \quad P_2 1^2 + (1 - P_2) 0^2, \quad P_3 1^2 + (1 - P_3) 0^2, \ldots.
\end{aligned}$$

Whence one sees that these mathematical expectations are $P_1, P_2, P_3, \ldots$, and that the
arithmetic mean of the first $N$ expectations is

$$\frac{P_1 + P_2 + P_3 + \ldots + P_N}{N},$$

that is to say the arithmetic mean of the probabilities $P_1, P_2, P_3, \ldots, P_N$.

In consequence of this, and by virtue of the preceding theorem, we arrive at the following
conclusion:

*When the number of trials becomes infinite, one obtains a probability, as close as one wishes to
unity, that the difference between the arithmetic mean of the probabilities of this event during
these trials, and the ratio of the number of repetitions of this event to the total number of
trials, is less than any given quantity.*

In the particular case where the probability of the event remains the same during all the trials,
we have Bernoulli's theorem.
