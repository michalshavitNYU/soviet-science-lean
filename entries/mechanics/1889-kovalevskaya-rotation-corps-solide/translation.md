<!-- AI-drafted partial translation (§1–§2, pp. 177–191) from the French; section, equation, and footnote numbers follow the original. -->

*Translated from the French original in* Acta Mathematica *12 (1889), 177–232
([doi:10.1007/BF02592182](https://doi.org/10.1007/BF02592182)), read from the page images of the
published scan (pp. 177–191, covering §1 and §2 in full; §3 and the remaining sections of the
memoir, pp. 191–232, are not yet translated). Draft translation by Gemini (AI), not yet checked by
a second reader. Apparent misprints are kept as printed and flagged in [square-bracketed
translator's notes].*

[p. 177]

**ON THE PROBLEM OF THE ROTATION OF A SOLID BODY ABOUT A FIXED POINT** $^{1}$

by **SOPHIE KOWALEVSKI**, *in Stockholm*.

---

### § 1.

The problem of the rotation of a heavy solid body about a fixed point can be reduced, as is well
known, to the integration of the following system of differential equations:

$$\begin{aligned}
A\frac{dp}{dt} &= (B - C)qr + Mg(y_0 \gamma'' - z_0 \gamma'), & \frac{d\gamma}{dt} &= r\gamma' - q\gamma'', \\
B\frac{dq}{dt} &= (C - A)rp + Mg(z_0 \gamma - x_0 \gamma''), & \frac{d\gamma'}{dt} &= p\gamma'' - r\gamma, \\
C\frac{dr}{dt} &= (A - B)pq + Mg(x_0 \gamma' - y_0 \gamma), & \frac{d\gamma''}{dt} &= q\gamma - p\gamma'.
\end{aligned} \tag{1}$$

The constants $A, B, C, Mg, x_0, y_0, z_0$ that appear in these equations have the following
meaning:

$A, B, C$ are the principal axes of the ellipsoid of inertia of the body considered, relative to
the fixed point; [Translator's note: in modern terminology, the principal moments of inertia.]

$M$ is the mass of the body;

$g$ the intensity of the force of gravity;

[p. 178]

$x_0, y_0, z_0$ the coordinates of the centre of gravity of the body considered in a coordinate
system whose origin is at the fixed point and whose direction coincides with that of the principal
axes of the ellipsoid of inertia.

Up to the present, one had succeeded in integrating these equations only in two particular cases:

1) The case of **Poisson** (or of **Euler**), where one has $x_0 = y_0 = z_0 = 0$,
2) The case of **Lagrange**, where one has $A = B$, $x_0 = y_0 = 0$.

In these two cases the integration is carried out with the aid of the functions $\vartheta(u)$
whose argument is an entire linear function of time.

The six quantities $p, q, r, \gamma, \gamma', \gamma''$ are in these two cases single-valued
[*uniformes*] functions of time, having no singularities other than poles for all finite values of
the variable.

Do the integrals of the differential equations considered preserve this property in the general
case?

If this were so, it would have to be possible to integrate these differential equations by means
of series of the form

$$\begin{aligned}
p &= t^{-n_1}(p_0 + p_1 t + p_2 t^2 + \dots), \\
q &= t^{-n_2}(q_0 + q_1 t + q_2 t^2 + \dots), \\
r &= t^{-n_3}(r_0 + r_1 t + r_2 t^2 + \dots), \\
\gamma &= t^{-m_1}(f_0 + f_1 t + f_2 t^2 + \dots), \\
\gamma' &= t^{-m_2}(g_0 + g_1 t + g_2 t^2 + \dots), \\
\gamma'' &= t^{-m_3}(h_0 + h_1 t + h_2 t^2 + \dots),
\end{aligned} \tag{2}$$

where $n_1, n_2, n_3, m_1, m_2, m_3$ denote positive integers, and these series, in order to be
able to represent the general system of integrals of the differential equations considered, would
have to contain *five* arbitrary constants.

We must therefore examine whether such an integration is possible.

One easily verifies, by comparing the exponents of the leading terms on the left-hand sides and on
the right-hand sides of the equations considered, that one must have

$$n_1 = n_2 = n_3 = 1, \qquad m_1 = m_2 = m_3 = 2.$$

[p. 179]

One then finds, setting for brevity

$$A_1 = B - C, \qquad B_1 = C - A, \qquad C_1 = A - B$$

and supposing the unit of length chosen so that $Mg = 1$, that the coefficients $p_0, q_0, r_0$
[and $f_0, g_0, h_0$] must satisfy the following equations:

$$\begin{aligned}
-A p_0 &= A_1 q_0 r_0 + y_0 h_0 - z_0 g_0, & -2 f_0 &= r_0 g_0 - q_0 h_0, \\
-B q_0 &= B_1 r_0 p_0 + z_0 f_0 - x_0 h_0, & -2 g_0 &= p_0 h_0 - r_0 f_0, \\
-C r_0 &= C_1 p_0 q_0 + x_0 g_0 - y_0 f_0, & -2 h_0 &= q_0 f_0 - p_0 g_0.
\end{aligned} \tag{3}$$

In order that the last three of these equations may be satisfied by values of $f_0, g_0, h_0$
different from zero, the determinant

$$\begin{vmatrix}
2 & r_0 & -q_0 \\
-r_0 & 2 & p_0 \\
q_0 & -p_0 & 2
\end{vmatrix} = 2(4 + p_0^2 + q_0^2 + r_0^2)$$

must vanish.

If one adds the first three of equations (3) after multiplying them respectively by
$A p_0, B q_0, C r_0$, one finds

$$A^2 p_0^2 + B^2 q_0^2 + C^2 r_0^2 = x_0(B q_0 h_0 - C r_0 g_0) + y_0(C r_0 f_0 - A p_0 h_0) + z_0(A p_0 g_0 - A q_0 f_0); \tag{4}$$

[Translator's note: the last term is printed $z_0(A p_0 g_0 - A q_0 f_0)$; it should read
$z_0(A p_0 g_0 - B q_0 f_0)$, as in the third line of (5) immediately below.]

but from the last three of equations (3) it follows that

$$\begin{aligned}
2(B q_0 h_0 - C r_0 g_0) &= p_0(A p_0 f_0 + B q_0 g_0 + C r_0 h_0) - f_0(A p_0^2 + B q_0^2 + C r_0^2), \\
2(C r_0 f_0 - A p_0 h_0) &= q_0(A p_0 f_0 + B q_0 g_0 + C r_0 h_0) - g_0(A p_0^2 + B q_0^2 + C r_0^2), \\
2(A p_0 g_0 - B q_0 f_0) &= r_0(A p_0 f_0 + B q_0 g_0 + C r_0 h_0) - h_0(A p_0^2 + B q_0^2 + C r_0^2).
\end{aligned} \tag{5}$$

Since the six quantities $p, q, r, \gamma, \gamma', \gamma''$ must satisfy the two algebraic
relations

$$\begin{aligned}
A p^2 + B q^2 + C r^2 &= 2(x_0 \gamma + y_0 \gamma' + z_0 \gamma'') + l_1, \\
A x_0 p + B y_0 q + C z_0 r &= l,
\end{aligned}$$

[Translator's note: the second equation is printed $A x_0 p + B y_0 q + C z_0 r = l$; this is a
misprint for the area integral $A p \gamma + B q \gamma' + C r \gamma'' = l$, which immediately
yields the leading-order relation $A p_0 f_0 + B q_0 g_0 + C r_0 h_0 = 0$ on the next page.]

[p. 180]

$l$ and $l_1$ denoting constants of integration, one must have

$$\begin{aligned}
A p_0 f_0 + B q_0 g_0 + C r_0 h_0 &= 0, \\
x_0 f_0 + y_0 g_0 + z_0 h_0 &= \frac{1}{2}(A p_0^2 + B q_0^2 + C r_0^2).
\end{aligned}$$

It therefore follows from equations (4) and (5) that

$$A^2 p_0^2 + B^2 q_0^2 + C^2 r_0^2 = -\frac{1}{4}(A p_0^2 + B q_0^2 + C r_0^2)^2.$$

We must now distinguish two cases.

*1st case.* Suppose that none of the quantities

$$A_1 = B - C, \qquad B_1 = C - A, \qquad C_1 = A - B$$

is zero. If one then sets

$$\begin{aligned}
\frac{1}{2}(p_0^2 + q_0^2 + r_0^2) &= \lambda_0, \\
\frac{1}{2}(A p_0^2 + B q_0^2 + C r_0^2) &= \lambda, \\
\frac{1}{2}(A^2 p_0^2 + B^2 q_0^2 + C^2 r_0^2) &= \lambda_1,
\end{aligned}$$

one has

$$\begin{aligned}
\frac{1}{2} p_0^2 &= -\frac{B C \lambda_0 - (B + C)\lambda + \lambda_1}{B_1 C_1}, \\
\frac{1}{2} q_0^2 &= -\frac{C A \lambda_0 - (C + A)\lambda + \lambda_1}{C_1 A_1}, \\
\frac{1}{2} r_0^2 &= -\frac{A B \lambda_0 - (A + B)\lambda + \lambda_1}{A_1 B_1}.
\end{aligned}$$

Now we have found

$$\lambda_0 = -2, \qquad \lambda_1 = -\frac{1}{2}\lambda^2.$$

[p. 181]

One therefore has

$$\begin{aligned}
p_0^2 &= \frac{4 B C + 2(B + C)\lambda + \lambda^2}{B_1 C_1} = \frac{(2B + \lambda)(2C + \lambda)}{B_1 C_1}, \\
q_0^2 &= \frac{4 C A + 2(C + A)\lambda + \lambda^2}{C_1 A_1} = \frac{(2C + \lambda)(2A + \lambda)}{C_1 A_1}, \\
r_0^2 &= \frac{4 A B + 2(A + B)\lambda + \lambda^2}{A_1 B_1} = \frac{(2A + \lambda)(2B + \lambda)}{A_1 B_1}.
\end{aligned} \tag{6}$$

If one adds the first three of equations (3) after multiplying them respectively by
$x_0, y_0, z_0$, one finds

$$x_0(A p_0 + A_1 q_0 r_0) + y_0(B q_0 + B_1 r_0 p_0) + z_0(C r_0 + C_1 p_0 q_0) = 0. \tag{7}$$

This equation serves to determine the quantity $\lambda$.

The three quantities $f_0, g_0, h_0$ must satisfy the following three equations:

$$\begin{aligned}
p_0 f_0 + q_0 g_0 + r_0 h_0 &= 0, \\
A p_0 f_0 + B q_0 g_0 + C r_0 h_0 &= 0, \\
x_0 f_0 + y_0 g_0 + z_0 h_0 &= \lambda,
\end{aligned}$$

from which one deduces, setting

$$\mu = -(A_1 x_0 q_0 r_0 + B_1 y_0 r_0 p_0 + C_1 z_0 p_0 q_0) = A x_0 p_0 + B y_0 q_0 + C z_0 r_0,$$

$$\begin{aligned}
f_0 &= -A_1 q_0 r_0 \frac{\lambda}{\mu}, \\
g_0 &= -B_1 r_0 p_0 \frac{\lambda}{\mu}, \\
h_0 &= -C_1 p_0 q_0 \frac{\lambda}{\mu}.
\end{aligned} \tag{8}$$

Equations (6) and (7) determine the quantities $p_0, q_0, r_0$ up to sign.

If one sets

$$a = \sqrt{\frac{2A + \lambda}{A_1}}, \qquad b = \sqrt{\frac{2B + \lambda}{B_1}}, \qquad c = \sqrt{\frac{2C + \lambda}{C_1}}$$

[p. 182]

fixing the sign of the quantities $a, b, c$ arbitrarily, one finds that in order to satisfy all of
equations (3) one must put

$$\begin{aligned}
p_0 &= b c, \\
q_0 &= c a, \\
r_0 &= -a b.
\end{aligned}$$

Equation (7) can therefore be written in the following way:

$$x_0(A + \lambda)p_0 + y_0(B + \lambda)q_0 + z_0(C + \lambda)r_0 = 0$$

or else

$$x_0(A + \lambda)b c + y_0(B + \lambda)c a - z_0(C + \lambda)a b = 0.$$

*2nd case.* Suppose now that one of the three quantities $A_1, B_1, C_1$ (for example, $C_1$) is
equal to zero. (In this case one can always also suppose $y_0 = 0$.) In order to satisfy the two
equations

$$\begin{aligned}
A(p_0 f_0 + q_0 g_0) + C r_0 h_0 &= 0, \\
p_0 f_0 + q_0 g_0 + r_0 h_0 &= 0,
\end{aligned}$$

one must necessarily have

$$r_0 h_0 = 0.$$

Equations (3) therefore admit two systems of solutions, which may be written, denoting by
$\varepsilon = \pm 1$:

$$\begin{aligned}
\text{I.} \qquad p_0 &= \varepsilon i \cdot \frac{2C}{A - 2C} \cdot \frac{z_0}{x_0}, & f_0 &= -\frac{2C}{x_0}, \\
q_0 &= \varepsilon i p_0, & g_0 &= -i\varepsilon \frac{2C}{x_0}, \\
r_0 &= 2\varepsilon i, & h_0 &= 0.
\end{aligned}$$

$$\begin{aligned}
\text{II.} \qquad p_0 &= 0, & f_0 &= -\frac{2A}{x_0 - i\varepsilon z_0}, \\
q_0 &= 2\varepsilon i, & g_0 &= 0, \\
r_0 &= 0, & h_0 &= \varepsilon i \frac{2A}{x_0 - i\varepsilon z_0}.
\end{aligned}$$

[p. 183]

Once the coefficients

$$p_0, q_0, r_0, f_0, g_0, h_0$$

have been determined, one obtains the coefficients

$$p_m, q_m, r_m, f_m, g_m, h_m$$

by solving the following system of linear equations:

$$\begin{aligned}
(m - 1)A p_m - A_1(q_0 r_m + r_0 q_m) - z_0 g_m + y_0 h_m &= P_m, \\
(m - 1)B q_m - B_1(r_0 p_m + p_0 r_m) - x_0 h_m + z_0 f_m &= Q_m, \\
(m - 1)C r_m - C_1(p_0 q_m + q_0 p_m) - y_0 f_m + x_0 g_m &= R_m, \\
(m - 2)f_m - r_0 g_m + q_0 h_m - g_0 r_m + h_0 q_m &= F_m, \\
(m - 2)g_m - p_0 h_m + r_0 f_m - h_0 p_m + f_0 r_m &= G_m, \\
(m - 2)h_m - q_0 f_m + p_0 g_m - f_0 q_m + g_0 p_m &= H_m.
\end{aligned}$$

[Translator's note: in the first three equations above, the signs of the $x_0, y_0, z_0$ terms on
the left-hand side are printed as $- z_0 g_m + y_0 h_m$, $- x_0 h_m + z_0 f_m$, and
$- y_0 f_m + x_0 g_m$; moving those terms from the right-hand side of (1) gives the opposite
signs $+ z_0 g_m - y_0 h_m$, $+ x_0 h_m - z_0 f_m$, and $+ y_0 f_m - x_0 g_m$.]

The right-hand sides of these equations are entire functions [polynomials] of the coefficients
$p_\mu, q_\mu, r_\mu, f_\mu, g_\mu, h_\mu$ in which the index $\mu < m$.

In order that the series

$$\begin{aligned}
p &= t^{-1}\sum p_m t^m, & \gamma &= t^{-2}\sum f_m t^n, \\
q &= t^{-1}\sum q_m t^m, & \gamma' &= t^{-2}\sum g_m t^m, \\
r &= t^{-1}\sum r_m t^m, & \gamma'' &= t^{-2}\sum h_m t^m,
\end{aligned}$$

[Translator's note: the exponent in $\gamma = t^{-2}\sum f_m t^n$ is printed $t^n$; it should
read $t^m$.]

should contain the sufficient number of arbitrary constants, the determinant of these linear
equations, which is an entire function [polynomial] of the 6th degree in $m$, must vanish for five
different values of $m$ equal to positive integers. Moreover, the quantities
$P_m, Q_m, R_m, F_m, G_m, H_m$ must be such that the preceding equations are mutually compatible.

In carrying out the calculations I have satisfied myself that these conditions are not fulfilled
in the general case; but that, besides the two cases already known, they are still fulfilled in a
new case, where the constants satisfy the following equations:

$$A = B = 2C, \qquad z_0 = 0.$$

It is this case that I propose to study in the following paragraphs.

---

[p. 184]

### § 2.

In the case that we are going to consider, we have

$$A = B = 2C, \qquad z_0 = 0.$$

By a rotation of the coordinate axes in the $xy$-plane and by a suitable choice of the unit of
length, one can always arrange in this case that one also has

$$y_0 = 0, \qquad C = 1.$$

If I then set

$$c_0 = M g x_0,$$

the differential equations that we have to consider are the following:

$$\begin{cases}
\begin{aligned}
2\frac{dp}{dt} &= qr, & \frac{d\gamma}{dt} &= r\gamma' - q\gamma'', \\
2\frac{dq}{dt} &= -pr - c_0 \gamma'', & \frac{d\gamma'}{dt} &= p\gamma'' - r\gamma, \\
\frac{dr}{dt} &= c_0 \gamma', & \frac{d\gamma''}{dt} &= q\gamma - p\gamma'.
\end{aligned}
\end{cases} \tag{1}$$

The three algebraic integrals of the general case are, in this case:

$$\begin{cases}
\begin{aligned}
2(p^2 + q^2) + r^2 &= 2 c_0 \gamma + 6 l_1, \\
2(p\gamma + q\gamma') + r\gamma'' &= 2 l, \\
\gamma^2 + \gamma'^2 + \gamma''^2 &= 1.
\end{aligned}
\end{cases} \tag{2}$$

Besides these three algebraic integrals one easily finds yet a fourth.

Indeed, we have (setting $i = \sqrt{-1}$),

$$\begin{aligned}
2\frac{d}{dt}(p + qi) &= -ri(p + qi) - c_0 i \gamma'', \\
\frac{d}{dt}(\gamma + \gamma' i) &= -ri(\gamma + \gamma' i) + \gamma'' i(p + qi).
\end{aligned}$$

[p. 185]

Consequently

$$\frac{d}{dt}\{(p + qi)^2 + c_0(\gamma + \gamma' i)\} = -ri\{(p + qi)^2 + c_0(\gamma + \gamma' i)\},$$

and likewise

$$\frac{d}{dt}\{(p - qi)^2 + c_0(\gamma - \gamma' i)\} = ri\{(p - qi)^2 + c_0(\gamma - \gamma' i)\},$$

whence it follows that

$$\frac{d}{dt}\lg\{(p + qi)^2 + c_0(\gamma + i\gamma')\} + \frac{d}{dt}\lg\{(p - qi)^2 + c_0(\gamma - i\gamma')\} = 0,$$

and, on integrating,

$$\{(p + qi)^2 + c_0(\gamma + i\gamma')\}\{(p - qi)^2 + c_0(\gamma - i\gamma')\} = k^2, \tag{3}$$

denoting by $k$ an arbitrary real constant.

Let us set

$$\begin{aligned}
x_1 &= p + qi, & y_1 &= \gamma + \gamma' i, \\
x_2 &= p - qi, & y_2 &= \gamma - \gamma' i,
\end{aligned}$$

$$\begin{aligned}
\xi_1 &= (p + qi)^2 + c_0(\gamma + i\gamma') = x_1^2 + c_0 y_1, \\
\xi_2 &= (p - qi)^2 + c_0(\gamma - i\gamma') = x_2^2 + c_0 y_2.
\end{aligned}$$

Equation (3) is then written

$$\xi_1 \xi_2 = k^2.$$

From equations (2) we obtain the values of $r^2$, $r\gamma''$, $\gamma''^2$ expressed in terms of
$x_1, x_2, \xi_1, \xi_2$:

$$\begin{cases}
\begin{aligned}
r^2 &= 6 l_1 - (x_1 + x_2)^2 + \xi_1 + \xi_2, \\
c_0 r\gamma'' &= 2 l c_0 + x_1 x_2(x_1 + x_2) - x_2 \xi_1 - x_1 \xi_2, \\
c_0^2 \gamma''^2 &= c_0^2 - k^2 - x_1^2 x_2^2 + x_2^2 \xi_1 + x_1^2 \xi_2,
\end{aligned}
\end{cases} \tag{4}$$

[p. 186]

or else, setting

$$\begin{aligned}
\mathfrak{A} &= 6 l_1 - (x_1 + x_2)^2, \\
\mathfrak{B} &= 2 l c_0 + x_1 x_2(x_1 + x_2), \\
\mathfrak{C} &= c_0^2 - k^2 - x_1^2 x_2^2,
\end{aligned}$$

$$\begin{cases}
\begin{aligned}
r^2 &= \mathfrak{A} + \xi_1 + \xi_2, \\
c_0 r\gamma'' &= \mathfrak{B} - x_2 \xi_1 - x_1 \xi_2, \\
c_0^2 \gamma''^2 &= \mathfrak{C} + x_2^2 \xi_1 + x_1^2 \xi_2.
\end{aligned}
\end{cases} \tag{4'}$$

The four quantities $x_1, x_2, \xi_1, \xi_2$ therefore satisfy the following two algebraic
relations:

$$\begin{aligned}
\xi_1 \xi_2 &= k^2, \\
(\mathfrak{A} + \xi_1 + \xi_2)(\mathfrak{C} + x_2^2 \xi_1 + x_1^2 \xi_2) - (\mathfrak{B} - x_2 \xi_1 - x_1 \xi_2)^2 &= 0.
\end{aligned} \tag{5}$$

Let us set

$$\begin{aligned}
R(x_1) &= \mathfrak{A} x_1^2 + 2\mathfrak{B} x_1 + \mathfrak{C} = -x_1^4 + 6 l_1 x_1^2 + 4 l c_0 x_1 + c_0^2 - k^2, \\
R(x_2) &= \mathfrak{A} x_2^2 + 2\mathfrak{B} x_2 + \mathfrak{C} = -x_2^4 + 6 l_1 x_2^2 + 4 l c_0 x_2 + c_0^2 - k^2, \\
R_1(x_1, x_2) &= \mathfrak{A}\mathfrak{C} - \mathfrak{B}^2 = -6 l_1 x_1^2 x_2^2 - (c_0^2 - k^2)(x_1 + x_2)^2 \\
&\quad - 4 l c_0(x_1 + x_2)x_1 x_2 + 6 l_1(c_0^2 - k^2) - 4 l^2 c_0^2.
\end{aligned}$$

[Translator's note: here and throughout §2, Kovalevskaya prints $R_1(x_1 x_2)$ and $R(x_1 x_2)$
without a comma; they denote symmetric polynomials in the two arguments $(x_1, x_2)$, not
functions of the product $x_1 x_2$. We insert the comma for clarity.]

Equations (5), when expanded, then become

$$\begin{aligned}
\xi_1 \xi_2 &= k^2, \\
R(x_2)\xi_1 + R(x_1)\xi_2 + R_1(x_1, x_2) + k^2(x_1 - x_2)^2 &= 0.
\end{aligned} \tag{5'}$$

Let us set furthermore

$$\begin{aligned}
R(x_1, x_2) &= \mathfrak{A} x_1 x_2 + \mathfrak{B}(x_1 + x_2) + \mathfrak{C} = -x_1^2 x_2^2 + 6 l_1 x_1 x_2 \\
&\quad + 2 l c_0(x_1 + x_2) + c_0^2 - k^2;
\end{aligned}$$

we then have the identity

$$R(x_1)R(x_2) - R(x_1, x_2)^2 = (x_1 - x_2)^2 R_1(x_1, x_2). \tag{6}$$

[p. 187]

Let us set:

$$\begin{aligned}
W^2 &= \{R_1(x_1, x_2) + k^2(x_1 - x_2)^2\}^2 - 4 k^2 R(x_1) R(x_2) \\
&= \{R_1(x_1, x_2) + k^2(x_1 - x_2)^2\}^2 - 4 k^2 \{R(x_1, x_2)^2 + (x_1 - x_2)^2 R_1(x_1, x_2)\} \\
&= \{R_1(x_1, x_2) - k^2(x_1 - x_2)^2\}^2 - 4 k^2 R(x_1, x_2)^2 \\
&= \{R_1(x_1, x_2) - k^2(x_1 - x_2)^2 - 2 k R(x_1, x_2)\}\{R_1(x_1, x_2) - k^2(x_1 - x_2)^2 + 2 k R(x_1, x_2)\}.
\end{aligned} \tag{7}$$

Since by identity (6) we have

$$\begin{aligned}
&k^2(x_1 - x_2)^2 + 2 k R(x_1, x_2) - R_1(x_1, x_2) \\
&= \frac{1}{(x_1 - x_2)^2}\{k^2(x_1 - x_2)^4 + 2 k(x_1 - x_2)^2 R(x_1, x_2) + R(x_1, x_2)^2 - R(x_1)R(x_2)\} \\
&= \frac{1}{(x_1 - x_2)^2}\{[k(x_1 - x_2)^2 + R(x_1, x_2)]^2 - R(x_1)R(x_2)\} \\
&= (x_1 - x_2)^2\left\{\frac{R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} + k\right\}\left\{\frac{R(x_1, x_2) + \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} + k\right\},
\end{aligned}$$

and likewise

$$\begin{aligned}
&k^2(x_1 - x_2)^2 - 2 k R(x_1, x_2) - R_1(x_1, x_2) \\
&= (x_1 - x_2)^2\left\{\frac{R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} - k\right\}\left\{\frac{R(x_1, x_2) + \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} - k\right\},
\end{aligned}$$

one can write

$$\begin{aligned}
W^2 &= (x_1 - x_2)^4\left\{\frac{R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} - k\right\}\left\{\frac{R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} + k\right\} \\
&\quad \times \left\{\frac{R(x_1, x_2) + \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} + k\right\}\left\{\frac{R(x_1, x_2) + \sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2} - k\right\},
\end{aligned} \tag{7'}$$

and one then has

$$\begin{cases}
\begin{aligned}
\xi_1 &= -\frac{R_1(x_1, x_2) + k^2(x_1 - x_2)^2 - W}{2 R(x_2)}, \\
\xi_2 &= -\frac{R_1(x_1, x_2) + k^2(x_1 - x_2)^2 + W}{2 R(x_1)}.
\end{aligned}
\end{cases} \tag{8}$$

[p. 188]

In place of the two variables $x_1$ and $x_2$, let us now introduce two new variables $s_1$ and
$s_2$, defined by the equations

$$\begin{cases}
\begin{aligned}
s_1 &= \frac{R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}}{2(x_1 - x_2)^2} + \frac{1}{2} l_1, \\
s_2 &= \frac{R(x_1, x_2) + \sqrt{R(x_1)}\sqrt{R(x_2)}}{2(x_1 - x_2)^2} + \frac{1}{2} l_1;
\end{aligned}
\end{cases} \tag{9}$$

$s_1$ and $s_2$ are, as one sees, the two roots of the algebraic equation of the second degree

$$(x_1 - x_2)^2\left(s - \frac{1}{2} l_1\right)^2 - R(x_1, x_2)\left(s - \frac{1}{2} l_1\right) - \frac{1}{4} R_1(x_1, x_2) = 0.$$

We then have

$$W^2 = (x_1 - x_2)^4 (2 s_1 - l_1 - k)(2 s_1 - l_1 + k)(2 s_2 - l_1 - k)(2 s_2 - l_1 + k);$$

or else, setting

$$k_1 = \frac{l_1 + k}{2}, \qquad k_2 = \frac{l_1 - k}{2},$$

we have

$$W^2 = 16(x_1 - x_2)^4 (s_1 - k_1)(s_2 - k_1)(s_1 - k_2)(s_2 - k_2), \tag{10}$$

$$\begin{cases}
\begin{aligned}
\xi_1 &= \frac{(x_1 - x_2)^2}{R(x_2)}\left\{\left[\sqrt{(s_1 - k_1)(s_2 - k_1)} + \sqrt{(s_1 - k_2)(s_2 - k_2)}\right]^2 - k^2\right\}, \\
\xi_2 &= \frac{(x_1 - x_2)^2}{R(x_1)}\left\{\left[\sqrt{(s_1 - k_1)(s_2 - k_1)} - \sqrt{(s_1 - k_2)(s_2 - k_2)}\right]^2 - k^2\right\}.
\end{aligned}
\end{cases} \tag{11}$$

Let us now establish the differential equations that define these two new variables $s_1$ and
$s_2$ as functions of time.

Setting

$$\begin{aligned}
g_2 &= k^2 - c_0^2 + 3 l_1^2, \\
g_3 &= l_1(k^2 - c_0^2 - l_1^2) + l^2 c_0^2,
\end{aligned} \tag{12}$$

$$S_1 = 4 s_1^3 - g_2 s_1 - g_3, \qquad S_2 = 4 s_2^3 - g_2 s_2 - g_3,$$

[p. 189]

one finds

$$\begin{aligned}
\sqrt{S_1} &= \frac{R(x_1) - \frac{1}{4}(x_1 - x_2)R'(x_1)}{(x_1 - x_2)^3}\sqrt{R(x_2)} - \frac{R(x_2) + \frac{1}{4}(x_1 - x_2)R'(x_2)}{(x_1 - x_2)^3}\sqrt{R(x_1)}, \\
\sqrt{S_2} &= \frac{R(x_1) - \frac{1}{4}(x_1 - x_2)R'(x_1)}{(x_1 - x_2)^3}\sqrt{R(x_2)} + \frac{R(x_2) + \frac{1}{4}(x_1 - x_2)R'(x_2)}{(x_1 - x_2)^3}\sqrt{R(x_1)},
\end{aligned}$$

$$\begin{cases}
\begin{aligned}
\frac{ds_1}{\sqrt{S_1}} &= \frac{dx_1}{\sqrt{R(x_1)}} + \frac{dx_2}{\sqrt{R(x_2)}}, \\
\frac{ds_2}{\sqrt{S_2}} &= -\frac{dx_1}{\sqrt{R(x_1)}} + \frac{dx_2}{\sqrt{R(x_2)}}.
\end{aligned}
\end{cases} \tag{13}$$

From the differential equations (1) it follows, since $x_1 = p + qi$ and $x_2 = p - qi$, that

$$\begin{cases}
\begin{aligned}
2 i \frac{dx_1}{dt} &= r x_1 + c_0 \gamma'', \\
-2 i \frac{dx_2}{dt} &= r x_2 + c_0 \gamma''.
\end{aligned}
\end{cases} \tag{14}$$

Consequently

$$-4\left(\frac{dx_1}{dt}\right)^2 = r^2 x_1^2 + 2 r c_0 \gamma'' x_1 + c_0^2 \gamma''^2$$

or else, writing in place of $r^2$, $c_0 r\gamma''$, $c_0^2 \gamma''^2$ their values defined by
equations (4'),

$$\begin{aligned}
-4\left(\frac{dx_1}{dt}\right)^2 &= x_1^2(\mathfrak{A} + \xi_1 + \xi_2) + 2 x_1(\mathfrak{B} - x_2 \xi_1 - x_1 \xi_2) + \mathfrak{C} + x_2^2 \xi_1 + x_1^2 \xi_2 \\
&= R(x_1) + (x_1 - x_2)^2 \xi_1.
\end{aligned}$$

In the same way one finds

$$-4\left(\frac{dx_2}{dt}\right)^2 = R(x_2) + (x_1 - x_2)^2 \xi_2$$

and

$$\begin{aligned}
4 \frac{dx_1}{dt}\cdot\frac{dx_2}{dt} &= r^2 x_1 x_2 + r c_0 \gamma''(x_1 + x_2) + c_0^2 \gamma''^2 \\
&= x_1 x_2(\mathfrak{A} + \xi_1 + \xi_2) + (x_1 + x_2)(\mathfrak{B} - x_2 \xi_1 - x_1 \xi_2) + \mathfrak{C} + x_2^2 \xi_1 + x_1^2 \xi_2 \\
&= R(x_1, x_2).
\end{aligned}$$

[p. 190]

Squaring both sides of the first of equations (13), one finds

$$\begin{aligned}
-4\cdot\frac{1}{S_1}\left(\frac{ds_1}{dt}\right)^2 &= -\frac{4}{R(x_1)}\left(\frac{dx_1}{dt}\right)^2 - \frac{4}{R(x_2)}\left(\frac{dx_2}{dt}\right)^2 - \frac{8}{\sqrt{R(x_1)}\sqrt{R(x_2)}}\frac{dx_1}{dt}\frac{dx_2}{dt} \\
&= 2 + (x_1 - x_2)^2\left(\frac{\xi_1}{R(x_1)} + \frac{\xi_2}{R(x_2)}\right) - 2\frac{R(x_1, x_2)}{\sqrt{R(x_1)}\sqrt{R(x_2)}},
\end{aligned}$$

or else, by virtue of equations (5'),

$$\begin{aligned}
-4\left(\frac{1}{\sqrt{S_1}}\frac{ds_1}{dt}\right)^2 &= 2 - \frac{(x_1 - x_2)^2}{R(x_1)\cdot R(x_2)}\{R_1(x_1, x_2) + k^2(x_1 - x_2)^2\} - \frac{2 R(x_1, x_2)}{\sqrt{R(x_1)}\cdot\sqrt{R(x_2)}} \\
&= \frac{R(x_1)\cdot R(x_2) + R(x_1, x_2)^2 - 2 R(x_1, x_2)\sqrt{R(x_1)}\sqrt{R(x_2)} - k^2(x_1 - x_2)^4}{R(x_1)R(x_2)} \\
&= \frac{(x_1 - x_2)^4}{R(x_1)\cdot R(x_2)}\left\{\frac{\left[R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}\right]^2}{(x_1 - x_2)^4} - k^2\right\} \\
&= 4\frac{(x_1 - x_2)^4}{R(x_1)R(x_2)}\left(\frac{R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}}{2(x_1 - x_2)^2} - \frac{1}{2} k\right)\left(\frac{R(x_1, x_2) - \sqrt{R(x_1)}\sqrt{R(x_2)}}{2(x_1 - x_2)^2} + \frac{1}{2} k\right) \\
&= 4\frac{(x_1 - x_2)^4}{R(x_1)\cdot R(x_2)}(s_1 - k_1)(s_1 - k_2).
\end{aligned}$$

But we have

$$s_2 - s_1 = \frac{\sqrt{R(x_1)}\sqrt{R(x_2)}}{(x_1 - x_2)^2}.$$

Consequently

$$-\frac{1}{S_1}\left(\frac{ds_1}{dt}\right)^2 = \frac{(s_1 - k_1)(s_1 - k_2)}{(s_1 - s_2)^2}.$$

Let us set

$$R_1(s) = -S(s - k_1)(s - k_2) = -4(s - e_1)(s - e_2)(s - e_3)(s - k_1)(s - k_2);$$

[Translator's note: here $R_1(s)$ denotes a univariate polynomial of degree five, reusing the
letter $R_1$ from the bivariate polynomial $R_1(x_1, x_2)$ on p. 186; $S = 4 s^3 - g_2 s - g_3 =
4(s - e_1)(s - e_2)(s - e_3)$.]

we then have

$$\frac{ds_1}{\sqrt{R_1(s_1)}} = \frac{dt}{s_1 - s_2}.$$

[p. 191]

One finds in altogether the same manner

$$\frac{ds_2}{\sqrt{R_1(s_2)}} = \frac{dt}{s_2 - s_1}.$$

Whence it follows that

$$\begin{aligned}
0 &= \frac{ds_1}{\sqrt{R_1(s_1)}} + \frac{ds_2}{\sqrt{R_1(s_2)}}, \\
dt &= \frac{s_1 ds_1}{\sqrt{R_1(s_1)}} + \frac{s_2 ds_2}{\sqrt{R_1(s_2)}}.
\end{aligned} \tag{15}$$

Since $R_1(s)$ is a polynomial of the fifth degree, and the roots of the equation $R_1(s) = 0$ are
all distinct from one another, the differential equations (15) lead us to ultraelliptic functions,
or in other words, to the functions of M. **Rosenhain**.

Let us first seek the expressions of the six quantities $p, q, r, \gamma, \gamma', \gamma''$
expressed by means of the two quantities $s_1$ and $s_2$. We shall arrive at them with the aid of
formulas which I borrow from an unpublished course of M. **Weierstrass** on elliptic functions,
and part of which are also found developed in the *Traité des fonctions elliptiques* etc. of M.
**Halphen** and in the *Formeln und Lehrsätze* etc. of M. **Schwartz**. [Translator's note: H. A.
Schwarz.]

*[End of §2. Sections §3 and following (pp. 191–232), which carry out the explicit integration of
(15) in terms of Weierstrass elliptic functions and Rosenhain two-variable theta functions, are
not yet translated.]*

---

$^{1}$ This memoir is the summary of a work to which the Académie des Sciences of Paris, at its
solemn session of 24 December 1888, awarded the Prix Bordin, raised from 3000 to 5000 francs.
