<!-- AI-drafted translation from the French; section, equation, and footnote numbers follow the original. -->

*Translated from the French original in* Journal de Mathématiques Pures et Appliquées, *5e série, tome 3 (1897), pp. 81–94, read from the page images of the [NUMDAM / Gallica scan](https://www.numdam.org/item/JMPA_1897_5_3__81_0/). Draft translation by Antigravity (AI), not yet checked by a second reader. Apparent misprints are kept as printed and flagged in [square-bracketed translator's notes]. Page breaks of the original are marked `[p. 81]`–`[p. 94]`.*

[p. 81]

# *On the instability of equilibrium in certain cases where the force function is not a maximum;*

**By M. A. Liapounoff.**

---

**1.** It is well known that the equilibrium position of a material system is stable if, in that position, the force function [*fonction de forces*, i.e., the negative potential energy] is a maximum. As for equilibrium positions for which this latter condition is not fulfilled, they are often characterized as unstable, although their instability has never been proved in a general manner. However, for a fairly wide class of cases, it can be proved easily, as I showed in my Work entitled *Le problème général de la stabilité du mouvement* (Kharkow, 1892), where I demonstrated that, for the ordinary cases of non-existence of a maximum, the proposition of the instability of equilibrium is merely a corollary of a general theorem to which I had already called attention in my Memoir *Sur les mouvements permanents d'un corps solide dans un liquide* (*Communications de la Société mathématique de Kharkow*, 2e série, t. I, 1888).

In this Note, I propose to set forth my analysis insofar as it relates to the theorem on the instability of equilibrium; but to do so I am obliged to recall some general considerations.

[p. 82]

**2.** Let a system of differential equations be given:

$$\frac{dx_1}{dt} = X_1, \qquad \frac{dx_2}{dt} = X_2, \qquad \dots, \qquad \frac{dx_n}{dt} = X_n, \tag{1}$$

where $X_1, X_2, \dots, X_n$ are given functions of the variables $x_1, x_2, \dots, x_n$, functions which we shall assume to be holomorphic—that is, representable by power series in the $x_i$ as long as the moduli of these variables do not exceed a certain bound. We shall assume, moreover, that these functions all vanish for

$$x_1 = x_2 = \dots = x_n = 0,$$

and we shall set

$$X_i = p_{i1} x_1 + p_{i2} x_2 + \dots + p_{in} x_n + R_i \qquad (i = 1, 2, \dots, n),$$

where $R_i$ contains, in its expansion, only terms of the second and higher degrees.

The $p_{ij}$, as well as the coefficients of the expansions of the $R_i$, will be assumed to be real constants.

Every solution of equations (1) will be defined by the initial values of the variables $x_1, x_2, \dots, x_n$, which we shall call $a_1, a_2, \dots, a_n$. In view of the problems of Mechanics, we shall consider these solutions only for real values of $t$ greater than its initial value, for which we shall take the value zero.

Equations (1) always admit the solution

$$x_1 = 0, \qquad x_2 = 0, \qquad \dots, \qquad x_n = 0.$$

We shall say that this is a *stable solution* if, for every positive number $l$, however small it may be, one can assign another positive number $\varepsilon$ such that one has

$$|x_1| < l, \qquad |x_2| < l, \qquad \dots, \qquad |x_n| < l$$

for all positive values of $t$, as soon as one takes for $a_1, a_2, \dots, a_n$

[p. 83]

any real values satisfying the inequalities

$$|a_1| < \varepsilon, \qquad |a_2| < \varepsilon, \qquad \dots, \qquad |a_n| < \varepsilon.$$

If, on the contrary, one can assign a fixed number $l$ different from zero such that, however small the positive number $\varepsilon$ may be, one can always find real values of $a_1, a_2, \dots, a_n$ satisfying the inequalities

$$|a_1| < \varepsilon, \qquad |a_2| < \varepsilon, \qquad \dots, \qquad |a_n| < \varepsilon$$

and leading, for some positive value of $t$, to at least one of the equalities of the form

$$|x_i| = l,$$

the solution under consideration will be called *unstable*.

With this definition laid down, we shall have the following proposition:

*If, among the roots of the algebraic equation*

$$\begin{vmatrix} p_{11} - \lambda & p_{12} & \dots & p_{1n} \\ p_{21} & p_{22} - \lambda & \dots & p_{2n} \\ \dots\dots\dots & \dots\dots\dots & \dots & \dots\dots\dots \\ p_{n1} & p_{n2} & \dots & p_{nn} - \lambda \end{vmatrix} = 0 \tag{2}$$

*(which will be called the determining equation), there are some whose real parts are positive, then the solution*

$$x_1 = 0, \qquad x_2 = 0, \qquad \dots, \qquad x_n = 0$$

*is unstable.*

This proposition follows almost immediately from the consideration of certain solutions of equations (1), solutions belonging to the kind that are called today, following M. Poincaré, *asymptotic solutions* (¹).

[p. 84]

Suppose that among the roots

$$\lambda_1, \quad \lambda_2, \quad \dots, \quad \lambda_n$$

of equation (2), there are some whose real parts are not zero.

Let

$$\lambda_1, \quad \lambda_2, \quad \dots, \quad \lambda_k \tag{3}$$

be any $k$ of them having their real parts of the same sign.

Then, denoting by

$$\alpha_1, \quad \alpha_2, \quad \dots, \quad \alpha_k$$

$k$ arbitrary constants, one will have a solution of equations (1) which, within certain bounds, can be represented by series ordered according to positive integer powers of the quantities

$$\alpha_1 e^{\lambda_1 t}, \qquad \alpha_2 e^{\lambda_2 t}, \qquad \dots, \qquad \alpha_k e^{\lambda_k t}, \tag{4}$$

whose coefficients will not depend on the $\alpha_i$ and will in general be entire rational functions [i.e., polynomials] of $t$, these series containing no terms independent of the quantities (4) and having as their first-degree terms a solution of the linear equations

$$\frac{dx_i}{dt} = p_{i1} x_1 + p_{i2} x_2 + \dots + p_{in} x_n \qquad (i = 1, 2, \dots, n). \tag{5}$$

These series will be convergent and will represent a solution of equations (1) for all values of $t$ that do not exceed a certain bound depending on the $\alpha_i$, if the real parts of the roots (3) are all positive. They will be so for all values of $t$ greater

[p. 85]

than a certain bound, if the real parts of the said roots are all negative.

The case in which the coefficients of such series can be constants is particularly interesting.

Such will be, for example, the case in which, the coefficients of the first-degree terms being constant, the roots (3) are such that no roots of equation (2) are found among the numbers of the form

$$m_1 \lambda_1 + m_2 \lambda_2 + \dots + m_k \lambda_k$$

obtained by giving $m_1, m_2, \dots, m_k$ all non-negative integer values satisfying the inequality

$$m_1 + m_2 + \dots + m_k > 1.$$

If one considers the series corresponding to the assumption $k = 1$, these conditions can evidently always be fulfilled. For example, in the case where equation (2) has positive roots, one has only to take for $\lambda_1$ the largest of these roots, taking for the first-degree terms the suitable solution of equations (5).

Let us now return to our proposition.

Suppose that equation (2) has positive roots and that $\lambda$ is the largest of these roots.

According to what we have just said, equations (1) will admit a solution of the form

$$x_1 = f_1(\alpha e^{\lambda t}), \qquad x_2 = f_2(\alpha e^{\lambda t}), \qquad \dots, \qquad x_n = f_n(\alpha e^{\lambda t}),$$

where $\alpha$ is an arbitrary constant and where the right-hand sides are series proceeding according to increasing powers of the argument $\alpha e^{\lambda t}$, whose coefficients are constants independent of $\alpha$.

We shall assume, which is evidently permissible, that all these coefficients are real constants.

By taking for $\alpha$ a real constant which, to fix ideas, we shall suppose positive, we shall thus obtain a real solution that will be defined for all values of $t$ satisfying a certain condi-

[p. 86]

tion of the form

$$\alpha e^{\lambda t} \leqq h,$$

$h$ being a positive constant, independent of $\alpha$.

For this solution, the initial values of the variables $x_1, x_2, \dots, x_n$, which will be given by the equations

$$a_1 = f_1(\alpha), \qquad a_2 = f_2(\alpha), \qquad \dots, \qquad a_n = f_n(\alpha),$$

can be made, by the choice of $\alpha$, as small in absolute value as one wishes. Yet, however small they may be, the variables $x_1, x_2, \dots, x_n$ will always reach, for a positive value of $t$,

$$t = \frac{1}{\lambda} \log \frac{h}{\alpha}$$

(we assume $\alpha < h$), the values

$$f_1(h), \qquad f_2(h), \qquad \dots, \qquad f_n(h),$$

which do not depend on $\alpha$ and are not all zero at the same time (since, in the contrary case, the functions $f_i$ would all be identically zero).

Referring back to the definition given above, we must therefore conclude that the solution

$$x_1 = 0, \qquad x_2 = 0, \qquad \dots, \qquad x_n = 0$$

is unstable.

We have assumed that equation (2) has positive roots. Now, if there were no such roots, one would take a pair of conjugate imaginary roots with positive real parts and prove the theorem by analogous considerations. But we shall not dwell on this, since such a circumstance cannot occur in the case we have in view.

**3.** Let us now consider a material system subjected to

[p. 87]

constraints independent of time $t$, and let us suppose that this system is under the influence of forces deriving from a force function $U$ containing explicitly only the coordinates.

Assuming that our system has a finite number $n$ of degrees of freedom, we shall express all the coordinates by means of real independent variables

$$q_1, \quad q_2, \quad \dots, \quad q_n,$$

which we shall choose so as to vanish in a certain equilibrium position of the system, and we shall assume that the function $U$, as well as the *vis viva* [*force vive*, i.e., $2T$] of the system, when expressed by means of these variables, become holomorphic functions of them. We shall assume, moreover, that the *vis viva*, for $q_1 = q_2 = \dots = q_n = 0$, remains a *definite* quadratic form in the derivatives $q'_1, q'_2, \dots, q'_n$.

Under these assumptions, the differential equations of motion, which define the variables

$$q_1, \quad q_2, \quad \dots, \quad q_n, \qquad q'_1 = \frac{dq_1}{dt}, \quad q'_2 = \frac{dq_2}{dt}, \quad \dots, \quad q'_n = \frac{dq_n}{dt}$$

as functions of $t$, will be reducible to the form of equations (1).

We shall therefore be able to make use of the theorem just established, and if we set

$$U = U_2 + U_3 + U_4 + \dots,$$

where $U_m$ denotes, in general, a form of degree $m$ with respect to the variables $q_1, q_2, \dots, q_n$, this theorem will lead us to the following conclusion:

*If, in the equilibrium position defined by the equations*

$$q_1 = 0, \qquad q_2 = 0, \qquad \dots, \qquad q_n = 0,$$

*the force function is not a maximum and this manifests itself through the circumstance that the quadratic form $U_2$ can become positive, it is an unstable equilibrium position.*

Indeed, by the theory of small oscillations, it is known that under the

[p. 88]

stated condition the determining equation always admits at least one positive root.

One must therefore conclude that the solution

$$\begin{aligned}
q_1 &= 0, & q_2 &= 0, & \dots, & & q_n &= 0, \\
q'_1 &= 0, & q'_2 &= 0, & \dots, & & q'_n &= 0
\end{aligned}$$

of the differential equations of motion is unstable.

Now, this amounts to saying that the equilibrium position under consideration is unstable, and one may even add that this instability already takes place with respect to the variables

$$q_1, \quad q_2, \quad \dots, \quad q_n,$$

that is, it is already detected by the values that these variables can take. One verifies this easily by having regard to the equation of *vis viva* [*équation des forces vives*, i.e., conservation of energy], which shows that instability cannot exist with respect to the velocities if it does not take place with respect to the coordinates.

**4.** In my Work cited above, I proposed yet another method for treating questions of stability.

This method, to which I was led by the study of the important Memoir of M. Poincaré *Sur les courbes définies par les équations différentielles*, consists in the search for certain functions of the variables

$$x_1, \quad x_2, \quad \dots, \quad x_n,$$

whose total derivatives, taken with respect to $t$ by virtue of equations (1), enjoy certain properties.

The method rests on several general propositions, of which I shall cite here only the simplest, restricting myself moreover to those relating to conditions for instability.

In what follows, I shall understand by $V$ a real function of the real variables

$$x_1, \quad x_2, \quad \dots, \quad x_n,$$

single-valued and continuous, together with its first-order partial derivatives, as long as the $x_i$ do not exceed in absolute value a cer-

[p. 89]

tain bound, and I shall suppose that this function vanishes for

$$x_1 = x_2 = \dots = x_n = 0.$$

To abbreviate the language, I shall say that such a function is *of constant sign* [*de signe invariable*, i.e., semidefinite] if it does not change sign for the values of the $x_i$ satisfying the conditions

$$|x_1| \leqq l, \qquad |x_2| \leqq l, \qquad \dots, \qquad |x_n| \leqq l,$$

$l$ being a sufficiently small positive constant. If, moreover, this function can vanish, under these conditions, only for

$$x_1 = x_2 = \dots = x_n = 0,$$

I shall say, as in the theory of forms, that it is a *definite function* [*fonction définie*].

This being laid down, we shall have the following proposition:

*If one can find a function $V$ whose total derivative with respect to $t$,*

$$\frac{dV}{dt} = \frac{\partial V}{\partial x_1} X_1 + \frac{\partial V}{\partial x_2} X_2 + \dots + \frac{\partial V}{\partial x_n} X_n = V',$$

*is a definite function, the function $V$ being such that, by a suitable choice of the $x_i$, however small their absolute values may be, one can satisfy the inequality*

$$V V' > 0,$$

*then the solution*

$$x_1 = 0, \qquad x_2 = 0, \qquad \dots, \qquad x_n = 0$$

*of equations (1) is unstable.*

Indeed, assuming, to fix ideas, that the function $V'$ is positive, we shall have

$$V' > 0$$

[p. 90]

for all values of the $x_i$ which, not being all zero at once, satisfy certain conditions of the form

$$|x_1| \leqq l, \qquad |x_2| \leqq l, \qquad \dots, \qquad |x_n| \leqq l, \tag{6}$$

$l$ being a sufficiently small positive number.

Assuming therefore that the initial values of the $x_i$ satisfy these conditions, and denoting by $V_0$ the initial value of the function $V$, we shall have

$$V > V_0 \tag{7}$$

for positive values of $t$, as long as conditions (6) are fulfilled.

By hypothesis, one will moreover always be able to satisfy the inequality

$$V_0 > 0,$$

however small $a_1, a_2, \dots, a_n$ may be in absolute value.

Now, if one has $V_0 > 0$, and if one considers all values of the $x_i$ satisfying conditions (6) and (7), the function $V'$, which is definite, cannot become less than a positive number $\mu$.

We shall therefore have $V' \geqq \mu$, and consequently

$$V > V_0 + \mu t$$

[Translator's note: printed with strict `>` rather than `≧`; integrating $V' \geqq \mu$ gives $V \geqq V_0 + \mu t$, or $V > V_0 + \mu' t$ for any $0 < \mu' < \mu$, which equally contradicts the upper bound on $V$.] for positive values of $t$, as long as conditions (6) are fulfilled.

But one sees that this cannot hold for all positive values of $t$, since, under conditions (6), $l$ being small enough, the function $V$ has an upper bound. One must therefore conclude that there will be a positive value of $t$ for which at least one of the equalities

$$|x_i| = l$$

will be fulfilled, and this however small $a_1, a_2, \dots, a_n$ may be in absolute value, provided they satisfy the inequality $V_0 > 0$.

[p. 91]

Our proposition is thus proved.

We shall also cite the following proposition, which is proved by analogous arguments:

*If one can find a function $V$ whose total derivative with respect to $t$ satisfies an equality of the form*

$$\frac{dV}{dt} = \lambda V + W,$$

*where $\lambda$ is a positive constant and $W$ is a function of constant sign, the function $V$ being capable of taking the sign of $W$, however small the $x_i$ may be in absolute value, then the solution*

$$x_1 = 0, \qquad x_2 = 0, \qquad \dots, \qquad x_n = 0$$

*is unstable.*

**5.** To apply the method we have just indicated to the proof of the proposition of no. **2**, we shall consider a quadratic form $V$ satisfying the equation

$$\sum_{i=1}^n (p_{i1} x_1 + p_{i2} x_2 + \dots + p_{in} x_n) \frac{\partial V}{\partial x_i} = \lambda V + U,$$

where $\lambda$ is a positive constant and $U$ is a given quadratic form, which we shall assume to be positive definite.

One easily verifies that the function $V$ can always be determined in this way, provided that $\lambda$ is not of the form

$$\lambda_i + \lambda_j,$$

$\lambda_i$ and $\lambda_j$ being any roots of equation (2).

Assuming this, let us now place ourselves in the hypothesis that this equation has roots with positive real parts, and let us suppose that $\lambda$ is small enough so that, among the numbers of the form $\lambda_i - \lambda$, there are some whose real parts are positive.

One easily proves that under this condition the form $V$ will be cap-

[p. 92]

able of taking positive values, and since, by virtue of equations (1), one has

$$\frac{dV}{dt} = \lambda V + W,$$

where

$$W = U + \sum_{i=1}^n R_i \frac{\partial V}{\partial x_i}$$

is a positive definite function, we find ourselves in the conditions of the second proposition of the preceding section.

We thus arrive at the conclusion that the solution

$$x_1 = 0, \qquad x_2 = 0, \qquad \dots, \qquad x_n = 0$$

is unstable.

**6.** In the Memoir *Le problème général de la stabilité du mouvement*, one will find many other applications of the preceding method. Here we shall cite only one more, which relates to the conditions for the instability of equilibrium.

Placing ourselves under the assumptions of no. **5** [Translator's note: printed `n° 5`; clearly a misprint for `n° 3`, where the mechanical system, force function $U$, and *vis viva* are introduced], we shall have, for the half-*vis viva* [*demi-force vive*, i.e., the kinetic energy] of the system, an expression of the form

$$T = T_0 + T_1,$$

where $T_0$ denotes a positive definite quadratic form in the quantities $q'_1, q'_2, \dots, q'_n$ with constant coefficients and

$$T_1 = \sum_{i=1}^n \sum_{j=1}^n Q_{ij} q'_i q'_j,$$

the $Q_{ij}$ being holomorphic functions of the variables $q_1, q_2, \dots, q_n$ vanishing for

$$q_1 = q_2 = \dots = q_n = 0.$$

This being laid down, let us consider the function

$$V = q_1 \frac{\partial T}{\partial q'_1} + q_2 \frac{\partial T}{\partial q'_2} + \dots + q_n \frac{\partial T}{\partial q'_n}.$$

[p. 93]

The differential equations of motion being

$$\frac{d}{dt} \frac{\partial T}{\partial q'_i} = \frac{\partial T}{\partial q_i} + \frac{\partial U}{\partial q_i} \qquad (i = 1, 2, \dots, n),$$

we shall have

$$\frac{dV}{dt} = 2T + \sum_{i=1}^n q_i \frac{\partial T_1}{\partial q_i} + 2 U_2 + 3 U_3 + 4 U_4 + \dots.$$

From this one sees that, when the form $U_2$ is positive definite, the derivative $\frac{dV}{dt}$, as a function of the variables

$$q_1, \quad q_2, \quad \dots, \quad q_n, \qquad q'_1, \quad q'_2, \quad \dots, \quad q'_n,$$

will also be positive definite; and more generally, if one has

$$U_2 = 0, \qquad U_3 = 0, \qquad \dots, \qquad U_{2m-1} = 0$$

for all $q_1, q_2, \dots, q_n$, with $U_{2m}$ being a positive definite form, the derivative $\frac{dV}{dt}$ will be a positive definite function.

Since the function $V$ can become positive, one concludes, referring back to the first proposition of no. **4**, that when the above conditions are fulfilled, the equilibrium position

$$q_1 = 0, \qquad q_2 = 0, \qquad \dots, \qquad q_n = 0$$

is unstable.

**7.** In summary, the theorem on the instability of equilibrium is thus proved for the following two cases:

1° The non-existence of a maximum of the force function is recognized from the second-order terms, without it being necessary to consider terms of higher orders;

2° The force function, in the equilibrium position under consideration, is a minimum, and this minimum is recognized from the terms of lowest order that appear in the expansion of this function.

[p. 94]

One sees that the first of these cases is the one that most often presents itself in applications.

By suitably employing the method indicated, one will doubtless be able to prove the theorem for still other cases of the non-existence of a maximum. But will one be able to prove it in general?

---

(¹) Under certain conditions, the existence of these solutions was established in my Memoir *Sur les mouvements permanents d'un corps solide dans un liquide*. I did not cite there the Thesis of M. Poincaré, where one finds considerations leading to these solutions, since I did not yet have knowledge of it at the time of the publication of my Memoir (1888), although that Thesis was published nine years earlier.
