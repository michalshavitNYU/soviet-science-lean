<!-- AI-drafted translation from the French; equation and figure numbers follow the original. -->

*Translated from the French original in* Journal für die reine und angewandte Mathematik *(Crelle's Journal), vol. 17 (1837), pp. 295–320, article 18, read from the page images of the Göttingen State and University Library ([GDZ](https://gdz.sub.uni-goettingen.de/id/PPN243919689_0017)) scan (pages 2–27 of the PDF). Draft translation by Gemini (AI), not yet checked by a second reader. Apparent misprints are kept as printed and flagged in [square-bracketed translator's notes]. Page numbers of the original are marked in brackets.*

[p. 295]

# 18. Imaginary Geometry.

*(By Mr. N. Lobachevsky, Rector of the University of Kazan.)*

About five years ago I had inserted into a scientific journal published in Kazan a few articles on the elements of geometry. After developing therein a new theory of parallels, I endeavored to prove that nothing authorizes us, unless it be direct observations, to suppose in a rectilinear triangle that the sum of the angles is equal to two right angles, and that geometry can nonetheless exist, if not in nature, at least in analysis, when one admits the hypothesis that the sum of the angles is less than the semi-circumference of a circle. In the articles cited I had even succeeded, by considerations that were always geometric and relying solely on this new hypothesis, in giving fundamental equations for the relation between the sides and angles of a rectilinear triangle; finally, I also gave the general expressions for the differential elements of curved lines, surfaces, and the volume of solids in this new geometry which I wish to call *imaginary*. However, confined then within the limits of a journal, I do not believe I treated this subject with all the necessary detail. I perceive now that many propositions which I announced there without at the same time giving their proofs, and the small amount of development that one must first notice in very long and awkward calculations, may have contributed all too much to rendering my entire work unintelligible and even to casting doubt on the truth of what I wished to state there. Yet while on the one hand I did not wish to return to this matter except by writing according to a somewhat broader plan, on the other hand I resolved to submit once more to the judgment of scholars the results that I have obtained, by verifying them in a new way. It is by retracing my steps, so to speak, and by starting first from the fundamental equations that I shall try to introduce their adoption into geometry and to place beyond doubt that they can never lead to an absurdity, in any respect whatsoever.

[p. 296]

Let $e$ be the base of natural logarithms, and $\pi$ the ratio of the circumference of a circle to its diameter. Let $a$ denote any positive number which at the same time represents the length of a straight line, and $a'$ an angle $\geqq 0$, $\leqq \frac{1}{2}\pi$ depending on it, whose value can be calculated [Translator's note: printed *caclulée*] by means of any one of these three identical equations:

$$\sin a' = \frac{2e^a}{e^{2a} + 1}, \qquad \cos a' = \frac{e^{2a} - 1}{e^{2a} + 1}, \qquad \cot\tfrac{1}{2}a' = e^a.$$

We shall continue [Translator's note: printed *continerons*] likewise to prime a letter in order to denote an angle depending on it in the same way that $a'$ derives from $a$.

Now let $p, q$ be the two legs of a right rectilinear triangle, $P, Q$ the opposite angles, and $r$ the hypotenuse. I have proved that, supposing $P + Q < \frac{1}{2}\pi$, one has

$$\begin{aligned}
\sin r' &= \sin p' \sin q', \tag{1.} \\
\sin r' &= \tan P \tan Q, \tag{2.} \\
\tan r' &= \tan p' \sin P. \tag{3.}
\end{aligned}$$

These three equations, independently of what $p', q', r', P, Q$ are already supposed [Translator's note: printed *sensées* for *censées*] to represent in them, may be regarded as so many conditions limiting the number of arbitrary unknowns.

Combining the first with the third gives us

$$\cos r' \sin P = \cos p' \sin q'.$$

After squaring this new equation, if one substitutes the value of $\sin p'$ drawn from equation (1.), one has

$$\cos q' = \cos r' \cos P \tag{4.}$$

without ambiguity of signs because all the angles are acute.

Eliminating $r'$ from equations (3.), (4.), one will have

$$\tan P = \cos p' \tan q'. \tag{5.}$$

Doing the same thing in equations (2.), (3.), one finds

$$\sin Q = \sin p' \cos P. \tag{6.}$$

From equations (2.), (4.) there derives yet another new equation,

$$\tan r' = \tan q' \sin Q,$$

which is with respect to $q', Q$ what equation (3.) is with respect to $p', P$, and whose combinations with the first two (1.), (2.) will furnish equations similar to (4.), (5.), (6.), where for this purpose one need only exchange the letters $p', q', P, Q$ for $q', p', Q, P$.

It follows from this that once the three equations (1.), (2.), (3.) are admitted as belonging to a right rectilinear triangle of which $p, q$ are

[p. 297]

the legs, $r$ the hypotenuse, and $P, Q$ the angles opposite $p, q$, all six equations (1.), (2.), (3.), (4.), (5.), (6.) will likewise belong to it as they stand, or with the corresponding interchange of letters in those of these equations that are not symmetric with respect to the quantities $p', q', r', P, Q$.

Now let $a, b, c$ be the three sides of an arbitrary rectilinear triangle, and $A, B, C$ the angles opposite these sides. Suppose first that $A < \frac{1}{2}\pi$, $B < \frac{1}{2}\pi$ (Fig. 1.), because there will always be at least two such angles among the three angles $A, B, C$. From the common point of intersection of the lines $a, b$, draw the perpendicular $x$ to the base $c$ of the triangle, and call $y$ the part of $c$ cut off on the side of angle $A$, and $c - y = z$ that on the side of angle $B$. In the right triangle whose sides are $b, x, y$, one has by equation (3.):

$$\tan b' = \tan x' \sin A.$$

In the same way, in the triangle whose sides are $a, x, z$, we have

$$\tan a' = \tan x' \sin B.$$

Whence it follows that

$$\tan a' \sin A = \tan b' \sin B. \tag{7.}$$

The same thing would have been found if one had supposed one of the two angles $A, B$ obtuse.

In the right triangle whose sides are $b, x, y$, one also has by equation (4.):

$$\cos y' = \cos b' \cos A,$$

whence one deduces

$$e^{2y} = \frac{1 + \cos b' \cos A}{1 - \cos b' \cos A}.$$

In the same way, in the right triangle whose sides are $a, x, z$, one finds

$$e^{2z} = \frac{1 + \cos a' \cos B}{1 - \cos a' \cos B}.$$

Consequently,

$$e^{2c} = \left(\frac{1 + \cos a' \cos B}{1 - \cos a' \cos B}\right)\left(\frac{1 + \cos b' \cos A}{1 - \cos b' \cos A}\right). \tag{8.}$$

If one of the angles $A, B$, for example $A$, is obtuse (Fig. 2.), the perpendicular $x$ will intersect the extension of the line $c$ at the distance $y$ from the vertex of angle $A$, and at the distance $z = c + y$ from the vertex of angle $B$. In this case one will therefore have

$$\cos y' = -\cos b' \cos A, \qquad \cos z' = \cos a' \cos B,$$

[p. 298]

and then

$$e^{2y} = \frac{1 - \cos b' \cos A}{1 + \cos b' \cos A}, \qquad e^{2z} = \frac{1 + \cos a' \cos B}{1 - \cos a' \cos B}.$$

Combining these two equations, one obtains once again equation (8.), which thus applies to all triangles in general and can also be presented in this other form:

$$\cos a' \cos B = \frac{(e^{2c} - 1) - (e^{2c} + 1)\cos b'\cos A}{e^{2c} + 1 - (e^{2c} - 1)\cos b'\cos A},$$

or else, according to the adopted notation,

$$\cos a' \cos B = \frac{\cos c' - \cos b' \cos A}{1 - \cos b' \cos c' \cos A}. \tag{9.}$$

Substituting here the value of $\cos B$ drawn from equation (7.), we have

$$\cos^2 a' - \sin^2 a' \sin^2 A \cot^2 b' = \left(\frac{\cos c' - \cos b' \cos A}{1 - \cos b' \cos c' \cos A}\right)^2.$$

Whence it follows that

$$\sin^2 a' (1 + \sin^2 A \cot^2 b') = \sin^2 c' \frac{1 - \cos^2 b' \cos^2 A}{(1 - \cos b' \cos c' \cos A)^2}.$$

After multiplying this equation by $\sin^2 b'$ and dividing by $1 - \cos^2 b' \cos^2 A$, if one extracts the square root, one will finally have the equation

$$\frac{\sin b' \sin c'}{\sin a'} = 1 - \cos b' \cos c' \cos A. \tag{10.}$$

The product of this equation with equation (9.) gives this one:

$$\cot a' \cos B \sin b' \sin c' = \cos c' - \cos b' \cos A,$$

which after substitution of the value of $\cot a'$ drawn from equation (7.) changes into

$$\cot B \sin A \sin c' + \cos A - \frac{\cos c'}{\cos b'} = 0, \tag{11.}$$

whence one deduces

$$\cos b' = \frac{\cos c'}{\cos B \sin A \sin c' + \cos A}.$$

[Translator's note: the denominator is printed with $\cos B$ instead of $\cot B$; two lines below it is correctly printed $\cot B$.]

By equation (II.) [Translator's note: printed with Roman numeral II for (11.)], one also has in the same triangle

$$\cot C \sin A \sin b' + \cos A - \frac{\cos b'}{\cos c'} = 0,$$

and after substituting into it the value of $\cos b'$ just found,

$$\cot C \sin A \sin b' + \cos A = \frac{1}{\cot B \sin A \sin c' + \cos A}.$$

One deduces from it the equation

$$\cot C \sin b' = \frac{\sin A - \cot B \sin c' \cos A}{\cot B \sin A \sin c' + \cos A},$$

which, divided by the value of $\cos b'$, gives

$$\cot c' \cot C \tan b' = \sin A - \cot B \sin c' \cos A.$$

[p. 299]

Substituting here the value of $\tan b'$ drawn from equation (7.) after having first exchanged the letters $a', A$ for $c', C$, one has

$$\sin c' \cos C = \sin A \sin B - \cos B \sin c' \cos A.$$

Dividing this equation by $\sin c'$ and suitably permuting the letters, one finally has

$$\cos A + \cos B \cos C = \frac{\sin B \sin C}{\sin a'}. \tag{12.}$$

Collecting here all the equations (7.), (10.), (11.), (12.), we therefore have

$$\left\{
\begin{aligned}
\tan a' \sin A - \tan b' \sin B &= 0, \\
\cos A \cos b' \cos c' + \frac{\sin b' \sin c'}{\sin a'} - 1 &= 0, \\
\cot A \sin B \sin c' + \cos B - \frac{\cos c'}{\cos a'} &= 0, \\
\cos A + \cos B \cos C - \frac{\sin B \sin C}{\sin a'} &= 0:
\end{aligned}
\right. \tag{13.}$$

four equations in which the letters $a', b', c'$ can be permuted at the same time as their corresponding ones $A, B, C$, and furnish in this way 15 equations which all refer to a rectilinear triangle whose sides $a, b, c$ are arbitrary.

It follows from this that if from among these 15 equations one chooses only three at will, in such a way merely that they can serve to determine three unknowns among the six quantities $a, b, c, A, B, C$ when the other three are regarded as given, the remaining 12 equations will already be comprised in them of themselves. Thus, to have all 15 equations of which we speak, one need for instance only keep the second one alone and apply it to all three angles $A, B, C$ indifferently. However, so as to leave no doubt on this point, we shall prove it as follows.

If one puts $a'\sqrt{-1}, b'\sqrt{-1}, c'\sqrt{-1}$ in place of $a', b', c'$ [Translator's note: geometrically, it is the unprimed hyperbolic side lengths $a, b, c$ that are replaced by $a\sqrt{-1}, b\sqrt{-1}, c\sqrt{-1}$, sending $\sin a' = 1/\cosh a$, $\cos a' = \tanh a$, $\cot a' = \sinh a$ to $1/\cos a$, $\sqrt{-1}\tan a$, $\sqrt{-1}\sin a$, with the spherical side lengths still written $a', b', c'$ in (14.).] and then

$$\frac{1}{\cos a'}, \qquad \sqrt{-1}\cdot\tan a', \qquad \sqrt{-1}\cdot\sin a',$$

in place of

$$\sin a', \qquad \cos a', \qquad \cot a',$$

equations (13.) transform into

$$\left\{
\begin{aligned}
\frac{\sin A}{\sin a'} - \frac{\sin B}{\sin b'} &= 0, \\
\cos A \sin b' \sin c' + \cos b' \cos c' - \cos a' &= 0, \\
\cot A \sin B + \cos B \cos c' - \cot a' \sin c' &= 0, \\
\cos A + \cos B \cos C - \sin B \sin C \cos a' &= 0.
\end{aligned}
\right. \tag{14.}$$

[p. 300]

These are the known equations of spherical trigonometry, whose truth, as I proved in the memoirs cited, is independent of either hypothesis on the sum of the angles in a rectilinear triangle. Now it is known that the second of equations (14.), applied to the three angles $A, B, C$, furnishes by itself all the others for a spherical triangle; the same must therefore be true of equations (13.), which all thus derive from the second among them. After this we think ourselves entitled to assert that whatever shall be proved for this second equation will likewise be proved for the other three equations (13.).

Let us now investigate whether equations (13.) suffice for all possible rectilinear triangles. Now in order for a rectilinear triangle to be able to exist, independently of any hypothesis on the sum of its angles, one need only satisfy these two conditions: **1°.** The three sides may be arbitrary, provided that the sum of any two sides exceeds the third in magnitude; **2°.** Two sides and the angle between them may be arbitrary. This latter condition is already fulfilled in the second of equations (13.), which gives us at once

$$\sin a' = \frac{\sin b' \sin c'}{1 - \cos b' \cos c' \cos A}.$$

Now it is clear that

$$1 + 2\sin^2\tfrac{1}{2}A \cos b' \cos c' > \cos(b' - c'),$$

and then, subtracting $\cos b' \cos c'$ from both sides, one has

$$1 - \cos b' \cos c' \cos A > \sin b' \sin c'.$$

Thus $\sin a' < 1$, so the formation of the triangle is possible whatever the sides $b', c'$ and their angle of inclination $A$ may be.

To verify the other condition, we first begin by setting down the value of

$$\cos A = \frac{1}{\sin a'} \cdot \frac{\sin a' - \sin b' \sin c'}{\cos b' \cos c'},$$

which one easily draws from the second of equations (13.). After substituting into it the expressions for the trigonometric lines, we have

$$\cos A = \frac{(e^b + e^{-b})(e^c + e^{-c}) - 2(e^a + e^{-a})}{(e^b - e^{-b})(e^c - e^{-c})}.$$

Whence one deduces, upon setting $a = b - c + \omega$:

$$\cos^2\tfrac{1}{2}A = \frac{(e^{2b+\omega} - 1)(e^{2c-\omega} - 1)}{(e^{2b} - 1)(e^{2c} - 1)}.$$

Suppose that $b \geqq 0$ [Translator's note: misprint for $b \geqq c$, as required for $\beta \geqq \gamma$ on the next page.], and let

$$e^{2b} = 1 + \beta, \qquad e^{2c} = 1 + \gamma, \qquad e^\omega = 1 + \delta,$$

[p. 301]

so that one necessarily has

$$\omega > 0, \qquad \beta \geqq \gamma, \qquad \gamma > \delta.$$

After this one finds these two expressions for $\cos^2\tfrac{1}{2}A$:

$$\cos^2\tfrac{1}{2}A = \left(1 - \frac{\delta}{\gamma}\right)\left[1 + \frac{\delta}{\beta(1 + \delta)}\right],$$

$$\cos^2\tfrac{1}{2}A = 1 - \delta\left[\frac{1}{\gamma} - \frac{1}{\beta(\gamma + \delta)}\right] - \frac{\delta^2}{\beta\gamma(1 + \delta)},$$

[Translator's note: in the bracket of the second display, $\beta(\gamma + \delta)$ is a misprint for $\beta(1 + \delta)$.] of which the first proves to us that $\cos^2\tfrac{1}{2}A > 0$, and the second that $\cos^2\tfrac{1}{2}A < 1$; consequently the value of $A$, as well as that of $B$ and of $C$, are real.

To see what the sum of the angles in a rectilinear triangle is, as supposed by equations (13.), we shall calculate it in the following way. Let us take again the value of $\cos^2\tfrac{1}{2}A$ after putting $s = a + b + c$. We shall have

$$\cos^2\tfrac{1}{2}A = \frac{(e^{s-2a} - 1)(e^s - 1)}{(e^{2b} - 1)(e^{2c} - 1)},$$

then

$$\sin^2\tfrac{1}{2}A = \frac{e^{s-2a}(e^{s-2b} - 1)(e^{s-2c} - 1)}{(e^{2b} - 1)(e^{2c} - 1)}.$$

After this one easily finds

$$\cos\tfrac{1}{2}A \cos\tfrac{1}{2}B = \frac{e^s - 1}{e^{2c} - 1} e^{c - \frac{1}{2}s} \sin\tfrac{1}{2}C,$$

$$\sin\tfrac{1}{2}A \sin\tfrac{1}{2}B = \frac{e^{s-c} - e^c}{e^{2c} - 1} \sin\tfrac{1}{2}C,$$

[Translator's note: the factor $e^{c - \frac{1}{2}s}$ was omitted in printing the right-hand side of $\sin\tfrac{1}{2}A\sin\tfrac{1}{2}B$; it is restored in the formula for $\cos\tfrac{1}{2}(A + B)$ below.]

$$\sin\tfrac{1}{2}A \cos\tfrac{1}{2}B = e^{\frac{1}{2}s - a} \frac{e^{s-2b} - 1}{e^{2c} - 1} \cos\tfrac{1}{2}C,$$

$$\cos\tfrac{1}{2}A \sin\tfrac{1}{2}B = e^{\frac{1}{2}s - b} \frac{e^{s-2a} - 1}{e^{2c} - 1} \cos\tfrac{1}{2}C,$$

$$\cos\tfrac{1}{2}(A + B) = e^{-\frac{1}{2}s} \frac{e^s + e^c}{e^c + 1} \sin\tfrac{1}{2}C,$$

$$\sin\tfrac{1}{2}(A + B) = e^{\frac{1}{2}s} \frac{e^{-a} + e^{-b}}{e^c + 1} \cos\tfrac{1}{2}C,$$

$$\cos\tfrac{1}{2}(A + B + C) = \frac{(1 + e^{-a})(1 + e^{-b})}{e^c + 1} e^{\frac{1}{2}s} \sin\tfrac{1}{2}C \cos\tfrac{1}{2}C.$$

[Translator's note: printed with $(1 + e^{-a})(1 + e^{-b})$ instead of $(1 - e^{-a})(1 - e^{-b})$; the next equation uses the correct minus signs and is exact.]

Substituting into this last equation the values of $\sin\tfrac{1}{2}C$ and $\cos\tfrac{1}{2}C$ according to the formulas for $\sin\tfrac{1}{2}A$, $\cos\tfrac{1}{2}A$, one obtains

$$\cos\tfrac{1}{2}(A + B + C) = \frac{\sqrt{\left[(e^s - 1)(e^{s-2a} - 1)(e^{s-2b} - 1)(e^{s-2c} - 1)\right]}}{(e^a + 1)(e^b + 1)(e^c + 1)}:$$

an expression whose value is always real, as we have proved for $A, B, C$ separately, and which never becomes zero unless

[p. 302]

two sides of the triangle coincide with the third. Hence $A + B + C < \pi$.

Let us now pass to the manner of measuring curved lines, surfaces, and the volume of solids.

If one supposes the sides $a, b, c$ to be so small that it would be permissible to content oneself with the approximate values

$$\sin a' = 1 - \tfrac{1}{2}a^2, \qquad \cos a' = a,$$

equations (13.) become in this case

$$\left\{
\begin{aligned}
b\sin A - a\sin B &= 0, \\
a^2 = b^2 + c^2 - 2bc\cos A &= 0, \\
\sin(A + B) - \frac{c}{a}\sin A &= 0, \\
\cos A + \cos(B + C) &= 0,
\end{aligned}
\right. \tag{15.}$$

[Translator's note: the second equation of (15.) is printed with an extraneous "$= 0$" at the end, crossed out in ink in the digitized Göttingen copy.] of which the first two are those which ordinary geometry admits for rectilinear triangles. The last two, if we replace $\frac{c}{a}\sin A$ in them by $\sin C$ according to the first equation, demonstrate nothing other than that the sum of the angles in a rectilinear triangle is $A + B + C = \pi$.

After all this, I believe myself entitled to conclude:

**1°.** *In theory nothing opposes admitting that the sum of the angles of a rectilinear triangle is less than two right angles;*

**2°.** *Under the hypothesis that the sum of the angles of a triangle is less than two right angles, equations (13.) may be substituted for the ordinary equations (15.) without ever leading to any absurd results;*

**3°.** *Imaginary geometry is conceived on a more general plan than ordinary geometry, which is only a particular case of it, and derives from it under the supposition of extremely small lines; so that this latter geometry is in this respect only a differential geometry;*

**4°.** *The values of the differential elements of curved lines, surfaces, and the volume of solids are the same in imaginary geometry and in ordinary geometry;*

**5°.** *The hypothesis that the sum of the angles of a triangle is less than two right angles can have application only in analysis, since direct measurements do not show us in the sum of the angles of a triangle the least deviation from two right angles.*

[p. 303]

I have proved elsewhere, relying on some astronomical observations, that in a triangle whose sides are of roughly the same magnitude as the distance from the Earth to the Sun, the sum of the angles can never differ from two right angles by a quantity exceeding $0'',0003$ in sexagesimal seconds. Now this difference must be all the smaller as the sides of a triangle are smaller.

To give some examples of the application of imaginary geometry, I wish to reproduce here, and indeed in a new way, the expressions for the differential elements of surfaces and of the volume of solids. I say in a new way, for in my first writings, as I have already remarked, I had arrived at these expressions only with the help of purely geometric considerations; whereas here I wish to make use solely of the principle of the identity of elementary portions of space in the two geometries. But to attain the goal I propose, I have need of a proposition which I am going to prove.

Let $x, y$ be the two legs of a right triangle (Fig. 3.), $r$ its hypotenuse, and $\alpha, \beta$ the angles opposite $x, y$. One will have, by equations (1.), (4.), (5.):

$$\begin{aligned}
\sin r' &= \sin x' \sin y', \tag{16.} \\
\cos x' &= \cos r' \cos \beta, \tag{17.} \\
\tan \beta &= \cos y' \tan x', \tag{18.} \\
\tan \alpha &= \cos x' \tan y'. \tag{19.}
\end{aligned}$$

In the plane of $x$ and $y$, let us draw $\xi$ perpendicular to $x$ and on the same side as $y$. From the common point of intersection of $y$ and $r$, let us drop the perpendicular $\eta$ to $\xi$, so that the lines $y, x, \xi, \eta$ form a quadrilateral in which the three angles between $y$ and $x$, between $x$ and $\xi$, and between $\xi$ and $\eta$ are right angles. In the right triangle whose sides are $\xi, \eta$ and hypotenuse $r$, let us call $\gamma$ the angle opposite $\xi$, while the angle opposite $\eta$ will be $\frac{1}{2}\pi - \beta$. By equations (1.), (4.), and (5.), we shall have, as just before:

$$\begin{aligned}
\sin r' &= \sin \xi' \sin \eta', \tag{20.} \\
\cos \xi' &= \cos r' \sin \beta, \tag{21.} \\
\cot \beta &= \cos \eta' \tan \xi', \tag{22.} \\
\tan \gamma &= \cos \xi' \tan \eta'. \tag{23.}
\end{aligned}$$

However, equations (17.) and (21.) [Translator's note: the printed numbers appear to have been misprinted and overwritten in ink to "(17.)" and "(21.)" in the digitized copy.] give us

$$\tan \beta = \frac{\cos \xi'}{\cos x'}.$$

[p. 304]

Comparing this value of $\tan\beta$ with that which equations (18.), (22.) suppose, we have

$$\begin{aligned}
\cos x' &= \cos \eta' \sin \xi', \tag{24.} \\
\cos \xi' &= \cos y' \sin x'. \tag{25.}
\end{aligned}$$

And comparing the value of $\sin r'$ in equations (16.) and (20.),

$$\sin \xi' \sin \eta' = \sin x' \sin y'. \tag{26.}$$

Next, eliminating $\xi'$ from equations (24.) and (26.) [Translator's note: printed "(25.)"; using (24.) and (26.) yields (27.) directly.], we find

$$\tan \eta' = \sin y' \tan x'. \tag{27.}$$

Finally, equations (19.), (23.) give us

$$\tan(\alpha + \gamma) = \frac{\cos x' \tan y' + \cos \xi' \tan \eta'}{1 - \cos x' \tan y' \cdot \cos \xi' \tan \eta'},$$

an equation which, after substituting the values of $\cos \xi'$ and $\tan \eta'$ drawn from equations (25.) and (27.), changes into this one:

$$\tan(\alpha + \gamma) = \frac{\tan y'}{\cos x'}. \tag{28.}$$

Let us now partition a plane surface $S$ by lines $y$ (Fig. 4.) perpendicular to the $x$-axis, so that the distance between two consecutive $y$'s is measured by the differential $dx$ along the $x$-axis. Let us further partition each portion of surface intercepted between two consecutive $y$'s by lines $z$ perpendicular to $y$ [Translator's note: printed "$x$" overwritten in ink to "$y$".] and drawn from one another at distance $dy$ measured along the line $y$. The quadrangular surface element intercepted between two consecutive $y$'s and two consecutive $z$'s will be the product of its side $dy$ by the adjacent side, which by equation (27.) one finds equal to $z = \frac{dx}{\sin y'}$. Thus this element will be

$$d^2 S = \frac{dx\,dy}{\sin y'}.$$

Integrated with respect to $y$ from $y = 0$, it becomes

$$dS = dx \cot y'. \tag{29.}$$

For example, in the trapezium [quadrilateral] we considered above, of which three angles are right, we had equation (25.):

$$\cos \xi' = \cos y' \sin x'.$$

Consequently,

$$dS = \frac{\cos \xi'\,dx}{\sqrt{(\sin^2 x' - \cos^2 \xi')}},$$

or else

$$dS = -\frac{dx' \cos \xi'}{\sin x' \sqrt{(\sin^2 x' - \cos^2 \xi')}}.$$

[p. 305]

And integrating with respect to $x'$ from $x = 0$, or $x' = \frac{1}{2}\pi$, we obtain

$$S = -\arccos(\cot \xi' \cot x') + \tfrac{1}{2}\pi,$$

which gives

$$\tan S = \frac{\cot \xi' \cot x'}{\sqrt{(1 - \cot^2 \xi' \cot^2 x')}}.$$

Substituting into this the value of $\cos \xi'$, one has

$$\tan S = \cos x' \cot y'.$$

This expression for $\tan S$, compared with that of $\tan(\alpha + \gamma)$ in equation (28.), shows that the area of the trapezium $S$ is equal to the excess of $2\pi$ over the sum of its four angles. I have proved this proposition elsewhere by means of geometric constructions. One would prove in the same way that the area of a polygon is equal to the product of $\frac{1}{2}\pi$ by the number of its sides minus the sum of its angles. [Translator's note: as printed. For a quadrilateral ($n = 4$), $4 \cdot \frac{1}{2}\pi = 2\pi = (4 - 2)\pi$; for a general $n$-gon, the correct formula is $(n - 2)\pi$ minus the sum of its angles.]

If one refers the position of a point of the curve to two perpendicular axes intersecting at the origin of coordinates, and calls $y$ the ordinate perpendicular to the $x$-axis (Fig. 3.) and $\eta$ that which is perpendicular to the other axis, that of $\xi$, one has at the same time, by equation (29.),

$$dS = dx \cot y', \qquad dS = d\xi \cot \eta'.$$

Therefore, equating the two values of $dS$ and integrating, one obtains

$$\int dx \cot y' = \int d\xi \cot \eta', \tag{30.}$$

provided that both integrals extend over the entire surface comprised between the curve and the two coordinate axes $x$ and $\xi$, that is, the integrals must begin with $x = 0$, $\xi = 0$ and end with $y = 0$, $\eta = 0$. The mutual dependence of the four variables under the integral signs is here expressed by equations (25.) and (27.),

$$\begin{aligned}
\cos \xi' &= \cos y' \sin x', \tag{31.} \\
\tan \eta' &= \sin y' \tan x'. \tag{32.}
\end{aligned}$$

To prove analytically the identity of the two integrals (30.), which has been established up to here only with the aid of geometric considerations, one need only go back to the double integral

$$S = \iint \frac{dx\,dy}{\sin y'},$$

from which we started, or else to the integral

$$S = \iint \frac{dx'\,dy'}{\sin^2 x' \sin^2 y'}.$$

[Translator's note: $\sin^2 x'$ in the denominator is a misprint for $\sin x'$; it is correctly printed $\sin x' \sin^2 y'$ on p. 306.]

[p. 306]

Indeed, differentiating equation (31.) with respect to $x'$ and $\xi'$, we have

$$-\sin \xi'\,d\xi' = \cos y' \cos x'\,dx';$$

after which

$$S = \iint \frac{\tan \xi'\,d\xi'\,dy'}{\cos x' \sin^2 y'},$$

then eliminating $x'$ from the two equations (31.), (32.),

$$\sin \eta' = \tan y' \cot \xi',$$

and differentiating this last equation with respect to $\eta', y'$,

$$\cos \eta'\,d\eta' = \frac{dy'}{\cos^2 y'} \cot \xi'.$$

The value of $dy'$ drawn from here and substituted into the expression for $S$ gives us

$$S = -\iint \frac{\tan^2 \xi' \cos \eta' \cos^2 y'}{\cos x' \sin^2 y'}\,d\xi'\,d\eta'.$$

Now equations (31.), (32.) also yield these:

$$\cos x' = \cos \eta' \sin \xi', \qquad \tan y' = \sin \eta' \tan \xi',$$

with the help of which the integral transforms into this other one:

$$S = -\iint \frac{d\xi'\,d\eta'}{\sin^2 \xi' \sin^2 \eta'}.$$

[Translator's note: $\sin^2 \xi'$ is a misprint for $\sin \xi'$, as confirmed by the very next display.] Thus

$$\iint \frac{dx'\,dy'}{\sin x' \sin^2 y'} = -\iint \frac{d\xi'\,d\eta'}{\sin \xi' \sin^2 \eta'}.$$

Integrating on the one side with respect to $y'$ and on the other with respect to $\eta'$ from $y = \frac{1}{2}\pi$, $\eta' = \frac{1}{2}\pi$ [Translator's note: $y$ is printed without its prime; $y'$ is meant.], one will have in general

$$\int \frac{dx'}{\sin x'} \cot y' = -\int \frac{d\xi'}{\sin \xi'} \cot \eta' + C.$$

[Translator's note: after $+ C$ there is a stray character resembling $\xi$ or a smudged punctuation mark.] To make the constant disappear here, one need only begin the first integral at the value $x' = \frac{1}{2}\pi$, which corresponds to $\eta' = \frac{1}{2}\pi$, as equation (32.) shows, and for which the second integral becomes zero, while $\xi' = \eta'$. Thus

$$\int_{\frac{1}{2}\pi} \frac{dx'}{\sin x'} \cot y' = -\int_{\xi'} \frac{d\xi'}{\sin \xi'} \cot \eta'.$$

If the first of these two integrals ends with $y' = \frac{1}{2}\pi$, or, what is the same thing, with $x' = \eta'$, the second will end with the corresponding value $\xi' = \frac{1}{2}\pi$. One can therefore write

$$\int \frac{dx'}{\sin x'} \cot y' = \int \frac{d\xi'}{\sin \xi'} \cot \eta',$$

provided that both integrals begin with $x' = \frac{1}{2}\pi$, $\xi = \frac{1}{2}\pi$ and end with $y = \frac{1}{2}\pi$, $\eta' = \frac{1}{2}\pi$ [Translator's note: $\xi$ and $y$ are printed without primes for $\xi'$ and $y'$.], which was to be proved.

[p. 307]

In a circle whose radius is $r$, one has the equation between the coordinates $x, y$ by equation (16.):

$$\sin r' = \sin x' \sin y'.$$

The coordinates $x$ originate here at the center of the circle and are measured along the $x$-axis, while the coordinates $y$ are perpendicular to the $x$'s away from the center and where the $x$'s terminate. One therefore has

$$\cot y' = \sqrt{\left(\frac{\sin^2 x'}{\sin^2 y'} - 1\right)},$$

[Translator's note: here and in the next two displays, $\sin^2 y'$ in the denominator under the radical is a misprint for $\sin^2 r'$.] and after substituting this value of $\cot y'$ into equation (29.), one will have the element of the area of the circle

$$dS = dx \sqrt{\left(\frac{\sin^2 x'}{\sin^2 y'} - 1\right)},$$

or otherwise

$$dS = -\frac{dx'}{\sin x'} \sqrt{\left(\frac{\sin^2 x'}{\sin^2 y'} - 1\right)}.$$

Putting here

$$\sin \psi = \tan r' \cot x',$$

one has

$$dS = \frac{\cos^2 \psi\,d\psi}{\tan^2 r' + \sin^2 \psi}.$$

Further setting

$$\cot \psi \sin r' = \cot \theta,$$

and integrating from $\psi = 0$ and $\theta = 0$, one finds

$$S = \frac{\theta}{\sin r'} - \psi.$$

Multiplying this equation by 4 and setting $x' = r'$, which gives $\psi = \frac{1}{2}\pi$, $\theta = \frac{1}{2}\pi$, one has the expression for the area of the circle:

$$4S = \pi(e^{\frac{1}{2}r} - e^{-\frac{1}{2}r})^2,$$

and if one differentiates the value of $4S$ with respect to $r$, one has the circumference of the circle:

$$4\left(\frac{dS}{dr}\right) = 2\pi \cot r'. \tag{33.}$$

One would have found the same thing starting from the expression

$$ds = \sqrt{\left(dy^2 + \frac{dx^2}{\sin^2 y'}\right)}$$

for the element of a curved line in general.

Let us now imagine that a solid $P$ is divided into slices by planes perpendicular to the $x$-axis. Let us consider one of its slices whose infinitely small thickness $dx$ and distance from the center of coordinates

[p. 308]

$x$ are measured along the $x$-axis. In the plane that separates the slice and is situated on the side of the center of coordinates, from the end of the line $x$ let us draw a line $y$ and divide the slice into prisms by planes perpendicular to $y$. The plane passing through $x$ and $y$, in its intersection with one of these prisms, produces a quadrangle which serves as base for the prism and of which one of the sides is $\frac{dx}{\sin y'}$; let us suppose that the one in the direction of the $y$'s is infinitely small, $dy$. The area of the base will therefore be

$$\frac{dx\,dy}{\sin y'}.$$

Let us draw a line $z$ perpendicular to this base and partition the prism by planes perpendicular to the $z$'s. Two of these infinitely close planes, one situated at distance $z$ from the base and the other at distance $z + dz$, cut out from the prism a portion bounded by six planes which may with complete rigor be considered as a parallelepiped whose three perpendicular sides will be

$$dz, \qquad \frac{dy}{\sin z'}, \qquad \frac{dx}{\sin y' \sin z'}.$$

The product of these three lines will therefore give

$$d^3 P = \frac{dx\,dy\,dz}{\sin y' \sin^2 z'}, \tag{34.}$$

the differential element of the volume of the solid $P$. Integrating this expression with respect to $y$ from $y = 0$, we obtain

$$d^2 P = \frac{dx\,dz}{\sin^2 z'} \cot y',$$

or otherwise

$$d^2 P = \frac{dx'\,dz'}{\sin x' \sin^3 z'} \cot y'.$$

For a globe [ball] whose semi-diameter [radius] is $r$, one has

$$\sin r' = \sin x' \sin y' \sin z',$$

after which

$$d^2 P = \frac{dx'\,dz'}{\sin^2 z'} \sqrt{\left(\frac{1}{\sin^2 r'} - \frac{1}{\sin^2 x' \sin^2 z'}\right)}.$$

If one sets here

$$\cos \psi = \frac{\cot z' \sin r'}{\sqrt{(\sin^2 x' - \sin^2 r')}},$$

and then integrates with respect to $\psi$, one finds

$$dP = \frac{dx' \sin x'}{4\sin^2 r'} (2\psi - \sin 2\psi)\left(1 - \frac{\sin^2 r'}{\sin^2 x'}\right).$$

[p. 309]

Extending this integral from $z = 0$ to $\sin z' \sin x' = \sin r'$, that is, from $\psi = \frac{1}{2}\pi$ to $\psi = 0$, we have

$$dP = -\frac{\pi\,dx' \sin x'}{4\sin^2 r'}\left(1 - \frac{\sin^2 r'}{\sin^2 x'}\right),$$

and integrating again:

$$P = \frac{\pi}{4\sin^2 r'}\left(\cos x' - \sin^2 r' \log \cot\tfrac{1}{2}x'\right).$$

Multiplying by $8$ and extending this integral over one eighth of the globe, that is, from $x' = \frac{1}{2}\pi$ to $x' = r'$, we finally have the expression for this volume:

$$P = \tfrac{1}{2}\pi\left(e^{2r} - e^{-2r} - 4r\right). \tag{35.}$$

Expanding in series, if one carries the approximation up to $r^3$, gives

$$P = \tfrac{4}{3}\pi r^3,$$

as one has in ordinary geometry. If one differentiates the expression (30.) [Translator's note: misprint for (35.).] for $P$ with respect to $r$ and divides by $dr$, one has the surface area of the sphere of radius $r$:

$$\left(\frac{dP}{dr}\right) = \pi\left(e^r - e^{-r}\right)^2.$$

Let us consider further a point whose position in space is determined by coordinates $x, y, z$, in such a way that $x$ is drawn from the center of coordinates, $y$ is perpendicular to $x$ where $x$ terminates, and $z$ is perpendicular to the $xy$-plane at the point where $y$ terminates. In the right triangle formed by $x, y$ (Fig. 5.), let us call $p$ the hypotenuse and $\omega$ the angle opposite $y$. In the similar triangle whose legs are $p, z$, let $r$ be the hypotenuse and $\theta$ the angle opposite $z$. By equations (1.), (5.), one has here

$$\begin{aligned}
\sin r' &= \sin p' \sin z', & \tan \omega &= \cos y' \tan x', \\
\sin p' &= \sin x' \sin y', & \tan \theta &= \cos z' \tan p'.
\end{aligned}$$

[Translator's note: in the scan, $\tan x'$ in the formula for $\tan\omega$ was misprinted and corrected in ink in the margin to $\operatorname{tang} x'$.]

If one therefore wishes to express $r, \omega, \theta$ in terms of $x, y, z$, one has the equations

$$\left\{
\begin{aligned}
\sin r' &= \sin x' \sin y' \sin z', \\
\tan \omega &= \cos y' \tan x', \\
\sin \theta &= \frac{1}{\cos r'} \sin x' \sin y' \cos z',
\end{aligned}
\right. \tag{36.}$$

and if one wishes to express $x, y, z$ in terms of $r, \omega, \theta$, one has

$$\left\{
\begin{aligned}
\cos x' &= \cos r' \cos \omega \cos \theta, \\
\cot y' &= \frac{\cos r' \sin \omega \cos \theta}{\sqrt{(1 - \cos^2 r' \cos^2 \theta)}}, \\
\cot z' &= \cot r' \sin \theta.
\end{aligned}
\right. \tag{37.}$$

Varying the angles $\theta, \omega$ by infinitely small increments $d\theta, d\omega$,

[p. 310]

the radii $r, p$ will describe arcs [see equation (33.)]

$$d\theta \cot r', \qquad d\omega \cot p',$$

of which the second, divided by $\sin z'$ [see equation (27.)], will give the arc that the radius $r$ describes on account of the increment $d\omega$. The product of the two infinitely small arcs that the radius $r$ thus traverses, multiplied by $dr$, will be the differential element of the volume $P$ of the solid. Therefore

$$d^3 P = dr\,d\omega\,d\theta \cot r' \frac{\cot p'}{\sin z'}.$$

But in the triangle whose legs are $p, z$ and hypotenuse $r$, we have by equations (3.), (5.):

$$\tan r' = \tan z' \sin \theta, \qquad \tan \theta = \cos z' \tan p',$$

after which

$$d^3 P = \tfrac{1}{4} dr\,d\omega\,d\theta \cos \theta \left(e^r - e^{-r}\right)^2. \tag{38.}$$

One could arrive at this expression for $d^3 P$ starting from that which we gave above (34.) and using equations (36.) or (37.) for the transformation of coordinates according to a well-known method.

Let us now propose to evaluate the volume of a cone with a plane base. Let us call $h$ its height and $c$ its slant edge, and let the foot of the height be at the same time the center of polar coordinates, so that $r$ is the radius drawn from this center to a point of the slant edge, $\theta$ the angle that the radius $r$ makes with the base of the cone, and $\omega$ the angle that the projection of $r$ onto this base makes with a fixed line in this plane drawn from the center of coordinates. Let $\varphi$ also be the angle at the vertex of the cone between the lines $h, c$.

Integrating equation (38.) with respect to $r$ and from $r = 0$, we find

$$2 d^2 P = \cos \theta \left(\frac{\cos r'}{\sin^2 r'} - \log \cot\tfrac{1}{2}r\right) d\omega\,d\theta. \tag{39.}$$

[Translator's note: $\log\cot\tfrac{1}{2}r$ is printed without the prime on $r'$.]

In the triangle whose sides are $h, r$, with $\varphi$ the angle opposite $r$ and $\frac{1}{2}\pi - \theta$ the angle between $h, r$, we have by the third of equations (13.):

$$\cos r' = \frac{\cos h'}{\cot \varphi \cos \theta \sin h' + \sin \theta};$$

after which

$$\begin{aligned}
2\left(\frac{d^2 P}{d\omega\,d\theta}\right) &= \frac{\cos h' \cos \theta (\cot \varphi \cos \theta \sin h' + \sin \theta)}{(\cot \varphi \cos \theta \sin h' + \sin \theta)^2 - \cos^2 h'} \\
&\quad - \tfrac{1}{2}\cos \theta \log\left(\frac{\cot \varphi \cos \theta \sin h' + \sin \theta + \cos h'}{\cot \varphi \cos \theta \sin h' + \sin \theta - \sin h'}\right).
\end{aligned}$$

[Translator's note: in the denominator inside the logarithm, $-\sin h'$ is a misprint for $-\cos h'$; it is correctly printed $-\cos h'$ on p. 311.]

[p. 311]

This equation, multiplied by $d\theta$ and integrated with respect to $\theta$ from $\theta = 0$, gives

$$\begin{aligned}
2\left(\frac{dP}{d\omega}\right) &= \int \frac{\cos h' \sin h' \cot \varphi\,d\theta}{(\cot \varphi \cos \theta \sin h' + \sin \theta)^2 - \cos^2 h'} \\
&\quad - \tfrac{1}{2}\sin \theta \log\left(\frac{\cot \varphi \cos \theta \sin h' + \sin \theta + \cos h'}{\cot \varphi \cos \theta \sin h' + \sin \theta - \cos h'}\right).
\end{aligned}$$

If one sets here $\cot\varphi \sin h' = \cot\lambda$ and extends the integration up to $\theta = \frac{1}{2}\pi$, one has

$$\begin{aligned}
2\left(\frac{dP}{d\omega}\right) &= \sin h' \cos h' \int_0^{\frac{1}{2}\pi} \frac{d\theta \sin^2 \lambda \cot \varphi}{\sin^2(\theta - \lambda) - \sin^2 \lambda \cos^2 h'} - \tfrac{1}{2}\log\left(\frac{1 + \cos h'}{1 - \cos h'}\right) \\
&= -h + \frac{\cos \lambda}{2\sqrt{(1 - \cos^2 h' \sin^2 \lambda)}} \log\left\{\frac{1 + \dfrac{\cos \lambda \cos h'}{\sqrt{(1 - \sin^2 \lambda \cos^2 h')}}}{1 - \dfrac{\cos \lambda \cos h'}{\sqrt{(1 - \sin^2 \lambda \cos^2 h')}}} \cdot \frac{1 + \dfrac{\sin^2 \lambda \cos h'}{\cos \lambda \sqrt{(1 - \sin^2 \lambda \cos^2 h')}}}{1 - \dfrac{\sin^2 \lambda \cos h'}{\cos \lambda \sqrt{(1 - \sin^2 \lambda \cos^2 h')}}}\right\} \\
&= -h + \frac{\cos \lambda}{2\sqrt{(1 - \cos^2 h' \sin^2 \lambda)}} \log\left(\frac{\cos \lambda + \cos h'\sqrt{(1 - \sin^2 \lambda \cos^2 h')}}{\cos \lambda - \cos h'\sqrt{(1 - \sin^2 \lambda \cos^2 h')}}\right).
\end{aligned}$$

However, the assumed value of $\cot\lambda$ gives us

$$\sqrt{(1 - \sin^2 \lambda \cos^2 h')} = \frac{\sin h'}{\sqrt{(1 - \cos^2 \varphi \cos^2 h')}}, \qquad \cos \lambda = \frac{\cos \varphi \sin h'}{\sqrt{(1 - \cos^2 \varphi \cos^2 h')}}.$$

After which one obtains

$$2\left(\frac{dP}{d\omega}\right) = \tfrac{1}{2}\cos \varphi \log\left(\frac{\cos \varphi + \cos h'}{\cos \varphi - \cos h'}\right) - h.$$

In the right triangle whose sides are $h, c$ and the angle between them is $\varphi$, we have by equation (4.):

$$\cos h' = \cos c' \cos \varphi, \tag{40.}$$

consequently,

$$2\left(\frac{dP}{d\omega}\right) = c \cos \varphi - h. \tag{41.}$$

If the base of the cone is a circle, the quantities $c$ and $\varphi$ are constants. In this case, integrating with respect to $\omega$ from $\omega = 0$ to $\omega = 2\pi$ gives the volume of a right circular cone:

$$P = \pi(c \cos \varphi - h).$$

Substituting into it the value of $h$ drawn from equation (40.), one has

$$P = \pi\left\{c \cos \varphi - \tfrac{1}{2}\log\left(\frac{1 + \cos \varphi \cos c'}{1 - \cos \varphi \cos c'}\right)\right\},$$

or else

$$P = \pi\left\{c \cos \varphi - \tfrac{1}{2}\log\left(\frac{1 + \cos^2\tfrac{1}{2}\varphi (e^{2c} - 1)}{1 + \sin^2\tfrac{1}{2}\varphi (e^{2c} - 1)}\right)\right\}.$$

Carrying the approximation up to $c^3$, one finds

$$P = \tfrac{1}{3}\pi c^3 \sin^2 \varphi \cos \varphi,$$

the volume of the cone as found in ordinary geometry.

[p. 312]

Moreover, whatever the shape of the base may be, equation (41.) always gives us the volume of the cone:

$$P = \tfrac{1}{2}\int (c \cos \varphi - h)\,d\omega, \tag{42.}$$

where $c$ is the slant edge of the cone, $h$ its height, $\varphi$ the angle between $c$ and $h$, and $\omega$ the angle that a plane passing through $h$ and $c$ describes around $h$, the integral extending over the entire base.

Let us take up again the expression (39.):

$$2\left(\frac{d^2 P}{d\omega\,d\theta}\right) = \cos \theta \left(\frac{\cos r'}{\sin^2 r'} - r\right).$$

If it is at the vertex of the cone that the lines $r$ (Fig. 7.) now take their origin, and $\theta$ is the angle between $r$ and its projection $p$ onto a plane passing through the height $h$ in which the angle $\omega$ is measured from the line $h$, one will have in the right triangle whose sides $p, r$ intercept the angle $\theta$, by equation (4.):

$$\cos r' \cos \theta = \cos p'. \tag{43.}$$

Substituting the value of $\cos r'$ drawn from this last equation into the expression for $d^2 P$, we have

$$4\left(\frac{d^2 P}{d\omega\,d\theta}\right) = \frac{2\cos p' \cos^2 \theta}{\cos^2 \theta - \cos^2 p'} - \cos \theta \log\left(\frac{\cos \theta + \cos p'}{\cos \theta - \cos p'}\right),$$

and multiplying by $d\theta$, then integrating with respect to $\theta$ from $\theta = 0$,

$$4\left(\frac{dP}{d\omega}\right) = \frac{1}{\sin p'} \log\left(\frac{1 + \cot p' \tan \theta}{1 - \cot p' \tan \theta}\right) - \sin \theta \log\left(\frac{\cos \theta + \cos p'}{\cos \theta - \cos p'}\right).$$

Joining the endpoints of the lines $p$ and $h$, $p$ and $r$, $r$ and $h$ by the lines $x, y, \varrho$, of which the first two are perpendicular to each other, we have for the two right triangles to which $p$ serves as a common side, by equations (1.), (5.):

$$\sin p' = \sin h' \sin x', \qquad \tan \omega = \cos x' \tan h', \qquad \tan \theta = \cos y' \tan p'.$$

With the help of these equations and making use of equation (43.), we find

$$2\left(\frac{dP}{d\omega}\right) = \frac{y}{\sin h' \sin x'} - r \sin \theta.$$

And if we wish to retain only the variables $x', y'$ and to this end we substitute [see equations (36.)]:

$$\begin{aligned}
\cos r' &= \sqrt{(1 - \sin^2 h' \sin^2 x' \sin^2 y')}, \\
\sin \theta &= \frac{\sin h' \sin x' \cos y'}{\cos r'}, \\
d\omega &= -\frac{dx' \sin x' \sin h' \cos h'}{1 - \sin^2 h' \sin^2 x'},
\end{aligned}$$

we find

[p. 313]

$$dP = -\tfrac{1}{2}\cos h' \frac{dx' \log \cot\tfrac{1}{2}y'}{1 - \sin^2 h' \sin^2 x'} + \sin^2 h' \cos h' \frac{2\,dx'\cdot r \cos y' \sin^2 x'}{2\cos r' (1 - \sin^2 h' \sin^2 x')}.$$

[Translator's note: the factor $2$ appears in both numerator and denominator of the second fraction in the original print, cancelling out in Eq. (45.) below.]

This expression for $dP$, integrated from $x' = \frac{1}{2}\pi$ until $y'$ becomes $\frac{1}{2}\pi$, gives the part of the cone intercepted between two perpendicular planes passing through the height $h$. At the same time, equation (42.) furnishes us another expression for this quarter of the cone, namely

$$P = \tfrac{1}{2}\int_0^{\frac{1}{2}\pi} (r \cos \varphi - h)\,d\psi,$$

where $\varphi$ is the angle between $r$ and $h$, and $\psi$ is the angle opposite $y$ in the right triangle whose legs are $x, y$. The mutual dependence of the variables entering into the two expressions is determined by the equations

$$\sin r' = \sin h' \sin x' \sin y', \qquad \tan \psi = \cos y' \tan x', \qquad \cos r' \cos \varphi = \cos h'.$$

If the base of the cone is a circle whose radius is $\varrho$, the quantities $\varrho, r, \varphi$ are constants, and one has

$$\sin \varrho' = \sin x' \sin y', \qquad P = \tfrac{1}{4}\pi(r \cos \varphi - h), \tag{44.}$$

and the other expression for $P$ will be

$$P = \tfrac{1}{2}\cos h' \int_{\varrho'}^{\frac{1}{2}\pi} \frac{dx' \log \cot\tfrac{1}{2}y'}{1 - \sin^2 h' \sin^2 x'} + \frac{r \sin^2 h' \cos h'}{2\cos r'} \int_{\varrho'}^{\frac{1}{2}\pi} \frac{dx' \cos y' \sin^2 x'}{1 - \sin^2 h' \sin^2 x'}. \tag{45.}$$

Then one finds

$$\begin{aligned}
\int_{\varrho'}^{\frac{1}{2}\pi} \frac{dx' \cos y' \sin^2 x'}{1 - \sin^2 h' \sin^2 x'} &= \int_{\varrho'}^{\frac{1}{2}\pi} \frac{dx' \sin x' \sqrt{(\cos^2 \varrho' - \cos^2 x')}}{1 - \sin^2 h' \sin^2 x'} \\
&= \cos^2 \varrho' \int_0^{\frac{1}{2}\pi} \frac{dz \sin^2 z}{\cos^2 h' + \sin^2 h' \cos^2 \varrho' \cos^2 z} \\
&= \frac{\pi(\cos r' - \cos h')}{2\cos h' \sin^2 h'}.
\end{aligned}$$

Consequently one of the values of $P$ will be

$$P = \tfrac{1}{2}\cos h' \int_{\varrho'}^{\frac{1}{2}\pi} \frac{dx' \log \cot\tfrac{1}{2}y'}{1 - \sin^2 h' \sin^2 x'} + \frac{\pi r(\cos h' - \cos r')}{4\cos r'},$$

and the other

$$P = \tfrac{1}{4}\pi r\left(r\frac{\cos h'}{\cos r'} - 1\right).$$

[Translator's note: the sign of $(\cos h' - \cos r')$ in the first display is reversed relative to $(\cos r' - \cos h')$ above, and the second display misprints $r(\cdots - 1)$ for $r\frac{\cos h'}{\cos r'} - h$, i.e. $P = \frac{1}{4}\pi\left(r\frac{\cos h'}{\cos r'} - h\right)$, as used in the comparison immediately below.]

Comparison of these two values gives

$$\int_{\varrho'}^{\frac{1}{2}\pi} \frac{dx' \log \cot\tfrac{1}{2}y'}{1 - \sin^2 h' \sin^2 x'} = \tfrac{1}{2}\pi(r - h).$$

After substituting here the value of $x'$ in terms of $y'$ and dropping the primes on the letters, one has

$$\int_\varrho^{\frac{1}{2}\pi} \frac{\sin y \cos y \log \cot\tfrac{1}{2}y\,dy}{(\sin^2 y - \sin^2 r)\sqrt{(\sin^2 y - \sin^2 \varrho)}} = \frac{\pi \log(\cot\tfrac{1}{2}h \tan\tfrac{1}{2}r)}{2\sin \varrho \cos h}, \tag{46.}$$

where $\sin r = \sin h \sin \varrho$. This definite integral has not yet been noticed, it seems to me, in all its generality. One finds a few special cases of it

[p. 314]

in the supplement to the *Exercices de calcul intégral* by *Legendre*. Although we have arrived at the knowledge of integral (46.) only with the aid of imaginary geometry, nevertheless this route already indicates the means of arriving at it analytically. Moreover, one can find this integral in a shorter way by considering the double integral

$$\iint \frac{dp\,d\varphi \sin^2 \varphi}{(1 - p^2 \sin^2 \varphi)(1 - n^2 \sin^2 \varphi)},$$

taken from $p = 0$, $\varphi = 0$ up to $\varphi = \frac{1}{2}\pi$, while the other value of $p$ that is to serve as limit remains undetermined. After integrating once with respect to $p$ and once with respect to $\varphi$, one must set

$$\sin \varphi = \frac{\cos y}{\cos \varrho}, \qquad p = \cos \varrho, \qquad n = \frac{\cos \varrho}{\cos r}.$$

Equation (46.), after the substitution

$$\tan \varphi = \frac{\sqrt{(\sin^2 y - \sin^2 \varrho)}}{\sin \varrho \cos h}, \qquad \sin \gamma = \frac{\cos \varrho}{\cos r},$$

and after integrating by parts, gives us

$$\int_0^\gamma \frac{\varphi\,d\varphi \sin \varphi}{(1 - \sin^2 h \sin^2 \varphi)\sqrt{(\sin^2 \gamma - \sin^2 \varphi)}} = \frac{\pi \log\left(\dfrac{\cos h + \sqrt{(1 - \sin^2 \gamma \sin^2 h)}}{2\cos \gamma \cos^2\tfrac{1}{2}h}\right)}{2\cos h \sqrt{(1 - \sin^2 \gamma \sin^2 h)}}.$$

The value of this last integral admits an expansion in a series ordered according to powers of $\sin h$, in which the coefficient of $\sin h$ with positive integer exponent $n$ is always less than

$$\tfrac{1}{2}\pi \sin^n \gamma \log\frac{1}{\cos \gamma}.$$

Consequently, the value of the integral of which we speak also remains valid when one puts $\frac{1}{\sin h}$ in place of $\sin h$ and regards $\sin h > \sin \gamma$ at the same time. Passing then from imaginary quantities to real quantities, one finds

$$\int_0^\gamma \frac{\varphi\,d\varphi \sin \varphi}{(\sin^2 h - \sin^2 \varphi)\sqrt{(\sin^2 \gamma - \sin^2 \varphi)}} = \frac{\pi\left[h - \arccos\left(\dfrac{\cos h}{\cos \gamma}\right)\right]}{2\cos h \sqrt{(\sin^2 h - \sin^2 \gamma)}}.$$

For $h = \frac{1}{2}\pi$, both integrals identically become

$$\int_0^\gamma \frac{\varphi\,d\varphi \sin \varphi}{\cos^2 \varphi \sqrt{(\sin^2 \gamma - \sin^2 \varphi)}} = \frac{\pi \sin^2\tfrac{1}{2}\gamma}{\cos \gamma}.$$

In expression (44.) for the volume of the right circular cone, if one introduces other quantities pertaining to the cone, such as

[p. 315]

the radius $\varrho$ of the base and the angle $\alpha$ which the radius $\varrho$ forms with the slant edge $r$, one has by equations (4.) and (5.):

$$\cos r' \cos \alpha = \cos \varrho', \qquad \tan \alpha = \cos h' \tan \varrho',$$

and then, multiplying equation (44.) by $4$ to obtain the volume of the entire cone,

$$P = \tfrac{1}{2}\pi\left[\frac{\sin \alpha}{\sin \varrho'}\log\left(\frac{\cos \alpha + \cos \varrho'}{\cos \alpha - \cos \varrho'}\right) - \log\left(\frac{\tan \varrho' + \tan \alpha}{\tan \varrho' - \tan \alpha}\right)\right],$$

or else

$$\frac{2}{\pi} P = \frac{\sin \alpha}{\sin \varrho'}\log\left[\cot\tfrac{1}{2}(\varrho' + \alpha) \cot\tfrac{1}{2}(\varrho' - \alpha)\right] - \log\frac{\sin(\varrho' + \alpha)}{\sin(\varrho' - \alpha)}.$$

As the height $h$ of the cone increases, the angle $\alpha$ also increases and approaches $\varrho'$ until finally the difference $\varrho' - \alpha$ becomes imperceptible. In this case, retaining only the first power of $\varrho' - \alpha$, we have

$$\frac{2}{\pi} P = \frac{\varrho' - \alpha}{\sin \alpha}\log(\varrho' - \alpha) - 2\pi \log \sin \alpha,$$

[Translator's note: in the second term on the right, the factor $\pi$ is superfluous given the $\frac{2}{\pi}$ on the left, as confirmed by the next line $P = -\pi\log\sin\alpha$.] and for $h = \infty$:

$$P = -\pi \log \sin \alpha.$$

For any other infinite cone whose base is not a circle, one therefore has

$$P = -\tfrac{1}{2}\int d\omega \log \sin \alpha, \tag{47.}$$

where $\omega$ is the angle that the plane passing through the axis of the cone describes around this axis, and $\alpha$ is the angle that the slant edge makes with its projection onto the plane of the base.

On the other hand, still supposing $h = \infty$ and consequently $h' = 0$, equation (45.) gives us

$$P = \tfrac{1}{2}\int dx' \log \cot\tfrac{1}{2}y'.$$

Equating the two expressions for $P$, we have because $\varrho' = \alpha$:

$$\int d\omega \log \sin \varrho' = \int dx' \log \cot\tfrac{1}{2}y', \tag{48.}$$

where, the limits of the first integral being $\omega = 0$ and $\omega = \frac{1}{2}\pi$, those of the other must correspond to $y' = \frac{1}{2}\pi$, $x' = \frac{1}{2}\pi$. Here the dependence of the quantities entering under the integral signs is determined by means of the right triangle of which $x, y$ are the legs, $\varrho$ the hypotenuse, and $\omega$ the angle opposite $y$. Consequently, by equations (1.), (5.), one has

$$\sin \varrho' = \sin x' \sin y', \qquad \tan \omega = \cos y' \tan x'.$$

When the base of the cone is a circle, the radius $\varrho$ is a constant, and

$$dx' = -\frac{dy' \cot y' \sin \varrho'}{\sqrt{(\sin^2 y' - \sin^2 \varrho')}}.$$

[p. 316]

After which

$$\frac{\pi \log \sin \varrho'}{\sin \varrho'} = \int_{\varrho'}^{\frac{1}{2}\pi} \frac{dy' \cot y' \log \cot\tfrac{1}{2}y'}{\sqrt{(\sin^2 y' - \sin^2 \varrho')}},$$

where $\varrho'$ is an arbitrary constant. This integral is already included as a special case in the more general integral (46.), when one supposes $r, h$ in the latter to be infinitely small.

In equation (48.), $y'$ is an arbitrary function of $x'$ constrained only by the single condition of making the value of $x'$ real when $y' = \frac{1}{2}\pi$. For example, let us suppose

$$\sin^2 \alpha = \sin^2 x' \sin^2 y' + \sin^2 \beta \cos^2 x',$$

where $\alpha, \beta$ are constants. After this we find

$$\sin^2 \varrho = \frac{\sin^2 \alpha - \sin^2 \beta \cos^2 \omega}{1 - \sin^2 \beta \cos^2 \omega},$$

$$\begin{aligned}
\frac{1}{2\sqrt{(\sin^2 \alpha - \sin^2 \beta)}} &\int_0^{\frac{1}{2}\pi} d\omega \log\left(\frac{\sin^2 \alpha - \sin^2 \beta \cos^2 \omega}{1 - \sin^2 \beta \cos^2 \omega}\right) \\
&= \int_\alpha^{\frac{1}{2}\pi} \frac{dy \cos y \sin y \log \cot\tfrac{1}{2}y}{(\sin^2 y - \sin^2 \beta)\sqrt{(\sin^2 y - \sin^2 \alpha)}}.
\end{aligned}$$

Substituting here the value of the second integral which we found above (46.), one has

$$\int_0^{\frac{1}{2}\pi} d\omega \log\left(\frac{\sin^2 \alpha - \sin^2 \beta \cos^2 \omega}{1 - \sin^2 \beta \cos^2 \omega}\right) = \pi \log\left(\cot\tfrac{1}{2}\gamma \tan\tfrac{1}{2}\beta\right),$$

where $\sin\beta = \sin\alpha \sin\gamma$. One concludes from this, whatever the angles $\alpha < \frac{1}{2}\pi$, $\beta < \frac{1}{2}\pi$, that

$$\int_0^{\frac{1}{2}\pi} d\omega \log\left(\frac{1 - \sin^2 \alpha \cos^2 \omega}{1 - \sin^2 \beta \cos^2 \omega}\right) = 2\pi \log\left(\frac{\cos\tfrac{1}{2}\alpha}{\cos\tfrac{1}{2}\beta}\right).$$

Integrating by parts, one deduces from this

$$\int_0^{\frac{1}{2}\pi} \frac{\omega\,d\omega \sin \omega \cos \omega}{(1 - \sin^2 \alpha \cos^2 \omega)(1 - \sin^2 \beta \cos^2 \omega)} = \frac{\pi}{\cos^2 \alpha - \cos^2 \beta} \log\left(\frac{\cos\tfrac{1}{2}\alpha}{\cos\tfrac{1}{2}\beta}\right),$$

or again

$$\int_0^\pi \frac{\omega\,d\omega \sin \omega}{(1 - \cos \alpha \cos \omega)(1 - \cos \beta \cos \omega)} = \frac{\pi}{\sin\tfrac{1}{2}(\alpha + \beta)\sin\tfrac{1}{2}(\alpha - \beta)} \log\left(\frac{1 + \tan\tfrac{1}{2}\alpha}{1 + \tan\tfrac{1}{2}\beta}\right).$$

For $\alpha = \beta$, this integral reduces to

$$\int_0^\pi \frac{\omega\,d\omega \sin \omega}{(1 - \cos \alpha \cos \omega)^2} = \frac{\pi\sqrt{2}}{\sin \alpha \cos\tfrac{1}{2}\alpha \sin(\tfrac{1}{4}\pi + \tfrac{1}{2}\alpha)},$$

which one can verify on the spot by putting $\pi - \alpha$ and $\pi - \omega$ in place of $\alpha$ and $\omega$.

In equation (42.), which gives

$$dP = \tfrac{1}{2} d\omega (c \cos \varphi - h),$$

the expression for the differential element of a right cone where $h$ is the height of the

[p. 317]

cone, $c$ its slant edge, $\varphi$ the angle between $c$ and $h$, and $\omega$ the angle that the plane passing through $h$ describes around this line: let us now suppose that the base is a right triangle whose legs are $x, y$ (Fig. 8.) and $\omega$ is the angle opposite $y$ in this triangle. In this case the cone becomes a pyramid whose volume will be

$$P = \tfrac{1}{2}\int d\omega (c \cos \varphi - h).$$

One may also take the line $y$ for the height of this pyramid and for its base the triangle whose legs are $x, h$. Calling $\psi$ the angle between $0$ [Translator's note: misprint for $c$.] and $y$, and $\theta$ the angle of the base opposite $h$, one similarly has

$$P = \tfrac{1}{2}\int d\theta (c \cos \psi - y).$$

Comparing the two integrals, one concludes that

$$\int_0 d\omega (c \cos \varphi - h) = \int_0 d\theta (c \cos \psi - y).$$

In the first of these integrals it is $h$ that is a constant, in the other it is $y$, while $\omega, c, \varphi, \theta, \psi$ vary. The dependence of all these quantities among themselves is determined by the following equations, where $p, q$ represent the lines joining $x$ with $y$, and $x$ with $h$:

$$\begin{aligned}
\cos c' \cos \varphi &= \cos h', & \cos c' \cos \psi &= \cos y', \\
\sin c' &= \sin h' \sin p', & \sin c' &= \sin y' \sin q', \\
\tan p' &= \sin y' \sin \omega, & \tan q' &= \tan h' \sin \theta, \\
\tan c' &= \tan p' \sin \varphi, & \tan c' &= \tan q' \sin \psi, \\
\cos p' \cos \omega &= \cos x', & \cos q' \cos \theta &= \cos x', \\
\tan \omega &= \cos y' \tan x', & \tan \theta &= \cos h' \tan x'.
\end{aligned}$$

[Translator's note: in the third row on the left, $\tan p' = \sin y' \sin \omega$ prints $\sin y'$ where $\tan y'$ is expected by symmetry with $\tan q' = \tan h' \sin\theta$.]

If $y = \infty$, then, as was seen above [see equation (47.)],

$$P = -\tfrac{1}{2}\int d\theta \log \sin q', \tag{49.}$$

or else, because of $\cos q' \cos \theta = \cos x'$,

$$P = \tfrac{1}{4}\int_0 d\theta \log\frac{\cos^2 \theta}{\sin(x' - \theta)\sin(x' + \theta)}. \tag{50.}$$

But one can also evaluate $P$ in another way. If we differentiate equation (49.) twice with respect to $\theta$ and $q'$, we have

$$d^2 P = -\tfrac{1}{2} d\theta\,dq' \cot q',$$

then

$$dq' \cot q' = \frac{dx' \sin x' \cos x'}{\cos^2 \theta - \cos^2 x'}.$$

Consequently,

$$d^2 P = -\tfrac{1}{2}\frac{d\theta\,dx' \sin x' \cos x'}{\cos^2 \theta - \cos^2 x'}.$$

[p. 318]

Integrating this equation with respect to $\theta$ and from $\theta = 0$ gives

$$dP = -\tfrac{1}{2} dx' \log\left(\frac{1 + \cot x' \tan \theta}{1 - \cot x' \tan \theta}\right), \tag{51.}$$

and because of $\cot x' \tan \theta = \cos h'$,

$$P = \int^{\frac{1}{2}\pi} h\,dx'. \tag{52.}$$

Substituting here the value of $x'$ in terms of $h$ and $\theta$, we find

$$P = 2\sin 2\theta \int \frac{h\,dh}{e^{2h} + e^{-2h} - 2\cos 2\theta}.$$

Comparing these different expressions (50.), (51.), (52.) for $P$ therefore leads us to establish the equality of the following integrals:

$$\begin{aligned}
\int_0^\theta d\theta \log\frac{\cos^2 \theta}{\sin(x' - \theta)\sin(x' + \theta)} &= \int_{x'}^{\frac{1}{2}\pi} dx' \log\frac{\sin(x' + \theta)}{\sin(x' - \theta)}, \\
\int_{x'}^{\frac{1}{2}\pi} dx' \log\frac{\sin(x' + \theta)}{\sin(x' - \theta)} &= \sin 2\theta \int_0 \frac{h\,dh}{e^{2h} + e^{-2h} - 2\cos 2\theta}.
\end{aligned}$$

To prove the first of these equations, one need only integrate twice: with respect to $\theta$ and with respect to $x'$. The second equation is verified by substituting the value of $h$ in terms of $x'$ and $\theta$, that is,

$$h = \tfrac{1}{2}\log\frac{\sin(x' + \theta)}{\sin(x' - \theta)}.$$

Let us further suppose that the base of the cone is a quadrilateral whose sides $y, x, \xi, \eta$ (Fig. 5.) [Translator's note: Fig. 3 was used on p. 303 for this trirectangular quadrilateral.] are perpendicular to one another in the order of their succession. Let the height of this cone be infinite and perpendicular to the base at the point of junction of the lines $x, \xi$. The volume of the cone will be expressed by equation (52.) by the integral

$$P = -\int y\,dx'.$$

At the same time the volume of this cone will be composed of those of the two other cones whose bases are the triangles formed by $x$ and $y$ with their angles $\beta$, $\frac{1}{2}\pi - \beta$ opposite $y, \eta$. Consequently,

$$P = 2\sin 2\beta \int \frac{y\,dy}{e^{2y} + e^{-2y} - 2\cos 2\beta} + 2\sin 2\beta \int \frac{\eta\,d\eta}{e^{2\eta} + e^{-2\eta} + 2\cos 2\beta}.$$

So that

$$\frac{1}{2\sin 2\beta}\int^{\frac{1}{2}\pi} y\,dx' = \int_0 \frac{y\,dy}{e^{2y} + e^{-2y} - 2\cos 2\beta} + \int \frac{\eta\,d\eta}{e^{2\eta} + e^{-2\eta} + 2\cos 2\beta},$$

where the quantities $\beta, y, x, \eta$ are linked by equations (18.), (25.), (27.), that is,

$$\tan \beta = \cos y' \tan x', \qquad \cos \xi' = \cos y' \sin x', \qquad \tan \eta' = \sin y' \tan x'.$$

Regarding $\beta, \xi'$ as constants and differentiating under

[p. 319]

this supposition the second of these equations, we have

$$dx' = dy' \tan x' \tan y'.$$

Next,

$$dx' = -\tan \beta \frac{dy}{(e^y - e^{-y})^2}.$$

Consequently,

$$\frac{2}{\cos^2 \beta} \int_\xi^y \frac{y\,dy}{(e^y - e^{-y})^2} = \int_0 \frac{y\,dy}{e^{2y} + e^{-2y} - 2\cos 2\beta} + \int_0 \frac{\eta\,d\eta}{e^{2\eta} + e^{-2\eta} + 2\cos 2\beta},$$

where

$$\tan \eta' = \tan \beta \tan y', \qquad \cos \xi' = \frac{\cos y'}{\sqrt{(1 + \cos^2 y' \cot^2 \beta)}},$$

which means

$$\begin{aligned}
\eta &= \log\left[\tfrac{1}{2}\cot\beta (e^y - e^{-y}) + \sqrt{\left(\tfrac{1}{4}\cot^2\beta (e^y - e^{-y})^2 + 1\right)}\right], \\
\xi &= \log\left[\frac{(e^y - e^{-y})\sin\beta + \sqrt{\left[4\sin^2\beta + (e^y - e^{-y})^2\right]}}{\sqrt{\left[4\sin^2\beta + \cos^2\beta (e^y - e^{-y})^2\right]}}\right].
\end{aligned}$$

When $y$ becomes infinite, $\eta$ will do likewise, but then

$$\xi = \log \cot\left(\tfrac{1}{4}\pi - \tfrac{1}{2}\beta\right),$$

$$\int_\xi^\infty \frac{y\,dy}{(e^y - e^{-y})^2} = \cos^2 \beta \int_0^\infty \frac{y\,dy (e^{2y} + e^{-2y})}{e^{4y} + e^{-4y} - 2\cos 4\beta}.$$

We found above that

$$\int^{\frac{1}{2}\pi} y\,dx' = 4\tan\beta \int_0 \frac{y\,dy}{(e^y - e^{-y})^2}.$$

But if in the first of these two integrals one substitutes the value of $y$ drawn from the equation

$$\cos \xi' = \cos y' \sin x',$$

one will have

$$\int^{\frac{1}{2}\pi} y\,dx' = \tfrac{1}{2}\int^{\frac{1}{2}\pi} dx' \log\left(\frac{\sin x' + \cos \xi'}{\sin x' - \cos \xi'}\right) = \tfrac{1}{2}\int dx' \log\left(\frac{\tan(\frac{1}{4}\pi + \frac{1}{2}x' - \frac{1}{2}\xi')}{\tan(\frac{1}{2}x' + \frac{1}{2}\xi' - \frac{1}{4}\pi)}\right).$$

The last integral is the value of

$$\int du \log \tan u - \int dv \log \tan v,$$

the integrals here being taken from $u = \frac{1}{4}\pi + \frac{1}{2}x' - \frac{1}{2}\xi'$ up to $u = \frac{1}{2}\pi - \frac{1}{2}\xi$ [Translator's note: printed without prime on $\xi'$.] and from $v = \frac{1}{2}x' + \frac{1}{2}\xi' - \frac{1}{4}\pi$ up to $v = \frac{1}{2}\xi'$. Now to these two integrals one may also add this one:

$$\int du \log \tan u = 0 \quad \left\{\begin{aligned} u &= \tfrac{1}{2}\pi - \tfrac{1}{2}\xi', \\ u &= \tfrac{1}{2}\xi'. \end{aligned}\right.$$

After this the three integrals unite into a single one $\int du \log \tan u$, taken between the limits $u = \frac{1}{2}x' + \frac{1}{2}\xi' - \frac{1}{4}\pi$, $u = \frac{1}{4}\pi + \frac{1}{2}x' - \frac{1}{2}\xi'$, or, what amounts to the same thing,

$$\int \frac{z\,dz}{e^z + e^{-z}}$$

from $z = \log \cot(\frac{1}{4}\pi + \frac{1}{2}x' - \frac{1}{2}\xi')$ up to $z = \log \cot(\frac{1}{2}x' + \frac{1}{2}\xi' - \frac{1}{4}\pi)$.

[p. 320]

After this we therefore have

$$\int y\,dx' = \tfrac{1}{2}\int \frac{z\,dz}{e^z + e^{-z}},$$

$$\frac{1}{4\sin 2\beta}\int \frac{z\,dz}{e^z + e^{-z}} = \int_0 \frac{y\,dy}{e^{2y} + e^{-2y} - 2\cos 2\beta} + \int_0 \frac{\eta\,d\eta}{e^{2\eta} + e^{-2\eta} + 2\cos 2\beta},$$

the limits of the first integral in this last equation remaining the same. When $y = \infty$, $\eta = \infty$, one has $x' = \frac{1}{2}\beta$, $\xi' = \frac{1}{2}\pi - \beta$, and one finds that

$$\int^\infty \frac{z\,dz}{e^z + e^{-z}} = 2\sin\alpha \int_0^\infty \frac{y\,dy (e^y + e^{-y})}{e^{2y} + e^{-2y} - 2\cos 2\alpha},$$

where $\alpha$ is a constant and where the first integral begins with $z = \log\tan\frac{1}{2}\alpha$.

One could greatly multiply examples of the application of imaginary geometry to the search for integrals, but what I have said so far suffices, I believe, to leave no further doubt as to the truth of the principles established and to recognize some utility in this new branch of geometry.

I can make one further remark of considerable importance for the study of integrals: namely, that every indefinite integral having one of these two forms,

$$\int \frac{dx \sin x \log \cot\tfrac{1}{2}x}{(a^2 - \sin^2 x)\sqrt{(b^2 - \sin^2 x)}}, \qquad \int \frac{x\,dx \sin x}{(a^2 - \sin^2 x)\sqrt{(b^2 - \sin^2 x)}},$$

where $a, b$ are constants, can always be reduced to integrals of the form $\int dx \log \cos x$. One arrives at this result by considering, according to the principles of imaginary geometry, the volume of a pyramid whose base is a triangle, and by reproducing this pyramid through the combination of those whose height is infinite.
