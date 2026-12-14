<!-- AI-drafted translation from the German; section and equation numbers follow the original. -->

*Translated from the German original in* Zeitschrift für Mathematik und Physik *19 (1874), 418–431,
read from the page images of the [Göttinger Digitalisierungszentrum (GDZ)](https://gdz.sub.uni-goettingen.de/id/PPN599415665_0019)
scan (PURL: `http://resolver.sub.uni-goettingen.de/purl?PID=PPN599415665_0019|LOG_0042`).
Draft translation by Antigravity (AI), not yet checked by a second reader. Page numbers of the
original are marked `[p. 418]`–`[p. 431]`. Apparent misprints in the 1874 printing are kept as
printed and flagged in [square-bracketed translator's notes].*

[p. 418]

## XIX. Derivation of the Equations of Motion of Energy in Continuous Bodies

By **Nicolaus Umow**,  
Docent at the University of Odessa.

**1.** Let us imagine an infinitely small volume element in a moving solid elastic, or fluid,
compressible or incompressible medium that is distributed continuously throughout a certain region of
space. This element always possesses a certain quantity of *vis viva*, kinetic energy [Translator's
note: printed *kynetischer Energie*], and a certain quantity of potential energy, that is, the work
given up by the molecular forces of the element upon the return of its particles to their initial
stable equilibrium position. The sum of both energies I shall always designate by the name *energy
of the body element*. My aim in the present memoir is to derive the equations for the transfer, or
for the motion, of energy from one body element to another.

The motion of energy in a body must rest upon the law of its conservation. We obtain the expression
of the law of the motion of energy in an infinitely small body element from the analogous case of
the conservation of the quantity of matter during the motion of a compressible elastic fluid.

First of all it must be remarked that in what follows I expressly exclude the case in which external
forces act upon the particles of the body.

If we denote by $\varrho$ the density of a fluid elastic medium at a point of space and furthermore
by $u, v, w$ the velocities of the fluid along rectangular coordinate axes at the same point, then
the law of conservation of matter in the volume element is expressed [p. 419] by the following
well-known hydrodynamic equation of continuity (*Partielle Differentialgleichungen. Vorlesungen
von Riemann*, 1869):

$$\frac{d\varrho}{dt} + \frac{d(\varrho u)}{dx} + \frac{d(\varrho v)}{dy} + \frac{d(\varrho w)}{dz} = 0, \tag{1}$$

where $t$ denotes time and $x, y, z$ denote rectangular spatial coordinates. I shall denote the
quantity of energy enclosed in a volume element by $J\,dx\,dy\,dz$, and understand by $J$ the
density of energy at a point of space. The increase in a volume element can occur only through its
decrease in neighboring parts; thus we can treat the transfer of a certain quantity of energy from
one part of the body to another completely like the case of the transfer of a certain quantity of
compressible fluid matter. In other words, we can likewise speak of the *velocity of the motion of
energy* and denote its components along the coordinate axes by $e_x, e_y, e_z$. The quantities
$J e_x\,dt\,dy\,dz$, $J e_y\,dt\,dx\,dz$, $J e_z\,dt\,dy\,dx$ represent the quantities of energy
which flow through the three faces $dy\,dz$, $dx\,dz$, $dx\,dy$ of an infinitely small
parallelepiped in an element of time. The law of conservation of energy in the volume element will
evidently be expressed by the following formula, analogous to equation (1):

$$\frac{dJ}{dt} + \frac{d(Je_x)}{dx} + \frac{d(Je_y)}{dy} + \frac{d(Je_z)}{dz} = 0. \tag{I}$$

In this expression the differential quotient $\frac{dJ}{dt}$ with respect to time is taken
partially. As is well known, we can also form the equation

$$\frac{1}{J}\frac{dJ}{dt} + \frac{de_x}{dx} + \frac{de_y}{dy} + \frac{de_z}{dz} = 0, \tag{I bis}$$

where $\frac{dJ}{dt}$ denotes the total differential quotient with respect to time.

These equations (I) and (I bis), derived from general principles, will now be applied to all media
known to us.

**2.** If we multiply equation (I) by the volume element $dx\,dy\,dz$ and integrate over the entire
space filled by the body, we obtain the equation of conservation of energy in the whole body. It
reads:

$$\iiint \frac{dJ}{dt}\,dx\,dy\,dz + \iiint \left(\frac{dJe_x}{dx} + \frac{dJe_y}{dy} + \frac{dJe_z}{dz}\right) = 0, \tag{2}$$

[Translator's note: the volume element $dx\,dy\,dz$ is omitted in the second triple integral as
printed.] or, by integration by parts of the second term:

$$\iiint \frac{dJ}{dt}\,dx\,dy\,dz + \iint J(e_x \cos nx + e_y \cos ny + e_z \cos nz)\,d\sigma = 0. \tag{3}$$

[p. 420] Here $n$ denotes the element of a normal drawn outward to the bounding surface of the
body, and $d\sigma$ denotes the element of the bounding surface.

If we denote by $e_n$ the velocity of energy along the aforementioned normal, we have

$$e_n = e_x \cos nx + e_y \cos ny + e_z \cos nz. \tag{4}$$

From the partial differential equations of motion of the individual particles of a body we can, as
is well known, form the expression for the conservation of energy in the whole body. If we denote
by $\delta J$ the increment of *vis viva* [kinetic energy] in a volume element [Translator's note:
here $\delta J$ temporarily denotes the increment of kinetic energy alone, whereas $J$ elsewhere
denotes the total energy density], by $\delta W$ the increment of the negative of the work of the
molecular forces in the same element, and by $\delta L$ the increment of the work of the external
traction forces acting on the bounding surfaces of the body, then in the case where no external
forces act upon the particles of the body we have the following expression of the conservation of
energy in the whole body:

$$\iiint (\delta J + \delta W)\,d\omega + \iint \delta L\,d\sigma = 0. \tag{5}$$

[Translator's note: with $\delta L$ defined as the work of the external surface tractions, the sign
before $\iint \delta L\,d\sigma$ is negative in Eq. (7) below; thus $+\delta L$ here stands for the
negative of the work done by the external tractions.]

This expression must be identical with expressions (2) and (3). Therefore the double integral in
equation (5), extended over the entire surface of the body, must transform into a triple integral
extended over the entire space filled by the body, which must be identical with the second triple
integral of equation (2).

Our next task will be to carry out this transformation for the cases of solid elastic bodies and of
compressible and incompressible fluid bodies. Once this transformation is carried out, we must
express mathematically the identity of the transformed integral with the second triple integral of
equation (2). The conditions thus found will reveal to us the connection between the motions of
energy and the motions of all particles of the body.

**3. The equations of motion of energy in solid elastic bodies.** Let us denote by $u, v, w$ the
displacements of a particle of a solid elastic body along the coordinate axes, by
$p_{xx}, p_{yy}, p_{zz}$ the normal and by $p_{xy}, p_{yz}, p_{xz}$ the tangential traction forces
acting on the faces of an infinitely small parallelepiped, and by $\varrho$ the density present in
it. The meaning of the two indices attached to the traction forces is well known. Let us further
set:

$$\delta u = \frac{du}{dt} = u', \quad \delta v = \frac{dv}{dt} = v', \quad \delta w = \frac{dw}{dt} = w'. \tag{6}$$

The equation of conservation of energy [5)] in the whole body will in our case be the following:

[p. 421]

$$\begin{aligned}
&\iiint \frac{\varrho}{2}\delta(u'^2 + v'^2 + w'^2)\,d\omega \\
&+ \iiint \left[p_{xx}\frac{d\delta u}{dx} + p_{yy}\frac{d\delta v}{dy} + p_{zz}\frac{d\delta w}{dz} + p_{yz}\left(\frac{d\delta v}{dz} + \frac{d\delta w}{dy}\right)\right. \\
&\qquad\qquad\left. + p_{xz}\left(\frac{d\delta w}{dx} + \frac{d\delta u}{dz}\right) + p_{xy}\left(\frac{d\delta u}{dy} + \frac{d\delta v}{dx}\right)\right] d\omega \\
&- \iint \begin{Bmatrix} \delta u\,(p_{xx}\cos nx + p_{xy}\cos ny + d_{xz}\cos nz) \\ + \delta v\,(p_{xy}\cos nx + p_{yy}\cos ny + p_{yz}\cos nz) \\ + \delta w\,(p_{xz}\cos nx + p_{yz}\cos ny + p_{zz}\cos nz) \end{Bmatrix} d\sigma = 0.
\end{aligned} \tag{7}$$

[Translator's note: the first line of the surface integral prints $d_{xz}\cos nz$, an apparent
misprint for $p_{xz}\cos nz$.]

The two triple integrals of this formula express the increment of energy gained per unit time in
the entire elastic body. Hence the double integral must transform into a triple integral identical
with the second triple integral of equation (2). Indeed, we can transform this double integral into
the following triple integral:

$$-\iiint d\omega \begin{Bmatrix} \dfrac{d}{dx}(p_{xx} u' + p_{xy} v' + p_{xz} w') \\ + \dfrac{d}{dy}(p_{xy} u' + p_{yy} v' + p_{yz} w') \\ + \dfrac{d}{dz}(p_{xz} u' + p_{yz} v' + p_{zz} w') \end{Bmatrix}. \tag{8}$$

It is also easy to prove directly from the partial differential equations of motion of the
particles of an elastic body that the sum of the functions standing under the triple integrals of
expression (7) together with the function standing under the integral signs in expression (8) is
equal to zero. The last-mentioned function must therefore be identical with the one appearing under
the second triple integral of equation (2), that is, with

$$\frac{d(Je_x)}{dx} + \frac{d(Je_y)}{dy} + \frac{d(Je_z)}{dz}. \tag{9}$$

We thereby obtain the following conditions for this identity:

$$\begin{aligned}
-Je_x &= p_{xx} u' + p_{xy} v' + p_{xz} w', \\
-Je_y &= p_{xy} u' + p_{yy} v' + p_{yz} w', \\
-Je_z &= p_{xz} u' + p_{yz} v' + p_{zz} w'.
\end{aligned} \tag{10}$$

No undetermined functions of $(y, z)$, $(z, x)$, $(x, y)$ respectively are added to these
expressions, since no motion of energy can be present when $u' = v' = w' = 0$. Equations (10)
represent the equations of motion of energy in solid elastic bodies.

**4.** Equations (10) can easily be verified on various examples. We shall draw the latter from the
phenomena of wave propagation.

[p. 422] Let us assume that plane waves of longitudinal vibrations propagate in a solid elastic
body. Let, for instance,

$$v = 0, \quad w = 0, \qquad u = A \cos\frac{2\pi}{T}\left(t - \frac{x}{\Omega}\right), \tag{11}$$

where $\Omega$ denotes the unknown speed of propagation of the longitudinal vibrations. Taking
Lamé's elasticity formulas as our basis, we have:

$$\begin{aligned}
p_{xx} &= (\lambda + 2\mu)\frac{du}{dx}, & p_{yz} &= 0, \\
p_{yy} &= \lambda\frac{du}{dx}, & p_{xy} &= 0, \\
p_{zz} &= \lambda\frac{du}{dx}, & p_{xz} &= 0.
\end{aligned} \tag{12}$$

From these values one calculates

$$J = \frac{2\pi^2 A^2}{T^2}\left(\varrho + \frac{\lambda + 2\mu}{\Omega}\right)\sin^2\frac{2\pi}{T}\left(t - \frac{x}{\Omega}\right). \tag{13}$$

[Translator's note: as printed, $\frac{\lambda + 2\mu}{\Omega}$ is a misprint for
$\frac{\lambda + 2\mu}{\Omega^2}$; the correct exponent appears in Eq. (15) immediately below.]

Furthermore, expressions (10) become:

$$\begin{aligned}
-Je_x &= -(\lambda + 2\mu)\frac{4\pi^2 A^2}{\Omega T^2}\sin^2\frac{2\pi}{T}\left(t - \frac{x}{\Omega}\right), \\
-Je_y &= 0, \\
-Je_z &= 0.
\end{aligned} \tag{14}$$

From this we obtain $e_y = 0$, $e_z = 0$; hence $e_x = \Omega$, and substituting this value into
the first of equations (14) gives us

$$\Omega\left(\varrho + \frac{\lambda + 2\mu}{\Omega^2}\right) = \frac{2(\lambda + 2\mu)}{\Omega}, \tag{15}$$

from which the well-known result follows:

$$\Omega^2 = \frac{\lambda + 2\mu}{\varrho}. \tag{16}$$

We shall now turn to the general conclusions concerning the motion of progressive waves that can be
drawn from equations (10). In this case the velocities of energy must be equal to those of the
waves.

If we denote by $B$ the parameter of the wave surfaces and by $dn$ the element of a normal drawn to
one of them, then we have

$$dn = \frac{dB}{\Delta_1 B}, \tag{17}$$

where

$$\Delta_1 B = \left\{\left(\frac{dB}{dx}\right)^2 + \left(\frac{dB}{dy}\right)^2 + \left(\frac{dB}{dz}\right)^2\right\}^{\frac{1}{2}}.$$

Since the normals drawn to different wave surfaces at corresponding points lie in straight lines
and any two arbitrarily [p. 423] chosen waves cut off equal segments from them, we can choose the
parameter $B$ such that

$$dn = dB, \tag{18}$$

that is, such that

$$\Delta_1 B = 1. \tag{19}$$

If we denote by $c$ the speed of the waves, we furthermore have

$$e_x = c\cdot\frac{\dfrac{dB}{dx}}{\Delta_1 B}, \quad e_y = c\cdot\frac{\dfrac{dB}{dy}}{\Delta_1 B}, \quad e_z = c\cdot\frac{\dfrac{dB}{dz}}{\Delta_1 B}. \tag{20}$$

Substituting these values into equations (10), we have

$$\begin{aligned}
-Jc\frac{dB}{dx} &= p_{xx} u' + p_{xy} v' + p_{xz} w', \\
-Jc\frac{dB}{dy} &= p_{xy} u' + p_{yy} v' + p_{yz} w', \\
-Jc\frac{dB}{dz} &= p_{xz} u' + p_{yz} v' + p_{zz} w'.
\end{aligned} \tag{21}$$

These expressions show that

$$-\frac{p_{xx} u' + p_{xy} v' + p_{xz} w'}{Jc}, \quad -\frac{p_{xy} u' + p_{yy} v' + p_{yz} w'}{Jc}, \quad -\frac{p_{xz} u' + p_{yz} v' + p_{zz} w'}{Jc} \tag{22}$$

are the cosines of the angles made by the normal at a point of the wave surface with the coordinate
axes. These quantities therefore remain constant along one and the same ray.

If we substitute the values (20) and (19) into equation (I), and instead of rectangular coordinates
introduce three systems of mutually orthogonal surfaces, one of which represents the system of wave
surfaces, and take into account the conditions of orthogonality together with equation (19), we
shall obtain

$$\frac{1}{c}\frac{dJ}{dt} + J\Delta_2 B + \frac{dJ}{dB} = 0. \tag{23}$$

If we further denote by $h_1, h_2$ the differential parameters of the first order of the surfaces
belonging to the two other systems of orthogonal surfaces, then as is well known we have

$$\Delta_2 B = \Delta_1 B_1 h_1 h_2 \frac{d}{dB}\left(\frac{\Delta_1 B}{h_1 h_2}\right) \tag{24}$$

[Translator's note: printed $\Delta_1 B_1$; the subscript $1$ on $B_1$ is an apparent misprint for
$\Delta_1 B$.] or, on account of (19),

$$\Delta_2 B = -\frac{d(\log h_1 h_2)}{dB}. \tag{25}$$

[p. 424] Therefore the general integral of the first-order partial differential equation (23) will
have the following form:

$$J = h_1 \cdot h_2\, f(A - B, \varrho_1, \varrho_2), \tag{26}$$

where $\varrho_1, \varrho_2$ are the parameters of the two other systems of orthogonal surfaces and
$f$ denotes an arbitrary function. [Translator's note: here $A$ stands for $ct$, as seen from Eq.
(27) below.] Equation (26) gives us the expression for the energy in the case of progressive waves
at one and the same point of space. It shows, for example, that for spherical waves the energy will
decrease with increasing distance as $\frac{1}{r^2}$ (since in this case $h_1 \cdot h_2$ decreases
as $\frac{1}{r^2}$), and for cylindrical waves as $\frac{1}{r}$.

If in (26) we substitute the value

$$B = A + c_1, \tag{27}$$

we obtain the general integral of equation (I bis), that is, the expression for the energy

$$J = h_1 \cdot h_2\, f(\varrho_1, \varrho_2) \tag{28}$$

for a point of the wave surface which is engaged in progressive motion with that surface.

Multiplying this expression by the volume element

$$d\omega = \frac{dB \cdot d\varrho_1\,d\varrho_2}{h_1 h_2}, \tag{29}$$

we find that one and the same quantity of energy always progresses with one and the same wave
surface.

**4.** [Translator's note: this second section is also numbered **4.** in the original printing,
duplicating section 4 on p. 421.] I now return to the general laws of the motion of energy in solid
elastic bodies. Let us imagine in the interior of such a body an infinitely small surface element
whose normal we denote by $n$ and upon which a stress force $P$ acts; then as is well known we have

$$\begin{aligned}
P\cos(Px) &= p_{xx}\cos(nx) + p_{xy}\cos(ny) + p_{xz}\cos(nz), \\
P\cos(Py) &= p_{xy}\cos(nx) + p_{yy}\cos(ny) + p_{yz}\cos(nz), \\
P\cos(Pz) &= p_{xz}\cos(nx) + p_{yz}\cos(ny) + p_{zz}\cos(nz).
\end{aligned} \tag{30}$$

Multiplying these expressions by $u', v', w'$ and adding, we obtain with regard to equations (10)

$$P \cdot i \cos(i, P) = -Je\cos(e, n), \tag{31}$$

where $i$ denotes the velocity of the center of gravity of the element and $e$ the velocity of the
motion of energy. If we call the component of the velocity $i$ taken along the direction of the
stress force $P$ by $i_p$, and the component of the velocity $e$ of energy along the direction of
the normal which is *opposite* to that of the stress force $P$ by $e_n$, then we have

$$P i_p = J e_n. \tag{32}$$

[p. 425] The quantity $J e_n$ denotes the quantity of energy which at a given instant of time flows
through the surface element in the direction of its normal, referred to unit time. Denoting this
quantity by $q_n$, we have

$$i_p = \frac{q_n}{P}. \tag{33}$$

This expression also holds for the surface of the body, and provides us with a means of calculating
the velocity $i_p$ of a point of the surface from the given magnitudes of the tension or pressure
to which the body is subjected at a point of its surface, and from the quantity $J e_n$ of energy
entering the body.

It follows, for example, that if the quantity of energy per unit time entering the body at a given
time through a point of the surface equals one kilogram-meter in $1''$, and the pressure $P$ is
normal and equal to one atmosphere, i.e. $10334$ kilograms per square meter, then the absolute
value of the velocity $i_p$ becomes equal to $0.096$ millimeters in $1''$.

Expression (33) entitles us to conclude that the velocities $i_p$ of the surface particles of any
solid elastic bodies are equal to one another when they are under the same normal tensions or
pressures and the quantities of energy entering or leaving the body are the same.

Expression (31) further shows us that the quantity of energy flowing in the direction of the normal
to a surface element is equal to the negative of the work performed at a given instant by the
stress force acting on the element. (Tensions must, as is well known, be reckoned positive, while
pressures are reckoned negative.)

**5. The equations of motion of energy in fluid bodies.** Let us first consider fluid bodies
without regard to the so-called internal friction of their particles. If we denote by $u, v, w$ the
velocities of a fluid particle along the coordinate axes at one and the same point of space, by $p$
the pressure, and by $\varrho$ the density, then we have the following hydrodynamic equations:

$$\begin{aligned}
-\frac{1}{\varrho}\frac{dp}{dx} &= \frac{du}{dt} + u\frac{du}{dx} + v\frac{du}{dy} + w\frac{du}{dz}, \\
-\frac{1}{\varrho}\frac{dp}{dy} &= \frac{dv}{dt} + u\frac{dv}{dx} + v\frac{dv}{dy} + w\frac{dv}{dz}, \\
-\frac{1}{\varrho}\frac{dp}{dz} &= \frac{dw}{dt} + u\frac{dw}{dx} + v\frac{dw}{dy} + w\frac{dw}{dz}.
\end{aligned} \tag{34}$$

We again leave out of consideration the case in which external forces act upon the fluid particles.
For the interior of the fluid the following equations also hold:

[p. 426]

$$\begin{aligned}
\frac{d\varrho}{dt} + \frac{d(\varrho u)}{dx} + \frac{d(\varrho u)}{dy} + \frac{d(\varrho u)}{dz} &= 0, \\
\frac{1}{\varrho}\frac{d\varrho}{dt} + \frac{du}{dx} + \frac{dv}{dy} + \frac{dw}{dz} &= 0.
\end{aligned} \tag{35}$$

[Translator's note: the first line of Eq. (35) prints $\frac{d(\varrho u)}{dy}$ and
$\frac{d(\varrho u)}{dz}$ instead of $\frac{d(\varrho v)}{dy}$ and $\frac{d(\varrho w)}{dz}$. In
the second line, $\frac{d\varrho}{dt}$ is the total (material) derivative, as in Eq. (I bis).]

Multiplying equations (34) by $u\,dt$, $v\,dt$, $w\,dt$ respectively, adding, and integrating the
resulting expression over the entire extent of the fluid body, we arrive by integration by parts
[Translator's note: printed *prartielle Integration*] at the expression for the conservation of
energy in the whole body, upon also introducing the cubic dilatation $\Theta$:

$$\iiint \left[\frac{d}{dt}\left\{\frac{\varrho(u^2 + v^2 + w^2)}{2} - p\Theta\right\}\right] d\omega + \iint \left[\frac{\varrho(u^2 + v^2 + w^2)}{2} + p\right][u\cos nx + v\cos ny + w\cos nz]\,d\sigma = 0, \tag{36}$$

where the double integral is extended over the entire surface of the body and $n$ denotes the
normal to a surface element. The triple integral of this expression represents the increase of
energy in all body elements: the first term of the function standing under the triple integral sign
represents the change of *vis viva* [kinetic energy] in the interior of a body element, while the
second term expresses the change of the work performed by the pressure forces. It follows from this
that the double integral of expression (36) denotes the quantity of energy entering or leaving
through the surface of the body. This last integral must therefore be identical with that of
expression (3) [Translator's note: printed *mit denjenigen* for *mit demjenigen*]. First, it
transforms into a triple integral

$$\iiint d\omega \begin{Bmatrix} \dfrac{d}{dx}\left[u\left(p + \dfrac{\varrho(u^2 + v^2 + w^2)}{2}\right)\right] \\ + \dfrac{d}{dy}\left[v\left(p + \dfrac{\varrho(u^2 + v^2 + w^2)}{2}\right)\right] \\ + \dfrac{d}{dz}\left[w\left(p + \dfrac{\varrho(u^2 + v^2 + w^2)}{2}\right)\right] \end{Bmatrix}. \tag{37}$$

The function appearing under the integral sign in this expression represents the quantity of energy
(taken per unit time) entering a body element. The correctness of this conclusion can also be
proved directly by transforming the function appearing under the triple integral sign of expression
(36) by means of the fundamental hydrodynamic equations.

Consequently, the function appearing under the integral sign in expression (37) must be identical
with that of the second triple integral of equation (2), namely with

$$\frac{d(Je_x)}{dx} + \frac{d(Je_y)}{dy} + \frac{d(Je_z)}{dz}.$$

This identity is satisfied if we set

[p. 427]

$$Je_x = u\left(p + \frac{\varrho i^2}{2}\right), \quad Je_y = v\left(p + \frac{\varrho i^2}{2}\right), \quad Je_z = w\left(p + \frac{\varrho i^2}{2}\right), \tag{37}$$

[Translator's note: equation number (37) is used twice in the original, on p. 426 and here on
p. 427.] where

$$i^2 = u^2 + v^2 + w^2. \tag{38}$$

Thus equations (37) represent the laws of the motion of energy in fluid bodies.

From these, denoting further by $c$ the speed of energy, i.e.,

$$c^2 = e_x^2 + e_y^2 + e_z^2, \tag{39}$$

we obtain

$$Jc = i\left(p + \frac{\varrho i^2}{2}\right), \tag{40}$$

that is, the quantity of motion of energy is equal to the product of the speed of motion into the
sum of the hydrostatic pressure and the *vis viva* [kinetic energy density].

From equations (37) and (40) we further obtain

$$\frac{e_x}{c} = \frac{u}{i}, \quad \frac{e_y}{c} = \frac{v}{i}, \quad \frac{e_z}{c} = \frac{w}{i}, \tag{41}$$

that is, the direction of the motion of energy in fluid bodies coincides with that of the motion of
their particles. Therefore, for example, no transverse vibrations can arise in a fluid, as is
generally known.

Equations (37) hold also for the surface of the fluid and lead to conclusions analogous to those
drawn from equation (32).

If the fluid is incompressible, then the energy is equal to the *vis viva* of the motion, i.e.,

$$J = \frac{\varrho i^2}{2}. \tag{42}$$

We then find from equation (40)

$$i^2 - ic + \frac{2p}{\varrho} = 0, \tag{43}$$

whence

$$c = i + \frac{2p}{\varrho} \tag{44}$$

[Translator's note: as printed; dividing Eq. (43) by $i$ gives $c = i + \frac{2p}{\varrho i}$, so a
factor of $i$ in the denominator is omitted here. Equations (45)–(48) and (50) all use the correct
Eq. (43).] and

$$i = \frac{c}{2} \pm \sqrt{\frac{c^2}{4} - \frac{2p}{\varrho}}. \tag{45}$$

Since for all possible motions the quantity $i$ must always be real, we must have

$$\frac{c^2}{4} \geqq \frac{2p}{\varrho}. \tag{46}$$

Moreover, we have

$$i < c. \tag{47}$$

[p. 428] From expression (46) we find the minimum $c_m$ of the possible speed of energy under the
given pressure:

$$c_m = \sqrt{\frac{8p}{\varrho}}. \tag{48}$$

If we denote by $d$ the density of the fluid referred to water at $4^\circ\text{ C.}$ and by $n$
the pressure inside a fluid element expressed in atmospheres, we obtain

$$c_m = 28.752 \sqrt{\frac{n}{d}} \text{ meters in } 1''. \tag{49}$$

For $n = 1$ we have for water $c_m = 28.752$ meters in $1''$. The minimum speed of energy grows
simultaneously with the pressure and with decreasing density of the fluid.

If we substitute the quantity $\frac{p}{\varrho}$ from expression (43) into the fundamental
hydrodynamic equations, we obtain the following form of the hydrodynamic equations for
incompressible fluids:

$$\begin{aligned}
2\frac{du}{dt} + v\xi - w\eta + \frac{d(ci)}{dx} &= 0, \\
2\frac{dv}{dt} + w\xi - u\zeta + \frac{d(ci)}{dy} &= 0, \\
2\frac{dw}{dt} + u\eta - v\xi + \frac{d(ci)}{dz} &= 0,
\end{aligned} \tag{50}$$

where

$$2\xi = \frac{dv}{dz} - \frac{dw}{dy}, \quad 2\eta = \frac{dw}{dx} - \frac{du}{dz}, \quad 2\xi = \frac{du}{dy} - \frac{dv}{dx}. \tag{51}$$

[Translator's note: printed as shown. In Eq. (51) the third equation prints $2\xi$ instead of
$2\zeta$, and in the first line of Eq. (50) $v\xi$ is printed instead of $v\zeta$. Moreover, with
the factor $2$ on the left of Eq. (51), substituting $p/\varrho = (ci - i^2)/2$ into Eq. (34)
gives $2\frac{du}{dt} + 4v\zeta - 4w\eta + \frac{d(ci)}{dx} = 0$ (and cyclically); see `notes.md`.]

The quantities $\xi, \eta, \zeta$ are double the rotational velocities of the particle in question
about the coordinate axes. If no rotational motions are present in the fluid, we obtain from
equations (50):

$$2\frac{du}{dt} + \frac{d(ci)}{dx} = 0, \quad 2\frac{dv}{dt} + \frac{d(ci)}{dy} = 0, \quad 2\frac{dw}{dt} + \frac{d(ci)}{dz} = 0. \tag{52}$$

If we denote by $\varphi$ the velocity potential, then evidently

$$\frac{d\varphi}{dt} = -\frac{ci}{2}, \tag{53}$$

that is, the negative of the differential quotient of the velocity potential with respect to time
is equal to half the product of the speed of motion of a particle and the speed of propagation of
energy. [No function depending on time alone is adjoined to equation (53), since we conceive of it
as already absorbed under the symbol $\varphi$.]

[p. 429] Finally, we can set up the equations of motion of energy for fluids with internal
friction. The investigation to be carried out here is entirely analogous to the earlier ones, and I
shall content myself with merely stating the result:

$$\begin{aligned}
Je_x &= u\frac{\varrho(u^2 + v^2 + w^2)}{2} + p_{xx} u + p_{xy} v + p_{xz} w, \\
Je_y &= v\frac{\varrho(u^2 + v^2 + w^2)}{2} + p_{xy} u + p_{yy} v + p_{yz} w, \\
Je_z &= w\frac{\varrho(u^2 + v^2 + w^2)}{2} + p_{xz} u + p_{yz} v + p_{zz} w.
\end{aligned} \tag{54}$$

The notations used here are well known.

---

### Remarks

By means of the following remarks, some concepts introduced in the memoir above and the generality
of the derived equations of motion of energy may be clarified.

**1. Definition and measure of the velocity of the motion of energy.** When the motion of a body
particle $M$ undergoes a change due to any causes whatever, a perturbation of the motions of the
body particles will gradually spread through the entire body. Since no change of motion can occur
without an increase or decrease of energy, i.e., without an inflow or outflow thereof, there will
take place alongside the propagation of the perturbation of the motions a motion of energy
proceeding in one sense or the other. Since conversely every inflow or outflow of energy carries
with it a perturbation of the motion—whether this perturbation consists in a change of the former
state of motion [Translator's note: printed *der früheren Bewegungszustandes*] or in the
maintenance of the same when by its nature it tends to die out—the direction and velocity of the
motion of energy will be identical with those of the propagation of the perturbation.

It shall now be shown that we may take as the measure of the velocity of energy in a given
direction and at a given point of space the quotient of the quantity $q$ of energy flowing per unit
time through unit area in that direction by the density $J$ of the energy at the given point of the
body.

Let $+s$ be the direction of the motion of energy at the point $M$ of the body. Let us take in the
direction $-s$ a point $M'$ infinitely close to the point $M$. Neglecting infinitely small
quantities, we may assume that the direction of the motion of energy at the point $M'$ is the same
as at the point $M$. Let us seek the meaning of the quotient

[p. 430]

$$c = \frac{q}{J}. \tag{1}$$

Let $\tau$ be the infinitely small time required for the transfer of energy from the point $M'$ to
the point $M$. During this time interval, all of the energy enclosed in the interior of an
infinitely thin cylinder with base $\sigma$ and axis $\overline{MM'}$, namely
$J \cdot \overline{MM'} \cdot \sigma$, will flow through the area $\sigma$ at the point $M$ in the
direction $+s$. Consequently,

$$q = \frac{J \cdot \overline{MM'}}{\tau}. \tag{2}$$

Substituting this formula into (1), we find

$$c = \frac{\overline{MM'}}{\tau}. \tag{3}$$

Since the velocity of energy may be regarded as uniform along the infinitely small segment
$\overline{MM'}$, it is proved that $c$ is nothing other than the velocity of the motion of energy
at the point $M$. From this the general proposition regarding the meaning of the quotient
$\frac{q}{J}$ for any arbitrary direction is also clear.

**2.** The generality of the equations of motion of energy derived by me shall now be shown. At
first glance it may appear that their derivation is based on the unconditional identity of an
expression of the form

$$-\frac{dJ}{dt} = \frac{dA}{dx} + \frac{dB}{dy} + \frac{dC}{dz} \tag{4}$$

with the expression

$$-\frac{dJ}{dt} = \frac{dJe_x}{dx} + \frac{dJe_y}{dy} + \frac{dJe_z}{dz} \tag{5}$$

(see my memoir). Here expression (4) is derived from the transformation of the double integral in
the equation of conservation of energy in the whole body. When the question is posed in this way,
the equations of motion of energy

$$A = Je_x, \quad B = Je_y, \quad C = Je_z \tag{6}$$

will evidently be only particular solutions. The problem consists, however, in finding three such
functions that the sum of their first differential quotients taken with respect to the rectangular
coordinates $x, y, z$ should equal the function $-\frac{dJ}{dt}$—which is completely determined by
the tension or pressure forces, displacements, their differential quotients [Translator's note:
printed *Verschiebungen ihrer Differentialquotienten* without a comma], etc.—and that the following
conditions, prescribed by the nature of the question, should be satisfied:

*a)* Since the aforementioned functions must represent the quantities of energy streaming per unit
time through unit area in three mutually perpendicular directions, [p. 431] i.e., the quantities
$Je_x, Je_y, Je_z$, their most general form must be such that the coordinates $x, y, z$ enter into
them only indirectly through tension or pressure forces, displacements, their differential
quotients, etc. Any form of these functions different from the one given by me for
$Je_x, Je_y, Je_z$ in the above memoir for elastic and fluid bodies would not satisfy equation (5)
without the addition of new conditions on the tension or pressure forces, displacements, etc.,
beyond those already given by the partial differential equations of motion of the particles of the
body. Therefore the equations of motion of energy derived in the memoir are the most general.

*b)* The expressions found for $Je_x, Je_y, Je_z$ must satisfy the condition that

$$\iiint \frac{dJe_x}{dx}\,d\omega, \quad \iiint \frac{dJe_y}{dy}\,d\omega, \quad \iiint \frac{dJe_z}{dz}\,d\omega, \tag{7}$$

where the integration is extended over the entire body, are the quantities of energy which flow
through the surface of the body during unit time in the directions $x, y, z$. It is easy to see
that the determination of the equations of motion of energy in my memoir rests upon the fulfillment
of these conditions.

**3.** The equations of motion of energy, which hold both in the interior and on the surface of the
body, give us the means of finding the laws of motion of the particles of the body from prescribed
laws of the motion of energy.

Namely, let

$$\Phi_x = 0, \quad \Phi_y = 0, \quad \Phi_z = 0 \tag{8}$$

be the partial differential equations of motion of the particles of a body when no external forces
act in its interior, and let

$$Je_x = Q_x, \quad Je_y = Q_y, \quad Je_z = Q_z \tag{9}$$

be the equations of motion of energy. If we regard the left-hand sides of equations (9) as given,
then the question reduces to finding those integrals of equations (8) which satisfy equations (9)
in which the left-hand sides are prescribed.
