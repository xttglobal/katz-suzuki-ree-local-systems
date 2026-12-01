# The sign of Gross's coordinate in the Ree comparison

Write
$h=3^n, r=2n+1, q=3^r, e=q-3h+1, a=q+3h+1, D=ea$, with $n\ge1$.
Let $F$ be Katz's **normalized** Ree sheaf and $J_G$ the degree-$D$
pushout in Gross's coordinate $\tau_G$, with the third orbit over 1.
Here $G={}^2G_2(q)$, and Katz uses $f(x)=P_0(x^e)$ with
$P_0(y)=y^a-y^{3h+2}-y^{2h+1}-y$.

**Result.** The unscaled pullback $\tau_G=t^e$ fails even geometrically,
for every $n$. The Fourier and Gross representations agree over
$\mathbf F_q$ with **$\tau_G=-t^e$**. The first assertion has a proof
using one trace, independent of any monodromy identification. The second
uses the explicit local calculation and rigidity below. In particular
the coordinate obstruction is compatible with both group equalities of
Katz's Conjecture 3.2 and trace integrality in Conjecture 3.1.

## 1. An unconditional obstruction at the marked point

On $\mathbf F_q^\times$, the four exponents of Katz's polynomial reduce
modulo $q-1$ to $1,1,h,e$, respectively. Indeed $D-1=q(q-1)$,
$e(3h+2)-1=(3h-1)(q-1)$, and $e(2h+1)-h=(2h-1)(q-1)$.
Thus $f(x)=-x^h-x^e$ on this field. At $t=1$ the field trace of
$x-x^h$ vanishes. The power map $x\mapsto x^e$ has inverse
$y\mapsto y^a$ and preserves the quadratic character. Put
$\beta=\phi(1)-\phi(-1)$, where $\phi$ is the chosen nontrivial additive character of $\mathbf F_3$. The negative-sign additive Gauss sum is
$\chi_q(-1)g_q=-g_q$, and Hasse–Davenport gives
$g_q=(-1)^{r-1}\beta^r=\beta^r$. Consequently

```math
\operatorname{Tr}(\mathrm{Frob}_{1,q}\mid F)=1.
```

These reductions apply to the ground field $\mathbf F_q$. A single such
point suffices. Katz's corrigendum changes two entries of the numerical
discussion in §6. The polynomial, the twist in §3, and the proposal in §4
used here are as printed. [Katz §§3–4](https://web.math.princeton.edu/~nmk/reesuzuki.pdf) · [Corrigendum](https://web.math.princeton.edu/~nmk/suzuki29limitingcorrection.pdf) · [Hasse–Davenport, SGA 4½, VI.1.15](https://grothendiecksga.com/read/sga4.5/en/VI_1.html)

Gross puts the image of $X(\mathbf F_{q^7})\setminus X(\mathbf F_q)$
at 1. Its point decomposition group is cyclic of order 7 with trivial
inertia. Hence the Frobenius eigenvalues on $[e]^*J_G$ at 1 are seventh
roots of unity. If their sum is $z$, reduction in
$\mathbf Z[\zeta_7]/(1-\zeta_7)=\mathbf F_7$ gives
$z\bar z\equiv D^2\pmod{1-\zeta_7}$.
For $n=0,1,2\pmod3$, respectively, $q=3,6,5\pmod7$ and
$D=0,3,0\pmod7$. Thus $z\bar z\ne1$. The pullback has full
geometric image since its image is normal in the simple Ree group with
cyclic quotient. If it were geometrically isomorphic to $F$, the
one-dimensional geometric Hom would give a constant twist. Both sheaves
are pure of weight zero, so that twist would force $z\bar z=1$.
Thus the marked-point test detects a discrepancy in geometric local systems
even when an arbitrary constant twist is allowed. [Gross §1, Corollary (a)–(d)](https://people.math.harvard.edu/~gross/preprints/rigid.pdf)

The Lean theorems `sum_at_one` and `order_seven_trace_product_ne_one`
prove the finite sum reduction for the actual polynomial and field trace,
and the cyclotomic obstruction for every eigenvalue-multiplicity
polynomial. The former even allows any function of the field trace.
Hasse–Davenport, purity and Gross's decomposition group enter the
written deduction. [Lean source](../Ree/GrossMarkedPoint.lean)

## 2. The local comparison for the rescaled coordinate

Let $X$ be the Hansen–Pedersen equation model of the Ree curve. At its
rational point at infinity set $S=R^q-R$, $T=S^{q-1}$. Its stabilizer
$B=P\rtimes\mathbf F_q^\times$ has quotient line $X/B=\mathbf P^1_T$.
At this point $X/B\to X/G$ has ramification and residue degree one,
so $\tau_G=\kappa T+O(1)$. Use $v=-\tau_G/\kappa$.
Over the completion at $v=\infty$ the actual Gross extension is
isomorphic to the tower

```math
v=-S^{q-1},\quad R^q-R=S,\quad U^q-U=R^h S,\quad V^q-V=R^{2h}S .
```

Indeed the tame root congruent to 1 changes $S$ by valuation at least
$q-2$, in the normalization $v_S(S)=-1$. The correction to $R$
has the same bound. In the equation for $V$ the mixed terms have
valuations at least $q-2-2h/q$ and $h(q-2)-h/q-1$. The term
quadratic in the corrected $R^h$ has still larger valuation. The
equation for $U$ gives the weaker exponents $h$ in place of $2h$.
All errors are positive. Each additive correction is the unique positive
solution of $b^q-b=E$, so the two sets of generators lie in each
other's field and the construction descends over $\mathbf F_q$.
This uses the published equation-curve identification over $\mathbf F_q$
and transitivity on its rational points to transport the marked action.
[Hansen–Pedersen, pp. 99–103](https://doi.org/10.1515/crll.1993.440.99)

Write $F|_{\mathbf G_m}=[e]^*G_0$ using Katz's explicit substitution
$x=z/t$, and put $A=[q]^*G_0$. Over $k=\overline{\mathbf F}_3$
take $s=\delta S$, $\delta^{q-1}=-1$. Then $v=s^{q-1}$, and
the change $z=s^a w$ gives the phase
$\Phi=P_0(sw^e)+s^a w$ and Kummer factor $\chi_2(sw)$. Here the
pullback $u=v^q$ acts over $\mathbf F_q$ by absolute Frobenius.
On étale objects its relative Frobenius is a functorial isomorphism.
No separable degree or multiplication of Swan conductors by $q$
enters the comparison. [Katz §4](https://web.math.princeton.edu/~nmk/reesuzuki.pdf) · [Relative Frobenius for étale morphisms](https://stacks.math.columbia.edu/tag/0EBS)

Here is a way to use the local coefficient calculation directly.
Write $m=e(3h+2)$, $r_0=\delta R$, choose
$\zeta\in\delta\mathbf F_q^\times$, and put

```math
w_1=\zeta(1+r_0/s),\qquad
c_0=w_1-\zeta^h s^{-h-1},\qquad
b^2=-s^{-3h-2}\zeta^{-(m-2)} .
```

The *approximate* centre suffices. With $v_s(s)=-1$, the linear
coefficient of $\Phi(c_0+bZ)$ has valuation at least
$h/2-h/q>0$, by equation (1) of the centre calculation at
$r_0-\zeta^{h-1}s^{-h}$. Its quadratic coefficient reduces to 1
since $\Phi''(w)=s^{3h+2}w^{m-2}$ and $1/2=-1$. For the four
monomials the first possible degrees above 2 are $q,3h,h,3h$,
by their base-three digits. Multiplying by the corresponding powers of
$b$, of valuation $(3h+2)/2$, makes all of them positive even at $h=3$.
For the constant coefficient the polar terms at $w_1$ are

```math
-\zeta r_0^{q(3h+2)}-\zeta^h r_0^{q(2h+1)}+\zeta^e r_0^q .
```

The displacement to $c_0$ contributes
$-\zeta^{2h-1}r_0^{qh}$. The linear and quadratic Taylor terms both
contribute $-\zeta^{2h-1}s^h$, and the linear term also contributes
$\zeta^{2h-1}r_0^h$. Their sum gives the displayed displacement since
$s+r_0=-r_0^q$. In the Artin–Schreier quotient it cancels the
apparent linear scalar, using $(\zeta^e)^h=\zeta^{2h-1}$.
The result is $\lambda R^{2h}S$, where
$\lambda=-\delta^{3h+1}(\zeta/\delta)^h\in\mathbf F_q^\times$.
For centre $R+A_0$ replace $V$ by
$V+2A_0^h U+A_0^{2h}R$. The trace polynomial of $\lambda$ times
this element trivializes the scalar. All other errors are removed over
the same field by Artin–Schreier on its positive ideal or by lifting
an integral constant over $k$. [Coefficient expansions and all four error bounds, §§2–5](D-ree-centers.md)

For clarity about what representation these coefficients compute, take
the proper curve with $X^2=sw, Y^3-Y=\Phi(w)$. On $w\ne0,\infty$
the finite deck-character projector $(\phi,\mathrm{sign})$ applied to
the pushforward of the constant sheaf gives the Fourier integrand.
Compactly supported base change for the Fourier projection identifies
the local stalk with its $H_c^1$, up to the specified constant twist.
The removed points over 0 and infinity are fixed by $X\mapsto-X$.
The localization sequence therefore identifies this eigenspace with
proper $H^1$, equivariantly. Coefficients throughout are
$\overline{\mathbf Q}_\ell$, $\ell\ne3$.

Over the tower with $\sqrt s$ adjoined, the disc $w=c_0+bZ$
has two lifts, as $c_0$ is a unit and 2 is invertible. Each has smooth
integral reduction $Y'^3-Y'=Z^2$ of genus one. The $q$ translates
of $R$ in each cluster have centre differences of valuation 1 and the
$q-1$ residues are distinct, so the $2q(q-1)$ lifted discs are
disjoint. At the origin put $X=s^{(1-a)/2}Z$. Its reduction is the
same elliptic curve. The proper curve has one pole of order $2D$
prime to 3 and genus $2D-1=2q(q-1)+1$. Thus these discs exhaust the
genus. More precisely, over the completed algebraic closure the generic
point of each smooth integral reduction gives a type-2 point of positive
residue genus. Every semistable vertex set contains it. After any finite
Galois extension of semistable reduction containing the chart fields,
the graph has first Betti number zero by the genus formula. The
equivariant semistable filtration then identifies the entire $H^1$
with the sum of the normalizations' $H^1$, with its actual action.
This application allows an auxiliary semistable extension. All component
residue actions already follow from the displayed chart coordinates.
[Pries–Ulmer, Lemma 8.1.2](https://www.math.colostate.edu/~pries/Preprints/16AStran6641.pdf) · [Baker–Payne–Rabinoff, Thm. 4.6 and Remarks 4.17–18](https://web.ma.utexas.edu/users/sampayne/pdf/StructureOfNonarchimedeanCurves.pdf) · [Dokchitser–Dokchitser–Morgan, Thm. 4.4 and Cor. 4.8](https://doi.org/10.1090/proc/15067)

On a critical pair the quadratic automorphism exchanges the two lifts
and sends $Z\mapsto-Z$, since $3h+2$ is odd. The exchange has sign
$-1$ in the selected Kummer character. The involution of the elliptic
curve has rational quotient with parameter $Y'$, so acts by $-1$
on its $H^1$. The two actions cancel. On the origin component the
coordinates already lie over $k((1/s))$. Thus the inertia at infinity
factors through the actual completed $B$-cover. On a critical pair the
central translation $V\mapsto V+C$ acts by
$\phi(\pm\operatorname{Tr}(\lambda C))$. Either convention is nontrivial.

For $`Q=\{(0,B',C)\}\lhd P`$, conjugation by $A_0$ translates
the $B'$-coefficient of a character by $2\lambda A_0^h$.
The $q$ extensions of a nontrivial central character are transitively
permuted with stabilizer $Q$. The tame group acts regularly on the
$q-1$ nonzero central characters since $\gcd(2h+1,q-1)=1$.
Induction and Clifford theory give a unique irreducible $B$-module
$W$ nontrivial on the centre of $P$, of dimension $q(q-1)$.
The critical pairs give $W$. The degree-$D$ irreducible of $G$
is faithful by simplicity, hence also contains $W$ on restriction.
Its determinant is trivial. On the tame complement $W$ restricts to
$q$ regular representations, of determinant $\chi_2$.
The remaining line kills $P$, since the weights $1,h+1,2h+1$ on
its three successive quotients are nontrivial. This identifies the
remaining line of the Gross pushout with the quadratic character.
[Katz, introduction and Remark 3.3](https://web.math.princeton.edu/~nmk/reesuzuki.pdf) · [Wilson, simplicity and the point action](https://webspace.maths.qmul.ac.uk/r.a.wilson/pubs_files/ReeG2.pdf)

## 3. Rigidity, the arithmetic twist, and the exact scale

Over $\mathbf F_q((1/v))$ the origin line of $A$ is
$\mathcal L_{\chi_2}(-v)$. Indeed before the tame base change take
$X^2=z/v$. The phase is $P_0(v^{e-q}X^{2e})+vX^2$.
On $Z=\sqrt v X$ the reduction is $Y^3-Y=Z^2$.
The term in $P_0(v^{-q}Z^{2e})$ has positive valuation.
The normalized additive eigenspace has constant eigenvalue
$-g_q/\beta^r=-1$ and changing $\sqrt v$ supplies $\chi_2(v)$.
Equivalently this is Laumon's arithmetic Kummer Fourier transform at
the origin. On the Gross side the quadratic subcover has square root
$S^{(q-1)/2}$ of $-v$, over the rational residue field. The two lines
therefore agree on the decomposition group. [Laumon, §§2.3.3.1 and 2.5.3.1](https://doi.org/10.1007/BF02698937)

Apply physical rigidity **upstairs**. The pullback of the scaled Gross
pushout is lisse at zero because its tame inertia there has order $e$.
Katz's actual Fourier sheaf is lisse, geometrically irreducible, and
cohomologically rigid on $\mathbf A^1$. Infinity is the only boundary
point, and the two inertia representations there agree by §2 and the
origin-line calculation. Theorem 5.0.2 gives geometric equality. Its
Euler computation is simply $\chi(j_*\operatorname{Hom})= \chi(j_*\operatorname{End} F)=2$ on $\mathbf P^1$.
Both have the unique arithmetic tame line $\mathcal L_{\chi_2}(-t)$
after the odd pullback, so geometric Hom carries trivial constant
twist over $\mathbf F_q$. For the descent itself the one-dimensional
Hom on the geometric Kummer cover can differ downstairs by a deck
character. Its restriction at infinity is trivial by the already
matched tame lines. Inertia there surjects onto the cyclic deck group,
so that character is trivial too. Absolute $q$-Frobenius pullback
can be undone over $\mathbf F_q$. [Katz §4](https://web.math.princeton.edu/~nmk/reesuzuki.pdf) · [Katz, *Rigid Local Systems*, Theorem 5.0.2](https://web.math.princeton.edu/~nmk/wholebookRLScorr.pdf)

It remains to express this affirmative comparison in Gross's marking.
Work on the equation model over $\mathbf F_3$. Cubing the **constants**
while fixing $R,U,V$ normalizes its full geometric automorphism group
and the stabilizer of its unique point at infinity. It permutes each
of Gross's three marked sets, which are specified by rationality over
$\mathbf F_q,\mathbf F_{q^6},\mathbf F_{q^7}$. Thus it fixes
$\tau_G$ by uniqueness of the three-point coordinate. It also fixes
$T=(R^q-R)^{q-1}$, so the residue
$\kappa=(\tau_G/T)(\infty)$ satisfies $\kappa^3=\kappa\ne0$.
The local comparison proves existence for $v=-\tau_G/\kappa=t^e$.
Section 1 excludes $\kappa=-1$. Hence **$\kappa=1$** and
**$\tau_G=-t^e$**. Exclusion alone singles out a candidate sign.
Existence uses the completed-cover and Fourier comparisons in §2.

The connected Gross torsor has constant group $G={}^2G_2(q)$ over
$\mathbf F_q$. Its cyclic geometric pullback still surjects onto
the simple nonabelian $G$. Its arithmetic image over $\mathbf F_q$
therefore equals $G$ too. Faithfulness identifies the kernel covers.
