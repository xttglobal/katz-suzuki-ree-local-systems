# Stable reduction of the Suzuki-shaped Witt curves and the comparison with Gross

## The stable special fibre

Let $k=\overline{\mathbf F}_2$, $K=k((s^{-1}))$, and normalize $v(s)=-1$. Write $h=2^n$, $q=2h^2$, $e=q-2h+1$, $D=h(q-1)$, with $n\ge1$. Fix $c_1,\ldots,c_n,b\in k$ with $c_nb\ne0$, and put

```math
P(X)=\sum_{j=1}^{n}c_j X^{1+2^j},\qquad Q(X)=[X,P(X)]\in W_2.
```

Let $C$ be the smooth projective completion of the cyclic degree-four cover

```math
(F-1)W=Q(sz^e)+[0,b s^{h+1}z].
```

**The unmarked geometric stable dual graph of $C$ is a star with $q$ edges.** Its center is rational. There are $q-1$ leaves isomorphic to the smooth completion of $(F-1)W=Q(w)$, each of genus $h$. The last leaf is isomorphic over $k$ to the smooth completion of $y^2+y=t^e$, of genus $(e-1)/2$. These $q$ curves account for the entire geometric $H^1$. Setting all coefficients equal to one gives Katz's local Fourier curve.

### 1. Genus and faithful dimensions by two quadratic covers

Use $X=c z^a$, where $a$ is odd and $c\ne0$. Both the generic equation and the outer residue equations have the form $(F-1)W=Q(X)+[0,Lz]$. In ordinary coordinates they are

```math
y^2+y=X,\qquad u^2+u=P(X)+Lz+y^2+y^3 .
```

The first curve $Y$ has one point over infinity with pole orders $2,a$ for $z,y$. In the second equation shift $u$ by

```math
T=c_n^{1/2}c^{h/2} z^{ah/2}y .
```

Then $T^2=c_n X^h(y+X)$ cancels the leading term $c_n X^{h+1}$. The term $c_n X^h y$ has pole order $m=(2h+1)a$. Every other pole has smaller order. The terms of $P$ indexed by $j<n$ have order at most $(h+2)a$, the Witt correction at most $3a$, and $T$ itself has order $(h+1)a$. The term $Lz$ has order at most two. This also works for $h=2$. The odd pole forces total quadratic ramification and is the lower jump. Each extension is étale away from infinity. The two different exponents are $a+1$ and $m+1$. Smoothness at the unique point over infinity can also be checked over the original coefficient field. For a quadratic AS equation with pole $2r-1$ at a smooth rational point of parameter $\pi$, the local equation after multiplying the root by $\pi^r$ is $U^2+\pi^r U=\pi\cdot\text{unit}$, smooth at its origin.

Riemann–Hurwitz twice gives $2g(Y)=a-1$ and

```math
g(C_a)-g(Y)=a(h+1)-1 .
```

For odd $\ell$, the $C_2\subset C_4$ invariant part of $H^1(C_a,\overline{\mathbf Q}_\ell)$ is $H^1(Y)$. Indeed, for the finite quotient map the invariant summand of the direct image of the constant sheaf is constant, by transitivity on each geometric fibre and exactness of averaging. Curve duality pairs the two faithful eigenspaces perfectly, so each has dimension $a(h+1)-1$. The compact-support sequence gives the same $H^1$ for the affine cover since exactly one point was removed. With $a=e$ the faithful dimension is $D$, with $a=1$ it is $h$. These computations use ordinary quadratic ramification and the proper curve cohomology theorem. [Booher–Cais, §3, for the AS jump](https://msp.org/ant/2020/14-3/ant-v14-n3-p02-s.pdf) · [Stacks, Lemma 59.69.1, including the Picard and Jacobian identification](https://stacks.math.columbia.edu/tag/03RN).

### 2. The outer $q-1$ components

Work over the completion of an algebraic closure to determine geometric reduction. Write

```math
A(a)=b s^h+a^{e-1}\left(Y+\sum_{j=1}^n
\big((c_jY)^{1/2^j}+c_jY^{2^j}\big)\right),
\quad Y=sa^e .
```

Here $(c_jY)^{1/2^j}$ is an inverse Frobenius **on the center coefficient**. Raising to $h$ gives an ordinary polynomial of degree $hD$. After division by $s^{h^2}$ its coefficients are integral with unit leading coefficient and reduction $b^h+c_n^h a^{hD}$. As $hD=h^2(q-1)$, this has $q-1$ distinct nonzero roots in $k$, each of multiplicity $h^2$. Every such residue class lifts to a root $a$ of the polynomial (factor over the algebraic closure and reduce the product). Fix one root per class $\zeta$.

On the closed disc $w=s(z-a)$, $v(w)\ge0$, put $B=a^{e-1}$. The congruence $e=1\pmod {2h}$ gives $sz^e=Y+Bw+\epsilon$ with Gauss valuation $v(\epsilon)\ge 2h-1$. Witt polarization of $Q(Y+Bw)$ yields $Q(Y)+Q(Bw)$ plus the second-coordinate cross term. Ordinary AS reduction changes each $(c_jY)(Bw)^{2^j}$ into $(c_jY)^{1/2^j}Bw$. Including the Fourier term, the linear coefficient is exactly $A(a)=0$. Every term involving $\epsilon$ that meets a polar coefficient has valuation at least $2h-1-h>0$. Replacing $B$ by $\bar B=\zeta^{e-1}$ introduces only positive errors in the bounded term. The scalar at $a$ is removed after a finite extension. A strictly positive error in the Witt group of the complete restricted-power-series ring is in the image of $F-1$ by the convergent sum $-\sum_{r\ge0}F^r$. This gives the residual equation $(F-1)W=Q(\bar B w)$. The monic AS equations with unit Jacobian give a finite étale formal model of the whole inverse-image disc. Its reduction is smooth and connected by §1. Thus its generic reduction point defines one deck-stable type-2 point, with the stated genus-$h$ residue curve. Rescaling $w$ removes $\bar B$. The discs have distinct reductions $\zeta$ on the $z$-line. The argument through here needs no common field that kills their scalars. [Baker–Payne–Rabinoff, Theorem 4.6 and Remarks 4.17–4.18](https://web.ma.utexas.edu/users/sampayne/pdf/StructureOfNonarchimedeanCurves.pdf) · [Katz-specialized chart algebra and its common scalar field](C1-suzuki-centers.md).

### 3. The positive-genus component in the direction $z=0$

Choose $d$ with $d^e=s$ and put $t=dz$. The first cover becomes the constant curve $Y:y^2+y=t^e$. Take its good-reduction valuation above the unit Gauss point in $t$, of residue field $k(\bar t,\bar y)$. Here $v(t)=v(y)=0$, and $v(z)=1/e$. The second equation at this valuation reads

```math
u^2+u=H(y,t)+L t,\qquad
H=P(t^e)+y^2+y^3,\quad v(H)\ge0,\quad
L=b s^{h+1}/d,\quad v(L)=-(h+1)+1/e<0 .
```

At every prolongation $v(u)=v(L)/2$. Over the geometric constants choose $\lambda^2=L$, set $B=u/\lambda$, and reduce

```math
B^2+\lambda^{-1}B=t+L^{-1}H .
```

The residual equation is $\bar B^2=\bar t$. The function $\bar t$ is a separating parameter of $k(Y)$, since $k(Y)/k(\bar t)$ is separable, and therefore $d\bar t\ne0$ and $\bar t$ is not a square. Its square root gives a residue extension of degree two. The valuation degree inequality shows this is the entire residue extension and that the prolongation is unique. Explicitly, $k(Y)(\bar B)$ is generated by $\bar B$ and $y'=\bar y+\bar B^e$, which satisfy $y'^2+y'=\bar B^e$. This identifies the residue curve with $Y$. The deck group fixes the point since the constant first curve's generic reduction point is stable and the prolongation is unique. [Stacks, §15.125, for the valuation degree bounds](https://stacks.math.columbia.edu/tag/0ASF).

### 4. Exhaustion and the star

The $q$ displayed points are distinct. The new point maps to the $z$-disc of radius $|s|^{-1/e}$ about zero. Each outer point maps to a disc of radius $|s|^{-1}$ in a different nonzero residue direction. A finite separable extension supplies the unmarked stable model since the generic curve is smooth, proper and geometrically connected of genus $D+(e-1)/2>1$. On extension to the completed algebraic closure, every positive-genus type-2 point is a vertex. The sum of the $q$ genera equals the generic genus. The genus formula forces the stable skeleton to be a tree and exhausts its positive-genus vertices. [Stacks, stable reduction and uniqueness](https://stacks.math.columbia.edu/tag/0E8C) · [Baker–Payne–Rabinoff, Remarks 4.17–4.18 and (4.1)](https://web.ma.utexas.edu/users/sampayne/pdf/StructureOfNonarchimedeanCurves.pdf).

Every leaf of the tree has positive genus by stability. The deck group fixes each such vertex individually. A finite-order automorphism of a tree that fixes both ends of an arc fixes the arc pointwise (on that arc it is an increasing homeomorphism of finite order). The tree is the union of arcs between its leaves. Its entire skeleton thus consists of $C_4$-fixed points. The map to the $z$-line is injective on it. Indeed its fibres over nonclassical points are the prolongations of the associated valuation in a finite Galois function field extension, which form a single deck-group orbit. Equivalently, tensor the extension with the completed residue field at the base point. Its finite separable algebra is a product of fields. Its invariant algebra is the base field by flat base change, so its primitive factors are permuted transitively, each with its unique extension of the complete valuation. The image of the skeleton is therefore the hull of the $q$ indicated discs in the Berkovich projective line, since every arc between distinct fixed endpoints maps injectively to the unique arc between their images. All $q$ directions at the unit Gauss point are distinct. This hull has a single vertex of valence $q$ and $q$ ends. Stable rational vertices have valence at least three. Hence the unique additional component is rational and meets each of the $q$ leaves once. This identifies the combinatorial dual graph; edge lengths over the original discretely valued field are not determined here.

For $n=1$ one has $h=2,q=8,e=5,D=14$. There are seven outer leaves of genus two and one inner leaf of genus two, giving $16$. Their images separate into eight directions and the center is eight-valent. In §3 $v(L)=-14/5$ and $v(u)=-7/5$.
