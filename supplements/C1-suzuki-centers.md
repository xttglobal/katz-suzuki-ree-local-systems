# Suzuki exact centers and scalar phases

Work in characteristic 2, with n>=1,

```
h=2^n, q=2h^2, e=q+1-2h, D=h(q-1),
K=Fbar_2((1/s)), v(s)=-1,
Q(y)=[y,sum_(j=1)^n y^(1+2^j)] in W_2,
L= sum_(j=-n)^n F^j, V=sum_(r=0)^(2n) F^r.
```

Negative Frobenius powers can be taken in a finite purely inseparable
extension, which does not change the etale local systems. Equalities of
phases below mean equality modulo Artin–Schreier–Witt coboundaries; when
specified, an integral Witt vector is also discarded. Integral classes over
the complete local field with algebraically closed residue field are trivial.
On a bounded formal chart we discard only the explicitly positive-valuation
errors, retaining its nonconstant reduction.

Here t is the descended parameter and x its integration variable (u and y,
respectively, in the main paper). After t=s^D and x=s^(h+1)z the phase is

```
S(z)=Q(s z^e)+[0,s^(h+1)z].
```

The identities e(h+1)-1=D and e=1 modulo 2h will be used throughout.

## 1. Exact centers and their local charts

Set M=h(e-1)=q(h-1). The exact center equation is

```
A(a)=s^h+a^(e-1)L(s a^e)=0.
C(a)=A(a)^h=s^(h^2)+a^M V(s a^e)=0.               (1)
```

C is a separable polynomial of degree hD. Its derivative is

```
C'(a)=s*a^(M+e-1),
```

which is nonzero at every root, since no root is zero.

After division by s^(h^2), its reduction is

```
1+a^(hD)=(1+a^(q-1))^(h^2).
```

Thus there are q-1 clusters, indexed by zeta in Fq*, each with h^2 roots
counted with multiplicity. At a=zeta+rho the Newton polygon has initial
terms a unit times rho^(h^2) and a nonzero constant of valuation h^2/2;
all other terms lie above that segment. Hence every root in that cluster
satisfies v(a-zeta)=1/2. Separability and Hensel factorization make the
root count literal.

Fix such an exact center, put Y=s a^e, B=a^(e-1), and z=a+w/s with w
bounded. The binary digits of e have their first positive digit after 1
at 2h. Consequently

```
s z^e=Y+B w+epsilon,
v(each coefficient of epsilon)>=2h-1.            (2)
```

The Witt polarization identity is

```
Q(U+T)-Q(U)-Q(T)
 =[0,U*T+sum_j(U*T^(2^j)+T*U^(2^j))].
```

Modulo ordinary AS coboundaries its second component is T*L(U).
Substitution of epsilon in (2) gives a strictly positive error: the worst
valuation is (2h-1)-h=h-1>0. Thus on this bounded formal chart

```
S(a+w/s) = S(a)+Q(Bw)+[0,A(a)w]
         = S(a)+Q(Bw).                            (3)
```

In (3) first make the polynomial translations used in the polarization.
For T=Bw, put H_j=sum_(i=0)^(j-1) (Y^(1/2^j) T)^(2^i).
Then H_j^2+H_j=Y T^(2^j)+Y^(1/2^j) T. The translation by
[0,sum_j H_j] is defined over the coefficient field after finite
purely inseparable extension. Its coefficients can have poles. In these
translated coordinates the remaining Witt error has strictly positive
Gauss valuation, so the convergent Witt Lang series removes it over the
integral restricted-series ring. Since e-1=2h(h-1) and v(a-zeta)=1/2,

```
v(B-zeta^(e-1))=h.
```

The quadratic term in (3) can therefore be replaced by
Q(zeta^(e-1)w).

At the exact center,

```
s^(h+1)a=Y L(Y).
```

The inverse-Frobenius terms of Y L(Y) pair with its positive-Frobenius
terms under AS reduction, leaving Y^2. Since
-[Y,T]=[Y,T+Y^2] in W_2, the stationary scalar is

```
S(a) = -Q(Y).                                    (4)
```

No claim about the entire nearby-cycle representation follows from (3)
alone.

## 2. A cluster splits over the field of one center

There is a particularly useful exact polynomial consequence. Let
B0=zeta^(e-1). Substituting z=a+w/s in C, with C(a)=0, gives integral
coefficients and reduction

```
C(a+w/s) mod m = B0^h V(B0 w).                    (5)
```

Indeed, the change of the exterior factor z^M starts at exponent
q=2h^2 in w/s. Its valuation is at least q, while V(Y) has valuation
-h^2, so this contribution is positive. The error epsilon in (2) is
positive as well.

The polynomial V has derivative 1 and its roots are precisely the
trace-zero subspace of Fq, of size h^2. Hensel's lemma therefore gives
h^2 distinct roots with z-a bounded by 1/s, all in K(a). These exhaust
the cluster. Distinct centers in a cluster have v(a-a')=1.

In particular K(a)/K is Galois. The map

```
sigma -> residue(B0*s*(sigma(a)-a))
```

injects its Galois group additively into ker V. Additivity uses that the
residue field is fixed, and injectivity uses the uniqueness of the Hensel
lift of the zero root in (5). This argument alone gives a subgroup; the
next section proves its exact order.

## 3. All clusters split over one degree-q field

Let

```
R^q+R=s,       E=K(R).
```

The valuation v(R)=-1/q shows that [E:K]=q. This is a Galois extension
with group Fq acting by R->R+r.

Fix zeta, and put

```
c=zeta^e, B0=zeta^(e-1),
w0=((cR)^(h^2)+cR)/B0 = zeta*R+zeta^h*R^(h^2),
a0=zeta+w0/s.                                    (6)
```

The displayed simplification follows from exponent arithmetic modulo q-1.
We have v(w0)=-1/2 and v(a0-zeta)=1/2. Moreover

```
V(B0 w0)=sum_(r=0)^(2n-1) (sc)^(2^r).            (7)
```

For example, set U=cR. Then
V((U^2+U)^(h^2))=(sc)^(h^2), and
(U^2+U)^(h^2)+sc=U^(h^2)+U.

Expand C(zeta+w/s). Its main terms are

```
B0^h*(V(B0 w)+sum_(r=0)^(2n-1)(sc)^(2^r)).
```

At w=w0 they cancel by (7). The omitted y-expansion terms have valuation
at least h-1>0. The exterior-factor error starts with
(w0/s)^q V(sc), of valuation q/2-h^2=0; every exterior-factor term is
integral. Thus C(a0) is integral.

Now replace w0 by w0+delta, with delta bounded. The change of the
exterior-factor error has valuation at least q-h^2=h^2>0. The other
omitted terms still have positive valuation. Therefore

```
C(zeta+(w0+delta)/s) mod m
    = B0^h V(B0 delta)+a constant.                (8)
```

Algebraic closedness of the residue field supplies a root, and the
derivative B0^(h+1) is a unit. Hensel's lemma produces an exact center
a in E with s(a-a0) integral. Equation (5) then puts every root of every
cluster in E.

In fact each cluster field has degree h^2. Under R->R+r, the translation
in (5) is exactly

```
(c*r)^(h^2)+c*r.
```

The correcting delta in (8) is integral, so its residue is fixed by every
automorphism and makes no contribution here. Since gcd(2n,2n+1)=1,
the kernel is {0,c^(-1)}. Thus the cluster field is the fixed field in E
of that order-two subgroup, and its Galois group has order q/2=h^2.

Finally gcd(e,q-1)=1: reducing e against q-1 reduces the gcd to that of
h-1 and 2h^2-1, which is 1. Hence c ranges over Fq*. The intersection of
the cluster stabilizers {0,c^(-1)} is trivial. The common splitting field
of all centers is therefore exactly E, with group Fq.

## 4. Comparing the exact and approximate stationary scalars

It is better to compare S(a) with S(a0) than to discard terms directly
from -Q(s a^e).

Because C(a0)=A(a0)^h is integral, A(a0) is integral after the harmless
purely inseparable extension used to interpret L. Since
delta=s(a-a0) is bounded, the same chart expansion as in (3) gives

```
S(a)-S(a0)=Q(a0^(e-1)*delta)+[0,A(a0)*delta]
          + a positive-valuation Witt vector.
```

Every displayed term is integral. Hence

```
S(a)=S(a0) in the local AS-Witt cohomology.         (9)
```

This includes the bounded center correction; it is not an approximation
that leaves an uncontrolled scalar.

## 5. The nonlinear y error at a0

Write w=w0 and

```
Y0=sc+B0*w=(cR)^q+(cR)^(h^2)=r^2+r,
r=(cR)^(h^2).
s*a0^e=Y0+epsilon.
```

The i-th nonzero term of epsilon, for i>=2h, has valuation i/2-1.
In its Witt polarization with Y0, the only possibly negative terms are

```
Y0^h*epsilon_(2h), Y0^h*epsilon_(2h+1).
```

All lower positive-Frobenius terms have valuation at least
h/2-1>=0, including the endpoint h=2. The terms involving a Frobenius
power of epsilon are integral. Replacing Y0^h by (sc)^h changes these
two terms only integrally. Consequently the entire nonintegral error is

```
E0=zeta^(1-2h)*s^(1-h)*w^(2h)
  +zeta^(-2h)*s^(-h)*w^(2h+1).                   (10)
```

The binomial coefficients at exponents 2h and 2h+1 are both 1,
because e has binary digits 1 at positions 1 and 2h.

Set T=w^(2h)/s^h. Direct substitution of (6) gives

```
T-zeta =
 (zeta^(2h)*R^(2h)+zeta*R^h)/(R^(qh)+R^h),
v(T-zeta)=h-1/h>1.
```

Multiplying this error by s or w preserves positive valuation. Thus (10)
is equivalent modulo integral terms to

```
zeta^(2-2h)*s+zeta^(1-2h)*w
 =sc+(c/zeta)*w
 =sc+cR+c^(h^2)*R^(h^2)
 =Y0.
```

But Y0=r^2+r is an AS coboundary. The entire nonlinear y error therefore
disappears in local cohomology:

```
Q(s*a0^e)=Q(Y0).                                 (11)
```

The coefficient of w here is c/zeta, a distinction needed in the
exponent calculation.

## 6. The Fourier scalar and the surviving central character

The other part of S(a0) is

```
s^(h+1)*a0=s^h*(s*zeta+w)
 =(R^(qh)+R^h)*(zeta*R^q+zeta^h*R^(h^2)).
```

Its four monomials reduce under AS as follows:

| Monomial | AS reduction |
|---|---|
| zeta R^(q(h+1)) | zeta R^(h+1) |
| zeta^h R^(h^2(2h+1)) | zeta^(2h) R^(2h+1) |
| zeta R^(h(2h+1)) | zeta^(2h) R^(2h+1) |
| zeta^h R^(h(h+1)) | zeta R^(h+1) |

The four terms cancel in pairs. Combining (9)–(11),

```
S(a)=Q(Y0).
```

There is an elementary identity valid for every n>=1:

```
Q(r^2+r) = [0,r^(h+1)+r^(2h+1)] modulo AS-Witt.
```

To prove it, subtract the Witt coboundary
(F-1)[r,0]=[r^2+r,r^2+r^3]. Expanding the remaining second component
and reducing even powers makes the sum telescope, leaving exactly
r^(h+1)+r^(2h+1).

Since r=(cR)^(h^2), Frobenius reduction now gives

```
S(a)=[0,c^(h+1) R^(h+1)+c^(2h+1) R^(2h+1)]
    =[0,zeta R^(h+1)+zeta^(2h) R^(2h+1)]
    =[0,zeta R^h s].                             (12)
```

Thus all stationary scalar characters are characters of the common tower

```
R^q+R=s,       Z^q+Z=R^h*s.                      (13)
```

Indeed the character indexed by zeta of its second Fq group has ordinary
AS phase zeta R^h s. Every bounded exact-center chart becomes a constant
quadratic Witt chart after this same tower.

For completeness, (13) has total degree q^2. Every nonzero central
character reduces to the odd-degree polynomial in (12), with nonzero
leading coefficient at degree 2h+1, and is therefore nontrivial.
Its automorphisms are

```
R -> R+a,       Z -> Z+a^h R+b,       a,b in Fq.
```

Their multiplication gives the usual Suzuki 2-group law, with central
coordinate cocycle a^h c (or c^h a under the opposite composition
convention). This algebraic tower identification does not itself identify
the given Fourier sheaf's full inertia representation.


**Published local inputs.** The tower (13) is the classical Suzuki curve
recorded in Matthews, §§1–2; its translations are given there, following
Hansen–Stichtenoth. AKNOT (9.9.2)–(9.9.4) supplies the Witt polarization and
cites van der Geer–van der Vlugt (1992), §5, for its method. The exact centre
splitting and the scalar cancellation are the calculations of §§1–6 above.
[Matthews, §§1–2](https://personal.math.vt.edu/gmatthews/suzuki.pdf) · [AKNOT, (9.9.2)–(9.9.4)](https://web.math.princeton.edu/~nmk/suz.pdf)
