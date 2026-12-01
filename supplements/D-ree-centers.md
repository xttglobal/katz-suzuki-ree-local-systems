# Ree critical centers and their complete scalar characters

## 1. Phase and notation

Work over k=Fbar_3, with v(s)=-1. Put

    h=3^n, q=3h^2, e=q-3h+1, a=q+3h+1, D=ea=q^2-q+1,
    m=e(3h+2), l=e(2h+1),
    P(y)=y^a-y^(3h+2)-y^(2h+1)-y,
    Phi(w)=P(s*w^e)+s^a*w.

Thus m-1=(3h-1)(q-1), l-1=h(2q-3h-1), and e=1 mod 3h.
The Fourier integrand includes L_chi2(s*w). It is retained throughout
the geometric argument; omitting it would give the wrong representation.

Choose delta in k with delta^(q-1)=-1 and write

    s=delta*S,  R^q-R=S,  r=delta*R.

Then r^q+r=-s. Each other root r is obtained by replacing R with R+A,
A in Fq. The q-1 residue clusters are indexed by zeta in delta*Fq^*.
For such zeta, zeta^q=-zeta and

    zeta^(D-1)=-1, zeta^(m-1)=1,
    zeta^(l-1)=-zeta^(h-1), zeta^(e-1)=-zeta^(1-3h).

All valuations in this note are normalized by v(s)=-1, so v(r)=-1/q.
Congruences modulo integral elements will be explicitly distinguished
from congruences modulo Artin–Schreier coboundaries.

## 2. All exact centers lie in the same degree-q extension

Differentiation in characteristic three gives

    Phi'(w)=s^a*(w^(D-1)+1)+s^(3h+2)*w^(m-1)
             -s^(2h+1)*w^(l-1)-s*w^(e-1),
    Phi''(w)=s^(3h+2)*w^(m-2).

In particular Phi' has degree D-1, and every nonzero root is simple.
For w=zeta*(1+z/s), define F_zeta(z)=Phi'(w)/s^(3h+1).
On z=r+O(1), the binomial expansions give

    F_zeta(z)=z^q+z+s+zeta^(h-1)*s^(-h)+E(z),
    v(E(z)) >= mu := 2h-h/q > 3h/2.                  (1)

Here the omitted terms have the following lower bounds:

| Source | First omitted contribution | Valuation bound |
|---|---|---:|
| w^(D-1) | s^(-q) z^(2q) | q-2 |
| w^(m-1) | s*(z/s)^(3h) | 3h-1-3h/q |
| w^(l-1) | s^(-h)*(z/s)^h | 2h-h/q |
| w^(e-1) | s^(-3h) times a unit | 3h |

Every later binomial term has larger valuation: v(z/s)=1-1/q>0.
The digit facts used here are D-1=q(q-1), m-1=1 mod 3h,
l-1=0 mod h, and e-1=0 mod 3h. Each bound is at least mu
for h>=3. Also

    F_zeta'(z)=zeta*w^(m-2)=1+(positive valuation).

Expanding at a fixed r gives an integral polynomial in z-r whose
reduction is (z-r)^q+(z-r); its derivative is one. Hensel's lemma,
in each of its q distinct residue classes, produces one exact root.
Equivalently, for each chosen r there is a unique root with z-r
of positive valuation. More precisely, set

    z0=r-zeta^(h-1)*s^(-h),
    c0=zeta*(1+r/s-zeta^(h-1)*s^(-h-1)).             (2)

Equation (1) and Hensel's lemma give an exact center c with

    Phi'(c)=0,       v(c-c0)>=1+mu>1+3h/2.          (3)

These q centers in each of q-1 clusters are distinct: inside a cluster
the difference has valuation exactly one, and different clusters have
different residues. They already give all D-1 roots of Phi'. All are
in k((1/s))(R). Translation R->R+A permutes the q centers in every
cluster regularly, so their common splitting field is exactly this
degree-q field. No additional center extension is needed.

## 3. The full scalar, including the recentering correction

The assertion is the equality of Artin–Schreier classes

    Phi(c) = zeta*r^(3h+2)+zeta^h*r^(2h+1)
             modulo (F-1)K(R) + O_K(R).                        (4)

Because the residue field is algebraically closed, every integral
constant is itself an Artin–Schreier coboundary in K(R). Thus the
integral qualification introduces no new separable extension.

Here is a direct derivation, including every possibly polar correction.
Let w1=zeta*(1+r/s), t=r/s, and Delta=c0-w1=-zeta^h*s^(-h-1).
The surviving binomial terms of the four phase monomials at w1 are

    (1+t)^D  =1+t-t^q-t^(q+1)                 modulo later terms,
    (1+t)^m  =(1-t+t^2)*(1-t^(3h))            modulo later terms,
    (1+t)^l  =(1+t)*(1-t^h+t^(2h))            modulo later terms,
    (1+t)^e  =1+t                            modulo later terms.

After multiplication by their respective s-powers, the discarded
terms have valuations at least

    q-3h-3,  3h-2-6h/q,  h-1-3h/q,  3h-1-3h/q,

respectively. All are strictly positive for h>=3. These truncations
follow from Lucas's binomial formula: the next possible exponents are
2q, 6h, 3h, and 3h, respectively. Including the Fourier term s^a*w1,
the first two contributions combine to

    zeta*(s^(3h)+r^(3h))*(s^2-s*r+r^2)
      =zeta*(s+r)^(3h+2).

The third contribution is zeta^h*(s+r)^(2h+1), and the fourth is
-zeta^e*(s+r). Since s+r=-r^q, this proves

    Phi(w1) = -zeta*r^(q*(3h+2))
              -zeta^h*r^(q*(2h+1))+zeta^e*r^q
              modulo positive-valuation elements.             (5)

For the correction Delta one must retain one more derivative term:

    Phi'(w1)/s^(3h+1)
       =zeta^(h-1)*s^(-h)*(1-(r/s)^h)+E1,
    v(E1)>2h.                                                  (6)

The four error bounds are now q-2, 3h-1-3h/q,
3h-2h/q, and 3h, all greater than 2h. Since m-2=0 mod 3h,
the quadratic term at w1 is

    (Phi''(w1)/2)*Delta^2 = -zeta^(2h-1)*s^h
                            modulo positive valuation.

The linear term in (6) is
-zeta^(2h-1)*s^h+zeta^(2h-1)*r^h. Terms of degree at least three
in Delta have positive valuation: their first possible degrees in the
four monomials are q, 3h, h, 3h, and v(Delta)=h+1. Hence

    Phi(c0)-Phi(w1)
       =zeta^(2h-1)*(s^h+r^h)
       =-zeta^(2h-1)*r^(qh) modulo positive valuation.          (7)

We may replace c0 by c using (3). Taylor expansion at the exact center
has no linear term; the quadratic difference has valuation at least
2mu-3h>0, and every higher term has positive valuation as well.

Finally, AS reduction of (5) uses zeta^q=-zeta and gives

    zeta*r^(3h+2)+zeta^h*r^(2h+1)-zeta^e*r.

Reduction of (7) gives +zeta^e*r: indeed
(zeta^e)^h=zeta^(2h-1), since q=3h^2 and zeta^q=-zeta.
The two linear scalars cancel. This proves (4). The correction in (7)
is essential; dropping it leaves a spurious linear character.

## 4. The scalar is precisely the Ree third coordinate

Write zeta=delta*eta, eta in Fq^*, and put

    lambda=-delta^(3h+1)*eta^h in Fq^*.

As eta ranges over Fq^*, so does lambda. Since
(delta^(3h+3)*eta)^h=-delta^(3h+1)*eta^h=lambda, formula (4) becomes

    Phi(c) = lambda^(1/h)*R^(3h+2)-lambda*R^(2h+1)
            =lambda*R^(2h)*(R^q-R) modulo AS.                  (8)

Consequently every scalar splits over the SAME tower

    R^q-R=S,
    U^q-U=R^h*S,
    V^q-V=R^(2h)*S.                                            (9)

For the chart labelled by R+A, its scalar is killed using
V_A=V+2*A^h*U+A^(2h)*R, because
V_A^q-V_A=(R+A)^(2h)*S. The trace polynomial
sum_(i=0)^(2n) (lambda*V_A)^(3^i) is an explicit AS primitive
for lambda*(R+A)^(2h)*S. Thus all scalar trivializations, including
all conjugates of a chart, are defined over (9).

The tower has degree q^3 over k((1/S)). The first extension has degree
q. Over K(R), the AS reductions of the characters of the last two
equations have distinct leading degrees 3h+1 and 3h+2, both prime to
three. Every nonzero F3-character combination has nonzero leading
coefficient. Thus the last two equations give an elementary abelian
extension of degree q^2. Its automorphisms are

    (R,U,V) -> (R+A, U+A^h*R+B,
                    V+2*A^h*U+A^(2h)*R+C),  A,B,C in Fq.

These are exactly the standard Ree wild transformations. The equations
and their curve interpretation are in
[Eid–Duursma, section 4](https://arxiv.org/html/1311.1999v1).

## 5. Bounded quadratic charts

Put gamma=(3h+2)/2. At each exact center choose b with

    b^2=-s^(-3h-2)*c^(-(m-2)),   v(b)=gamma.

After removing the scalar, the chart w=c+b*z has phase

    z^2 + (a polynomial all of whose coefficients have positive valuation).

The linear term vanishes exactly, the quadratic coefficient is one,
and the bounds for degrees >=3 are

    q*gamma-a, 3h*gamma-(3h+2), h*gamma-(2h+1), 3h*gamma-1,

all strictly positive. These bounds again use the first possible
nonlinear binomial degrees q, 3h, h, 3h. The q(q-1) discs are pairwise
disjoint because gamma>1. Their AS reductions are the genus-one curves
Y^3-Y=z^2, each with one-dimensional H^1 in each nontrivial C3 character.

These algebraic charts alone do not identify the Fourier representation.
The Kummer cover, the additional tame chart, the stable components,
and full rank exhaustion are treated in §1 of the paper.
