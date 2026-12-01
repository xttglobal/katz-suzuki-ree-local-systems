# A computer-assisted partial-spectrum proof of Sz(128)

The geometric monodromy of Katz's published rank-1016 Witt candidate is
**Sz(128)**. An exact partial Fourier table, saturated under Frobenius, excludes
SL(1016) by the published dichotomy. Independent field/phase reconstruction,
orbit counting, and seven complete degree-35 direct sums all pass.
## Statement and published inputs

Let `k=F_(2^m)` and write

    W_m(t) = sum_(x in k) psi_2 Tr_W2([x^113,
                        x^339+x^565+x^1017+t*x]),
    T_m(t) = -W_m(t)/(1+i)^m.

These are the traces of Katz's published Suzuki candidate of rank 1016.
Its degree-113 Kummer descent is tame at zero, with inertia factoring through
mu_113, and has infinity slope 9/1016. Theorem 8.4 and Corollary 8.5 of
[Alpöge–Katz–Navarro–O'Brien–Tiep (2024)](https://web.math.princeton.edu/~nmk/suz.pdf)
give the dichotomy Sz(128) or SL(1016). The rank, descent and ramification
statements are in sections 1 and 4 of that paper.

The exact inequality below excludes SL(1016), so the dichotomy proves
geometric monodromy **Sz(128)**. The paper's Theorem 9.14 then gives arithmetic
group **C2 × Aut(Sz(128)) over F2**, C2 × Sz(128) over F128,
and Sz(128) over F_(2^14).
The sign twist `F tensor (-1)^degree` instead has arithmetic Aut(Sz(128))
over F2 and Sz(128) over F128. The central sign is necessary because
7 is congruent to -1 modulo 8.

## A conservative bound under SL(1016)

Put D=1016 and K=G^(tensor 2) tensor (G dual)^(tensor 2) for the Kummer descent.
Under SL(D) the geometric invariant dimension is M=2. As in
[the Sz(32) proof of Supplement A](A-suzuki-32.md), purity, the compact-support
trace formula and the localization sequence in the paper's Theorem 1.1 give

    sum_(t != 0) |T_m(t)|^4 <= 2Q + A*sqrt(Q) + B

whenever gcd(113,Q-1)=1, where

    Q=2^m,
    S0=9*1016^3=9,438,948,864,
    C0=ceil(1016^4/113)=9,429,667,696,
    A=S0+2-C0=9,281,170,
    B=S0+2=9,438,948,866.

Here Swan(K)<=S0 follows from the largest-break bound. The inertia-zero
invariant bound C>=C0 follows by averaging the nonnegative fourth powers
of the tame character and retaining the identity contribution. Infinity
invariants have dimension at least M. These inputs make no assumption of
trace integrality or the Suzuki character table.

Take Q=2^35=34,359,738,368. The Kummer power map is bijective on F_Q^*,
so the descent and original Airy trace distributions agree there.
## Frobenius saturation replaces most of the Fourier table

Use a normal basis for F_Q/F2 and its trace-dual normal basis for the Fourier
parameters. Define H by setting parameter coordinates 0, 1, 4, 10 equal to 1.
There are 2^31 parameters in H; zero is excluded and the field element 1
is included. The latter has every dual-normal coordinate equal to 1,
since the trace of a normal basis generator is 1.

The coefficients of the phase lie in F2, hence W_m(t^2)=W_m(t). For t in H set

    h(t)=#{j in [0,m): t^(2^j) belongs to H}.

Let U be the union of the Frobenius orbits meeting H. Then exactly

    sum_(t in U) |T_m(t)|^4
      = sum_(t in H) (m/h(t))*|T_m(t)|^4.             (1)

Indeed, an orbit of length l divides m; if it meets H in a points, then
h=a*m/l and its total weight in the right side is a*m/h=l.
This also proves (1) for short orbits. Normal-basis Frobenius rotates the
parameter bits, so h is the population count of the intersection of four
rotated bit words. No orbit is extrapolated without this exact symmetry.

The phase is first summed over the 16 elements of each four-dimensional input fiber dual to the fixed
output coordinates, with their appropriate signs. A 31-stage integer Walsh
transform then computes all outputs on H. The full 2^35-entry transform is
never allocated. Since each omitted fourth-power term is nonnegative,
the left side of (1) is a sufficient lower bound for the complete sum.

## Exact computed lower bound

The saturated set U has **27,999,353,274** elements. Its computed distribution is:

| T_35(t) | Multiplicity in U |
|---:|---:|
| -1016 | 1 |
| 8 | 1,704,675 |
| -8i | 109,364,780 |
| 8i | 109,390,550 |
| -1 | 6,951,466,277 |
| 1 | 6,937,777,749 |
| 0 | 13,889,649,242 |

The multiplicities are on U, not on the whole field. The normalization uses
`(1+i)^35=131072*(-1+i)`. The calculation gives the exact lower bound

    L=1,982,445,874,042.

The conservative SL bound fails by an integer certificate:

    L-2Q-B=1,904,287,448,440 > 0,
    (L-2Q-B)^2-A^2*Q
      =666,558,817,989,699,812,878,400 > 0.

Thus a full trace histogram, its missing values, and the exact full moment
are unnecessary for excluding SL(1016).

## Why the phase and transform calculations are exact

Set y=x^113. The phase

    Q_n(y)=Tr_W2([y,sum_(j=1)^n y^(1+2^j)]) in Z/4

is quadratic on the F2-vector space of the field. Its polarization is

    (Q_n(a+b)-Q_n(a)-Q_n(b))/2
      =Tr(a*b+sum_(j=1)^n (a*b^(2^j)+b*a^(2^j))) in F2.

Consequently its basis values and polar matrix determine it on every field
element. Sage constructs these data by direct Witt addition of all Frobenius
conjugates. A separate bit-polynomial implementation checks irreducibility,
the primitive generator, the normal/dual coordinate map, and all 1260
quadratic diagonal/polar data for degree 35. This is an algebraic verification
of the complete quadratic phase, not a sample of its field values.

The field modulus is
`z^35+z^11+z^10+z^7+z^5+z^2+1`.
The producer uses carryless polynomial multiplication. If the low part of
the modulus has degree 11, two reductions suffice: the final remaining
possible degree is at most 20, below 35. Normal-basis Gray updates maintain
x,x^16,x^32,x^64, whose product is x^113. Each input is visited exactly once.

Every butterfly adds and subtracts int32 inputs in int64 temporaries and
tests the range before proceeding to the next stage. Any overflow aborts
the computation. The largest observed transform component is 133,169,152.
All multiplicities and the final rational normalization/inequality are
checked with arbitrary-precision integers. The two-thread producer used
16 GiB and finished in 1150.58 seconds.

## Independent verification and its exact scope

- The restricted degree-25 histogram agrees in every bin with an independent
  restriction of the full polynomial-basis Sz(32) transform of Supplement A.
  That calculation uses multiplicative field tables and a different phase
  evaluation, and is tied to the independently checked full table of
  Supplement A.
- An independent 10-bit-state cyclic-word dynamic program reproduces every
  h-bin in degree 35, certifying the entire saturation count without running
  the producer's 2^31-word loop. Its degree-25 control also agrees in every bin.
- A separate degree-35 direct-sum auditor enumerates x multiplicatively,
  updates x^113 by a fixed linear map, and accumulates seven complete
  character sums without a Walsh transform, Gray ordering or partial fibers.
  Its degree-25 controls and all seven degree-35 sums pass exactly. The full
  degree-35 audit completed with exit 0 in 1214.1 seconds, using one thread
  and less than 5 MiB resident memory.

These checks do not repeat the full degree-35 Fourier transform or compare
every stored output independently. The argument is computer-assisted: it
rests on the correctness of the phase, restricted-transform and saturation
algorithms, and the saved histogram is their output rather than a proof on
its own.

The exact arithmetic checker is `src/suzuki_partial_certificate.py`.
The frozen producer plan is `SUZUKI128_PARTIAL_MOMENT_PROTOCOL.md`.
Results and hashes are retained in
`results/suzuki128_partial35_certificate.json`; raw spectrum and selected
entries have the corresponding prefix. The checker passed with `--require-independent`, issuing
`SZ128_CONSERVATIVE_MOMENT_EXCLUSION_CHECKED`. The separate final audit is
`results/suzuki_uniform_partial_audit_final.json`.

## Reproduction

Run from this `supplements` directory, with Sage for the first command:

```sh
DOT_SAGE="$PWD/work/sage-cache" TMPDIR="$PWD/work/tmp" python src/suzuki_partial_config.py
g++ -O3 -march=native -fopenmp -std=c++20 -DFIELDDEG=35 -DPARAMETERN=3 src/suzuki_partial_moment.cpp -o work/suzuki128_partial_moment
work/suzuki128_partial_moment data/suzuki_partial_field_35.txt results/suzuki128_partial35 2
python src/suzuki_uniform_partial_audit_config.py 35
g++ -O3 -march=native -std=c++20 src/suzuki_uniform_partial_audit.cpp -o work/suzuki_uniform_partial_audit
work/suzuki_uniform_partial_audit data/suzuki_uniform_partial_audit_35.txt results/suzuki_uniform_partial_audit_35.tsv
g++ -O3 -std=c++20 src/suzuki_uniform_partial_audit_hits.cpp -o work/suzuki_uniform_partial_audit_hits
work/suzuki_uniform_partial_audit_hits 35 results/suzuki_uniform_partial_audit_hits_35.tsv
python src/suzuki_partial_certificate.py --degree 35 --require-independent
```

The producer requires x86 carryless multiplication and a memory allocation
of approximately 16 GiB. The independent direct auditor does not use the
carryless instruction or the Fourier transform. Preserve existing outputs
before a deliberate rerun; no rerun is needed merely to read the certificate.
