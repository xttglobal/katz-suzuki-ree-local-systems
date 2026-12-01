# A computer-assisted proof of the Sz(32) case of Katz's conjecture

The complete trace table over F_(2^25), computed independently in C++
and Sage/NumPy, excludes SL(124) as the geometric monodromy group of
Katz's rank-124 Witt-vector Airy local system. The dichotomy proved by
Alpöge–Katz–Navarro–O'Brien–Tiep then identifies the group as Sz(32).
Their arithmetic-group theorem gives Aut(Sz(32)) over F2 and Sz(32)
over F32.

## The local system and the published inputs

Fix i^2=-1. For k=F_(2^m), let

\[
 W_m(t)=\sum_{x\in k}i^{\operatorname{Tr}_{W_2(k)/W_2(\mathbf F_2)}
               ([x^{25},x^{75}+x^{125}+tx])},\qquad
 T_m(t)=-\frac{W_m(t)}{(1-i)^m}.
\]

Here W2(F2) is identified with Z/4 by `[a,b] -> a+2b`.
Write F for the local system with trace T. Its degree-25 Kummer descent
G on Gm has `F|Gm=[25]^*G`. In particular, their trace distributions
on k^* coincide whenever `gcd(25,|k|-1)=1`.

We use the following properties proved in
[Alpöge–Katz–Navarro–O'Brien–Tiep (2024)](https://web.math.princeton.edu/~nmk/suz.pdf):

- Section 1 and equations (4.1.1)–(4.1.3): G is pure of weight zero,
  has rank D=124, is tame at zero with inertia factoring through mu_25,
  and has slopes 5/124 at infinity.
- Theorem 8.4 and Corollary 8.5: F and G have the same geometric
  monodromy group, which is either Sz(32) or SL(124).
- Theorem 1.1 and the proof of Corollary 1.2: the compact-support
  cohomology estimate used below.
- Theorem 9.14(ii)–(iii): once finiteness is proved, the arithmetic
  groups have the stated values, since 5 is congruent to -3 modulo 8.

The defining polynomial agrees with Katz's
[original construction](https://web.math.princeton.edu/~nmk/reesuzuki.pdf),
Experimental Mathematics 28 (2019), 49–56, §2.

## A bound under the SL(124) alternative

Put `K=G^tensor2 tensor (G dual)^tensor2`, and let M be the dimension
of its geometric invariant space. Assume that the geometric group is
SL(124). The standard representation of SL(124) has M=2: its symmetric
square and exterior square are distinct irreducible representations.

Let S be the Swan conductor of K at infinity, and let C and E be the
dimensions of its inertia invariants at zero and infinity. Tensoring
does not increase the largest ramification break, so

\[
 S\le 124^4\frac5{124}=9\,533\,120=:S_0.
\]

If chi is the character of the mu_25 action on a fiber of G, then

\[
 C=\frac1{25}\sum_{u\in\mu_{25}}|\chi(u)|^4
   \ge\left\lceil\frac{124^4}{25}\right\rceil
   =9\,456\,856=:C_0.
\]

The inequality discards nonnegative terms other than u=1 and uses
integrality of C. It does not assume a specific inertia decomposition
or the desired Suzuki group. Also E>=M, because geometric invariants
are fixed by every inertia subgroup.

For compact-support cohomology on Gm, the cited estimate gives

`h_c^2=M`, `h_c^1=S+M`, and
`h_c^1(weight 1)=S+2M-C-E <= S+M-C`.

The trace on K at a point is the fourth power of the absolute trace
on G, by purity of weight zero. The trace formula and the weight
bounds therefore imply

\[
 \sum_{u\in\mathbf F_Q^*}|\operatorname{Tr}(\mathrm{Frob}_u|G)|^4
 \le QM+(S_0+M-C_0)\sqrt Q+(S_0+M).
\]

Under M=2 this becomes

\[
 \sum_{u\in\mathbf F_Q^*}|\operatorname{Tr}(\mathrm{Frob}_u|G)|^4
 \le 2Q+76\,266\sqrt Q+9\,533\,122.\tag{1}
\]

## The exact table

Take Q=2^25=33,554,432. Since gcd(25,Q-1)=1, the descent and Airy
distributions on nonzero parameters coincide. The independently
computed Airy distribution is:

| T_25(t), t nonzero | Multiplicity |
|---:|---:|
| 124 | 1 |
| -4 | 32,800 |
| -4i | 524,800 |
| 4i | 523,775 |
| -1 | 8,055,030 |
| 1 | 8,182,010 |
| 0 | 16,236,015 |

The multiplicities sum to 33,554,431. The zero-parameter value is 4i
and is excluded from this table. The resulting fourth-power sum is

\[
 124^4+256(32\,800+524\,800+523\,775)
       +8\,055\,030+8\,182\,010=529\,490\,416.
\]

Thus the empirical fourth moment is exactly
`17,080,336 / 1,082,401`, approximately 15.7800445491. The upper
bound from (1), divided by Q-1, is approximately 15.4501754984.
The contradiction is checked without floating point:

\[
 529\,490\,416-2Q-9\,533\,122=452\,848\,430>0,
\]
\[
 452\,848\,430^2-76\,266^2Q
   =9\,902\,254\,349\,450\,308>0.
\]

Consequently (1) fails. The group cannot be SL(124); the published
dichotomy proves that it is Sz(32). The arithmetic statements follow
from the cited Theorem 9.14. This also proves integrality of the
normalized traces over every finite extension, as a consequence of
finite arithmetic monodromy, not by extrapolating the finite table.

## Computational certificate

The field model is `F2[z]/(z^25+z^8+z^6+z^2+1)`. Sage verifies
irreducibility and that z has order Q-1. The producer evaluates its
phase using a quadratic recurrence for the length-two Witt trace,
followed by an exact integer complex Walsh-Hadamard transform.
Neither component can overflow signed 32-bit integers: every partial
transform entry is a sum of at most Q unit contributions.

The independent auditor uses Sage finite-field arithmetic to construct
the multiplication tables. For every field element it adds all 25
Frobenius conjugates directly in W2. It also checks trace/subtrace
against characteristic polynomials at six elements. A separate NumPy
implementation recomputes the complete transform and matches every
histogram bin. Eight specified parameter values, including zero, are
checked by direct sums without a transform; the trace pairing converts
Walsh indices into field parameters. The full Parseval identity and
the normalization `(1-i)^25=4096(1-i)` are checked exactly.

The field and Witt-trace code of the auditor, `src/audit_witt_airy.py`,
was also used for a degree-18 Sz(8) control that reproduces the entire
published distribution; the data of that control are not included here,
and the Sz(32) proof does not depend on it. The Sz(32) proof does not
assume a character-table distribution or integrality.

```sh
g++ -O3 -std=c++20 -o work/compute_suzuki32_moment src/compute_suzuki32_moment.cpp
work/compute_suzuki32_moment
DOT_SAGE="$PWD/work/sage-cache" TMPDIR="$PWD/work/tmp" python src/audit_suzuki32_moment.py
```

Files:

- `results/suzuki32_degree25_spectrum.tsv`: raw Gaussian-sum histogram,
  including t=0.
- `results/suzuki32_degree25_entries.tsv`: eight raw transform entries.
- `results/suzuki32_moment_audit.json`: exact distribution, field
  parameters for direct checks, moment, exclusion inequality, and hashes.
- `SUZUKI32_MOMENT_PROTOCOL.md`: the test frozen before computation.
