# A fourth-moment test for the published Sz(32) conjecture

Frozen before the degree-25 computation, 2026-09-06.

The surviving Witt row `[x^25,x^75+x^125+t*x]` is Katz's published
conjectural rank-124 Suzuki local system. It is not a new construction.
Alpöge–Katz–Navarro–O'Brien–Tiep (2024), Theorem 8.4 and Corollary 8.5,
prove that its geometric monodromy, and that of its degree-25 Kummer
descent G on Gm, is either Sz(32) or SL(124).
Source: https://web.math.princeton.edu/~nmk/suz.pdf.

The following numerical test can distinguish the two alternatives with
a finite, exact calculation. G has rank D=124, tame inertia at zero
factoring through mu_25, and all slopes 5/124 at infinity. Set
K=G^tensor2 tensor (G dual)^tensor2. If its geometric group is SL(124),
then its invariant dimension M=2. Its Swan conductor satisfies
Swan(K)<=124^4*(5/124)=9,533,120. Averaging the fourth power of the
absolute character of inertia gives
dim K^I0 >= ceil(124^4/25)=9,456,856.
This bound uses only the identity contribution, since all other terms
are nonnegative. Also dim K^Iinfty>=M.

The proof of the paper's Corollary 1.2 then gives, under SL(124),

sum_(u!=0) |Tr(Frob_u|G)|^4
 <= 2Q + 76,266*sqrt(Q) + 9,533,122.

Choose Q=2^25. The map t -> t^25 permutes F_Q^*, so the complete
nonzero-parameter trace distribution of the original Airy family equals
that of G. The resulting upper bound on its empirical fourth moment
is approximately 15.4501755. CTblLib gives moment 16 for the two
degree-124 characters of Sz(32), making this degree a useful test.
The CTblLib prediction is motivation, not an input to the proof.

Compute the complete complex integer Walsh transform for n=25, with
field modulus x^25+x^8+x^6+x^2+1 (integer 33554757, Sage's Conway
model). Save the complete histogram and the t=0 sum separately. Use
the published normalization -W/(1-i)^25. Compute the fourth moment
from the histogram with exact integers, excluding t=0. Compare to
the bound by squaring a positive integer inequality, without floating
point decisions. Failure to exceed the bound is inconclusive.

Independent verification must reconstruct the field and Witt trace by
a different method, reproduce the entire histogram and t=0 value,
check Parseval, and check selected transform entries by direct sums.
Only after verification and rechecking all hypotheses may the group
identification be presented as a computer-assisted proof. Such a proof
decides the single published conjectural case q=32; it says nothing
about other values of q.
