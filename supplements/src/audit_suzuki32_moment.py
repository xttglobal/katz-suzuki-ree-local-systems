"""Independent degree-25 Witt trace table and exact monodromy exclusion.

The field, direct Witt additions, and vectorized transform come from the
independent census auditor, not the C++ producer. Eight entries are also
checked without using a transform. The moment decision is an integer
inequality; no assumed Suzuki character distribution enters it.
"""
import hashlib
import json
from fractions import Fraction

import numpy as np
from sage.all import GF, vector
from audit_witt_airy import Field, MODS, ROOT, packed, read

MODS[25] = 33554757


class AuditField(Field):
    def linear(self, index):
        if index not in self.linears:
            coeff = self.inv * vector(GF(2), [(index >> i) & 1 for i in range(self.n)])
            t = sum((c*b for c,b in zip(coeff,self.basis)), self.K.zero())
            code = int(t.to_integer())
            xx = np.arange(self.q, dtype=np.int64)
            direct = self.trace[self.mul(xx, code)]
            coordinate = np.bitwise_count(xx & index) & 1
            assert np.array_equal(direct, coordinate)
            self.linears[index] = (packed(direct), code)
        return self.linears[index][0]


def main():
    print('Building Sage field and direct Witt traces over F_(2^25)', flush=True)
    field = AuditField(25, {25}, {75,125})
    assert field.K.modulus().is_irreducible()
    assert field.K.gen().multiplicative_order() == 2**25-1
    print('Sage field and direct Witt traces complete', flush=True)
    q = field.q
    row = (25,75,125)
    entries = read('suzuki32_degree25_entries.tsv')
    parameter_checks = []
    for r in entries:
        index = r['walsh_index']
        assert field.direct_sum(row,index) == (r['real'],r['imag'])
        parameter_checks.append(dict(walsh_index=index,field_parameter=field.linears[index][1],
                                     real=r['real'],imag=r['imag']))
        print('Direct degree-25 sum verified',index,flush=True)
    values = field.spectrum(row)
    print('Independent NumPy transform complete',flush=True)
    # Encode each pair injectively before sorting, to avoid an expensive
    # lexicographic row sort. Weil's rank-124 bound is far below 2^30;
    # the more elementary bound q also suffices to justify this packing.
    assert np.all(np.abs(values) <= q)
    encoded = ((values[:,0]+q).astype(np.uint64) << 32) | (values[:,1]+q).astype(np.uint64)
    unique,counts = np.unique(encoded,return_counts=True)
    hist = {(int(u >> np.uint64(32))-q,int(u & np.uint64(2**32-1))-q):int(c)
            for u,c in zip(unique,counts)}
    saved = {(r['real'],r['imag']):r['count'] for r in read('suzuki32_degree25_spectrum.tsv')}
    assert hist == saved
    assert sum(hist.values()) == q
    assert sum((r*r+i*i)*c for (r,i),c in hist.items()) == q*q
    for r in entries:
        assert tuple(values[r['walsh_index']]) == (r['real'],r['imag'])
    z = tuple(map(int,values[0]))
    assert z == (-16384,-16384)
    # Published normalization: -(R+iI)/(1-i)^25;
    # (1-i)^25=4096(1-i).
    assert all((r-i) % 8192 == (r+i) % 8192 == 0 for r,i in hist)
    normalized = {(-(r-i)//8192,-(r+i)//8192):c for (r,i),c in hist.items()}
    assert len(normalized) == len(hist)
    zero_normalized = (-(z[0]-z[1])//8192,-(z[0]+z[1])//8192)
    normalized[zero_normalized] -= 1
    assert sum(normalized.values()) == q-1
    fourth_sum = sum((r*r+i*i)**2*c for (r,i),c in normalized.items())
    raw_fourth = sum((r*r+i*i)**2*c for (r,i),c in hist.items())-(z[0]**2+z[1]**2)**2
    assert raw_fourth == q*q*fourth_sum
    moment = Fraction(fourth_sum,q-1)
    D,M = 124,2
    swan_upper = 5*D**3
    inertia_lower = (D**4+24)//25
    assert inertia_lower*25 >= D**4 > (inertia_lower-1)*25
    # For the descent, t -> t^25 is bijective over the computation field.
    import math
    assert math.gcd(25,q-1) == 1
    sqrt_coefficient = swan_upper+M-inertia_lower
    constant = swan_upper+M
    residual = fourth_sum-M*q-constant
    gap = residual**2-sqrt_coefficient**2*q
    assert sqrt_coefficient > 0 and residual > 0 and gap > 0
    assert fourth_sum == 529490416
    print('SL(124) fourth-moment upper bound exceeded by exact integer certificate',flush=True)
    paths = ['src/compute_suzuki32_moment.cpp','src/audit_suzuki32_moment.py',
             'src/audit_witt_airy.py','SUZUKI32_MOMENT_PROTOCOL.md',
             'results/suzuki32_degree25_spectrum.tsv','results/suzuki32_degree25_entries.tsv',
             'sources/exponential_sums/suzuki_witt_2024.pdf']
    result = dict(status='SZ32_COMPLETE_DEGREE25_DISTRIBUTION_AUDITED_AND_SL124_EXCLUDED',
                  extension_degree=25,field_size=q,field_modulus=33554757,
                  independently_verified_parameters=q,direct_sum_checks=parameter_checks,
                  characteristic_polynomial_checks=field.charpoly_checks,
                  normalized_nonzero_distribution=[dict(real=r,imag=i,count=c)
                                                    for (r,i),c in sorted(normalized.items())],
                  normalized_zero_value=list(zero_normalized),
                  fourth_power_sum=fourth_sum,
                  empirical_fourth_moment=dict(numerator=moment.numerator,denominator=moment.denominator),
                  SL124_bound=dict(M=M,Swan_upper=swan_upper,I0_invariants_lower=inertia_lower,
                                   sqrt_coefficient=sqrt_coefficient,constant=constant),
                  exact_exclusion=dict(positive_residual=residual,squared_positive_gap=gap),
                  inference='The published Sz(32)/SL(124) dichotomy implies geometric monodromy Sz(32).',
                  qualifications=['Uses published sheaf properties, moment estimates, and group dichotomy.',
                                  'Decides the published case q=32 only.'],
                  input_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths})
    (ROOT/'results/suzuki32_moment_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],flush=True)


if __name__ == '__main__':
    main()
