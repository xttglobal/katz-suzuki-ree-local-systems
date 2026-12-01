"""Independent direct-Witt-sum audit of the binary order-four search.

Sage generates field multiplication tables. Witt traces are then evaluated
by adding all Frobenius conjugates, without the producer's quadratic trace
recurrence. Every rejection is a packed direct sum, without a transform.
Saved full spectra use a separately implemented NumPy transform.
"""
import csv
import hashlib
import json
from collections import Counter, defaultdict
from itertools import combinations
from pathlib import Path

import numpy as np
from sage.all import GF, PolynomialRing, matrix, vector

ROOT = Path(__file__).resolve().parents[1]
PR = PolynomialRing(GF(2), 'z')
MODS = {r['n']: r['modulus'] for r in json.loads(
    (ROOT/'data/binary_airy_fields.json').read_text())}


def read(name):
    with (ROOT/'results'/name).open() as f:
        return [{k: int(v) for k, v in r.items()}
                for r in csv.DictReader(f, delimiter='\t')]


def rowkey(r):
    return tuple(r[k] for k in ('d', 'b1', 'b2'))


def packed(a):
    return int.from_bytes(np.packbits(np.asarray(a, dtype=np.uint8),
                                    bitorder='little').tobytes(), 'little')


class Field:
    def __init__(self, n, ds, bs):
        self.n, self.q = n, 1 << n
        q = self.q
        self.K = K = GF(q, name='z', modulus=PR(
            [(MODS[n] >> i) & 1 for i in range(n+1)]))
        g = K.from_integer(2 if n > 1 else 1)
        assert g.multiplicative_order() == q-1
        self.exp = np.empty(q-1, dtype=np.int64)
        cur = K.one()
        for j in range(q-1):
            self.exp[j] = cur.to_integer()
            cur *= g
        assert cur == 1 and len(np.unique(self.exp)) == q-1
        self.log = np.zeros(q, dtype=np.int64)
        self.log[self.exp] = np.arange(q-1, dtype=np.int64)
        x = np.arange(q, dtype=np.int64)
        aa = np.zeros(q, dtype=np.int64)
        bb = np.zeros(q, dtype=np.int64)
        conjugate = x.copy()
        for _ in range(n):
            bb ^= self.mul(aa, conjugate)
            aa ^= conjugate
            conjugate = self.mul(conjugate, conjugate)
        assert np.array_equal(x, conjugate)
        assert np.all(aa <= 1) and np.all(bb <= 1)
        self.trace, self.trace4 = aa, aa + 2*bb
        # A second scalar check uses characteristic polynomials, whose first
        # two coefficients are trace and subtrace in characteristic two.
        self.charpoly_checks = []
        for k in sorted({0, 1, q-1, q//3, q//2, min(19, q-1)}):
            elt = K.from_integer(k)
            cp = elt.charpoly()
            expected = int(cp[n-1]) + 2*(int(cp[n-2]) if n >= 2 else 0)
            assert expected == self.trace4[k]
            self.charpoly_checks.append(k)
        self.A = {d: self.trace4[self.power(d)] for d in ds}
        self.B = {b: self.trace[self.power(b)] for b in bs}
        self.B[0] = np.zeros(q, dtype=np.int64)
        self.amasks = {d: (packed(a & 1), packed(a >> 1)) for d, a in self.A.items()}
        self.bmasks = {b: packed(a) for b, a in self.B.items()}
        self.basis = [K.from_integer(1 << i) for i in range(n)]
        self.inv = matrix(GF(2), n, n, lambda i,j:
                          (self.basis[i]*self.basis[j]).trace()).inverse()
        self.linears = {}

    def mul(self, a, b):
        out = self.exp[(self.log[a]+self.log[b]) % (self.q-1)]
        return np.where((a == 0) | (b == 0), 0, out)

    def power(self, d):
        out = self.exp[(d*self.log) % (self.q-1)].copy()
        out[0] = 0
        return out

    def linear(self, index):
        if index not in self.linears:
            coeff = self.inv * vector(GF(2), [(index >> i) & 1 for i in range(self.n)])
            t = sum((c*b for c,b in zip(coeff, self.basis)), self.K.zero())
            code = int(t.to_integer())
            direct = self.trace[self.mul(np.arange(self.q, dtype=np.int64), code)]
            coordinate = np.fromiter(((index & x).bit_count() & 1
                                      for x in range(self.q)), dtype=np.uint8)
            assert np.array_equal(direct, coordinate)
            self.linears[index] = (packed(direct), code)
        return self.linears[index][0]

    def direct_sum(self, row, index):
        d, b1, b2 = row
        odd, sign = self.amasks[d]
        sign ^= self.bmasks[b1] ^ self.bmasks[b2] ^ self.linear(index)
        even = ((1 << self.q)-1) ^ odd
        return (even.bit_count()-2*(sign & even).bit_count(),
                odd.bit_count()-2*(sign & odd).bit_count())

    def spectrum(self, row):
        d, b1, b2 = row
        phase = self.A[d] ^ (2*self.B[b1]) ^ (2*self.B[b2])
        raw = np.stack((np.array([1, 0, -1, 0], dtype=np.int64)[phase],
                        np.array([0, 1, 0, -1], dtype=np.int64)[phase]), axis=1)
        out = raw.copy()
        stride = 1
        while stride < self.q:
            view = out.reshape(-1, 2, stride, 2)
            left, right = view[:,0].copy(), view[:,1].copy()
            view[:,0], view[:,1] = left+right, left-right
            stride *= 2
        return out


def divisible(real, imag, n):
    # Direct repeated division by 1+i, separate from the producer's parity
    # formula. Stop if either resulting coordinate is not an integer.
    for _ in range(n):
        if (real+imag) % 2:
            return False
        real, imag = (real+imag)//2, (imag-real)//2
    return True


def main():
    expected = {(d, *tuple(b)+(0,)*(2-len(b)))
                for d in range(1,64,2) for k in range(3)
                for b in combinations(range(3,128,2), k)}
    assert len(expected) == 64544
    rejections = read('witt_airy_rejections.tsv')
    survivors = read('witt_airy_survivors_18.tsv')
    keys = [rowkey(r) for r in rejections+survivors]
    assert len(keys) == len(set(keys)) == len(expected) and set(keys) == expected
    by_n = defaultdict(list)
    for r in rejections:
        by_n[r['n']].append(r)
    alive = expected.copy()
    for stage in read('witt_airy_stages.tsv'):
        n = stage['n']
        assert len(alive) == stage['input']
        rejected = {rowkey(r) for r in by_n[n]}
        assert rejected <= alive and len(rejected) == stage['rejected']
        alive -= rejected
        roster = [rowkey(r) for r in read(f'witt_airy_survivors_{n}.tsv')]
        assert len(roster) == len(set(roster)) == stage['survivors']
        assert set(roster) == alive
    field_checks = []
    for n, rows in sorted(by_n.items()):
        if not rows:
            continue
        field = Field(n, {r['d'] for r in rows},
                      {r[k] for r in rows for k in ('b1', 'b2') if r[k]})
        for r in rows:
            value = field.direct_sum(rowkey(r), r['walsh_index'])
            assert value == (r['real'], r['imag']), r
            assert not divisible(*value, n), r
        field_checks.append(dict(n=n, direct_rejections=len(rows),
                                 parameters=len(field.linears),
                                 characteristic_polynomials=len(field.charpoly_checks)))
        print('Witt direct rejections audited', n, len(rows), flush=True)
    spectrum_checks = []
    published = None
    for n in (12,18):
        spectra = defaultdict(dict)
        for r in read(f'witt_airy_spectra_{n}.tsv'):
            key = rowkey(r)
            value = (r['real'], r['imag'])
            assert value not in spectra[key]
            spectra[key][value] = r['count']
        assert set(spectra) == {rowkey(r) for r in read(f'witt_airy_survivors_{n}.tsv')}
        field = Field(n, {r[0] for r in spectra},
                      {b for r in spectra for b in r[1:] if b})
        for key, hist in spectra.items():
            values = field.spectrum(key)
            unique, counts = np.unique(values, axis=0, return_counts=True)
            got = {tuple(map(int, u)): int(c) for u,c in zip(unique,counts)}
            assert got == hist, (n,key)
            assert sum(hist.values()) == field.q
            assert sum((r*r+i*i)*c for (r,i),c in hist.items()) == field.q**2
            assert all(divisible(r,i,n) for r,i in hist)
            for index in (0,1,19,field.q-1):
                assert field.direct_sum(key,index) == tuple(values[index])
            if key == (5,15,0):
                zero = read(f'witt_airy_suz8_zero_{n}.tsv')
                assert len(zero) == 1 and zero[0]['n'] == n
                assert tuple(values[0]) == (zero[0]['real'], zero[0]['imag'])
                if n == 18:
                    # (1+i)^18=512*i, so -W/(1+i)^18=i*W/512.
                    normalized = {(-i//512,r//512):c for (r,i),c in hist.items()}
                    assert all(r % 512 == i % 512 == 0 for r,i in hist)
                    z = tuple(map(int,values[0]))
                    normalized[(-z[1]//512,z[0]//512)] -= 1
                    target = {(0,-2):16256,(-2,0):4095,(-1,0):52429,
                              (0,0):112347,(1,0):60495,(0,2):16512,(14,0):9}
                    assert normalized == target
                    published = [dict(real=r,imag=i,count=c)
                                 for (r,i),c in sorted(normalized.items())]
        spectrum_checks.append(dict(n=n, families=len(spectra),
                                    parameters=field.q, direct_sum_checks=4*len(spectra)))
        print('Witt spectra audited',n,len(spectra),flush=True)
    quadratic = {(1, *tuple(b)+(0,)*(2-len(b))) for k in range(3)
                 for b in combinations((3,5,9,17,33,65),k)}
    assert len(quadratic) == 22
    assert alive == quadratic | {(5,15,0),(5,5,15),(25,75,125)}
    paths = ['WITT_AIRY_PROTOCOL.md','src/search_witt_airy.cpp',
             'src/audit_witt_airy.py','data/binary_airy_fields.json',
             'data/binary_airy_fields.tsv','sources/exponential_sums/suzuki_witt_2024.pdf']
    paths += [str(p.relative_to(ROOT)) for p in sorted((ROOT/'results').glob('witt_airy_*.tsv'))]
    result = dict(status='WITT_AIRY_REJECTIONS_SPECTRA_AND_PUBLISHED_SUZUKI_CONTROL_AUDITED',
                  families=len(expected), rejected=len(rejections), survivors=len(alive),
                  rejection_fields=field_checks, spectrum_checks=spectrum_checks,
                  published_Sz8_degree18_nonzero_distribution=published,
                  survivor_classification=dict(known_Gaussian=22,known_Sz8_and_conjugate=2,
                                               published_Sz32_conjecture=1,unfamiliar=0),
                  input_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths})
    (ROOT/'results/witt_airy_audit.json').write_text(json.dumps(result,indent=2)+'\n')
    print(result['status'],flush=True)


if __name__ == '__main__':
    main()
