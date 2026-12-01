"""Exact checking of the Frobenius-saturated Suzuki fourth-moment certificate.

A producer result is provisional until the separate direct-sum audit finishes.
The arithmetic comparison uses the conservative, previously established bound.
"""
import argparse
import csv
import hashlib
import json
from collections import Counter
from fractions import Fraction
from math import gcd
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]

def rows(path):
    with path.open() as f:
        return [{k:int(v) for k,v in r.items()} for r in csv.DictReader(f,delimiter='\t')]

def pair_power(a,n):
    r=(1,0)
    for _ in range(n):
        r=(r[0]*a[0]-r[1]*a[1],r[0]*a[1]+r[1]*a[0])
    return r

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--degree',type=int,default=35)
    parser.add_argument('--require-independent',action='store_true')
    args=parser.parse_args()
    m=args.degree
    n={15:1,25:2,35:3}[m]
    q0=2**n; q=2*q0*q0; Q=2**m; D=q0*(q-1); e=q+1-2*q0
    assert gcd(e,Q-1)==1
    prefix=f'results/suzuki{q}_partial{m}'
    spectrum=rows(ROOT/(prefix+'_spectrum.tsv'))
    entries=rows(ROOT/(prefix+'_entries.tsv'))
    assert sum(r['count'] for r in spectrum)==2**(m-4)
    assert len({(r['real'],r['imag'],r['hits']) for r in spectrum})==len(spectrum)
    observed_hits=Counter()
    saturated=Counter()
    fourth=Fraction(0);second=Fraction(0);covered=0
    dr,di=pair_power((1,-((-1)**n)),m)
    assert dr*dr+di*di==Q
    for row in spectrum:
        r,i,h,c=(row[k] for k in ('real','imag','hits','count'))
        assert c>0 and 1<=h<=m
        observed_hits[h]+=c
        weight=Fraction(m*c,h)
        assert weight.denominator==1, 'an orbit-invariant bin has inconsistent multiplicity'
        weight=int(weight);covered+=weight
        abs2=Fraction(r*r+i*i,Q)
        assert abs2<=D*D, 'published Weil bound failed'
        second+=weight*abs2
        fourth+=weight*abs2**2
        nr=Fraction(-r*dr-i*di,Q)
        ni=Fraction(r*di-i*dr,Q)
        saturated[nr,ni]+=weight
    assert covered<=Q-1 and second<=Q
    dppath=ROOT/f'results/suzuki_uniform_partial_audit_hits_{m}.tsv'
    dp=rows(dppath)
    # The independent DP uses the column name 'count' and records selected words.
    expected_hits={r['hits']:r['count'] for r in dp if r['count']}
    assert dict(observed_hits)==expected_hits
    independent_path=ROOT/f'results/suzuki_uniform_partial_audit_{m}.tsv'
    independently_checked=False
    if independent_path.exists():
        direct=rows(independent_path)
        assert len(direct)==len(entries)
        cfg=json.loads((ROOT/f'results/suzuki_uniform_partial_audit_config_{m}.json').read_text())
        assert [r['parameter_number'] for r in direct]==list(range(len(entries)))
        mapped=[dict(free_index=cfg['parameters'][r['parameter_number']]['free_index'],
                     real=r['real'],imag=r['imag']) for r in direct]
        assert mapped==entries
        independently_checked=True
    if args.require_independent:
        assert independently_checked, 'independent direct-sum audit is missing'
    S0=(q0+1)*D**3
    C0=(D**4+e-1)//e
    A=S0+2-C0
    B=S0+2
    excess=fourth-2*Q-B
    squared_gap=excess**2-A*A*Q
    excluded=excess>0 and squared_gap>0
    sharp_excess=fourth-2*Q
    sharp_gap=sharp_excess**2-A*A*Q
    paths=['src/suzuki_partial_moment.cpp','src/suzuki_partial_config.py',
           'src/suzuki_partial_certificate.py','src/suzuki_partial_full_control.cpp',
           'SUZUKI128_PARTIAL_MOMENT_PROTOCOL.md',
           f'data/suzuki_partial_field_{m}.json',f'data/suzuki_partial_field_{m}.txt',
           prefix+'_spectrum.tsv',prefix+'_entries.tsv',
           f'results/suzuki_uniform_partial_audit_hits_{m}.tsv',
           'sources/exponential_sums/suzuki_witt_2024.pdf']
    if independently_checked:
        paths += [str(independent_path.relative_to(ROOT)),
                  'src/suzuki_uniform_partial_audit.cpp',
                  'src/suzuki_uniform_partial_audit_config.py',
                  f'results/suzuki_uniform_partial_audit_config_{m}.json']
    def rat(x):
        x=Fraction(x)
        return dict(numerator=x.numerator,denominator=x.denominator)
    output=dict(
        status=('SZ'+str(q)+'_CONSERVATIVE_MOMENT_EXCLUSION_CHECKED'
                if excluded and independently_checked else
                'PRODUCER_EXCLUSION_PENDING_INDEPENDENT_DIRECT_CHECKS' if excluded else
                'PARTIAL_MOMENT_INCONCLUSIVE'),
        degree=m,field_size=Q,suzuki_parameter=q,rank=D,kummer_degree=e,
        input_parameters=2**(m-4),frobenius_saturated_parameters=covered,
        independent_cyclic_hit_distribution=True,
        independent_direct_sum_checks=len(entries) if independently_checked else 0,
        normalized_saturated_distribution=[
            dict(real=rat(r),imag=rat(i),count=c) for (r,i),c in sorted(saturated.items())],
        fourth_sum_lower_bound=rat(fourth),second_sum_lower_bound=rat(second),
        conservative_SL_bound=dict(Swan_upper=S0,inertia_zero_lower=C0,
                                   sqrt_coefficient=A,constant=B),
        conservative_exclusion=dict(excess=rat(excess),squared_gap=rat(squared_gap),passed=excluded),
        sharper_bound_exclusion=dict(excess=rat(sharp_excess),squared_gap=rat(sharp_gap),
                                      passed=sharp_excess>0 and sharp_gap>0),
        input_sha256={p:hashlib.sha256((ROOT/p).read_bytes()).hexdigest() for p in paths},
        qualifications=[
            'Uses published sheaf purity, ramification, and Sz(q)/SL(rank) dichotomy.',
            'A partial Fourier table plus exact Frobenius saturation supplies a rigorous lower bound.',
            'Independent full Sz(32) restriction and seven full-field direct sums are controls, not a second full degree-35 transform.',
            'Concerns this value of q only; no statement uniform in q is inferred.'])
    path=ROOT/f'results/suzuki{q}_partial{m}_certificate.json'
    path.write_text(json.dumps(output,indent=2)+'\n')
    print(output['status'])
    print('covered',covered,'fourth_sum',fourth)
    print('conservative excess',excess,'squared_gap',squared_gap)

if __name__=='__main__':
    main()
