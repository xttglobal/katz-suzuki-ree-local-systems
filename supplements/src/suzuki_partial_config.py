"""Exact field and quadratic-form inputs for a Frobenius-saturated moment.

The phase in the auxiliary variable y=x^e is Z/4-quadratic.  Sage constructs
its diagonal and polar form directly by summing Witt Frobenius conjugates.
The normal basis makes Frobenius a rotation on Fourier parameter indices.
"""
import json
from pathlib import Path
from sage.all import GF, matrix

ROOT = Path(__file__).resolve().parents[1]


def build(m, n):
    k = GF(2**m, 'z')
    modulus = sum(int(c) << j for j, c in enumerate(k.modulus()))
    def quadratic(x):
        a, b, u = k.zero(), k.zero(), x
        for _ in range(m):
            b += a*u
            a += u
            u *= u
        return (int(a) + 2*int(b) + 2*sum(
            int((x**(1+2**j)).trace()) for j in range(1,n+1))) % 4
    for code in range(2,10000):
        beta = k.from_integer(code)
        normal = [beta**(2**j) for j in range(m)]
        mat = matrix(GF(2), m, m, lambda i,j: (int(normal[j].to_integer()) >> i) & 1)
        if mat.is_invertible():
            break
    else:
        raise RuntimeError('normal basis not found')
    assert sum(normal, k.zero()) == 1
    basis = [k.from_integer(1 << i) for i in range(m)]
    diag = [quadratic(x) for x in basis]
    polar = []
    for i, x in enumerate(basis):
        mask = 0
        for j, y in enumerate(basis):
            delta = (quadratic(x+y)-diag[i]-diag[j]) % 4
            assert delta % 2 == 0
            mask |= (delta//2) << j
        polar.append(mask)
    # Independent closed expression for the polarization.
    for i,x in enumerate(basis):
        for j,y in enumerate(basis):
            value = x*y + sum((x*y**(2**a)+y*x**(2**a)
                              for a in range(1,n+1)), k.zero())
            assert int(value.trace()) == ((polar[i] >> j) & 1)
    normal_codes = [int(x.to_integer()) for x in normal]
    return dict(m=m,n=n,modulus=modulus,normal=normal_codes,
                normal_powers=[[int((x**(2**j)).to_integer()) for x in normal]
                               for j in range(m)],
                quadratic_diagonal=diag,quadratic_polar=polar,
                checked_polar_entries=m*m)


if __name__ == '__main__':
    for m,n in [(15,1),(25,2),(35,3)]:
        data=build(m,n)
        path=ROOT/f'data/suzuki_partial_field_{m}.json'
        path.write_text(json.dumps(data,indent=2)+'\n')
        # Whitespace data are deliberately separate from the human-readable JSON.
        numbers=[m,n,data['modulus']]+data['normal']+data['quadratic_diagonal']+data['quadratic_polar']
        (ROOT/f'data/suzuki_partial_field_{m}.txt').write_text('\n'.join(map(str,numbers))+'\n')
        print(m, data['modulus'], 'normal generator',data['normal'][0],flush=True)
