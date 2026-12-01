#!/usr/bin/env python3
"""Independent bit-polynomial audit and direct-sum parameter construction.

Uses neither Sage nor the producer's finite-field multiplication. The
normal basis and quadratic form are reconstructed and compared exactly.
"""
from pathlib import Path
import json
import hashlib
import sys

ROOT = Path(__file__).resolve().parents[1]


def prime_factors(n):
    result = []
    d = 2
    while d*d <= n:
        if n % d == 0:
            result.append(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        result.append(n)
    return result


def polynomial_gcd(a, b):
    while b:
        while a.bit_length() >= b.bit_length():
            a ^= b << (a.bit_length()-b.bit_length())
        a, b = b, a
    return a


def audit(m):
    path = ROOT/f'data/suzuki_partial_field_{m}.json'
    source = json.loads(path.read_text())
    n, modulus = source['n'], source['modulus']
    Q, order = 2**m, 2**m-1

    def mul(a, b):
        answer = 0
        while b:
            if b & 1:
                answer ^= a
            b >>= 1
            a <<= 1
            if a & Q:
                a ^= modulus
        return answer

    def power(a, b):
        answer = 1
        while b:
            if b & 1:
                answer = mul(answer, a)
            a = mul(a, a)
            b >>= 1
        return answer

    frobs = [2]
    for _ in range(m):
        frobs.append(mul(frobs[-1], frobs[-1]))
    assert frobs[m] == 2
    degree_factors = prime_factors(m)
    assert all(polynomial_gcd(frobs[m//p] ^ 2, modulus) == 1
               for p in degree_factors)
    order_factors = prime_factors(order)
    assert power(2, order) == 1
    assert all(power(2, order//p) != 1 for p in order_factors)

    def trace(a):
        out = 0
        for _ in range(m):
            out ^= a
            a = mul(a, a)
        assert out in (0, 1)
        return out

    def quadratic(x):
        # Direct successive Witt additions, independent of Sage/config code.
        low = high = 0
        u = x
        for _ in range(m):
            high ^= mul(low, u)
            low ^= u
            u = mul(u, u)
        assert low in (0, 1) and high in (0, 1)
        u, ordinary = x, 0
        for _ in range(n):
            u = mul(u, u)
            ordinary ^= trace(mul(x, u))
        return low + 2*(high ^ ordinary)

    diagonal = [quadratic(1 << i) for i in range(m)]
    polar = [sum((((quadratic((1 << i) ^ (1 << j))-
                   diagonal[i]-diagonal[j]) % 4)//2) << j
                 for j in range(m)) for i in range(m)]
    assert diagonal == source['quadratic_diagonal']
    assert polar == source['quadratic_polar']

    normal = [source['normal'][0]]
    for _ in range(m-1):
        normal.append(mul(normal[-1], normal[-1]))
    assert normal == source['normal']
    assert mul(normal[-1], normal[-1]) == normal[0]
    assert all(trace(x) == 1 for x in normal)
    # Invert polynomial-coordinate columns of the normal basis over F2.
    rows = [sum(((normal[j] >> i) & 1) << j for j in range(m)) |
            (1 << (m+i)) for i in range(m)]
    for j in range(m):
        pivot = next(i for i in range(j, m) if (rows[i] >> j) & 1)
        rows[pivot], rows[j] = rows[j], rows[pivot]
        for i in range(m):
            if i != j and ((rows[i] >> j) & 1):
                rows[i] ^= rows[j]
    inverse_rows = [row >> m for row in rows]
    assert all((rows[i] & order) == 1 << i for i in range(m))

    chosen = (0, 1, 4, 10)
    free = [j for j in range(m) if j not in chosen]
    selected_mask = sum(1 << j for j in chosen)
    size = 2**(m-4)
    indices = [0, 1, 19, 314159 % size, size//3, size//2, size-1]
    parameters = []
    for index in indices:
        dual_word = selected_mask + sum(((index >> j) & 1) << p
                                        for j, p in enumerate(free))
        linear_mask = 0
        for j in range(m):
            if (dual_word >> j) & 1:
                linear_mask ^= inverse_rows[j]
        assert all(((linear_mask & normal[j]).bit_count() & 1) ==
                   ((dual_word >> j) & 1) for j in range(m))
        parameters.append(dict(free_index=index, dual_normal_word=dual_word,
                               polynomial_linear_mask=linear_mask))
    exponent = 2**(2*n+1)+1-2**(n+1)
    result = dict(degree=m, n=n, modulus=modulus,
                  field_irreducibility_checked=True,
                  irreducibility_degree_prime_factors=degree_factors,
                  primitive_element=2, multiplicative_order=order,
                  multiplicative_order_prime_factors=order_factors,
                  exponent=exponent, multiplier=power(2, exponent),
                  quadratic_diagonal=diagonal, quadratic_polar=polar,
                  parameters=parameters,
                  checked_quadratic_entries=m*m+m,
                  source_sha256=hashlib.sha256(path.read_bytes()).hexdigest())
    output_path = ROOT/f'results/suzuki_uniform_partial_audit_config_{m}.json'
    output_path.write_text(json.dumps(result, indent=2)+'\n')
    numbers = ([m, n, modulus, result['multiplier']] + diagonal + polar +
               [p['polynomial_linear_mask'] for p in parameters])
    (ROOT/f'data/suzuki_uniform_partial_audit_{m}.txt').write_text(
        '\n'.join(map(str, numbers))+'\n')
    print(json.dumps({k: v for k, v in result.items()
                      if k not in ('quadratic_diagonal', 'quadratic_polar')}, indent=2))


if __name__ == '__main__':
    audit(int(sys.argv[1]) if len(sys.argv) > 1 else 35)
