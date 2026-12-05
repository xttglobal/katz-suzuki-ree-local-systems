# Independent check of the paper's remark on F_{27^2} = F_3[u]/(u^6 - u - 1), n = 1.
import cmath


def mul(a, b):
    r = [0] * 11
    for i in range(6):
        if a[i]:
            for j in range(6):
                r[i + j] = (r[i + j] + a[i] * b[j]) % 3
    for k in range(10, 5, -1):  # u^k = u^(k-6) * (u + 1)
        c = r[k]
        if c:
            r[k] = 0
            r[k - 6] = (r[k - 6] + c) % 3
            r[k - 5] = (r[k - 5] + c) % 3
    return tuple(r[:6])


def add(a, b):
    return tuple((x + y) % 3 for x, y in zip(a, b))


def neg(a):
    return tuple((-x) % 3 for x in a)


elems = []
for v in range(3 ** 6):
    t = []
    w = v
    for _ in range(6):
        t.append(w % 3)
        w //= 3
    elems.append(tuple(t))
zero = (0,) * 6
one = (1, 0, 0, 0, 0, 0)


def pw(a, e):
    r = one
    b = a
    while e:
        if e & 1:
            r = mul(r, b)
        b = mul(b, b)
        e >>= 1
    return r


u = (0, 1, 0, 0, 0, 0)
assert pw(u, 728) == one
assert pw(u, 364) != one and pw(u, 182) != one and pw(u, 104) != one and pw(u, 56) != one  # u primitive


def tr(x):
    s = zero
    y = x
    for _ in range(6):
        s = add(s, y)
        y = pw(y, 3)
    assert s[1:] == (0,) * 5
    return s[0]


sq = set(mul(x, x) for x in elems if x != zero)
assert len(sq) == 364


def chi(x):
    return 0 if x == zero else (1 if x in sq else -1)


n = 1
h = 3 ** n
q = 3 ** (2 * n + 1)
e = q - 3 * h + 1
a = q + 3 * h + 1
zeta = cmath.exp(2j * cmath.pi / 3)
fib = {}
for y in elems:
    b = add(mul(y, y), pw(y, 3 * h))
    fib[b] = fib.get(b, 0) + 1
trs = {x: tr(x) for x in elems}
xe = {x: pw(x, e) for x in elems}
P = {}
for x in elems:
    Y = xe[x]
    P[x] = add(add(pw(Y, a), neg(pw(Y, 3 * h + 2))), add(neg(pw(Y, 2 * h + 1)), neg(Y)))
for phi1 in (zeta, zeta.conjugate()):
    phi = {0: 1, 1: phi1, 2: phi1.conjugate()}
    beta = phi[1] - phi[2]
    norm = -1 / beta ** 6
    freq = {}
    fails = 0
    for t in elems:
        S = sum(chi(x) * phi[tr(add(P[x], mul(t, x)))] for x in elems)
        T = norm * S
        Tr_ = round(T.real)
        assert abs(T - Tr_) < 1e-6, T
        freq[Tr_] = freq.get(Tr_, 0) + 1
        fiber = fib.get(add(one, neg(t)), 0) - 1
        if fiber != Tr_:
            fails += 1
        if t == one:
            print("t=1: normalized trace", Tr_, "fiber expression", fiber)
    print("phi(1) =", phi1, "freq", dict(sorted(freq.items())), "failures", fails)
