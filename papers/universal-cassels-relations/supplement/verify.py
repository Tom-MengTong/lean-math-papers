from math import gcd

def check(block):
    z = list(map(int, block.split()))
    n = len(z)//2
    assert len(z) == 2*n and n in (42, 76)
    N, O, W, signs, seen = {}, {}, {}, {}, set()
    for i, (x, y) in enumerate(zip(z[::2], z[1::2])):
        assert gcd(x, y) == gcd(x, 10) == 1 and y%2 == 0
        A, B = x*x-5*x*y+5*y*y, x*y
        a = 10*(A*A+2*A*B+5*B*B)
        support = set()
        for t, rows, unit in [(abs(A*A-5*B*B), N, -2*a),
                               (abs(x*x-5*y*y), W, a)]:
            assert t > 0
            p = 2
            while t > 1:
                if t%p:
                    p += 1
                    continue
                assert p > 5 and unit%p
                bit = pow(unit, (p-1)//2, p)
                assert signs.setdefault(p, bit) == bit
                support.add(p)
                while t%p == 0:
                    t //= p
                    rows[p] = rows.get(p, 0) ^ (1 << i)
                    if rows is N:
                        key = (p, A*pow(B, -1, p)%p)
                        O[key] = O.get(key, 0) ^ (1 << i)
        fs = frozenset(support)
        assert fs not in seen
        seen.add(fs)
    for rows in (N, O, W):
        assert all(v.bit_count()%2 == 0 for v in rows.values())
    piv = {}
    for v in [(1 << n)-1, *N.values()]:
        while v:
            j = v.bit_length()
            if j not in piv:
                piv[j] = v
                break
            v ^= piv[j]
    assert len(piv) == n-1
    return n, len(N), len(W), len(N.keys() & W.keys())

if __name__ == "__main__":
    from pathlib import Path

    if not __debug__:
        raise SystemExit("Run without -O to enable all checks.")
    for expected in [(42, 48, 28, 7), (76, 87, 44, 0)]:
        filename = Path(__file__).with_name(f"pairs-{expected[0]}.txt")
        result = check(filename.read_text(encoding="ascii"))
        assert result == expected
        print(result)
