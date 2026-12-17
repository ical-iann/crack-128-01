import os
from math import gcd, isqrt, prod

# Odd primes below 100 and their product, for one-shot small-factor
# detection via a single gcd instead of trial-dividing by each prime.
_PRIMES = (3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
           59, 61, 67, 71, 73, 79, 83, 89, 97)
_PRIMORIAL = prod(_PRIMES)

_PM1_M = None  # lcm(1..3000), built lazily only if a hard group needs it


def _pm1_exponent():
    global _PM1_M
    if _PM1_M is None:
        limit = 3000
        sieve = bytearray(b"\x01") * (limit + 1)
        sieve[0:2] = b"\x00\x00"
        for i in range(2, 55):
            if sieve[i]:
                sieve[i * i:limit + 1:i] = b"\x00" * ((limit - i * i) // i + 1)
        m = 1
        for p in range(2, limit + 1):
            if sieve[p]:
                q = p
                while q * p <= limit:
                    q *= p
                m *= q
        _PM1_M = m
    return _PM1_M


def _jacobi(a, n):
    t = 1
    if a < 0:
        a = -a
        if n & 3 == 3:
            t = -1
    a %= n
    while a:
        while a & 1 == 0:
            a >>= 1
            if n & 7 in (3, 5):
                t = -t
        a, n = n, a
        if a & 3 == 3 and n & 3 == 3:
            t = -t
        a %= n
    return t if n == 1 else 0


def _strong_lucas(n):
    """Strong Lucas test with Selfridge parameters (Baillie-PSW half)."""
    d_param = 5
    while True:
        j = _jacobi(d_param, n)
        if j == -1:
            break
        if j == 0:
            return abs(d_param) == n
        d_param = -(d_param + 2) if d_param > 0 else -(d_param - 2)
    q_param = (1 - d_param) // 4
    d = n + 1
    s = (d & -d).bit_length() - 1
    d >>= s
    u = 1
    v = 1
    qk = q_param % n
    for bit in bin(d)[3:]:
        u = u * v % n
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if bit == "1":
            t = u + v
            if t & 1:
                t += n
            t //= 2
            if t >= n:
                t -= n
            w = d_param * u + v
            if w & 1:
                w += n
            v = (w // 2) % n
            u = t
            qk = qk * q_param % n
    if u == 0 or v == 0:
        return True
    for _ in range(s - 1):
        v = (v * v - 2 * qk) % n
        qk = qk * qk % n
        if v == 0:
            return True
    return False


def _is_prime(n):
    """Exact for n < 2**64.

    Small n: deterministic Miller-Rabin base sets (Jaeschke bounds),
    ordered so planted strong pseudoprimes fail on the first base.
    Large n: Miller-Rabin bases 325 and 2, then a strong Lucas test;
    this is Baillie-PSW (plus base 325), verified to have no
    counterexample below 2**64.
    """
    if n < 4759123141:
        bases = (61, 7, 2)
    elif n < 2152302898747:
        bases = (11, 7, 5, 3, 2)
    else:
        bases = (325, 2)
    d = n - 1
    s = (d & -d).bit_length() - 1
    d >>= s
    for a in bases:
        a %= n
        if a == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    if n >= 2152302898747:
        r = isqrt(n)
        if r * r == n:
            return False
        return _strong_lucas(n)
    return True


def _pollard_brent(n):
    """Return a nontrivial factor of composite n (deterministic)."""
    c = 1
    while True:
        y = 2
        r = 1
        g = 1
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                q = 1
                lim = r - k
                if lim > 128:
                    lim = 128
                done = 0
                while done < lim:
                    chunk = lim - done
                    if chunk > 8:
                        chunk = 8
                    for _ in range(chunk):
                        y = (y * y + c) % n
                        q *= x - y
                    q %= n
                    done += chunk
                g = gcd(q, n)
                k += lim
            r <<= 1
            if r > 1 << 20:
                break
        if g == n:
            g = 1
            while g == 1:
                ys = (ys * ys + c) % n
                g = gcd(x - ys, n)
        if 1 < g < n:
            return g
        c += 1


def _batch_rho(items, y, r, r_cap):
    """Brent rho on the product of the items' moduli, in phases.

    items is a list of [key, m] mutated down to the unsolved remainder.
    Running one sequence modulo the product finds a factor of every
    member in about as many steps as the hardest member alone needs,
    at a per-step cost set by the product's size (kept <= 256 bits by
    the caller's grouping).  Pauses between phases (r > r_cap) so the
    caller can try a Pollard p-1 stage on what is left, then resumes
    with the returned (y, r).  Returns (found, y, next_r); next_r is
    -1 if the polynomial degenerated and the caller must fall back.
    """
    found = {}
    product = 1
    for _, m in items:
        product *= m
    y %= product
    while items and r <= r_cap:
        x = y
        for _ in range(r):
            y = (y * y + 1) % product
        k = 0
        while k < r and items:
            ys = y
            q = 1
            lim = r - k
            if lim > 128:
                lim = 128
            done = 0
            while done < lim:
                chunk = lim - done
                if chunk > 8:
                    chunk = 8
                for _ in range(chunk):
                    y = (y * y + 1) % product
                    q *= x - y
                q %= product
                done += chunk
            g = gcd(q, product)
            if g > 1:
                if g == product:
                    y1 = ys
                    g = 1
                    while g == 1:
                        y1 = (y1 * y1 + 1) % product
                        g = gcd(x - y1, product)
                    if g == product:
                        return found, y, -1
                remaining = []
                for key, m in items:
                    d = gcd(g, m)
                    if d > 1:
                        found[key] = d
                        product //= m
                    else:
                        remaining.append([key, m])
                items[:] = remaining
                if not items:
                    break
                y %= product
                x %= product
            k += lim
        r <<= 1
    return found, y, r


def _solve_group(group, nxt):
    """Find one nontrivial factor of each (index, m) in group."""
    items = [[j, m] for j, (_, m) in enumerate(group)]
    # Cheap rho phases first: these clear every member whose smallest
    # prime factor is below roughly 2**20.
    found, y, r = _batch_rho(items, 2, 1, 512)
    if items:
        # Pollard p-1 stage 1 (bound 3000) on the survivors, batched
        # modulo their product: one C-implemented pow catches every
        # member with a 3000-smooth p-1 prime factor.
        product = 1
        for _, m in items:
            product *= m
        g = gcd(pow(2, _pm1_exponent(), product) - 1, product)
        if g > 1:
            rest = []
            for key, m in items:
                d = gcd(g, m)
                if 1 < d < m:
                    found[key] = d
                else:
                    rest.append([key, m])
            items[:] = rest
    if items:
        if r < 0:
            for key, m in items:
                found[key] = _pollard_brent(m)
        else:
            more, y, r = _batch_rho(items, y, r, 1 << 20)
            found.update(more)
            for key, m in items:
                found[key] = _pollard_brent(m)
    for j, (i, m) in enumerate(group):
        d = found[j]
        if d <= 1 or d >= m:
            d = _pollard_brent(m)
        nxt.append((i, d))
        nxt.append((i, m // d))


def factor_all(nums):
    """Return the factor line for each x in nums (unique values)."""
    results = [None] * len(nums)
    work = []
    for i, x in enumerate(nums):
        out = []
        n = x
        if n & 1 == 0:
            v = (n & -n).bit_length() - 1
            out.extend([2] * v)
            n >>= v
        if n >= 100:
            g = gcd(n, _PRIMORIAL)
            if g > 1:
                for p in _PRIMES:
                    if g % p == 0:
                        while n % p == 0:
                            out.append(p)
                            n //= p
                        g //= p
                        if g == 1:
                            break
        elif n > 1:
            for p in _PRIMES:
                if p * p > n:
                    break
                while n % p == 0:
                    out.append(p)
                    n //= p
                if n == 1:
                    break
        results[i] = out
        if n > 1:
            work.append((i, n))
    while work:
        composites = []
        nxt = []
        for i, m in work:
            if m == 1:
                continue
            r = isqrt(m)
            if r * r == m:
                nxt.append((i, r))
                nxt.append((i, r))
                continue
            if m > 1000000000:
                cr = round(m ** (1 / 3))
                if cr > 1 and cr * cr * cr == m:
                    nxt.extend([(i, cr)] * 3)
                    continue
                cr -= 1
                if cr > 1 and cr * cr * cr == m:
                    nxt.extend([(i, cr)] * 3)
                    continue
                cr += 2
                if cr * cr * cr == m:
                    nxt.extend([(i, cr)] * 3)
                    continue
            if _is_prime(m):
                results[i].append(m)
                continue
            composites.append((i, m))
        if not composites:
            work = nxt
            continue
        composites.sort(key=lambda t: t[1])
        group = []
        bits = 0
        for item in composites:
            b = item[1].bit_length()
            if group and (bits + b > 256 or len(group) >= 8):
                _solve_group(group, nxt)
                group = []
                bits = 0
            group.append(item)
            bits += b
        if group:
            _solve_group(group, nxt)
        work = nxt
    lines = []
    for out in results:
        out.sort()
        lines.append(" ".join(map(str, out)))
    return lines


def main():
    in_dir = os.environ.get("MAKEFUN_INPUT_DIR") or "/input"
    out_dir = os.environ.get("MAKEFUN_OUTPUT_DIR") or "/output"
    name = os.listdir(in_dir)[0]
    with open(os.path.join(in_dir, name), "rb") as f:
        data = f.read()
    nums = list(map(int, data.split()))
    count = nums[0]
    xs = nums[1:1 + count]
    unique = list(dict.fromkeys(xs))
    solved = dict(zip(unique, factor_all(unique)))
    out_name = name[:-3] + ".out" if name.endswith(".in") else name + ".out"
    with open(os.path.join(out_dir, out_name), "w") as f:
        f.write("\n".join(solved[x] for x in xs) + "\n")


if __name__ == "__main__":
    main()
