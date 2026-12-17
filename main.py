import os
import sys

LO = [0] * 256
HI = [0] * 256
POP = [0] * 256
for _d in range(1, 256):
    LO[_d] = (_d & -_d).bit_length()
    HI[_d] = _d.bit_length()
    POP[_d] = _d.bit_count()
CACHE = {}
VALS = ['', '1', '2', '3', '4', '5', '6', '7', '8']


def tables(n):
    t = CACHE.get(n)
    if t is not None:
        return t
    peers = []
    units = []
    for r in range(n):
        units.append(tuple(r * n + c for c in range(n)))
    for c in range(n):
        units.append(tuple(r * n + c for r in range(n)))
    for i in range(n * n):
        r, c = divmod(i, n)
        peers.append(tuple(
            [r * n + j for j in range(n) if j != c]
            + [j * n + c for j in range(n) if j != r]))
    runit = [i // n for i in range(n * n)]
    cunit = [n + i % n for i in range(n * n)]
    t = (peers, units, runit, cunit)
    CACHE[n] = t
    return t


def solve(n, givens, pairs):
    m = n * n
    full = (1 << n) - 1
    peers, units, runit, cunit = tables(n)
    lt = [[] for _ in range(m)]
    gt = [[] for _ in range(m)]
    for a, b in pairs:
        lt[a].append(b)
        gt[b].append(a)
    down = [-1] * m
    up = [-1] * m

    def calc_down(a):
        v = down[a]
        if v >= 0:
            return v
        down[a] = 0
        best = 0
        for b in gt[a]:
            d = calc_down(b) + 1
            if d > best:
                best = d
        down[a] = best
        return best

    def calc_up(a):
        v = up[a]
        if v >= 0:
            return v
        up[a] = 0
        best = 0
        for b in lt[a]:
            d = calc_up(b) + 1
            if d > best:
                best = d
        up[a] = best
        return best

    dom = [0] * m
    initq = []
    for i in range(m):
        g = givens[i]
        if g:
            dom[i] = 1 << (g - 1)
            initq.append(i)
        else:
            lo = calc_down(i)
            hi = n - calc_up(i)
            dom[i] = ((1 << hi) - 1) ^ ((1 << lo) - 1)
            if dom[i] != full:
                initq.append(i)
    deg = [len(lt[i]) + len(gt[i]) + 2 for i in range(m)]
    wgt = [0] * m
    nunits = 2 * n

    def mark(dirtyf, dirty, p):
        u = runit[p]
        if not dirtyf[u]:
            dirtyf[u] = 1
            dirty.append(u)
        u = cunit[p]
        if not dirtyf[u]:
            dirtyf[u] = 1
            dirty.append(u)

    def propagate(dom, queue):
        inq = bytearray(m)
        dirtyf = bytearray(nunits)
        dirty = []
        seenlo = bytearray(m)
        seenhi = bytearray(m)
        singled = bytearray(m)
        for i in queue:
            inq[i] = 1
            mark(dirtyf, dirty, i)
        while True:
            while queue:
                i = queue.pop()
                inq[i] = 0
                d = dom[i]
                if not d:
                    return i + 1
                if d & (d - 1) == 0 and not singled[i]:
                    singled[i] = 1
                    bit = ~d
                    for p in peers[i]:
                        pd = dom[p]
                        if pd & d:
                            nd = pd & bit
                            if not nd:
                                return p + 1
                            dom[p] = nd
                            if not inq[p]:
                                queue.append(p)
                                inq[p] = 1
                            mark(dirtyf, dirty, p)
                hi = HI[d]
                if hi != seenhi[i]:
                    seenhi[i] = hi
                    keep = (1 << (hi - 1)) - 1
                    for b in gt[i]:
                        bd = dom[b]
                        nd = bd & keep
                        if nd != bd:
                            if not nd:
                                return b + 1
                            dom[b] = nd
                            if not inq[b]:
                                queue.append(b)
                                inq[b] = 1
                            mark(dirtyf, dirty, b)
                lo = LO[d]
                if lo != seenlo[i]:
                    seenlo[i] = lo
                    keep = full ^ ((1 << lo) - 1)
                    for b in lt[i]:
                        bd = dom[b]
                        nd = bd & keep
                        if nd != bd:
                            if not nd:
                                return b + 1
                            dom[b] = nd
                            if not inq[b]:
                                queue.append(b)
                                inq[b] = 1
                            mark(dirtyf, dirty, b)
            if not dirty:
                return 0
            todo = dirty
            dirty = []
            for u in todo:
                dirtyf[u] = 0
            for u in todo:
                cnt = [0] * n
                last = [-1] * n
                for i in units[u]:
                    d = dom[i]
                    while d:
                        bit = d & -d
                        v = HI[bit] - 1
                        cnt[v] += 1
                        last[v] = i
                        d ^= bit
                for v in range(n):
                    c = cnt[v]
                    if c == 0:
                        return m + 1
                    if c == 1:
                        i = last[v]
                        if dom[i] != (1 << v):
                            dom[i] = 1 << v
                            if not inq[i]:
                                queue.append(i)
                                inq[i] = 1
                            mark(dirtyf, dirty, i)
            for u in todo:
                seen = {}
                for i in units[u]:
                    d = dom[i]
                    if POP[d] == 2:
                        if d in seen:
                            seen[d].append(i)
                        else:
                            seen[d] = [i]
                for mask, cells in seen.items():
                    if len(cells) == 2:
                        a, b = cells
                        for i in units[u]:
                            if i != a and i != b and dom[i] & mask:
                                nd = dom[i] & ~mask
                                if not nd:
                                    return i + 1
                                dom[i] = nd
                                if not inq[i]:
                                    queue.append(i)
                                    inq[i] = 1
                                mark(dirtyf, dirty, i)
            if not queue and not dirty:
                return 0

    def search(dom):
        best = -1
        bestkey = None
        for i in range(m):
            c = POP[dom[i]]
            if c > 1:
                key = c / (deg[i] + wgt[i])
                if bestkey is None or key < bestkey:
                    bestkey = key
                    best = i
        if best < 0:
            return dom
        d = dom[best]
        while d:
            bit = d & -d
            d ^= bit
            nd = dom[:]
            nd[best] = bit
            cf = propagate(nd, [best])
            if cf == 0:
                r = search(nd)
                if r is not None:
                    return r
            else:
                wgt[best] += 5
                if cf <= m:
                    wgt[cf - 1] += 5
        return None

    if propagate(dom, initq) != 0:
        return dom
    r = search(dom)
    return r if r is not None else dom


def main():
    inp = None
    names = []
    try:
        names = os.listdir('/input')
        if names:
            inp = '/input/' + names[0]
    except OSError:
        pass
    if inp:
        with open(inp, 'rb') as f:
            data = f.read()
    else:
        data = sys.stdin.buffer.read()
    nums = list(map(int, data.split()))
    if not nums:
        return
    pos = 1
    t = nums[0]
    out = []
    for _ in range(t):
        n = nums[pos]
        k = nums[pos + 1]
        pos += 2
        givens = nums[pos:pos + n * n]
        pos += n * n
        pairs = []
        for _ in range(k):
            r1 = nums[pos]
            c1 = nums[pos + 1]
            r2 = nums[pos + 2]
            c2 = nums[pos + 3]
            pos += 4
            pairs.append((r1 * n + c1, r2 * n + c2))
        dom = solve(n, givens, pairs)
        vals = [VALS[HI[d]] for d in dom]
        for r in range(n):
            out.append(' '.join(vals[r * n:(r + 1) * n]))
    text = '\n'.join(out) + '\n'
    if inp:
        os.makedirs('/output', exist_ok=True)
        base = names[0]
        outname = base[:-3] + '.out' if base.endswith('.in') else base + '.out'
        with open('/output/' + outname, 'w') as f:
            f.write(text)
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
