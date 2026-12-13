"""Exponential structural diagnostic. This script is outside the Lean proof."""
import argparse
from itertools import combinations
import json
from pathlib import Path


def graph(n, edges):
    if type(n) is not int or n < 0:
        raise ValueError("expected nonnegative integer n")
    g = [set() for _ in range(n)]
    for x, y in edges:
        if any(type(z) is not int or not 0 <= z < n for z in (x, y)) or x == y or y in g[x]:
            raise ValueError("list each edge of a simple graph once, using labels 0,...,n-1")
        g[x].add(y)
        g[y].add(x)
    return g


def cycle(g, remaining):
    seen = set()
    path = []
    index = {}

    def visit(x, parent):
        path.append(x)
        index[x] = len(path) - 1
        seen.add(x)
        for y in sorted(g[x] & remaining):
            if y == parent:
                continue
            if y in index:
                return path[index[y]:]
            if y not in seen:
                ans = visit(y, x)
                if ans is not None:
                    return ans
        path.pop()
        del index[x]
        return None

    for v in sorted(remaining):
        if v not in seen:
            ans = visit(v, None)
            if ans is not None:
                return ans
    return None


def search(g, budget):
    """Branch on the vertices of an unhit cycle. Prune monotone violations."""
    active = set(range(len(g)))
    used = set()

    def solve(q, paid, occupied):
        if q in used:
            return None
        used.add(q)
        ring = cycle(g, active - q)
        if ring is None:
            return sorted(q)
        for v in sorted(ring, key=lambda x: (-len(g[x]), x)):
            fee = len(g[v] & q)
            if (budget is not None and paid + fee > budget) or occupied & g[v]:
                continue
            ans = solve(q | {v}, paid + fee, occupied | g[v])
            if ans is not None:
                return ans
        return None

    return solve(frozenset(), 0, set())


def decomposition(g):
    """Return a sufficient Family certificate, or None. Peel trees first."""
    core = set(range(len(g)))
    tail = []
    while True:
        x = next((v for v in sorted(core) if len(g[v] & core) < 2), None)
        if x is None:
            break
        tail.append([x, *sorted(g[x] & core)])
        core.remove(x)
    base = set(core)
    rings = []
    # Only remove private cycles in the original core. Leave each root in place.
    for r in sorted(core):
        if r not in base:
            continue
        for x in sorted(g[r] & core):
            if x not in base:
                continue
            path = [r]
            while x != r and x in base and x not in path and len(g[x] & core) == 2:
                nxt, = (g[x] & core) - {path[-1]}
                path.append(x)
                x = nxt
            if x == r and len(path) >= 3:
                rings.append(path)
                base.difference_update(path[1:])
    if not rings or cycle(g, base):
        return None
    return dict(base=sorted(base), cycles=rings, additions=tail[::-1])


def check_build(g, cert):
    """Replay the proposed construction against every input edge."""
    base = set(cert["base"])
    assert cycle(g, base) is None and cert["cycles"]
    built = set(base)
    edges = {(x, y) for x in base for y in g[x] & base if x < y}
    for ring in cert["cycles"]:
        assert ring[0] in base and len(ring) >= 3 and len(set(ring)) == len(ring)
        assert not built.intersection(ring[1:])
        built.update(ring)
        for x, y in zip(ring, ring[1:] + ring[:1]):
            edges.add(tuple(sorted((x, y))))
    for x, *old in cert["additions"]:
        assert x not in built and len(old) <= 1 and set(old) <= built
        built.add(x)
        if old:
            edges.add(tuple(sorted((x, old[0]))))
    assert built == set(range(len(g)))
    assert edges == {(x, y) for x in built for y in g[x] if x < y}


def report(g):
    family = decomposition(g)
    if family:
        check_build(g, family)
    a = search(g, 0)
    b = a if a is not None else search(g, 1)
    c = b if b is not None else search(g, None)
    verdict = ("upper bound 131 S for large k" if b is None else
               "triangle order" if family else "outside certified positive range")
    return dict(n=len(g), edges=sum(map(len, g)) // 2, quiet=a, test=b, screen=c,
                family=family, verdict=verdict)


def examples():
    eight = [(0, 5), (0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0),
             (5, 6), (6, 7), (7, 5)]
    yield "one", graph(8, eight)
    yield "two", graph(16, eight + [(a + 8, b + 8) for a, b in eight])
    yield "three-triangle chain", graph(7, [(i + a, i + b) for i in (0, 2, 4)
                                           for a, b in [(0, 1), (1, 2), (0, 2)]])
    yield "forest, petals and trees", graph(18,
        [(0, 1), (1, 2), (2, 3), (1, 4), (4, 5), (5, 6),
         (0, 7), (7, 8), (8, 0), (1, 9), (9, 10), (10, 1),
         (2, 11), (11, 12), (12, 2), (4, 13), (13, 14), (14, 15), (15, 4),
         (14, 16), (16, 17)])
    yield "three-page book", graph(5, [(0, 1)] + [(x, y) for x in (0, 1) for y in (2, 3, 4)])


def check():
    # Independent subset enumeration and leaf stripping on every labelled graph through five vertices.
    count = 0
    for n in range(6):
        e = list(combinations(range(n), 2))
        for mask in range(1 << len(e)):
            g = graph(n, [a for i, a in enumerate(e) if mask >> i & 1])
            feasible = []
            for k in range(1 << n):
                q = {v for v in range(n) if k >> v & 1}
                if any(len(d & q) > 1 for d in g):
                    continue
                t = set(range(n)) - q
                while t:
                    leaves = {v for v in t if len(g[v] & t) <= 1}
                    if not leaves:
                        break
                    t -= leaves
                if not t:
                    feasible.append(sum(len(g[x] & q) for x in q) // 2)
            for budget in [0, 1, None]:
                assert (search(g, budget) is not None) == any(
                    budget is None or value <= budget for value in feasible)
            report(g)
            count += 1
    print(f"PASS {count} labelled graphs, budgets 0, 1 and unrestricted")
    a, b, c, d, e = [report(g) for _, g in examples()]
    assert a["test"] == [0, 5] and a["quiet"] is None
    assert b["screen"] == [0, 5, 8, 13] and b["test"] is None
    assert c["screen"] is None and d["family"] and d["quiet"] is not None
    assert e["test"] is not None and e["family"] is None
    print("PASS five example checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    if args.check:
        check()
    elif args.file:
        print(json.dumps(report(graph(**json.loads(args.file.read_text(encoding="utf-8")))), indent=2))
    else:
        print(json.dumps({name: report(g) for name, g in examples()}, indent=2))
