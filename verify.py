#!/usr/bin/env python3
"""Exact finite checks for deterministic parallel matching in cubic graphs.

Standard library only. Run python3 -I -B -W error verify.py.
This is an exact small-instance oracle and implementation of the reductions,
not a circuit generator. Edge numbers are labels, including on parallel edges.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, product, permutations
from fractions import Fraction
from random import Random


def check(ok, *context):
    if not ok:
        raise AssertionError(context)


def edge(a, b):
    return (a, b) if a < b else (b, a)


def ring(n, offset=0, step=1):
    return [edge(offset+i, offset+(i+step) % n) for i in range(n)]


def petersen():
    return ring(5) + ring(5, 5, 2) + [(i, i+5) for i in range(5)]


def prism(n):
    return ring(n) + ring(n, n) + [(i, i+n) for i in range(n)]


def flower(n):
    # Isaacs flower graph with hubs i and three leaves i+n,i+2n,i+3n.
    return ([(i, i+n*j) for j in range(1, 4) for i in range(n)] +
            ring(n, n) + ring(2*n, 2*n))


def expand_triangle(E, v):
    n = 1+max(max(e) for e in E)
    incident = [e for e in E if v in e]
    check(len(incident) == 3, 'expand')
    return ([e for e in E if v not in e] +
            [edge(a+b-v, w) for (a, b), w in zip(incident, (v, n, n+1))] +
            [(v, n), (v, n+1), (n, n+1)])


def splice(E, F, a, b):
    n = 1+max(max(e) for e in E)
    x, y = E[a]
    u, v = F[b]
    return (E[:a]+E[a+1:] + [(i+n, j+n) for i, j in F[:b]+F[b+1:]]
            + [(x, u+n), (y, v+n)])


class Graph:
    def __init__(self, n, edges):
        self.n = n
        self.V = frozenset(range(n))
        self.E = tuple(edge(a, b) for a, b in edges)
        self.M = frozenset(range(len(self.E)))
        self.adj = [[] for _ in range(n)]
        for i, (a, b) in enumerate(self.E):
            check(0 <= a < b < n, 'loop or label', a, b, n)
            self.adj[a].append((b, i))
            self.adj[b].append((a, i))

    def bd(self, X):
        return frozenset(i for i, (a, b) in enumerate(self.E)
                         if (a in X) != (b in X))

    def components(self, vertices=None, drop=frozenset()):
        todo = set(self.V if vertices is None else vertices)
        out = []
        while todo:
            a = min(todo)
            todo.remove(a)
            seen = {a}
            stack = [a]
            while stack:
                for v, i in self.adj[stack.pop()]:
                    if i not in drop and v in todo:
                        todo.remove(v)
                        seen.add(v)
                        stack.append(v)
            out.append(frozenset(seen))
        return out

    def bridges(self, drop=frozenset()):
        # Low-link computation treating parent edges (not parent vertices) as special.
        t, low, bridges = {}, {}, set()

        def dfs(v, prev):
            low[v] = t[v] = len(t)
            for w, i in self.adj[v]:
                if i == prev or i in drop:
                    continue
                if w in t:
                    low[v] = min(low[v], t[w])
                else:
                    dfs(w, i)
                    low[v] = min(low[v], low[w])
                    if low[w] > t[v]:
                        bridges.add(i)
        for v in range(self.n):
            if v not in t:
                dfs(v, -1)
        return bridges

    def connected(self, drop=frozenset()):
        return len(self.components(drop=drop)) <= 1

    def cubic(self):
        return all(len(row) == 3 for row in self.adj)

    def petersen_class(self):
        return self.cubic() and self.connected() and not self.bridges()

    def is_matching(self, A, covered=None):
        X = self.V if covered is None else covered
        return (A <= self.M and 2*len(A) == len(X)
                and frozenset(v for i in A for v in self.E[i]) == X)

    def matchings(self, V=None):
        X = self.V if V is None else frozenset(V)
        if not X:
            yield frozenset()
            return
        if len(X) % 2:
            return
        a = min(X)
        for b, i in self.adj[a]:
            if b in X:
                for h in self.matchings(X-{a, b}):
                    yield h | {i}

    def one(self, need=None):
        if need is None:
            return next(self.matchings(), None)
        A = next(self.matchings(self.V-set(self.E[need])), None)
        return None if A is None else A | {need}

    def walk(self, a, b, drop, allow=None):
        par = {a: None}
        Q = deque([a])
        while Q:
            w = Q.popleft()
            if w == b:
                A = []
                while w != a:
                    w, i = par[w]
                    A.append(i)
                return tuple(reversed(A))
            for v, i in self.adj[w]:
                if i not in drop and v not in par and (allow is None or v in allow):
                    par[v] = (w, i)
                    Q.append(v)
        return None

    def cycles(self, limit, V=None, exact=False):
        # Vertex-simple even cycles, one start/orientation, retaining edge labels.
        X = self.V if V is None else V
        for a in sorted(X):
            S = [((a,), ())]
            while S:
                P, A = S.pop()
                for b, i in self.adj[P[-1]]:
                    if b == a and len(P) >= 4 and not len(P) % 2 and P[1] < P[-1]:
                        if not exact or len(P) == limit:
                            yield P, A+(i,)
                    if len(P) < limit and b > a and b in X and b not in P:
                        S.append((P+(b,), A+(i,)))

    def hamilton(self, omitted=None):
        vertices = self.V if omitted is None else self.V-{omitted}
        a = min(vertices)

        @lru_cache(None)
        def visit(v, allowed):
            if not allowed:
                return any(w == a for w, _ in self.adj[v])
            return any(visit(w, allowed-{w}) for w, _ in self.adj[v] if w in allowed)
        return visit(a, vertices-{a})


def make(E):
    return Graph(1+max(max(e) for e in E), E)


def cubic_generator(n, simple=False):
    # Each row distributes its remaining degree among later labels.
    def rec(i, d, E):
        if i == n:
            yield Graph(n, E)
            return
        a = d[i]

        def fill(j, left, row):
            if left == 0:
                yield from rec(i+1, d, E+row)
            elif j < n:
                for z in range(min(d[j], left, 1 if simple else 3)+1):
                    d[j] -= z
                    yield from fill(j+1, left-z, row+[(i, j)]*z)
                    d[j] += z
        yield from fill(i+1, a, [])
    yield from rec(0, [3]*n, [])


def shores(G, b=None):
    for mask in range(1, 1 << (G.n-1)):
        X = frozenset(i+1 for i in range(G.n-1) if mask >> i & 1)
        F = G.bd(X)
        if b is None or len(F) == b:
            yield X, F


def triple_shores(G):
    # Independent of the subset loop. No assumption that cuts are laminar.
    out = {}
    for F in combinations(range(len(G.E)), 3):
        comps = G.components(drop=F)
        if len(comps) == 2:
            X = comps[1]
            if G.bd(X) == frozenset(F):
                out[X] = frozenset(F)
    return out


def spread(G, req, C, triples=None):
    # Build all quotient states, then evaluate the requested state down the tree.
    cuts = triple_shores(G) if triples is None else triples
    u = G.E[req][0]
    ordered = sorted((G.V-S if u in S else S for S in cuts),
                     key=lambda a: (-len(a), sorted(a)))
    crossing = [(i, j) for i, S in enumerate(ordered)
                for j, T in enumerate(ordered[:i]) if S & T and S-T and T-S]
    if crossing:
        # Only vertices of positive crossing degree need residue bits.
        use = deterministic_mis(len(ordered), crossing, C)
        L = [ordered[i] for i in sorted(use)]
        C['crossing graph selections'] += 1
    else:
        L = ordered
    L += [frozenset([u]), G.V]
    L = sorted(set(L), key=lambda a: (len(a), sorted(a)))
    children = {S: [] for S in L}
    for S in L[:-1]:
        parent = next(T for T in L if S < T)
        children[parent].append(S)
    states = {}
    for X in L:
        if len(X) <= 1:
            continue
        blocks = children[X]+([G.V-X] if X != G.V else [])
        pi = {v: j for j, S in enumerate(blocks) for v in S}
        pairs = [(i, (pi[a], pi[b])) for i, (a, b) in enumerate(G.E) if pi[a] != pi[b]]
        H = Graph(len(blocks), [e for _, e in pairs])
        check(H.petersen_class(), 'quotient fails', X, H.E)
        states[X] = {}
        labels = [i for i, _ in pairs]
        for i in (G.bd(X) if X != G.V else [req]):
            K = H.one(labels.index(i))
            check(K is not None, 'prescribed quotient')
            states[X][i] = frozenset(labels[e] for e in K)
            C['quotient states'] += 1
    stack = [(G.V, req)]
    result = set()
    while stack:
        X, i = stack.pop()
        A = states[X][i]
        result.update(A-G.bd(X))
        for Y in children[X]:
            if len(Y) > 1:
                f = G.bd(Y) & A
                check(len(f) == 1, 'incoming edge')
                stack.append((Y, next(iter(f))))
    check(req in result and G.is_matching(result), 'tree lift')
    check(all(len(result & F) == 1 for F in cuts.values()), 'crossing cut', G.E, result)
    C['spread outputs'] += 1
    return result


def certificate(G, F, allowed=None):
    D = {}
    for e in sorted(F):
        a, b = G.E[e]
        W = G.walk(a, b, F, allowed)
        if W is None:
            return None
        A = [G.walk(a, b, F | {f}, allowed) for f in W]
        if None in A:
            return None
        D[e] = W, A
    return D


def verify_certificate(G, F, D):
    check(set(D) == F, 'certificate targets')
    for i in F:
        P, W = D[i]
        check(len(P) == len(W), 'walk positions')
        for avoid, R in [(None, P)]+list(zip(P, W)):
            s, t = G.E[i]
            for j in R:
                check(j not in F and j != avoid and s in G.E[j], 'invalid bypass')
                s = sum(G.E[j])-s
            check(s == t, 'wrong target')


def suppress(G, reduced, F, stats, exhaustive=False, protected=None):
    # Delete F, then replace odd chains by labelled virtual edges.
    A = G.M-F
    V = sorted(G.V-reduced)
    old = {x: j for j, x in enumerate(V)}
    spare = set(A)
    paths, ends = [], []
    for v in V:
        for w, i in G.adj[v]:
            if i not in spare:
                continue
            P = [i]
            spare.remove(i)
            while w in reduced:
                opts = [(b, j) for b, j in G.adj[w] if j in spare]
                check(len(opts) == 1, 'chain fails')
                w, j = opts[0]
                spare.remove(j)
                P.append(j)
            check(len(P) % 2 and v != w, 'parity or loop')
            ends.append((old[v], old[w]))
            paths.append(P)
    fixed = set()
    while spare:
        v = G.E[min(spare)][0]
        w = v
        P = []
        while True:
            w, i = next((b, j) for b, j in G.adj[w] if j in spare)
            P.append(i)
            spare.remove(i)
            if w == v:
                break
        check(len(P) % 2 == 0, 'cycle lift')
        fixed.update(P[::2])
    H = Graph(len(V), ends)
    check(H.petersen_class(), 'not bridgeless', G.E, F, H.E)
    saved = None if protected is None else paths.index([protected])

    def lift(M):
        Z = set(fixed)
        for i, P in enumerate(paths):
            Z.update(P[0 if i in M else 1::2])
        check(G.is_matching(Z) and not Z & F, 'failed lift')
        stats['smoothing lifts'] += 1
        return Z
    if exhaustive:
        for M in H.matchings():
            lift(M)
    stats['suppressions'] += 1
    return H, saved, lift


def footprint(G, X):
    return frozenset(X) | frozenset(v for u in X for v, _ in G.adj[u])


def greedy_reduction(G, stats, req=None):
    # Sequential finite substitute for the implicit parallel selection rule.
    blocked = set() if req is None else set(G.E[req])
    union, lost = set(), set()
    for C, E in G.cycles(min(G.n, 10)):
        if blocked & footprint(G, C):
            continue
        available = G.V-footprint(G, blocked)
        for j in (0, 1):
            F = set(E[j::2])
            D = certificate(G, F, available)
            if D is None:
                continue
            verify_certificate(G, F, D)
            edges = {e for W, A in D.values() for P in [W]+A for e in P}
            support = set(C) | {v for e in edges for v in G.E[e]}
            fp = footprint(G, support)
            check(not fp & blocked, 'footprints')
            blocked.update(fp)
            union.update(C)
            lost.update(F)
            stats['simultaneous choices'] += 1
            break
    if not union:
        M = G.one(req)
        check(M is not None and G.is_matching(M), 'small solver')
        return set(M)
    H, r, lift = suppress(G, union, lost, stats, protected=req)
    M = lift(greedy_reduction(H, stats, r))
    check(req is None or req in M, 'protected edge')
    return M


def signature(G, X, ports):
    inside = [next(v for v in G.E[i] if v in X) for i in ports]
    internal = [i for i, (a, b) in enumerate(G.E) if a in X and b in X]

    def part(drop):
        cl = G.components(X, drop)
        B = frozenset(frozenset(i for i, v in enumerate(inside) if v in U) for U in cl)
        check(frozenset() not in B, 'portless component')
        return B
    W = {}
    for m in range(1 << len(ports)):
        holes = {x for i, x in enumerate(inside) if m >> i & 1}
        if len(holes) == bin(m).count('1'):
            M = next(G.matchings(X-holes), None)
            if M is not None:
                W[m] = M
    sig = (len(ports), frozenset(W), part(set()), frozenset(part({i}) for i in internal))
    return sig, W


def replace(G, X, p, Y, q, C):
    sx, states = signature(G, X, p)
    sy, _ = signature(G, Y, q)
    check(sx == sy and len(Y) < len(X), 'replacement condition')
    out = {x: i for i, x in enumerate(sorted(G.V-X))}
    new = {y: len(out)+i for i, y in enumerate(sorted(Y))}
    ext = [i for i, (x, y) in enumerate(G.E) if x in out and y in out]
    E = [(out[G.E[i][0]], out[G.E[i][1]]) for i in ext]
    for i, j in zip(p, q):
        E.append((out[next(x for x in G.E[i] if x in out)],
                  new[next(y for y in G.E[j] if y in new)]))
    E.extend((new[x], new[y]) for x, y in G.E if x in new and y in new)
    H = Graph(len(out)+len(new), E)
    check(H.petersen_class(), 'signature connectivity', Y, X)
    for M in H.matchings():
        mask = sum(1 << j for j in range(len(p)) if len(ext)+j in M)
        L = set(states[mask]) | {(ext+list(p))[j] for j in M if j < len(ext)+len(p)}
        check(G.is_matching(L), 'signature lift')
        C['replacement lifts'] += 1
    C['replacements'] += 1


def signature_runs(C):
    # Consecutive strips of a circular ladder. Find repeated signatures
    # by comparing all boundary labelings, allowing disconnected shores.
    for k in range(5, 12):
        G = make(prism(k))
        D = {}
        for w in range(2, k-1):
            X = frozenset(range(w)) | frozenset(range(k, k+w))
            p = tuple(sorted(G.bd(X)))
            for q in permutations(p):
                s, _ = signature(G, X, q)
                if s in D and len(D[s][0]) < len(X):
                    Y, r = D[s]
                    replace(G, X, q, Y, r, C)
                    break
                D.setdefault(s, (X, q))
    # Repeat a model on one of two separated portions of a strip.
    G = make(prism(12))
    for i in range(4, 7):
        X = frozenset([v+shift for v in list(range(i))+[7, 8] for shift in (0, 12)])
        Y = X-{i-1, i-1+12, i-2, i-2+12}
        p = tuple(sorted(G.bd(X)))
        q = tuple(sorted(G.bd(Y)))
        if signature(G, X, p)[0] == signature(G, Y, q)[0]:
            replace(G, X, p, Y, q, C)
            C['disconnected models'] += 1
    check(C['replacements'] and C['disconnected models'], 'untested model')
    # The two ladders in the figure have their ports in row-major order.
    def strip(w):
        X = frozenset(v+shift for v in range(w) for shift in (0, 12))
        p = tuple(sorted(G.bd(X), key=lambda i: min(X.intersection(G.E[i]))))
        return X, p
    for w in (2, 4):
        s, _ = signature(G, *strip(w))
        one_block = frozenset([frozenset(range(4))])
        check(s == (4, {0, 3, 5, 10, 12, 15}, one_block, {one_block}), 'ladder', w, s)
        C['figure signatures'] += 1
    replace(G, *strip(4), *strip(2), C)
    for X in (frozenset([0]), frozenset([0, 2]), frozenset([0, 1])):
        s, _ = signature(G, X, sorted(G.bd(X)))
        check(bool(s[-1]) == (X == {0, 1}), 'empty deletion list', X)
        C['deletion lists'] += 1


def tiny_cubic(C):
    for n in (2, 4, 6, 8):
        for j, G in enumerate(cubic_generator(n, n == 8)):
            C['cubic inputs'] += 1
            if not G.petersen_class():
                continue
            C['connected bridgeless'] += 1
            match = list(G.matchings())
            check(match and all(G.is_matching(K) for K in match), 'reference enumeration')
            if n < 8 or j % 71 == 0:
                t = dict(shores(G, 3))
                check(t == triple_shores(G), 'cut enumeration')
                if any(X & Y and X-Y and Y-X for X in t for Y in t):
                    C['graphs with crossing shores'] += 1
                for e in G.M:
                    M = spread(G, e, C, t)
                    check(M in match, 'prescribed lift')
                for X, F in shores(G):
                    if len(F) == 2:
                        check({len(A & F) for A in match} == {0, 2}, 'two cut')
                        C['two cuts'] += 1
                    if len(F) == 3:
                        check(all(any(A & F == {i} for A in match) for i in F), 'three cut')
                        C['three cuts'] += 1
                for V, ringE in G.cycles(n):
                    for j in (0, 1):
                        F = set(ringE[j::2])
                        d = certificate(G, F)
                        ok = G.connected(F) and not G.bridges(F)
                        check((d is not None) == ok, 'certificate', G.E, F)
                        if ok:
                            verify_certificate(G, F, d)
                            suppress(G, set(V), F, C, exhaustive=True)
                        C['alternating deletions'] += 1
            else:
                # On every labelled simple eight-vertex graph test every matching
                # against nontrivial three cuts and every prescribed edge.
                triples = {G.bd(frozenset(S)) for S in combinations(G.V, 3)}
                triples = [T for T in triples if len(T) == 3]
                good = [M for M in match if all(len(M & F) == 1 for F in triples)]
                check(set().union(*good) == G.M, 'spread existence', G.E)
                C['simple 8 remaining'] += 1


def named_runs(C):
    G = make(petersen())
    P = [2, 3, 4, 9, 6, 8, 5, 7]
    A = [G.E.index(edge(a, b)) for a, b in zip(P, P[1:]+P[:1])]
    for j in (0, 1):
        F = set(A[j::2])
        check(G.E.index((0, 1)) in G.bridges(F) and certificate(G, F) is None, 'Petersen deletion')
    for E in (petersen(), flower(5)):
        H = make(E)
        check(H.petersen_class() and not H.hamilton(), 'Hamiltonian control')
        check(all(H.hamilton(v) for v in H.V), 'hypohamiltonian control')
        C['hypohamiltonian deletions'] += H.n
    # Every shortest even cycle has two unsafe sides in this graph.
    H = make([(0, 5), (0, 6), (0, 7), (1, 3), (1, 8), (1, 9), (2, 4),
              (2, 6), (2, 11), (3, 6), (3, 8), (4, 10), (4, 11), (5, 7),
              (5, 10), (7, 9), (8, 10), (9, 11)])
    cycles = list(H.cycles(6))
    check(H.petersen_class() and len(cycles) == 9 and all(len(A) == 6 for _, A in cycles))
    check(all(certificate(H, set(A[j::2])) is None for _, A in cycles for j in (0, 1)))
    nested = petersen()
    for i in range(6):
        nested = expand_triangle(nested, 2)
    inputs = [H.E, petersen(), flower(5), nested, splice(petersen(), petersen(), 0, 2),
              splice(nested, prism(4), 0, 1), prism(8)]
    for E in inputs:
        G = make(E)
        t = triple_shores(G)
        hx = any(X & Y and X-Y and Y-X for X in t for Y in t)
        C['graphs with crossing shores'] += int(hx)
        for i in (0, len(E)//2, len(E)-1):
            spread(G, i, C, t)
            greedy_reduction(G, C, i)
        greedy_reduction(G, C)
    # Two-cut replacement at repeated edges creates crossing 3-cuts.
    E = list(combinations(range(4), 2))
    for j in range(3):
        a, b = E.pop(0)
        m = 4+2*j
        E.extend([(a, m), (b, m+1), (m, m+1), (m, m+1)])
    G = make(E)
    t = triple_shores(G)
    check(any(X & Y and X-Y and Y-X for X in t for Y in t), 'crossing test absent')
    for i in G.M:
        spread(G, i, C, t)
        alt = next(j for _, j in G.adj[G.E[i][0]] if j != i)
        check(i not in spread(G, alt, C, t), 'forbidden edge', i)
        C['forbidden outputs'] += 1
    prev = C['simultaneous choices']
    prev_s = C['suppressions']
    greedy_reduction(make(prism(60)), C, 37)
    check(C['simultaneous choices']-prev > C['suppressions']-prev_s, 'no batch')


def k6(C):
    G = make(list(combinations(range(6), 2)))
    match = list(G.matchings())
    cuts = [G.bd(S) for S in combinations(range(6), 3) if 0 in S]
    active = [sum(1 << i for i, M in enumerate(match) if e not in M) for e in G.M]
    active += [sum(1 << i for i, M in enumerate(match) if len(M & F) == 1) for F in cuts]
    faces = {(1 << len(match))-1}
    for a in active:
        faces |= {f & a for f in faces if f & a}
    check(len(faces) == 5733, 'K6 faces')
    for f in faces:
        A = [M for i, M in enumerate(match) if f >> i & 1]
        U = set().union(*A)
        tight = [F for F in cuts if all(len(M & F) == 1 for M in A)]
        candidates = [M for M in match if M <= U]
        check(A == [M for M in candidates if all(len(M & F) == 1 for F in tight)], 'K6')
        C['support loss faces'] += (len(candidates) > len(A))
        for S, T in combinations([X for X in combinations(range(6), 3)
                                  if 0 in X and G.bd(X) in tight], 2):
            S, T = frozenset(S), frozenset(T)
            V, W = (S & T, S | T) if len(S & T) % 2 else (S-T, T-S)
            check(all(sum(i in G.bd(A0) for A0 in (S, T)) ==
                      sum(i in G.bd(A0) for A0 in (V, W)) for i in U), 'cut span')
            C['K6 uncrossings'] += 1
        C['K6 nonempty faces'] += 1
    check(C['support loss faces'] > 0)


@lru_cache(maxsize=512)
def residue_distribution(q):
    """Integrate the open cells exactly. The algorithm only needs their samples."""
    check(q and all(isinstance(t, Fraction) and 0 <= t <= 1 for t in q))
    zero, one = Fraction(0), Fraction(1)
    # A pair (m,c) represents y = m*x+c.
    lines = {(0, zero), (0, one)}
    for i, t in enumerate(q, 1):
        for k in range(i+1):
            lines.update(((-i, zero+k), (-i, t+k)))
    xs = {zero, one}
    for (m, c), (n, d) in combinations(sorted(lines), 2):
        if m != n:
            x = (d-c)/(m-n)
            if 0 < x < 1 and 0 <= m*x+c <= 1:
                xs.add(x)
    xs = sorted(xs)
    mass = Counter()
    cells = 0
    for left, right in zip(xs, xs[1:]):
        x = (left+right)/2
        ys = sorted({z for m, c in lines for z in [m*x+c] if 0 <= z <= 1})
        for lo, hi in zip(ys, ys[1:]):
            y = (lo+hi)/2
            bits = tuple((y+i*x) % 1 < t for i, t in enumerate(q, 1))
            # On each slab the height varies linearly, so the midpoint is exact.
            mass[bits] += (hi-lo)*(right-left)
            cells += 1
    check(cells and sum(mass.values()) == 1 and min(mass.values()) > 0, 'cell areas')
    for i, qi in enumerate(q):
        check(sum(w for a, w in mass.items() if a[i]) == qi, 'one marginal', q, i)
        for j in range(i):
            check(sum(w for a, w in mass.items() if a[i] and a[j]) == qi*q[j],
                  'two marginals', q, i, j)
    return tuple(sorted(mass.items())), cells


def fix_bits(q, evaluate, target):
    dist, _ = residue_distribution(tuple(q))
    scores = [(evaluate(bits), bits, mass) for bits, mass in dist]
    check(sum(score*w for score, _, w in scores) == target, 'conditional mean', q)
    best, chosen, _ = max(scores)
    check(best >= target, 'conditional expectation decreased')
    return chosen, best


def residue_tests(C):
    values = (Fraction(0), Fraction(1, 4), Fraction(2, 3), Fraction(1))
    cases = list(product(values, repeat=3))
    cases.extend([(Fraction(1, 8),), (Fraction(1, 2),)*4,
                  tuple(Fraction(i, 2*i+1) for i in range(1, 7)),
                  (Fraction(1, 101), Fraction(90, 91), Fraction(1, 103), Fraction(4, 7))])
    for q in cases:
        dist, cells = residue_distribution(q)
        for bits, w in dist:
            check(w > 0 and all(t not in (0, 1) or bit == t for bit, t in zip(bits, q)))
        # A quadratic score of mixed signs, also evaluated under independent bits.
        def value(a):
            return sum((i+2)*x for i, x in enumerate(a))-sum(
                (2*i+j+1)*a[i]*a[j] for i in range(len(a)) for j in range(i))
        bits, score = fix_bits(q, value, value(q))
        check(score == value(bits))
        C['threshold vectors'] += 1
        C['open cells'] += cells
        C['pair marginals'] += len(q)*(len(q)-1)//2


def packing_test(family, C):
    """Run every bit of the proposal rule, using a finite prefix-count oracle."""
    b = max(map(len, family))
    width = max(1, (len(family)-1).bit_length())
    table = {format(i, '0%db' % width): frozenset(A) for i, A in enumerate(family)}
    universe = sorted(set().union(*table.values()))
    used = set()

    def count(prefix, extra=()):
        blocked = used.union(extra)
        return sum(s.startswith(prefix) and A.isdisjoint(blocked) for s, A in table.items())

    def incident(i, prefix, avoid=()):
        return count(prefix, avoid)-count(prefix, tuple(avoid)+(i,))

    def row(i, active, prefix):
        if not active:
            return (Fraction(0),)*len(universe)
        d = incident(i, prefix)
        check(d > 0, 'zero-count prefix', i, prefix)
        return tuple(active*Fraction(d-incident(i, prefix, [v]), d) for v in universe)

    def score(rows):
        return (sum(r[universe.index(i)] for i, r in rows.items()) -
                2*sum(x*y for a, c in combinations(rows.values(), 2) for x, y in zip(a, c)))

    while count(''):
        d0 = max(incident(v, '') for v in universe)
        check(d0 > 0, 'empty footprint')
        while True:
            I = [i for i in universe if 2*incident(i, '') >= d0]
            if not I:
                break
            p = Fraction(1, 4*b*b)
            base = score({i: row(i, p, '') for i in I})
            check(base >= Fraction(len(I), 8*b*b), 'initial score')
            on, current = fix_bits([p]*len(I), lambda bits: score({
                i: row(i, int(bit), '') for i, bit in zip(I, bits)}), base)
            active = [i for i, bit in zip(I, on) if bit]
            check(active, 'no activation')
            pref = {i: '' for i in active}
            for _ in range(width):
                q = [Fraction(incident(i, pref[i]+'1'), incident(i, pref[i])) for i in active]

                def branch(bits):
                    return {i: pref[i]+str(int(bit)) for i, bit in zip(active, bits)}
                choice, current = fix_bits(q, lambda bits: score({
                    i: row(i, 1, s) for i, s in branch(bits).items()}), current)
                pref = branch(choice)
                C['description bit rounds'] += 1
            objects = {i: table[s] for i, s in pref.items()}
            check(all(i in A and A.isdisjoint(used) for i, A in objects.items()))
            keep = [A for i, A in objects.items()
                    if all(i == j or A.isdisjoint(B) for j, B in objects.items())]
            check(len(keep) >= current > 0 and len(keep) <= len(I))
            for A in keep:
                check(A.isdisjoint(used))
                used.update(A)
            check(sum(2*incident(i, '') >= d0 for i in universe) <= len(I)-len(keep))
            C['proposal batches'] += 1
    check(all(used.intersection(A) for A in family), 'nonmaximal packing')
    C['maximal packings'] += 1


def packing_runs(C):
    for family in [[{0}], [{1}, {1}, {1}], [{0}, {1}, {2}, {3}],
                   [{0, 1}, {1, 2}, {2, 3}, {0, 3}, {0, 1}, {4}],
                   [{0, 1, 2}, {0, 1}, {0}, {0, 3}, {1, 3}, {1}, {1}, {2}, {3}]]:
        packing_test(family, C)
    rng = Random(1891)
    for _ in range(15):
        packing_test([set(rng.sample(range(5), rng.randrange(1, 4)))
                      for _ in range(rng.randrange(3, 12))], C)


def deterministic_mis(n, edges, C):
    """Exact evaluation of the good-vertex estimator from Section 3.1."""
    adj = [set() for _ in range(n)]
    for i, j in edges:
        check(i != j)
        adj[i].add(j)
        adj[j].add(i)
    left = set(range(n))
    selected = set()
    while left:
        have = {i: adj[i] & left for i in left}
        isolates = {i for i, A in have.items() if not A}
        selected.update(isolates)
        left -= isolates
        if not left:
            break
        d = {i: len(have[i]) for i in left}
        m = sum(d.values())//2
        order = sorted(left, key=lambda i: (d[i], i))
        p = {i: Fraction(1, 8*d[i]) for i in order}
        higher = {i: {j for j in have[i] if (d[i], i) < (d[j], j)} for i in order}
        prefixes = {}
        for i in order:
            eligible = sorted(j for j in have[i] if d[j] <= d[i])
            if len(eligible)*3 < d[i]:
                continue
            s = Fraction()
            A = []
            for j in eligible:
                A.append(j)
                s += p[j]
                if s >= Fraction(1, 24):
                    break
            check(Fraction(1, 24) <= s <= Fraction(1, 6))
            prefixes[i] = A
        check(2*sum(d[i] for i in prefixes) > m, 'good degrees')

        def estimator(a, survivors=None):
            total = 0
            for i, A in prefixes.items():
                val = (sum(a[j] for j in A) - sum(a[u]*a[v] for u, v in combinations(A, 2))
                       - sum(a[u]*a[v] for u in A for v in higher[u]))
                if survivors is not None:
                    check(val <= bool(survivors.intersection(A)), 'estimator overcounts')
                total += d[i]*val
            return total

        def outcome(bits):
            marks = dict(zip(order, bits))
            kept = {v for v in order if marks[v] and not any(marks[j] for j in higher[v])}
            return estimator(marks, kept), kept

        expectation = estimator(p)
        check(expectation >= Fraction(m, 64), 'MIS expected progress')
        bits, score = fix_bits([p[i] for i in order], lambda a: outcome(a)[0], expectation)
        _, kept = outcome(bits)
        check(kept and all(kept.isdisjoint(adj[v]) for v in kept), 'independence')
        selected.update(kept)
        left -= kept.union(*(adj[v] for v in kept))
        after = sum(len(left & adj[i]) for i in left)//2
        check(2*(m-after) >= score and 128*after <= 127*m, 'MIS progress')
        C['MIS rounds'] += 1
    check(all(not (adj[v] & selected) for v in selected), 'adjacent outputs')
    check(all(v in selected or adj[v] & selected for v in range(n)), 'MIS maximality')
    return selected


def walk_prefix_tests(C):
    """Compare the weighted recurrence with actual encoded tuples for one edge."""
    G = make(list(combinations(range(4), 2)))
    e = G.E.index((0, 1))
    F = {e, G.E.index((2, 3))}
    u, v = G.E[e]
    R = 4
    size = R.bit_length()+2*R
    pad = '0'*size

    def code(path):
        return format(len(path), '03b')+''.join(format(k, '02b') for k, _ in path).ljust(2*R, '0')

    def paths(x, drop, sofar=()):
        if x == v:
            yield sofar
        if len(sofar) < R:
            for k, (y, f) in enumerate(G.adj[x], 1):
                if f not in drop:
                    yield from paths(y, drop, sofar+((k, f),))

    # Independently enumerate complete bit strings including inactive slots.
    strings = []
    for first in paths(u, F):
        if len(set(f for _, f in first)) < len(first):
            C['first walks with repeats'] += 1
        options = [[code(p) for p in paths(u, F | {f})] for _, f in first]
        for slots in product(*options):
            strings.append(code(first)+''.join(slots)+pad*(R-len(first)))
    check(strings and len(set(strings)) == len(strings))
    C['encoded blocks'] = len(strings)

    def weighted_count(prefix):
        # Missing suffix bits allow both choices.
        def accepts(start, s):
            return s.startswith(prefix[start:start+len(s)])

        @lru_cache(None)
        def walk(slot, avoid):
            start = slot*size
            total = 0
            for length in range(R+1):
                if not accepts(start, format(length, '03b')):
                    continue
                if not accepts(start+3+2*length, '00'*(R-length)):
                    continue
                if not slot and not accepts((length+1)*size, pad*(R-length)):
                    continue
                row = {u: 1}
                for step in range(length):
                    nextrow = Counter()
                    for x, mass in row.items():
                        for k, (y, f) in enumerate(G.adj[x], 1):
                            if f in F or f == avoid or not accepts(start+3+2*step, format(k, '02b')):
                                continue
                            nextrow[y] += mass*(1 if slot else walk(step+1, f))
                    row = nextrow
                total += row.get(v, 0)
            return total
        return walk(0, None)

    tests = {''}
    for s in (strings[0], strings[-1], strings[len(strings)//2]):
        for j, bit in enumerate(s):
            tests.add(s[:j+1])
            tests.add(s[:j]+str(1-int(bit)))
    for q in sorted(tests):
        expected = sum(s.startswith(q) for s in strings)
        check(weighted_count(q) == expected, 'walk prefix', q, expected)
        C['positive prefixes' if expected else 'impossible prefixes'] += 1


def mis_tests(C):
    for n in range(6):
        possible = list(combinations(range(n), 2))
        for mask in range(1 << len(possible)):
            edges = [e for j, e in enumerate(possible) if mask >> j & 1]
            S = deterministic_mis(n, edges, C)
            check(S == deterministic_mis(n, list(reversed(edges)), Counter()), 'order dependence')
            C['labelled simple graphs'] += 1
    for edges in (ring(7), [(0, i) for i in range(1, 8)],
                  list(combinations(range(7), 2)), [(i, i+1) for i in range(7)],
                  [(i, j) for i in range(3) for j in range(3, 7)]):
        deterministic_mis(8, edges, C)
        C['additional MIS graphs'] += 1
    check(C['labelled simple graphs'] == 1100)


def crosses(S, T):
    return bool(S & T and S - T and T - S)


def cut_tree(G, root, cuts):
    """Return the inclusion tree, with cuts oriented away from root."""
    family = {G.V, *[frozenset({v}) for v in G.V]}
    family.update(G.V-X if root in X else X for X in cuts)
    order = sorted(family, key=lambda S: (len(S), sorted(S)))
    kids = {X: [] for X in order}
    for X in order[:-1]:
        kids[next(Y for Y in order if X < Y)].append(X)
    return kids


def bonds(G, k):
    if G.n <= 15:
        return {S: B for S, B in shores(G, k)
                if len(G.components(S)) == len(G.components(G.V-S)) == 1}
    found = {}
    for B in combinations(range(len(G.E)), k):
        parts = G.components(drop=B)
        if len(parts) == 2 and G.bd(parts[1]) == frozenset(B):
            found[parts[1]] = frozenset(B)
    return found


def contraction(G, X, kids):
    blocks = kids[X]+([G.V-X] if X != G.V else [])
    pi = {v: j for j, Y in enumerate(blocks) for v in Y}
    labels = [i for i, (u, v) in enumerate(G.E) if pi[u] != pi[v]]
    H = Graph(len(blocks), [(pi[G.E[i][0]], pi[G.E[i][1]]) for i in labels])
    check(H.petersen_class(), 'quotient', G.E, X)
    return H, labels


def lifted_cut_solution(G, req, ban, C, four):
    """Test the two modes separately, using a serial traversal of the cut tree."""
    u = G.E[req][0]
    triples = triple_shores(G)
    order = sorted((G.V-S if u in S else S for S in triples), key=lambda S: (len(S), sorted(S)))
    family = []
    for S in order:
        if all(not crosses(T, S) for T in family):
            family.append(S)
    kids = cut_tree(G, u, family)
    tables = {}
    for X, children in kids.items():
        if not children:
            continue
        H, lab = contraction(G, X, kids)
        ext = G.bd(X)
        bad = set()
        if ban is not None and ban in lab and ban not in ext:
            bad.add(ban)
        for Y in children:
            if Y in tables:
                bad.update(G.bd(Y)-tables[Y].keys())
        local = {}
        if X == G.V:
            if four:
                solutions = [four_core(H, lab.index(req), C)]
            else:
                solutions = [next(M for M in H.matchings()
                                  if not {lab[i] for i in M} & (bad | {req}))]
        elif bad:
            check(len(bad) == 1 and not four)
            C['upward messages'] += 1
            solutions = [next(M for M in H.matchings()
                              if not {lab[i] for i in M} & (bad | {p})) for p in ext]
        else:
            solutions = [four_core(H, lab.index(p), C) if four else H.one(lab.index(p))
                         for p in ext]
        for M in solutions:
            A = frozenset(lab[i] for i in M)
            k = next(iter(A & ext)) if ext else None
            local[k] = (A-ext).union(*(tables[Y][next(iter(G.bd(Y) & A))]
                                      for Y in children if Y in tables))
        if ext:
            check(len(local) >= 3-len(bad))
        tables[X] = local
    result = tables[G.V][None]
    check(G.is_matching(result) and all(len(result & B) == 1 for B in triples.values()))
    if four:
        check(req in result and all(not B <= result for B in bonds(G, 4).values()))
        C['four-bond lifts'] += 1
    else:
        check(not result & {req, ban})
        C['two exclusions'] += 1
    return result


def four_core(G, req, C):
    """Four-port tables. Small matching calls are made by exhaustive search."""
    check(all(min(len(S), G.n-len(S)) == 1 for S in triple_shores(G)))
    cuts = bonds(G, 4)
    if G.n <= 8:
        return next(M for M in G.matchings() if req in M and all(not B <= M for B in cuts.values()))
    u = G.E[req][0]
    proper = [G.V-X if u in X else X for X in cuts if min(len(X), G.n-len(X)) >= 4]
    strong = [X for X in proper if all(not crosses(X, Y) for Y in proper)]
    kids = cut_tree(G, u, strong)
    tables, groups = {}, {}

    def signature(ports, table):
        a, *rest = sorted(ports)
        for b in rest:
            left = frozenset((a, b))
            right = ports-left
            keys = [frozenset()] + [frozenset((x, y)) for x in left for y in right]
            if all(k in table for k in keys):
                return (left, right), {k: table[k] for k in keys}
        raise AssertionError(('missing square', G.E, ports, table))

    for X, children in kids.items():
        if not children:
            continue
        ext = G.bd(X)
        outside = G.V-X
        parts = children+([outside] if outside else [])
        displayed = [Y for Y in proper if Y < X and Y not in strong
                     and not any(Y <= B for B in children)]
        local = {}

        def lift(A):
            return (A-ext).union(*(tables[Y][G.bd(Y) & A] for Y in children if Y in tables))

        if displayed:
            # Reconstruct the cyclic order from the equivalence classes.
            by_key = {}
            for v in G.V:
                key = tuple(v in Y for Y in displayed)
                by_key.setdefault(key, set()).add(v)
            beads = [frozenset(S) for S in by_key.values()]
            start = outside if outside else next(S for S in beads if u in S)
            ring_order = [start]
            check(start in beads and len(beads) >= 4)
            while len(ring_order) < len(beads):
                A = ring_order[-1]
                ring_order.append(next(B for B in beads if B not in ring_order and G.bd(A) & G.bd(B)))
            links = [G.bd(B) & G.bd(ring_order[(j+1) % len(beads)]) for j, B in enumerate(ring_order)]
            check(all(len(J) == 2 for J in links))
            check(all(sum(J <= G.bd(Y) for J in links) == 2 for Y in displayed))
            C['rings'] += 1
            if outside:
                C['open rings'] += 1
            # Exhaust finite ring assignments, allowing at most one double link.
            pats = [frozenset()] + links + [frozenset(p) for p in product(*map(sorted, links))]
            for A in pats:
                more = set()
                for Y in ring_order[bool(outside):]:
                    P = A & G.bd(Y)
                    if Y in tables:
                        if P not in tables[Y]:
                            break
                    else:
                        check(len(Y) == 2)
                        if not P:
                            more.update(i for i, (v, w) in enumerate(G.E) if {v, w} <= Y)
                        elif len(P) != 2 or len(set().union(*(G.E[i] for i in P)) & Y) != 2:
                            break
                else:
                    if outside or req in A | more:
                        local[A & ext] = lift(A | more)
        else:
            # Replace each four-port child by its two-vertex representative.
            def trial(split, force):
                ends, extra = {}, []
                for Y in parts:
                    if len(Y) == 1:
                        for e in G.bd(Y):
                            ends[next(iter(Y)), e] = (Y, 0)
                    else:
                        a, b = split if Y == outside else groups[Y]
                        extra.append(((Y, 0), (Y, 1)))
                        for v in Y:
                            for w, e in G.adj[v]:
                                if w not in Y:
                                    ends[v, e] = (Y, int(e in b))
                lab = [j for j, (v, w) in enumerate(G.E) if (v, j) in ends]
                pairs = [(ends[v, j], ends[w, j]) for j in lab for v, w in [G.E[j]]]+extra
                names = {z: i for i, z in enumerate(dict.fromkeys(z for P in pairs for z in P))}
                H = Graph(len(names), [(names[v], names[w]) for v,w in pairs])
                check(H.petersen_class(), 'split fails', G.E, X, split)
                M = H.one(lab.index(force) if force is not None else len(pairs)-1)
                A = frozenset(lab[i] for i in M if i < len(lab))
                local[A & ext] = lift(A)
            if not outside:
                trial(None, req)
            else:
                for a, b in permutations(sorted(ext), 2):
                    L = frozenset((a, b))
                    trial((L, ext-L), a)
                trial((L, ext-L), None)
                C['split trials'] += 13
        if outside:
            groups[X], tables[X] = signature(ext, local)
            C['four-port tables'] += 1
        else:
            ans = local[frozenset()]
            check(G.is_matching(ans) and req in ans and all(not B <= ans for B in cuts.values()))
            return ans
    raise AssertionError('missing root')


def bond_tests(C):
    for n in (2, 4, 6):
        for G in cubic_generator(n):
            if not G.petersen_class():
                continue
            for a, b in combinations(sorted(G.M), 2):
                lifted_cut_solution(G, a, b, C, False)
            for e in sorted(G.M):
                lifted_cut_solution(G, e, None, C, True)
    W = make(ring(8)+[(i, i+4) for i in range(4)])
    B = bonds(W, 4)
    avoiding = [M for M in W.matchings() if not {8, 10} & M]
    check(len(avoiding) == 2 and all(M in B.values() for M in avoiding))
    check(all(len(M & F) == 1 for M in avoiding for F in triple_shores(W).values()))
    C['sharpness witnesses'] += len(avoiding)
    # A four-edge cut need not be a bond. Every single rim edge forces the others.
    doubled = make(ring(8)+ring(8)[::2])
    singles = frozenset(range(1, 8, 2))
    check(singles == doubled.bd({0, 1, 4, 5}) and singles not in bonds(doubled, 4).values())
    check(all(M == singles for M in doubled.matchings() if M & singles))
    for i in singles:
        check(lifted_cut_solution(doubled, i, None, C, True) == singles)
    # Opposite ports go to the same neighboring square.
    def chain(k):
        return (sum((ring(4, 4*j) for j in range(k)), []) +
                [(4*j+1+2*t, 4*((j+1)%k)+2*t) for j in range(k) for t in (0, 1)])
    def insert_square(E, a, b):
        n = max(max(e) for e in E)+1
        B = [a, b, n, n+1]
        ends = [x+y-v for v in (a, b) for x, y in E if v in (x,y) and {x,y} != {a, b}]
        return ([e for e in E if not {a, b} & set(e)]
                + list(zip(B, B[1:]+B[:1])) + list(zip(B, ends)))

    P = insert_square(petersen(), 0, 1)
    for E in (W.E, P, insert_square(P, 0, 1), prism(5), ring(12)+[(i, i+6) for i in range(6)], chain(4), petersen(),
              expand_triangle(prism(5), 0), splice(prism(5), petersen(), 0, 1)):
        G = make(E)
        for a in (0, len(E)//2, len(E)-1):
            lifted_cut_solution(G, a, None, C, True)
            lifted_cut_solution(G, a, (a+1) % len(E), C, False)


def main():
    suites = (
        (residue_tests, ('threshold vectors', 'open cells', 'pair marginals')),
        (packing_runs, ('maximal packings', 'proposal batches', 'description bit rounds')),
        (walk_prefix_tests, ('encoded blocks', 'positive prefixes', 'impossible prefixes',
                             'first walks with repeats')),
        (mis_tests, ('labelled simple graphs', 'additional MIS graphs', 'MIS rounds')),
        (signature_runs, ('replacements', 'replacement lifts', 'disconnected models',
                          'figure signatures', 'deletion lists')),
        (tiny_cubic, ('cubic inputs', 'connected bridgeless', 'spread outputs', 'two cuts',
                      'three cuts', 'alternating deletions', 'smoothing lifts', 'simple 8 remaining')),
        (named_runs, ('hypohamiltonian deletions', 'simultaneous choices', 'suppressions',
                      'forbidden outputs', 'crossing graph selections', 'MIS rounds')),
        (bond_tests, ('two exclusions', 'four-bond lifts', 'sharpness witnesses',
                      'upward messages', 'four-port tables', 'rings', 'open rings', 'split trials')),
        (k6, ('K6 nonempty faces', 'K6 uncrossings', 'support loss faces')),
    )
    for suite, required in suites:
        counts = Counter()
        suite(counts)
        check(counts and all(counts[name] > 0 for name in required),
              'empty or incomplete suite', suite.__name__, counts)
        print('PASS', suite.__name__, '|', ', '.join(
            '%s=%d' % (name, counts[name]) for name in sorted(counts)), flush=True)
    print('PASS all %d suites' % len(suites))


if __name__ == "__main__":
    main()
