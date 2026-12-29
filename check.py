"""Independent finite regression. Uses no packages outside the standard library."""
from itertools import permutations, product

def subsets(P):
    result = [frozenset()]
    for x in P:
        result += [p | {x} for p in result]
    return result

def solve(X, F, W, A, B):
    P = frozenset(x for x in X if all(
        x in U or x not in F(U | {x}) for U in (A, B)))
    trace = []
    while True:
        E = F(P)
        lost = E - W((X - P) | E)
        if not lost:
            return E, trace
        trace.append(lost)
        P = P - lost

def small():
    # Two firms, two workers, unemployment represented by 2 in strict rankings.
    I = range(2)
    X = frozenset(product(I, repeat=2))
    menus = subsets(frozenset(I))
    rules = []
    for values in product(*(subsets(P) for P in menus)):
        c = dict(zip(menus, values))
        if all(c[R] & P <= c[P] and (not c[R] <= P or c[P] == c[R])
               for R in menus for P in menus if P <= R):
            rules.append(c)
    profiles = pairs = 0
    for C in product(rules, repeat=2):
        def roster(i, P):
            return frozenset(w for j,w in P if j == i)
        def F(P):
            return frozenset((i,w) for i in I for w in C[i][roster(i, P)])
        def above(A, B):
            return all(C[i][roster(i, A) | roster(i, B)] == roster(i, A) for i in I)
        for pref in product(list(permutations(range(3))), repeat=2):
            profiles += 1
            def W(P):
                best = [next(i for i in pref[w] if i == 2 or (i,w) in P) for w in I]
                return frozenset((i,w) for w,i in enumerate(best) if i != 2)
            def original(Y):
                if len(dict((w,i) for i,w in Y)) != len(Y) or F(Y) != Y:
                    return False
                for i,w in Y:
                    if pref[w].index(i) > pref[w].index(2):
                        return False
                    for j in I:
                        if (pref[w].index(j) < pref[w].index(i)
                            and w in C[j][roster(j,Y) | {w}]):
                            return False
                return True
            Q = [Y for Y in subsets(X) if original(Y)]
            for A,B in product(Q, repeat=2):
                Z,_ = solve(X,F,W,A,B)
                lower = [Y for Y in Q if above(A,Y) and above(B,Y)]
                assert Z in lower and all(above(Z,Y) for Y in lower)
                pairs += 1
    print("two-by-two: firm rules",len(rules),"profiles",profiles,"ordered pairs",pairs)

def path(k):
    # Nodes 0..k from root to leaf. Private jobs use workers k+1..2k+1.
    a = {i:(i-1,i) for i in range(1,k+1)}
    b = {i:(i,i) for i in a}
    d = {i:(i,i+k+1) for i in range(k+1)}
    X = frozenset(a.values()) | frozenset(b.values()) | frozenset(d.values())
    A = frozenset(a.values()) | {d[k]}
    B = frozenset(d[i] for i in range(k))
    def F(P):
        return frozenset(next(e for e in (d[i],a.get(i+1),b.get(i)) if e in P)
                         for i in range(k+1) if any(e in P for e in (d[i],a.get(i+1),b.get(i))))
    def W(P):
        return P - {a[i] for i in a if b[i] in P}
    Z,t = solve(X,F,W,A,B)
    assert len(X) == 3*k+1 and t == [{a[i]} for i in range(k,0,-1)]
    assert Z == frozenset(b[i] for i in range(1,k))

if __name__ == "__main__":
    small()
    for k in range(1,65):
        path(k)
    print("path lengths 1..64: exact rejection order and terminal outcome passed")
