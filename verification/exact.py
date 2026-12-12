"""Independent, exact feasibility check over all real allocations on the four inputs.

Use the saturated-round parameterization proved in Model.lean: allocations
are capped, sum to supply, and the next credit is the current credit plus
endowment minus allocation. Equal physical report prefixes share variables;
nothing requires equality up to relabeling. CNF branches are checked by
integer Fourier--Motzkin elimination, including open half-spaces.
"""
from fractions import Fraction
from functools import lru_cache
from math import gcd
import json


def require(cond, label):
    if not cond:
        raise RuntimeError(label)


class Lin(tuple):
    """Linear form c + a_1 x_1 + ... + a_n x_n, stored as (c, a_1, ..., a_n)."""
    def __add__(self, other):
        if isinstance(other, int):
            return Lin((self[0] + other, *self[1:]))
        require(len(self) == len(other), "incompatible widths")
        return Lin(a+b for a, b in zip(self, other))

    __radd__ = __add__

    def __neg__(self):
        return Lin(-a for a in self)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return (-self) + other



# Each pair (linear form, strict) means form < 0 if strict, form <= 0 otherwise.
def atom(row, strict=False):
    g = gcd(*row) or 1
    return (Lin(x // g for x in row), strict)


def opposite(a):
    row, strict = a
    return (-row, not strict)


@lru_cache(None)
def feasible(atoms):
    """Eliminate one variable with every lower/upper pair. No numeric LP."""
    rows = set()
    for row, strict in atoms:
        if not any(row[1:]):
            if row[0] > 0 or (strict and not row[0]):
                return False
        else:
            rows.add((row, strict))
    if not rows:
        return True
    columns = {i for row, _ in rows for i, a in enumerate(row) if i and a}
    k = min(columns, key=lambda i: (sum(r[i] > 0 for r, _ in rows) *
                                    sum(r[i] < 0 for r, _ in rows), i))
    simpler = {a for a in rows if not a[0][k]}
    for p, sp in rows:
        if p[k] <= 0:
            continue
        for q, sq in rows:
            if q[k] >= 0:
                continue
            # The positive combination (-q[k]) p + p[k] q kills x_k.
            simpler.add(atom(Lin(p[k]*b - q[k]*a for a,b in zip(p,q)), sp or sq))
    return feasible(frozenset(simpler))


def sat(fixed, clauses):
    """Exact disjunction branching. A clause may be dropped if entailed."""
    if not feasible(fixed):
        return False
    alive = []
    for clause in clauses:
        if any(not feasible(fixed | {opposite(a)}) for a in clause):
            continue
        options = [a for a in clause if feasible(fixed | {a})]
        if not options:
            return False
        if len(options) == 1:
            return sat(fixed | set(options), clauses)
        alive.append(options)
    if not alive:
        return True
    j = min(range(len(alive)), key=lambda i: len(alive[i]))
    return any(sat(fixed | {a}, alive[:j] + alive[j+1:]) for a in alive[j])


def bids(p, truth):
    a = int(truth)
    rows = ((a,3,0), (2,0,2), (0,1,2), (0,1,2), (3,2,0))
    return rows if p == 0 else tuple(row[::-1] for row in rows)


def profiles():
    """Keys are actual names and true-report indicators."""
    return {(p,b): bids(p,b) for p in (0,2) for b in (False,True)}


def symbolic():
    data = profiles()
    for p in (0,2):
        diffs = [(t,i) for t,(d,r) in enumerate(zip(data[p,True],data[p,False]))
                 for i in range(3) if d[i] != r[i]]
        require(diffs == [(0,p)], "deviator or time mismatch")
        require(all(r <= d for ds,rs in zip(data[p,True],data[p,False])
                    for d,r in zip(ds,rs)), "payoff identification requires under-report")
    require(data[0,False][:2] == data[2,False][:2], "not a common prefix")
    # The only over-demanded rows have exactly two positive entries.
    prefixes = list(dict.fromkeys(trace[:t+1] for trace in data.values()
                                  for t,row in enumerate(trace) if sum(row) > 3))
    width = len(prefixes)
    zero = Lin([0] * (width + 1))
    variables = {pre: Lin(int(i == j+1) for i in range(width+1))
                 for j,pre in enumerate(prefixes)}
    fixed, clauses = set(), []
    def require_one(*le):
        options = list(dict.fromkeys(atom(r) for r in le))
        if len(options) == 1:
            fixed.add(options[0])
        else:
            clauses.append(options)
    y, utility = {}, {}
    for key, trace in data.items():
        p, _ = key
        c = [zero] * 3
        y[key] = []
        for t, d in enumerate(trace):
            require(sum(d) >= 3, "not saturated")
            if sum(d) == 3:
                x = [zero+a for a in d]
            else:
                i,j = (i for i,k in enumerate(d) if k > 0)
                x = [zero] * 3
                x[i] = variables[trace[:t+1]]
                x[j] = 3 - x[i]
            y[key].append(x)
            delta = [1-a for a in x]
            require(sum(x) == zero+3, "mass")
            require_one(sum(delta))                                      # CF3
            for i,a in enumerate(x):
                require_one(-a)
                require_one(a - d[i])
                require_one(-delta[i], 1-a-delta[i])                      # CF1 lower
                require_one(delta[i], delta[i]-(1-a))                     # CF1 upper
                excess = sum(x[j] for j in range(3) if j != i) - 2
                require_one(excess, excess - delta[i])                    # CF2
                require_one(d[i]-a, 1-a, 1+c[i]-a)                       # CF4
                for j,u in enumerate(x):
                    require_one(u, u-1-c[j], d[i]-a, 1+c[i]-a)           # CF5
            c = [a+b for a,b in zip(c,delta)]
        # Every assignment has allocation <= reported <= true demand.
        utility[key] = sum(row[p] for row in y[key])
    num = 0
    def prove_le(label, form):
        nonlocal num
        require(not sat(frozenset(fixed | {atom(-form, True)}), clauses), label)
        num += 1
    for p in (0,2):
        x = y[p,False][1][p]
        prove_le("truth <= 4", utility[p,True] - 4)
        prove_le("truth >= 4", 4 - utility[p,True])
        prove_le("misreport >= 3+x", 3 + x - utility[p,False])
        prove_le("misreport <= 3+x", utility[p,False] - 3 - x)
        prove_le("split >= 1", 1-x)
        prove_le("split <= 2", x-2)
    gains = [utility[p,False] - utility[p,True] for p in (0,2)]
    prove_le("sum gains >= 1", 1 - sum(gains))
    prove_le("sum gains <= 1", sum(gains) - 1)
    # Also refute the strict conjunction directly, without summing the gains.
    bad = {atom(g+g-1, True) for g in gains}
    require(not sat(frozenset(fixed | bad), clauses), "both gains less than half")
    require(sat(frozenset(fixed), clauses), "inconsistent background")
    return {"variables":width, "universal_inequalities":num,
            "both_below_half":"UNSAT", "background":"SAT"}


def concrete(split):
    """Check every original axiom anew on four compatible sample histories."""
    old, gains = {}, []
    for p in (0,2):
        value = {}
        for truthful in (True,False):
            trace = bids(p,truthful)
            first = (1,2,0) if truthful else (0,3,0)
            x = 1 if truthful else (split if p == 0 else 3 - split)
            last = (2,1,0) if truthful else (3,0,0)
            rows = (first,(x,0,3-x),(0,1,2),(0,1,2),last)
            if p == 2:
                rows = tuple(r[::-1] for r in rows)
            value[truthful] = sum(min(d[p],a[p]) for d,a in zip(bids(p,True), rows))
            c = [0]*3
            for t, (d,a) in enumerate(zip(trace,rows)):
                require(old.setdefault(trace[:t+1],a) == a, "online")
                require(min(a) >= 0 and sum(a) <= 3, "physical capacity")
                u = [min(b,k) for b,k in zip(a,d)]
                require(all(b>=k for b,k in zip(a,d)) or sum(u) == 3, "Pareto")
                dc = [1-b for b in a]
                require(sum(dc) <= 0, "CF3")
                for i in range(3):
                    require(min(0,1-u[i]) <= dc[i] <= max(0,1-u[i]), "CF1")
                    others = sum(u[j] for j in range(3) if i != j)
                    require(others <= 2 or dc[i] >= others-2, "CF2")
                    require(a[i] >= min(d[i], 1+min(0,c[i])), "CF4")
                    if a[i] > max(0,1+c[i]):
                        require(all(a[j] >= d[j] or a[j] >= 1+c[j] for j in range(3)), "CF5")
                c = [h+k for h,k in zip(c,dc)]
        gains.append(value[False] - value[True])
    require(gains == [split-1, 2-split], "gain")
    return list(map(str,gains))


def main():
    vals = [Fraction(1),Fraction(7,6),Fraction(3,2),Fraction(19,11),Fraction(2)]
    print(json.dumps({"linear_real_arithmetic":symbolic(),
                      "literal_witnesses":{str(x):concrete(x) for x in vals}},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
