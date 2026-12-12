"""Symbolic one-round checks for all block lengths, plus exact history tests.

Each induction implication is checked over reals by branching all the credit
priority disjunctions and eliminating linear variables as in exact.py.
No discretization of the allocation split is used in these implications.
"""
from fractions import Fraction as F
import json
from exact import Lin, atom, sat, feasible, require


def variable(index):
    return Lin(int(i == 1+index) for i in range(10))


zero = Lin([0]*10)
A,B,Q,t,w,v,u,h,a = [variable(i) for i in range(9)]


class Check:
    def __init__(self):
        self.mandatory, self.disjunctions = set(), []
        self.goals = 0

    def add(self, *forms):
        # At least one linear form must be nonpositive.
        clause = list(dict.fromkeys(map(atom,forms)))
        if len(clause) == 1:
            self.mandatory.add(clause[0])
        else:
            self.disjunctions.append(clause)

    def equal(self, form):
        self.add(form)
        self.add(-form)

    def possible(self, extra):
        return sat(frozenset(self.mandatory | set(extra)),self.disjunctions)

    def prove(self, label, *forms):
        # Negate the entire disjunction, not one disjunct at a time.
        bad = [atom(-f,True) for f in forms]
        require(not self.possible(bad), label)
        self.goals += 1

    def prove_equal(self, label, form):
        self.prove(label,form)
        self.prove(label,-form)

    def finish(self):
        require(self.possible([]),"vacuous induction premises")
        feasible.cache_clear()
        return self.goals


def round_step(c,d,x=(A,B,Q),check=None):
    """Instantiate saturated capacity, caps, nonnegativity and CF1--5."""
    require(sum(d) >= 3,"not fully demanded")
    if check is None:
        check = Check()
    check.equal(sum(x)-3)
    change = [1-i for i in x]
    check.add(sum(change))
    for i,y in enumerate(x):
        check.add(-y)
        check.add(y-d[i])
        check.add(-change[i],1-y-change[i])
        check.add(change[i],change[i]-(1-y))
        other = sum(x[j] for j in range(3) if i!=j)-2
        check.add(other,other-change[i])
        check.add(d[i]-y,1-y,1+c[i]-y)
        for j,z in enumerate(x):
            check.add(z,z-1-c[j],d[i]-y,1+c[i]-y)
    return check, tuple(r+s for r,s in zip(c,change))


def symbolic():
    counts = {}
    test,out = round_step((zero,-t,t),(1,3,0))
    test.add(-t)
    for actual,target in zip(out,(zero,-t-1,t+1)):
        test.prove_equal("truth, donate",actual-target)
    counts["truth_start"] = test.finish()

    test,out = round_step((zero,-t,t),(2,0,2))
    test.add(1-t)
    for actual,target in zip(out,(zero,1-t,t-1)):
        test.prove_equal("truth, repay",actual-target)
    counts["truth_repay"] = test.finish()

    test,out = round_step((t,-t-t,t),(0,3,0))
    test.add(-t)
    for actual,target in zip(out,(t+1,-t-t-2,t+1)):
        test.prove_equal("lie, donate",actual-target)
    counts["lie_start"] = test.finish()

    # Two separate credit certificates; only the physical allocation is shared.
    test,left = round_step((t,w,v),(2,0,2))
    test,right = round_step((u,h,a),(2,0,2),x=(Q,B,A),check=test)
    test.prove_equal("paired balances",left[0]+right[0]-(t+u-1))
    test.prove_equal("debt left",left[1]-w-1)
    test.prove_equal("debt right",right[1]-h-1)
    counts["common_split"] = test.finish()

    test,out = round_step((t,w,v),(0,1,2))
    test.prove_equal("idle A",out[0]-t-1)
    test.prove_equal("idle B",out[1]-w)
    counts["idle"] = test.finish()

    test,out = round_step((t,zero,v),(3,2,0))
    test.add(2-t)
    test.prove_equal("truth final A",out[0]-t+1)
    test.prove_equal("truth final B",out[1])
    counts["truth_final"] = test.finish()

    test,out = round_step((t,w,v),(3,2,0))
    test.add(w+1)
    test.prove("debt", out[1]-w-1)
    test.prove("terminal recurrence",out[0],out[0]-t+2)
    # If A starts below max(0,u), its next credit is below max(0,u-2).
    test.add(t,t-u)
    test.prove("inductive envelope",out[0],out[0]-u+2)
    counts["lie_final"] = test.finish()

    test = Check()
    test.add(-a)
    test.equal(t+u-a)
    test.prove("choose one history",t+t-a,u+u-a)
    counts["common_end"] = test.finish()

    test = Check()
    test.add(-a)
    test.add(a+a+a-h-h)
    test.add(u+u-a)
    test.add(t,t-u-h+a+a)  # final A balance <= max(0,u+h-2a)
    T = a+a+a+h
    honest, lie = T-(h-a), T-t
    test.prove_equal("honest value",honest-(a+a+a+a))
    test.prove("twice additive gain",a+honest+honest-lie-lie)
    test.prove("multiplicative",sum([honest]*9)-sum([lie]*8))
    counts["gain"] = test.finish()

    # T=9k+r, a=2k+floor(2r/9), h=3k+r-3 floor(2r/9).
    # The coefficient of k in 2h-3a is zero.
    for r in range(9):
        b = 2*r//9
        require(0 <= 2*(r-3*b)-3*b < 9,"floor residue")
        require(r < 5 or b > 0,"positive threshold")
    return counts


def actual(T,split):
    """Evaluate every literal constraint on two fixed pairs of histories."""
    n = 2*T//9
    h = T-3*n
    require(2*h >= 3*n and n > 0,"length")
    gain, shared = [], {}
    for p in (0,2):
        def names(v):
            return v if p == 0 else v[::-1]
        truth = [(1,3,0)]*n + [(2,0,2)]*n + [(0,1,2)]*h + [(3,2,0)]*n
        totals = []
        for honest in (True,False):
            r = list(truth)
            if not honest:
                r[:n] = [(0,3,0)]*n
            c, value, key = [0,0,0], 0, ()
            for j,d in enumerate(r):
                if j < n:
                    x = (1,2,0) if honest else (0,3,0)
                elif j < 2*n:
                    y = 1 if honest else (split if p == 0 else 3-split)
                    x = (y,0,3-y)
                elif j < 2*n+h:
                    x = (0,1,2)
                else:
                    y = 2 if honest else min(3,1+c[0])
                    x = (y,3-y,0)
                key += (names(d),)
                require(shared.setdefault(key,names(x)) == names(x),"online")
                value += min(x[0],truth[j][0])
                u = [min(e,f) for e,f in zip(d,x)]
                require(min(x)>=0 and sum(x)<=3 and sum(u)==3,"PE")
                delta = [1-e for e in x]
                require(sum(delta)<=0,"CF3")
                for i in range(3):
                    require(min(0,1-u[i])<=delta[i]<=max(0,1-u[i]),"CF1")
                    ex = sum(u[k] for k in range(3) if i!=k)-2
                    require(ex<=0 or delta[i]>=ex,"CF2")
                    require(x[i]>=min(d[i],1+min(0,c[i])),"CF4")
                    if x[i]>max(0,1+c[i]):
                        require(all(x[k]>=min(d[k],1+c[k]) for k in range(3)),"CF5")
                c = [e+f for e,f in zip(c,delta)]
            require(value==T-c[0],"true utility")
            totals.append(value)
        require(totals[0]==4*n,"truth")
        gain.append(totals[1]-totals[0])
    require(2*max(gain)>=n,"additive comparison")
    if split == F(3,2):
        require(2*min(gain)==2*max(gain)==n,"balanced split")
    return [str(x) for x in gain]


if __name__ == "__main__":
    checks = symbolic()
    examples = {}
    for T in range(5,61):
        for t in (F(1),F(7,6),F(3,2),F(19,11),F(2)):
            values = actual(T,t)
            if T in (5,9,18,49) and t == F(3,2):
                examples[T] = values
    print(json.dumps({"symbolic": checks, "residue_classes":9,
                      "history_quartets":56*5,"balanced":examples},
                     indent=2,sort_keys=True))
