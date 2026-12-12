# Adversarial checks and statement correspondence

The reference is [Zahedi and Freeman, DOI 10.24963/ijcai.2026/51](https://www.ijcai.org/proceedings/2026/0051.pdf#page=2). Paper page numbers below are printed proceedings pages. Lean lines refer to this release.

## Can the hypotheses be weaker than the actual question?

| Item | Condition and check |
|---|---|
| Allocation rule, p. 447 | [Model.lean:19–27](lean/Model.lean#L19) allows every real-valued rule on integer report arrays. At time t, equality of all reports up to and including t forces equality of allocations. There is no restriction on how identities are used. |
| Feasibility, pp. 447–448 | [Model.lean:42–45](lean/Model.lean#L42) permits unused supply. Allocations are nonnegative: they are units of a physical resource, explicitly interpreted in the source as expected unit counts. Negative credits are allowed. Negative allocations would define a different problem. |
| True and reported utility | [Model.lean:32–35](lean/Model.lean#L32) takes the minimum of true demand and allocation, without treating the lie as the true type. [Model.lean:45–52](lean/Model.lean#L45) uses the reported demand in the axioms. This is the fractional allocation model in the paper, not an expected nonlinear utility evaluated after rounding. |
| PE, Definition 1, p. 448 | The premise is a strict shortfall of any agent. The conclusion is equality of **reported utility** with supply. Neither full allocation nor a cap on allocations is postulated. |
| SP, Definition 3, p. 448 | [Model.lean:29–40](lean/Model.lean#L29) compares every pair of histories agreeing away from one agent, holding true demands fixed for utility. The other agents may be taken truthful. The horizon-five contradiction suffices; the block result separately contradicts the final-horizon requirement at every horizon at least five. Definition 4, the one-round notion, is not refuted. |
| CF, Definition 5, p. 448 | [Model.lean:46–56](lean/Model.lean#L46) implements both CF1 bounds, CF2 excluding the focal agent, CF3 as a weak inequality, the inner minimum in CF4, and the strict trigger with maximum at zero in CF5. The external universal quantifier on the trigger agent is equivalent to an existential trigger followed by a common conclusion. Credit witnesses can depend on the entire history; no online equality of credit choices is used. |
| Positive endowments | Although the auxiliary lemmas accept arbitrary real vectors, the final theorem instantiates all three with exactly one [Five.lean:19](lean/Five.lean#L19). The restriction of any longer online mechanism is well-defined by continuing histories arbitrarily. The last update is included via a balance array of length T+1. |

## Can a name-biased mechanism, a tie, or a different credit certificate evade the comparison?

1. [Model.lean:59–101](lean/Model.lean#L59) proves saturation and credit updates from the literal axioms whenever demand **equals or exceeds** supply. If an agent receives less than its endowment, CF2 gives the lower bound on its credit change; otherwise CF1 does. Their sum is zero, so CF3 leaves no slack. This rederives the source's Lemma 1 rather than importing a sharing-incentive theorem.
2. [Five.lean:11–33](lean/Five.lean#L11) encodes all four histories in physical names. Both unilateral tests and the common prefix are checked. Only the first report of the specified agent changes; all later reports are fixed. The second history does not depend on an allocation returned on the first. [Five.lean:36–88](lean/Five.lean#L36) projects the required inequalities and derives the five-stage facts from the full model.
3. [Forcing.lean:9–95](lean/Forcing.lean#L9) covers each sign and boundary including a split of 1 or 2. On truth, giving the focal agent strictly more than 1 in round 2 would force the opposite agent to receive at least 2. In round 5, giving the middle agent strictly more than 1 would force the focal agent to receive at least 3. On the under-report, the corresponding trigger is **strictly positive** allocation to the middle agent, not nonnegative allocation. Equality never triggers CF5.
4. [Impossibility.lean:15–47](lean/Impossibility.lean#L15) evaluates both utilities at the true demand vector. In particular, reporting 0 instead of 1 earns 0 in round 1. [Lines 49–77](lean/Impossibility.lean#L49) sum the gains against one arbitrary mechanism. Only one common allocation row is compared, in the same name order, with no relabeling of the output. The mechanism may pick any split allowed by the axioms.
5. Timing: the witness is a disjunction of two fixed tests. The theorem asserts that for each rule at least one fixed test has gain at least one half, not that the same agent works for every rule. No mechanism needs to reveal future decisions to a deviator.

## Can hidden dependence on the horizon or on the credit policy invalidate the extension?

1. [Block.lean:16–63](lean/Block.lean#L16) fixes each complete demand and report history before any allocation is observed. The rules may know the horizon. Prefix equality is used only to identify allocations, never two credit certificates. The two deviating inputs agree in **physical names**, entry by entry, up to time $2k$. The truthful and manipulated payoffs are evaluated on the same true demand.
2. [Block.lean:65–128](lean/Block.lean#L65) derives all four stage families from the original admissibility predicate. Each report is at most the corresponding true demand. Saturation then implies that every allocated unit counts as true utility. Summing the credit updates gives exactly T minus terminal credit, with no reset. The extension by zero outside the finite arrays is never used as an actual round or terminal credit.
3. [Dynamics.lean:8–97](lean/Dynamics.lean#L8) proves the truthful balances. At step $j<k$ of block II, the other outer agent still has at least one credit. At step $j<k$ of block IV the focal agent has $H-j\ge 2$, since the block lengths are integers and $2H\ge3k$. Thus the strict CF5 triggers used to force allocations are valid even in the last round.
4. [Dynamics.lean:101–157](lean/Dynamics.lean#L101) allows either sign of the focal credit on the deviating history. A strictly positive middle allocation triggers CF5 because the middle balance after $j<k$ final rounds is at most $-k+j$. Zero goes into the separate full-allocation case. The resulting maximum with zero in the recurrence cannot be discarded before the final length bound is applied.
5. [Horizon.lean:9–66](lean/Horizon.lean#L9) proves that the two focal balances at the common split sum to $k$ and selects a fixed test with balance at most $k/2$. The terminal upper bound $H-3k/2$ is nonnegative. Truth pays exactly $4k$, the deviation at least $9k/2$. Both bounds apply to the same test.
6. [Horizon.lean:68–96](lean/Horizon.lean#L68) puts $k=\lfloor2T/9\rfloor$ and $H=T-3k$. In particular $9k\le 2T$, so subtraction is exact over the naturals and $2H\ge3k$. The positivity needed to refute strategyproofness holds for $T\ge5$. No optimality is asserted at $T<5$.

## Independent arithmetic

[exact.py](verification/exact.py) uses the full-demand identity, but does not use the five-round forcing derivation or any Lean output. It shares a variable only for an identical report prefix. For the four histories there are nine free real allocations before imposing the credit inequalities: each truthful history has three over-demanded rows, each deviating history has two, and the second-round row on the deviating histories is shared. In every such row exactly two agents have positive demands. A single variable and its complement to three express all possible allocations there.

The script uses integer coefficients for strict and weak affine inequalities. Each credit implication is expressed as the disjunction of a negated trigger and the required conclusion. In particular CF5 for trigger j and recipient i takes the form

```text
a_j <= 0   OR   a_j <= 1 + c_j   OR   a_i >= r_i   OR   a_i >= 1 + c_i .
```

[Lines 42–96](verification/exact.py#L42) eliminate a variable by combining every lower bound with every upper bound, carrying strictness if either bound is strict. A one-sided variable can be discarded because the domain is the reals. Only entailed clauses or infeasible choices are pruned. [Lines 110–185](verification/exact.py#L110) check fourteen universal bounds, feasibility of the background, and simultaneous strict gains below one half. [Lines 188–221](verification/exact.py#L188) separately check five rational splits by evaluating the original PE and CF conditions, online agreement and true payoffs. The feasible samples establish consistency of the four traces, not global mechanism existence.

[horizon.py](verification/horizon.py#L56) uses the same real-arithmetic elimination engine on the individual block transitions. It verifies 40 inequalities, branching on the strict credit-priority condition, and separately covers all nine possible residues of the horizon modulo nine. The final test checks 280 four-history examples, with five rational share choices for each integer horizon from 5 through 60. Those examples test the implementation, not the universal claim.

## Reproducibility check

A separate review checked the source definitions, fixed continuations, balance recurrence, floor rounding, simultaneous payoff bounds and arithmetic tests, and rebuilt the seven Lean modules in a fresh directory with a shared, pinned Mathlib dependency. The resulting [transcript](verification/replay.txt) matched byte for byte (SHA-256 `b7358c631463150036a161231e62091e51c13137df947df8753a6940df5f2488`). This is a reproducibility and proof check, not a report of external peer review.
