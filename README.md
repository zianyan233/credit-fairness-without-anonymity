# Credit fairness without anonymity: a linear lower bound on manipulation gains

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25132526.svg)](https://doi.org/10.5281/zenodo.25132526)

**Yuanhongde Wang** · [Preprint (PDF)](paper/credit.pdf) · [Source](paper/credit.tex) · [Lean conclusion](lean/Horizon.lean)

Can identity-dependent rules evade the incompatibility of credit fairness, Pareto efficiency and strategyproofness? **No.** This answers the question immediately before Theorem 2 in [Zahedi and Freeman, IJCAI 2026, §4.2, p. 449](https://www.ijcai.org/proceedings/2026/0051.pdf#page=4). It concerns cumulative utility, not one-round incentives.

For any horizon $T\ge 5$, a credit-fair, Pareto-efficient online rule can be manipulated for a gain of at least $\lfloor 2T/9\rfloor/2$ utility units. The same under-report earns at least **9/8 of the truthful utility**. Three agents with endowment one each and demands in $\{0,1,2,3\}$ suffice, regardless of the horizon.

## Why the five-round example works

The first test is the authors’ five-round example. The second puts the other outer agent in the deviator role. In both cases the deviator reports zero instead of one in round 1. In the original agent names the two *deviating* histories begin identically:

| Round | Reports, in order 0, 1, 2 |
|---|---|
| 1 | (0, 3, 0) |
| 2 | (2, 0, 2) |

Thus one online rule makes a single second-round split, even if it favors particular names. Let its outer shares be $x_0,x_2$, with $x_0+x_2=3$. The credit axioms and efficiency force truthful utility 4 and deviating utility $3+x_p$ for each designated agent $p$ on the respective fixed history. The two gains sum to exactly one. One is at least $1/2$.

The continuation is not chosen in response to observed allocations. Both complete pairs are fixed. This requires neither output symmetry nor a particular credit policy. Allocations may be fractional.

## Why the gain grows with the horizon

Simply repeating a five-round test would leave old credit balances in place. Instead set $k=\lfloor 2T/9\rfloor$ and $H=T-3k$, and use these four blocks. Rows here are in the order (deviator, middle agent, other agent).

| Length | True demands | Report after deviation |
|---:|---|---|
| $k$ | (1, 3, 0) | (0, 3, 0) |
| $k$ | (2, 0, 2) | (2, 0, 2) |
| $H$ | (0, 1, 2) | (0, 1, 2) |
| $k$ | (3, 2, 0) | (3, 2, 0) |

The two would-be deviators’ credits at the end of the shared prefix sum to $k$ across the two reports. One therefore has credit at most $k/2$. The remaining blocks convert this into a payoff of at least $9k/2$, while truth pays exactly $4k$. The proof uses all five credit conditions and efficiency without fixing how the rule resolves ties. See [the balance argument](paper/credit.pdf#page=4) and [the formal theorem](lean/Horizon.lean#L75).

## Reproduce

Use Lean 4.33.1 and the Mathlib revision pinned in [lakefile.toml](lakefile.toml), plus Python 3.10 or later (standard library).

```sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake exe cache get $(awk '/^import Mathlib/ {print $2}' lean/*.lean | sort -u)
lake env python3 -B verification/replay.py
```

With a matching Lean and Mathlib already on the environment search paths, the last command can instead be run as `python3 -B verification/replay.py`. The script rebuilds all seven proof modules from source in a fresh temporary directory, treats warnings as errors, checks all 37 named dependency reports against the three standard axioms, and recomputes the [five-round output](verification/exact.json) and [block-induction output](verification/horizon.json). To run just the independent checks, use `python3 -B verification/exact.py` and `python3 -B verification/horizon.py`.

- [Proof and model cross-check](AUDIT.md): source definitions, quantifiers, and potential failure modes.
- [Reproduction transcript](verification/replay.txt): compiler, dependencies, and exact feasibility output.
- [Source screen](SCREEN.md): prior work, versions, and coverage limitations.

This is a preprint, not a peer-reviewed publication. Neither the shortest possible horizon nor an optimal constant is claimed.
