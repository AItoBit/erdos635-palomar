# Erdős 635: logarithmic lower bound at threshold two

For every integer N at least 2, take all the odd numbers in [1,N] and add every
integer of the form 2·4^k in that interval. Differences at least two between
members do not divide their larger endpoint. Differences between odd members
are even; a mixed difference would be an odd divisor greater than one of a
power of two (using divisibility of either endpoint); and for two chosen powers
of two the difference is a proper divisor candidate strictly greater than half
the larger endpoint, so cannot divide it.

The size is ⌊(N+1)/2⌋ + 1 + ⌊log₄(⌊N/2⌋)⌋. This gives the lower bound
N/2 + log(N)/(2 log 4) for every N ≥ 2. The construction is credited to Erdős
by [the problem source](https://www.erdosproblems.com/635). It does not establish
a matching upper bound or solve the general extremal problem.

The solution ports the threshold-two proofs at [PR #7346 commit bdead03](https://github.com/AItoBit/formal-conjectures/blob/bdead03bd9e5922d1fd9f82b37e80b0aa5d8c4ab/FormalConjectures/ErdosProblems/635.lean).
`Challenge.lean` states the two results separately. `Solution.lean` proves
both; `comparator.json` selects them and checks the shared definition of admissibility.
