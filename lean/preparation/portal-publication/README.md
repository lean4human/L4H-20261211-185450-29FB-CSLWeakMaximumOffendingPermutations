# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Does CSL maximize the number of offending permutations?

## Original statement

    Let $N_n(S)$ be the number of offending secret permutations for the fixed inductive strategy $S$ in Permutation Wordle of length $n$. Let $\mathrm{CSL}$ be the strategy whose full-size component is the cyclic left shift and whose smaller components are cyclic right shifts.
    
    For every integer $n \ge 4$ and every fixed inductive strategy $S$ of length $n$, does $N_n(S) \le N_n(\mathrm{CSL})$ hold? Equality is allowed.

## Source or original work

    Trureturing team, A tie refutes Hiveley's strict comparison of offending-permutation counts, Triage section, final bullet.

## Definitions and assumptions

    The secret is a permutation of $\{1,\ldots,n\}$, and the first guess is the identity. After each guess, lock the correct positions and list the $k$ incorrect positions in increasing order. A component sends each entry in that list to its destination in the same list. For $k<n$, the component is the cyclic right shift, skipping the locked positions. For full size, choose a derangement of the positions and use the same one throughout the game. When there are no incorrect positions, the guess stays fixed. A secret is offending if two distinct guesses place the same incorrect value in the same position. Count each offending secret once.
