# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Egge’s Conjecture 10.8 on Fishburn permutations avoiding 1324, 2143, 1423, and 3124

## Original statement

    A permutation $\pi=\pi_1\cdots\pi_n$ of length $n$ lists the integers $1,\ldots,n$ once each. It contains a classical pattern $\sigma$ when some subsequence has the same relative order as $\sigma$, and avoids $\sigma$ when there is no such subsequence. A permutation is Fishburn if there are no indices $i,j$ with $1\le i$, $i+1<j\le n$, and $\pi_i=\pi_j+1<\pi_{i+1}$.
    
    Let $F_n(1324,2143,1423,3124)$ be the set of Fishburn permutations of length $n$ that avoid all four classical patterns $1324,2143,1423,3124$. For every integer $n\ge1$, prove
    $$
    \lvert F_n(1324,2143,1423,3124)\rvert=\frac{(n+2)(n^2-2n+3)}{6}.
    $$

## Source or original work

    Eric S. Egge. Pattern-Avoiding Fishburn Permutations and Ascent Sequences. arXiv:2208.01484v1 (2022). DOI 10.48550/arXiv.2208.01484. §10, Conjecture 10.8, p. 36. §1, pp. 1 and 3, defines Fishburn permutations and classical pattern avoidance.

## Definitions and assumptions

    $n$ is a positive integer. The underlying set is $\{1,\ldots,n\}$. The Fishburn condition uses adjacent positions and consecutive values as specified above. The four classical patterns are forbidden in subsequences whose positions may have gaps.
