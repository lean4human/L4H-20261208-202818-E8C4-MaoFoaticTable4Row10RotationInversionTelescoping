# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Mao’s Foatic Homomesy, Table 4 row 10, on the rotation–inversion telescoping identity

## Original statement

    For every integer $n\ge 0$ and every permutation $\pi\in S_n$ of $[n]=\{1,\ldots,n\}$, set $\tau=I\circ F^{-1}\circ Q^2\circ F$, where $F$ is the Foata bijection, $Q^2$ is reverse complementation of a one-line word, and $I$ inverts a permutation. Let $\operatorname{exc}(\pi)$ count the positions $i$ with $\pi(i)>i$ and let $\operatorname{wexc}(\pi)$ count the positions $i$ with $\pi(i)\ge i$.
    
    Table 4, row 10 proposes the telescoping function $f=\operatorname{exc}$ with constant $n$. Does the following pointwise identity hold?
    
    $$
    \operatorname{wexc}(\pi)+\operatorname{exc}(\pi)
    =\operatorname{exc}(\pi)-\operatorname{exc}(\tau(\pi))+n.
    $$

## Source or original work

    Peter Mao, Foatic Homomesy, arXiv:2610.40882v1 (2026). Section 7, Table 4, row 10 and caption, printed and PDF p. 36. The list of conjectured functions is introduced on p. 35.

## Definitions and assumptions

    To compute $F$, put the largest element of each cycle first, including singleton cycles. Order the cycles by increasing largest element and erase the parentheses. Its inverse starts a cycle at each left-to-right maximum. The operation $Q^2$ reverses the positions and replaces each value $a$ by $n+1-a$. The composition applies $F$, then $Q^2$, then $F^{-1}$, then $I$. The case $n=0$ uses the empty permutation and both counts are zero.
