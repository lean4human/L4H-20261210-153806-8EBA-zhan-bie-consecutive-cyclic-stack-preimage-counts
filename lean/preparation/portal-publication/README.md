# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Preimage counts for a consecutive cyclic pattern-avoiding stack (Zhan and Bie’s Conjectures 3 and 4)

## Original statement

    For an integer $n\ge 4$, let $m=\lfloor n/2\rfloor$ and set
    $$y_n=(1,2,\ldots,m,n,n-1,\ldots,m+1).$$
    Let $S_n$ be the set of permutations of $\{1,\ldots,n\}$, and let $T$ be the consecutive cyclic stack map defined below. Zhan and Bie’s Conjecture 3 states that for each even $n\ge 4$ there is exactly one $\pi\in S_n$ such that $T(\pi)=y_n$. Conjecture 4 states that for each odd $n\ge 4$ there are exactly $\lceil n/2\rceil$ such permutations.

## Source or original work

    Alex Zhan and Stella Bie, “Cyclic-Pattern-Avoiding Stacks,” Integers 26 (2026), A15, §4, Conjectures 3 and 4 (p. 12). The consecutive stack map is defined in §1 (p. 4, Figure 3). DOI 10.5281/zenodo.18154216.

## Definitions and assumptions

    The stack starts empty. Read $\pi$ from left to right and read the stack from top to bottom. With incoming entry $x$ and top two stack entries $a,b$ in that order, pop $a$ to the output if $(x,a,b)$ has relative order $123$, $231$, or $312$. Equivalently, pop if $x<a<b$, $b<x<a$, or $a<b<x$. Retest the same $x$ after each pop. Push $x$ when the test fails or the stack has fewer than two entries. After consuming the input, pop all remaining entries to the output from the top. The resulting list is $T(\pi)$.
