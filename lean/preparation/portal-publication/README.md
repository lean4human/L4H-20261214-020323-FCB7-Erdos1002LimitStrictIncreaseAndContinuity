# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Strict Increase and Continuity of the Limit in Erdős Problem 1002

## Original statement

    For each $n$, define
    $$
    F_n(\alpha)=\frac{1}{\log n}\sum_{k=1}^{n}\left(\{k\alpha\}-\frac12\right).
    $$
    
    Does there exist a strictly increasing and continuous function $g\colon\mathbb R\to\mathbb R$ such that, at every real threshold $c$, the following limit holds along the full integer sequence?
    $$
    \lim_{n\to\infty}\operatorname{Leb}\left\{\alpha\in(0,1)\mid F_n(\alpha)\le c\right\}=g(c).
    $$
    
    The Lean sum reverses the sign of each summand. For irrational $\alpha$, $F_n(1-\alpha)=-F_n(\alpha)$. Reflection preserves Lebesgue measure, and the rational points have measure zero. The two sums therefore have the same distribution at each $n$.

## Source or original work

    Paul Erdős, Problems and results on diophantine approximations, Compositio Mathematica 16 (1964), pp. 52–65, Section II, item 3, printed p. 62. The prediction immediately follows the limit equality.

## Definitions and assumptions

    Let $\alpha$ be uniformly distributed on $(0,1)$ with respect to Lebesgue measure. Write $\{x\}=x-\lfloor x\rfloor$ for the fractional part of a real number $x$. Let $n\ge 2$ be an integer and use the natural logarithm. The rotation starts at zero, and each $n$ is deterministic.
