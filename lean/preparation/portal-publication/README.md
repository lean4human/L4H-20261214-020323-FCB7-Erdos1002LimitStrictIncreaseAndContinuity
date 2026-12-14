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

## Source attribution

Authors: Paul Erdős

Location: Problems and results on diophantine approximations, Section II, item 3, printed p. 62, Compositio Mathematica 16 (1964), prediction immediately after the limit equality.

Paul Erdős made the prediction. Sangyoon Kwon and Shouqiao Wang independently proved the explicit Cauchy limit in writing in 2026. Wang formalized his proof. Kwon, Ibrahim Mian and Shayaan Siddique formalized Kwon’s approach with parts of Wang’s Gauss-map development. Each explicit limit yields the two predicted properties.

Previous manuscript commit: `26361dce0b335c0f2cdc2a309d220aceab4f0133`

## 中文题名

Erdős 第 1002 题极限分布函数的严格递增性与连续性

## 中文题面

对每个 $n$，令
$$
F_n(\alpha)=\frac{1}{\log n}\sum_{k=1}^{n}\left(\{k\alpha\}-\frac12\right).
$$

是否存在严格递增且连续的函数 $g\colon\mathbb R\to\mathbb R$，使得对每个实数阈值 $c$，沿完整整数序列均有下列极限？
$$
\lim_{n\to\infty}\operatorname{Leb}\left\{\alpha\in(0,1)\mid F_n(\alpha)\le c\right\}=g(c).
$$

Lean 将各加数反号。对无理数 $\alpha$，有 $F_n(1-\alpha)=-F_n(\alpha)$。反射保持勒贝格测度，有理点集的测度为零。因此两种写法在每个 $n$ 下的分布相同。

## 中文假设

设 $\alpha$ 按勒贝格测度在 $(0,1)$ 上均匀分布。对实数 $x$，记 $\{x\}=x-\lfloor x\rfloor$ 为其分数部。令 $n\ge 2$ 为整数，对数取自然对数。旋转起点固定为零，每个长度 $n$ 都是确定的。

## 中文来源说明

Paul Erdős，《丢番图逼近中的问题与结果》，Compositio Mathematica 第 16 卷（1964 年），第 52–65 页。预测见第 II 节第 3 项、印本第 62 页，紧接极限等式。
