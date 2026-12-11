# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Integer polynomial interpolation of prime power divisors under a primorial congruence

## Original statement

    For each positive integer $m$, let $m\#=\prod_{\substack{q\le m\\ q\ \mathrm{prime}}}q$. Prove that every prime $p$ with $p\equiv 1\pmod{m\#}$ has $p^m$ in OEIS A167857. Equivalently, for every such pair there exists a polynomial $f\in\mathbb{Z}[X]$ such that
    $$
    f(j)=p^j \qquad \text{for every integer } j \text{ with } 0\le j\le m.
    $$

## Source or original work

    T. D. Noe, OEIS entry A167857, November 2009. The conjecture appears in the penultimate sentence of the second paragraph in the Comments section.

## Definitions and assumptions

    For a positive integer $n$, write its positive divisors in increasing order as $d_0<\cdots<d_{\tau(n)-1}$, where $\tau(n)$ is their number. Membership in A167857 means that a single polynomial with integer coefficients takes the value $d_j$ at each integer $j$ with $0\le j<\tau(n)$. For $p^m$, this ordered list is $1,p,\ldots,p^m$. The empty product equals $1$.
