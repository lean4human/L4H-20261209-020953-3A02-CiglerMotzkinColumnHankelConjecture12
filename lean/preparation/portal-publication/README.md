# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Cigler’s Conjecture 1.2 on binomial denominator exponents for Motzkin-column Hankel series

## Original statement

    For every such $k,m$, show that there is a polynomial $R_m^{(k)}(x,t)\in\mathbb Z[t][x]$ with
    $$
    D_m^{(k)}(x,t)=
    \frac{R_m^{(k)}(x,t)}
    {\displaystyle\prod_{j=0}^{\lfloor m/2\rfloor}
     A_{k,(k+1)(m-2j)}(x,t)^{\binom mj}}.
    $$
    The quotient is taken in $\mathbb Z[t][[x]]$. Each denominator factor has constant term $1$, so the identity fixes $R_m^{(k)}(0,t)=1$ and can be specialized coefficientwise at any $t$, including $t=0,1,2$. For even $m$ the factor at $j=m/2$ uses $A_{k,0}$. At shift $m=0$ the formula recovers (1.26), with numerator $1$.

## Source or original work

    Johann Cigler, Some remarks and conjectures about Hankel determinants of polynomials which are related to Motzkin paths, arXiv:2204.09910v4 (2022). DOI 10.48550/arXiv.2204.09910. §1, p. 7, Conjecture 1.2, equation (1.29); factors in (1.28), series and column range in (1.23).

## Definitions and assumptions

    Let $k\ge1$ and $m\ge0$ be integers, and let $t$ be an indeterminate. Write $M_{n,k}(t)$ for the weight sum of paths from $(0,0)$ to $(n,k)$ at nonnegative height, with up-steps $(1,1)$ and down-steps $(1,-1)$ of weight $1$ and horizontal steps $(1,0)$ of weight $t$. A path has the product of its step weights. Define
    $$
    d_m^{(k)}(n,t)=\det(M_{m+i+j,k}(t))_{0\le i,j<n},\qquad
    D_m^{(k)}(x,t)=\sum_{n\ge0}d_m^{(k)}(n,t)x^n,
    $$
    with $d_m^{(k)}(0,t)=1$. The Lucas polynomials satisfy $L_0(t)=2$, $L_1(t)=t$ and $L_{r+2}(t)=tL_{r+1}(t)-L_r(t)$. For $e_k=(-1)^{\binom{k+1}{2}}$, put
    $$
    A_{k,0}(x,t)=1-e_k x^{k+1},\qquad
    A_{k,r}(x,t)=1-e_k L_r(t)x^{k+1}+x^{2(k+1)}\quad(r>0).
    $$
    These are the signs in (1.28), since $\binom{k+1}{2}-\binom{k-1}{2}=2k-1$.
