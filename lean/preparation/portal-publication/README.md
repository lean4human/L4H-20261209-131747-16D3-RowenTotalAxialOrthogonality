# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Rowen’s Question 5.1(3) on total canonical orthogonality in an axial algebra

## Original statement

    Does there exist a nonzero axial algebra $A$ over some field with a chosen generating axis set $X$ for which $A^\perp=A$ under the least orthogonality relation associated to $X$?

## Source or original work

    Louis Halle Rowen, The Axial Radical, arXiv:2611.29405v1 (2026). §5, Question 5.1(3), printed p. 13. The same possibility is raised in Remark 3.11, printed p. 8.

## Definitions and assumptions

    The field $F$ has characteristic different from $2$. The algebra $A$ is a faithful commutative $F$-algebra, with multiplication allowed to be nonassociative. Choose a countable generating set $X$ of axes and a common finite spectrum $S\subseteq F$ containing $0$ and $1$. Each axis $a\in X$ is a nonzero idempotent. Left multiplication $L_a$ satisfies $\prod_{\lambda\in S}(L_a-\lambda\,\mathrm{id}_A)=0$. Write $A_\lambda(a)$ for its actual $\lambda$-eigenspace, which may be zero.
    
    For these data an admissible relation $R$ pairs every vector in $A_\mu(a)$ with every vector in $A_\nu(a)$ for each $a\in X$ and distinct $\mu,\nu\in S$. The relation is symmetric, is closed under finite $F$-linear combinations in the first argument for a fixed second argument, and satisfies $R(u,yv)\Rightarrow R(yu,v)$ for all $u,y,v\in A$. Let $\perp$ be the intersection of all these relations and set $A^\perp=\{u\in A:\ u\perp v\ \text{for every }v\in A\}$.
