# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Counting Ferrers boards with prescribed ordered level numbers (Barrese, §2.2 and §5)

## Original statement

    Let $m,n$ be positive integers. In an $mn$-row, $n$-column rectangle, a Ferrers board is specified by the heights $0\le b_1\le\cdots\le b_n\le mn$ of its bottom-aligned columns. The levels are successive blocks of $m$ rows starting at the bottom. Given any prescribed list $l=(l_1,\ldots,l_n)$ of nonnegative integers, where $l_j$ counts the cells in the $j$-th level from the top, determine the number of distinct Ferrers boards with exactly these ordered level totals.
    
    Establish the following finite recurrence for this number. For nonnegative integers $N,k$, define the Gaussian polynomials in $q$ by $G(N,0)=1$, $G(0,k+1)=0$, and
    $$G(N+1,k+1)=G(N,k+1)+q^{\max(N-k,0)}G(N,k).$$
    For a width bound $U\ge0$, a level total $h\ge0$ and states $0\le u,v\le U$, put
    $$T_h(u,v)=\begin{cases}[q^{h-mv}]G(u-v+m-1,m-1),&v\le u,\ mv\le h,\\0,&\text{otherwise}.\end{cases}$$
    Here $[q^d]$ denotes coefficient extraction. Write $F_{m,U}$ for the recurrence
    $$F_{m,U}([],u)=1,\qquad F_{m,U}(h::s,u)=\sum_{v=0}^{U}T_h(u,v)F_{m,U}(s,v),$$
    where $h::s$ is the list with first entry $h$ and remaining entries $s$. The claimed count in the fixed rectangle is
    $$F_{m,n}((l_n,\ldots,l_1),n).$$
    
    Also establish the corresponding formula for the earlier normalized all-width formulation of the same prescribed-level counting problem. A shape is represented by its weakly increasing list of positive column heights, allowing the empty list. The operator $\ell_m$ sends a shape to its list of nonempty level totals from top to bottom. For every positive integer $m$ and every list $c$ of nonnegative integers, let $a$ be the reverse of $c$ and let $U$ be the first entry of $a$, with $U=0$ for the empty list. Show that the number of normalized shapes $B$ satisfying $\ell_m(B)=c$ is
    $$\begin{cases}F_{m,U}(a,U),&\text{all entries of }c\text{ are positive},\\0,&\text{otherwise}.\end{cases}$$
    This covers every nonempty singleton target in the earlier question. The formula also assigns a count to infeasible data and extends the operator to the empty board by $\ell_m(\varnothing)=[]$.

## Source or original work

    Kenneth Barrese, Weighted File Placements on Singleton Boards, arXiv:2312.10855v1 (December 2023). §2.2, p. 4 and §5, p. 8. Earlier all-width formulation: Kenneth Barrese, Nicholas Loehr, Jeffrey Remmel, and Bruce E. Sagan, Bijections on m-level Rook Placements, arXiv:1508.05944v1 (24 August 2015). §6.2, p. 21.

## Definitions and assumptions

    In the fixed rectangle, all $n$ column slots and $n$ level slots are retained, including leading zero columns and empty top levels. Both counts range over Ferrers boards without the singleton restriction on the input boards, and count literal occupied cells in each level in the specified order. In the all-width convention, shapes are bottom- and right-aligned and leading zero padding represents the same shape. For positive $m$ and a nonempty positive top-down list $c$, the bottom level bounds the width by the last entry of $c$, and the height is at most $m$ times the length of $c$.
