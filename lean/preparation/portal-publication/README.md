# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Do all panmagic permutation matrices span the panmagic space?

## Original statement

    Let $n$ be a Pólya order, so $n$ is an integer with $n>1$, $2\nmid n$ and $3\nmid n$. Index rows and columns by $R_n=\mathbb{Z}/n\mathbb{Z}$. Let $\mathcal{M}_n$ be the space of real matrices $A=(A_{ij})_{i,j\in R_n}$ for which one real number $s$ is the sum on every row, column, wrapped diagonal and wrapped antidiagonal.
    
    $$
    \sum_{j\in R_n} A_{kj} = \sum_{i\in R_n} A_{ik}
    = \sum_{i\in R_n} A_{i,i-k} = \sum_{i\in R_n} A_{i,k-i}
    = s \qquad (k\in R_n).
    $$
    
    For each permutation $\sigma$ of $R_n$, let $P_\sigma$ have entry $1$ at $(i,j)$ if $i=\sigma(j)$ and entry $0$ otherwise. Let $\mathcal{P}_n$ be the set of all these permutation matrices that belong to $\mathcal{M}_n$.
    
    Does the following equality hold for every Pólya order?
    
    $$
    \operatorname{span}_{\mathbb{R}}(\mathcal{P}_n) = \mathcal{M}_n
    $$

## Source or original work

    Sergiy Koshkin and Jaeho Lee pose the question in Section Eight, on page sixteen of their arXiv preprint Panmagic permutations and N-ary groups.

## Definitions and assumptions

    Matrix entries and linear-combination coefficients range over the reals. Matrix indices and wrapped-diagonal offsets are residues modulo the order.
