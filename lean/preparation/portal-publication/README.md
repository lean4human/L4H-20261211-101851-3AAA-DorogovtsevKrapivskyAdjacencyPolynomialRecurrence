# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Adjacency characteristic polynomial recurrence for deterministic simplicial trees

## Original statement

    Let $T_0$ consist of a single vertex. At each step, retain the whole previous graph and attach one distinct new leaf to each vertex of that graph. Denote the resulting tree at generation $n$ by $T_n$. This is the deterministic simplicial complex model constrained to dimension one, $\mathrm{DSC}(1)$.
    
    Let $A_n$ be the adjacency matrix of $T_n$, which has $2^n$ vertices, and let
    $$\Upsilon_n(\lambda)=\det(\lambda I_{2^n}-A_n)\in\mathbb{Z}[\lambda].$$
    The initial characteristic polynomial is $\Upsilon_1(\lambda)=\lambda^2-1$. Prove that for every integer $n\geq 1$,
    $$\Upsilon_{n+1}(\lambda)=\left(\Upsilon_n(\lambda)-\lambda\prod_{i=1}^{n-1}\Upsilon_i(\lambda)\right)\left(\Upsilon_n(\lambda)+\lambda\prod_{i=1}^{n-1}\Upsilon_i(\lambda)\right).$$
    The product is one when $n=1$. Equivalently, the conjectured recurrence is
    $$\Upsilon_{n+1}(\lambda)=\Upsilon_n(\lambda)^2-\lambda^2\left(\prod_{i=1}^{n-1}\Upsilon_i(\lambda)\right)^2.$$

## Source or original work

    S. N. Dorogovtsev and P. L. Krapivsky, Deterministic simplicial complexes, arXiv preprint, July 10, 2025, version one. Section Three, subsection C, equations one hundred eight and one hundred twelve, printed and PDF page eleven. The constrained growth model is defined in Section Three, subsection A, pages eight and nine.

## Definitions and assumptions

    The steps are simultaneous on the previous generation. Every new vertex is distinct from the old vertices and the other new vertices, and at birth its only neighbor is its parent. The graphs are undirected, unweighted and simple. One may label the vertices of $T_n$ by $0,\ldots,2^n-1$, retaining the labels at the next step and labeling the new leaf of vertex $j$ by $2^n+j$. The adjacency matrix has entries one exactly on adjacent pairs and zero otherwise. All the asserted identities are polynomial identities in $\mathbb{Z}[\lambda]$.
