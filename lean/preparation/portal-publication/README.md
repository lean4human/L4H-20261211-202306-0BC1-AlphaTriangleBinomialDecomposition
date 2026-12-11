# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Govindarajan’s binomial decomposition conjecture for the alpha triangle

## Original statement

    Show that there is an array of rational numbers $\beta_{z,y}$, indexed by nonnegative integers $z,y$, such that for every pair of nonnegative integers $m,z$,
    $$
    \alpha_{m,z}=\sum_{y=0}^{\lfloor z/2\rfloor}\binom{m}{z-y}\beta_{z,y}.
    $$
    where $\binom{m}{k}=0$ for $k>m$. The same array must satisfy
    $$
    \beta_{0,0}=1,\qquad
    \beta_{2y,y}=0\ \text{for }y>0,\qquad
    \beta_{z,y}=0\ \text{for }y>\lfloor z/2\rfloor.
    $$

## Source or original work

    Suresh Govindarajan, Notes on higher-dimensional partitions, arXiv:1203.4419v1 (20 March 2012). Section Three, subsection One, Conjecture Three dot Two and Equation Three dot Two, printed page seventeen, PDF page eighteen.

## Definitions and assumptions

    For nonnegative integers $m,r$, let $A_m(r)=a_{m+r+1,r}$ count finite coordinatewise lower ideals in $\mathbb{N}^r$ that contain the origin and all $r$ unit vectors and have exactly $m$ additional points. The coordinate axes are labelled.
    
    For each $m$, let $g_m$ be the unique rational polynomial of degree at most $2m$ with the following values at every nonnegative integer $r$. Its coefficients define the alpha triangle.
    $$
    g_m(r)=2^m m!\,A_m(r)=\sum_{z=0}^{2m}\alpha_{m,z}\,r^{2m-z}.
    $$
    Set $\alpha_{m,z}=0$ when $z>2m$. The normalization gives $\alpha_{m,0}=1$ for every $m$ and $\alpha_{m,2m}=0$ for $m>0$.
