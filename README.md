# Maximum number of edges in a plane thrackle by finite enumeration

## Original statement

For every $n$, the maximum number of edges of a plane thrackle on $n$ vertices equals $A(n)$ from the finite enumeration below. Prove that $A(n)$ is attained and every such drawing has at most $A(n)$ edges.

## Source or original work

John Conway posed the question recorded in TOPP. The finite formula here adapts the crossing order test of Radoslav Fulek and János Pach.

## Definitions and assumptions

Draw a finite simple graph with $n$ distinct vertices and $m$ edges in the real plane. Edges are regular smooth simple arcs avoiding vertices in their interiors. Each pair meets exactly once, with distinct tangent lines, including at shared endpoints. Test $0\le m\le n^2$ and take the largest accepted value as $A(n)$. Accept zero. For positive $m$, enumerate $m$ simple label paths with $m+1$ steps apiece. Endpoints are increasing labels below $n$. Interior labels lie in $[n,n+m^2)$. Each pair of paths shares exactly one label. An interior label lies on at most two paths. Form two directed steps per step. Enumerate permutations of these directed steps with one cycle on the steps leaving each used label. At shared interior labels the two paths alternate around that cycle. Count used labels $V$ and cycles $F$ of reversal followed by the permutation. Accept when some such choice has $V+F=m(m+1)+2$.

[Portal preparation and Lean input](lean/preparation/portal-publication/README.md)

## Original paper

Thrackles

https://raw.githubusercontent.com/edemaine/topp/f351b28cdf824f3863ab526ae230303789cee27f/Problems/P.000030

File SHA-256: d539e9f16a3e7144886dc57e63292962d49ac8dfc55a76e7edc878fcfb80a630

Problem 30, Statement, maximum number of edges

What is the maximum number of edges in a thrackle?
A \emph{thrackle} is a planar drawing of a graph of $n$ vertices
by edges
which are smooth curves between vertices,
with the condition
that each pair of edges intersect at exactly one point, and have distinct
tangents there.
Another phrasing is that nonincident edges cross exactly once,
and no incident edges share an interior point.
