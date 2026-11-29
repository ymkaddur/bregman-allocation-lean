# Rectangle covers of an order with a budget of extra entries

Let \(P\) be a finite partially ordered set of size \(n\). The target Boolean matrix is \(M_{ab}=[a\le b]\). Each Boolean primitive supplies one Cartesian rectangle. Their union must cover every true entry. An extra entry costs one unit for each distinct ordered pair it admits.

## Exact covers and the first trade-off

An exact cover needs \(n\) rectangles. The principal cuts \(\downarrow t \times \uparrow t\) attain the bound. On the diagonal, any rectangle containing \((a,a)\) and \((b,b)\) also contains both cross pairs. Soundness and antisymmetry force \(a=b\). This gives an injection of diagonal entries into rectangles.

For any \(x<y\), keep all principal cuts except those indexed by \(x,y\), and include the square on \(\{x,y\}\). Every true pair with an endpoint outside the square belongs to the retained cut indexed by that endpoint. Both endpoints inside the square are admitted, and precisely \((y,x)\) is spurious. This proves the exact minimum of one extra entry at budget \(n-1\). The construction works for nonadjacent comparable elements. For an antichain with at least two vertices both cross entries of a merged pair are false, so the minimum is two. A set-disjointness matrix on all subsets becomes a subset-order matrix on complementing the column labels.

## Every budget for a chain

In any cover by \(r\) rectangles, assign each of the \(n\) diagonal witnesses to one rectangle containing it. Each unordered pair assigned to a common rectangle creates at least one distinct false cross entry. Convexity gives a lower bound of \((r-t){q\choose 2}+t{q+1\choose 2}\), with \(n=qr+t\), \(0\le t<r\), and \(1\le r\le n\).

For a chain, partition the ordered list into contiguous blocks of sizes \(q,q+1\). For each block from \(u\) to \(v\), use \(\downarrow v \times \uparrow u\). Every legal pair is covered. The extra entries are exactly the reverse pairs internal to a block. Thus the bound is attained at every budget. This counting argument is a written proof. The Lean module covers the exact lower bound, principal cuts, merged cover, its size and its unique false incidence.

A decoder that must reproduce the exact relation has to reject or correct each spurious pair. Fewer rectangles alone give no unconditional saving in execution. Shapes of row and column sets, exception lookup and access costs matter. Weighted obligations can assign a different cost to the same extra incidence.

## Reproduction

Run `python3 scripts/check_order_frontier.py` for small exact incidence controls. With a pinned Mathlib cache, run `python3 scripts/audit_order.py . /path/to/cache /path/to/new-audit`. The audit performs a package build and checks the axioms of every theorem in the order module. It also elaborates an independently stated one-error example on the natural numbers.

The over-cover question for general bipartite graphs motivated the restricted order-matrix case. General inputs need not contain a distinguished diagonal or have antisymmetric incidences. [Biclique over-covers and extra edges](https://mathoverflow.net/questions/269334)
