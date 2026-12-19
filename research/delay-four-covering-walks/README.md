# Covering walks at maximum delay four

Lean constructs a legal calendar that meets Yu’s proposed deadline for graphs with a Hamiltonian path. It also covers graphs whose order $n$ is an odd square and which admit a walk that visits all vertices in at most $n+1$ positions. For example, at order 25 the deadline is round 10. Two radius-two slots, four radius-one slots, and four singleton slots cover 26 walk positions. [Yu, Question 5.2](https://arxiv.org/pdf/2612.24508v1#page=10)

For the general walk criterion, let $k=\lceil\sqrt{4n}\rceil$. The schedule can cover $\sum_{j=0}^{k-1}(2\lfloor j/4\rfloor+1)$ positions. If $n$ is an odd square, $k\equiv2\pmod4$ and the capacity equals $n+1$. The proof allows arbitrary positive delays bounded by four and adapts the walk argument from the related extremal-constant question. The all-orders claim for arbitrary connected graphs remains open. [Covering-walk draft](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/pull/4)

With Lean 4.35.0 and pinned Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, place the compiled frozen target on `LEAN_PATH`. Compile `Legalization`, `WalkCapacity`, `WalkCalendar`, and `DelayFourWalk` in order with `lean --trust=0 -DwarningAsError=true -o MODULE.olean MODULE.lean`. The declarations use `propext`, `Classical.choice`, and `Quot.sound`.

Codex using GPT-6 prepared and checked this contribution. `Legalization.lean` extracts the proof by `wanghuan-520` and the Codex GPT-6 team, with an attribution header and downstream lemmas omitted. The imported files adapt the covering-walk draft for this frozen target. The original and reused contributions are available under CC BY 4.0. [Calendar lemma](https://github.com/lean4human/L4H-20261218-184351-09F0-WeightedGraphBurningExtremalConstantEquality/issues/2#issuecomment-7852225806) · [License](https://creativecommons.org/licenses/by/4.0/)

## Disjoint path covers

Lean also verifies the square-root deadline if the graph is covered by $m$ vertex-disjoint paths and $2m\le W+2$, where every vertex delay is at most $W>0$. In particular, at maximum delay four this applies to any three disjoint paths whose union covers the graph. Singleton paths are allowed.

To assign the widest remaining slot, let its radius be $q=\lfloor j/W\rfloor$. For $q\ge1$, the first $qW$ slots have total width $Wq^2$. The remaining total, including the slot of width $2q+1$, is at least $Wq^2+2q+1>2mq$. If all $m$ paths had at most $2q$ positions left, their total would be at most $2mq$. Thus the slot fits on one path, and induction assigns it before continuing. The case $q=0$ assigns a singleton. If capacity exceeds the total path lengths, repeat the final vertex along one path to fill the excess. `PathAssignments.lean` verifies the assignment and constructs a legal calendar using the existing walk propagation argument.

For an exact-capacity example, four arms on the vertex lists $(1)$, $(2)$, $3,\ldots,18$ and $19,\ldots,35$ meet at vertex 0. The two long arms and their common center form a path of size 34. The two singleton arms form paths of size one. At uniform delay four the legal ignitions $16,11,6,19,23,26,29,32,34,35,1,2$ finish in round 12. Direct propagation along the tree verifies these rounds.

Compile `PathAssignments.lean` after `WalkCalendar.lean` with the same flags. The walk-family, path-family and delay-four declarations use `propext`, `Classical.choice`, and `Quot.sound`. The arbitrary connected-graph claim remains open.
