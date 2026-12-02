# Unavoidable induced subgraphs on four vertices

How many four-vertex graph types does it take to guarantee a match in every graph on *n* vertices? Count two graphs as the same type when they are isomorphic. A match is **induced**: the four chosen vertices must have exactly the edges of a listed type. The same list must work for every host graph of that order.

| Number of host vertices | Minimum number of types |
| --- | ---: |
| Fewer than 4 | No covering family exists |
| 4 | 11 |
| 5 | 7 |
| 6–7 | 5 |
| 8–9 | 4 |
| 10–17 | 3 |
| 18 and above | 2 |

For example, on 10 through 17 vertices the empty four-vertex graph, the four-vertex path and the four-vertex clique suffice, and every pair of types misses some host. From 18 vertices onward just the empty graph and the clique suffice, by the classical Ramsey identity *R*(4,4) = 18.

The Lean theorems are `UnavoidableFour.classification` and `UnavoidableFour.no_cover_below_four`. The first proves both existence and minimality for every host order at least four, and the second covers smaller orders. [Lean statement and proof](Proofs/CoverFour.lean)

## Checking the result

With Python 3 installed, run the finite certificate checker from the repository root. It uses only the standard library.

```sh
python verify.py
```

With [Elan](https://lean-lang.org/install/) installed, run the Lean proof. The toolchain and dependencies are pinned.

```sh
lake exe cache get
lake build
```

The build includes an axiom audit of both main theorems. Its expected output lists `propext`, `Classical.choice` and `Quot.sound`. The Python script checks the small finite certificates. The Lean proof also connects those checks to induced embeddings of simple graphs and handles all larger orders.

## How the proof works

For each upper bound below 18, start with the empty graph and add one vertex at a time. For every possible neighborhood of that vertex, the certificate identifies either a forbidden induced four-vertex graph or an isomorphic representative at the next order. The list of surviving representatives becomes empty at the claimed bound. The lower bounds use explicit host graphs. Given any smaller proposed family of types, at least one of those hosts avoids the entire family. Passing to an induced subgraph extends the bounds from their endpoints to each interval.

| First host order covered | A family achieving the bound |
| --- | --- |
| 4 | All 11 types |
| 5 | Empty graph, clique, one edge and two isolated vertices, two disjoint edges, four-vertex path, four-cycle, and clique minus one edge |
| 6 | Empty graph, clique, two disjoint edges, four-vertex path, and four-cycle |
| 8 | Empty graph, clique, two disjoint edges, and four-cycle |
| 10 | Empty graph, clique, and four-vertex path |
| 18 | Empty graph and clique |

The nine JSON files contain the finite witnesses. Each of the 64 labeled graphs on four vertices is reduced to a canonical representative by permuting its four labels. [Certificate data](certificates) · [Independent checker](verify.py)

## Attribution

Bill Martin posed the general question for arbitrary pattern order. This repository treats pattern order four. The Left to Solve entry and previously submitted proofs for the same question concern the three-vertex case. [Original MathOverflow question](https://mathoverflow.net/questions/166074/a-small-unavoidable-collection-of-subgraphs) · [Three-vertex project entry](https://github.com/lefttosolve2/open-math-agents/pull/125558)

The threshold at 18 uses the classical result of R. E. Greenwood and A. M. Gleason. The reusable Lean proof of that Ramsey number was contributed to Left to Solve by **@jacklarmer**. Its platform-specific wrapper has been removed. The file is distributed under the upstream Apache License 2.0. [Greenwood and Gleason (1955)](https://doi.org/10.4153/CJM-1955-001-4) · [Upstream proof PR](https://github.com/lefttosolve2/open-math-agents/pull/64149) · [Source and license notice](NOTICE.md)

The four-vertex classification, finite certificates, independent checker and Lean proof were developed with **OpenAI Codex AI assistance** and are published by the GitHub account **thesky1231**.
