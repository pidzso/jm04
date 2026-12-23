# Lean 4 formalization of the computational part for K5,5,5

Result: the complete tripartite graph K5,5,5 (15 vertices, 75 edges) is not the union of two planar graphs, so its thickness is 3; this refutes at n = 5 the conjecture theta(K_{n,n,n}) = ceil((n+1)/3) of Y. Yang (Ars Math. Contemp. 12 (2017) 135-144).

The paper proves this theorem (Theorem 1.3) by hand in Sections 6 to 8, independently of the enumeration. The Lean files here, described in Section 9 of the paper, are an independent confirmation of the certificates, of the search and of the upper bound; they are not used in the proof.

Proof shape of the computational route. (R) Reduction by hand: in a 2-sheet decomposition the larger sheet S has 39 or 38 edges and is the 1-skeleton of a sphere complex on the 15 vertices whose faces are rainbow triangles (one vertex from each part), plus, for 38 edges, exactly one quadrilateral x1 y x2 z with x1, x2 in one part. (E) Enumeration of all such complexes. (C) For each, the complement of S in K5,5,5 contains a subdivision of K5 or K3,3. (U) Yang's three planar sheets give the upper bound 3.

## Files

- `Defs.lean`: the common definitions (between the markers `-- BEGIN COMMON` and `-- END COMMON`; this block is copied unchanged into every other Lean file, so that each file checks on its own) and controls. Definitions: `Vx = Fin 15`, `part v = v / 5`, `K555 : SimpleGraph Vx` (adjacent iff different parts); face lists and `IsEdge`, `numEdges`; `IsTri` (rainbow triangle), `IsQuad` (allowed quadrilateral); `link`, `IsCycleGraph`; `SheetComplex F` (the sphere complexes of (R): rainbow triangles and at most one allowed quadrilateral, every side of a face on exactly two faces, every vertex on a face with link a single cycle, connected 1-skeleton, 15 - E + F = 2, E = 38 or 39); `CoAdj F` (complement of the edge set in K5,5,5); `IsSubdivision`, `Cert`, `Cert.Valid` (a subdivision of K5 or K3,3 inside a graph, given by branch vertices and one path per pattern edge: branch vertices distinct, each path a walk of length >= 1 between the right branch vertices, all inner vertices pairwise distinct and distinct from the branch vertices); `Certified r` (sheet complex, all edges between different parts, certificate valid in the complement); the record parser; `RotationPlanar` (rotation system with traced faces and components, V - E + F = 2 on every component with an edge). Theorems: `upairs_length`, `K555_edges` (75 edges), `nodup_of_strictSorted`, and six controls showing `Cert.Valid` accepts a direct K3,3 and a subdivided K5 and rejects a path along a non-edge, two paths through one inner vertex, a path to the wrong branch vertex, and a path through a branch vertex.
- `CertTri.lean`, `CertQuadA.lean`, `CertQuadB.lean`: the data and the certificate theorem. Theorems `records<T>_parse` (the data parses), `records<T>_count` (2522, 9508, 10232 records), `records<T>_distinct` (pairwise different edge sets), `certificates_<T>`: every record is `Certified`. `CertTri.lean` also has three controls: the first sheet with a face removed is not a sheet complex; its certificate is not valid inside the sheet itself; the sheet with a non-rainbow face is not certified.
- `Upper.lean`: the upper bound. Yang's sheets G1, G2, G3 (Theorem 2.3 of Yang's paper, with p = 1) with rotation systems, faces and components. `yang_partition`: the three edge sets partition the 75 edges of K5,5,5; `yang_sizes`: 39, 20, 16 edges; `yang_planar_rotations`: each sheet satisfies `RotationPlanar`; `control_K33_rotation`: K3,3 with a rotation system and its correctly traced faces is rejected.
- `Search.lean`: the enumeration as a Lean search; completeness of the search is a named hypothesis (`SearchComplete`, equivalently `SearchCompleteRooted`), not a `sorry`. See "Search.lean" below.
- `gen_data.py`: writes the data files from the enumeration output (see its docstring). For each sheet it finds a Kuratowski subgraph of the complement with networkx, reduces it to branch vertices and paths, and checks it with its own checker; it builds Yang's sheets from the formulas of the paper and their rotation systems from a networkx planar embedding.

## Data

All 22262 labelled complexes emitted by the generator are carried (2522 with 39 edges, 19740 with 38 edges), not the 1249 isomorphism-class representatives. Reason: the list is then exactly the output of the search, so `Search.lean` can match every leaf of its own search against it by edge set, and the step "isomorphic sheets have isomorphic complements" is not needed. The generator emits every complex up to relabelling inside the parts only (root face fixed, new vertices taken lowest first), so the list is complete only up to part-preserving relabelling; `Search.lean` handles that relabelling with a proved transport lemma. One line per sheet: faces as letter words (a = 0, ..., o = 14), certificate kind and branch vertices, paths; parsed in Lean from a string literal. Sizes: CertTri.lean 0.38 MB, CertQuadA.lean 1.34 MB, CertQuadB.lean 1.44 MB, Search.lean 1.55 MB (table keyed by edge-set mask). Certificates: 22049 K3,3, 213 K5. Generated by `gen_data.py` from `k555/data/complexes_tri.txt` and `k555/data/complexes_quad.txt` (outputs of `enumerate_complexes 5 5 5 tri|quad`, see `k555/`).

## What is formalized and what is not

Proved in Lean (no file contains `sorry`):
1. Each of the 22262 listed face lists is a `SheetComplex` with all edges between different parts, and the complement of its edge set in K5,5,5 contains the listed subdivision of K5 or K3,3 (`certificates_Tri`, `certificates_QuadA`, `certificates_QuadB`).
2. Yang's three edge sets partition E(K5,5,5), and each carries a rotation system whose traced faces satisfy V - E + F = 2 on every component with an edge (`yang_partition`, `yang_planar_rotations`).

Not proved in Lean; these enter the paper as ordinary proofs or citations:
- A graph with a rotation system satisfying V - E + F = 2 on every component is planar (rotation systems and cellular embeddings; Euler's formula and the genus of an embedding).
- A graph containing a subdivision of K5 or K3,3 is not planar (the easy direction of Kuratowski's theorem).
- The reduction (R): a planar graph on 15 vertices has at most 39 edges; in a 2-sheet decomposition of K5,5,5 the larger sheet has 38 or 39 edges, is the 1-skeleton of a `SheetComplex` (with the face structure of a plane embedding), and the other sheet is its complement.
- Completeness of the enumeration (E): every `SheetComplex` is, up to part-preserving relabelling, one of the listed ones. In `Search.lean` this is the definition `SearchComplete`, a hypothesis of `sheet_complement_kuratowski`; of its proof the root step is formalized, for 39-edge sheets (`sheetComplex_tri_root`) and for 38-edge sheets (`quad_root`), and `SearchComplete` follows from `SearchCompleteRooted` (`searchComplete_of_rooted`), the same statement for a sheet complex given together with a part-preserving relabelling that moves its root face onto the root face of the search; since every sheet complex has such a relabelling (`sheetComplex_rooted`), the two hypotheses are equivalent. `SearchCompleteRooted` is the hypothesis of `sheet_complement_kuratowski_rooted`.

## Search.lean

`St.dfs` reimplements the generator: root face (the triangle 0 5 10, or one of six root quadrilaterals), then repeatedly an open edge with the fewest candidates, a rainbow triangle on it whose third vertex is used or the lowest unused vertex of its part, with pruning by vertex links, by edge counts per pair of parts and by the number of complementary regions. `checkLeaves_ok` (native_decide): it reaches 2522 + 19740 complexes, and for every one the certificate looked up by its edge set is valid in its complement. `cert_transport` (proved): certificates move along part-preserving relabellings. Proved lemmas toward completeness, the root step of both searches: `partPerm_mul`, `partPerm_swap` (swaps inside a part preserve parts), `exists_root_perm` (vertices of parts 0, 1, 2 can be moved to 0, 5, 10), `sheetComplex_has_tri` (every sheet complex has a rainbow triangle), `tri_sorted`, `sheetComplex_tri_root` (every sheet complex has the face 0 5 10 after a part-preserving relabelling); `exists_perm_list` (distinct vertices can be moved to distinct vertices of the same parts by a part-preserving permutation), `quad_targets`, `quad_root` (an allowed quadrilateral x1 y x2 z is moved onto one of the six root quadrilaterals `rootQuadFace` by a part-preserving relabelling), `sheetComplex_rooted` (every sheet complex is rooted, `RootedBy`: a part-preserving relabelling moves its quadrilateral onto a root quadrilateral or, if it has no quadrilateral, a rainbow triangle onto 0 5 10), `searchComplete_of_rooted` (`SearchCompleteRooted` implies `SearchComplete`). Not proved: `SearchCompleteRooted` (every `SheetComplex`, given a relabelling that roots it, has, after a part-preserving relabelling, the edge set of a reached complex), and hence `SearchComplete` (the same for every `SheetComplex`); the remaining parts of the proof are the local step (on the chosen open edge the second face of the complex is among the candidates after a relabelling fixing the used vertices), the necessity of each pruning rule, and the leaf step. `sheet_complement_kuratowski (hS : SearchComplete)` and `sheet_complement_kuratowski_rooted (hS : SearchCompleteRooted)`: for every `SheetComplex F`, the complement of its edge set contains a subdivision of K5 or K3,3. No `sorry`; `sorryAx` appears in no `#print axioms` line.

## Versions and commands

Lean 4.36.0 (`leanprover/lean4:v4.36.0`), Mathlib at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842 . The files import Mathlib. Place this folder as `R/jm04/` inside a Lake project that depends on Mathlib at this revision (toolchain `leanprover/lean4:v4.36.0`), build Mathlib there once, and run from the project folder:

```
lake env lean R/jm04/Defs.lean
lake env lean R/jm04/Upper.lean
lake env lean R/jm04/CertTri.lean
lake env lean R/jm04/CertQuadA.lean
lake env lean R/jm04/CertQuadB.lean
lake env lean R/jm04/Search.lean
```

To regenerate the data files: `python gen_data.py ../k555/data/complexes_tri.txt ../k555/data/complexes_quad.txt [cache]` from this folder (Python with networkx; the optional cache file stores the record lines and is re-checked when reused). The command overwrites `CertTri.lean`, `CertQuadA.lean`, `CertQuadB.lean`, `Upper.lean` and, in `Search.lean`, the parts between the `BEGIN COMMON`/`END COMMON` and `BEGIN DATA`/`END DATA` markers, all in this folder.

## Axioms and run times

Each file prints its `#print axioms` lines and nothing else: no error and no warning. Theorems proved by `decide` / `decide +kernel` or by hand depend on at most `propext`, `Classical.choice`, `Quot.sound`. Theorems proved by `native_decide` depend in addition on one auxiliary axiom per use, named `<theorem>._native.native_decide.ax_1_1` (in this Lean version `native_decide` records the trusted result of the compiled evaluation as such an axiom instead of `Lean.ofReduceBool`). The files declare no axioms of their own.

| File | native_decide used by | sorry | check time |
|---|---|---|---|
| Defs.lean | none | none | 78 s |
| Upper.lean | none | none | 27 s |
| CertTri.lean | recordsTri_parse, recordsTri_count, recordsTri_distinct, certificates_Tri, control_drop_face, control_host, control_non_rainbow | none | 84 s |
| CertQuadA.lean | recordsQuadA_parse, recordsQuadA_count, recordsQuadA_distinct, certificates_QuadA | none | 265 s |
| CertQuadB.lean | recordsQuadB_parse, recordsQuadB_count, recordsQuadB_distinct, certificates_QuadB | none | 285 s |
| Search.lean | checkLeaves_ok (hence also leaves_count, leaves_certified, sheet_complement_kuratowski, sheet_complement_kuratowski_rooted) | none | 251 s |

Times are wall-clock for `lake env lean` on one file, with `LEAN_NUM_THREADS=2` at below-normal priority, including the Mathlib import (about 30 s); peak working set of lake and lean together, sampled every 5 s, 2.1 to 3.0 GB. `gen_data.py` takes about 7 minutes without a cache (networkx certificates for 22262 complements).
