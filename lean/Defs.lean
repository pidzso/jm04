import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic

/-!
# JM04: common definitions for the thickness of `K5,5,5`

The definitions shared by all files of this folder: `K5,5,5` on `Fin 15` with its three parts,
sheet complexes (the candidate larger sheets of a 2-sheet decomposition, as face lists), Kuratowski
subdivisions given by explicit branch vertices and paths, the record format of the data files, and
planar rotation systems (for the upper bound). The part between the BEGIN COMMON / END COMMON
markers is copied unchanged into `CertTri.lean`, `CertQuadA.lean`, `CertQuadB.lean`, `Upper.lean`
and `Search.lean` by `gen_data.py`, so that every file checks on its own with `lake env lean`.
After the END COMMON marker: controls showing that the checkers reject wrong data.
See README.md in this folder. No `sorry`, no `native_decide` in this file.
-/

namespace JM04

-- BEGIN COMMON
/-! ## Common definitions -/

/-- The vertex set `{0,…,14}` of `K5,5,5`. -/
abbrev Vx := Fin 15

/-- The part of a vertex: part `k` is `{5k,…,5k+4}`. -/
def part (v : Vx) : ℕ := v.val / 5

/-- `K5,5,5`: two vertices are adjacent iff they lie in different parts. -/
def K555 : SimpleGraph Vx where
  Adj u v := part u ≠ part v
  symm := ⟨fun _ _ h => Ne.symm h⟩
  loopless := ⟨fun _ h => h rfl⟩

instance : DecidableRel K555.Adj := fun u v => inferInstanceAs (Decidable (part u ≠ part v))

/-- The 105 unordered pairs of vertices, written `(u, v)` with `u < v`, in lexicographic order. -/
def upairs : List (Vx × Vx) :=
  (List.finRange 15).flatMap fun u => ((List.finRange 15).filter fun v => decide (u < v)).map fun v => (u, v)

/-! ### Sheet complexes -/

/-- The sides of a face `[v₀,…,v_(k-1)]`: the ordered pairs `(vᵢ, vᵢ₊₁)`, indices mod `k`. -/
def sides {α : Type} (f : List α) : List (α × α) := f.zip (f.rotate 1)

/-- `u v` is a side of the face `f`, in either direction. -/
def OnFace (f : List Vx) (u v : Vx) : Prop := (u, v) ∈ sides f ∨ (v, u) ∈ sides f

instance (f : List Vx) (u v : Vx) : Decidable (OnFace f u v) := by unfold OnFace; infer_instance

/-- `u v` is an edge of the complex with face list `F` (a side of some face). -/
def IsEdge (F : List (List Vx)) (u v : Vx) : Prop := ∃ f ∈ F, OnFace f u v

instance (F : List (List Vx)) (u v : Vx) : Decidable (IsEdge F u v) := by
  unfold IsEdge; infer_instance

/-- The number of edges of the complex: the number of unordered pairs that are edges. -/
def numEdges (F : List (List Vx)) : ℕ := (upairs.filter fun p => decide (IsEdge F p.1 p.2)).length

/-- A rainbow triangle: three vertices, one from each part. -/
def IsTri (f : List Vx) : Prop := f.length = 3 ∧ (f.map part).Nodup

instance (f : List Vx) : Decidable (IsTri f) := by unfold IsTri; infer_instance

/-- An allowed quadrilateral `x₁ y x₂ z`: `x₁ ≠ x₂` in one part, `y ≠ z`, both outside that part
(the opposite pair `y z` may lie in one part or in two). -/
def IsQuad : List Vx → Prop
  | [x₁, y, x₂, z] => x₁ ≠ x₂ ∧ part x₁ = part x₂ ∧ part y ≠ part x₁ ∧ part z ≠ part x₁ ∧ y ≠ z
  | _ => False

instance (f : List Vx) : Decidable (IsQuad f) := by unfold IsQuad; split <;> infer_instance

/-- The link edge of `v` in a face `f` containing `v`: the two neighbours of `v` along `f`. -/
def linkEdge (f : List Vx) (v : Vx) : Vx × Vx :=
  (f.getD ((f.idxOf v + f.length - 1) % f.length) v, f.getD ((f.idxOf v + 1) % f.length) v)

/-- The link of `v`: one link edge for every face containing `v`. -/
def link (F : List (List Vx)) (v : Vx) : List (Vx × Vx) :=
  (F.filter fun f => decide (v ∈ f)).map fun f => linkEdge f v

/-- One growth step inside the vertex list `U`: add to `S` every vertex of `U` not in `S` that is
joined by a pair of `L` to a vertex of `S`. -/
def grow {α : Type} [DecidableEq α] (U : List α) (L : List (α × α)) (S : List α) : List α :=
  S ++ U.filter fun w => decide (w ∉ S ∧ ∃ e ∈ L, (e.1 ∈ S ∧ e.2 = w) ∨ (e.2 ∈ S ∧ e.1 = w))

/-- `reach U L n S`: the vertices of `U` at distance at most `n` from `S` along pairs of `L`
(together with `S`). -/
def reach {α : Type} [DecidableEq α] (U : List α) (L : List (α × α)) : ℕ → List α → List α
  | 0, S => S
  | n + 1, S => reach U L n (grow U L S)

/-- Every element of `A` is an element of `B` (a separate definition, so that `B` is computed once
when the statement is evaluated). -/
def SubList {α : Type} (A B : List α) : Prop := ∀ a ∈ A, a ∈ B

instance {α : Type} [DecidableEq α] (A B : List α) : Decidable (SubList A B) := by
  unfold SubList; infer_instance

/-- The (multi)graph with edge list `L` on `Fin 15` is a single cycle: `L` is nonempty, has no
loop, every vertex meets either 0 or 2 edges (an edge listed twice counts twice), and every end of
an edge is reachable from the first end of the first edge. A 2-cycle (two equal edges) is allowed. -/
def IsCycleGraph (L : List (Vx × Vx)) : Prop :=
  L ≠ [] ∧ (∀ e ∈ L, e.1 ≠ e.2) ∧
  (∀ w : Vx, (L.countP fun e => decide (e.1 = w)) + (L.countP fun e => decide (e.2 = w)) = 0 ∨
    (L.countP fun e => decide (e.1 = w)) + (L.countP fun e => decide (e.2 = w)) = 2) ∧
  SubList (L.map Prod.fst ++ L.map Prod.snd) (reach (List.finRange 15) L 15 [(L.headD (0, 0)).1])

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
instance (L : List (Vx × Vx)) : Decidable (IsCycleGraph L) := by unfold IsCycleGraph; infer_instance

/-- The 1-skeleton of the complex: all sides of all faces. -/
def skeleton (F : List (List Vx)) : List (Vx × Vx) := F.flatMap sides

/-- A sheet complex: a face list on the 15 labelled vertices such that
1. every face is a rainbow triangle or an allowed quadrilateral, and at most one is a quadrilateral;
2. every side of every face lies on exactly two faces of the list;
3. every vertex lies on a face, and the link of every vertex is a single cycle;
4. the 1-skeleton is connected;
5. `V - E + F = 2` with `V = 15`;
6. the complex has 38 or 39 edges. -/
def SheetComplex (F : List (List Vx)) : Prop :=
  (∀ f ∈ F, IsTri f ∨ IsQuad f) ∧
  (F.filter fun f => decide (IsQuad f)).length ≤ 1 ∧
  (∀ f ∈ F, ∀ s ∈ sides f, (F.filter fun g => decide (OnFace g s.1 s.2)).length = 2) ∧
  (∀ v : Vx, ∃ f ∈ F, v ∈ f) ∧
  (∀ v : Vx, IsCycleGraph (link F v)) ∧
  SubList (List.finRange 15) (reach (List.finRange 15) (skeleton F) 15 [0]) ∧
  (15 : ℤ) - numEdges F + F.length = 2 ∧
  (numEdges F = 38 ∨ numEdges F = 39)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
instance (F : List (List Vx)) : Decidable (SheetComplex F) := by unfold SheetComplex; infer_instance

/-- Adjacency in the complement of the complex within `K5,5,5`. -/
def CoAdj (F : List (List Vx)) (u v : Vx) : Prop := K555.Adj u v ∧ ¬ IsEdge F u v

instance (F : List (List Vx)) : DecidableRel (CoAdj F) := fun u v => by
  unfold CoAdj; infer_instance

/-- The edge set of the complex as a number: bit `i` is set iff pair number `i` of `upairs`
(counted from 0) is an edge. -/
def edgeMask (F : List (List Vx)) : ℕ :=
  upairs.foldr (fun p acc => 2 * acc + if IsEdge F p.1 p.2 then 1 else 0) 0

/-! ### Kuratowski subdivisions from explicit data -/

/-- The edges of `K5` on the branch indices `0,…,4`. -/
def patK5 : List (ℕ × ℕ) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 4), (2, 3), (2, 4), (3, 4)]

/-- The edges of `K3,3` with sides `{0,1,2}` and `{3,4,5}`. -/
def patK33 : List (ℕ × ℕ) :=
  [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)]

/-- The inner vertices of a path (all but the first and the last). -/
def interior (p : List Vx) : List Vx := p.tail.dropLast

/-- `p` is a walk in `G`: consecutive vertices are adjacent in `G`. -/
def IsWalk (G : Vx → Vx → Prop) (p : List Vx) : Prop := ∀ e ∈ p.zip p.tail, G e.1 e.2

instance (G : Vx → Vx → Prop) [DecidableRel G] (p : List Vx) : Decidable (IsWalk G p) := by
  unfold IsWalk; infer_instance

/-- The branch vertices `b` and paths `ps` form, inside `G`, a subdivision of the graph with edge
list `pat` on the indices of `b`: the branch vertices are distinct; path number `k` has at least
two vertices, runs from `b[i]` to `b[j]` where `(i, j)` is edge number `k` of `pat`, and is a walk
in `G`; and the inner vertices of all paths are pairwise distinct and distinct from all branch
vertices (so every path is a simple path and the paths are internally disjoint). -/
def IsSubdivision (G : Vx → Vx → Prop) (pat : List (ℕ × ℕ)) (b : List Vx) (ps : List (List Vx)) :
    Prop :=
  b.Nodup ∧ ps.length = pat.length ∧
  (∀ q ∈ pat.zip ps, 2 ≤ q.2.length ∧ q.2.head? = b[q.1.1]? ∧ q.2.getLast? = b[q.1.2]? ∧
    IsWalk G q.2) ∧
  (ps.flatMap interior ++ b).Nodup

instance (G : Vx → Vx → Prop) [DecidableRel G] (pat : List (ℕ × ℕ)) (b : List Vx)
    (ps : List (List Vx)) : Decidable (IsSubdivision G pat b ps) := by
  unfold IsSubdivision; infer_instance

/-- A Kuratowski certificate: `K5` (`k5 = true`, 5 branch vertices) or `K3,3` (6 branch vertices,
sides `branch[0..2]` and `branch[3..5]`), and one path per pattern edge, in the order of `patK5`
or `patK33`. -/
structure Cert where
  k5 : Bool
  branch : List Vx
  paths : List (List Vx)
  deriving Inhabited

/-- The certificate describes a subdivision of `K5` or `K3,3` contained in `G`. -/
def Cert.Valid (G : Vx → Vx → Prop) (c : Cert) : Prop :=
  if c.k5 then c.branch.length = 5 ∧ IsSubdivision G patK5 c.branch c.paths
  else c.branch.length = 6 ∧ IsSubdivision G patK33 c.branch c.paths

instance (G : Vx → Vx → Prop) [DecidableRel G] (c : Cert) : Decidable (c.Valid G) := by
  unfold Cert.Valid; split <;> infer_instance

/-- A data record: a sheet (face list) and a certificate for the complement of its edge set. -/
structure Record where
  faces : List (List Vx)
  cert : Cert
  deriving Inhabited

/-- The record is certified: the faces form a sheet complex, all its edges join different parts,
and the complement of its edge set in `K5,5,5` contains the certified subdivision of `K5` or
`K3,3`. -/
def Certified (r : Record) : Prop :=
  SheetComplex r.faces ∧ (∀ u v : Vx, IsEdge r.faces u v → K555.Adj u v) ∧
    r.cert.Valid (CoAdj r.faces)

instance (r : Record) : Decidable (Certified r) := by unfold Certified; infer_instance

/-! ### Data format -/

/-- A vertex letter: `a` = 0, …, `o` = 14. -/
def vx? (c : Char) : Option Vx :=
  if h : c.toNat - 97 < 15 ∧ 97 ≤ c.toNat then some ⟨c.toNat - 97, h.1⟩ else none

/-- A word of vertex letters. -/
def word? (s : String) : Option (List Vx) := s.toList.mapM vx?

/-- A record line `faces|kind branch|paths`: faces separated by `,`, each a word; `kind` is `5`
(`K5`) or `3` (`K3,3`) followed by the branch word; paths separated by `,`. -/
def parseRecord (line : String) : Option Record :=
  match line.splitOn "|" with
  | [fs, br, ps] =>
    match br.toList with
    | k :: bs => do
      let faces ← (fs.splitOn ",").mapM word?
      let branch ← bs.mapM vx?
      let paths ← (ps.splitOn ",").mapM word?
      if k = '5' then some ⟨faces, ⟨true, branch, paths⟩⟩
      else if k = '3' then some ⟨faces, ⟨false, branch, paths⟩⟩ else none
    | [] => none
  | _ => none

/-- All non-empty lines of `s`, parsed; `none` if some line does not parse. -/
def parseRecords (s : String) : Option (List Record) :=
  ((s.splitOn "\n").filter fun l => decide (l ≠ "")).mapM parseRecord

/-- `true` iff the list is strictly increasing. -/
def StrictSorted : List ℕ → Bool
  | a :: b :: t => decide (a < b) && StrictSorted (b :: t)
  | _ => true

theorem strictSorted_pairwise : ∀ l : List ℕ, StrictSorted l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: t, h => by
    simp only [StrictSorted, Bool.and_eq_true, decide_eq_true_eq] at h
    have ih := strictSorted_pairwise (b :: t) h.2
    refine List.Pairwise.cons ?_ ih
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hx)

/-- A list of numbers whose sorted copy is strictly increasing has no repetition. -/
theorem nodup_of_strictSorted (l : List ℕ) (h : StrictSorted l.mergeSort = true) : l.Nodup :=
  ((strictSorted_pairwise _ h).imp ne_of_lt).perm (List.mergeSort_perm l _) (by intro x y h; exact h.symm)

/-! ### Rotation systems (for the upper bound) -/

/-- `u v` is an edge of the edge list `E` (pairs of numbers), in either direction. -/
def EAdj (E : List (ℕ × ℕ)) (u v : ℕ) : Prop := (u, v) ∈ E ∨ (v, u) ∈ E

instance (E : List (ℕ × ℕ)) (u v : ℕ) : Decidable (EAdj E u v) := by unfold EAdj; infer_instance

/-- The successor of `u` in the cyclic order `r`. -/
def cycSucc (r : List ℕ) (u : ℕ) : ℕ := r.getD ((r.idxOf u + 1) % r.length) 0

/-- The darts of a face list: the sides of all faces. -/
def darts (faces : List (List ℕ)) : List (ℕ × ℕ) := faces.flatMap sides

/-- `RotationPlanar E rot faces comps`: on the vertex set `{0,…,14}`,
1. `E` lists edges `(u, v)` with `u < v < 15`, without repetition;
2. `rot` has one entry per vertex; entry `v` lists exactly the neighbours of `v`, without repetition
   (it is read as their cyclic order around `v`);
3. every face `[v₀,…,v_(k-1)]` is non-empty and follows the face permutation
   `φ(u, v) = (v, successor of u around v)`: `vᵢ₊₂` is the successor of `vᵢ` around `vᵢ₊₁` (indices
   mod `k`); the sides of all faces are darts of `E`, pairwise distinct, and there are `2|E|` of
   them, so the faces are exactly the orbits of `φ`;
4. `comps` partitions `{0,…,14}`, every edge has both ends in one block, and every block is
   connected by the edges of `E`;
5. every block `C` with at least two vertices satisfies `|C| - E(C) + F(C) = 2`, where `E(C)` counts
   the edges inside `C` and `F(C)` the faces whose first vertex lies in `C`. -/
def RotationPlanar (E : List (ℕ × ℕ)) (rot : List (List ℕ)) (faces : List (List ℕ))
    (comps : List (List ℕ)) : Prop :=
  (E.Nodup ∧ ∀ e ∈ E, e.1 < e.2 ∧ e.2 < 15) ∧
  (rot.length = 15 ∧ ∀ v < 15, (rot.getD v []).Nodup ∧ (∀ w ∈ rot.getD v [], w < 15) ∧
    ∀ w < 15, (w ∈ rot.getD v [] ↔ EAdj E v w)) ∧
  ((∀ f ∈ faces, f ≠ [] ∧
      ∀ q ∈ (sides f).zip (f.rotate 2), q.2 = cycSucc (rot.getD q.1.2 []) q.1.1) ∧
    (∀ d ∈ darts faces, EAdj E d.1 d.2) ∧ (darts faces).Nodup ∧
    (darts faces).length = 2 * E.length) ∧
  ((comps.flatten.Nodup ∧ comps.flatten.length = 15 ∧ ∀ x ∈ comps.flatten, x < 15) ∧
    (∀ e ∈ E, ∃ c ∈ comps, e.1 ∈ c ∧ e.2 ∈ c) ∧
    (∀ c ∈ comps, SubList c (reach (List.range 15) E 15 [c.headD 0]))) ∧
  ∀ c ∈ comps, 2 ≤ c.length →
    (c.length : ℤ) - (E.filter fun e => decide (e.1 ∈ c)).length +
      (faces.filter fun f => decide (f.headD 0 ∈ c)).length = 2

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 0 in
instance (E : List (ℕ × ℕ)) (rot : List (List ℕ)) (faces : List (List ℕ)) (comps : List (List ℕ)) :
    Decidable (RotationPlanar E rot faces comps) := by unfold RotationPlanar; infer_instance
-- END COMMON

/-! ## Basic facts and controls -/

theorem upairs_length : upairs.length = 105 := by decide +kernel

/-- `K5,5,5` has 75 edges. -/
theorem K555_edges : (upairs.filter fun p => decide (K555.Adj p.1 p.2)).length = 75 := by decide +kernel

/-- control: `K3,3` on `{0,1,2} × {5,6,7}` with direct edges is a subdivision inside `K5,5,5` -/
theorem control_K33_direct :
    Cert.Valid K555.Adj ⟨false, [0, 1, 2, 5, 6, 7],
      [[0, 5], [0, 6], [0, 7], [1, 5], [1, 6], [1, 7], [2, 5], [2, 6], [2, 7]]⟩ := by decide +kernel

/-- control: `K5` subdivided (vertices 0,5,10,1,6 as branch vertices; the edges `0 1` and `5 6`
inside a part are replaced by paths through 11 and 12) is accepted -/
theorem control_K5_subdivided :
    Cert.Valid K555.Adj ⟨true, [0, 5, 10, 1, 6],
      [[0, 5], [0, 10], [0, 11, 1], [0, 6], [5, 10], [5, 1], [5, 12, 6], [10, 1], [10, 6],
        [1, 6]]⟩ := by decide +kernel

/-- control: a path along a non-edge (0 and 1 lie in one part) is rejected -/
theorem control_nonedge :
    ¬ Cert.Valid K555.Adj ⟨true, [0, 5, 10, 1, 6],
      [[0, 5], [0, 10], [0, 1], [0, 6], [5, 10], [5, 1], [5, 12, 6], [10, 1], [10, 6],
        [1, 6]]⟩ := by decide +kernel

/-- control: two paths through the same inner vertex 11 are rejected -/
theorem control_shared_inner :
    ¬ Cert.Valid K555.Adj ⟨true, [0, 5, 10, 1, 6],
      [[0, 5], [0, 10], [0, 11, 1], [0, 6], [5, 10], [5, 1], [5, 11, 6], [10, 1], [10, 6],
        [1, 6]]⟩ := by decide +kernel

/-- control: a path ending at the wrong branch vertex is rejected -/
theorem control_wrong_end :
    ¬ Cert.Valid K555.Adj ⟨false, [0, 1, 2, 5, 6, 7],
      [[0, 5], [0, 6], [0, 7], [1, 5], [1, 6], [1, 7], [2, 5], [2, 6], [2, 5]]⟩ := by decide +kernel

/-- control: a path through a branch vertex is rejected -/
theorem control_through_branch :
    ¬ Cert.Valid K555.Adj ⟨false, [0, 1, 2, 5, 6, 7],
      [[0, 5], [0, 6], [0, 7], [1, 5], [1, 6], [1, 7], [2, 5], [2, 6], [2, 10, 0, 11, 7]]⟩ := by
  decide +kernel

end JM04

#print axioms JM04.upairs_length
#print axioms JM04.K555_edges
#print axioms JM04.nodup_of_strictSorted
#print axioms JM04.control_K33_direct
#print axioms JM04.control_K5_subdivided
#print axioms JM04.control_nonedge
#print axioms JM04.control_shared_inner
#print axioms JM04.control_wrong_end
#print axioms JM04.control_through_branch
