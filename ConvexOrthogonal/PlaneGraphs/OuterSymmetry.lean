import ConvexOrthogonal.PlaneGraphs.OuterChoice

/-!
# §3.4, co:14. Reflection and relabelling

A walk alternates between a sector and a directed edge. Reflection reverses
this alternating cyclic list. It therefore changes *which* sector is paired
with a given edge, even if the labels of the edges are left unchanged.
The topological uniqueness theorem (Whitney on the underlying simple graph,
plus the order of parallel copies) is an explicit hypothesis below. The
symmetry data are purely combinatorial, independent of all angles and bends.
-/
namespace ConvexOrthogonal.Plane.Outer
variable {E : Type}

private theorem reverse_pair (c : Letter) (w : Word) :
    NoPair c w.reverse ↔ NoPair c w := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    rw [List.reverse_cons,noPair_append,ih,noPair_cons c x w]
    have hn : NoPair c [x] := by simp [NoPair,pairs,joinCount]
    simp only [hn, true_and, List.getLast?_reverse, List.head?_cons, ne_eq, Option.some.injEq]
    grind

theorem reverse_cyclic (c : Letter) (w : Word) :
    CyclicNoPair c w.reverse ↔ CyclicNoPair c w := by
  rw [cyclicNoPair_iff,cyclicNoPair_iff,reverse_pair,List.getLast?_reverse,List.head?_reverse]
  grind

/-- Left summand for sectors, right summand for edge traversals. -/
abbrev Item (E : Type) := Dart E ⊕ Dart E

def items (l : List (Dart E)) : List (Item E) := l.flatMap fun d => [.inl d, .inr d]

def read (s : Shape E) : Item E → Word
  | .inl d => (s.sector d).toList
  | .inr d => s.turns d

theorem read_items (s : Shape E) (l : List (Dart E)) :
    (items l).flatMap (read s) = s.boundary l := by
  induction l <;> simp_all [items, read, Shape.boundary, Shape.chunk, List.append_assoc]

def order {A : Type} (mirror : Bool) (l : List A) : List A :=
  if mirror then l.reverse else l

/-- Maps taking an incidence in a selected trial to the original embedding.
The orientation bit allows renumbering of darts independently on each edge. -/
structure Renaming (E : Type) where
  edge : E → E
  direction : E → Bool
  corner : Dart E → Dart E
  mirror : Bool

namespace Renaming
variable (r : Renaming E)

def dart (d : Dart E) : Dart E := (r.edge d.1,d.2 ^^ r.direction d.1)

def item : Item E → Item E := Sum.map r.corner r.dart

/-- In a mirror image the letters of each edge are read backwards. The
change of traversal direction and reflection cancel the two sign changes. -/
def pull (s : Shape E) : Shape E :=
  ⟨s.sector ∘ r.corner,fun e => order r.mirror (s.turns (r.edge e, r.direction e))⟩

theorem read_pull (s : Shape E) (a : Item E) :
    read (r.pull s) a = order r.mirror (read s (r.item a)) := by
  rcases a with d | ⟨e,b⟩
  · cases hm : r.mirror <;> cases hs : s.sector (r.corner d) <;>
      simp [pull,read,item,order,hm,hs]
  · cases b <;> cases hd : r.direction e <;> cases hm : r.mirror <;>
      simp [read,pull,item,dart,Shape.turns,order,hd,hm,bar,List.map_reverse,Function.comp_def]

/-- Equality as cyclic lists, allowing for the chosen cut in each walk. -/
def Walk (u v : List (Dart E)) : Prop :=
  ∃ a b, (items u).map r.item = a ++ b ∧ order r.mirror (items v) = b ++ a

private theorem read_order (s : Shape E) (l : List (Item E)) :
    (order r.mirror l).flatMap (order r.mirror ∘ read s) =
      order r.mirror (l.flatMap (read s)) := by
  cases hm : r.mirror <;>
    simp [order, Function.comp_def, List.reverse_flatMap]

theorem walk_word {u v : List (Dart E)} (h : r.Walk u v)
    (s : Shape E) (t : PathType) (test : Bool) :
    t.faceWord ((r.pull s).boundary u) test ↔ t.faceWord (s.boundary v) test := by
  obtain ⟨a,b,hu,hv⟩ := h
  let f := order r.mirror ∘ read s
  have eq : (r.pull s).boundary u = a.flatMap f ++ b.flatMap f := by
    rw [← read_items, ← List.flatMap_append, ← hu, List.flatMap_map]
    exact congrArg (fun g => (items u).flatMap g) (funext (r.read_pull s))
  have eq' : order r.mirror (s.boundary v) = b.flatMap f ++ a.flatMap f := by
    rw [← read_items, ← read_order, hv, List.flatMap_append]
  have rev : t.faceWord (order r.mirror (s.boundary v)) test ↔ t.faceWord (s.boundary v) test := by
    cases hm : r.mirror <;> simp [order, PathType.faceWord, reverse_cyclic]
  rw [← rev,eq,eq']
  unfold PathType.faceWord
  rw [rot_append,rot_append,Int.add_comm,cyclicNoPair_rotate]

/-- The order on the sectors at a vertex is irrelevant for the sum.
The facial walks retain their full cyclic order, up to reflection. -/
structure Matches (H G : Plane E) : Prop where
  edges : (H.edges.map r.edge).Perm G.edges
  vertices : ∀ l ∈ H.vertices, ∃ v ∈ G.vertices, (l.map r.corner).Perm v
  faces : ∀ q ∈ H.faces, ∃ l, (q.1,l) ∈ G.faces ∧ r.Walk q.2 l

private theorem sum_nat {u v : List Nat} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h k => exact h.trans k

private theorem sum_int {u v : List Int} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h k => exact h.trans k

variable {H G : Plane E} {r : Renaming E}

theorem Matches.cost (h : r.Matches H G) (s : Shape E) :
    H.cost (r.pull s) = G.cost s := by
  have len (e) : ((r.pull s).bends e).length = (s.bends (r.edge e)).length := by
    simp [pull,order,Shape.turns]
    split <;> split <;> simp
  unfold Plane.cost
  rw [← sum_nat (h.edges.map (fun e => (s.bends e).length)),List.map_map]
  exact congrArg List.sum (List.map_inj_left.mpr fun e _ => len e)

theorem Matches.convex (h : r.Matches H G) {s} {test} (hs : G.Convex s test) :
    H.Convex (r.pull s) test := by
  constructor
  · intro l hl
    obtain ⟨v,hv,perm⟩ := h.vertices l hl
    have eq := sum_int (perm.map (sectorSize ∘ s.sector))
    rw [List.map_map] at eq
    exact eq.trans (hs.1 v hv)
  · intro q hq
    obtain ⟨l,hl,w⟩ := h.faces q hq
    exact (r.walk_word w s q.1 test).mpr (hs.2 _ hl)

end Renaming

variable [DecidableEq E] {G : Plane E} {test : Bool} {solve : Solver E}

/-- The geometric input for the triconnected case. `family` can encode
planar embeddings of a fixed graph. Every embedding has a representative in
the trials, up to reflection, cuts, and the order and names of parallel edges. -/
structure RotationCoverage (G : Plane E) (family : Plane E → Prop) : Prop where
  sound : ∀ l ∈ G.outer :: G.inner, family (G.atFace l)
  covers : ∀ H, family H → ∃ l ∈ G.outer :: G.inner, ∃ r : Renaming E,
    r.Matches (G.atFace l) H

/-- A representation exported with the entire plane instance. -/
def exportChoice (G : Plane E) (solve : Solver E) : Option (Plane E × Shape E) :=
  (choose G solve).map fun x => (G.atFace x.1,x.2)

theorem co_14_all_embeddings (h : G.Partitions) (deg : ∀ v ∈ G.vertices, 2 ≤ v.length)
    (sep : G.SeparateSides) (hs : SolverSpec G test solve)
    {family : Plane E → Prop} (cov : RotationCoverage G family) :
    Answers (fun x : Plane E × Shape E => family x.1 ∧ x.1.Convex x.2 test)
      (fun x => (x.1.cost x.2 : Int)) (exportChoice G solve) := by
  have ans := co_14 h deg sep hs
  unfold exportChoice
  generalize choose G solve = z at ans ⊢
  cases ans with
  | none absent =>
    apply Answers.none
    rintro ⟨H,s⟩ ⟨hh,hv⟩
    obtain ⟨l,hl,r,hm⟩ := cov.covers H hh
    exact absent (l,r.pull s) ⟨hl,hm.convex hv⟩
  | some x hx least =>
    apply Answers.some
    · exact ⟨cov.sound x.1 hx.1,hx.2⟩
    · rintro ⟨H,s⟩ ⟨hh,hv⟩
      obtain ⟨l,hl,r,hm⟩ := cov.covers H hh
      change (G.cost x.2 : Int) ≤ (H.cost s : Int)
      rw [← hm.cost s]
      exact least (l,r.pull s) ⟨hl,hm.convex hv⟩

end ConvexOrthogonal.Plane.Outer
