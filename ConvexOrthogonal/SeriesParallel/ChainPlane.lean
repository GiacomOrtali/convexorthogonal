import ConvexOrthogonal.SeriesParallel.QShape
import ConvexOrthogonal.SeriesParallel.CutRotation

/-! §4.2, le:23. A nonempty edge sequence, with the orientations in
which the left side is traversed, gives a plane chain. Its two end
vertices have degree one. At every joint the twin of the arriving dart
and the outgoing dart form the complete vertex. The order of listing
vertices or edges in a plane instance can be chosen independently. -/

namespace ConvexOrthogonal.Chain
variable {E : Type}

/-- Name the left side v → u. The right side will run from u to v. -/
structure Path (E : Type) where
  left : Side E
  distinct : (left.darts.map Prod.fst).Nodup

namespace Path
variable {G : Plane E}

def opposite (a : Side E) : Side E :=
  let v := (a.darts.map Dart.twin).reverse
  ⟨v.head (by simp [v,Side.darts]),v.tail⟩

theorem opposite_darts (a : Side E) :
    (opposite a).darts = (a.darts.map Dart.twin).reverse :=
  List.cons_head_tail _

theorem opposite_step (x y : Dart E) (ds : List (Dart E)) :
    (opposite ⟨x,y :: ds⟩).start = (opposite ⟨y,ds⟩).start ∧
    (opposite ⟨x,y :: ds⟩).rest = (opposite ⟨y,ds⟩).rest ++ [x.twin] := by
  apply List.cons.inj
  change (opposite ⟨x,y :: ds⟩).darts = (opposite ⟨y,ds⟩).darts ++ [x.twin]
  rw [opposite_darts,opposite_darts]
  simp [Side.darts]

def joints (x : Dart E) : List (Dart E) → List (List (Dart E))
  | [] => []
  | y :: ds => [y,x.twin] :: joints y ds

def right (c : Path E) := opposite c.left
def middle (c : Path E) := joints c.left.start c.left.rest

def graph (c : Path E) : Plane E where
  edges := c.left.darts.map Prod.fst
  vertices := [c.right.start] :: [c.left.start] :: c.middle
  inner := []
  outer := c.right.darts ++ c.left.darts

/-- An arbitrary listing of these incidence blocks. The two darts at
each joint are recorded in the order (outgoing, reverse of incoming). -/
structure Lists (c : Path E) (G : Plane E) : Prop where
  edges : G.edges.Perm c.graph.edges
  vertices : G.vertices.Perm c.graph.vertices
  inner : G.inner = []
  outer : G.outer = c.graph.outer

variable {c : Path E}

theorem lists (c : Path E) : c.Lists c.graph := ⟨.refl _,.refl _,rfl,rfl⟩

theorem joints_length (x : Dart E) (ds : List (Dart E)) :
    (joints x ds).length = ds.length := by
  induction ds generalizing x with
  | nil => rfl
  | cons y ds ih => simp [joints,ih]

theorem joints_perm (x : Dart E) (ds : List (Dart E)) :
    (joints x ds).flatten.Perm (ds ++ (opposite ⟨x,ds⟩).rest) := by
  induction ds generalizing x with
  | nil => exact .nil
  | cons y ds ih =>
    rw [joints,List.flatten_cons,(opposite_step x y ds).2]
    have h := (List.Perm.cons x.twin (ih y)).trans
      (List.perm_append_comm (l₁ := [x.twin]))
    change (y :: x.twin :: (joints y ds).flatten).Perm
      (y :: (ds ++ ((opposite ⟨y,ds⟩).rest ++ [x.twin])))
    rw [← List.append_assoc]
    exact .cons _ h

theorem vertex_perm (c : Path E) : c.graph.vertices.flatten.Perm c.graph.outer := by
  have pm : c.middle.flatten.Perm (c.right.rest ++ c.left.rest) :=
    (joints_perm c.left.start c.left.rest).trans List.perm_append_comm
  exact List.Perm.cons _ ((List.Perm.cons _ pm).trans List.perm_middle.symm)

private theorem edge_perm (ds : List (Dart E)) :
    ((ds.map Dart.twin).reverse ++ ds).Perm (Plane.darts (ds.map Prod.fst)) := by
  induction ds with
  | nil => exact .nil
  | cons d ds ih =>
    rw [List.map_cons,List.reverse_cons,List.append_assoc]
    have h : [d.twin,d].Perm (Plane.darts [d.1]) :=
      (.swap _ _ _ : [d.twin,d].Perm [d,d.twin]).trans (Q.partitions d).walks
    have e : Plane.darts ((d :: ds).map Prod.fst) =
        Plane.darts [d.1] ++ Plane.darts (ds.map Prod.fst) := rfl
    rw [e]
    have k := (List.perm_append_comm (l₁ := (ds.map Dart.twin).reverse)
      (l₂ := [d.twin,d])).append_right ds
    exact (by simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using k.trans (by rw [List.append_assoc]; exact h.append ih))

theorem Lists.partition (h : c.Lists G) : G.Partitions := by
  have hh : c.graph.outer.Perm (Plane.darts G.edges) := by
    change (c.right.darts ++ c.left.darts).Perm _
    rw [right,opposite_darts]
    exact (edge_perm _).trans (h.edges.symm.flatMap (fun _ _ => .refl _))
  refine ⟨h.edges.symm.nodup c.distinct,h.vertices.flatten.trans (c.vertex_perm.trans hh),?_⟩
  simpa only [h.outer,h.inner,List.flatten_cons,List.flatten_nil,List.append_nil] using hh

theorem Lists.euler (h : c.Lists G) :
    G.vertices.length + G.inner.length = G.edges.length + 1 := by
  rw [h.vertices.length_eq,h.edges.length_eq,h.inner]
  simp [graph,middle,joints_length,Side.darts]

theorem Lists.nodup (h : c.Lists G) : (c.right.darts ++ c.left.darts).Nodup := by
  have hn := h.partition.outer_nodup
  rw [h.outer] at hn
  exact hn

theorem Lists.vertex (h : c.Lists G) {l : List (Dart E)} :
    l ∈ G.vertices ↔ l = [c.right.start] ∨ l = [c.left.start] ∨ l ∈ c.middle := by
  rw [h.vertices.mem_iff]
  simp [graph]

/-- On one edge the construction agrees with the real-edge plane
including the cut of its outer walk, for either dart orientation. -/
def edge (d : Dart E) : Path E := ⟨⟨d.twin,[]⟩,by simp [Side.darts]⟩

theorem edge_graph (d : Dart E) : (edge d).graph = Q.graph d := by
  rcases d with ⟨_,b⟩
  cases b <;> rfl

end Path
end ConvexOrthogonal.Chain
