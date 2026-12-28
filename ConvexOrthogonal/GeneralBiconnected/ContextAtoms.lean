import ConvexOrthogonal.GeneralBiconnected.ContextReplacement
import ConvexOrthogonal.GeneralBiconnected.BoundaryObservation

/-! §4 le:21(b). Decompose the complement of the marked piece into
real one-edge components. The two sides of each singleton receive
their types from the given embedding. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane
variable {E : Type} {G H : Plane E} {s : Shape E}

structure Drawing (G : Plane E) (s : Shape E) : Prop where
  part : G.Partitions
  complete : ∀ i, i ∈ G.edges
  order : G.FollowsRotation
  simple : ∀ f ∈ G.outer :: G.inner, G.SimpleFace f
  separate : ∀ x ∈ G.outer, x.twin ∉ G.outer
  good : G.Convex s

theorem drawing (g : H.Input) (e : H.Embeds G) (h : G.Convex s) : Drawing G s :=
  ⟨e.part,fun i => e.edges.mem_iff.mpr (g.allEdges i),e.rot,e.faces,g.family.separate _ e,h⟩

namespace Drawing
variable (D : Drawing G s)

private theorem side_ok {f} {t : PathType} {d : Dart E} (m : d ∈ f)
    (h : Join.Closed t (s.boundary f)) :
    Admissible t ((Side.mk d []).word s) := by
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp m
  have seg : CyclicFactor (Side.mk d []).darts f :=
    ⟨[],f,rfl,by rw [List.append_nil]; exact ⟨a,b,by simp [e,Side.darts]⟩⟩
  exact (Side.inherit_cyclic seg (z:=s) ⟨fun _ _ => rfl,fun _ _ => rfl⟩ h.2 h.1).2.1

include D in
theorem inner_side {d : Dart E} (m : d ∉ G.outer) :
    Admissible .I ((Side.mk d []).word s) := by
  have present := D.part.walks.mem_iff.mpr ((mem_darts d _).mpr (D.complete _))
  rw [List.flatten_cons] at present
  obtain ⟨f,hf,hit⟩ := List.mem_flatten.mp ((List.mem_append.mp present).resolve_left m)
  exact side_ok hit (D.good.2 (.I,f) (List.mem_cons_of_mem _ (List.mem_map_of_mem hf)))

include D in
theorem outer_side {d : Dart E} (m : d ∈ G.outer) :
    Admissible .O ((Side.mk d []).word s) :=
  side_ok m (D.good.2 (.O,G.outer) List.mem_cons_self)

open Classical in
noncomputable def tag (G : Plane E) (d : Dart E) : PairType :=
  if d ∈ G.outer then .IO else if d.twin ∈ G.outer then .OI else .II

include D in
theorem single (d : Dart E) :
    Admissible (tag G d).left ((Side.mk d.twin []).word s) ∧
    Admissible (tag G d).right ((Side.mk d []).word s) := by
  classical
  unfold tag
  split
  next h => exact ⟨D.inner_side (D.separate _ h),D.outer_side h⟩
  next h =>
    split
    next t => exact ⟨D.outer_side t,D.inner_side h⟩
    next t => exact ⟨D.inner_side t,D.inner_side h⟩

noncomputable def atom (D : Drawing G s) (d : Dart E) : PartialShape (Q.graph d) where
  shape := s
  angle _ := 4
  left := ⟨d.twin,[]⟩
  right := ⟨d,[]⟩
  kind := tag G d
  partition := Q.partitions d
  euler := rfl
  sectors := by
    intro l hl
    simp [Q.graph] at hl
    rcases hl with rfl | rfl <;> rfl
  sizes := by simp
  internal := by simp [Q.graph]
  cut := rfl
  left_measured := by simp [Side.measured]
  right_measured := by simp [Side.measured]
  left_ok := (D.single d).1
  right_ok := (D.single d).2

def atomBranch (d : Dart E) : Parallel.Branch (Q.graph d) where
  left := ⟨d.twin,[]⟩
  right := ⟨d,[]⟩
  U := ⟨⟨d.twin,[]⟩,⟨d,[]⟩,d,[],[],[d],[[d.twin]],
    rfl,.refl _,.inr rfl,rfl,Q.partitions _,rfl⟩
  V := ⟨⟨d.twin,[]⟩,⟨d,[]⟩,d.twin,[],[],[d.twin],[[d]],
    rfl,.swap _ _ _,.inl rfl,rfl,Q.partitions _,rfl⟩
  startU := rfl
  startV := rfl
  leftU := rfl
  rightU := rfl
  leftV := rfl
  rightV := rfl
  others := []
  split := .refl _

end Drawing
end ConvexOrthogonal.Oracle.Seam
