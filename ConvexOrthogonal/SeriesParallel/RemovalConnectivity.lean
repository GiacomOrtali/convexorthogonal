import ConvexOrthogonal.SeriesParallel.RemovalRotation
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-! §4.4. The real edge joins the two existing pole vertices. Deleting it
preserves connectivity because its other facial route remains in the graph.
The arguments also apply when the complement consists of a single edge. -/
namespace ConvexOrthogonal.Plane
variable {E : Type} {G : Plane E} {d x y : Dart E}

private theorem along_face {l : List (Dart E)} (hp : G.Partitions)
    (hf : G.FollowsRotation) (hl : l ∈ G.outer :: G.inner)
    (hs : List.IsInfix [x,y] l) : Relation.EqvGen G.DartStep x y := by
  obtain ⟨i,j,e⟩ := hs
  have step : CyclicNext l x y := ⟨i,y::j,by simp [← e],rfl⟩
  have hm : x ∈ l := by simp [← e]
  have he := (mem_darts x _).mp (hp.walks.mem_iff.mp (List.mem_flatten.mpr ⟨l,hl,hm⟩))
  obtain ⟨v,hv,h⟩ := hf _ hl _ _ step
  have hy : y ∈ v := by
    obtain ⟨_,_,eq,_⟩ := h.reverse
    rw [← List.mem_reverse,eq]
    simp
  have hx : x.twin ∈ v := by obtain ⟨_,_,rfl,_⟩ := h; simp
  exact .trans _ _ _ (.rel _ _ (.inr ⟨he,rfl⟩)) (.rel _ _ (.inl ⟨_,hv,hx,hy⟩))

theorem face_connected {l : List (Dart E)} (hp : G.Partitions)
    (hf : G.FollowsRotation) (hl : l ∈ G.outer :: G.inner)
    (hx : x ∈ l) (hy : y ∈ l) : Relation.EqvGen G.DartStep x y := by
  have reach {z : Dart E} {xs : List (Dart E)} (sub : List.IsInfix (z::xs) l) :
      ∀ a ∈ z::xs, Relation.EqvGen G.DartStep z a := by
    induction xs generalizing z with
    | nil =>
      intro a ha
      rw [List.mem_singleton.mp ha]
      exact .refl _
    | cons w xs ih =>
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact .refl _
      · exact .trans _ _ _ (along_face hp hf hl ((show List.IsInfix [z,w] _ from
          ⟨[],xs,rfl⟩).trans sub)) (ih ((show List.IsInfix (w::xs) _ from
          ⟨[z],[],by simp⟩).trans sub) a ha)
  cases l with
  | nil => contradiction
  | cons z zs =>
    have h := reach (z:=z) (xs:=zs) (by exact ⟨[],[],by simp⟩)
    exact .trans _ _ _ (.symm _ _ (h x hx)) (h y hy)

namespace Removal
variable (r : Removal G d)

private theorem subset_vertex {w} (hw : w ∈ r.graph.vertices) :
    ∃ t ∈ G.vertices, w ⊆ t := by
  rcases List.mem_cons.mp hw with rfl | hw
  · exact ⟨_,r.vs.mem_iff.mpr List.mem_cons_self,fun _ h =>
      r.atU.perm.mem_iff.mpr (List.mem_cons_of_mem _ h)⟩
  rcases List.mem_cons.mp hw with rfl | hw
  · exact ⟨_,r.vs.mem_iff.mpr (by simp),fun _ h =>
      r.atV.perm.mem_iff.mpr (List.mem_cons_of_mem _ h)⟩
  exact ⟨w,r.vs.mem_iff.mpr (by simp [hw]),fun _ h => h⟩

private theorem lift_path (h : Relation.EqvGen r.graph.DartStep x y) :
    Relation.EqvGen G.DartStep x y := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih hk => exact .trans _ _ _ ih hk
  | rel i j step =>
    apply Relation.EqvGen.rel
    rcases step with ⟨w,hw,hi,hj⟩ | ⟨he,hj⟩
    · obtain ⟨_,ht,sub⟩ := r.subset_vertex hw
      exact .inl ⟨_,ht,sub hi,sub hj⟩
    · exact .inr ⟨r.es.mem_iff.mpr (List.mem_cons_of_mem _ he),hj⟩

private theorem endpoints {x : Dart E} (h : x.1 = d.1) : x = d ∨ x = d.twin := by
  obtain ⟨i,j⟩ := x
  obtain ⟨k,b⟩ := d
  change i = k at h
  subst i
  cases j <;> cases b <;> simp [Dart.twin]

theorem insert_connected (hp : r.graph.Partitions) (hc : r.graph.DartConnected) :
    G.DartConnected := by
  have reach (x) (hx : x ∈ darts G.edges) :
      ∃ z ∈ darts r.graph.edges, Relation.EqvGen G.DartStep x z := by
    rcases List.mem_cons.mp (r.es.mem_iff.mp ((mem_darts _ _).mp hx)) with h | h
    · rcases endpoints h with he | he <;> subst x
      · exact ⟨r.L.start,hp.vertices.mem_iff.mp (by simp [graph]),
          .rel _ _ (.inl ⟨_,r.vs.mem_iff.mpr (by simp),r.atV.mem,r.atV.perm.mem_iff.mpr (by simp)⟩)⟩
      · exact ⟨r.R.start,hp.vertices.mem_iff.mp (by simp [graph]),
          .rel _ _ (.inl ⟨_,r.vs.mem_iff.mpr (by simp),r.atU.mem,r.atU.perm.mem_iff.mpr (by simp)⟩)⟩
    · exact ⟨x,(mem_darts _ _).mpr h,.refl _⟩
  intro x hx y hy
  obtain ⟨a,ha,pa⟩ := reach x hx
  obtain ⟨b,hb,pb⟩ := reach y hy
  exact .trans _ _ _ pa (.trans _ _ _ (r.lift_path (hc a ha b hb)) (.symm _ _ pb))

section
variable [DecidableEq E]

private def pin (x : Dart E) := if x = d then r.L.start else
  if x = d.twin then r.R.start else x

private theorem pin_mem (hp : G.Partitions) (he : x.1 ∈ r.edges) : r.pin x = x := by
  have h := r.edge_ne hp he
  have a : x ≠ d := fun e => h (congrArg Prod.fst e)
  have b : x ≠ d.twin := fun e => by subst x; exact h rfl
  simp [pin,a,b]

private theorem pin_vertex (hp : G.Partitions) {w} (hw : w ∈ G.vertices) :
    ∃ t ∈ r.graph.vertices, ∀ i ∈ w, r.pin i ∈ t := by
  have keep {t} (ht : t ∈ r.graph.vertices) (x) (hx : x ∈ t) : r.pin x ∈ t := by
    have mem := (r.partitions hp).vertices.mem_iff.mp (List.mem_flatten.mpr ⟨t,ht,hx⟩)
    rwa [r.pin_mem hp ((mem_darts _ _).mp mem)]
  rcases List.mem_cons.mp (r.vs.mem_iff.mp hw) with rfl | h
  · refine ⟨_,List.mem_cons_self,fun i hi => ?_⟩
    rcases List.mem_cons.mp (r.atU.perm.mem_iff.mp hi) with rfl | h
    · have h : d.twin ≠ d := by obtain ⟨_,b⟩ := d; cases b <;> simp [Dart.twin]
      simp [pin,h]
    · exact keep List.mem_cons_self _ h
  rcases List.mem_cons.mp h with rfl | h
  · refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,fun i hi => ?_⟩
    rcases List.mem_cons.mp (r.atV.perm.mem_iff.mp hi) with rfl | h
    · simp [pin]
    · exact keep (List.mem_cons_of_mem _ List.mem_cons_self) _ h
  · exact ⟨w,by simp [graph,h],keep (by simp [graph,h])⟩

private theorem project (hp : G.Partitions) (hf : r.graph.FollowsRotation)
    (h : Relation.EqvGen G.DartStep x y) :
    Relation.EqvGen r.graph.DartStep (r.pin x) (r.pin y) := by
  induction h with
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih hk => exact .trans _ _ _ ih hk
  | rel i j step =>
    rcases step with ⟨w,hw,hi,hj⟩ | ⟨he,rfl⟩
    · obtain ⟨_,ht,sub⟩ := r.pin_vertex hp hw
      exact .rel _ _ (.inl ⟨_,ht,sub i hi,sub j hj⟩)
    rcases List.mem_cons.mp (r.es.mem_iff.mp he) with h | h
    · have hl : r.L.start ∈ r.graph.outer := by simp [graph,Side.darts]
      have hr : r.R.start ∈ r.graph.outer := by simp [graph,Side.darts]
      have link := face_connected (r.partitions hp) hf List.mem_cons_self hl hr
      have ne : d.twin ≠ d := by obtain ⟨_,b⟩ := d; cases b <;> simp [Dart.twin]
      have hh : d.twin.twin = d := by simp [Dart.twin]
      rcases endpoints h with eq | eq <;> subst i
      · simpa only [pin,ite_true,ite_eq_right ne] using link
      · rw [hh]
        simpa only [pin,ite_true,ite_eq_right ne] using Relation.EqvGen.symm _ _ link
    · rw [r.pin_mem hp h,r.pin_mem (x:=i.twin) hp h]
      exact .rel _ _ (.inr ⟨h,rfl⟩)

end

theorem connected_iff (hp : G.Partitions) (hf : G.FollowsRotation) :
    G.DartConnected ↔ r.graph.DartConnected := by
  classical
  refine ⟨?_,r.insert_connected (r.partitions hp)⟩
  have sub (x) (hx : x ∈ darts r.graph.edges) : x ∈ darts G.edges :=
    (mem_darts _ _).mpr (r.es.mem_iff.mpr (List.mem_cons_of_mem _ ((mem_darts _ _).mp hx)))
  intro h x hx y hy
  have path := r.project hp ((r.rotation_iff hp).mp hf) (h x (sub x hx) y (sub y hy))
  rwa [r.pin_mem hp ((mem_darts _ _).mp hx),r.pin_mem hp ((mem_darts _ _).mp hy)] at path

end Removal
end ConvexOrthogonal.Plane
