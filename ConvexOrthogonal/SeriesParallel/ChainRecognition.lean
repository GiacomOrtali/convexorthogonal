import ConvexOrthogonal.SeriesParallel.ChainReverse

/-! §4.1 and §5.2. The unique outer walk determines the vertex rows
up to a change of cyclic cut. Recover a named chain directly from a
regular plane child and transfer arbitrary assignments in both directions. -/

namespace ConvexOrthogonal.Chain
open Plane Plane.Outer
variable {E : Type} {G H : Plane E} {l r : Side E}

namespace OneFace

theorem distinct (h : OneFace G l r) : (l.darts.map Prod.fst).Nodup := by
  have hn := h.hp.outer_nodup
  rw [h.cut] at hn
  obtain ⟨_,nd,sep⟩ := List.nodup_append.mp hn
  apply nd.map_on
  intro x hx y hy e
  have no : x.twin ≠ y := by
    apply sep _ _ _ hy
    rw [h.opposite,Path.opposite_darts,List.mem_reverse]
    exact List.mem_map_of_mem hx
  rcases x with ⟨a,i⟩
  rcases y with ⟨b,j⟩
  change a = b at e
  subst b
  cases i <;> cases j <;> first | rfl | exact False.elim (no rfl)

def path (h : OneFace G l r) : Path E := ⟨l,h.distinct⟩

theorem right (h : OneFace G l r) : r = h.path.right := h.opposite

theorem face_eq (h : OneFace G l r) : G.outer = h.path.graph.outer := by
  exact h.cut.trans (congrArg (fun x : Side E => x.darts ++ l.darts) h.right)

theorem edges (h : OneFace G l r) : G.edges.Perm h.path.graph.edges := by
  have k : OneFace h.path.graph h.path.left h.path.right :=
    ⟨h.path.lists.partition,h.path.lists.follows,rfl,rfl,h.path.lists.regular⟩
  have pm := h.walks
  rw [h.face_eq] at pm
  have he := pm.symm.trans k.walks
  apply (List.perm_ext_iff_of_nodup h.hp.unique k.hp.unique).mpr
  exact fun e => (Plane.mem_darts (e,false) G.edges).symm.trans
    (he.mem_iff.trans (Plane.mem_darts (e,false) h.path.graph.edges))


private theorem vertex_nodup (hp : G.Partitions) {a} (ha : a ∈ G.vertices) : a.Nodup := by
  obtain ⟨i,j,e⟩ := List.mem_iff_append.mp ha
  have hn := hp.vertices.symm.nodup (darts_nodup _ hp.unique)
  rw [e,List.flatten_append,List.flatten_cons] at hn
  exact (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1

private theorem coincide {l' r' : Side E} (h : OneFace G l r) (k : OneFace H l' r')
    (e : G.outer = H.outer) (empty : ∀ a ∈ G.vertices, a ≠ [])
    (a) (ha : a ∈ G.vertices) : ∃ b ∈ H.vertices, a.IsRotated b := by
  classical
  have shared {x} (hx : x ∈ a) : x ∈ darts H.edges := by
    have hm := h.walks.mem_iff.mpr (h.hp.vertices.mem_iff.mp
      (List.mem_flatten.mpr ⟨a,ha,hx⟩))
    exact k.walks.mem_iff.mp (e ▸ hm)
  have hc : Cycle (rotation H) a := by
    apply cycle_of_next
    intro x y st
    have hx : x ∈ a := by obtain ⟨_,_,eq,_⟩ := st; simp [eq]
    have hm : x.twin ∈ H.outer := k.walks.mem_iff.mpr
      ((mem_darts x.twin _).mpr ((mem_darts x _).mp (shared hx)))
    obtain ⟨z,_,step⟩ := Route.next_exists hm
    have hit := h.follows _ List.mem_cons_self _ _ (e ▸ step)
    have old : G.Successor x.twin y := ⟨a,ha,by simpa [Dart.twin] using st⟩
    have eq := h.hp.successor_unique hit old
    have val := (face_cycle k.hp k.follows List.mem_cons_self).next step
    simpa [Dart.twin] using val.trans eq
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (empty a ha)
  obtain ⟨b,hb,hy⟩ := List.mem_flatten.mp (k.hp.vertices.mem_iff.mpr (shared hx))
  exact ⟨b,hb,hc.intersect (vertex_cycle k.hp hb) (vertex_nodup h.hp ha)
    (vertex_nodup k.hp hb) hx hy⟩

theorem same (h : OneFace G l r)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (empty : ∀ a ∈ G.vertices, a ≠ []) : SameCut G h.path.graph := by
  have k : OneFace h.path.graph h.path.left h.path.right :=
    ⟨h.path.lists.partition,h.path.lists.follows,rfl,rfl,h.path.lists.regular⟩
  have length : G.vertices.length = h.path.graph.vertices.length := by
    rw [h.no_inner,h.edges.length_eq] at euler
    have := h.path.lists.euler
    rw [k.no_inner] at this
    omega
  have nonempty (a) (ha : a ∈ h.path.graph.vertices) : a ≠ [] := by
    rcases h.path.lists.vertex.mp ha with rfl | rfl | hm
    · simp
    · simp
    have aux (x : Dart E) (ds : List (Dart E)) (hi : a ∈ Path.joints x ds) : a ≠ [] := by
      induction ds generalizing x with
      | nil => contradiction
      | cons y ds ih =>
        rcases List.mem_cons.mp hi with rfl | rest
        · simp
        · exact ih y rest
    exact aux _ _ hm
  refine ⟨h.hp,k.hp,h.edges,⟨length,coincide h k h.face_eq empty,?_⟩,?_,h.face_eq⟩
  · intro b hb
    obtain ⟨a,ha,e⟩ := coincide k h h.face_eq.symm nonempty b hb
    exact ⟨a,ha,e.symm⟩
  · rw [h.no_inner,k.no_inner]
    exact ⟨rfl,by simp,by simp⟩

end OneFace
end ConvexOrthogonal.Chain
