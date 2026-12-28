import ConvexOrthogonal.PlaneGraphs.TwinLabels
import ConvexOrthogonal.PlaneGraphs.OuterCoverage
import ConvexOrthogonal.SeriesParallel.SimpleSeparation

/-!
# §3.4, co:14. All spherical embeddings of the same triconnected multigraph

The simple-graph theorem and the standard topological facts isolated in
External.Whitney imply the precise local alignment needed by the outer
walk transfer. All hypotheses on the input of the fixed-rotation scan
are obtained from the same incidence data.
-/
namespace ConvexOrthogonal.Plane.Outer.Incidence
variable {V E : Type} {B : Incidence V E} {G H : Plane E}
  [DecidableEq E] [Fintype V] {planar : (V → List V) → Prop}

open LocalLabels

theorem Rows.aligned (R : B.Rows G) (S : B.Rows H)
    (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (faces : External.FaceBoundaries B) :
    ∃ r : Labels E, r.Aligned G H := by
  obtain ⟨k⟩ := B.exists_selector
  obtain ⟨r,h⟩ := whitney tri w del R S k k
  let P (v) := Classical.choice (local_labels R S r v k tri w del (h v))
  have twin := LocalLabels.twin P tri w del faces
  let f (e : E) := (pass P (e,false)).1
  have first (d : Dart E) : f d.1 = (pass P d).1 := by
    rcases d with ⟨e,b⟩
    cases b
    · rfl
    · exact (congrArg Prod.fst (twin (e,false))).symm
  have inv : Function.Involutive f := by
    intro e
    exact (first _).trans (congrArg Prod.fst (undo_pass P (e,false)))
  let labels : Labels E :=
    ⟨⟨f,f,inv,inv⟩,fun e => (pass P (e,false)).2,r⟩
  have port : labels.port = pass P := by
    funext ⟨e,b⟩
    change (f e,b ^^ (pass P (e,false)).2) = _
    cases b
    · simp [f]
    · change _ = pass P (Dart.twin (e,false))
      rw [twin]
      simp [f,Dart.twin]
  have inside (e) (he : e ∈ B.edges) : f e ∈ B.edges :=
    ((R.occ _ _).mp (member P ((R.occ (B.base (e,false)) (e,false)).mpr ⟨he,rfl⟩))).1
  refine ⟨labels,?_,?_⟩
  · apply (List.perm_ext_iff_of_nodup (R.part.unique.map labels.edge.injective) S.part.unique).mpr
    intro e
    rw [List.mem_map,← S.edges.mem_iff]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact inside x (R.edges.mem_iff.mpr hx)
    · exact fun he => ⟨f e,R.edges.mem_iff.mp (inside _ he),inv _⟩
  · intro l hl
    obtain ⟨v,rfl⟩ := R.complete l hl
    refine ⟨_,S.listed v,?_⟩
    rw [port,← order_map]
    exact match_row P v

def Embedding (B : Incidence V E) (G : Plane E) := Nonempty (B.Rows G)

omit [Fintype V] in
theorem Rows.at_face (R : B.Rows G) {l} (hl : l ∈ G.outer :: G.inner) :
    B.Embedding (G.atFace l) := by
  refine ⟨⟨R.row,R.edges,R.listed,R.complete,R.occ,R.upper,R.part.atFace hl,
    R.rot.atFace hl,fun _ h => R.nonempty _ ((List.perm_cons_erase hl).mem_iff.mpr h),?_⟩⟩
  have eq : ((G.outer :: G.inner).erase l).length = G.inner.length := by
    simpa using (List.perm_cons_erase hl).length_eq.symm
  simpa [atFace,eq] using R.euler

theorem Rows.unique_rotations (R : B.Rows G)
    (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (faces : External.FaceBoundaries B) :
    UniqueRotations G B.Embedding := by
  refine ⟨fun _ hl => R.at_face hl,?_,?_⟩
  · rintro H ⟨S⟩
    exact ⟨S.part,S.rot,S.nonempty _ List.mem_cons_self⟩
  · rintro H ⟨S⟩
    exact R.aligned S tri w del faces

omit [DecidableEq E] in
theorem Rows.connected (R : B.Rows G) (tri : B.Triconnected) : G.DartConnected := by
  intro d hd e he
  have start := (R.occ (B.base d) d).mpr ⟨R.edges.mem_iff.mpr ((mem_darts _ _).mp hd),rfl⟩
  have stop := (R.occ (B.base e) e).mpr ⟨R.edges.mem_iff.mpr ((mem_darts _ _).mp he),rfl⟩
  have reach (v : V)
      (path : Relation.ReflTransGen (fun i j => B.Adj i j ∧ i ∉ (∅ : Finset V) ∧
        j ∉ (∅ : Finset V)) (B.base d) v) :
      ∀ a ∈ R.row v, Relation.EqvGen G.DartStep d a := by
    induction path with
    | refl => exact fun a ha => .rel _ _ (.inl ⟨_,R.listed _,start,ha⟩)
    | @tail x y _ step ih =>
      obtain ⟨f,hf,hx,hy⟩ := step.1
      have here := (R.occ _ _).mpr ⟨hf,hx⟩
      have there := (R.occ _ f.twin).mpr ⟨hf,hy⟩
      intro a ha
      exact .trans _ _ _ (ih _ here) (.trans _ _ _
        (.rel _ _ (.inr ⟨R.edges.mem_iff.mp hf,rfl⟩))
        (.rel _ _ (.inl ⟨_,R.listed _,there,ha⟩)))
  exact reach _ (tri.paths ∅ (by simp) _ (by simp) _ (by simp)) _ stop

theorem Rows.source (R : B.Rows G) (tri : B.Triconnected) (faces : External.FaceBoundaries B) :
    Source G := by
  have deg : ∀ l ∈ G.vertices, 2 ≤ l.length := by
    intro l hl
    obtain ⟨v,rfl⟩ := R.complete l hl
    exact (show 2 ≤ 3 by decide).trans (R.lower tri _)
  refine ⟨R.part,R.rot,R.connected tri,R.nonempty,deg,?_,?_,R.euler⟩
  · intro l hl
    obtain ⟨v,rfl⟩ := R.complete _ hl
    exact R.upper _
  · intro l hl e he
    exact separate_face R.part R.rot hl (faces tri R l hl) deg _ he

end ConvexOrthogonal.Plane.Outer.Incidence
