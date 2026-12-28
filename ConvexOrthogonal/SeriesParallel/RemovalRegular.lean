import ConvexOrthogonal.SeriesParallel.RegularBoundary
import ConvexOrthogonal.SeriesParallel.RemovalConnectivity

/-! §§4.1 and 4.4. The real edge restores two faces. The test on the
complement is that each of its sides, including its endpoint, is simple.
There is no demand that the merged outer walk itself be simple. -/
namespace ConvexOrthogonal.Plane.Removal
variable {E : Type} {G : Plane E} {d x z : Dart E} {w m l : List (Dart E)}

private theorem simple_cons (hp : G.Partitions) (hw : w ∈ G.vertices) (hx : x ∈ w)
    (hn : x ∉ m) :
    G.SimpleFace (x :: m) ↔ G.SimpleFace m ∧ ∀ i ∈ m, i ∉ w := by
  constructor
  · intro h
    refine ⟨h.subset (List.subset_cons_of_subset _ (fun _ hi => hi)),fun i hi hi' => ?_⟩
    exact hn ((h _ hw i hi' x hx (List.mem_cons_of_mem _ hi) List.mem_cons_self) ▸ hi)
  rintro ⟨h,no⟩
  have avoid (v) (hv : v ∈ G.vertices) (mem : x ∈ v) (i) (hi : i ∈ v) (hm : i ∈ m) : False := by
    obtain ⟨a,b,e⟩ := List.mem_iff_append.mp hw
    have nd := hp.vertices.symm.nodup (darts_nodup _ hp.unique)
    rw [e] at nd hv
    have hs := List.perm_middle.flatten.nodup nd
    rw [List.flatten_cons,List.nodup_append] at hs
    rcases List.mem_cons.mp (List.perm_middle.mem_iff.mp hv) with rfl | ho
    · exact no i hm hi
    · exact hs.2.2 _ hx _ (List.mem_flatten.mpr ⟨_,ho,mem⟩) rfl
  intro v hv i hi j hj hi' hj'
  rcases List.mem_cons.mp hi' with rfl | h₁ <;> rcases List.mem_cons.mp hj' with rfl | h₂
  · rfl
  · exact (avoid v hv hi _ hj h₂).elim
  · exact (avoid v hv hj _ hi h₁).elim
  · exact h v hv i hi j hj h₁ h₂

variable (r : Removal G d)

private theorem unchanged_simple (h : ∀ i ∈ m, i.1 ≠ d.1) :
    G.SimpleFace m ↔ r.graph.SimpleFace m := by
  constructor
  · intro old v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact fun _ hi _ hj => old _ (r.vs.mem_iff.mpr List.mem_cons_self)
        _ (r.atU.perm.mem_iff.mpr (List.mem_cons_of_mem _ hi))
        _ (r.atU.perm.mem_iff.mpr (List.mem_cons_of_mem _ hj))
    rcases List.mem_cons.mp hv with rfl | hv
    · exact fun _ hi _ hj => old _ (r.vs.mem_iff.mpr (List.mem_cons_of_mem _ List.mem_cons_self))
        _ (r.atV.perm.mem_iff.mpr (List.mem_cons_of_mem _ hi))
        _ (r.atV.perm.mem_iff.mpr (List.mem_cons_of_mem _ hj))
    exact old v (r.vs.mem_iff.mpr (by simp [hv]))
  · intro new v hv i hi j hj a b
    rcases List.mem_cons.mp (r.vs.mem_iff.mp hv) with rfl | hv
    · have keep (s) (hs : s ∈ r.u) (hm : s ∈ m) : s ∈ r.R.start :: r.ur :=
        (List.mem_cons.mp (r.atU.perm.mem_iff.mp hs)).resolve_left
          (fun e => by subst s; exact h _ hm rfl)
      exact new _ List.mem_cons_self i (keep _ hi a) j (keep _ hj b) a b
    rcases List.mem_cons.mp hv with rfl | hv
    · have keep (s) (hs : s ∈ r.v) (hm : s ∈ m) : s ∈ r.L.start :: r.vr :=
        (List.mem_cons.mp (r.atV.perm.mem_iff.mp hs)).resolve_left
          (fun e => by subst s; exact h _ hm rfl)
      exact new _ (List.mem_cons_of_mem _ List.mem_cons_self) i (keep _ hi a) j (keep _ hj b) a b
    exact new v (by simp [graph,hv]) i hi j hj a b

private theorem restore (hp : G.Partitions) (f : After l x m) (hx : x.1 = d.1)
    (h : ∀ i ∈ m, i.1 ≠ d.1) (hw : w ∈ G.vertices) {t : List (Dart E)}
    (a : After w x (z :: t)) (ht : z :: t ∈ r.graph.vertices) (hn : z ∉ m) :
    G.SimpleFace l ↔ r.graph.SimpleFace (z :: m) := by
  have no : x ∉ m := fun hm => h x hm hx
  have perm : G.SimpleFace l ↔ G.SimpleFace (x :: m) :=
    ⟨fun old => old.subset (fun _ hm => f.perm.mem_iff.mpr hm),
      fun new => new.subset (fun _ hm => f.perm.mem_iff.mp hm)⟩
  rw [perm,simple_cons hp hw a.mem no,simple_cons (r.partitions hp) ht List.mem_cons_self hn,
    r.unchanged_simple h]
  apply and_congr_right
  intro _
  constructor
  · exact fun ho i hi hm => ho i hi (a.perm.mem_iff.mpr (List.mem_cons_of_mem _ hm))
  · exact fun hi i hm hv => hi i hm
      ((List.mem_cons.mp (a.perm.mem_iff.mp hv)).resolve_left (fun e => no (e ▸ hm)))

theorem simple_faces_iff (hp : G.Partitions) :
    (∀ l ∈ G.outer :: G.inner, G.SimpleFace l) ↔ r.graph.RegularBoundary r.L r.R := by
  have nd := (List.nodup_append.mp (show (r.R.darts ++ r.L.darts).Nodup from
    (r.partitions hp).outer_nodup)).2.2
  have outside : G.SimpleFace G.outer ↔ r.graph.SimpleFace (r.L.start :: r.R.darts) :=
    r.restore hp r.outerCut rfl (fun i hi => r.face_dart_ne hp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_self,List.mem_append_left _ hi⟩))
      (r.vs.mem_iff.mpr (by simp)) r.atV (by simp [graph])
      (fun h => nd _ h _ List.mem_cons_self rfl)
  have inside : G.SimpleFace r.face ↔ r.graph.SimpleFace (r.R.start :: r.L.darts) :=
    r.restore hp r.innerCut rfl (fun i hi => r.face_dart_ne hp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_self,List.mem_append_right _ hi⟩))
      (r.vs.mem_iff.mpr (by simp)) r.atU List.mem_cons_self
      (fun h => nd _ List.mem_cons_self _ h rfl)
  have rest (l) (hl : l ∈ r.inner) : G.SimpleFace l ↔ r.graph.SimpleFace l :=
    r.unchanged_simple (fun i hi => r.face_dart_ne hp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_of_mem _ hl,hi⟩))
  constructor
  · intro h
    exact ⟨fun l hl => (rest l hl).mp (h _ (List.mem_cons_of_mem _
        (r.fs.mem_iff.mpr (List.mem_cons_of_mem _ hl)))),
      inside.mp (h _ (List.mem_cons_of_mem _ (r.fs.mem_iff.mpr List.mem_cons_self))),
      outside.mp (h _ List.mem_cons_self)⟩
  · intro h l hl
    rcases List.mem_cons.mp hl with rfl | hl
    · exact outside.mpr h.right
    rcases List.mem_cons.mp (r.fs.mem_iff.mp hl) with rfl | hl
    · exact inside.mpr h.left
    exact (rest l hl).mpr (h.inner _ hl)

end ConvexOrthogonal.Plane.Removal
