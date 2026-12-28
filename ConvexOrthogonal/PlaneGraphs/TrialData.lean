import ConvexOrthogonal.PlaneGraphs.OuterTrials
import ConvexOrthogonal.PlaneGraphs.Connectivity

/-!
# Preparing every outer-face trial (`co:14`)

Reorienting edges preserves both the face-successor rule and dart
connectivity. Thus every trial meets the same prerequisites for
constructing the solver input.
-/
namespace ConvexOrthogonal
variable {E : Type}

theorem CyclicNext.map {D F : Type} {l : List D} {x y : D}
    (h : CyclicNext l x y) (f : D → F) : CyclicNext (l.map f) (f x) (f y) := by
  obtain ⟨a,b,rfl,step⟩ := h
  refine ⟨a.map f,b.map f,by simp,?_⟩
  have e := congrArg (Option.map f) step
  rw [← List.head?_map] at e
  simpa using e

theorem Dart.switch_twin (p : E → Bool) (x : Dart E) :
    Dart.switch p x.twin = (Dart.switch p x).twin := by
  rcases x with ⟨e,b⟩
  cases b <;> cases h : p e <;> simp [switch,twin,h]

namespace Plane
variable {G : Plane E}

theorem FollowsRotation.switch (h : G.FollowsRotation) (p : E → Bool) :
    (G.switch p).FollowsRotation := by
  intro q hq x y step
  change q ∈ (G.outer :: G.inner).map (List.map (Dart.switch p)) at hq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hq
  have hs := step.map (Dart.switch p)
  simp [List.map_map,Function.comp_def] at hs
  obtain ⟨v,hv,next⟩ := h _ hl _ _ hs
  refine ⟨v.map (Dart.switch p),List.mem_map.mpr ⟨_,hv,rfl⟩,?_⟩
  simpa [Dart.switch_twin] using next.map (Dart.switch p)

theorem DartConnected.switch (h : G.DartConnected) (p : E → Bool) :
    (G.switch p).DartConnected := by
  have path (x y) (walk : Relation.EqvGen G.DartStep x y) :
      Relation.EqvGen (G.switch p).DartStep (Dart.switch p x) (Dart.switch p y) := by
    induction walk with
    | rel x y step =>
      apply Relation.EqvGen.rel
      rcases step with ⟨l,hl,hx,hy⟩ | ⟨he,rfl⟩
      · exact .inl ⟨l.map (Dart.switch p),List.mem_map.mpr ⟨_,hl,rfl⟩,
          List.mem_map_of_mem hx,List.mem_map_of_mem hy⟩
      · exact .inr ⟨he,Dart.switch_twin p x⟩
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih jk => exact .trans _ _ _ ih jk
  intro x hx y hy
  have hx' : Dart.switch p x ∈ darts G.edges := (mem_darts _ _).mpr ((mem_darts x _).mp hx)
  have hy' : Dart.switch p y ∈ darts G.edges := (mem_darts _ _).mpr ((mem_darts y _).mp hy)
  simpa using path _ _ (h _ hx' _ hy')

namespace Outer

structure Source (G : Plane E) : Prop where
  part : G.Partitions
  rot : G.FollowsRotation
  conn : G.DartConnected
  nonempty : ∀ l ∈ G.outer :: G.inner, l ≠ []
  degree : ∀ l ∈ G.vertices, 2 ≤ l.length
  upper : ∀ l ∈ G.vertices, l.length ≤ 4
  sep : G.SeparateSides
  euler : G.vertices.length + G.inner.length = G.edges.length + 1

structure Ready (G : Plane E) : Prop where
  part : G.Partitions
  rot : G.FollowsRotation
  conn : G.DartConnected
  nonempty : ∀ q ∈ G.faces, q.2 ≠ []
  degree : ∀ l ∈ G.vertices, 2 ≤ l.length
  upper : ∀ l ∈ G.vertices, l.length ≤ 4
  orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer
  euler : G.vertices.length + G.inner.length = G.edges.length + 1

variable [DecidableEq E] {l : List (Dart E)}

theorem trial_length (G : Plane E) (l) : (G.trial l).vertices.length = G.vertices.length := by
  simp [trial,switch,atFace]

theorem Source.ready (h : Source G) (hl : l ∈ G.outer :: G.inner) : Ready (G.trial l) := by
  have conn : (G.atFace l).DartConnected := h.conn
  refine ⟨(h.part.atFace hl).switch _,(h.rot.atFace hl).switch _,conn.switch _,?_,
    (trial_incidences h.part h.degree h.sep hl).degree,?_,?_,?_⟩
  · intro q hq
    simp only [faces,List.mem_cons] at hq
    rcases hq with rfl | hm
    · simpa [trial,switch,atFace] using h.nonempty l hl
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hm
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ha
      exact fun he => h.nonempty w (List.mem_of_mem_erase hw) (List.map_eq_nil_iff.mp he)
  · simpa [trial,switch,atFace] using h.upper
  · intro e _ he
    obtain ⟨⟨d,b⟩,hd,hb⟩ := List.mem_map.mp he
    change (d,b ^^ flipAt l d) = (e,false) at hb
    obtain ⟨rfl,hb⟩ := Prod.mk.inj hb
    cases b
    · exact (show (d,false) ∉ l by simpa [flipAt] using hb) hd
    · exact h.sep l hl d (by simpa [flipAt] using hb) hd
  · have eq : ((G.outer :: G.inner).erase l).length = G.inner.length := by
      simpa using (List.perm_cons_erase hl).length_eq.symm
    simpa [trial,switch,atFace,eq] using h.euler

end Outer
end Plane
end ConvexOrthogonal
