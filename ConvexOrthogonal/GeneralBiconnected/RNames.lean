import ConvexOrthogonal.GeneralBiconnected.CutSurface
import ConvexOrthogonal.GeneralBiconnected.RigidScheme
import ConvexOrthogonal.PlaneGraphs.TrialData

/-! §2 le:spqr. Renaming a cut skeleton by its child identifiers.
The choice of the wire fixes the positive end of each incidence. -/
namespace ConvexOrthogonal.SPQR
open Oracle Plane
variable {E J : Type} {es : List E} {W : Plane E}

structure RNames (es : List E) (J : Type) where
  key : E → J
  edge : J → E
  home : ∀ i, edge i ∈ es
  left : ∀ e ∈ es, edge (key e) = e
  right : ∀ i, key (edge i) = i

namespace RNames
variable (n : RNames es J)

def code (x : Dart E) : J × Bank := (n.key x.1, if x.2 then .left else .right)

def read (x : J × Bank) : Dart E :=
  (n.edge x.1, match x.2 with | .left => true | .right => false)

theorem code_read (x : J × Bank) : n.code (n.read x) = x := by
  obtain ⟨i,b⟩ := x
  cases b <;> simp [code,read,n.right]

theorem read_code (x : Dart E) (h : x.1 ∈ es) : n.read (n.code x) = x := by
  obtain ⟨e,b⟩ := x
  cases b <;> simp [read,code,n.left e h]

theorem opposite (x : Dart E) : Seam.opposite (n.code x) = n.code x.twin := by
  obtain ⟨e,b⟩ := x
  cases b <;> rfl

theorem partition {ls : List (List (Dart E))} (p : ls.flatten.Perm (darts es)) :
    (ls.map (List.map n.code)).flatten.Perm (Seam.incidences (es.map n.key)) := by
  have eq (ks : List E) : (darts ks).map n.code = Seam.incidences (ks.map n.key) := by
    induction ks with
    | nil => rfl
    | cons e ks ih =>
      change ([(e,false),(e,true)] ++ darts ks).map _ =
        [(n.key e,Bank.right),(n.key e,Bank.left)] ++ Seam.incidences (ks.map n.key)
      rw [List.map_append,ih]
      rfl
  have h := p.map n.code
  rw [List.map_flatten,eq] at h
  exact h

theorem rows {ls : List (List (Dart E))} (p : ls.flatten.Perm (darts es))
    {l : List (Dart E)} (h : l ∈ ls) :
    (l.map n.code).map n.read = l := by
  rw [List.map_map]
  refine Eq.trans (b := l.map id) ?_ (by simp)
  exact List.map_congr_left (fun x hx => n.read_code x
      ((mem_darts x _).mp (p.mem_iff.mp (List.mem_flatten.mpr ⟨l,h,hx⟩))))

theorem distinct {ls : List (List (Dart E))} (p : ls.flatten.Perm (darts es))
    (h : ∀ l ∈ ls, ∀ x ∈ l, x.twin ∉ l) :
    ∀ l ∈ ls.map (List.map n.code), Seam.Distinct l := by
  intro l oldl x hx y hy eq
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp oldl
  have ext (z : J × Bank) (hz : z ∈ l.map n.code) : n.read z ∈ l :=
    n.rows p hl ▸ (List.mem_map_of_mem (f := n.read) hz)
  have f := h l hl _ (ext x hx)
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  change i = j at eq
  subst j
  cases a <;> cases b
  · rfl
  · exact False.elim (f (ext _ hy))
  · exact False.elim (f (ext _ hy))
  · rfl

variable (m : RNames W.edges J)

theorem ordered (h : W.CutSurface) :
    Seam.Ordered (W.vertices.map (List.map m.code))
      ((W.outer :: W.inner).map (List.map m.code)) := by
  intro l oldl x y step
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp oldl
  have s := step.map m.read
  rw [m.rows h.part.walks hl] at s
  obtain ⟨v,hv,nv⟩ := h.order l hl _ _ s
  refine ⟨_,List.mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
  simpa only [← m.opposite,m.code_read] using nv.map m.code

theorem simple (h : W.CutSurface) :
    Seam.Simple (W.vertices.map (List.map m.code))
      ((W.outer :: W.inner).map (List.map m.code)) := by
  refine ⟨m.distinct h.part.vertices h.loopless,
    m.distinct h.part.walks (fun l hl _ hx => h.once hl hx),?_⟩
  intro v oldv l oldl x hx y hy a b
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp oldv
  obtain ⟨l,hl,rfl⟩ := List.mem_map.mp oldl
  have step := h.simple l hl v hv (m.read x) (by
    rw [← m.rows h.part.vertices hv]; exact List.mem_map_of_mem hx) (m.read y) (by
    rw [← m.rows h.part.vertices hv]; exact List.mem_map_of_mem hy) (by
    rw [← m.rows h.part.walks hl]; exact List.mem_map_of_mem a) (by
    rw [← m.rows h.part.walks hl]; exact List.mem_map_of_mem b)
  simpa only [m.code_read] using congrArg m.code step

theorem reaches (h : W.DartConnected) {rel : J → J → Prop}
    (join : ∀ l ∈ W.vertices, ∀ x ∈ l, ∀ y ∈ l, rel (m.key x.1) (m.key y.1)) (i j : J) :
    Relation.EqvGen rel i j := by
  have path {x y : Dart E} (s : Relation.EqvGen W.DartStep x y) :
      Relation.EqvGen rel (m.key x.1) (m.key y.1) := by
    induction s with
    | rel x y e =>
      rcases e with ⟨l,hl,a,b⟩|⟨_,rfl⟩
      · exact .rel _ _ (join l hl x a y b)
      · exact .refl _
    | refl => exact .refl _
    | symm _ _ _ a => exact .symm _ _ a
    | trans _ _ _ _ _ a b => exact .trans _ _ _ a b
  simpa only [m.right] using path (h (m.edge i,false) ((mem_darts _ _).mpr (m.home i))
    (m.edge j,false) ((mem_darts _ _).mpr (m.home j)))

end RNames
end ConvexOrthogonal.SPQR
