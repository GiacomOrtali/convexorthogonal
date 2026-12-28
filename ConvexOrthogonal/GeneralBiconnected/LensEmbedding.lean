import ConvexOrthogonal.GeneralBiconnected.LensMirrorPorts
import ConvexOrthogonal.GeneralBiconnected.LensPlaneMove
import ConvexOrthogonal.GeneralBiconnected.LensGraph

/-! §5.2, le:intrinsic-lens. Reachability of all labels on a fixed
incidence graph with variable rotation system. Witnesses include the
whole graph and its full bend cost. At this stage the model is that of
regular partial orthogonal representations, with no metric coordinates. -/

namespace ConvexOrthogonal.Lens.Embedding
open Letter Assembly
variable {E : Type} {B G : Plane E} {u v : PoleSpec (Dart E)} {k j : PairType}
  {a b : Labels} {n : Nat}

/-- Ignore order of vertices, order of edges, each cyclic order, and face
data. Retain the incidence graph with the original named and oriented edges. -/
def Fixed (B G : Plane E) : Prop :=
  G.edges.Perm B.edges ∧ ∃ w, G.vertices.Perm w ∧ List.Forall₂ List.Perm w B.vertices

theorem Fixed.refl (G : Plane E) : Fixed G G := by
  refine ⟨.refl _,G.vertices,.refl _,?_⟩
  generalize G.vertices = vs
  induction vs with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (.refl _) ih

theorem Fixed.mirrored (h : Fixed B G) : Fixed B (Mirror.graph G) := by
  obtain ⟨he,w,hw,hv⟩ := h
  refine ⟨he,w.map List.reverse,hw.map _,?_⟩
  clear hw
  generalize B.vertices = vs at hv ⊢
  induction hv with
  | nil => exact .nil
  | cons h _ ih => exact .cons ((List.reverse_perm _).trans h) ih

/-- Every realization has actual port records, minimized over all possible
choices. The cap-free condition is vacuous for type II. -/
structure Witness (B : Plane E) {G : Plane E} (p : PartialShape G)
    (s : State u v) (k : PairType) : Prop where
  fixed : Fixed B G
  follows : G.FollowsRotation
  conn : G.DartConnected
  nonchain : NonChain G
  regular : Parallel.RegularSides p s.portU s.portV
  state : p.HasState s
  kind : p.kind = k
  free : CapFree p

def Attains (B : Plane E) (u v : PoleSpec (Dart E)) (k : PairType) (n : Nat)
    (a : Labels) : Prop :=
  ∃ (G : Plane E) (p : PartialShape G) (s : State u v), Witness B p s k ∧
    G.cost p.shape ≤ n ∧ (summary p.L,summary p.R) = a

private theorem ii_free {p : PartialShape G} (h : p.kind = .II) : CapFree p := by
  simp [CapFree,h,PairType.left,PairType.right]

theorem Attains.mirrored (h : Attains B u v .II n a) : Attains B u v .II n (mirror a) := by
  classical
  obtain ⟨G,p,s,w,hc,rfl⟩ := h
  obtain ⟨q,t,hs,hk,reg,hl,hr,c⟩ := Mirror.realize w.state w.follows w.regular w.kind
  refine ⟨_,q,t,⟨w.fixed.mirrored,Mirror.follows w.follows,Mirror.connected w.conn,
    Mirror.nonchain w.nonchain,reg,hs,hk,ii_free hk⟩,by rw [c]; exact hc,?_⟩
  simp [hl,hr,mirror,rev,summary]

theorem Attains.shift (h : Attains B u v .II n a)
    (du : u.inside.length = 1) (dv : v.inside.length = 1)
    (hl : a.1.last = some T) (hr : a.2.first = some F) :
    ∃ b, Attains B u v .II n b ∧ b.1.r = a.1.r - 1 ∧ b.2.first ≠ some F := by
  obtain ⟨G,p,s,w,hc,rfl⟩ := h
  obtain ⟨q,t,hs,hk,reg,_,_,_,_,change,c⟩ :=
    move_plane w.state w.follows w.conn w.regular w.nonchain w.kind du dv hl hr
  have lf := p.left_ok
  have rf := p.right_ok
  rw [w.kind] at lf rf
  refine ⟨(summary q.L,summary q.R),⟨G,q,t,⟨w.fixed,w.follows,w.conn,w.nonchain,reg,hs,hk,
    ii_free hk⟩,Nat.le_trans c hc,rfl⟩,(change.spec lf.1 rf.1).2.2.1,?_⟩
  change q.R.head? ≠ some F
  rcases change.2 with he | he
  · have hn : NoPair F p.R := rf.1
    rw [he] at hn
    exact ((noPair_cons _ _ _).mp hn).2 rfl
  · rw [he]; simp

variable (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
include hu hv

theorem Witness.listed_shape {p : PartialShape G} {s : State u v} (h : Witness B p s k) :
    ListedShape p s :=
  classify_plane h.state h.follows h.conn h.regular h.nonchain hu hv h.free

theorem Attains.mem (h : Attains B u v k n a) : a ∈ listed u.inside.length v.inside.length := by
  obtain ⟨G,p,s,w,hc,rfl⟩ := h
  rw [w.state.2.1,w.state.2.2.1]
  exact (produces_iff _ _ _).mp (Witness.listed_shape hu hv w).produces

theorem Attains.retype (h : Attains B u v k n a) (j : PairType) : Attains B u v j n a := by
  obtain ⟨G,p,s,w,hc,rfl⟩ := h
  obtain ⟨q,t,hs,hk,free,eu,ev,hl,hr,_,_,el,er,ec⟩ :=
    (Witness.listed_shape hu hv w).retype w.state j
  refine ⟨G,q,t,⟨w.fixed,w.follows,w.conn,w.nonchain,?_,hs,hk,free⟩,
    by rw [ec]; exact hc,by rw [hl,hr]⟩
  rw [eu,ev]
  exact ⟨w.regular.inner,by rw [el]; exact w.regular.left,
    by rw [er]; exact w.regular.right,by rw [el]; exact w.regular.left_end,
    by rw [er]; exact w.regular.right_end⟩

private abbrev A : Labels := (summary [T],summary [F])
private abbrev D : Labels := (summary [F],summary [T])
private abbrev M : Labels := (summary [T,F],summary [T,F])
private abbrev N : Labels := (summary [F,T],summary [F,T])

private theorem single (h : Attains B u v .II n a)
    (du : u.inside.length = 1) (dv : v.inside.length = 1)
    (ht : b ∈ listed 1 1) : Attains B u v .II n b := by
  have mem {z} (e : Attains B u v .II n z) : z = A ∨ z = D ∨ z = M ∨ z = N := by
    simpa only [du,dv,listed,List.mem_cons,List.not_mem_nil,or_false] using Attains.mem hu hv e
  have toD (e : Attains B u v .II n N) : Attains B u v .II n D := by
    obtain ⟨z,hz,hr,hf⟩ := e.shift du dv rfl rfl
    have eq : z = D := by
      rcases mem hz with rfl | rfl | rfl | rfl <;> revert hr hf <;> decide
    exact eq ▸ hz
  have toM (e : Attains B u v .II n A) : Attains B u v .II n M := by
    obtain ⟨z,hz,hr,hf⟩ := e.shift du dv rfl rfl
    have eq : z = M := by
      rcases mem hz with rfl | rfl | rfl | rfl <;> revert hr hf <;> decide
    exact eq ▸ hz
  have ha : Attains B u v .II n A := by
    rcases mem h with rfl | rfl | rfl | rfl
    · exact h
    · exact h.mirrored
    · exact (toD h.mirrored).mirrored
    · exact (toD h).mirrored
  simp only [listed,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact ha
  · exact ha.mirrored
  · exact toM ha
  · exact (toM ha).mirrored

/-- All four rows. The move acts on the entire incidence graph, and its
cost inequality includes the bends on all edges of that graph. -/
theorem reach (h : Attains B u v k n a) (ht : b ∈ listed u.inside.length v.inside.length)
    (j : PairType) : Attains B u v j n b := by
  have hi := Attains.retype hu hv h .II
  apply Attains.retype hu hv (k := .II) _ j
  have hs := Attains.mem hu hv hi
  match du : u.inside.length,dv : v.inside.length with
  | 1,1 => exact single hu hv hi du dv (by simpa only [du,dv] using ht)
  | 2,1 | 1,2 | 2,2 =>
    simp only [du,dv,listed,List.mem_cons,List.not_mem_nil,or_false] at hs ht
    first
    | exact ht.symm ▸ (hs ▸ hi)
    | rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;> first | exact hi | exact hi.mirrored
  | 0,_ | _,0 | _+3,_ | _,_+3 => simp [du,dv,listed] at ht

end ConvexOrthogonal.Lens.Embedding
