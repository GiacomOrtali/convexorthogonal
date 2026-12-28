import ConvexOrthogonal.PlaneGraphs.OuterAlignment
import ConvexOrthogonal.Preliminaries.PairLabels

/-!
# §3.4, co:14. The underlying simple graph of a loopless multigraph

An edge has two labelled ports, one at each endpoint. Selecting one
copy of every unordered pair gives simple rotations by filtering every
vertex list. The selector may be changed at any single unordered pair.
-/
namespace ConvexOrthogonal.Plane.Outer

structure Incidence (V E : Type) where
  edges : List E
  base : Dart E → V
  loopless : ∀ d : Dart E, d.1 ∈ edges → base d ≠ base d.twin

namespace Incidence
variable {V E : Type} (B : Incidence V E)

def tip (d : Dart E) := B.base d.twin
def key (e : E) := s(B.base (e,false), B.base (e,true))
def Adj (v w : V) := ∃ d : Dart E, d.1 ∈ B.edges ∧ B.base d = v ∧ B.tip d = w

theorem key_eq (d : Dart E) : B.key d.1 = s(B.base d,B.tip d) := by
  rcases d with ⟨e,b⟩
  cases b
  · rfl
  · exact Sym2.eq_swap

theorem tip_twin (d : Dart E) : B.tip d.twin = B.base d := by
  simp [tip,Dart.twin]

theorem same_edge {d e : Dart E} (hd : d.1 ∈ B.edges)
    (hb : B.base d = B.base e) (hf : d.1 = e.1) : d = e := by
  rcases d with ⟨a,i⟩
  rcases e with ⟨b,j⟩
  change a = b at hf
  subst b
  cases i <;> cases j
  · rfl
  · exact False.elim (B.loopless _ hd hb)
  · exact False.elim (B.loopless _ hd hb)
  · rfl

/-- Connectivity after deleting any set of at most two vertices. -/
structure Triconnected [Fintype V] : Prop where
  size : 4 ≤ Fintype.card V
  paths : ∀ s : Finset V, s.card ≤ 2 → ∀ v ∉ s, ∀ w ∉ s,
    Relation.ReflTransGen (fun i j => B.Adj i j ∧ i ∉ s ∧ j ∉ s) v w

/-- A combinatorial embedding with named vertices. The names of the two
ports of every edge are held fixed across the embeddings being compared. -/
structure Rows (G : Plane E) where
  row : V → List (Dart E)
  edges : B.edges.Perm G.edges
  listed : ∀ v, row v ∈ G.vertices
  complete : ∀ l ∈ G.vertices, ∃ v, row v = l
  occ : ∀ v d, d ∈ row v ↔ d.1 ∈ B.edges ∧ B.base d = v
  upper : ∀ v, (row v).length ≤ 4
  part : G.Partitions
  rot : G.FollowsRotation
  nonempty : ∀ l ∈ G.outer :: G.inner, l ≠ []
  euler : G.vertices.length + G.inner.length = G.edges.length + 1

structure Selector where
  pick : Sym2 V → Option E
  selects : ∀ e ∈ B.edges, ∃ f ∈ B.edges, B.key f = B.key e ∧ pick (B.key e) = some f

theorem exists_selector : Nonempty B.Selector := by
  classical
  let P (k : Sym2 V) (e : E) := e ∈ B.edges ∧ B.key e = k
  refine ⟨⟨fun k => if h : ∃ e, P k e then some h.choose else none,?_⟩⟩
  intro e he
  have p : ∃ f, P (B.key e) f := ⟨e,he,rfl⟩
  exact ⟨_,p.choose_spec.1,p.choose_spec.2,dite_eq_left p⟩

variable {B} {G H : Plane E}

theorem Rows.nodup (R : B.Rows G) (v) : (R.row v).Nodup :=
  (List.nodup_flatten.mp (R.part.vertices.nodup_iff.mpr R.part.darts_nodup)).1 _ (R.listed v)

theorem Rows.mem (R : B.Rows G) (S : B.Rows H) {v d} :
    d ∈ R.row v ↔ d ∈ S.row v := (R.occ v d).trans (S.occ v d).symm

theorem Triconnected.third [Fintype V] (h : B.Triconnected) (v x y : V) :
    ∃ z, B.Adj v z ∧ z ≠ x ∧ z ≠ y := by
  classical
  let s : Finset V := ({x,y} : Finset V).erase v
  have hs : s.card ≤ 2 :=
    Finset.card_erase_le.trans Finset.card_le_two
  obtain ⟨w,hw⟩ : ∃ w, w ∉ insert v s := by
    by_contra! hno
    have a := Finset.card_le_card (show Finset.univ ⊆ insert v s from fun i _ => hno i)
    rw [Finset.card_univ] at a
    have b := Finset.card_insert_le v s
    have := h.size
    omega
  obtain ⟨hwv,hws⟩ := not_or.mp (mt Finset.mem_insert.mpr hw)
  have p := h.paths s hs v (Finset.notMem_erase _ _) w hws
  rcases Relation.ReflTransGen.cases_head p with rfl | ⟨z,⟨⟨d,hd,hv,hz⟩,_,hn⟩,_⟩
  · contradiction
  · have ne : z ≠ v := by
      intro e
      exact B.loopless d hd (hv.trans (e.symm.trans hz.symm))
    simp [s,ne] at hn
    exact ⟨z,⟨d,hd,hv,hz⟩,hn⟩

namespace Selector
variable (k : B.Selector)

noncomputable def replace (d : Dart E) (hd : d.1 ∈ B.edges) : B.Selector := by
  classical
  refine ⟨fun t => if t = B.key d.1 then some d.1 else k.pick t,?_⟩
  intro e he
  split
  next eq => exact ⟨_,hd,eq.symm,rfl⟩
  next => exact k.selects e he

variable [DecidableEq E]
def keep (d : Dart E) : Bool := decide (k.pick (B.key d.1) = some d.1)
def simple (R : B.Rows G) (v : V) := ((R.row v).filter k.keep).map B.tip

theorem lift {d : Dart E} (hd : d.1 ∈ B.edges) :
    ∃ e : Dart E, e.1 ∈ B.edges ∧ B.base e = B.base d ∧ B.tip e = B.tip d ∧ k.keep e := by
  obtain ⟨f,hf,eq,sel⟩ := k.selects d.1 hd
  have r : k.pick (B.key f) = some f := by rw [eq,sel]
  rw [B.key_eq d,key,Sym2.eq_iff] at eq
  rcases eq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact ⟨(f,false),hf,h₁,h₂,by simp [keep,r]⟩
  · exact ⟨(f,true),hf,h₂,h₁,by simp [keep,r]⟩

theorem unique {d e : Dart E} (hd : d.1 ∈ B.edges) (hb : B.base d = B.base e)
    (ht : B.tip d = B.tip e) (kd : k.keep d) (ke : k.keep e) : d = e := by
  have h : B.key d.1 = B.key e.1 := by rw [B.key_eq d,B.key_eq e,hb,ht]
  simp [keep,h] at kd ke
  exact B.same_edge hd hb (Option.some.inj (kd.symm.trans ke))

theorem simple_mem (R : B.Rows G) (v w : V) : w ∈ k.simple R v ↔ B.Adj v w := by
  simp only [simple,List.mem_map,List.mem_filter,R.occ]
  constructor
  · rintro ⟨d,⟨⟨hd,hv⟩,_⟩,hw⟩
    exact ⟨d,hd,hv,hw⟩
  · rintro ⟨d,hd,hv,hw⟩
    obtain ⟨e,he,hb,ht,hk⟩ := k.lift hd
    exact ⟨e,⟨⟨he,hb.trans hv⟩,hk⟩,ht.trans hw⟩

theorem simple_nodup (R : B.Rows G) (v : V) : (k.simple R v).Nodup := by
  apply ((R.nodup v).filter k.keep).map_on
  simp only [List.mem_filter,R.occ]
  rintro d ⟨⟨hd,hv⟩,kd⟩ e ⟨⟨_,hw⟩,ke⟩ ht
  exact k.unique hd (hv.trans hw.symm) ht kd ke

theorem lower [Fintype V] (h : B.Triconnected) (R : B.Rows G) (v : V) :
    3 ≤ (k.simple R v).length := by
  have t (x y : V) : ∃ z ∈ k.simple R v, z ≠ x ∧ z ≠ y := by
    simp only [k.simple_mem]
    exact h.third v x y
  generalize k.simple R v = l at *
  match l with
  | [] => simpa using t v v
  | [x] => simpa using t x x
  | [x,y] => obtain ⟨z,hz,hx,hy⟩ := t x y; simp [hx,hy] at hz
  | _::_::_::_ => simp

end Selector
end Incidence
end ConvexOrthogonal.Plane.Outer
