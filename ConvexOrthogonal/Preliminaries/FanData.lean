import ConvexOrthogonal.Preliminaries.FanCut

/-! §2 de:5. A cyclic numbering of each original S skeleton.
The incident edge ranked r has ends v[r], v[r+1], up to orientation.
An S node of degree m+3 produces m+1 triangles. All other nodes
stay single. No hypothesis about any refined side or pole is used. -/
namespace ConvexOrthogonal.SPQR
variable {N E V : Type} {D : Data N E V}

structure Cycles (D : Data N E V) where
  extra : N → Nat
  single : ∀ i, D.kind i ≠ .S → extra i = 0
  rank : N → N → Nat
  ray : N → Nat → N
  vertex : N → Nat → V
  range : ∀ i, D.kind i = .S → ∀ j, D.tree.adj j i → rank i j < extra i + 3
  numbered : ∀ i, D.kind i = .S → ∀ j, D.tree.adj j i → ray i (rank i j) = j
  listed : ∀ i, D.kind i = .S → ∀ r, r < extra i + 3 →
    D.tree.adj (ray i r) i ∧ rank i (ray i r) = r
  simple : ∀ i, D.kind i = .S → ∀ a b, a < extra i + 3 → b < extra i + 3 →
    vertex i a = vertex i b → a = b
  join : ∀ i, D.kind i = .S → vertex i (extra i + 3) = vertex i 0
  ends : ∀ i, D.kind i = .S → ∀ j, D.tree.adj j i →
    let a := vertex i (rank i j)
    let b := vertex i (rank i j + 1)
    D.poles j i = (a,b) ∨ D.poles j i = (b,a)

namespace Cycles
variable (C : Cycles D)

def fan : Fan N where
  extra := C.extra
  place i j := ⟨min (C.rank i j - 1) (C.extra i), Nat.lt_succ_of_le (Nat.min_le_right ..)⟩

abbrev Node (C : Cycles D) := C.fan.Node

theorem single_node (x : C.Node) (ne : D.kind x.1 ≠ .S) :
    C.fan.first x.1 = x := by
  obtain ⟨i,k⟩ := x
  apply congrArg (Sigma.mk i)
  apply Fin.ext
  have g : k.val < C.extra i + 1 := k.isLt
  rw [C.single i ne] at g
  exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ g)).symm

theorem shape {x y : C.Node} (h : C.fan.Adj D.tree x y) :
    (x.1 = y.1 ∧ (x.2.val + 1 = y.2.val ∨ y.2.val + 1 = x.2.val)) ∨
    (D.tree.adj x.1 y.1 ∧ x = C.fan.atEdge x.1 y.1 ∧ y = C.fan.atEdge y.1 x.1) := by
  cases h with
  | along _ _ _ a => exact .inl ⟨rfl,a⟩
  | across _ _ e => exact .inr ⟨e,rfl,rfl⟩

theorem nonsingle {i : N} {k l : Fin (C.fan.extra i + 1)}
    (p : k.val + 1 = l.val) : D.kind i = .S := by
  apply Classical.byContradiction
  intro n
  have lt : l.val < C.extra i + 1 := l.isLt
  rw [C.single i n] at lt
  omega

theorem old_node {x y : C.Node} (h : C.fan.Adj D.tree x y) (ne : D.kind x.1 ≠ .S) :
    D.tree.adj x.1 y.1 ∧ x = C.fan.atEdge x.1 y.1 ∧ y = C.fan.atEdge y.1 x.1 := by
  refine (C.shape h).resolve_left ?_
  rintro ⟨eq,a⟩
  have u : x.2.val < C.extra x.1 + 1 := x.2.isLt
  have v : y.2.val < C.extra y.1 + 1 := y.2.isLt
  rw [C.single _ (show D.kind y.1 ≠ .S from eq ▸ ne)] at v
  rw [C.single _ ne] at u
  omega

variable [DecidableEq N]

def refineData : Data C.Node E V where
  tree := C.fan.tree D.tree
  q e := C.fan.first (D.q e)
  kind x := D.kind x.1
  q_kind := D.q_kind
  inj _ _ h := D.inj (congrArg Sigma.fst h)
  real x h := D.real x.1 h
  inverse x h := by
    rw [D.inverse x.1 h]
    exact C.single_node x (by rw [h]; decide)
  leaf e x y hx hy := by
    have ne : D.kind (C.fan.first (D.q e)).1 ≠ .S := by
      change D.kind (D.q e) ≠ .S
      rw [D.q_kind]; decide
    obtain ⟨a,_,s⟩ := C.old_node hx ne
    obtain ⟨b,_,t⟩ := C.old_node hy ne
    exact s.trans ((congrArg (fun z => C.fan.atEdge z (D.q e)) (D.leaf e _ _ a b)).trans t.symm)
  endpoints := D.endpoints
  skeletonEnds x y :=
    if x.1 = y.1 then (C.vertex x.1 0, C.vertex x.1 (min x.2.val y.2.val + 2))
    else D.skeletonEnds x.1 y.1

theorem old_poles {i j : N} (h : D.tree.adj i j) :
    C.refineData.poles (C.fan.atEdge i j) (C.fan.atEdge j i) = D.poles i j := by
  simp [Data.poles,refineData,Fan.atEdge,Fan.distinct h]

theorem old_side {i j : N} (h : D.tree.adj i j) (e : E) :
    C.refineData.expansion (C.fan.atEdge i j) (C.fan.atEdge j i) e ↔ D.expansion i j e :=
  Fan.side_old (x:=C.fan.first (D.q e)) h

end Cycles
end ConvexOrthogonal.SPQR
