import ConvexOrthogonal.GeneralBiconnected.CutMarks

/-! §§2, 5.3. Materialize all membership tests for one real edge.
At each tree vertex it suffices to remember one neighbor, the
neighbor in the direction of its Q leaf. The two sweeps use one
such array and no search through a high-degree star. -/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N E V : Type} {D : Data N E V}

structure Addresses (X : Type) where
  size : ℕ
  index : X → ℕ
  bound : ∀ x, index x < size
  distinct : Function.Injective index

namespace Addresses
variable {X Y : Type} (a : Addresses X) {m : Array (Option Y)}
def get (m : Array (Option Y)) (x : X) := (m[a.index x]?).join
def store (m : Array (Option Y)) (x : X) (v : Y) := m.setIfInBounds (a.index x) (some v)
def empty (a : Addresses X) (Y : Type) : Array (Option Y) := Array.replicate a.size none

theorem same (len : m.size = a.size) (x : X) (v : Y) :
    a.get (a.store m x v) x = some v := by simp [store,get,len,a.bound]

theorem other {x y : X} (ne : x ≠ y) (v : Y) :
    a.get (a.store m x v) y = a.get m y := by
  have diff : a.index x ≠ a.index y := fun h => ne (a.distinct h)
  simp [get,store,diff]

theorem empty_get (x : X) : a.get (a.empty Y) x = none := by simp [get,empty,a.bound]

theorem size_store (x : X) (v : Y) : (a.store m x v).size = m.size := Array.size_setIfInBounds

end Addresses

namespace Nearest
variable (s : Addresses N) {e : E} {a : Array (Option N)} {d : Direction D.tree}
    {ds : List (Direction D.tree)}

structure Good (s : Addresses N) (D : Data N E V) (e : E) (ds : List (Direction D.tree))
    (a : Array (Option N)) : Prop where
  size : a.size = s.size
  known : ∀ i j, s.get a i = some j → ∃ z, z.dst = i ∧ z.src = j ∧ SideOf D z e
  arrived : ∀ z, z ∉ ds → SideOf D z e → s.get a z.dst = some z.src

theorem unique {x y : Direction D.tree} (eq : x.dst = y.dst)
    (hx : SideOf D x e) (hy : SideOf D y e) : x.src = y.src :=
  by
    have edge : D.tree.adj y.src x.dst := eq.symm ▸ y.edge
    have h : D.tree.side y.src x.dst (D.q e) := eq.symm ▸ hy
    exact Tree.unique_child x.edge edge hx h

variable [DecidableEq N]

def signal (D : Data N E V) (e : E) (a : Array (Option N)) (d : Direction D.tree) :=
  decide (D.q e = d.src) || (s.get a d.src).any (fun j => decide (j ≠ d.dst))

def update (D : Data N E V) (e : E) (a : Array (Option N)) (d : Direction D.tree) :=
  if signal s D e a d then s.store a d.dst d.src else a

variable {s}

theorem Good.signal_iff (h : Good s D e (d :: ds) a) (ok : (d :: ds).Pairwise Ready) :
    signal s D e a d = true ↔ SideOf D d e := by
  rw [signal,Bool.or_eq_true,decide_eq_true_eq,split_leaf]
  apply or_congr Iff.rfl
  constructor
  · intro test
    cases t : s.get a d.src with
    | none => simp [t] at test
    | some j =>
      obtain ⟨z,hz,rfl,q⟩ := h.known _ _ t
      exact ⟨z,⟨hz,by simpa [t] using test⟩,q⟩
  · rintro ⟨z,child,q⟩
    have old : z ∉ d :: ds := by
      intro hi
      rcases List.mem_cons.mp hi with rfl|m
      · exact child.2 child.1.symm
      exact (List.pairwise_cons.mp ok).1 z m child
    have yes := h.arrived z old q
    rw [child.1] at yes
    simp [yes,child.2]

theorem Good.next (h : Good s D e (d :: ds) a)
    (ok : (d :: ds).Pairwise Ready) : Good s D e ds (update s D e a d) := by
  unfold update
  split
  next test =>
    have hd := (h.signal_iff ok).mp test
    refine ⟨(s.size_store _ _).trans h.size,?_,?_⟩
    · intro i j m
      by_cases eq : d.dst = i
      · subst i
        rw [s.same h.size] at m
        exact ⟨d,rfl,Option.some.inj m,hd⟩
      rw [s.other eq] at m
      exact h.known _ _ m
    · intro z hz q
      by_cases eq : d.dst = z.dst
      · rw [← eq,s.same h.size,unique eq hd q]
      rw [s.other eq]
      exact h.arrived _ (fun h => (List.mem_cons.mp h).elim
        (fun g => eq (congrArg Direction.dst g.symm)) hz) q
  next test =>
    refine ⟨h.size,h.known,?_⟩
    intro z hz q
    apply h.arrived z _ q
    intro m
    rcases List.mem_cons.mp m with rfl|old
    · exact test ((h.signal_iff ok).mpr q)
    exact hz old

end Nearest
end ConvexOrthogonal.SPQR
