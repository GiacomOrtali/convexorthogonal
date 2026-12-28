import ConvexOrthogonal.GeneralBiconnected.CutTriangle

/-! §4.2. A single oriented triangle at an S node supplies all six
local instructions. Neither the direction of the message nor the
view of the receiving side is fixed in advance. -/
namespace ConvexOrthogonal.SPQR.Cuts
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {d x y : Direction D.tree} {i : Wire D} {n : N}

structure Cycle3 (D : Data N E V) (n : N) where
  x : Wire D
  y : Wire D
  z : Wire D
  atX : x.1.dst = n
  atY : y.1.dst = n
  atZ : z.1.dst = n
  xy : x.1 ≠ y.1
  yz : y.1 ≠ z.1
  zx : z.1 ≠ x.1
  all : ∀ t : Direction D.tree, t.dst = n → t = x.1 ∨ t = y.1 ∨ t = z.1
  first : D.endAt x.1 (!x.2) = D.endAt y.1 y.2
  second : D.endAt y.1 (!y.2) = D.endAt z.1 z.2
  third : D.endAt z.1 (!z.2) = D.endAt x.1 x.2

namespace Cycle3
variable (a : Cycle3 D n)

def turn : Cycle3 D n where
  x := a.y
  y := a.z
  z := a.x
  atX := a.atY
  atY := a.atZ
  atZ := a.atX
  xy := a.yz
  yz := a.zx
  zx := a.xy
  all t h := by rcases a.all t h with b | b | b <;> tauto
  first := a.second
  second := a.third
  third := a.first

private theorem child (h : x.dst = d.src) (ne : x ≠ d.flip) : d.Child x := by
  refine ⟨h,fun eq => ne ?_⟩
  cases d; cases x
  unfold Direction.flip
  congr

theorem at_last (a : Cycle3 D i.1.src) (c : Cuts D H) (k : D.kind i.1.src = .S)
    (last : i.1.flip = a.z.1) : Basic D i := by
  have cx := child a.atX (d:=i.1) (by rw [last]; exact a.zx.symm)
  have cy := child a.atY (d:=i.1) (by rw [last]; exact a.yz)
  have all (t : Direction D.tree) (h : i.1.Child t) : t = a.x.1 ∨ t = a.y.1 := by
    rcases a.all t h.1 with hx|hy|hz
    · exact .inl hx
    · exact .inr hy
    · rw [← last] at hz
      exact False.elim (h.2 (congrArg Direction.src hz))
  obtain ⟨f,u,v⟩ := c.turned i.1 i.2
  rw [last] at u v
  by_cases same : f = a.z.2
  · subst f
    let x : Wire D := (a.x.1,!a.x.2)
    let y : Wire D := (a.y.1,!a.y.2)
    let p : PairIn D i.1 := ⟨y,x,cy,cx,a.xy.symm,fun t h => (all t h).symm⟩
    refine .series p k ⟨u.symm.trans a.second.symm,?_,?_⟩
    · change _ = D.endAt a.x.1 (!(!a.x.2))
      rw [Bool.not_not]
      exact v.symm.trans a.third
    change D.endAt a.y.1 (!(!a.y.2)) = _
    rw [Bool.not_not]
    exact a.first.symm
  have opp : f = !a.z.2 := by cases f <;> cases t : a.z.2 <;> simp [t] at same ⊢
  rw [opp] at u v
  rw [Bool.not_not] at v
  exact .series ⟨a.x,a.y,cx,cy,a.xy,all⟩ k ⟨u.symm.trans a.third,
    v.symm.trans a.second.symm,a.first⟩

theorem basic (a : Cycle3 D i.1.src) (c : Cuts D H) (k : D.kind i.1.src = .S) :
    Basic D i := by
  rcases a.all i.1.flip rfl with hx|hy|hz
  · exact a.turn.at_last c k hx
  · exact a.turn.turn.at_last c k hy
  exact a.at_last c k hz

end Cycle3
end ConvexOrthogonal.SPQR.Cuts
