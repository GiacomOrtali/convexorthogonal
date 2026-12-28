import ConvexOrthogonal.Preliminaries.FanInterval

/-! §2 de:5. The three neighbors of a refined S-node. For
triangle number k they supply (v0,v[k+1]), (v[k+1],v[k+2])
and (v[k+2],v0). At either end a diagonal is an old edge. -/
namespace ConvexOrthogonal.SPQR.Cycles
variable {N E V : Type} {D : Data N E V} (C : Cycles D) {i : N}
    (hi : D.kind i = .S) (k : Fin (C.fan.extra i + 1))

def spoke (i : N) (r : Nat) : C.Node := C.fan.atEdge (C.ray i r) i

def leftAt (k : Fin (C.fan.extra i + 1)) : C.Node :=
  if k.val = 0 then C.spoke i 0 else ⟨i,⟨k.val-1,by omega⟩⟩

def rightAt (k : Fin (C.fan.extra i + 1)) : C.Node :=
  if h : k.val+1 < C.fan.extra i + 1 then ⟨i,⟨k.val+1,h⟩⟩ else C.spoke i (k.val+2)

def PortsAt (D : Data N E V) (x y : N) (u v : V) :=
  D.tree.adj x y ∧ (D.poles x y = (u,v) ∨ D.poles x y = (v,u))

variable [DecidableEq N]
include hi

theorem spoke_ports (r : Nat) (m : r < C.extra i + 3)
    (eq : min (r-1) (C.extra i) = k.val) :
    PortsAt C.refineData (C.spoke i r) ⟨i,k⟩ (C.vertex i r) (C.vertex i (r+1)) := by
  obtain ⟨e,g⟩ := C.listed i hi r m
  have a : C.fan.atEdge i (C.ray i r) = ⟨i,k⟩ := by
    apply congrArg (Sigma.mk i)
    apply Fin.ext
    change min (C.rank i (C.ray i r)-1) (C.extra i) = k.val
    rw [g,eq]
  rw [← a]
  refine ⟨Fan.Adj.across _ _ e,?_⟩
  have p := C.ends i hi _ e
  dsimp only at p
  rw [g] at p
  rw [spoke,C.old_poles e]
  exact p

theorem middle_ports :
    PortsAt C.refineData (C.spoke i (k.val+1)) ⟨i,k⟩
      (C.vertex i (k.val+1)) (C.vertex i (k.val+2)) := by
  have g : k.val < C.extra i + 1 := k.isLt
  exact C.spoke_ports hi k _ (by omega) (by omega)

theorem left_ports :
    PortsAt C.refineData (C.leftAt k) ⟨i,k⟩ (C.vertex i 0) (C.vertex i (k.val+1)) := by
  unfold leftAt
  split
  next e =>
    rw [e]
    exact C.spoke_ports hi k 0 (by omega) (by omega)
  next ne =>
    let a : Fin (C.fan.extra i+1) := ⟨k.val-1,by omega⟩
    have e : a.val+1 = k.val := by dsimp [a]; omega
    refine ⟨Fan.Adj.along _ a k (.inl e),.inl ?_⟩
    exact (C.new_poles e).1.trans (by rw [show a.val+2 = k.val+1 by omega])

theorem right_ports :
    PortsAt C.refineData (C.rightAt k) ⟨i,k⟩ (C.vertex i (k.val+2)) (C.vertex i 0) := by
  unfold rightAt
  split
  next h =>
    let b : Fin (C.fan.extra i + 1) := ⟨k.val+1,h⟩
    have e : k.val+1 = b.val := rfl
    exact ⟨Fan.Adj.along _ b k (.inr e),.inr (C.new_poles e).2⟩
  next h =>
    have e : k.val = C.extra i := by
      change ¬ k.val+1 < C.extra i + 1 at h
      have g : k.val < C.extra i + 1 := k.isLt
      omega
    have a := C.spoke_ports hi k (k.val+2) (by omega) (by omega)
    rw [e,C.join i hi] at a
    rw [e]
    exact a

end ConvexOrthogonal.SPQR.Cycles
