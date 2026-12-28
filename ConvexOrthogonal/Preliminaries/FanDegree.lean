import ConvexOrthogonal.Preliminaries.FanPorts

/-! §2. Exhaustion and distinctness of the three attachments.
It is enough to reconstruct the rank of an old edge from its
attachment point, including the endpoint cases. -/
namespace ConvexOrthogonal.SPQR.Cycles
variable {N E V : Type} {D : Data N E V} (C : Cycles D) {i : N}
    (hi : D.kind i = .S) (k : Fin (C.fan.extra i + 1))

include hi in
theorem neighbors (x : C.Node) (h : C.fan.Adj D.tree x ⟨i,k⟩) :
    x = C.leftAt k ∨ x = C.spoke i (k.val+1) ∨ x = C.rightAt k := by
  rcases C.shape h with ⟨same,dist⟩|⟨edge,a,b⟩
  · rcases x with ⟨j,l⟩
    change j = i at same
    subst j
    change l.val + 1 = k.val ∨ k.val + 1 = l.val at dist
    rcases dist with d|d
    · left
      rw [leftAt,ite_eq_right (by omega)]
      apply congrArg (Sigma.mk i)
      apply Fin.ext
      change l.val = k.val-1
      omega
    · right; right
      rw [rightAt,dite_eq_left (by omega)]
      apply congrArg (Sigma.mk i)
      exact Fin.ext d.symm
  · have g := C.range i hi x.1 edge
    have pos := congrArg (fun z : C.Node => z.2.val) b
    change k.val = min (C.rank i x.1 - 1) (C.extra i) at pos
    have hit : x = C.spoke i (C.rank i x.1) := by
      rw [spoke,C.numbered i hi x.1 edge]
      exact a
    by_cases first : C.rank i x.1 = 0
    · left
      rw [leftAt,ite_eq_left (by omega)]
      rw [first] at hit
      exact hit
    by_cases mid : C.rank i x.1 = k.val+1
    · right; left
      rw [mid] at hit
      exact hit
    right; right
    have z : C.rank i x.1 = k.val+2 := by omega
    have last : ¬ k.val+1 < C.fan.extra i+1 := by
      change ¬ k.val+1 < C.extra i+1
      omega
    rw [rightAt,dite_eq_right last]
    rw [z] at hit
    exact hit

theorem PortsAt.separate {u v w : V} {x y z : N} (a : PortsAt D x z u v)
    (b : PortsAt D y z v w) (uv : u ≠ v) (uw : u ≠ w) : x ≠ y := by
  rintro rfl
  rcases a.2 with h|h <;> rcases b.2 with g|g <;> rw [h] at g
  · exact uv (congrArg Prod.fst g)
  · exact uw (congrArg Prod.fst g)
  · exact uw (congrArg Prod.snd g)
  · exact uv (congrArg Prod.snd g)

variable [DecidableEq N]
include hi in
theorem three :
    C.leftAt k ≠ C.spoke i (k.val+1) ∧ C.spoke i (k.val+1) ≠ C.rightAt k ∧
    C.rightAt k ≠ C.leftAt k := by
  have g : k.val < C.extra i + 1 := k.isLt
  have ne (a b : Nat) (m : a < b) (n : b < C.extra i+3) : C.vertex i a ≠ C.vertex i b :=
    fun h => Nat.ne_of_lt m (C.simple i hi a b (by omega) n h)
  have ab := ne 0 (k.val+1) (by omega) (by omega)
  have ac := ne 0 (k.val+2) (by omega) (by omega)
  have bc := ne (k.val+1) (k.val+2) (by omega) (by omega)
  exact ⟨(C.left_ports hi k).separate (C.middle_ports hi k) ab ac,
    (C.middle_ports hi k).separate (C.right_ports hi k) bc ab.symm,
    (C.right_ports hi k).separate (C.left_ports hi k) ac.symm bc.symm⟩

end ConvexOrthogonal.SPQR.Cycles
