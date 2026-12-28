import ConvexOrthogonal.Preliminaries.FanDegree
import ConvexOrthogonal.GeneralBiconnected.CutCycle

/-! §§2, 4.2. Construct the exact ordered triple of wires used by
the series evaluator. The orientation at an old edge may disagree
with the cyclic numbering. -/
namespace ConvexOrthogonal.SPQR.Cycles
variable {N E V : Type} {D : Data N E V}

theorem PortsAt.wire {x y : N} {u v : V} (a : PortsAt D x y u v) :
    ∃ w : Wire D, w.1.src = x ∧ w.1.dst = y ∧
      D.endAt w.1 w.2 = u ∧ D.endAt w.1 (!w.2) = v := by
  rcases a with ⟨e,g|g⟩
  · exact ⟨(⟨x,y,e⟩,false),rfl,rfl,congrArg Prod.fst g,congrArg Prod.snd g⟩
  · exact ⟨(⟨x,y,e⟩,true),rfl,rfl,congrArg Prod.snd g,congrArg Prod.fst g⟩

private theorem dir_eq {T : Tree N} {a b : Direction T}
    (h : a.src = b.src) (g : a.dst = b.dst) : a = b := by
  cases a; cases b; congr

variable (C : Cycles D) [DecidableEq N]

theorem triangle (x : C.Node) (h : C.refineData.kind x = .S) :
    Nonempty (Cuts.Cycle3 C.refineData x) := by
  rcases x with ⟨i,k⟩
  change D.kind i = .S at h
  obtain ⟨u,a,b,u₀,u₁⟩ := (C.left_ports h k).wire
  obtain ⟨v,d,e,v₀,v₁⟩ := (C.middle_ports h k).wire
  obtain ⟨w,f,g,w₀,w₁⟩ := (C.right_ports h k).wire
  obtain ⟨p,q,r⟩ := C.three h k
  refine ⟨⟨u,v,w,b,e,g,?_,?_,?_,?_,u₁.trans v₀.symm,v₁.trans w₀.symm,w₁.trans u₀.symm⟩⟩
  · exact fun eq => p (a.symm.trans ((congrArg Direction.src eq).trans d))
  · exact fun eq => q (d.symm.trans ((congrArg Direction.src eq).trans f))
  · exact fun eq => r (f.symm.trans ((congrArg Direction.src eq).trans a))
  intro t ht
  have adj : C.fan.Adj D.tree t.src ⟨i,k⟩ := ht ▸ t.edge
  rcases C.neighbors h k _ adj with left|middle|right
  · exact .inl (dir_eq (left.trans a.symm) (ht.trans b.symm))
  · exact .inr (.inl (dir_eq (middle.trans d.symm) (ht.trans e.symm)))
  · exact .inr (.inr (dir_eq (right.trans f.symm) (ht.trans g.symm)))

end ConvexOrthogonal.SPQR.Cycles
