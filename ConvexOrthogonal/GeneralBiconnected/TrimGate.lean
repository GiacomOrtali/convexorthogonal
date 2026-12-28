import ConvexOrthogonal.GeneralBiconnected.TrimTriple
import ConvexOrthogonal.GeneralBiconnected.TrimRigid
import ConvexOrthogonal.GeneralBiconnected.RigidInputFlag

/-! §4 le:22. Extraction from the generated region depends only
on the combinatorial structure, for either mirror of every R-node. -/
namespace ConvexOrthogonal.SPQR
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
    {L : Ports D} {d j : Direction D.tree} {F : Wire D → Region E}
    {u v : PoleSpec (Dart E)} {i : Item E}

theorem Gate.extract (g : Gate D L d u v)
    (parent : (g.region F).items i) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ Extracts i (F w) := by
  cases g with
  | edge a real _ _ =>
    exact (child.2 (D.leaf a.1 _ _ (by rw [real,← child.1]; exact D.tree.symm j.edge)
      (by rw [real]; exact d.edge))).elim
  | series _ p _ =>
    obtain ⟨x,y⟩ := extractSeries (P:=F p.x) (Q:=F p.y) (a:=(L p.x).2) (b:=(L p.y).1) parent
    rcases p.all _ child with e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
  | both _ p _ =>
    obtain ⟨x,y⟩ := extractBoth (P:=F p.x) (Q:=F p.y) (a:=(L p.x).1) (b:=(L p.x).2)
      (c:=(L p.y).1) (d:=(L p.y).2) (u:=u) (v:=v) parent
    rcases p.all _ child with e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
  | six _ p _ =>
    obtain ⟨x,y,z⟩ := extractSix (P:=F p.x) (Q:=F p.y) (R:=F p.z)
      (a:=(L p.x).1) (b:=(L p.x).2) (c:=(L p.y).1) (d:=(L p.y).2)
      (e:=(L p.z).1) (f:=(L p.z).2) (u:=u) (v:=v) parent
    rcases p.all _ child with e | e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
    · exact ⟨_,e.symm,z⟩


variable {r : Wire D} {K : N → Type} {R : Rotations K D L}
    {ns : List N} {all : ∀ i, i ∈ ns}

theorem LocalOrder.extract (p : LocalOrder J L d u v)
    (sub : Wire D → View E) (parent : (p.view sub).region.items i) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ Extracts i (sub w).region := by
  cases p with
  | basic g => exact g.extract (F:=fun j => (sub j).region) parent child
  | rigid m =>
    obtain ⟨x,_,mem⟩ := parent
    exact RStep.extract (R:=x) (F:=fun j => (sub j).region) mem child

theorem Rotations.extract (parent : (R.regions ns all r).items i) (child : r.1.Child j) :
    ∃ w : Wire D, w.1 = j ∧ Extracts i (R.regions ns all w) := by
  rw [regions,R.equation] at parent
  exact LocalOrder.extract (R r) (R.views ns all) parent child

end ConvexOrthogonal.SPQR
