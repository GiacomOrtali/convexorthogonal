import ConvexOrthogonal.GeneralBiconnected.InheritTriple
import ConvexOrthogonal.GeneralBiconnected.InheritRigid
import ConvexOrthogonal.GeneralBiconnected.RigidInputFlag

/-! §4 le:22. The restriction theorem for each incident child of
any oriented message of the decomposition. -/
namespace ConvexOrthogonal.SPQR
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
    {L : Ports D} {d j : Direction D.tree} {F : Wire D → Region E}
    {u v : PoleSpec (Dart E)} {i : Item E} {s : State u v}

theorem Gate.inherits (g : Gate D L d u v)
    (parent : (g.region F).items i) (hs : i.2.HasState s) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ HasChild i (F w) (L w).1 (L w).2 := by
  cases g with
  | edge a real _ _ =>
    exact (child.2 (D.leaf a.1 _ _ (by rw [real,← child.1]; exact D.tree.symm j.edge)
      (by rw [real]; exact d.edge))).elim
  | series _ p _ =>
    obtain ⟨x,y⟩ := seriesChildren (P:=F p.x) (Q:=F p.y) (a:=(L p.x).2) (b:=(L p.y).1) parent hs
    rcases p.all _ child with e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
  | both _ p _ =>
    obtain ⟨x,y⟩ := bothChildren (P:=F p.x) (Q:=F p.y) (a:=(L p.x).1) (b:=(L p.x).2)
      (c:=(L p.y).1) (d:=(L p.y).2) parent hs
    rcases p.all _ child with e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
  | six _ p _ =>
    obtain ⟨x,y,z⟩ := sixChildren (P:=F p.x) (Q:=F p.y) (R:=F p.z)
      (a:=(L p.x).1) (b:=(L p.x).2) (c:=(L p.y).1) (d:=(L p.y).2)
      (e:=(L p.z).1) (f:=(L p.z).2) parent hs
    rcases p.all _ child with e | e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
    · exact ⟨_,e.symm,z⟩

variable {c : Cuts D H} {r : Wire D}
    {q : State (c.ports r).1 (c.ports r).2}
    {K : N → Type} {R : Rotations K D c.ports} {ns : List N} {all : ∀ i, i ∈ ns}
    {W : N → Plane (Direction D.tree)}

theorem LocalOrder.inherits
    (p : LocalOrder J c.ports r.1 (c.ports r).1 (c.ports r).2)
    (sub : Wire D → View E) (inc : p.Incidences H (W r.1.src))
    (ih : ∀ w : Wire D, r.1.Child w.1 →
      Situated H c.ports (fun i => (sub i).region) (fun i => (sub i).frames) w)
    (parent : (p.view sub).region.items i) (hs : i.2.HasState q) (child : r.1.Child j) :
    ∃ w : Wire D, w.1 = j ∧ HasChild i (sub w).region (c.ports w).1 (c.ports w).2 := by
  cases p with
  | basic g => exact g.inherits (F:=fun j => (sub j).region) parent hs child
  | rigid m =>
    obtain ⟨x,hx,mem⟩ := parent
    exact RStep.inherits (inc.1 x hx) (fun j => ih _ (x.child j)) mem hs child

theorem Rotations.inherits (inc : ∀ w, (R w).Incidences H (W w.1.src))
    (parent : (R.regions ns all r).items i) (hs : i.2.HasState q) (child : r.1.Child j) :
    ∃ w : Wire D, w.1 = j ∧ HasChild i (R.regions ns all w) (c.ports w).1 (c.ports w).2 := by
  rw [regions,R.equation] at parent
  exact LocalOrder.inherits (W:=W) (R r) (R.views ns all) (inc r)
    (fun w _ => situated c.input c.all_named inc ns all w) parent hs child

end ConvexOrthogonal.SPQR
