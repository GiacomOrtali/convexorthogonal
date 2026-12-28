import ConvexOrthogonal.GeneralBiconnected.TrimInterval
import ConvexOrthogonal.SeriesParallel.BoundaryCarry

/-! §4.1 le:boundary-faces. The occurrence of a child in a rigid
face is read directly from the bank lists, prior to assigning angles.
Pass to an arbitrary descendant of the marked root. -/
namespace ConvexOrthogonal.SPQR
open Oracle
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
    {L : Ports D} {d j : Direction D.tree} {F : Wire D → Region E}
    {u v : PoleSpec (Dart E)}

theorem RStep.carry (R : RStep D d J)
    (parent : H.Carries (R.region F)) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ H.Carries (F w) := by
  obtain ⟨_,_,_,⟨X,mem,rfl,rfl,rfl⟩,hl,hr,i⟩ := parent
  obtain ⟨a,e⟩ := R.all j child
  have one (x : J × Bank) : H.ContainsPath ((R.patch X).route x).darts := by
    have hm : x ∈ R.order.faces.flatten := by
      apply R.planar.walks.mem_iff.mpr
      exact List.mem_flatMap.mpr ⟨x.1,R.order.all _,by rcases x with ⟨_,_|_⟩ <;> simp⟩
    rw [ROrder.faces,List.flatten_cons,Seam.Routes.outer] at hm
    rcases List.mem_append.mp hm with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact hr.infix ((R.patch X).on_walk hx)
      · exact hl.infix ((R.patch X).on_walk hx)
    obtain ⟨xs,hs,h⟩ := List.mem_flatten.mp hx
    exact (i ((R.patch X).walk xs) (List.mem_append_left _ (List.mem_map_of_mem hs))).path.infix
      ((R.patch X).on_walk h)
  exact ⟨R.wire a,e,_,_,_,mem a,one (a,.left),one (a,.right),fun _ h =>
    i _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,R.order.all a,h⟩))⟩

theorem Gate.carry (g : Gate D L d u v)
    (parent : H.Carries (g.region F)) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ H.Carries (F w) := by
  cases g with
  | edge a real _ _ =>
    exact (child.2 (D.leaf a.1 _ _ (by rw [real,← child.1]; exact D.tree.symm j.edge)
      (by rw [real]; exact d.edge))).elim
  | series _ p _ =>
    obtain ⟨x,y⟩ := Plane.Carries.series (P:=F p.x) (Q:=F p.y) (a:=(L p.x).2) (b:=(L p.y).1) parent
    rcases p.all _ child with e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
  | both _ p _ =>
    obtain ⟨x,y⟩ := Plane.Carries.both (P:=F p.x) (Q:=F p.y) (a:=(L p.x).1) (b:=(L p.x).2)
      (c:=(L p.y).1) (d:=(L p.y).2) (u:=u) (v:=v) parent
    rcases p.all _ child with e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
  | six _ p _ =>
    obtain ⟨x,y,z⟩ := Plane.Carries.six (P:=F p.x) (Q:=F p.y) (R:=F p.z)
      (a:=(L p.x).1) (b:=(L p.x).2) (c:=(L p.y).1) (d:=(L p.y).2)
      (e:=(L p.z).1) (f:=(L p.z).2) (u:=u) (v:=v) parent
    rcases p.all _ child with e | e | e
    · exact ⟨_,e.symm,x⟩
    · exact ⟨_,e.symm,y⟩
    · exact ⟨_,e.symm,z⟩


variable {r : Wire D} {K : N → Type} {R : Rotations K D L}
    {ns : List N} {all : ∀ i, i ∈ ns}

theorem LocalOrder.carry (p : LocalOrder J L d u v)
    (sub : Wire D → View E) (parent : H.Carries (p.view sub).region) (child : d.Child j) :
    ∃ w : Wire D, w.1 = j ∧ H.Carries (sub w).region := by
  cases p with
  | basic g => exact g.carry (F:=fun j => (sub j).region) parent child
  | rigid m =>
    obtain ⟨G,l,t,⟨x,_,mem⟩,walks⟩ := parent
    exact RStep.carry x (F:=fun j => (sub j).region) ⟨G,l,t,mem,walks⟩ child

theorem Rotations.carry (parent : H.Carries (R.regions ns all r)) (child : r.1.Child j) :
    ∃ w : Wire D, w.1 = j ∧ H.Carries (R.regions ns all w) := by
  rw [regions,R.equation] at parent
  exact LocalOrder.carry (R r) (R.views ns all) parent child

theorem Rotations.carry_path (parent : H.Carries (R.regions ns all r))
    (path : Relation.ReflTransGen Direction.Child r.1 j) :
    ∃ w : Wire D, w.1 = j ∧ H.Carries (R.regions ns all w) := by
  induction path with
  | refl => exact ⟨r,rfl,parent⟩
  | tail _ child ih =>
    obtain ⟨w,rfl,h⟩ := ih
    exact carry h child

end ConvexOrthogonal.SPQR
