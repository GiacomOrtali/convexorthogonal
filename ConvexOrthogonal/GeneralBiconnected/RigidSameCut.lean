import ConvexOrthogonal.GeneralBiconnected.RigidFamily
import ConvexOrthogonal.SeriesParallel.RemovalSame

/-! §5.6. A change of cyclic representatives inside a child is
invisible at the rigid step. Equality of the marked starts fixes the
two ordered blocks, and only the other rows need to be transported. -/
namespace ConvexOrthogonal
variable {E J : Type} {G H : Plane E}

theorem SameRows.append {X : Type} {a b c d : List (List X)}
    (p : SameRows a b) (q : SameRows c d) : SameRows (a ++ c) (b ++ d) := by
  refine ⟨by simp [p.length,q.length],?_,?_⟩
  · intro l hl
    rcases List.mem_append.mp hl with ha | hc
    · obtain ⟨w,hw,h⟩ := p.toRight _ ha
      exact ⟨w,List.mem_append_left _ hw,h⟩
    · obtain ⟨w,hw,h⟩ := q.toRight _ hc
      exact ⟨w,List.mem_append_right _ hw,h⟩
  · intro l hl
    rcases List.mem_append.mp hl with hb | hd
    · obtain ⟨w,hw,h⟩ := p.toLeft _ hb
      exact ⟨w,List.mem_append_left _ hw,h⟩
    · obtain ⟨w,hw,h⟩ := q.toLeft _ hd
      exact ⟨w,List.mem_append_right _ hw,h⟩

theorem SameRows.flatMap {X : Type} (ls : List J) {p q : J → List (List X)}
    (eq : ∀ j, SameRows (p j) (q j)) : SameRows (ls.flatMap p) (ls.flatMap q) := by
  induction ls with
  | nil => exact .refl _
  | cons j js ih => exact (eq j).append ih

namespace SameCut
variable {a : Series.Branch G} {b : Series.Branch H}
  {c : Parallel.Branch G} {d : Parallel.Branch H}

theorem branch (same : SameCut G H) (start : a.d = b.d) : a.darts = b.darts := by
  have po : PartialShape.PoleOrder H b.d a.darts :=
    same.order ⟨congrArg some start,a.before,a.after,a.split.mem_iff.mpr List.mem_cons_self,a.block⟩
  obtain ⟨hd,x,y,hv,e⟩ := po
  have mem : b.d ∈ x ++ y :=
    List.perm_append_comm.mem_iff.mp (by rw [e]; exact List.mem_of_mem_head? hd)
  have inside : b.d ∈ b.before ++ b.after :=
    List.perm_append_comm.mem_iff.mp (by rw [b.block]; exact List.mem_cons_self)
  have eq := Lens.Boundary.unique same.target hv (b.split.mem_iff.mpr List.mem_cons_self) mem inside
  have rot : a.darts.IsRotated b.darts := by
    rw [← e,Series.Branch.darts,← b.block]
    exact List.isRotated_append.trans (by rw [eq]; exact List.isRotated_append)
  exact same_start (List.nodup_append.mp a.nodup).1 rot hd

private theorem others_to (same : SameCut G H) (u : c.U.d = d.U.d) (v : c.V.d = d.V.d)
    {ds} (h : ds ∈ c.others) : ∃ w ∈ d.others, ds.IsRotated w := by
  have mem := c.U.split.mem_iff.mpr (List.mem_cons_of_mem _
    (c.split.mem_iff.mpr (List.mem_cons_of_mem _ h)))
  obtain ⟨w,hw,eq⟩ := same.vertices.toRight _ mem
  rcases List.mem_cons.mp (d.U.split.mem_iff.mp hw) with rfl | m
  · have yes : d.U.d ∈ d.U.before ++ d.U.after :=
      List.perm_append_comm.mem_iff.mp (by rw [d.U.block]; exact List.mem_cons_self)
    exact ((c.other h (eq.mem_iff.mpr yes)).1 u.symm).elim
  rcases List.mem_cons.mp (d.split.mem_iff.mp m) with rfl | m
  · have yes : d.V.d ∈ d.V.before ++ d.V.after :=
      List.perm_append_comm.mem_iff.mp (by rw [d.V.block]; exact List.mem_cons_self)
    exact ((c.other h (eq.mem_iff.mpr yes)).2 v.symm).elim
  exact ⟨w,m,eq⟩

theorem branches (same : SameCut G H) (l : c.left = d.left) (r : c.right = d.right) :
    c.U.darts = d.U.darts ∧ c.V.darts = d.V.darts ∧ SameRows c.others d.others := by
  have u := c.startU.trans ((congrArg Side.start r).trans d.startU.symm)
  have v := c.startV.trans ((congrArg Side.start l).trans d.startV.symm)
  refine ⟨same.branch u,same.branch v,?_,fun _ h => same.others_to u v h,?_⟩
  · have eq := same.vertices.length
    rw [c.U.split.length_eq,d.U.split.length_eq,List.length_cons,List.length_cons,
      c.split.length_eq,d.split.length_eq,List.length_cons,List.length_cons] at eq
    omega
  · intro ds h
    obtain ⟨w,hw,e⟩ := same.symm.others_to u.symm v.symm h
    exact ⟨w,hw,e.symm⟩

end SameCut

namespace SPQR.RStep
open Oracle
variable {N V : Type} {D : Data N E V} {d : Direction D.tree} (R : RStep D d J)
  {X Y : Parts J E}

structure Same (X Y : Parts J E) : Prop where
  cuts : ∀ j, SameCut (X.item j).1 (Y.item j).1
  left : ∀ j, (X.item j).2.left = (Y.item j).2.left
  right : ∀ j, (X.item j).2.right = (Y.item j).2.right

theorem substitute (same : Same X Y) :
    SameCut (R.expand X).graph (R.expand Y).graph ∧
    R.left X = R.left Y ∧ R.right X = R.right Y := by
  have equal (j) := (same.cuts j).branches (same.left j) (same.right j)
  have blocks : (R.expand X).block = (R.expand Y).block := by
    funext x
    rcases x with ⟨j,_|_⟩
    · exact (equal j).2.1
    · exact (equal j).1
  have routes : (R.patch X).route = (R.patch Y).route := by
    funext x
    rcases x with ⟨j,_|_⟩
    · exact same.left j
    · exact same.right j
  have walks : (R.patch X).walk = (R.patch Y).walk := by
    unfold Patch.walk
    rw [routes]
  have edges (ks : List J) : (ks.flatMap (fun j => (X.item j).1.edges)).Perm
      (ks.flatMap (fun j => (Y.item j).1.edges)) := by
    induction ks with
    | nil => exact .refl _
    | cons j js ih => exact (same.cuts j).edges.append ih
  refine ⟨⟨(R.expand X).partitions,(R.expand Y).partitions,edges R.order.keys,
    ?_,?_,congrFun walks _⟩,?_,?_⟩
  · have first : SameRows (R.order.rotations.map (List.flatMap (R.expand X).block))
        (R.order.rotations.map (List.flatMap (R.expand Y).block)) := by
      rw [blocks]; exact .refl _
    exact first.append (SameRows.flatMap R.order.keys
      (p:=fun j => (X.item j).2.others) (q:=fun j => (Y.item j).2.others)
      (fun j => (equal j).2.2))
  · have first : SameRows (R.order.inner.map (R.patch X).walk)
        (R.order.inner.map (R.patch Y).walk) := by
      rw [walks]; exact .refl _
    exact first.append (SameRows.flatMap R.order.keys
      (p:=fun j => (X.item j).1.inner) (q:=fun j => (Y.item j).1.inner)
      (fun j => (same.cuts j).inner))
  · rw [left,left,Patch.left,Patch.left,Patch.path,Patch.path,walks,routes]
  · rw [right,right,Patch.right,Patch.right,Patch.path,Patch.path,walks,routes]

end SPQR.RStep
end ConvexOrthogonal
