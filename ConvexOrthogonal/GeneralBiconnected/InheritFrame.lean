import ConvexOrthogonal.GeneralBiconnected.Inherits
import ConvexOrthogonal.GeneralBiconnected.RigidPlacement

/-! §4 le:22. Read the actual port records of a rigid branch.
The child data are the original embedded branches, including
the original order of each chain away from the poles. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle PartialShape Angles
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {Y : Parts J E}
  {H : Plane E} {A : Wire D → Frame E → Prop} {u v : PoleSpec (Dart E)}
  {q : State u v}

private theorem remaining {G : Plane E} {b : Series.Branch G} {w : PoleSpec (Dart E)}
    (hp : H.Partitions) (spec : w.OnGraph H) (block : b.darts.Perm w.inside)
    {rest : List (Dart E)} (row : ∃ t ∈ H.vertices, (b.darts ++ rest).Perm t) :
    rest.Perm w.outside := by
  obtain ⟨t,mt,pt⟩ := row
  obtain ⟨l,ml,pl⟩ := spec
  have hb : b.d ∈ b.darts := List.mem_cons_self
  have e := Lens.Boundary.unique hp mt ml (pt.mem_iff.mp (List.mem_append_left _ hb))
    (pl.mem_iff.mp (List.mem_append_left _ (block.mem_iff.mp hb)))
  subst t
  exact (List.perm_append_left_iff _).mp ((block.symm.append_right _).trans (pt.trans pl.symm))

private theorem at_cut {G : Plane E} {b : Series.Branch G} {w p : PoleSpec (Dart E)}
    (hp : H.Partitions) (spec : w.OnGraph H) (block : b.darts.Perm w.inside)
    {a : PortRecord p} (parent : p.OnGraph H) {ls rs}
    (cut : a.block = ls ++ b.darts ++ rs) :
    ∃ rest, rest.Perm w.outside ∧ AtCut a b rest := by
  let rest := rs ++ a.rest ++ ls
  have hit : AtCut a b rest := ⟨_,_,cut,rfl⟩
  obtain ⟨t,m,p⟩ := parent
  exact ⟨rest,remaining hp spec block ⟨t,m,(AtCut.rotation hit).perm.trans
    (a.order_perm.trans p)⟩,hit⟩

theorem Belongs.frame (mem : R.Belongs Y F) (ih : ∀ j, Situated H L F A (R.wire j))
    (hp : H.Partitions) (wire : R.Wired H L u v)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (p : PartialShape (R.expand Y).graph)
    (hu : PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block)
    (hv : PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block)
    (x : J × Bank) :
    Angles.Frame ⟨_,p⟩ q ((R.expand Y).branchAt x) (R.spec L x) := by
  have spec : (R.spec L x).OnGraph H := by
    rcases x with ⟨j,_|_⟩
    · exact (poles _).2
    exact (poles _).1
  let c := (R.expand Y).branchAt x
  have bl : c.darts.Perm (R.spec L x).inside := by
    have h := mem.blocks ih [x]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,RStep.darts] at h
    exact h
  refine ⟨bl,?_⟩
  have here : x ∈ R.order.rotations.flatten := by
    apply R.planar.vertices.mem_iff.mpr
    refine List.mem_flatMap.mpr ⟨x.1,R.order.all _,?_⟩
    rcases x with ⟨j,_|_⟩ <;> simp
  obtain ⟨a,b,_⟩ := Selected.rows hu hv
  obtain ⟨xs,m,e⟩ := List.mem_flatten.mp here
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp e
  let i := ls.flatMap (R.expand Y).block
  let j := rs.flatMap (R.expand Y).block
  have f : (ls ++ x :: rs).flatMap (R.expand Y).block = i ++ c.darts ++ j := by
    rw [List.flatMap_append,List.flatMap_cons,List.append_assoc]; rfl
  rcases List.mem_cons.mp m with first | m
  · rw [← first,f] at a
    obtain ⟨_,h,l,r,e,rfl⟩ := at_cut hp spec bl uv.1 a.symm
    exact .inr (.inl ⟨l,r,e,h⟩)
  rcases List.mem_cons.mp m with second | m
  · rw [← second,f] at b
    obtain ⟨_,h,l,r,e,rfl⟩ := at_cut hp spec bl uv.2 b.symm
    exact .inr (.inr ⟨l,r,e,h⟩)
  obtain ⟨t,mt,pt⟩ := wire.inside _ m
  have found := (mem.blocks ih _).trans pt
  have row : (ls ++ x :: rs).flatMap (R.expand Y).block ∈ (R.expand Y).graph.vertices :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
  rw [f,List.append_assoc] at found row
  have perm : (c.darts ++ (j ++ i)).Perm (i ++ (c.darts ++ j)) := by
    rw [← List.append_assoc]; exact List.perm_append_comm
  exact .inl ⟨j ++ i,⟨rfl,i,c.darts ++ j,row,List.append_assoc _ _ _⟩,
    remaining hp spec bl ⟨_,mt,perm.trans found⟩⟩

end ConvexOrthogonal.SPQR.RStep
