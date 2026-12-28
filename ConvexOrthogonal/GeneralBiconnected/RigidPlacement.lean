import ConvexOrthogonal.GeneralBiconnected.RigidSelected
import ConvexOrthogonal.GeneralBiconnected.OracleBlockFilter

/-! §5.3. Recover the full exterior darts of every child block from
the cyclic lists of the skeleton and the two given parent records.
At a parent pole the omitted reference block is replaced by the
actual exterior of the parent, including its order. -/
namespace ConvexOrthogonal.SPQR.RStep.Selected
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

private theorem pole {G : Plane E} {i : Dart E} {xs ys : List (Dart E)}
    (hp : G.Partitions) (m : xs ∈ G.vertices) (ord : PoleOrder G i ys)
    (hd : xs.head? = some i) : xs = ys := by
  obtain ⟨h,a,b,n,rfl⟩ := ord
  have e := Lens.Boundary.unique hp m n (List.mem_of_mem_head? hd)
    (List.perm_append_comm.mem_iff.mp (List.mem_of_mem_head? h))
  exact SameCut.same_start (Lens.Boundary.nodup hp m) (by rw [e]; exact List.isRotated_append)
    (hd.trans h.symm)

theorem rows (hu : PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block)
    (hv : PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block) :
    R.order.first.flatMap (R.expand Y).block = q.portU.block ∧
    R.order.second.flatMap (R.expand Y).block = q.portV.block ∧
    ∀ xs ∈ R.order.vertices, Ordinary (R.left Y) (R.right Y) (xs.flatMap (R.expand Y).block) := by
  have partition := (R.expand Y).partitions
  have nd := partition.vertices.symm.nodup (Plane.darts_nodup _ partition.unique)
  have vs : (R.expand Y).graph.vertices =
      R.order.first.flatMap (R.expand Y).block :: R.order.second.flatMap (R.expand Y).block ::
      (R.order.vertices.map (List.flatMap (R.expand Y).block) ++
        R.order.keys.flatMap (fun j => (Y.item j).2.others)) := rfl
  have a : R.order.first.flatMap (R.expand Y).block = q.portU.block := pole partition
    (by rw [vs]; exact List.mem_cons_self) hu
    (List.head?_eq_some_iff.mpr ⟨_,R.order_first Y _ _⟩)
  have b : R.order.second.flatMap (R.expand Y).block = q.portV.block := pole partition
    (by rw [vs]; exact List.mem_cons_of_mem _ List.mem_cons_self) hv
    (List.head?_eq_some_iff.mpr ⟨_,R.order_first Y _ _⟩)
  refine ⟨a,b,?_⟩
  rw [vs,a,b,List.flatten_cons,List.flatten_cons,List.nodup_append,List.nodup_append] at nd
  intro xs m
  have hit {z} (h : z ∈ xs.flatMap (R.expand Y).block) :
      z ∈ (R.order.vertices.map (List.flatMap (R.expand Y).block) ++
        R.order.keys.flatMap (fun j => (Y.item j).2.others)).flatten :=
    List.mem_flatten.mpr ⟨_,List.mem_append_left _ (List.mem_map_of_mem m),h⟩
  exact ⟨fun h => nd.2.2 _ (List.mem_of_mem_head? hu.1) _ (List.mem_append_right _ (hit h)) rfl,
    fun h => nd.2.1.2.2 _ (List.mem_of_mem_head? hv.1) _ (hit h) rfl⟩

variable [DecidableEq J]

theorem place (sel : R.Selected Y F) (ih : ∀ j, Situated H L F A (R.wire j))
    (hp : H.Partitions) (wire : R.Wired H L u v)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (hu : PoleOrder (R.expand Y).graph (R.right Y).start q.portU.block)
    (hv : PoleOrder (R.expand Y).graph (R.left Y).start q.portV.block)
    (x : J × Bank) :
    Nonempty (Place (R.expand Y).graph (R.left Y) (R.right Y) q
      ((R.expand Y).branchAt x) (R.spec L x)) := by
  have spec : (R.spec L x).OnGraph H := by
    rcases x with ⟨j,_|_⟩
    · exact (poles _).2
    exact (poles _).1
  let c := (R.expand Y).branchAt x
  have bl : c.darts.Perm (R.spec L x).inside := sel.block ih x
  have mem : x ∈ R.order.rotations.flatten := by
    apply R.planar.vertices.mem_iff.mpr
    refine List.mem_flatMap.mpr ⟨x.1,R.order.all _,?_⟩
    rcases x with ⟨j,_|_⟩ <;> simp
  obtain ⟨a,b,ord⟩ := rows hu hv
  obtain ⟨xs,m,e⟩ := List.mem_flatten.mp mem
  obtain ⟨ls,rs,rfl⟩ := List.mem_iff_append.mp e
  let i := ls.flatMap (R.expand Y).block
  let j := rs.flatMap (R.expand Y).block
  have f : (ls ++ x :: rs).flatMap (R.expand Y).block = i ++ c.darts ++ j := by
    rw [List.flatMap_append,List.flatMap_cons,List.append_assoc]; rfl
  rcases List.mem_cons.mp m with first | m
  · rw [← first,f] at a
    obtain ⟨rest,h,t⟩ := at_cut hp spec bl uv.1 a.symm
    exact ⟨⟨rest,bl,h,.inr (.inl t)⟩⟩
  rcases List.mem_cons.mp m with second | m
  · rw [← second,f] at b
    obtain ⟨rest,h,t⟩ := at_cut hp spec bl uv.2 b.symm
    exact ⟨⟨rest,bl,h,.inr (.inr t)⟩⟩
  obtain ⟨t,mt,pt⟩ := wire.inside _ m
  have found := (sel.blocks ih _).trans pt
  have o := ord _ m
  have row : (ls ++ x :: rs).flatMap (R.expand Y).block ∈ (R.expand Y).graph.vertices :=
    List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
  rw [f,List.append_assoc] at found o row
  have perm : (c.darts ++ (j ++ i)).Perm (i ++ (c.darts ++ j)) := by
    rw [← List.append_assoc]; exact List.perm_append_comm
  refine ⟨⟨_,bl,remaining hp spec bl ⟨_,mt,perm.trans found⟩,.inl ⟨?_,?_⟩⟩⟩
  · exact ⟨rfl,i,c.darts ++ j,row,List.append_assoc _ _ _⟩
  exact ⟨fun z => o.1 (perm.mem_iff.mp z),fun z => o.2 (perm.mem_iff.mp z)⟩

end ConvexOrthogonal.SPQR.RStep.Selected
