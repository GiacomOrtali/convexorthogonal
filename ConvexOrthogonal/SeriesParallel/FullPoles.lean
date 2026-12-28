import ConvexOrthogonal.SeriesParallel.Interior
import ConvexOrthogonal.GeneralBiconnected.LensBoundary

/-! §4.4. Recover both pole blocks from purely local incidence data.
For a P-composition the nonempty outside set identifies the same
vertex of the full graph in the child and in the parent. -/
namespace ConvexOrthogonal
open PartialShape
variable {E : Type} {H G : Plane E} {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}

abbrev Named (H : Plane E) (u v : PoleSpec (Dart E)) := u.OnGraph H ∧ v.OnGraph H

theorem PoleSpec.parent {a u : PoleSpec (Dart E)} {xs ys : List (Dart E)}
    (part : H.Partitions) (hp : a.OnGraph H) (hu : u.OnGraph H)
    (hx : xs.Perm a.inside) (hy : (ys ++ u.outside).Perm a.outside) :
    (xs ++ ys).Perm u.inside := by
  obtain ⟨l,hl,el⟩ := hp
  obtain ⟨r,hr,er⟩ := hu
  have p := (hx.append hy).trans el
  rw [← List.append_assoc] at p
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ u.outside_ne
  have eq := Lens.Boundary.unique part hl hr (p.mem_iff.mp (List.mem_append_right _ hi))
    (er.mem_iff.mp (List.mem_append_right _ hi))
  subst l
  exact (List.perm_append_right_iff u.outside).mp (p.trans er.symm)

namespace Region
variable {P Q R : Region E}

def Marked (P : Region E) (u v : PoleSpec (Dart E)) :=
  ∀ G l r, P G l r → AtPole G r.start u ∧ AtPole G l.start v

theorem Marked.edge {d : Dart E} (hu : u.inside = [d]) (hv : v.inside = [d.twin]) :
    Marked (ConvexOrthogonal.Q.region d) u v := by
  rintro _ _ _ ⟨rfl,rfl,rfl⟩
  exact ⟨⟨[d],⟨rfl,[],[d],List.mem_cons_self,rfl⟩,by rw [hu]⟩,
    ⟨[d.twin],⟨rfl,[],[d.twin],List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩,by rw [hv]⟩⟩

private theorem kept {d : Dart E} (p : AtPole G d u) (c : Series.Branch G)
    (sep : d ∉ c.darts) (sub : c.others ⊆ H.vertices) : AtPole H d u := by
  obtain ⟨a,⟨ha,x,y,h,e⟩,hp⟩ := p
  refine ⟨a,⟨ha,x,y,sub ?_,e⟩,hp⟩
  rcases List.mem_cons.mp (c.split.mem_iff.mp h) with eq|inRest
  · have hm : d ∈ y ++ x := by rw [e]; exact List.mem_of_mem_head? ha
    have hh := List.perm_append_comm.mem_iff.mp hm
    rw [eq] at hh
    exact (sep (by rw [Series.Branch.darts,← c.block]; exact List.perm_append_comm.mem_iff.mp hh)).elim
  · exact inRest

theorem Marked.series (p : Marked P u w) (q : Marked Q w' v) :
    Marked (Region.series P Q w w') u v := by
  rintro _ _ _ ⟨G,K,c,h,k,_,rfl,_,rfl,rfl⟩
  exact ⟨kept (p _ _ _ h).1 c.A c.distinctU
      (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_left _ hx)),
    kept (q _ _ _ k).2 c.B c.distinctV
      (fun _ hx => List.mem_cons_of_mem _ (List.mem_append_right _ hx))⟩

private theorem at_parallel {K : Plane E} (c : Parallel.Cut G K) (hp : H.Partitions)
    (b : Named H ub vb) (s : Named H u v) (cov : c.Covers ua va ub vb u v) :
    AtPole c.graph c.B.right.start u ∧ AtPole c.graph c.A.left.start v := by
  obtain ⟨_,_,_,_,bu,bo,bv,bw⟩ := cov
  have hu := PoleSpec.parent hp b.1 s.1 bu bo
  have hv := List.perm_append_comm.trans (PoleSpec.parent hp b.2 s.2 bv bw)
  refine ⟨⟨_,⟨?_,[],_,List.mem_cons_self,List.append_nil _⟩,hu⟩,
    ⟨_,⟨?_,[],_,List.mem_cons_of_mem _ List.mem_cons_self,List.append_nil _⟩,hv⟩⟩
  · rw [← c.B.startU]; rfl
  · rw [← c.A.startV]; rfl

theorem Marked.parallel (hp : H.Partitions) (b : Named H ub vb) (s : Named H u v) :
    Marked (Region.parallel P Q ua va ub vb u v) u v := by
  rintro _ _ _ ⟨G,K,c,_,_,cov,rfl,_,rfl,rfl⟩
  exact at_parallel c hp b s cov

theorem Marked.triple (hp : H.Partitions) (z : Named H uc vc) (s : Named H u v) :
    Marked (Region.triple P Q R ua va ub vb uc vc u v) u v := by
  rintro _ _ _ ⟨G,K,J,c,_,_,_,⟨_,_,_,cov⟩,rfl,_,rfl,rfl⟩
  exact at_parallel c.second hp z s cov

theorem Marked.either (p : Marked P u v) (q : Marked Q u v) :
    Marked (Region.either P Q) u v := fun G l r h => Or.elim h (p G l r) (q G l r)

theorem Marked.both (hp : H.Partitions) (a : Named H ua va) (b : Named H ub vb) (s : Named H u v) :
    Marked (Region.both P Q ua va ub vb u v) u v :=
  (Marked.parallel hp b s).either (Marked.parallel hp a s)

theorem Marked.six (hp : H.Partitions) (a : Named H ua va) (b : Named H ub vb)
    (z : Named H uc vc) (s : Named H u v) :
    Marked (Region.six P Q R ua va ub vb uc vc u v) u v :=
  (Marked.triple hp z s).either ((Marked.triple hp b s).either ((Marked.triple hp z s).either
    ((Marked.triple hp a s).either ((Marked.triple hp b s).either (Marked.triple hp a s)))))
end Region

namespace SPQR
variable {N V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}

theorem Gate.marked (g : Gate D L d u v)
    (sub : (j : Wire D) → d.Child j.1 → Subplan L j) (part : H.Partitions)
    (poles : ∀ i, Named H (L i).1 (L i).2) (s : Named H u v)
    (ih : ∀ j h, Region.Marked (sub j h).region (L j).1 (L j).2) :
    Region.Marked (g.tree sub).region u v := by
  cases g with
  | edge _ _ hu hv => exact .edge hu hv
  | series _ p _ => exact (ih _ p.cx).series (ih _ p.cy)
  | both _ p _ => exact .both part (poles p.x) (poles p.y) s
  | six _ p _ => exact .six part (poles p.x) (poles p.y) (poles p.z) s

theorem Instructions.marked (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (part : H.Partitions) (poles : ∀ i, Named H (L i).1 (L i).2) (i : Wire D) :
    Region.Marked (I.expand ns all i).region (L i).1 (L i).2 := by
  rw [expand]
  apply Gate.marked _ _ part poles (poles i)
  intro j hj
  exact Instructions.marked I ns all part poles j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

end SPQR
end ConvexOrthogonal
