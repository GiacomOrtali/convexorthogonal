import ConvexOrthogonal.SeriesParallel.Frame
import ConvexOrthogonal.SeriesParallel.Wiring

/-! §§4.2–4.3. Realize the vertex rows prescribed by each local choice.
These incidence arguments are independent of any shape or table. -/
namespace ConvexOrthogonal.Frame
variable {E : Type} {G H I : Plane E} {l r m n o p : Side E} {x y z : Frame E}
  {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}

namespace Realized
variable (a : x.Realized G l r) (b : y.Realized H m n) (c : z.Realized I o p)

def seriesCut : Series.Cut G H := ⟨a.V,b.U,rfl,rfl,a.distinct,b.branch.outside⟩

def parallelCut : Parallel.Cut G H := ⟨a.branch,b.branch⟩

def tripleCut (nd : (G.edges ++ H.edges ++ I.edges).Nodup) : Triple.Cut G H I :=
  ⟨a.branch,b.branch,c.branch,nd⟩

theorem series_covers (fx : x.Fits u w) (fy : y.Fits w' v) (hw : w.Junction w') :
    (a.seriesCut b).Covers w w' := by
  have ha : a.V.darts.Perm w.inside := a.dartsV.symm ▸ fx.2
  have hb : b.U.darts.Perm w'.inside := b.dartsU.symm ▸ fy.1
  exact ⟨ha,hb.trans hw.1,hb,ha.trans hw.2⟩

theorem series (nd : (G.edges ++ H.edges).Nodup) (rot : (a.seriesCut b).graph.FollowsRotation) :
    Realized (x.series y) (a.seriesCut b).graph (m.linked l) (r.linked n) := by
  refine ⟨(a.seriesCut b).partitions nd,(a.seriesCut b).euler,rot,rfl,?_,a.startU,b.startV,?_⟩
  · change ((a.branch.V.darts ++ b.branch.U.darts) ::
      ((x.U :: x.rest) ++ (y.V :: y.rest))).Perm (x.U :: y.V :: (x.V ++ y.U) :: (x.rest ++ y.rest))
    rw [a.dartsV,b.dartsU,List.cons_append]
    exact (List.Perm.cons _ (List.Perm.cons _ List.perm_middle)).trans
      ((List.Perm.swap _ _ _).trans (List.Perm.cons _ (.swap _ _ _)))
  · intro j hj
    exact (List.mem_append.mp hj).elim (a.nonempty j) (b.nonempty j)

private theorem pair_covers (k : Parallel.Cut G H)
    (au : k.A.U.darts.Perm ua.inside) (av : k.A.V.darts.Perm va.inside)
    (bu : k.B.U.darts.Perm ub.inside) (bv : k.B.V.darts.Perm vb.inside)
    (hu : ua.Pair ub u) (hv : va.Pair vb v) :
    k.Covers ua va ub vb u v :=
  ⟨au,(bu.append_right _).trans hu.first,av,(bv.append_right _).trans hv.first,
    bu,(au.append_right _).trans hu.second,bv,(av.append_right _).trans hv.second⟩

theorem parallel_covers (fx : x.Fits ua va) (fy : y.Fits ub vb)
    (hu : ua.Pair ub u) (hv : va.Pair vb v) :
    (a.parallelCut b).Covers ua va ub vb u v :=
  pair_covers _ (a.dartsU.symm ▸ fx.1) (a.dartsV.symm ▸ fx.2)
    (b.dartsU.symm ▸ fy.1) (b.dartsV.symm ▸ fy.2) hu hv

private theorem append_start {A : Type} {xs : List A} {d : A}
    (h : xs = d :: xs.tail) (ys : List A) : xs ++ ys = d :: (xs ++ ys).tail := by
  cases xs with
  | nil => contradiction
  | cons i l => exact congrArg (· :: (l ++ ys)) (List.cons.inj h).1

private theorem nonempty_parallel (k : Parallel.Cut G H)
    (a : ∀ w ∈ G.inner, w ≠ []) (b : ∀ w ∈ H.inner, w ≠ []) :
    ∀ w ∈ k.graph.inner, w ≠ [] := by
  intro j hj
  rcases List.mem_cons.mp hj with rfl|hj
  · simp [Side.darts]
  · exact (List.mem_append.mp hj).elim (a j) (b j)

theorem parallel (nd : (G.edges ++ H.edges).Nodup)
    (rot : (a.parallelCut b).graph.FollowsRotation) :
    Realized (x.parallel y) (a.parallelCut b).graph l n := by
  refine ⟨(a.parallelCut b).partitions nd,(a.parallelCut b).euler,rot,rfl,?_,
    append_start b.startU _,append_start a.startV _,nonempty_parallel _ a.nonempty b.nonempty⟩
  simp only [parallelCut,Parallel.Cut.graph,a.dartsU,b.dartsU,a.dartsV,b.dartsV]
  exact .refl _

theorem triple_covers (nd : (G.edges ++ H.edges ++ I.edges).Nodup)
    (fx : x.Fits ua va) (fy : y.Fits ub vb) (fz : z.Fits uc vc)
    (hu : ua.Group ub uc u) (hv : va.Group vb vc v) :
    (a.tripleCut b c nd).Covers ua va ub vb uc vc u v := by
  obtain ⟨mu,hu,gu⟩ := hu
  obtain ⟨mv,hv,gv⟩ := hv
  refine ⟨mu,mv,a.parallel_covers b fx fy hu hv,?_⟩
  apply pair_covers _ _ _ (c.dartsU.symm ▸ fz.1) (c.dartsV.symm ▸ fz.2) gu gv
  · change (b.branch.U.darts ++ a.branch.U.darts).Perm _
    rw [a.dartsU,b.dartsU]
    exact List.perm_append_comm.trans ((fx.1.append fy.1).trans hu.joint)
  · change (a.branch.V.darts ++ b.branch.V.darts).Perm _
    rw [a.dartsV,b.dartsV]
    exact (fx.2.append fy.2).trans hv.joint

theorem triple (nd : (G.edges ++ H.edges ++ I.edges).Nodup)
    (rot : (a.tripleCut b c nd).graph.FollowsRotation) :
    Realized (x.triple y z) (a.tripleCut b c nd).graph l p := by
  let k := a.tripleCut b c nd
  refine ⟨k.second.partitions nd,k.second.euler,rot,rfl,?_,append_start c.startU _,
    append_start (append_start a.startV _) _,nonempty_parallel k.second
      (nonempty_parallel k.first a.nonempty b.nonempty) c.nonempty⟩
  rw [Triple.Cut.vertices_eq]
  simp only [tripleCut,a.dartsU,b.dartsU,c.dartsU,a.dartsV,b.dartsV,c.dartsV]
  exact .refl _
end Realized

end ConvexOrthogonal.Frame
