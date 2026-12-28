import ConvexOrthogonal.SeriesParallel.Gates

/-! §4.5. Vertex incidence of the computed expansion, apart from the two
open pole blocks. A series junction uses one actual vertex, while a
parallel composition introduces no new interior vertex. -/
namespace ConvexOrthogonal
variable {E : Type} {H G : Plane E} {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}

def PoleSpec.OnGraph (u : PoleSpec (Dart E)) (H : Plane E) :=
  ∃ l ∈ H.vertices, (u.inside ++ u.outside).Perm l

namespace Region
variable {P Q R : Region E}
def Interior (H : Plane E) (P : Region E) :=
  ∀ G l r, P G l r → ∀ k ∈ G.vertices, l.start ∉ k → r.start ∉ k →
    ∃ v ∈ H.vertices, k.Perm v

theorem Interior.edge (d : Dart E) : Interior H (ConvexOrthogonal.Q.region d) := by
  rintro _ _ _ ⟨rfl,rfl,rfl⟩ k hk a b
  simp [ConvexOrthogonal.Q.graph] at hk
  rcases hk with rfl|rfl
  · exact (b List.mem_cons_self).elim
  · exact (a List.mem_cons_self).elim

theorem Interior.series (p : Interior H P) (q : Interior H Q) (wH : w.OnGraph H) :
    Interior H (Region.series P Q w w') := by
  rintro _ _ _ ⟨G,K,c,h,k,cov,rfl,_,rfl,rfl⟩ l hl left right
  rcases List.mem_cons.mp hl with rfl|other
  · obtain ⟨a,ha,pa⟩ := wH
    exact ⟨a,ha,(cov.1.append cov.2.1).trans pa⟩
  rcases List.mem_append.mp other with ha|hb
  · exact p G _ _ h l (c.A.split.mem_iff.mpr (List.mem_cons_of_mem _ ha))
      (fun hi => c.A.other_fact ha hi c.left.symm) right
  · exact q K _ _ k l (c.B.split.mem_iff.mpr (List.mem_cons_of_mem _ hb))
      left (fun hi => c.B.other_fact hb hi c.right.symm)

theorem Interior.branch (p : Interior H P) (c : Parallel.Branch G)
    (pc : P G c.left c.right) (k) (hk : k ∈ c.others) : ∃ v ∈ H.vertices, k.Perm v :=
  p G _ _ pc k (c.U.split.mem_iff.mpr (List.mem_cons_of_mem _
    (c.split.mem_iff.mpr (List.mem_cons_of_mem _ hk))))
    (fun h => (c.other hk h).2 c.startV.symm) (fun h => (c.other hk h).1 c.startU.symm)

theorem Interior.parallel (p : Interior H P) (q : Interior H Q) :
    Interior H (Region.parallel P Q ua va ub vb u v) := by
  rintro _ _ _ ⟨G,K,c,h,k,_,rfl,_,rfl,rfl⟩ l hl left right
  rcases List.mem_cons.mp hl with rfl|other
  · exact (right (List.mem_append_left _ (by rw [← c.B.startU]; exact List.mem_cons_self))).elim
  rcases List.mem_cons.mp other with rfl|tail
  · exact (left (List.mem_append_left _ (by rw [← c.A.startV]; exact List.mem_cons_self))).elim
  exact (List.mem_append.mp tail).elim (p.branch c.A h l) (q.branch c.B k l)

theorem Interior.triple (p : Interior H P) (q : Interior H Q) (r : Interior H R) :
    Interior H (Region.triple P Q R ua va ub vb uc vc u v) := by
  rintro _ _ _ ⟨G,K,I,c,h,k,t,_,rfl,_,rfl,rfl⟩ l hl left right
  rw [c.vertices_eq] at hl
  rcases List.mem_cons.mp hl with rfl|other
  · exact (right (List.mem_append_left _ (by rw [← c.Z.startU]; exact List.mem_cons_self))).elim
  rcases List.mem_cons.mp other with rfl|tail
  · exact (left (List.mem_append_left _ (List.mem_append_left _
      (by rw [← c.X.startV]; exact List.mem_cons_self)))).elim
  rcases List.mem_append.mp tail with a|b
  · exact (List.mem_append.mp a).elim (p.branch c.X h l) (q.branch c.Y k l)
  · exact r.branch c.Z t l b

theorem Interior.either (p : Interior H P) (q : Interior H Q) :
    Interior H (Region.either P Q) := fun G l r h => Or.elim h (p G l r) (q G l r)

theorem Interior.both (p : Interior H P) (q : Interior H Q) :
    Interior H (Region.both P Q ua va ub vb u v) :=
  (p.parallel q).either (q.parallel p)

theorem Interior.six (p : Interior H P) (q : Interior H Q) (r : Interior H R) :
    Interior H (Region.six P Q R ua va ub vb uc vc u v) :=
  (p.triple q r).either ((p.triple r q).either ((q.triple p r).either
    ((q.triple r p).either ((r.triple p q).either (r.triple q p)))))
end Region

namespace SPQR
variable {N V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}

theorem Gate.interior (g : Gate D L d u v)
    (sub : (j : Wire D) → d.Child j.1 → Subplan L j)
    (poles : ∀ i, (L i).2.OnGraph H)
    (ih : ∀ j h, Region.Interior H (sub j h).region) :
    Region.Interior H (g.tree sub).region := by
  cases g with
  | edge a _ _ _ => exact .edge a
  | series _ p _ => exact (ih _ p.cx).series (ih _ p.cy) (poles _)
  | both _ p _ => exact (ih _ p.cx).both (ih _ p.cy)
  | six _ p _ => exact (ih _ p.cx).six (ih _ p.cy) (ih _ p.cz)

theorem Instructions.interior (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (poles : ∀ i, (L i).2.OnGraph H) (i : Wire D) :
    Region.Interior H (I.expand ns all i).region := by
  rw [expand]
  apply Gate.interior _ _ poles
  intro j hj
  exact Instructions.interior I ns all poles j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

end SPQR
end ConvexOrthogonal
