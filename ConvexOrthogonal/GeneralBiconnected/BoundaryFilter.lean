import ConvexOrthogonal.GeneralBiconnected.BoundaryEvery
import ConvexOrthogonal.SeriesParallel.BoundaryInduced

/-! §4.1 le:boundary-faces. Filter the rotation of the full
embedding to the edges of an expansion. Certify the order including
the two pole blocks, with no bound on bends or degrees. -/
namespace ConvexOrthogonal
open Plane PartialShape
variable {E : Type} {a b : List (Dart E)}

theorem CyclicFactor.retained (p : Dart E → Bool) (h : CyclicFactor a b)
    (nd : b.Nodup) (inA : ∀ i ∈ a, p i = true)
    (out : ∀ i ∈ b, p i = true → i ∈ a) : a.IsRotated (b.filter p) := by
  obtain ⟨x,y,rfl,j,k,e⟩ := h
  have f : (y ++ x).filter p = a := by
    have ns := (List.perm_append_comm (l₁:=x) (l₂:=y)).nodup nd
    have sub (i) (m : i ∈ j ++ a ++ k) (v : p i = true) : i ∈ a :=
      out i (List.perm_append_comm.mem_iff.mp (e ▸ m)) v
    rw [← e,List.nodup_append,List.nodup_append] at ns
    have lj : j.filter p = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i m v
      exact ns.1.2.2 i m i (sub i (by simp [m]) v) rfl
    have rk : k.filter p = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i m v
      exact ns.2.2 i (List.mem_append_right _ (sub i (by simp [m]) v)) i m rfl
    rw [← e,List.filter_append,List.filter_append,lj,rk,List.filter_eq_self.mpr inA]
    simp
  rw [← f,List.filter_append,List.filter_append]
  exact List.isRotated_append

def Plane.Induced [DecidableEq E] (G B : Plane E) :=
  ∀ a ∈ B.vertices, ∃ t ∈ G.vertices,
    a.IsRotated (t.filter (fun x => decide (x.1 ∈ B.edges)))

namespace SPQR
variable {N V : Type} {D : Data N E V} {H G B : Plane E} {l r : Side E}
    {w : Wire D} {F : Wire D → Region E} {A : Wire D → Frame E → Prop}
    {c : Cuts D H} {d : Direction D.tree} {x : Dart E}

private theorem port_order {u : PoleSpec (Dart E)}
    (p : B.Partitions) (m : a ∈ B.vertices) (xA : x ∈ a) (mark : AtPole B x u) :
    ∃ ys, a.IsRotated (x :: ys) ∧ (x :: ys).Perm u.inside := by
  obtain ⟨_,⟨he,z,t,mz,rfl⟩,hp⟩ := mark
  obtain ⟨ys,e⟩ := List.head?_eq_some_iff.mp he
  have eq := Lens.Boundary.unique p m mz xA (List.perm_append_comm.mem_iff.mp
    (List.mem_of_mem_head? he))
  exact ⟨ys,by rw [eq,← e]; exact List.isRotated_append,by rw [← e]; exact hp⟩

private theorem pole_subset {j : Bool} (hg : H.Embeds G) (v : b ∈ G.vertices)
    (ha : a.Perm (c.spec d j).inside) (sub : a ⊆ b) :
    ∀ i ∈ b, SideOf D d i.1 → i ∈ a := by
  obtain ⟨row,m,p⟩ := hg.same b v
  obtain ⟨z,mz,pz⟩ := c.named d j
  obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (c.spec d j).inside_ne
  have e := Lens.Boundary.unique c.input.part m mz (p.mem_iff.mp (sub (ha.mem_iff.mpr hi)))
    (pz.mem_iff.mp (List.mem_append_left _ hi))
  subst z
  intro t ht inside
  apply ha.mem_iff.mpr
  have hit := pz.mem_iff.mpr (p.mem_iff.mp ht)
  rcases List.mem_append.mp hit with h|h
  · exact h
  exact ((D.partition d.edge _).mp inside (((c.port d j).outside t).mp h).1).elim

variable [DecidableEq E]

theorem Surface.induced (s : Situated H c.ports F A w) (hg : H.Embeds G)
    (m : F w B l r) (paths : G.Carried B l r) : G.Induced B := by
  have p := s.parts _ _ _ m
  have cut := s.outer _ _ _ m
  obtain ⟨u,v⟩ := s.marked _ _ _ m
  obtain ⟨_,own,tracks⟩ := s.side.edges
  obtain ⟨edges,rot⟩ := tracks _ _ _ m
  have full (x : Dart E) : x ∈ darts G.edges :=
    (mem_darts x _).mpr (hg.edges.mem_iff.mpr (c.input.allEdges _))
  have start {x : Dart E} {spec : PoleSpec (Dart E)} (h : AtPole B x spec) :
      x ∈ spec.inside := by
    obtain ⟨_,k,f⟩ := h
    exact f.mem_iff.mp (List.mem_of_mem_head? k.1)
  have diff := c.separate w
  intro a ma
  have each (x : Dart E) (hx : x ∈ a) : x.1 ∈ B.edges :=
    (mem_darts _ _).mp (p.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,ma,hx⟩))
  have take (x : Dart E) (ys) (cycle : a.IsRotated (x :: ys))
      (nl : l.start ∉ ys) (nr : r.start ∉ ys)
      (rest : ∀ b ∈ G.vertices, x :: ys ⊆ b → ∀ i ∈ b, SideOf D w.1 i.1 → i ∈ x :: ys) :
      ∃ b ∈ G.vertices, a.IsRotated (b.filter (fun i => decide (i.1 ∈ B.edges))) := by
    obtain ⟨b,hb,fac⟩ := paths.block hg.rot hg.part p rot cut ma cycle (full _) nl nr
    refine ⟨b,hb,cycle.trans (fac.retained _ (Lens.Boundary.nodup hg.part hb)
      (fun i hi => decide_eq_true (each i (cycle.mem_iff.mpr hi))) ?_)⟩
    exact fun i hi e => rest _ hb fac.subset i hi
      ((own.2 i.1).mp (edges.mem_iff.mp (of_decide_eq_true e)))
  by_cases hr : r.start ∈ a
  · obtain ⟨ys,k,perm⟩ := port_order p ma hr u
    exact take _ _ k (fun h => diff _ (perm.mem_iff.mp (List.mem_cons_of_mem _ h)) (start v))
      (List.nodup_cons.mp (k.perm.nodup (Lens.Boundary.nodup p ma))).1
      (fun _ hb sub => pole_subset (c:=c) (d:=w.1) (j:=w.2) hg hb perm sub)
  by_cases hl : l.start ∈ a
  · obtain ⟨ys,k,perm⟩ := port_order p ma hl v
    exact take _ _ k (List.nodup_cons.mp (k.perm.nodup (Lens.Boundary.nodup p ma))).1
      (fun h => hr (k.mem_iff.mpr (List.mem_cons_of_mem _ h)))
      (fun _ hb sub => pole_subset (c:=c) (d:=w.1) (j:= !w.2) hg hb perm sub)
  obtain ⟨row,mem,pr⟩ := s.interior _ _ _ m a ma hl hr
  obtain ⟨x,ys,rfl⟩ := List.exists_cons_of_ne_nil (s.nonempty c.input m a ma)
  refine take x ys (.refl _) (fun h => hl (List.mem_cons_of_mem _ h))
    (fun h => hr (List.mem_cons_of_mem _ h)) ?_
  intro b hb sub i hi _
  obtain ⟨t,mt,pt⟩ := hg.same _ hb
  have e := Lens.Boundary.unique c.input.part mem mt (pr.mem_iff.mp List.mem_cons_self)
    (pt.mem_iff.mp (sub List.mem_cons_self))
  subst t
  exact pr.mem_iff.mpr (pt.mem_iff.mp hi)

end SPQR
end ConvexOrthogonal
