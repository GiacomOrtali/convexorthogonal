import ConvexOrthogonal.GeneralBiconnected.LensMirrorShape

/-! §5.2. The reflected representation has full port records of the same
two specifications. An open simple path remains simple after reversal,
including its newly exposed first dart at the old endpoint. -/

namespace ConvexOrthogonal.Lens.Mirror
open Plane Plane.Outer PartialShape
variable {E : Type} [DecidableEq E] {G : Plane E} {p : PartialShape G}
  {a : Side E} {x y d : Dart E} {u v : PoleSpec (Dart E)}
  {r : PortRecord u} {t : PortRecord v} {s : State u v}

omit [DecidableEq E] in
private theorem perm_block (h : p.MatchesAt d r) :
    ∃ b ∈ G.vertices, b.Perm r.block ∧ d ∈ b := by
  obtain ⟨hd,i,j,hij,e⟩ := h.spec.1
  have pm : (i ++ j).Perm r.block := by rw [← e]; exact List.perm_append_comm
  exact ⟨_,hij,pm,pm.mem_iff.mpr (List.mem_of_mem_head? hd)⟩

theorem at_pole (h : p.MatchesAt d r) (he : rotation G x = d) :
    AtPole (graph G) x u ∧ u.outside.length + 1 ≤ p.angle (rotation G x) := by
  obtain ⟨b,hb,hp,hd⟩ := perm_block h
  have hx : x ∈ b.reverse := by rw [List.mem_reverse,← mem_vertex p.partition hb,he]; exact hd
  obtain ⟨i,j,e⟩ := List.mem_iff_append.mp hx
  refine ⟨⟨(x :: j) ++ i,⟨rfl,i,x :: j,?_,rfl⟩,?_⟩,?_⟩
  · exact List.mem_map.mpr ⟨_,hb,e⟩
  · apply List.perm_append_comm.trans
    rw [← e]
    exact (List.reverse_perm b).trans (hp.trans r.block_perm)
  · rw [he,← h.spec.2.2]
    have := r.degree_lower
    omega

theorem Path.simple (h : Path G a y) (m : p.MatchesAt y t)
    (hs : G.SimpleFace a.darts) (he : ∀ i ∈ a.darts, i ∉ t.block) :
    (graph G).SimpleFace (side a).darts := by
  obtain ⟨b,hb,hp,hy⟩ := perm_block m
  have out (l) (hl : l ∈ G.vertices) (hn : y ∈ l) (d) (hd : d ∈ l) (hr : d ∈ a.rest) :
      False := by
    have eq := Boundary.unique p.partition hl hb hn hy
    exact he d (List.mem_cons_of_mem _ hr) (hp.mem_iff.mp (eq ▸ hd))
  apply simple_map p.partition (a := y :: a.rest)
  · intro l hl i hi j hj il jl
    rcases List.mem_cons.mp il with rfl | ir <;> rcases List.mem_cons.mp jl with rfl | jr
    · rfl
    · exact False.elim (out _ hl hi _ hj jr)
    · exact False.elim (out _ hl hj _ hi ir)
    · exact hs _ hl _ hi _ hj (List.mem_cons_of_mem _ ir) (List.mem_cons_of_mem _ jr)
  · intro i hi
    have hj : rotation G i ∈ (side a).darts.map (rotation G) := List.mem_map_of_mem hi
    simpa [Side.darts,h.image.1,h.image.2] using hj

theorem Path.finish (h : Path G a y) (m : p.MatchesAt a.start r)
    (hs : G.SimpleFace a.darts) (hn : a.darts.Nodup) (he : y ∉ r.block)
    (q : PortRecord u) : ∀ i ∈ (side a).darts, i ∉ q.block := by
  obtain ⟨b,hb,hp,hd⟩ := perm_block m
  intro i hi hm
  have hi' : i ∈ b := hp.mem_iff.mpr (r.block_perm.mem_iff.mpr (q.block_perm.mem_iff.mp hm))
  have hi'' := (mem_vertex p.partition hb).mpr hi'
  have hj : rotation G i ∈ (side a).darts.map (rotation G) := List.mem_map_of_mem hi
  rw [Side.darts,List.map_cons,h.image.1,h.image.2,List.mem_cons,List.mem_reverse] at hj
  rcases hj with e | hr
  · exact he (hp.mem_iff.mp (e ▸ hi''))
  · have eq := hs b hb _ hd _ hi'' List.mem_cons_self (List.mem_cons_of_mem _ hr)
    exact (List.nodup_cons.mp hn).1 (eq.symm ▸ hr)

theorem realize (hs : p.HasState s) (hf : G.FollowsRotation)
    (reg : Parallel.RegularSides p s.portU s.portV) (ht : p.kind = .II) :
    ∃ (q : PartialShape (graph G)) (z : State u v), q.HasState z ∧ q.kind = .II ∧
      Parallel.RegularSides q z.portU z.portV ∧ q.L = p.R.reverse ∧ q.R = p.L.reverse ∧
      (graph G).cost q.shape = G.cost p.shape := by
  obtain ⟨hr,hl⟩ := paths p hf
  obtain ⟨_,_,_,mu,mv⟩ := hs
  have nd := p.partition.outer_nodup
  rw [p.cut,List.nodup_append] at nd
  let q := reflected p hf ht
  obtain ⟨z,hz⟩ := (q.exists_state u v).mpr
    ⟨at_pole mu hl.image.1,at_pole mv hr.image.1⟩
  refine ⟨q,z,hz,rfl,?_,hr.word _,hl.word _,cost _ _⟩
  exact ⟨simple_inner p.partition hf reg.inner,hr.simple mv reg.right reg.right_end,
    hl.simple mu reg.left reg.left_end,
    hr.finish mu reg.right nd.1 (reg.left_end _ List.mem_cons_self) _,
    hl.finish mv reg.left nd.2.1 (reg.right_end _ List.mem_cons_self) _⟩

end ConvexOrthogonal.Lens.Mirror
