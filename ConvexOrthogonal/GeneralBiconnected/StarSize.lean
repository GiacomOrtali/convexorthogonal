import ConvexOrthogonal.GeneralBiconnected.MessageBounds
import ConvexOrthogonal.SeriesParallel.ArraySolver

/-! §5.6. Count all skeleton incidences on a normalized SPQR tree,
allowing arbitrary R degrees. The only normalization fact used below is
that every non-Q skeleton has at least three edges. -/
namespace ConvexOrthogonal.SPQR
open Finset
variable {N E V : Type} {D : Data N E V} {H : Plane E}
  [DecidableEq N] [DecidableEq E] [DecidableEq (Direction D.tree)]

def star (ds : List (Direction D.tree)) (n : N) :=
  ds.toFinset.filter fun x => x.src = n

variable {ns : List N} {ds : List (Direction D.tree)}

omit [DecidableEq E] in
theorem stars_sum (all : ∀ i, i ∈ ns) (nd : ds.Nodup) :
    (∑ i ∈ ns.toFinset, (star ds i).card) = ds.length := by
  simp only [star,Finset.card_eq_sum_ones,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp [all,List.toFinset_card_of_nodup nd]

def Normalized (D : Data N E V) [DecidableEq (Direction D.tree)] (ds : List (Direction D.tree)) :=
  ∀ n, D.kind n ≠ .Q → 3 ≤ (star ds n).card

omit [DecidableEq E] in
theorem star_pos (all : ∀ i, i ∈ ds) (ne : Nonempty (Direction D.tree)) (n : N) :
    0 < (star ds n).card := by
  obtain ⟨d⟩ := ne
  have move (x y : N) (h : x ≠ y) : ∃ z, D.tree.adj x z := by
    obtain ⟨z,hz,_⟩ := (Tree.branches (T:=D.tree) (a:=x) y).resolve_left (Ne.symm h)
    exact ⟨z,D.tree.symm hz⟩
  apply Finset.card_pos.mpr
  by_cases eq : n = d.src
  · exact ⟨d,mem_filter.mpr ⟨List.mem_toFinset.mpr (all d),eq.symm⟩⟩
  obtain ⟨z,hz⟩ := move n d.src eq
  exact ⟨⟨n,z,hz⟩,mem_filter.mpr ⟨List.mem_toFinset.mpr (all _),rfl⟩⟩

theorem Normalized.nodes (normal : Normalized D ds) (hi : H.Input) (nn : ns.Nodup)
    (all : ∀ n, n ∈ ns) (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    (ne : Nonempty (Direction D.tree)) :
    ns.length + 2 ≤ 2 * H.edges.length := by
  let qs := H.edges.toFinset.image D.q
  have size : qs.card ≤ H.edges.length := card_image_le.trans (List.toFinset_card_le _)
  have one (i : N) : 3 ≤ (star ds i).card + if i ∈ qs then 2 else 0 := by
    by_cases q : D.kind i = .Q
    · have hq : i ∈ qs := mem_image.mpr
        ⟨_,List.mem_toFinset.mpr (hi.allEdges _),D.inverse i q⟩
      have := star_pos full ne i
      rw [ite_eq_left hq]; omega
    · exact (normal i q).trans (Nat.le_add_right _ _)
  have bound := Finset.sum_le_sum (s:=ns.toFinset) (fun i _ => one i)
  rw [sum_const,smul_eq_mul,List.toFinset_card_of_nodup nn,sum_add_distrib,stars_sum all nd,
    ← sum_filter,sum_const,smul_eq_mul] at bound
  have part : (ns.toFinset.filter fun i => i ∈ qs).card ≤ H.edges.length :=
    (card_le_card (show (ns.toFinset.filter fun i => i ∈ qs) ⊆ qs from
      fun _ h => (mem_filter.mp h).2)).trans size
  obtain ⟨d⟩ := ne
  have := Direction.number_of_writes d.src ns all ds nd
  omega

theorem Normalized.total (normal : Normalized D ds) (hi : H.Input) (nn : ns.Nodup)
    (all : ∀ n, n ∈ ns) (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    (ne : Nonempty (Direction D.tree)) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    ds.length + 6 ≤ 8 * H.vertices.length ∧
    (∑ i ∈ ns.toFinset, (star ds i).card) + 6 ≤ 8 * H.vertices.length := by
  have := normal.nodes hi nn all nd full ne
  have := hi.part.max_edges deg
  obtain ⟨d⟩ := ne
  have := Direction.number_of_writes d.src ns all ds nd
  rw [stars_sum all nd]
  omega

end ConvexOrthogonal.SPQR
