import ConvexOrthogonal.GeneralBiconnected.FanLists

/-! §2 de:5. A complete list of directed tree edges, without
deduplication, for the refined decomposition. -/
namespace ConvexOrthogonal.SPQR.Cycles
open Direction
variable {N E V : Type} {D : Data N E V} (C : Cycles D) [DecidableEq N]
    {ns : List N} {ds : List (Direction D.tree)}

def directions (ns : List N) (ds : List (Direction D.tree)) :=
  let a := C.links ns
  ds.map C.lift ++ (a ++ a.map flip)

theorem directions_full (all : ∀ i, i ∈ ns) (full : ∀ d, d ∈ ds)
    (d : Direction C.refineData.tree) : d ∈ C.directions ns ds := by
  simp only [directions,List.mem_append]
  rcases d with ⟨x,y,h⟩
  change C.fan.Adj D.tree x y at h
  cases h with
  | across i j e =>
    exact .inl (List.mem_map.mpr ⟨⟨i,j,e⟩,full _,rfl⟩)
  | along i k l p =>
    rcases p with a|a
    · exact .inr (.inl (C.link_mem all k l a _))
    exact .inr (.inr (List.mem_map.mpr ⟨_,C.link_mem all l k a
      (Fan.Adj.along _ _ _ (.inl a)),rfl⟩))

theorem directions_nd (nd : ns.Nodup) (dd : ds.Nodup) : (C.directions ns ds).Nodup := by
  have inv : Function.Injective (flip (T:=C.refineData.tree)) := by
    intro x y h
    simpa using congrArg Direction.flip h
  have ld := C.links_nd nd
  refine List.nodup_append.mpr ⟨dd.map C.lift_inj,List.nodup_append.mpr
    ⟨ld,ld.map inv,?_⟩,?_⟩
  · intro x a z b eq
    subst z
    obtain ⟨y,m,rfl⟩ := List.mem_map.mp b
    have e := (C.is_link a).2
    have f := (C.is_link m).2
    change y.dst.2.val + 1 = y.src.2.val at e
    omega
  · intro x a z b eq
    subst z
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp a
    apply Fan.distinct d.edge
    rcases List.mem_append.mp b with h|h
    · exact (C.is_link h).1
    obtain ⟨y,m,e⟩ := List.mem_map.mp h
    change (C.lift d).src.1 = (C.lift d).dst.1
    rw [← e]
    exact (C.is_link m).1.symm

theorem lengths (ns : List N) (ds : List (Direction D.tree)) :
    (C.nodes ns).length = ns.length + (C.links ns).length ∧
    (C.directions ns ds).length = ds.length + 2 * (C.links ns).length := by
  constructor
  · induction ns with
    | nil => rfl
    | cons i ns ih =>
      simp only [nodes,points,links,List.flatMap_cons,List.length_append,
        List.length_map,List.length_finRange,List.length_cons] at *
      omega
  · simp [directions,Nat.two_mul]

end ConvexOrthogonal.SPQR.Cycles
