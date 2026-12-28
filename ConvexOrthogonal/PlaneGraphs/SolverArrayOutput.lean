import ConvexOrthogonal.PlaneGraphs.IndexNumbers
import ConvexOrthogonal.PlaneGraphs.RecoveryScan

/-! §§3.4 and 6. Realize the recovered shape by direct addressing.
Only addresses of listed edges and their available slots are read. -/
namespace ConvexOrthogonal.Plane.Report
open Indexing
variable {E : Type} [DecidableEq E] {G : Plane E}
variable (part : G.Partitions) (a : G.Numbers) (I : G.subdivision.Indices)

def unpack (u : G.subdivision.CornerIx → Angular) : SubDart E → Angular :=
  let keys := (List.finRange _).map (fun c => (BlockID.addr a (I.name c),u c))
  let v := scatter (⟨0,0⟩ : Angular) keys
  fun d => v[BlockID.addr a d]

theorem located (c : G.subdivision.CornerIx) : I.name c ∈ G.subdivision.vertices.flatten := by
  refine List.mem_flatten.mpr ⟨_,(I.vertex_lists _).mpr ⟨I.owner c,rfl⟩,?_⟩
  exact List.mem_map.mpr ⟨c,(I.at_vertex _ _).mpr rfl,rfl⟩

include part in
theorem unpack_eq (u : G.subdivision.CornerIx → Angular) {d : SubDart E}
    (hd : d ∈ G.subdivision.vertices.flatten) :
    unpack a I u d = (I.loadAngles u (List.finRange _)).2 d := by
  obtain ⟨l,m,h⟩ := List.mem_flatten.mp hd
  obtain ⟨v,rfl⟩ := (I.vertex_lists _).mp m
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp h
  rw [I.load_get _ _ _ (List.mem_finRange _)]
  apply read_scatter
  · exact List.mem_map.mpr ⟨c,List.mem_finRange _,rfl⟩
  intro t ht
  obtain ⟨k,_,e⟩ := List.mem_map.mp ht
  have eq := (BlockID.numbering part a).unique _ (located I k) _ (located I c) (Prod.mk.inj e).1
  rw [← (Prod.mk.inj e).2,I.unique eq]

def outerFlags (d : Dart E) : Bool := (Indexing.flags (marks a))[a.tag d.1]

def printArray (u : G.subdivision.CornerIx → Angular) :=
  let bits := Indexing.flags (marks a)
  emit (unpack a I u) (fun d => bits[a.tag d.1]) G.edges

include part in
theorem printed (u : G.subdivision.CornerIx → Angular) :
    printArray a I u =
      emit (I.loadAngles u (List.finRange _)).2 (mark G.outer).2 G.edges := by
  have same (e : E) (he : e ∈ G.edges) (b : Bool) :
      unpack a I u (.inl (e,b)) = (I.loadAngles u (List.finRange _)).2 (.inl (e,b)) := by
    obtain ⟨l,m,h⟩ := List.mem_flatten.mp (part.vertices.mem_iff.mpr
      ((mem_darts (e,b) _).mpr he))
    exact unpack_eq part a I _ (List.mem_flatten.mpr
      ⟨_,mem_real m,List.mem_map.mpr ⟨_,h,rfl⟩⟩)
  have virtual (e : E) (he : e ∈ G.edges) (i : ℕ) (hi : i ∈ List.range (G.slots e)) :
      unpack a I u (.inr (e,i,false)) =
        (I.loadAngles u (List.finRange _)).2 (.inr (e,i,false)) :=
    unpack_eq part a I _ (List.mem_flatten.mpr
      ⟨_,mem_virtual he hi,List.mem_cons_self⟩)
  suffices s : ∀ es : List E, es ⊆ G.edges →
      emit (unpack a I u) (outerFlags a) es =
        emit (I.loadAngles u (List.finRange _)).2 (mark G.outer).2 es from
    s _ (List.Subset.refl _)
  intro es sub
  unfold outerFlags
  induction es with
  | nil => rfl
  | cons e es ih =>
    have he : e ∈ G.edges := sub List.mem_cons_self
    have bits : (Indexing.flags (marks a))[a.tag e] = (mark G.outer).2 (e,true) :=
      Bool.eq_iff_iff.mpr ((Plane.marked part a e he).trans (marked _ _).symm)
    have h : (List.range (G.slots e)).filterMap
        (fun i => Angular.decode (unpack a I u (.inr (e,i,false)))) =
        (List.range (G.slots e)).filterMap
          (fun i => Angular.decode ((I.loadAngles u (List.finRange _)).2 (.inr (e,i,false)))) := by
      apply List.filterMap_congr
      intro i hi
      rw [virtual _ he _ hi]
    unfold slots at h
    simp only [emit,ih (fun _ m => sub (List.mem_cons_of_mem _ m)),
      bits,marked,Function.comp_apply,same _ he,h]

end ConvexOrthogonal.Plane.Report
