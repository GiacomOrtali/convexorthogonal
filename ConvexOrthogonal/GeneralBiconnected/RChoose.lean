import ConvexOrthogonal.GeneralBiconnected.RRows
import ConvexOrthogonal.GeneralBiconnected.RStarCuts

/-! §§2 and 5.4. Use a single triconnected embedding per node.
For every outgoing direction and either choice of the reference
dart there is a cut and a naming by the same Fin type at this node.
Both R orders and their physical reference faces are then defined. -/
namespace ConvexOrthogonal.SPQR
open Plane Plane.Outer
variable {N E V J U : Type} {D : Data N E V}

theorem RNames.of_length {W : Plane E} (h : W.Partitions) {m : ℕ}
    (length : W.edges.length = m) (pos : 0 < m) : Nonempty (RNames W.edges (Fin m)) := by
  classical
  have count : Fintype.card ↥W.edges.toFinset = m := by
    rw [Fintype.card_coe,List.toFinset_card_of_nodup h.unique,length]
  let f := Fintype.equivFinOfCardEq count
  let a := f.symm ⟨0,pos⟩
  let pick (i : E) : ↥W.edges.toFinset := if hi : i ∈ W.edges.toFinset then ⟨i,hi⟩ else a
  refine ⟨⟨fun i => f (pick i),fun j => (f.symm j).val,
    fun j => List.mem_toFinset.mp (f.symm j).property,?_,?_⟩⟩
  · intro i hi
    rw [Equiv.symm_apply_apply]
    simp [pick,hi]
  · intro j
    have hj := (f.symm j).property
    simp only [pick,dite_eq_left hj,Subtype.coe_eta,Equiv.apply_symm_apply]

variable [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    (B : Skeletons D ds) (full : ∀ i, i ∈ ds) (d : Direction D.tree)

abbrev Skeletons.Children (B : Skeletons D ds) (n : N) := Fin (B.size n - 1)

structure Skeletons.Opened (B : Skeletons D ds) (d : Direction D.tree) (b : Bool) where
  face : List (Dart (Direction D.tree))
  member : face ∈ (B.graph d.src).outer :: (B.graph d.src).inner
  cut : ((B.graph d.src).atFace face).Removal (d,b)
  star : RStar D cut
  names : RNames cut.edges (B.Children d.src)

namespace Skeletons.Opened
variable {d : Direction D.tree} {B : Skeletons D ds} {b : Bool} (o : B.Opened d b)
    (bits : B.Children d.src → Bool)

def mirrors := o.star.mirrors o.names bits

def faces (side : Bool) : (Templates.mirror (o.mirrors bits) side).CutFaces (B.graph d.src) :=
  o.star.onFace o.names bits o.member side

end Skeletons.Opened

variable [Fintype U] {A : Incidence U (Direction D.tree)}
    (R : A.Rows (B.graph d.src)) (tri : A.Triconnected)
    (faces : External.BiconnectedBoundaries U (Direction D.tree))
    (rigid : D.kind d.src = .R)

include full R tri faces rigid in
theorem Skeletons.opened (b : Bool) : Nonempty (B.Opened d b) := by
  have labels (y) : y ∈ (B.graph d.src).edges ↔ y.src = d.src := by
    rw [← List.mem_toFinset,B.labels d.src rigid,SPQR.star,Finset.mem_filter]
    simp [full y]
  obtain ⟨l,hl,hd⟩ := List.mem_flatten.mp (R.part.walks.mem_iff.mpr
    ((mem_darts (d,b) _).mpr ((labels d).mpr rfl)))
  obtain ⟨S⟩ := R.at_face hl
  have surf := S.surface tri faces
  have on : (d,b) ∈ ((B.graph d.src).atFace l).outer := hd
  obtain ⟨p,q,eq⟩ := List.mem_iff_append.mp on
  obtain ⟨r,_⟩ := removal_twin S.part S.rot S.no_loops
    (surf.once List.mem_cons_self on) p q eq
  have z : RStar D r := ⟨rigid,labels,surf,S.degree_three tri,S.joined tri faces r⟩
  have len : r.graph.edges.length = B.size d.src - 1 := by
    have le : B.size d.src = r.graph.edges.length + 1 := r.es.length_eq
    omega
  have pos : 0 < B.size d.src - 1 := by
    rw [← len]
    have ne := (mem_darts r.R.start _).mp (z.cut.part.vertices.mem_iff.mp
      (List.mem_flatten.mpr ⟨_,List.mem_cons_self,List.mem_cons_self⟩))
    exact List.length_pos_of_mem ne
  obtain ⟨n⟩ := RNames.of_length z.cut.part len pos
  exact ⟨⟨l,hl,r,z,n⟩⟩

end ConvexOrthogonal.SPQR
