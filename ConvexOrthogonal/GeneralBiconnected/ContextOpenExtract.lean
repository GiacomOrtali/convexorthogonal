import ConvexOrthogonal.GeneralBiconnected.ContextOpenPaths
import ConvexOrthogonal.GeneralBiconnected.ContextOpenKeys

/-! §4.1 le:21(b). The two path rows and the recovered stars
of an open disk give the required marked skeleton. -/
namespace ConvexOrthogonal.Oracle.Seam.OpenDisk
open SPQR
variable {E J : Type} {S : Seam J E} {p : Item E} (A : Pieces p S)

include A in
theorem Pieces.extract (rot : p.1.FollowsRotation) :
    ∃ T : Skeleton S, SameCut p.1 T.graph ∧
      p.2.left = S.left T.paths ∧ p.2.right = S.right T.paths := by
  obtain ⟨vs,pv,v⟩ := A.stars rot
  obtain ⟨P,ls,pw,l,r,w⟩ := A.split_paths
  have eq : vs.length + ls.length = S.keys.length + 1 := by
    have a := v.length
    have b := w.length
    have c := A.count
    have e := A.edges.length_eq
    have eu := p.2.euler
    simp only [List.length_append,List.length_map] at a b
    omega
  let T : Skeleton S :=
    ⟨A.arm,A.left,A.right,P,vs,ls,A.nd,pv,pw,eq⟩
  have k : T.block = A.star := by
    funext x
    rcases x with ⟨j,_|_⟩ <;> rfl
  refine ⟨T,⟨p.2.partition,T.partitions,A.edges.symm,?_,w,?_⟩,l,r⟩
  · change SameRows p.1.vertices (vs.map (List.flatMap T.block) ++ A.hidden)
    rw [k]
    exact v
  · rw [p.2.cut,l,r]
    exact T.cut.symm

include A in
theorem Pieces.shape_read [DecidableEq E] :
    (S.readback p.2.shape).shape = p.2.shape :=
  readback_shape (S:=S) (p:=p.2.shape)
    (fun e => congrArg (fun z => z.bends e) (A.copied _).shape)
    (fun d _ _ => congrArg (fun z => z.sector d) (A.copied _).shape)

end ConvexOrthogonal.Oracle.Seam.OpenDisk
