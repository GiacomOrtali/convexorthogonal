import ConvexOrthogonal.GeneralBiconnected.ContextOrder
import ConvexOrthogonal.GeneralBiconnected.Inherits

/-! §4 le:21(b). Read the sector between blocks directly from the
ambient shape at the departure dart. Substitution then overwrites
only the bends and internal sectors of the distinguished piece. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane Plane.Removal
variable {J E : Type} {S : Seam J E} {T : Skeleton S} {k : J} {x : Item E}
    {u v a b : PoleSpec (Dart E)} {s : State u v} {q : State a b}

def readback (S : Seam J E) (p : Shape E) : Seam J E :=
  {S with join := fun i => p.sector (S.route i).start}

def Skeleton.readback (T : Skeleton S) (p : Shape E) : Skeleton (S.readback p) where
  branch := T.branch
  left := T.left
  right := T.right
  paths := T.paths
  vertices := T.vertices
  inner := T.inner
  nodup := T.nodup
  atVertices := T.atVertices
  onWalks := T.onWalks
  euler := T.euler

theorem Replacement.readback (h : Replacement S k x s) (p : Shape E) :
    Replacement (S.readback p) k x s := ⟨h.used,h.fixed,h.old,h.fresh,h.regular⟩

theorem readback_shape [DecidableEq E] {p : Shape E}
    (bends : ∀ e, (S.item (S.owner e)).2.shape.bends e = p.bends e)
    (turns : ∀ d : Dart E, d ≠ (S.item (S.owner d.1)).2.left.start →
      d ≠ (S.item (S.owner d.1)).2.right.start →
      (S.item (S.owner d.1)).2.shape.sector d = p.sector d) :
    (S.readback p).shape = p := by
  suffices sec : (S.readback p).shape.sector = p.sector by
    exact congrArg₂ Shape.mk sec (funext bends)
  funext d
  let j := S.owner d.1
  change (if d = (S.item j).2.left.start then p.sector (S.item j).2.left.start
    else if d = (S.item j).2.right.start then p.sector (S.item j).2.right.start
    else (S.item j).2.shape.sector d) = p.sector d
  split
  next e => exact congrArg p.sector e.symm
  split
  next e => exact congrArg p.sector e.symm
  exact turns d (by assumption) (by assumption)

theorem readback_partial [DecidableEq E] {p : PartialShape T.graph}
    (olds : ∀ j, SPQR.Inherits ⟨T.graph,p⟩ (S.item j))
    (l : p.left = S.left T.paths) (r : p.right = S.right T.paths) (st : p.HasState q) :
    Reads (T.readback p.shape) p q :=
  ⟨(readback_shape (S:=S) (p:=p.shape)
    (fun e => congrArg (fun z => z.bends e) (olds _).shape)
    (fun d _ _ => congrArg (fun z => z.sector d) (olds _).shape)).symm,l,r,st⟩

theorem Skeleton.owner_edge {H : Plane E} (g : H.Input) (e : H.Embeds T.graph) (i : E) :
    i ∈ (S.item (S.owner i)).1.edges := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (e.edges.mem_iff.mpr (g.allEdges i))
  rw [S.home j i hj]
  exact hj

theorem Skeleton.two_pieces {H : Plane E} (e : H.Embeds T.graph) (used : k ∈ S.keys)
    (outside : ∃ i ∈ H.edges, i ∉ (S.item k).1.edges) : 2 ≤ S.keys.length := by
  obtain ⟨i,m,out⟩ := outside
  obtain ⟨j,mj,hj⟩ := List.mem_flatMap.mp (e.edges.mem_iff.mpr m)
  have ne : k ≠ j := by rintro rfl; exact out hj
  have two : [k,j].Nodup := by simp [ne]
  exact two.length_le_of_subset (by simp [List.subset_def,used,mj])

end ConvexOrthogonal.Oracle.Seam
