import ConvexOrthogonal.GeneralBiconnected.ContextOpenExtract

/-! §4.1 le:21(b). Substitution into a regular partial representation.
No skeleton, list of keys or splitting data is required as input.
The two marked paths retain their state. The proof covers a disk
equal to the whole partial context as well. -/
namespace ConvexOrthogonal.Oracle.Seam.OpenDisk
open Plane SPQR Lens.Embedding
variable {E J : Type} [DecidableEq E] {S : Seam J E} {k : J}
  {p i x : Item E} {u v a b : PoleSpec (Dart E)} {q : State u v} {r : State a b}

def Result (p i x : Item E) (r : State a b) :=
  ∃ (B : Plane E) (z : PartialShape B),
    z.HasState r ∧ Removal.SameVertices p.1 B ∧ B.edges.Perm p.1.edges ∧
    B.FollowsRotation ∧ B.DartConnected ∧ B.RegularBoundary z.left z.right ∧
    Disk.Substitution p.1 p.2.shape i x B z.shape

theorem Pieces.substitute (A : Pieces p S) (h : Replacement S k x q)
    (parent : p.2.HasState r) (rot : p.1.FollowsRotation)
    (conn : p.1.DartConnected) (reg : p.1.RegularBoundary p.2.left p.2.right)
    (f : x.1.FollowsRotation) : Result p (S.item k) x r := by
  classical
  obtain ⟨T,eq,l,t⟩ := A.extract rot
  have reads : Reads (T.readback p.2.shape) (eq.copy p.2) r :=
    ⟨A.shape_read.symm,l,t,eq.state parent⟩
  let h' := h.readback p.2.shape
  let T' := T.readback p.2.shape
  obtain ⟨z,shape,st,vert,edges,order,joined,valid,_⟩ :=
    h'.le_21_partial_order (T:=T') A.all A.order f reads
      (eq.follows rot) (eq.connected conn) (eq.regular reg)
  have inherit := inherits_item h'.put k
  rw [h'.hit,← shape] at inherit
  have away := h'.unchanged
  rw [← reads.shape,← shape] at away
  refine ⟨_,z,st,?_,edges.trans eq.edges.symm,order,joined,valid,inherit,?_,?_,?_⟩
  · intro l ml
    obtain ⟨j,mj,pj⟩ := vert _ ml
    obtain ⟨v,mv,e⟩ := eq.vertices.toLeft _ mj
    exact ⟨_,mv,pj.trans e.perm.symm⟩
  · exact fun e m out => away.1 e (A.edges.mem_iff.mpr m) out
  · exact fun d m out => away.2 d (A.edges.mem_iff.mpr m) out
  · have cost := h'.lengthCost T'
    rw [← reads.shape,← shape] at cost
    rw [eq.cost p.2.shape]
    exact cost

theorem le_21_partial_embedding
    (parent : p.2.HasState r) (rot : p.1.FollowsRotation)
    (conn : p.1.DartConnected) (reg : p.1.RegularBoundary p.2.left p.2.right)
    (sub : Inherits p i) (old : i.2.HasState q)
    (original : i.1.RegularBoundary i.2.left i.2.right) (order : i.1.FollowsRotation)
    (same : Fixed i.1 x.1) (fresh : x.2.HasState q)
    (regular : x.1.RegularBoundary x.2.left x.2.right) (f : x.1.FollowsRotation) :
    Result p i x r := by
  obtain ⟨c,l,t,_⟩ := ports old (original.sides old.2.2.2.1 old.2.2.2.2)
  let A : Disk p.1 i := ⟨c,l,t,order,carried sub⟩
  obtain ⟨J,S,k,e,⟨pieces⟩⟩ := assemble reg rot A sub
  subst i
  exact pieces.substitute (k:=k) (q:=q) ⟨pieces.all k,same,old,fresh,regular⟩
    parent rot conn reg f

end ConvexOrthogonal.Oracle.Seam.OpenDisk
