import ConvexOrthogonal.GeneralBiconnected.FanRefinement
import ConvexOrthogonal.PlaneGraphs.RekeyRows

/-! §2. Keep the original rigid embeddings when refining the
series cycles. Their edge names change, but no diagonal of an S
skeleton is ever introduced into an R skeleton. -/
namespace ConvexOrthogonal.SPQR.Cycles
open Plane Plane.Outer
variable {N E V : Type} {D : Data N E V} (C : Cycles D) [DecidableEq N]
    [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)]
    {ns : List N} {ds : List (Direction D.tree)}
    (all : ∀ i, i ∈ ns) (full : ∀ d, d ∈ ds)
    (B : Skeletons D ds)

def skeletons (C : Cycles D) [DecidableEq (Direction C.refineData.tree)]
    (all : ∀ i, i ∈ ns) (full : ∀ d, d ∈ ds) (B : Skeletons D ds) :
    Skeletons C.refineData (C.directions ns ds) where
  graph x := (B.graph x.1).rekey C.lift
  part x hi := (B.part x.1 hi).rekey _ C.lift_inj
  nonempty x hi := rekey_faces C.lift (B.nonempty x.1 hi)
  labels x hi := by
    have ne : D.kind x.1 ≠ .S := by
      change D.kind x.1 = .R at hi
      rw [hi]
      decide
    ext d
    rw [List.mem_toFinset,star,Finset.mem_filter]
    constructor
    · intro hd
      obtain ⟨e,m,rfl⟩ := List.mem_map.mp hd
      have q := List.mem_toFinset.mpr m
      rw [B.labels x.1 hi] at q
      have src : (C.lift e).src.1 = x.1 := (Finset.mem_filter.mp q).2
      have g : D.kind (C.lift e).src.1 ≠ .S := by rw [src]; exact ne
      exact ⟨List.mem_toFinset.mpr (C.directions_full all full _),
        (C.single_node _ g).symm.trans ((congrArg C.fan.first src).trans (C.single_node x ne))⟩
    · rintro ⟨_,eq⟩
      obtain ⟨y,e,dst⟩ := C.collapse d.flip (by
        change D.kind d.src.1 ≠ .S
        rw [eq]
        exact ne)
      refine List.mem_map.mpr ⟨y.flip,?_,?_⟩
      · rw [← List.mem_toFinset,B.labels x.1 hi]
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (full _),
          dst.trans (congrArg Sigma.fst eq)⟩
      · exact congrArg Direction.flip e.symm

omit [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)] in
theorem home_lift (d : Direction D.tree) (b : Bool) :
    home C.refineData (C.lift d,b) = home D (d,b) := by
  have eq := C.old_poles (D.tree.symm d.edge)
  change C.refineData.poles (C.lift d).dst (C.lift d).src = _ at eq
  cases b
  · exact congrArg Prod.fst eq
  · exact congrArg Prod.snd eq

attribute [local instance] RigidInput.finite

theorem rigid (ne : Nonempty (Direction D.tree))
    (raw : ∀ i, D.kind i = .R → Nonempty (RigidInput D B i))
    (x : C.Node) (hx : C.refineData.kind x = .R) :
    Nonempty (RigidInput C.refineData (C.skeletons all full B) x) := by
  classical
  obtain ⟨R⟩ := raw x.1 hx
  let g := Function.invFun C.lift
  have li : Function.LeftInverse g C.lift := Function.leftInverse_invFun C.lift_inj
  refine ⟨⟨R.Vertex,R.A.rekey C.lift g li,R.rows.rekey C.lift g li,
    R.tri.rekey C.lift g li,R.name,?_⟩⟩
  rintro ⟨d,b⟩ m
  change d ∈ (B.graph x.1).edges.map C.lift at m
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp m
  change R.name (R.A.base (g (C.lift a),b)) = _
  rw [li a,C.home_lift]
  exact R.ends (a,b) ma

end ConvexOrthogonal.SPQR.Cycles
