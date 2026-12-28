import ConvexOrthogonal.GeneralBiconnected.RKeys

/-!
# §5.5. Locate the candidate scans from the two reference-face walks

The physical edge of every child is the reverse tree direction. Thus
the map from candidate identifiers to physical edges is injective and
misses the reference, even if a walk repeats an edge at its twin.
-/
namespace ConvexOrthogonal.SPQR
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {W : Plane (Direction D.tree)}
    {R : RStep D d J} {H : Plane E}

namespace RStep

def Beside (R : RStep D d J) (W : Plane (Direction D.tree)) (xs : List (J × Bank)) :=
  ∃ f ∈ W.outer :: W.inner, d ∈ f.map Prod.fst ∧
    ∀ x ∈ xs, (R.wire x.1).1.flip ∈ f.map Prod.fst

structure Borders (R : RStep D d J) (W : Plane (Direction D.tree)) : Prop where
  left : R.Beside W (R.order.paths.l :: R.order.paths.ls)
  right : R.Beside W (R.order.paths.r :: R.order.paths.rs)

variable [DecidableEq (Direction D.tree)] [DecidableEq J]

theorem Borders.onSide (h : R.Borders W) (flag : J → Bool) {t : PairType}
    (outside : t ≠ .II) : W.OnSide d (R.candidates flag t) := by
  classical
  have one : R.Beside W (R.order.exterior t) := by
    cases t
    · contradiction
    · exact h.right
    · exact h.left
  obtain ⟨f,hf,ref,yes⟩ := one
  obtain ⟨x,hx,label⟩ := List.mem_map.mp ref
  have inside (j) (hj : j ∈ R.candidates flag t) : (R.wire j).1.flip ∈ f.map Prod.fst := by
    have chosen := (List.mem_filter.mp hj).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at chosen
    have mem := chosen.2
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact yes _ hy
  let pick (j) : Dart (Direction D.tree) := if hj : j ∈ R.candidates flag t then
    (List.mem_map.mp (inside j hj)).choose else x
  have prop (j) (hj : j ∈ R.candidates flag t) :
      pick j ∈ f ∧ (pick j).1 = (R.wire j).1.flip := by
    simp only [pick,dite_eq_left hj]
    exact (List.mem_map.mp (inside j hj)).choose_spec
  refine Plane.OnSide.of_positions (List.mem_toFinset.mpr hf) hx label pick ?_ ?_
  · intro j hj
    refine ⟨(prop j hj).1,fun e => (R.child j).2 ?_⟩
    exact congrArg Direction.dst ((prop j hj).2.symm.trans e)
  · intro i hi j hj e
    have eq := (prop i hi).2.symm.trans ((congrArg Prod.fst e).trans (prop j hj).2)
    exact R.distinct _ _ (congrArg Direction.flip eq)

end RStep

namespace Mixed
variable [DecidableEq (Direction D.tree)] [DecidableEq J]

/-- At each mirror the candidates are computed by scanning its
exposed walk, independently of prices. The component test on a
successful proposal only checks where it may use a frozen model. -/
structure Scripts.Scanned (S : Scripts J L d u v) (W : Plane (Direction D.tree))
    (H : Plane E) (R : Bool → RStep D d J) (flag : Bool → J → Bool) : Prop where
  wired : ∀ b, (R b).Wired H L u v
  borders : ∀ b, (R b).Borders W
  candidates : ∀ q h b, (S q h).eligible b = (R b).candidates (flag b) q.kind
  placement : ∀ q h b C, C ∈ MessageBounds.choices ((S q h).candidates b).toFinset →
    ∀ p, (S q h).create b C = some p →
      Nonempty (p.shape.Prepared L d q) ∧ (R b).Selects p.shape C

namespace Scripts.Scanned
variable {S : Scripts J L d u v} {R : Bool → RStep D d J} {flag : Bool → J → Bool}

theorem located (h : Scanned S W H R flag) : Located S W := by
  constructor
  · intro q e b
    rw [Schemes.candidates,h.candidates]
    split
    · exact List.nodup_nil
    · exact (R b).candidates_nodup _ _
  · intro q e b C hc p hp
    obtain ⟨⟨ready⟩,chosen⟩ := h.placement q e b C hc p hp
    exact ((h.wired b).frozen (p:=p) ready chosen).nine (Finset.mem_filter.mp hc).2
  · intro q e out b
    rw [Schemes.candidates,ite_eq_right out,h.candidates]
    exact (h.borders b).onSide _ out

end Scripts.Scanned

def Outputs.Scanned (O : Outputs J L W) (H : Plane E) :=
  ∀ d hd b, ∃ R flag, Scripts.Scanned (O.scripts d hd b) W H R flag

theorem Outputs.Scanned.located {O : Outputs J L W} (h : O.Scanned H) : O.Located := by
  intro d hd b
  obtain ⟨R,flag,verified⟩ := h d hd b
  exact verified.located

end Mixed
end ConvexOrthogonal.SPQR
