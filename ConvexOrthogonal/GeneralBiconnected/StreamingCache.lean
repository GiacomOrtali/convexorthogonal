import ConvexOrthogonal.GeneralBiconnected.StreamingPass
import ConvexOrthogonal.GeneralBiconnected.ROutputs

/-! §5.6. Associate each rigid output counted in §5.5 with precisely
the corresponding cache entry and the tuple of incoming messages
read at its update. No tables or charges are supplied independently
of the machine here. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Direction Plane
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)}

namespace Outputs
variable {W : Plane (Direction D.tree)} [DecidableEq E]

variable [DecidableEq J] (O : Outputs J L W) (sub : ∀ d : Direction D.tree, Inputs L d)

abbrev Tables (L : SPQR.Ports D) (W : Plane (Direction D.tree)) :=
  ∀ d ∈ W.edges, ∀ b : Bool, Rows (L (d,b)).1 (L (d,b)).2

def values : Tables L W :=
  fun d h b => Scripts.run (O.scripts d h b) (sub d)

end Outputs

namespace Generator

theorem impossible (g : Gate D L d u v) (r : D.kind d.src = .R) : False := by
  cases g with
  | edge a h _ _ => rw [← h,D.q_kind] at r; contradiction
  | series h _ _ | both h _ _ | six h _ _ => rw [h] at r; contradiction

def scripts (a : Generator J L d u v) (r : D.kind d.src = .R) : Scripts J L d u v :=
  match a with
  | .basic g => (impossible g r).elim
  | .rigid _ S => S

variable [DecidableEq E] [DecidableEq J]

theorem rigid_answer (a : Generator J L d u v) (r : D.kind d.src = .R)
    (sub : Inputs L d) :
    Scripts.run (a.scripts r) sub = a.expand.step sub := by
  cases a with
  | basic g => exact (impossible g r).elim
  | rigid _ S => exact Rigid.run_eq _ _ _

def rekey {K : N → Type} {i j : N} (eq : i = j)
    (a : Generator (K i) L d u v) (r : D.kind d.src = .R) : Scripts (K j) L d u v :=
  eq ▸ a.scripts r

omit [DecidableEq J] in
theorem rekey_run {K : N → Type} [∀ i, DecidableEq (K i)] {i j : N} (eq : i = j)
    (a : Generator (K i) L d u v) (r : D.kind d.src = .R) (sub : Inputs L d) :
    Scripts.run (rekey (K := K) eq a r) sub = a.expand.step sub := by
  subst j
  exact a.rigid_answer r sub

end Generator

namespace Machine
variable [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    {K : N → Type} (I : Machine K D L) (B : Skeletons D ds) (i : N) (hi : D.kind i = .R)

include hi in
theorem source (h : d ∈ (B.graph i).edges) : d.src = i := by
  have ha := List.mem_toFinset.mpr h
  rw [B.labels i hi] at ha
  exact (Finset.mem_filter.mp ha).2

include hi in
theorem local_kind (h : d ∈ (B.graph i).edges) : D.kind d.src = .R :=
  (congrArg D.kind (source B i hi h)).trans hi

def outgoing : Outputs (K i) L (B.graph i) where
  scripts d hd b := Generator.rekey (K := K) (source B i hi hd) (I (d,b)) (local_kind B i hi hd)

variable [DecidableEq E] [∀ i, DecidableEq (K i)] (s : Slots D.tree) (order : List (Direction D.tree))

def cache := s.execute I.rule (fun d => ⟨d,[],[]⟩) order
def incoming (d : Direction D.tree) : Inputs L d :=
  fun j _ => Instructions.read s (I.cache s order) j

omit [DecidableEq N] in
theorem cache_eq : I.cache s order = I.program.fill s order := by
  rw [cache,rule_eq]
  rfl

theorem rigid_rows (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (d) (hd : d ∈ (B.graph i).edges) (b : Bool) :
    (I.outgoing B i hi).values (I.incoming s order) d hd b =
      Instructions.read s (I.cache s order) (d,b) := by
  change Scripts.run (Generator.rekey (K := K) (source B i hi hd) (I (d,b)) (local_kind B i hi hd)) (I.incoming s order d) = _
  rw [Generator.rekey_run]
  unfold incoming
  rw [cache_eq]
  exact (I.program.result_eq s ok nd full (d,b)).symm

end Machine
end ConvexOrthogonal.SPQR.Mixed
