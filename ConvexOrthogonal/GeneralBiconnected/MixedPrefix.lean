import ConvexOrthogonal.GeneralBiconnected.MixedCacheSpace

/-!
§5.6 th:general-variable-embedding. The charges on a rigid board
are expressed using the completed cache. Before any given update
the incoming rows actually consulted are already final. This also
identifies the values of all retained certificates at that update.
-/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N M E V : Type} {T : Tree N} {D : Data N E V}

private theorem stable [DecidableEq (Direction T)] (f : Rule T M)
    (start : Direction T → M) (ds : List (Direction T)) (i : Direction T) (outside : i ∉ ds) :
    ds.foldl (write f) start i = start i := by
  induction ds generalizing start with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.mem_cons,not_or] at outside
    obtain ⟨ne,absent⟩ := outside
    rw [List.foldl_cons,ih _ absent,write,ite_eq_right ne]

theorem Direction.Slots.stable_child [DecidableEq (Direction T)] (s : Slots T)
    (f : Rule T M) (start : Direction T → M) (pre post : List (Direction T))
    (d i : Direction T) (ok : (pre ++ d :: post).Pairwise Ready) (h : d.Child i) :
    s.get start (s.execute f start (pre ++ d :: post)) i =
    s.get start (s.execute f start pre) i := by
  have absent : i ∉ d :: post := by
    intro hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact h.2 h.1.symm
    exact (List.pairwise_cons.mp (List.pairwise_append.mp ok).2.1).1 _ m h
  rw [s.execute_eq,s.execute_eq,List.foldl_append,stable _ _ _ _ absent]

namespace Mixed.Machine
variable {L : Ports D} {K : N → Type} [∀ i, DecidableEq (K i)]
    [DecidableEq (Direction D.tree)] [DecidableEq E]
    (I : Machine K D L) (s : Slots D.tree)
    {order pre post : List (Direction D.tree)} {d : Direction D.tree}

theorem incoming_at (ok : order.Pairwise Ready) (split : order = pre ++ d :: post) :
    I.incoming s pre d = I.incoming s order d := by
  subst order
  funext j hj
  change Instructions.fetch
      (s.get (Meter.initial L) (s.execute I.rule (Meter.initial L) pre) j.1) j =
    Instructions.fetch
      (s.get (Meter.initial L) (s.execute I.rule (Meter.initial L) (pre ++ d :: post)) j.1) j
  rw [s.stable_child _ _ _ _ _ _ ok hj]

theorem answer_at (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ i, i ∈ order)
    (split : order = pre ++ d :: post) (b : Bool) :
    (Metering.answer (I (d,b)) (I.incoming s pre d)).out =
      Instructions.read s (I.cache s order) (d,b) := by
  rw [Metering.answer_out,I.incoming_at s ok split,Generator.simulate]
  unfold incoming
  rw [cache_eq]
  exact (I.program.result_eq s ok nd full (d,b)).symm

theorem scripts_at (ok : order.Pairwise Ready) (split : order = pre ++ d :: post)
    (b : Bool) (k : D.kind d.src = .R) :
    Scripts.saved ((I (d,b)).scripts k) (I.incoming s pre d) =
      Scripts.saved ((I (d,b)).scripts k) (I.incoming s order d) := by
  rw [I.incoming_at s ok split]

end Mixed.Machine
end ConvexOrthogonal.SPQR
