import ConvexOrthogonal.GeneralBiconnected.RigidScan
import ConvexOrthogonal.GeneralBiconnected.RTrials

/-! §5.5. The nine-key limit follows from the pole incidence
partitions and the chosen subset. Candidate distinctness follows
from the actual inventory of the skeleton. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape MessageBounds
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {R : RStep D d J}
  {H : Plane E} {q : State u v} {M : Scan J L d q} {K : Kit J L d q}
  {eligible chosen : Finset J} [DecidableEq E] [DecidableEq J]

omit [DecidableEq E] [DecidableEq J] in
private theorem count_keys {C X : Type} (ls : List J) (m : J → Component C X E) :
    (ls.flatMap (fun j => (m j).key)).length =
      (ls.filter fun j => (m j).locked).length := by
  induction ls with
  | nil => rfl
  | cons j js ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.filter_cons]
    cases m j <;> simp [Component.key,Component.locked,Nat.add_comm]

theorem Kit.Valid.nine (h : K.Valid R F eligible chosen) (w : R.Wired H L u v)
    (hc : chosen ∈ choices eligible) : K.pattern.shape.layout.keys.length ≤ 9 := by
  let xs := K.shape.bundle.keys.filter fun j => (K.shape.bundle.model j).locked
  have nd : K.shape.bundle.keys.Nodup := h.lists.keys.symm ▸ R.order.nodup
  have nd' : xs.Nodup := nd.filter _
  have sub : xs.toFinset ⊆ R.atPole.toFinset ∪ chosen := by
    intro j hj
    have m := (h.frozen j).mp (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
    simpa only [Finset.mem_union,List.mem_toFinset] using m
  have extra := (Finset.mem_filter.mp hc).2
  have count := (Finset.card_le_card sub).trans
    (Finset.card_union_le R.atPole.toFinset chosen)
  rw [List.toFinset_card_of_nodup nd'] at count
  change K.shape.layout.keys.length ≤ _
  rw [← h.split.length_eq,count_keys]
  exact count.trans (Nat.add_le_add (R.atPole.toFinset_card_le.trans (w.six q)) extra)

theorem Scan.Checked.small (h : M.Checked F) (w : M.family.Wired H L u v) :
    M.schemes.SmallBatches := by
  intro b C hc p e
  obtain ⟨K,eq,rfl⟩ := Option.map_eq_some_iff.mp e
  exact (h.valid b C hc K eq).nine (w _ (M.mem b)) hc

theorem Scan.Checked.trials (h : M.Checked F) (w : M.family.Wired H L u v) (sub : Inputs L d) :
    (M.schemes.batch.catalog.book sub).trials ≤
      (M.schemes.count false + M.schemes.count true) * Batch.factor :=
  M.schemes.trials M.distinct (h.small w) sub

theorem Scan.side_length (M : Scan J L d q) (b : Bool) :
    (M.schemes.candidates b).toFinset.card ≤ ((M.order b).order.exterior q.kind).length := by
  let R := M.order b
  let xs := (R.order.exterior q.kind).map Prod.fst
  have sub : (M.schemes.candidates b).toFinset ⊆ xs.toFinset := by
    rw [M.candidates]
    intro j m
    have selected := (List.mem_filter.mp (List.mem_toFinset.mp m)).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at selected
    exact List.mem_toFinset.mpr selected.2
  exact (Finset.card_le_card sub).trans (xs.toFinset_card_le.trans
    (Nat.le_of_eq (List.length_map _)))

variable [DecidableEq (Direction D.tree)] {W : Plane (Direction D.tree)}

def Scan.Incident (M : Scan J L d q) (W : Plane (Direction D.tree)) : Prop :=
  ∀ b, ∃ f ∈ W.faceSet, ∃ x ∈ f, x.1 = d ∧
    ((M.order b).order.exterior q.kind).length < f.length

theorem Scan.Incident.onSide (m : M.Incident W) (p : W.Partitions) (b : Bool) :
    W.OnSide d (M.schemes.candidates b) := by
  obtain ⟨f,hf,x,hx,e,lt⟩ := m b
  have nd := (List.nodup_flatten.mp (p.walks.symm.nodup (Plane.darts_nodup _ p.unique))).1 _
    (List.mem_toFinset.mp hf)
  exact ⟨f,hf,x,hx,e,by rw [List.toFinset_card_of_nodup nd]; exact Nat.lt_of_le_of_lt (M.side_length b) lt⟩

theorem Scripts.scan_located (S : ∀ q : State u v, q.ThreeCapState → Scan J L d q)
    (h : ∀ q small, (S q small).Checked F)
    (w : ∀ q small, (S q small).family.Wired H L u v)
    (p : W.Partitions) (m : ∀ q small, q.kind ≠ .II → (S q small).Incident W) :
    Scripts.Located (fun q small => (S q small).schemes) W :=
  ⟨fun _ _ => Scan.distinct _,fun q small => (h q small).small (w q small),
    fun q small ne b => (m q small ne).onSide p b⟩

end ConvexOrthogonal.SPQR.Mixed
