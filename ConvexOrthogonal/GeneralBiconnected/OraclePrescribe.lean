import ConvexOrthogonal.GeneralBiconnected.OraclePortUpdate

/-! §5.3, sec:oracle-angular. Compute the prescribed sectors between
blocks from the parent and frozen records. Positions not between
blocks retain their existing prescription. On any valid record reading
all answers at a given sector agree. The lookup never uses the cost
of a shape, a flow, or a child table. -/

namespace ConvexOrthogonal.Oracle
open Prescriptions Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

namespace Angles
variable [DecidableEq E] {p : PoleSpec (Dart E)} {d : Dart E} {n : Nat}

def lookup (a : PortRecord p) (d : Dart E) := a.sectors[(next a.order).idxOf d]?

theorem lookup_iff {a : PortRecord p} : lookup a d = some n ↔ Before a d n := by
  have perm := next_perm a.order
  have len : (next a.order).length = a.sectors.length := perm.length_eq.trans a.sizes.symm
  have nd := perm.symm.nodup a.nodup
  constructor
  · intro h
    let f := fun t => (lookup a t).getD 0
    have mem : d ∈ next a.order := by
      apply List.idxOf_lt_length_iff.mp
      rw [len]
      exact List.getElem?_eq_some_iff.mp h |>.choose
    refine ⟨f,?_,perm.mem_iff.mp mem,by simp [f,h]⟩
    apply List.ext_getElem (by rw [List.length_map,len])
    intro j hj hj'
    rw [List.getElem_map]
    unfold f lookup
    rw [nd.idxOf_getElem j (by omega),List.getElem?_eq_getElem hj]
    rfl
  · rintro ⟨f,eq,hd,rfl⟩
    have hi := List.idxOf_lt_length_iff.mpr (perm.mem_iff.mpr hd)
    rw [lookup,eq,List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem_idxOf hi]
    rfl

end Angles

namespace Layout
variable [DecidableEq E] {d : Dart E} {t : Option Letter}

def named (A : Layout D K E) (q : State u v) (d : Dart E) (t : Option Letter) : Bool :=
  let n := some (sectorSize t).toNat
  Angles.lookup q.portU d == n || Angles.lookup q.portV d == n ||
    A.keys.any fun k =>
      Angles.lookup (A.child k).portU d == n || Angles.lookup (A.child k).portV d == n

theorem named_sound (h : A.named q d t = true) : Wiring.Names A q d (sectorSize t).toNat := by
  simp only [named,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Angles.lookup_iff] at h
  rcases h with (h|h) | ⟨k,_,h⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨k,h⟩)

theorem named_complete (all : ∀ k, k ∈ A.keys) (h : Wiring.Names A q d (sectorSize t).toNat) :
    A.named q d t = true := by
  simp only [named,Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Angles.lookup_iff]
  rcases h with h | h | ⟨k,h⟩
  · exact .inl (.inl h)
  · exact .inl (.inr h)
  · exact .inr ⟨k,all k,h⟩

def source (A : Layout D K E) (q : State u v) (d : Dart E) : Source :=
  match [some .T,none,some .F].find? (A.named q d) with
  | none => .free
  | some t => .prescribed t

theorem source_spec (A : Layout D K E) (q : State u v) (d : Dart E) :
    A.source q d = .free ∨
      ∃ t, A.source q d = .prescribed t ∧ Wiring.Names A q d (sectorSize t).toNat := by
  unfold source
  split
  · exact .inl rfl
  · rename_i t e
    exact .inr ⟨t,rfl,named_sound (List.find?_some e)⟩

theorem source_free (all : ∀ k, k ∈ A.keys) :
    A.source q d = .free ↔ ∀ t, ¬ Wiring.Names A q d (sectorSize t).toNat := by
  constructor
  · intro h t ht
    unfold source at h
    split at h
    · rename_i e
      have mem : t ∈ [some .T,none,some .F] := by
        match t with | none | some .T | some .F => decide
      exact List.find?_eq_none.mp e _ mem (named_complete all ht)
    · contradiction
  · intro h
    rcases A.source_spec q d with yes | ⟨t,_,no⟩
    · exact yes
    · exact (h t no).elim

end Layout

namespace Wiring
variable {P : Pieces B A} [DecidableEq D] [DecidableEq E]

def prescribe (W : Wiring B A) (P : Pieces B A) (q : State u v) (s : A.Setting)
    (base : D → Source) (d : D) : Source :=
  match W.joins.find? (fun x => B.before x == d) with
  | none => base d
  | some x => (A.setPorts s base).source q (Pieces.route P x).start

theorem prescribe_out (W : Wiring B A) (P : Pieces B A) (q : State u v) (s : A.Setting)
    (base : D → Source) {d} (out : d ∉ W.joins.map B.before) :
    W.prescribe P q s base d = base d := by
  unfold prescribe
  split
  · rfl
  · rename_i x h
    have yes := List.find?_some h
    exact (out (List.mem_map.mpr ⟨x,List.mem_of_find?_eq_some h,beq_iff_eq.mp yes⟩)).elim

theorem prescribe_in (W : Wiring B A) (P : Pieces B A) (q : State u v) (s : A.Setting)
    (base : D → Source) (nd : (W.joins.map B.before).Nodup) {x} (hx : x ∈ W.joins) :
    W.prescribe P q s base (B.before x) =
      (A.setPorts s base).source q (Pieces.route P x).start := by
  unfold prescribe
  split
  · rename_i h
    exact (List.find?_eq_none.mp h _ hx (beq_iff_eq.mpr rfl)).elim
  · rename_i y h
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nd)).mp nd
    have yes := List.find?_some h
    have eq := inj y (List.mem_of_find?_eq_some h) x hx (beq_iff_eq.mp yes)
    rw [eq]

theorem prescribe_valid (W : Wiring B A) (P : Pieces B A) (q : State u v) (s : A.Setting)
    (base : D → Source) (ns : List Nat) (nd : (W.joins.map B.before).Nodup) :
    let p := W.prescribe P q s base
    (W.update s p ns).Prescribed (Pieces.update P s p ns) q := by
  intro p x hx
  have eq : p (B.before x) = (A.setPorts s base).source q (Pieces.route P x).start :=
    W.prescribe_in P q s base nd hx
  change p (B.before x) = .free ∨ ∃ t, p (B.before x) = .prescribed t ∧
    Names (A.setPorts s base) q (Pieces.route P x).start (sectorSize t).toNat
  rw [eq]
  exact Layout.source_spec _ _ _

end Wiring
end ConvexOrthogonal.Oracle
