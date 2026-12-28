import ConvexOrthogonal.GeneralBiconnected.OracleBlockKeys

/-! §5.3. Set the retained angles using the frozen tuple and the
dart sets of unfrozen components. All possible rotations share the
same indexing and the same retained positions of the chain gadgets. -/
namespace ConvexOrthogonal.Oracle.Wiring
open Prescriptions Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G : Plane E}
  {l r : Side E} {P : Pieces B A} {s : A.Setting} [DecidableEq D] [DecidableEq E]

def enforce (W : Wiring B A) (q : State u v) (s : A.Setting) (d : D) : Source :=
  match W.joins.find? (fun x => B.before x == d) with
  | none => A.prescription d
  | some x => (A.setPorts s A.prescription).sharedSource q ((B.model x.1).entrances A s x.2)

theorem enforce_out (W : Wiring B A) (q : State u v) (s : A.Setting)
    {d} (out : d ∉ W.joins.map B.before) :
    W.enforce q s d = A.prescription d := by
  unfold enforce
  split
  · rfl
  · rename_i x h
    have yes := List.find?_some h
    exact (out (List.mem_map.mpr ⟨x,List.mem_of_find?_eq_some h,
      beq_iff_eq.mp yes⟩)).elim

theorem enforce_in (W : Wiring B A) (q : State u v) (s : A.Setting)
    (nd : (W.joins.map B.before).Nodup) {x} (hx : x ∈ W.joins) :
    W.enforce q s (B.before x) =
      (A.setPorts s A.prescription).sharedSource q ((B.model x.1).entrances A s x.2) := by
  unfold enforce
  split
  · rename_i h
    exact (List.find?_eq_none.mp h _ hx (beq_iff_eq.mpr rfl)).elim
  · rename_i y h
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nd)).mp nd
    have yes := List.find?_some h
    have same := inj y (List.mem_of_find?_eq_some h) x hx (beq_iff_eq.mp yes)
    rw [same]

theorem Incidence.enforce_valid (I : W.Incidence P G l r q) (ok : I.Consistent s)
    (nd : (W.joins.map B.before).Nodup) :
    let p := W.enforce q s
    (W.setPorts s p).Prescribed (Pieces.setPorts P s p) q := by
  intro p x hx
  change p (B.before x) = .free ∨ ∃ t, p (B.before x) = .prescribed t ∧
    Names (A.setPorts s A.prescription) q (Pieces.route P x).start (sectorSize t).toNat
  have e : p (B.before x) = _ := W.enforce_in q s nd hx
  rw [e]
  rcases (A.setPorts s A.prescription).sharedSource_spec q ((B.model x.1).entrances A s x.2)
      with free | ⟨t,fix,h⟩
  · exact .inl free
  exact .inr ⟨t,fix,h _ (I.entrance ok x)⟩

theorem enforce_status (W : Wiring B A) (s : A.Setting) (rows : A.Indexed q) (d : D) :
    (W.enforce q s d).corner.isSome = (A.prescription d).corner.isSome := by
  unfold enforce
  split
  · rfl
  · rename_i x h
    have yes := List.find?_some h
    obtain rfl := beq_iff_eq.mp yes
    obtain ⟨a,ha,hm⟩ := W.listed q (List.mem_of_find?_eq_some h)
    rw [Option.isSome_iff_ne_none.mpr (rows.corner ha hm).1]
    rcases (A.setPorts s A.prescription).sharedSource_spec q ((B.model x.1).entrances A s x.2)
      with e | ⟨_,e,_⟩ <;> rw [e] <;> rfl

theorem CoversFaces.enforce_keep (h : W.CoversFaces) (s : A.Setting)
    (rows : A.Indexed q) {d} (hd : d ∈ B.cells) :
    W.enforce q s d = A.prescription d :=
  W.enforce_out q s (fun m => (List.nodup_append.mp (h.distinct rows)).2.2 _ hd _ m rfl)

theorem CoversFaces.enforce_index (h : W.CoversFaces) (s : A.Setting)
    (rows : A.Indexed q) (paid : (B.keys.flatMap (fun j => (B.model j).paid)).Perm A.paid) :
    (A.update s (W.enforce q s) []).Indexed q := by
  refine ⟨rows.keys,rows.all,rows.vertices,rows.degree,rows.paid,?_,?_,rows.left,
    rows.right,rows.types,rows.query⟩
  · intro z hz
    obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp (paid.mem_iff.mpr hz)
    obtain ⟨l,r⟩ := Component.paid_in_cells m
    have left := h.enforce_keep s rows (List.mem_flatMap.mpr ⟨j,hj,l⟩)
    have right := h.enforce_keep s rows (List.mem_flatMap.mpr ⟨j,hj,r⟩)
    simp only [Layout.update,Layout.setPorts,left,right]
    exact rows.charged z hz
  · have eq : (fun d => (W.enforce q s d).corner.isSome) =
        fun d => (A.prescription d).corner.isSome := funext (W.enforce_status s rows)
    have inv : (A.update s (W.enforce q s) []).inventory = A.inventory := by
      simp only [Layout.inventory,Layout.update,Layout.setPorts,eq]
    rw [inv]
    exact rows.corners

end ConvexOrthogonal.Oracle.Wiring
