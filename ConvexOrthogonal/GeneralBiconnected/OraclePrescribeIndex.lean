import ConvexOrthogonal.GeneralBiconnected.OraclePrescribe

/-! §5.3. Prescribing the entering sectors from a selection of records
preserves the layout inventory and the free status of every paid chain
position. The construction thus reuses the same incidence indexing. -/

namespace ConvexOrthogonal.Oracle
open Prescriptions Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

theorem Component.paid_in_cells {m : Component D K E} {z : D × D} (h : z ∈ m.paid) :
    z.1 ∈ m.cells ∧ z.2 ∈ m.cells := by
  cases m with
  | frozen | lens => simp [paid] at h
  | chain x =>
    have hz : z ∈ x.cells.pairs := List.mem_of_mem_drop h
    exact ⟨List.mem_append_left _ (List.mem_map.mpr ⟨z,hz,rfl⟩),
      List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))⟩

namespace Wiring
variable {P : Pieces B A}

theorem listed (W : Wiring B A) (q : State u v) {x : J × Bank} (hx : x ∈ W.joins) :
    ∃ a ∈ A.rows q, Sum.inl (B.before x) ∈ a.2 := by
  have one {xs} (h : x ∈ xs) : Sum.inl (B.before x) ∈ B.sites.cycle xs :=
    List.mem_flatMap.mpr ⟨x,h,List.mem_cons_self⟩
  rcases List.mem_append.mp hx with path | face
  · rcases List.mem_append.mp path with a | b
    · refine ⟨A.rightRow q,by simp [Layout.rows],?_⟩
      change Sum.inl (B.before x) ∈ A.right
      rw [← W.right]
      exact List.mem_append_right _ (one a)
    · refine ⟨A.leftRow q,List.mem_cons_self,?_⟩
      change Sum.inl (B.before x) ∈ A.left
      rw [← W.left]
      exact List.mem_append_right _ (one b)
  · obtain ⟨xs,hxs,m⟩ := List.mem_flatten.mp face
    exact ⟨(.cycle .I,B.sites.cycle xs),by simp [Layout.rows,W.faces _ hxs],one m⟩

variable [DecidableEq D] [DecidableEq E]

theorem corner_status (W : Wiring B A) (P : Pieces B A) (s : A.Setting)
    (rows : A.Indexed q) (d : D) :
    (W.prescribe P q s A.prescription d).corner.isSome = (A.prescription d).corner.isSome := by
  unfold prescribe
  split
  · rfl
  · rename_i x h
    have e := List.find?_some h
    obtain rfl := beq_iff_eq.mp e
    obtain ⟨a,ha,hm⟩ := W.listed q (List.mem_of_find?_eq_some h)
    have yes := Option.isSome_iff_ne_none.mpr (rows.corner ha hm).1
    rw [yes]
    rcases (A.setPorts s A.prescription).source_spec q (Pieces.route P x).start with
      ok | ⟨t,ok,_⟩ <;> rw [ok] <;> rfl

theorem inventory (W : Wiring B A) (P : Pieces B A) (s : A.Setting) (ns : List Nat)
    (rows : A.Indexed q) :
    (A.update s (W.prescribe P q s A.prescription) ns).inventory = A.inventory := by
  have e : (fun d => (W.prescribe P q s A.prescription d).corner.isSome) =
      fun d => (A.prescription d).corner.isSome := funext (W.corner_status P s rows)
  simp only [Layout.inventory,Layout.update,Layout.setPorts,e]

theorem CoversFaces.keep (h : W.CoversFaces) (P : Pieces B A) (s : A.Setting)
    (rows : A.Indexed q) {d} (hd : d ∈ B.cells) :
    W.prescribe P q s A.prescription d = A.prescription d := by
  have dis := (List.nodup_append.mp (h.distinct rows)).2.2
  exact W.prescribe_out P q s _ (fun m => dis _ hd _ m rfl)

theorem CoversFaces.index (h : W.CoversFaces) (P : Pieces B A) (s : A.Setting)
    (ns : List Nat) (rows : A.Indexed q)
    (paid : (B.keys.flatMap (fun j => (B.model j).paid)).Perm A.paid) :
    (A.update s (W.prescribe P q s A.prescription) ns).Indexed q := by
  refine ⟨rows.keys,rows.all,rows.vertices,rows.degree,rows.paid,?_,?_,rows.left,
    rows.right,rows.types,rows.query⟩
  · intro z hz
    obtain ⟨j,hj,m⟩ := List.mem_flatMap.mp (paid.mem_iff.mpr hz)
    obtain ⟨l,r⟩ := Component.paid_in_cells m
    have left := h.keep P s rows (List.mem_flatMap.mpr ⟨j,hj,l⟩)
    have right := h.keep P s rows (List.mem_flatMap.mpr ⟨j,hj,r⟩)
    simp only [Layout.update,Layout.setPorts,left,right]
    exact rows.charged z hz
  · rw [W.inventory P s ns rows]
    exact rows.corners

theorem CoversFaces.prescribed (h : W.CoversFaces) (P : Pieces B A) (s : A.Setting)
    (ns : List Nat) (rows : A.Indexed q) :
    let p := W.prescribe P q s A.prescription
    (W.update s p ns).Prescribed (Pieces.update P s p ns) q :=
  W.prescribe_valid P q s A.prescription ns (List.nodup_append.mp (h.distinct rows)).2.1

end Wiring
end ConvexOrthogonal.Oracle
