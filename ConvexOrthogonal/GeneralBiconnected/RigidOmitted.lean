import ConvexOrthogonal.GeneralBiconnected.RigidTails

/-! §5.3. All omitted sectors of a vertex are recovered from the
frozen records in their list order, independently of prices. -/
namespace ConvexOrthogonal.SPQR.Mixed.Template.Prepared
open Oracle Wiring Prescriptions
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
  {h : T.Prepared L d q} {s : T.layout.Setting} {xs : List (J × Bank)}
  {ds : List T.cells} [DecidableEq T.cells] [DecidableEq E]

theorem hidden_cell (h : T.Prepared L d q) (fill : T.layout.Filled q s)
    {t : T.cells} {e : Dart E} {k} (m : e ∈ (s k).1.order ∨ e ∈ (s k).2.order)
    (mem : t ∈ T.layout.vertices.flatten) (off : (T.layout.prescription t).corner = none)
    (hit : T.wiring.hiddenFrom s t = some e) :
    name (h.signals s) t = T.layout.stamp q s e := by
  let src := T.wiring.enforce q s
  have status := T.wiring.enforce_status s h.rows t
  rw [off] at status
  have off' : ∃ a, src t = .omitted a := by
    change (src t).corner.isSome = false at status
    cases e : src t with
    | omitted a => exact ⟨a,rfl⟩
    | _ => rw [e] at status; contradiction
  obtain ⟨a,ma⟩ := off'
  obtain ⟨b,eq,val⟩ := fill.lookup h.rows.all m src
  have pr : (h.uniform s).prescription t = .omitted b := by
    change (T.layout.update s src []).hide q (T.wiring.hiddenFrom s) t = _
    simp only [Layout.hide,show (T.layout.update s src []).prescription t = .omitted a from ma,hit,eq]
  rw [val,name,signals,Bundle.pin]
  simp only [Layout.update,Layout.setPorts,mem,↓reduceIte,pr]

theorem omitted_signals (h : T.Prepared L d q) (fill : T.layout.Filled q s)
    (m : ds ∈ T.layout.vertices) (src : T.wiring.atVertex ds = some xs)
    (len : (omitted T.layout ds).length = (tailsFrom T.bundle T.layout s xs).length) :
    (omitted T.layout ds).map (name (h.signals s)) =
      (tailsFrom T.bundle T.layout s xs).map (T.layout.stamp q s) := by
  have maps := Wiring.hiddenFrom_list h.rows m src len
  let read : Option (Dart E) → Signal T.cells := fun z =>
    (z.map (T.layout.stamp q s)).getD (.inr 0)
  have byMap := congrArg (List.map read) maps
  rw [List.map_map,List.map_map] at byMap
  refine Eq.trans (List.map_congr_left ?_) byMap
  intro t ht
  have hit := List.mem_map_of_mem (f:=T.wiring.hiddenFrom s) ht
  rw [maps] at hit
  obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
  obtain ⟨k,exactness⟩ := Wiring.tailsFrom_named he
  obtain ⟨mem,off⟩ := List.mem_filter.mp ht
  rw [Function.comp_apply,← eq]
  exact hidden_cell h fill exactness (List.mem_flatten.mpr ⟨_,m,mem⟩)
    (Option.isNone_iff_eq_none.mp off) eq.symm

end ConvexOrthogonal.SPQR.Mixed.Template.Prepared

