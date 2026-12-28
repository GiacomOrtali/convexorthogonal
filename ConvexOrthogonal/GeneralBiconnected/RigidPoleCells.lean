import ConvexOrthogonal.GeneralBiconnected.RigidVertexRows

/-! §5.3. The two pole stars retain every corner between consecutive
children. The other slots contain the tails of the frozen blocks and
the exterior subdivision of the pole record. There is one extra slot
per incident dart on the reference side, plus its leading sector. -/
namespace ConvexOrthogonal
namespace Oracle.Wiring
open Prescriptions
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E} {W : Wiring B A}
  {F : W.Front} {u v : PoleSpec (Dart E)} {q : State u v}
  {xs : List (J × Bank)} {s : A.Setting} {ds tail extra : List D}

theorem Balances.aggregate {ys : List (Signal D)} {sectors : List (Option Letter)}
    {α : Nat} (h : (sectors.map sectorSize).sum = (α : Int)) :
    Balances (.inr (α : Int) :: ys)
      (ys ++ (sectors.map sectorSize).map Sum.inr) := by
  constructor
  · have eq (ls : List Int) : freeSignals (D:=D) (ls.map Sum.inr) = [] := by
      induction ls <;> simp_all [freeSignals]
    rw [freeSignals,freeSignals,List.filterMap_append]
    change (freeSignals ys).Perm (freeSignals ys ++ freeSignals _)
    rw [eq,List.append_nil]
  · simp only [fixedSignals,List.map_cons,List.map_append,List.map_map,List.sum_cons,
      List.sum_append,Sum.elim_inr]
    change (α : Int) + fixedSignals ys = fixedSignals ys + (sectors.map sectorSize).sum
    rw [h,add_comm]

variable [DecidableEq D]

def PoleCells (W : Wiring B A) (xs : List (J × Bank)) (ds : List D) (α : Nat) : Prop :=
  ∃ (tail extra : List D) (sectors : List (Option Letter)),
    ds.Perm (xs.tail.map B.before ++ tail ++ extra) ∧
    omitted A ds = tail ++ extra ∧ W.atVertex ds = some xs ∧
    tail.length = (tailsFrom B A (initial A) xs).length ∧
    extra.map A.prescription = sectors.map Source.omitted ∧
    (sectors.map sectorSize).sum = (α : Int)

theorem hidden_split (rows : A.Indexed q) (m : ds ∈ A.vertices)
    (src : W.atVertex ds = some xs) (split : omitted A ds = tail ++ extra)
    (len : tail.length = (tailsFrom B A s xs).length) :
    tail.map (W.hiddenFrom s) = (tailsFrom B A s xs).map some ∧
      ∀ d ∈ extra, W.hiddenFrom s d = none := by
  have nd : (omitted A ds).Nodup := ((List.nodup_flatten.mp rows.vertices).1 _ m).filter _
  have atIndex (j : Nat) (hj : j < (omitted A ds).length) :
      W.hiddenFrom s (omitted A ds)[j] = (tailsFrom B A s xs)[j]? := by
    obtain ⟨hd,off⟩ := List.mem_filter.mp (List.getElem_mem (l:=omitted A ds) hj)
    have empty := Option.isNone_iff_eq_none.mp off
    have loc := locate_hidden rows.vertices m hd
    simp only [hiddenFrom,empty,Option.isSome_none,Bool.false_eq_true,↓reduceIte,loc,
      src,nd.idxOf_getElem j hj]
  rw [split] at atIndex
  constructor
  · apply List.ext_getElem (by simp [len])
    intro j hj hk
    have hj' : j < tail.length := by simpa using hj
    have one := atIndex j (by rw [List.length_append]; omega)
    rw [List.getElem_append_left hj',List.getElem?_eq_getElem (by omega)] at one
    rw [List.getElem_map,List.getElem_map,one]
  intro d hd
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hd
  have one := atIndex (tail.length + j) (by rw [List.length_append]; omega)
  rw [List.getElem_append_right (by omega),List.getElem?_eq_none (by omega)] at one
  simpa only [Nat.add_sub_cancel_left] using one

end Oracle.Wiring

namespace SPQR.Mixed.Template.Prepared
open Oracle Wiring Prescriptions
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
  {s : T.layout.Setting} {xs : List (J × Bank)} {ds tail extra : List T.cells}
  {sectors : List (Option Letter)} [DecidableEq T.cells] [DecidableEq E]

theorem pole_exterior (h : T.Prepared L d q) (s : T.layout.Setting)
    (live : extra ⊆ T.layout.vertices.flatten)
    (off : ∀ t ∈ extra, T.wiring.hiddenFrom s t = none)
    (exactness : extra.map T.layout.prescription = sectors.map Source.omitted) :
    extra.map (name (h.signals s)) = (sectors.map sectorSize).map Sum.inr := by
  let angle : Source → Signal T.cells := fun p => match p with
    | .omitted a => .inr (sectorSize a)
    | _ => .inr 0
  have eq := congrArg (List.map angle) exactness
  rw [List.map_map,List.map_map] at eq
  rw [List.map_map]
  refine Eq.trans (List.map_congr_left ?_) eq
  intro t ht
  have hit := List.mem_map_of_mem (f:=T.layout.prescription) ht
  rw [exactness] at hit
  obtain ⟨a,_,value⟩ := List.mem_map.mp hit
  have out : t ∉ T.wiring.joins.map T.bundle.before := by
    intro m
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    obtain ⟨row,r,e⟩ := T.wiring.listed q hx
    have on := (h.rows.corner r e).1
    rw [← value] at on
    exact on rfl
  have pr : (h.uniform s).prescription t = .omitted a := by
    change (T.layout.update s (T.wiring.enforce q s) []).hide q (T.wiring.hiddenFrom s) t = _
    simp only [Layout.hide,Layout.update,Layout.setPorts,T.wiring.enforce_out q s out,
      ← value,off t ht]
  rw [Function.comp_apply,← value,name,signals,Bundle.pin]
  simp only [Layout.update,Layout.setPorts,live ht,↓reduceIte,pr]
  rfl

theorem pole_tails (h : T.Prepared L d q) (fill : T.layout.Filled q s)
    (m : ds ∈ T.layout.vertices) (src : T.wiring.atVertex ds = some xs)
    (split : omitted T.layout ds = tail ++ extra)
    (len : tail.length = (tailsFrom T.bundle T.layout s xs).length)
    (exactness : extra.map T.layout.prescription = sectors.map Source.omitted) :
    (tail.map (name (h.signals s)) =
      (tailsFrom T.bundle T.layout s xs).map (T.layout.stamp q s)) ∧
    extra.map (name (h.signals s)) = (sectors.map sectorSize).map Sum.inr := by
  obtain ⟨maps,off⟩ := Wiring.hidden_split h.rows m src split len
  have present {t} (ht : t ∈ tail ++ extra) :=
    List.mem_filter.mp (show t ∈ omitted T.layout ds from split.symm ▸ ht)
  refine ⟨?_,h.pole_exterior s (fun t ht =>
    List.mem_flatten.mpr ⟨_,m,(present (List.mem_append_right _ ht)).1⟩) off exactness⟩
  let read : Option (Dart E) → Signal T.cells := fun z =>
    (z.map (T.layout.stamp q s)).getD (.inr 0)
  have byMap := congrArg (List.map read) maps
  rw [List.map_map,List.map_map] at byMap
  refine Eq.trans (List.map_congr_left ?_) byMap
  intro t ht
  have hit := List.mem_map_of_mem (f:=T.wiring.hiddenFrom s) ht
  rw [maps] at hit
  obtain ⟨e,he,eq⟩ := List.mem_map.mp hit
  obtain ⟨k,exactness'⟩ := Wiring.tailsFrom_named he
  obtain ⟨mem,off'⟩ := present (List.mem_append_left _ ht)
  rw [Function.comp_apply,← eq]
  exact hidden_cell h fill exactness' (List.mem_flatten.mpr ⟨_,m,mem⟩)
    (Option.isNone_iff_eq_none.mp off') eq.symm

end SPQR.Mixed.Template.Prepared
end ConvexOrthogonal
