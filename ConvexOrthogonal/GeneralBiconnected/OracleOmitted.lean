import ConvexOrthogonal.GeneralBiconnected.OracleTemplateGenerate
import ConvexOrthogonal.GeneralBiconnected.OracleKeep

/-! §5.3. Locate the omitted positions in a template by their
vertex. Within a vertex these positions only contribute to the sum.
Assign them in order to the interior darts of the frozen blocks. A
static length test ensures that each such dart is used exactly once. -/

namespace ConvexOrthogonal.Oracle.Wiring
open Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G : Plane E}
  {l r : Side E} {P : Wiring.Pieces B A} {s : A.Setting} {g : Dart E → Nat}
  {ds : List D} {xs : List (J × Bank)}

def omitted (A : Layout D K E) (ds : List D) :=
  ds.filter (fun d => (A.prescription d).corner.isNone)

def tails (P : Pieces B A) (xs : List (J × Bank)) :=
  xs.flatMap fun x => match B.model x.1 with
    | .frozen _ => (Component.pole (P x.1).branch x.2).tail
    | _ => []

variable [DecidableEq D]

def atVertex (W : Wiring B A) (ds : List D) :=
  W.vertices.find? (fun xs => xs.any fun x => ds.contains (B.before x))

def hidden (W : Wiring B A) (P : Pieces B A) (d : D) : Option (Dart E) :=
  if (A.prescription d).corner.isSome then none else
    match A.vertices.find? (fun t => t.contains d) with
    | none => none
    | some ds =>
      match W.atVertex ds with
      | none => none
      | some xs => (tails P xs)[(omitted A ds).idxOf d]?

private theorem find_vertex {vs : List (List D)} {d : D} (nd : vs.flatten.Nodup)
    (m : ds ∈ vs) (hd : d ∈ ds) : vs.find? (fun t => t.contains d) = some ds := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp m with rfl | m
    · simp [hd]
    · have ne : d ∉ a := fun h =>
        nd.2.2 _ h _ (List.mem_flatten.mpr ⟨_,m,hd⟩) rfl
      simpa [ne] using ih nd.2.1 m

theorem hidden_list (rows : A.Indexed q) (m : ds ∈ A.vertices) (atV : W.atVertex ds = some xs)
    (len : (omitted A ds).length = (tails P xs).length) :
    (omitted A ds).map (W.hidden P) = (tails P xs).map some := by
  have nd : (omitted A ds).Nodup := ((List.nodup_flatten.mp rows.vertices).1 _ m).filter _
  apply List.ext_getElem (by simp [len])
  intro j hj hk
  rw [List.getElem_map,List.getElem_map]
  have hi : j < (omitted A ds).length := by simpa only [List.length_map] using hj
  have mm := List.getElem_mem (l:=omitted A ds) hi
  obtain ⟨hd,off⟩ := List.mem_filter.mp mm
  have empty := Option.isNone_iff_eq_none.mp off
  have loc := find_vertex rows.vertices m hd
  simp only [hidden,empty,Option.isSome_none,Bool.false_eq_true,↓reduceIte,loc,
    atV,nd.idxOf_getElem j hi,List.getElem?_eq_getElem (show j < (tails P xs).length by omega)]

omit [DecidableEq D] in
theorem Incidence.tail_named (I : W.Incidence P G l r q) {h : CommonAngles G l r q g}
    (e : ∀ j k (eq : B.model j = .frozen k),
      s k = ((I.frozen j k eq).1.record h,(I.frozen j k eq).2.record h))
    {d} (mem : d ∈ tails P xs) : ∃ k, d ∈ (s k).1.order ∨ d ∈ (s k).2.order := by
  obtain ⟨⟨j,b⟩,_,hd⟩ := List.mem_flatMap.mp mem
  change d ∈ (match B.model j with
    | .frozen _ => (Component.pole (P j).branch b).tail
    | _ => []) at hd
  cases eq : B.model j with
  | chain | lens => simp [eq] at hd
  | frozen k =>
    simp only [eq] at hd
    refine ⟨k,?_⟩
    rw [e j k eq]
    cases b
    · exact .inr (List.mem_append_left _ (List.mem_cons_of_mem _ hd))
    · exact .inl (List.mem_append_left _ (List.mem_cons_of_mem _ hd))

theorem hidden_mem (rows : A.Indexed q) (m : ds ∈ A.vertices) (atV : W.atVertex ds = some xs)
    (len : (omitted A ds).length = (tails P xs).length)
    {t} (ht : t ∈ omitted A ds) : ∃ d ∈ tails P xs, W.hidden P t = some d := by
  have mem := List.mem_map_of_mem (f:=W.hidden P) ht
  rw [hidden_list rows m atV len] at mem
  obtain ⟨d,hd,eq⟩ := List.mem_map.mp mem
  exact ⟨d,hd,eq.symm⟩

end ConvexOrthogonal.Oracle.Wiring
