import ConvexOrthogonal.GeneralBiconnected.RigidValid

/-! §5.3. The list of hidden corners at an ordinary skeleton vertex
is ordered by the interior darts of its frozen blocks. Its length
is independent of the particular tuple of records. -/
namespace ConvexOrthogonal.Oracle
open Prescriptions Angles
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E} {W : Wiring B A}
  {u v : PoleSpec (Dart E)} {q : State u v} {s : A.Setting}
  {xs : List (J × Bank)} {ds : List D}

namespace Wiring

theorem tailsFrom_length (B : Bundle J D K E) (A : Layout D K E) (s t : A.Setting)
    (xs : List (J × Bank)) :
    (tailsFrom B A s xs).length = (tailsFrom B A t xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [tailsFrom,List.flatMap_cons,tailsFrom,List.flatMap_cons,List.length_append,
      List.length_append]
    apply congrArg₂ Nat.add _ ih
    rcases x with ⟨j,b⟩
    dsimp only
    have len {p : PoleSpec (Dart E)} (a : PortRecord p) : a.block.length = p.inside.length :=
      a.block_perm.length_eq
    cases B.model j <;> cases b <;> simp [Component.tailKeys,len]

theorem tailsFrom_named {e : Dart E} (m : e ∈ tailsFrom B A s xs) :
    ∃ k, e ∈ (s k).1.order ∨ e ∈ (s k).2.order := by
  obtain ⟨⟨j,b⟩,_,t⟩ := List.mem_flatMap.mp m
  change e ∈ (B.model j).tailKeys A s b at t
  cases h : B.model j with
  | frozen k =>
    rw [h] at t
    refine ⟨k,?_⟩
    cases b
    · exact .inr (List.mem_append_left _ (List.mem_of_mem_drop t))
    exact .inl (List.mem_append_left _ (List.mem_of_mem_drop t))
  | _ => cases b <;> simp [h,Component.tailKeys] at t

variable [DecidableEq D]

theorem locate_hidden {vs : List (List D)} {d : D} (nd : vs.flatten.Nodup)
    (m : ds ∈ vs) (hd : d ∈ ds) : vs.find? (fun t => t.contains d) = some ds := by
  induction vs with
  | nil => contradiction
  | cons a vs ih =>
    rw [List.flatten_cons,List.nodup_append] at nd
    rcases List.mem_cons.mp m with rfl | m
    · simp [hd]
    have ne : d ∉ a := fun h =>
      nd.2.2 _ h _ (List.mem_flatten.mpr ⟨_,m,hd⟩) rfl
    simpa [ne] using ih nd.2.1 m

theorem hiddenFrom_list (rows : A.Indexed q) (m : ds ∈ A.vertices) (src : W.atVertex ds = some xs)
    (len : (omitted A ds).length = (tailsFrom B A s xs).length) :
    (omitted A ds).map (W.hiddenFrom s) = (tailsFrom B A s xs).map some := by
  have nd : (omitted A ds).Nodup := ((List.nodup_flatten.mp rows.vertices).1 _ m).filter _
  apply List.ext_getElem (by simp [len])
  intro j hj hk
  rw [List.getElem_map,List.getElem_map]
  have hi : j < (omitted A ds).length := by simpa only [List.length_map] using hj
  obtain ⟨hd,off⟩ := List.mem_filter.mp (List.getElem_mem (l:=omitted A ds) hi)
  have empty := Option.isNone_iff_eq_none.mp off
  have loc := locate_hidden rows.vertices m hd
  simp only [hiddenFrom,empty,Option.isSome_none,Bool.false_eq_true,↓reduceIte,loc,
    src,nd.idxOf_getElem j hi,List.getElem?_eq_getElem (show j < (tailsFrom B A s xs).length by omega)]

end Wiring

namespace Layout
variable [DecidableEq E]

def stamp (A : Layout D K E) (q : State u v) (s : A.Setting) (d : Dart E) : Signal D :=
  .inr (A.valuation q s d)

theorem Filled.lookup (fill : A.Filled q s) (all : ∀ k, k ∈ A.keys)
    {e : Dart E} {k} (m : e ∈ (s k).1.order ∨ e ∈ (s k).2.order)
    (p : D → Source) :
    ∃ t, (A.update s p []).source q e = .prescribed t ∧
      A.stamp q s e = .inr (sectorSize t) := by
  have any : ∃ t, Wiring.Names (A.update s p []) q e (sectorSize t).toNat := by
    obtain ⟨a,b⟩ := (fill.values all).2.2 k
    rcases m with hu | hv
    · obtain ⟨t,eq⟩ := Angles.letter a hu
      exact ⟨t,.inr (.inr ⟨k,.inl ⟨_,a,hu,eq.symm⟩⟩)⟩
    obtain ⟨t,eq⟩ := Angles.letter b hv
    exact ⟨t,.inr (.inr ⟨k,.inr ⟨_,b,hv,eq.symm⟩⟩)⟩
  rcases (A.update s p []).source_spec q e with no | ⟨t,eq,yes⟩
  · obtain ⟨t,h⟩ := any
    exact ((source_free (A:=A.update s p []) all).mp no t h).elim
  refine ⟨t,eq,?_⟩
  have val := fill.agrees all (d:=e) (n:=(sectorSize t).toNat) yes
  rw [stamp,val,Int.toNat_of_nonneg (by have := sectorSize_bounds t; omega)]

end Layout
end ConvexOrthogonal.Oracle

