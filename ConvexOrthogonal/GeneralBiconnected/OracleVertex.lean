import ConvexOrthogonal.GeneralBiconnected.OracleIndex
import ConvexOrthogonal.GeneralBiconnected.OracleCut

/-!
# §5.3. Angular balance with omitted sectors

Degrees count all sectors. A retained sector contributes its actual arc
pair to the sum at the vertex. A sector omitted from the rows contributes
the zero pair and its prescribed rotation is in the supply.
-/
namespace ConvexOrthogonal.Common.Choice.Index
open Prescriptions
variable {D V C F : Type} {G : Choice D} (I : G.Index V C F)

theorem named_owner {c : C} {d : D} (he : I.slot c = .inl d) :
    ∃ v, I.owner c = some v ∧ d ∈ I.vertex v ∧ (G.p d).corner ≠ none := by
  cases ho : I.owner c with
  | none =>
    obtain ⟨_,bad⟩ := (I.fixed c).mp ho
    rw [he] at bad
    contradiction
  | some v =>
    have mem := List.mem_map_of_mem (f := I.slot) ((I.at_vertex c v).mpr ho)
    rw [I.vertex_slots,he] at mem
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp mem
    obtain rfl := Sum.inl.inj eq
    obtain ⟨hd,hk⟩ := List.mem_filter.mp hx
    exact ⟨v,rfl,hd,Option.isSome_iff_ne_none.mp hk⟩

private theorem drop_zero (p : D → Source) (a : D → Angular) (l : List D)
    (zero : ∀ d ∈ l, (p d).corner = none → a d = ⟨0,0⟩) :
    ((l.filter (fun d => (p d).corner.isSome)).map (Angular.net ∘ a)).sum =
      (l.map (Angular.net ∘ a)).sum := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    specialize ih (fun x hx => zero x (List.mem_cons_of_mem _ hx))
    rw [List.filter_cons]
    split
    · simp [ih]
    next hk =>
      have h := zero d (by simp) (by simpa using hk)
      rw [ih,List.map_cons,List.sum_cons,Function.comp_apply,h]
      simp [Angular.net]

theorem corner_sum (a : D → Angular)
    (zero : ∀ d ∈ G.vertices.flatten, (G.p d).corner = none → a d = ⟨0,0⟩) (v) :
    ((I.corners v).map (Angular.net ∘ (angle a ∘ I.slot))).sum =
      ((I.vertex v).map (Angular.net ∘ a)).sum := by
  rw [← Function.comp_assoc,← List.map_map,I.vertex_slots,List.map_map]
  apply drop_zero
  exact fun d hd => zero _ (List.mem_flatten.mpr
    ⟨_, (I.vertex_lists _).mpr ⟨_,rfl⟩,hd⟩)

theorem vertex_iff (a : D → Angular) :
    (∀ l ∈ G.vertices, Balanced l G.p a) ↔
      (∀ c, (source G.p (I.slot c)).Arc
        (((I.owner c).map (fun v => (I.vertex v).length)).getD 0) (angle a (I.slot c))) ∧
      (∀ v, ((I.corners v).map (Angular.net ∘ (angle a ∘ I.slot))).sum =
        supply (I.vertex v) G.p) ∧
      (∀ d ∈ G.vertices.flatten, (G.p d).corner = none → a d = ⟨0,0⟩) := by
  have listed (v) := (I.vertex_lists (I.vertex v)).mpr ⟨_,rfl⟩
  constructor
  · intro rows
    have zero (d) (hd : d ∈ G.vertices.flatten) (out : (G.p d).corner = none) :
        a d = ⟨0,0⟩ := by
      obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp hd
      exact ((rows _ hl).1 d hm).2 (by intro eq; rw [eq] at out; contradiction)
    refine ⟨?_,fun v => (I.corner_sum _ zero v).trans (rows _ (listed v)).2,zero⟩
    intro c
    cases he : I.slot c with
    | inr z => simp [source,angle,Source.Arc,Angular.Valid,Bit]
    | inl d =>
      obtain ⟨v,ho,hd,_⟩ := I.named_owner he
      rw [ho]
      exact (rows _ (listed v)).1 d hd
  · rintro ⟨arcs,sums,zero⟩ l hl
    obtain ⟨v,rfl⟩ := (I.vertex_lists _).mp hl
    refine ⟨?_,(I.corner_sum _ zero v).symm.trans (sums v)⟩
    intro d hd
    by_cases out : (G.p d).corner = none
    · rw [zero _ (List.mem_flatten.mpr ⟨_,hl,hd⟩) out]
      simp [Source.Arc,Angular.Valid,Bit]
    · have mem : Sum.inl d ∈ (I.corners v).map I.slot := by
        rw [I.vertex_slots]
        exact List.mem_map_of_mem (List.mem_filter.mpr ⟨hd,Option.isSome_iff_ne_none.mpr out⟩)
      obtain ⟨c,hc,he⟩ := List.mem_map.mp mem
      specialize arcs c
      rw [(I.at_vertex c v).mp hc,he] at arcs
      exact arcs

theorem project (a : C → Angular) (h : ∀ c, I.owner c = none → a c = ⟨0,0⟩) :
    ∃ f : D → Angular,
      (∀ d ∈ G.vertices.flatten, (G.p d).corner = none → f d = ⟨0,0⟩) ∧ a = angle f ∘ I.slot := by
  classical
  let f (d : D) : Angular := if e : ∃ c, I.slot c = .inl d then a e.choose else ⟨0,0⟩
  refine ⟨f,?_,?_⟩
  · intro d _ out
    unfold f
    split
    next e =>
      obtain ⟨_,_,_,ne⟩ := I.named_owner e.choose_spec
      contradiction
    · rfl
  · funext c
    rw [Function.comp_apply]
    cases eq : I.slot c with
    | inl d =>
      change a c = f d
      have e : ∃ x, I.slot x = .inl d := ⟨c,eq⟩
      unfold f
      rw [dite_eq_left e]
      exact congrArg a (I.unique _ _ _ eq e.choose_spec)
    | inr z => exact h c ((I.fixed c).mpr ⟨_,eq⟩)

end ConvexOrthogonal.Common.Choice.Index
