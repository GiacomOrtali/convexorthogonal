import ConvexOrthogonal.GeneralBiconnected.StreamingScan

/-! §§5.5–5.6. A retained entry gives the mirror and set of
exceptions of an actual minimizing placement. Failing queries store
no certificate. The row list is generated without the cubic list of
exception sets. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Plane.Removal Oracle MessageBounds
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} [DecidableEq E] [DecidableEq J]

namespace Schemes
variable (S : Schemes J L d q) (sub : Inputs L d)

theorem winning {n b C} (h : S.reduce sub = some (n,b,C)) :
    C ⊆ (S.candidates b).toFinset ∧ C.card ≤ 3 ∧
    ∃ p, S.create b C = some p ∧ p.score sub = some n := by
  have one (r : Bool) (x : Finset J) (hx : x ∈ upTo 3 (S.candidates r))
      (eq : S.test sub r x = some (n,b,C)) :
      C ⊆ (S.candidates b).toFinset ∧ C.card ≤ 3 ∧
      ∃ p, S.create b C = some p ∧ p.score sub = some n := by
    obtain ⟨p,hp,e⟩ := Option.bind_eq_some_iff.mp eq
    obtain ⟨m,hm,e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨l,s⟩ := (mem_upTo ..).mp hx
    exact ⟨l,s,p,hp,hm⟩
  let z := stream 3 (S.candidates false) (S.test sub false) none
  rcases stream_mem 3 (S.candidates true) (S.test sub true) z with eq|⟨x,hx,e⟩
  · have hz := eq.symm.trans h
    rcases stream_mem 3 (S.candidates false) (S.test sub false) none with e|⟨x,hx,e⟩
    · cases e.symm.trans hz
    exact one false x hx (e.symm.trans hz)
  · exact one true x hx (e.symm.trans h)

omit [DecidableEq E] in
theorem visits_bound (nd : S.Distinct) (b : Bool) :
    visits 3 (S.candidates b) + 1 = 2 * S.count b := by
  rw [visits_eq,choices_length (nd b)]
  rfl

end Schemes

namespace Scripts
variable (S : Scripts J L d u v) (sub : Inputs L d)

abbrev Saved (u v : PoleSpec (Dart E)) (J : Type) :=
  List (State u v × Winner (Bool × Finset J))

def keepOne (q : State u v) : Winner (Bool × Finset J) :=
  if h : q.retain = true then (S q (q.retain_iff.mp h)).reduce sub else none

def saved : Saved u v J :=
  ((Enumeration.all u v).filter (Rows.keep true)).map fun q => (q,keepOne S sub q)

def readBack (xs : Saved u v J) : Rows u v :=
  xs.map (fun x => (x.1,price x.2))

theorem recover_price : readBack (saved S sub) = run S sub := by
  unfold readBack saved run Rigid.run Rows.write
  rw [List.map_map]
  apply List.map_congr_left
  intro q hq
  have keep : q.retain = true := (List.mem_filter.mp hq).2
  simp only [Function.comp_apply,keepOne,dite_eq_left keep,Schemes.reduce_eq]
  rfl

theorem certificate {n b C} (h : (q,some (n,b,C)) ∈ saved S sub) :
    C.card ≤ 3 ∧ ∃ (hq : q.ThreeCapState) (p : Pattern J L d q),
      (S q hq).create b C = some p ∧ p.score sub = some n := by
  obtain ⟨z,_,e⟩ := List.mem_map.mp h
  have he : z = q := congrArg Prod.fst e
  subst z
  have val : keepOne S sub q = some (n,b,C) := congrArg Prod.snd e
  unfold keepOne at val
  split at val
  next hq =>
    obtain ⟨_,small,data⟩ := (S q _).winning sub val
    exact ⟨small,_,data⟩
  next => contradiction

theorem saved_size : (saved S sub).length ≤ StateCode.bound := by
  rw [saved,List.length_map]
  exact (List.length_filter_le _ _).trans (Enumeration.length_bound _ _)

end Scripts
end ConvexOrthogonal.SPQR.Mixed
