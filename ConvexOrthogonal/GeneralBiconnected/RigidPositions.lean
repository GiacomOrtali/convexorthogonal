import ConvexOrthogonal.GeneralBiconnected.RigidGiven
import ConvexOrthogonal.GeneralBiconnected.RigidExterior

/-! §5.3. Disjoint symbolic slot names. The entrance belongs to a
bank, frozen tails to that bank and an index, gadget slots to an edge
and an index, and the two omitted exterior lists to separate poles. -/
namespace ConvexOrthogonal.Oracle
open Prescriptions
variable {J S K E : Type} {u v : PoleSpec (Dart E)}

inductive Position (J : Type) where
  | join (x : J × Bank)
  | port (b : Bank) (i : Nat)
  | tail (x : J × Bank) (i : Nat)
  | cell (j : J) (i : Nat)
  deriving DecidableEq

namespace Position

def chain (j : J) : ChainCells (Position J) where
  pairs := (List.range 6).map (fun i => (cell j (2*i),cell j (2*i+1)))
  six := by simp

def lens (j : J) (i : Fin 10) : Position J := cell j i

def home : Position J → Option J
  | join x | tail x _ => some x.1
  | cell j _ => some j
  | port .. => none

def expand (q : State u v) : Bank → List (Option Letter)
  | .right => q.portU.exterior
  | .left => q.portV.exterior

def source (q : State u v) : Position J → Source
  | port b i => .omitted (((expand q b)[i]?).getD none)
  | tail .. => .omitted none
  | _ => .free

def extra (q : State u v) (b : Bank) : List (Position J) :=
  (List.range (expand q b).length).map (port b)

theorem extra_source (q : State u v) (b : Bank) :
    (extra (J:=J) q b).map (source q) = (expand q b).map Source.omitted := by
  apply List.ext_getElem (by simp [extra])
  intro i hi hj
  have ok : i < (expand q b).length := by simpa using hj
  simp [extra,source,ok]

theorem extra_length (q : State u v) (b : Bank) : 2 ≤ (extra (J:=J) q b).length := by
  have a := List.length_pos_of_ne_nil u.outside_ne
  have c := List.length_pos_of_ne_nil v.outside_ne
  cases b <;> simp only [extra,List.length_map,List.length_range,expand,
    PortRecord.exterior_length] <;> omega

theorem extra_omitted (q : State u v) (b : Bank) :
    (extra (J:=J) q b).filter (fun d => ((source q d).corner).isNone) = extra q b := by
  apply List.filter_eq_self.mpr
  intro d h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem extra_home (q : State u v) (b : Bank) {p : Position J} (h : p ∈ extra q b) :
    p.home = none := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem extra_unique (q : State u v) :
    ((extra (J:=J) q .right) ++ extra q .left).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨List.nodup_range.map (fun _ _ h => (port.inj h).2),
    List.nodup_range.map (fun _ _ h => (port.inj h).2),?_⟩
  rintro p hp r hr rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp hp
  obtain ⟨_,_,e⟩ := List.mem_map.mp hr
  cases e

end Position
end ConvexOrthogonal.Oracle
