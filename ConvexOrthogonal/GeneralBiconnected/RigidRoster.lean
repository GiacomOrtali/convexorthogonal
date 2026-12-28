import ConvexOrthogonal.GeneralBiconnected.RigidTally
import ConvexOrthogonal.GeneralBiconnected.RigidVertexPlan

/-! §5.3. Physical stars with the two exterior intervals of the
reference. Omitting their leading positions cancels exactly the two
open-path cuts. Frozen tails disappear by filtering omitted slots. -/
namespace ConvexOrthogonal.Oracle.Wiring
open Prescriptions
variable {J S K E : Type} {A : Layout S K E} {B : Bundle J S K E} {W : Wiring B A}
  {F : W.Front} {u v : PoleSpec (Dart E)} {q : State u v}
  {xs : List (J × Bank)} {ds : List S}

private def active (A : Layout S K E) (ds : List S) :=
  ds.filter (fun d => (A.prescription d).corner.isSome)

private theorem active_split {ys : List S} (p : ds.Perm (ys ++ omitted A ds)) :
    (active A ds).Perm ys := by
  have turn := List.filter_append_perm (fun d => (A.prescription d).corner.isSome) ds
  have eq : (fun d => !(A.prescription d).corner.isSome) =
      fun d => (A.prescription d).corner.isNone := by
    funext d
    cases (A.prescription d).corner <;> rfl
  rw [eq] at turn
  exact (List.perm_append_right_iff (omitted A ds)).mp (turn.trans p)

private theorem active_append (A : Layout S K E) (xs ys : List S) :
    active A (xs ++ ys) = active A xs ++ active A ys := List.filter_append _ _

variable [DecidableEq S]

def Front.Full (F : W.Front) (q : State u v) :=
  ∃ (f : List (J × Bank) → List S) (du dv : List S),
    A.vertices.Perm ([du,dv] ++ F.rest.map f ++
      B.keys.flatMap (fun j => (B.model j).auxiliary)) ∧
    (∀ xs ∈ F.rest, W.VertexCells xs (f xs)) ∧
    W.PoleCells F.first du q.portU.alpha ∧ W.PoleCells F.second dv q.portV.alpha

theorem Front.Full.plan (p : F.Full q) : F.VertexPlan q := .inr p

private theorem pole_active {x : J × Bank} {α : Nat}
    (h : W.PoleCells (x :: xs) ds α) (locked : frozen B (x :: xs)) :
    (B.before x :: active A ds).Perm ((x :: xs).flatMap B.visible) := by
  obtain ⟨ta,ex,_,perm,om,_⟩ := h
  rw [locked.exposed,List.map_cons]
  apply List.Perm.cons
  apply active_split
  rw [om,← List.append_assoc]
  exact perm

private theorem ordinary {f : List (J × Bank) → List S} {rest : List (List (J × Bank))}
    (h : ∀ xs ∈ rest, W.VertexCells xs (f xs)) :
    (active A (rest.map f).flatten).Perm (rest.flatten.flatMap B.visible) := by
  induction rest with
  | nil => exact List.Perm.refl _
  | cons xs rest ih =>
    rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.flatMap_append,active_append]
    exact (active_split (h xs List.mem_cons_self).split).append
      (ih fun _ m => h _ (List.mem_cons_of_mem _ m))

theorem Front.Full.names (p : F.Full q)
    (live : ∀ d ∈ (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten,
      (A.prescription d).corner.isSome) :
    (B.before W.paths.r :: B.before W.paths.l :: active A A.vertices.flatten).Perm
      (W.vertices.flatten.flatMap B.visible ++
        (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten) := by
  obtain ⟨f,du,dv,perm,rest,pu,pv⟩ := p
  have base := perm.flatten.filter (fun d => (A.prescription d).corner.isSome)
  have cut := (pole_active pu F.atU).append (pole_active pv F.atV)
  rw [F.eq,List.flatten_cons,List.flatten_cons,List.flatMap_append,List.flatMap_append]
  refine (List.Perm.cons _ (List.Perm.cons _ base)).trans ?_
  rw [List.flatten_append,List.flatten_append,List.filter_append,List.filter_append,
    List.filter_eq_self.mpr live,List.flatten_cons,List.flatten_cons,List.flatten_nil,
    List.append_nil,List.filter_append]
  simp only [← List.append_assoc]
  refine List.Perm.trans ?_ ((cut.append (ordinary rest)).append_right _)
  simp only [List.append_assoc,List.cons_append]
  exact (List.Perm.cons _ List.perm_middle.symm)

theorem Front.Full.corners (p : F.Full q) (faces : W.CoversFaces) (inactive : A.inactive = [])
    (split : (B.keys.flatMap (fun j => (B.model j).key)).Perm A.keys)
    (live : ∀ d ∈ (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten,
      (A.prescription d).corner.isSome) :
    ((A.rows q).flatMap Prod.snd).Perm A.inventory := by
  have names := (p.names live).symm.map (Sum.inl (β:=K × Bank))
  have m := (faces.tally inactive split q).trans (names.append_right _)
  exact m.cons_inv.cons_inv

end ConvexOrthogonal.Oracle.Wiring
