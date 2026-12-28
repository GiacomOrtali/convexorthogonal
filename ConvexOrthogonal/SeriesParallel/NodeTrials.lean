import ConvexOrthogonal.GeneralBiconnected.CutRoots
import ConvexOrthogonal.SeriesParallel.NodeAnchors

/-!
§4.5 le:all-tables, th:28. Generate the trial for a given outer
dart from an indexed leaf. The choice at the other end of the tree
edge needs one comparison of vertex names. The proof uses the cuts
to identify the actual dart of each complementary outside list.
-/
namespace ConvexOrthogonal.SPQR.Cuts
open Plane Plane.Removal
variable {N E V : Type} {D : Data N E V} {H : Plane E} {n : Nat}
    (b : NodeIndex D.tree n) [DecidableEq V]

def opposite (D : Data N E V) (d : Direction D.tree) (a : Bool) : Bool :=
  if D.endAt d.flip false = D.endAt d a then false else true

theorem opposite_spec (c : Cuts D H) (d : Direction D.tree) (a : Bool) :
    D.endAt d.flip (opposite D d a) = D.endAt d a ∧
    D.endAt d.flip (!(opposite D d a)) = D.endAt d (!a) := by
  obtain ⟨f,x,y⟩ := c.turned d a
  have eq : opposite D d a = f := by
    cases f with
    | false => exact ite_eq_left x
    | true =>
      apply ite_eq_right
      intro e
      exact c.endpoints d.flip false (e.trans x.symm)
  rw [eq]
  exact ⟨x,y⟩

def trialAt (D : Data N E V) (b : NodeIndex D.tree n) (x : Dart E) : Trial D :=
  let d := b.anchor (D.q x.1)
  ⟨x,(d.flip,opposite D d (!x.2)),b.source _⟩

private theorem pole {u : PoleSpec (Dart E)} {x : Dart E}
    (onGraph : u.OnGraph H) (h : u.outside = [x]) : PoleAt H x u := by
  obtain ⟨v,hv,m⟩ := onGraph
  rw [h] at m
  exact ⟨h,v,hv,m.symm.trans List.perm_append_comm⟩

theorem trialAt_spec (c : Cuts D H) (x : Dart E) :
    ((trialAt D b x).root c.ports).At H := by
  obtain ⟨e,a⟩ := x
  let d := b.anchor (D.q e)
  have leaf : D.q e = d.src := (b.source _).symm
  obtain ⟨u,v⟩ := c.opposite_spec d (!a)
  rw [Bool.not_not] at v
  constructor
  · apply pole (c.named _ _)
    change subset H D d.src d.dst (D.endAt d.flip (opposite D d (!a))) = [(e,!a)]
    rw [u]
    exact c.real (!a) leaf
  · apply pole (c.named _ _)
    change subset H D d.src d.dst (D.endAt d.flip (!(opposite D d (!a)))) = [(e,a)]
    rw [v]
    exact c.real a leaf

def roots (D : Data N E V) (b : NodeIndex D.tree n) (es : List E) :=
  (darts es).map (trialAt D b)

theorem roots_spec (c : Cuts D H) :
    (roots D b H.edges).map Trial.dart = darts H.edges ∧
    ∀ t ∈ roots D b H.edges, (t.root c.ports).At H := by
  constructor
  · simp [roots,List.map_map,Function.comp_def,trialAt]
  · intro t ht
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ht
    exact trialAt_spec b c x

end ConvexOrthogonal.SPQR.Cuts
