import ConvexOrthogonal.GeneralBiconnected.StoredComponent
import ConvexOrthogonal.GeneralBiconnected.RigidTransfer

/-! §5.6. Restore the actual skeleton graph and both sets of
pole blocks without choosing any witness from an existential. -/
namespace ConvexOrthogonal.Oracle
open Recover
variable {J D K E : Type} {A : Layout D K E} {r : D → Option Letter}
  {z : K → Item E} {s : Requests A.child} {u v : PoleSpec (Dart E)} {q : State u v}
  {P : Region E} {m : Component D K E} {B : Bundle J D K E}

namespace Component.Output
variable (o : m.Output A P r z) [DecidableEq E]

def branch : Parallel.Branch o.item.1 :=
  let t := o.has
  (child o.item.2 o.state.portU o.state.portV t.2.2.2.1 t.2.2.2.2
    ((o.installed.regular.sides t.2.2.2.1 t.2.2.2.2).left_end _ List.mem_cons_self)).branch

def original : Parallel.Branch o.G :=
  let t := o.same.state o.has
  (child (o.same.copy o.item.2) o.state.portU o.state.portV t.2.2.2.1 t.2.2.2.2
    (((o.same.regular o.installed.regular).sides t.2.2.2.1 t.2.2.2.2).left_end _
      List.mem_cons_self)).branch

theorem uses : m.Uses A o.item o.branch := by
  obtain ⟨b,h⟩ := o.installed.branch
  have eq := (SameCut.refl o.item.2.partition).branches (c:=o.branch) (d:=b)
    h.left.symm h.right.symm
  have darts (t) : (pole o.branch t).darts = (pole b t).darts := by
    cases t
    · exact eq.2.1
    · exact eq.1
  refine ⟨rfl,rfl,?_,fun k e t => (darts t).trans (h.blocks k e t)⟩
  intro t
  have he : (pole o.branch t).tail = (pole b t).tail := congrArg List.tail (darts t)
  rw [he]; exact h.tail t
end Component.Output

namespace Bundle
variable {F : J → Region E}
abbrev Outputs (B : Bundle J D K E) (A : Layout D K E) (F : J → Region E)
    (r : D → Option Letter) (z : K → Item E) :=
  ∀ j, (B.model j).Output A (F j) r z

variable (out : B.Outputs A F r z) (idx : B.Indexed A q)
def seam : Seam J E where
  keys := B.keys
  item j := (out j).item
  owner := B.owner
  join x := r (B.before x)
  home j := idx.home j _ (out j).installed.member

theorem real : B.Real (seam out idx) A r z :=
  ⟨rfl,rfl,fun _ => rfl,fun j => (out j).installed,fun j => (out j).restored⟩

theorem cost :
    ((seam out idx).keys.map (fun j => Item.cost ((seam out idx).item j))).sum =
      A.realizedCost r z := by
  have eq : (fun j => Item.cost ((seam out idx).item j)) = fun j => (B.model j).price r z :=
    funext fun j => (out j).cost
  rw [eq]
  exact idx.cost r z

variable [DecidableEq E] (W : Wiring B A)

def skeleton : (seam out idx).Skeleton where
  branch j := (out j).branch
  left _ := rfl
  right _ := rfl
  paths := W.paths
  vertices := W.vertices
  inner := W.inner
  nodup := idx.unique
  atVertices := W.atVertices
  onWalks := W.onWalks
  euler := W.euler

theorem expands : W.Expands (skeleton out idx W) :=
  ⟨rfl,rfl,rfl,fun j => (out j).uses⟩

end Bundle
end ConvexOrthogonal.Oracle
