import ConvexOrthogonal.GeneralBiconnected.OracleRegion

/-! §5.3, le:compatible-R-oracle, assembly on Plane. The two
boundary starts of each child are the only places where a new sector
is written. The owner map names the child of each real edge. -/
namespace ConvexOrthogonal.Oracle
variable {K E : Type}

structure Seam (K E : Type) where
  keys : List K
  item : K → Item E
  owner : E → K
  join : K × Bank → Option Letter
  home : ∀ k, ∀ e ∈ (item k).1.edges, owner e = k

namespace Seam
variable (S : Seam K E)

def route (x : K × Bank) : Side E :=
  match x.2 with
  | .left => (S.item x.1).2.left
  | .right => (S.item x.1).2.right

def piece (x : K × Bank) : Word := (S.join x).toList ++ side (S.item x.1) x.2

def cycleWord (l : List (K × Bank)) : Word := l.flatMap S.piece
def openWord (x : K × Bank) (xs : List (K × Bank)) : Word :=
  side (S.item x.1) x.2 ++ S.cycleWord xs

def walk (l : List (K × Bank)) := l.flatMap (fun x => (S.route x).darts)

def path (x : K × Bank) (xs : List (K × Bank)) : Side E :=
  ⟨(S.route x).start,(S.route x).rest ++ S.walk xs⟩

@[simp] theorem path_darts (x : K × Bank) (xs : List (K × Bank)) :
    (S.path x xs).darts = S.walk (x :: xs) := rfl

theorem route_darts (x : K × Bank) :
    (S.route x).darts ⊆ (S.item x.1).1.outer := by
  rw [(S.item x.1).2.cut]
  cases x with
  | mk k b =>
    cases b
    · exact List.subset_append_right _ _
    · exact List.subset_append_left _ _

theorem route_word (x : K × Bank) :
    (S.route x).word (S.item x.1).2.shape = side (S.item x.1) x.2 := by
  rcases x with ⟨k,_|_⟩ <;> rfl

variable [DecidableEq E]

def shape : Shape E where
  sector d :=
    let k := S.owner d.1
    let p := (S.item k).2
    if d = p.left.start then S.join (k,.left)
    else if d = p.right.start then S.join (k,.right)
    else p.shape.sector d
  bends e := (S.item (S.owner e)).2.shape.bends e

end Seam
end ConvexOrthogonal.Oracle
