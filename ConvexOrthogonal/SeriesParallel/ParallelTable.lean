import ConvexOrthogonal.SeriesParallel.EnumeratedTables
import ConvexOrthogonal.SeriesParallel.ParallelAcceptance
import ConvexOrthogonal.SeriesParallel.TripleAcceptance

/-! §4.3 co:parallel. The P2 table checks the nine possible pairs of
intervening sectors. The P3 table scans triples of states directly.
Each result applies to a fixed order of the operands. -/
namespace ConvexOrthogonal
open Plane.Removal Table

namespace PortRecord
variable {D : Type} [DecidableEq D] {u v w : PoleSpec D}

instance (a : PortRecord u) (b : PortRecord v) (c : PortRecord w) (t : Option Letter) :
    Decidable (a.Parallel b c t) :=
  decidable_of_iff (c.block = a.block ++ b.block ∧ a.rest = b.block ++ c.rest ∧
    b.rest = c.rest ++ a.block ∧ a.sectors = c.sectors ∧
    c.sectors = (a.insideSectors ++ [ticks t]) ++ (b.insideSectors ++ c.outsideSectors) ∧
    b.sectors = (b.insideSectors ++ c.outsideSectors) ++ (a.insideSectors ++ [ticks t]))
    ⟨fun ⟨h,i,j,k,l,m⟩ => ⟨h,i,j,k,l,m⟩,fun h =>
      ⟨h.blocks,h.first,h.second,h.origin,h.cut,h.shift⟩⟩

end PortRecord

namespace Parallel
open Join
variable {D : Type} [DecidableEq D] {ua va ub vb u v : PoleSpec D}

def testPair (s : State u v) (x : State ua va) (y : State ub vb) : Bool :=
  turns.any fun tu => turns.any fun tv => decide
    (y.portU.Parallel x.portU s.portU tu ∧ x.portV.Parallel y.portV s.portV tv ∧
     x.kind.left = s.kind.left ∧ x.kind.right = .I ∧ y.kind.left = .I ∧ y.kind.right = s.kind.right ∧
     x.L = s.L ∧ y.R = s.R ∧ acceptFace .I (readFace .I x.R tv y.L tu) = true)

theorem testPair_iff (s : State u v) (x : State ua va) (y : State ub vb) :
    testPair s x y = true ↔ Accepted x y s := by
  simp only [testPair,List.any_eq_true,mem_turns,true_and,decide_eq_true_eq,Accepted]

def compute (A : State ua va → Cost) (B : State ub vb → Cost) (s : State u v) :=
  Table.join (Enumeration.all ua va) (Enumeration.all ub vb) (testPair s) A B

theorem compute_exact {E : Type} [DecidableEq E] {ua va ub vb u v : PoleSpec (Dart E)}
    (P Q : Item E → Prop) (s : State u v) :
    compute (ua := ua) (va := va) (ub := ub) (vb := vb) (Item.table P) (Item.table Q) s =
      exactCost (product (Item.realizes P) (Item.realizes Q)
        (Accepted (au := ua) (av := va) (bu := ub) (bv := vb))) (add Item.cost Item.cost) s :=
  join_exact _ _ _ _ Enumeration.mem_all Enumeration.mem_all (testPair_iff s)

end Parallel

namespace Table
variable {A B X Y : Type}

def linked (R : A → X → Prop) (T : B → Y → Prop) (p : A × B) (k : X × Y) :=
  R p.1 k.1 ∧ T p.2 k.2

def paired (C : X → Cost) (D : Y → Cost) (k : X × Y) := sumCost (C k.1) (D k.2)

theorem paired_exact (R : A → X → Prop) (T : B → Y → Prop) (c : A → Nat) (d : B → Nat) :
    paired (exactCost R c) (exactCost T d) = exactCost (linked R T) (add c d) := by
  funext k
  apply Table.ext
  intro b
  rw [paired,sumCost_below,exact_below]
  constructor
  · rintro ⟨i,j,hi,hj,le⟩
    obtain ⟨x,hx,lx⟩ := exact_below.mp hi
    obtain ⟨y,hy,ly⟩ := exact_below.mp hj
    exact ⟨(x,y),⟨hx,hy⟩,Nat.le_trans (Nat.add_le_add lx ly) le⟩
  · rintro ⟨⟨x,y⟩,⟨hx,hy⟩,le⟩
    exact ⟨_,_,exact_below.mpr ⟨x,hx,Nat.le_refl _⟩,exact_below.mpr ⟨y,hy,Nat.le_refl _⟩,le⟩

end Table

namespace Triple
variable {D : Type} [DecidableEq D] {ux vx uy vy uz vz u v : PoleSpec D}

def compute (A : State ux vx → Cost) (B : State uy vy → Cost) (C : State uz vz → Cost)
    (s : State u v) :=
  Table.join ((Enumeration.all ux vx).flatMap fun x => (Enumeration.all uy vy).map (x,·)) (Enumeration.all uz vz)
    (fun p z => test s p.1 p.2 z) (Table.paired A B) C

theorem compute_exact {E : Type} [DecidableEq E] {ux vx uy vy uz vz u v : PoleSpec (Dart E)}
    (P Q R : Item E → Prop) (s : State u v) :
    compute (ux := ux) (vx := vx) (uy := uy) (vy := vy) (uz := uz) (vz := vz)
      (Item.table P) (Item.table Q) (Item.table R) s =
    exactCost (product (linked (Item.realizes P) (Item.realizes Q)) (Item.realizes R)
      (fun p z => Accepted (ux := ux) (vx := vx) (uy := uy) (vy := vy) (uz := uz) (vz := vz)
        p.1 p.2 z)) (add (add Item.cost Item.cost) Item.cost) s := by
  unfold compute Item.table
  rw [paired_exact]
  exact join_exact _ _ _ _ (fun x => List.mem_flatMap.mpr ⟨x.1, Enumeration.mem_all _,
      List.mem_map.mpr ⟨x.2,Enumeration.mem_all _,rfl⟩⟩)
    Enumeration.mem_all (fun x z => test_iff s x.1 x.2 z)

end Triple
end ConvexOrthogonal
