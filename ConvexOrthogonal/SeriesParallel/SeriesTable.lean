import ConvexOrthogonal.SeriesParallel.Minimum
import ConvexOrthogonal.SeriesParallel.SeriesAcceptance

/-! §4.2 co:series. Executable compatibility and path tests on pairs of
states. The exact values are taken over arbitrary families of partial
shapes, including all embeddings of either child. -/
namespace ConvexOrthogonal

namespace PortRecord
variable {D : Type} {u : PoleSpec D}

def data (a : PortRecord u) := (a.block,a.rest,a.sectors)

theorem data_inj : Function.Injective (data (u := u)) := by
  rintro ⟨_,_,_,_,_,_,_,_⟩ ⟨_,_,_,_,_,_,_,_⟩ h
  simp only [data,Prod.mk.injEq] at h
  obtain ⟨rfl,rfl,rfl⟩ := h
  rfl

instance [DecidableEq D] : DecidableEq (PortRecord u) :=
  fun a b => decidable_of_iff (a.data = b.data) ⟨fun h => data_inj h,congrArg data⟩

end PortRecord

/-- An item is a shape together with its own rotation system. -/
abbrev Item (E : Type) := (G : Plane E) × PartialShape G

namespace Item
variable {E : Type} {u v : PoleSpec (Dart E)}

def cost (z : Item E) := z.1.cost z.2.shape

def realizes (P : Item E → Prop) (z : Item E) (x : State u v) :=
  P z ∧ z.2.HasState x

noncomputable def table (P : Item E → Prop) : State u v → Table.Cost :=
  Table.exactCost (realizes P) cost

end Item

namespace Series
open Plane.Removal Join
variable {D : Type} [DecidableEq D] {u w w' v : PoleSpec D}

def check (x : State u w) (y : State w' v) (s : State u v) (l r : Turn) : Bool :=
  let L := readPath x.kind.left y.L l x.L
  let R := readPath x.kind.right x.R r y.R
  decide (x.portV.rest = y.portU.block ∧ y.portU.rest = x.portV.block ∧
    x.portV.sectors = (x.portV.insideSectors ++ [PortRecord.ticks r]) ++
      (y.portU.insideSectors ++ [PortRecord.ticks l]) ∧
    y.portU.sectors = (y.portU.insideSectors ++ [PortRecord.ticks l]) ++
      (x.portV.insideSectors ++ [PortRecord.ticks r]) ∧
    x.kind = y.kind ∧ x.kind = s.kind ∧ x.portU = s.portU ∧ y.portV = s.portV ∧
    acceptPath x.kind.left L = true ∧ acceptPath x.kind.right R = true ∧
    L.info = s.L ∧ R.info = s.R)

def testPair (s : State u v) (x : State u w) (y : State w' v) : Bool :=
  turns.any fun l => turns.any fun r => check x y s l r

theorem testPair_iff (s : State u v) (x : State u w) (y : State w' v) :
    testPair s x y = true ↔ Accepted x y s := by
  simp only [testPair,List.any_eq_true,mem_turns,true_and,check,decide_eq_true_eq,
    Accepted,PortRecord.Junction,and_assoc]

def compute (xs : List (State u w)) (ys : List (State w' v))
    (A : State u w → Table.Cost) (B : State w' v → Table.Cost) (s : State u v) :=
  Table.join xs ys (testPair s) A B

section
variable {E : Type} [DecidableEq E] {u w w' v : PoleSpec (Dart E)}
  {xs : List (State u w)} {ys : List (State w' v)} {s : State u v}
  {P Q : Item E → Prop}

theorem compute_exact (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys) :
    compute xs ys (Item.table P) (Item.table Q) s =
      Table.exactCost (Table.product (Item.realizes P) (Item.realizes Q)
        (Accepted (w := w) (w' := w'))) (Table.add Item.cost Item.cost) s :=
  Table.join_exact _ _ _ _ hx hy (testPair_iff s)

theorem absent (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys) :
    compute xs ys (Item.table P) (Item.table Q) s = none ↔
      ¬∃ p q x y, Item.realizes P p x ∧ Item.realizes Q q y ∧
        Accepted (w := w) (w' := w') x y s := by
  rw [compute_exact hx hy,Table.exactCost,Table.minimum_none]
  refine not_congr ⟨?_,?_⟩
  · rintro ⟨_,⟨p,q⟩,⟨x,y,hp,hq,ok⟩,_⟩
    exact ⟨p,q,x,y,hp,hq,ok⟩
  · rintro ⟨p,q,x,y,hp,hq,ok⟩
    exact ⟨_,(p,q),⟨x,y,hp,hq,ok⟩,rfl⟩

/-- A finite value constructs the parent, including its endpoint
records, at that cost. It is optimal among all accepted joins. -/
theorem co_series (hx : ∀ x, x ∈ xs) (hy : ∀ y, y ∈ ys)
    (edges : ∀ p q, P p → Q q → (p.1.edges ++ q.1.edges).Nodup)
    (du : ∀ p, P p → p.2.right.start ∉ w.inside)
    (dv : ∀ q, Q q → q.2.left.start ∉ w'.inside)
    {n : Nat} (val : compute xs ys (Item.table P) (Item.table Q) s = some n) :
    (∃ p q x y, Item.realizes P p x ∧ Item.realizes Q q y ∧
      Accepted (w := w) (w' := w') x y s ∧
      ∃ l r, ∃ j : Gluing p.2 q.2 x.portV y.portU l r, ∃ z : PartialShape j.graph,
        z.HasState s ∧ j.graph.cost z.shape = n ∧ n = Item.cost p + Item.cost q ∧
        (p.1.FollowsRotation → q.1.FollowsRotation → j.graph.FollowsRotation)) ∧
    ∀ p q x y, Item.realizes P p x → Item.realizes Q q y →
      Accepted (w := w) (w' := w') x y s → n ≤ Item.cost p + Item.cost q := by
  obtain ⟨p,q,x,y,hp,hq,ok,eq,lb⟩ :=
    Table.join_witness (R := Item.realizes P) (T := Item.realizes Q)
      (c := Item.cost) (d := Item.cost) hx hy (testPair_iff s) val
  have lu := fun h => du p hp.1 (x.portV.block_perm.mem_iff.mp h)
  have lv := fun h => dv q hq.1 (y.portU.block_perm.mem_iff.mp h)
  obtain ⟨l,r,j,z,hs,cost,_,_,_,_,rot⟩ :=
    forward hp.2 hq.2 ok (edges _ _ hp.1 hq.1) lu lv
  exact ⟨⟨p,q,x,y,hp,hq,ok,l,r,j,z,hs,cost.trans eq,eq.symm,rot⟩,lb⟩

end
end Series
end ConvexOrthogonal
