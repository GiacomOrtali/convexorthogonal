import ConvexOrthogonal.GeneralBiconnected.WordOffsets

/-! §5.4. The actual candidate values. The test on the sum includes
the fees of the lenses and the fetched entries of all frozen children.
A minimum feasible flow pays at most one bend per paid position. -/
namespace ConvexOrthogonal
namespace Oracle
open Table Common
variable {E D K : Type} {u v : PoleSpec (Dart E)} {q : State u v}
  {A : Layout D K E} {s : Requests A.child} {n : K → Nat} {b : Nat}

theorem Layout.charge_le (xs : List (D × D)) (r : D → Option Letter) :
    charge xs r ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons z zs ih =>
    unfold charge at *
    rw [List.map_cons,List.sum_cons,List.length_cons]
    split <;> omega

theorem Layout.candidate_le (idx : A.Indexed q)
    (val : flowMin (A.network q s n) = some b) :
    b ≤ A.offset n + A.paid.length := by
  obtain ⟨⟨f,feas,_⟩,best⟩ := Table.minimum_some.mp val
  have indexed := idx.network s n
  obtain ⟨hf,eq⟩ := Choice.complete indexed (Choice.sound indexed feas).1
  rw [Layout.bends_eq] at eq
  exact Nat.le_trans (best _ ⟨_,hf,eq⟩) (Nat.add_le_add (Nat.le_refl _) (charge_le ..))

def Arrangement.trialNetwork (X : Arrangement q) (s : Requests X.layout.child) :=
  X.layout.network q s (fun k => (X.messages k (s k)).getD 0)

def Arrangement.Bounded (X : Arrangement q) (m : Nat) : Prop :=
  ∀ s, Fits X.layout.child s →
    (X.trialNetwork s).offset + X.layout.paid.length ≤ m ∧
    ∀ b, flowMin (X.trialNetwork s) = some b → b ≤ m

end Oracle

namespace SPQR.Mixed
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {a : Placement L d q}
    {F : Wire D → Region E} {P : Region E} {M : Catalog L d q} {H : Plane E}
    [DecidableEq E] [DecidableEq J] {sub : Inputs L d}

theorem Placement.ExpandsTo.bounded (ex : a.ExpandsTo J P) (link : a.Linked F)
    (ok : CorrectIn F sub) (inp : H.Input) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    {ns : List Nat} (fees : a.collect sub = some ns) :
    (a.make sub ns).Bounded (14 * H.vertices.length) := by
  rw [a.read_prices F link ok] at fees
  obtain ⟨_,_,_,idx,_⟩ := ex _ fees
  have correct : Correct (a.make sub ns).layout.child (a.make sub ns).messages := by
    intro k
    change Table.Closed (Item.table (a.layout.child k).family) ((a.frozen k).fetch sub)
    rw [link.1 k]
    exact (a.frozen k).correct F ok
  intro s fit
  have price := idx.price_bound (link.geometric _) s inp
  have bd : ((a.make sub ns).trialNetwork s).offset + (a.make sub ns).layout.paid.length ≤
      14 * H.vertices.length := by
    change (a.make sub ns).layout.offset (fun k =>
      ((a.make sub ns).messages k (s k)).getD 0) + _ ≤ _
    have eq := correct.fee fit
    simp_rw [eq]
    exact Nat.le_trans price (by have := inp.part.max_edges deg; omega)
  exact ⟨bd,fun _ val => Nat.le_trans (Layout.candidate_le (a.index ns) val) bd⟩

theorem Catalog.Enumerates.bounded (h : M.Enumerates J F P) (ok : CorrectIn F sub)
    (inp : H.Input) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    ∀ j ∈ (M.book sub).choices, ((M.book sub).atChoice j).Bounded (14 * H.vertices.length) := by
  rintro ⟨j,ns⟩ mem
  change (j,ns) ∈ (M.choices.filterMap fun i =>
    ((M.atIndex i).collect sub).map (fun fees => (i,fees))) at mem
  obtain ⟨i,hi,eq⟩ := List.mem_filterMap.mp mem
  obtain ⟨fees,e,k⟩ := Option.map_eq_some_iff.mp eq
  cases k
  exact (h.expand j hi).bounded (h.link j hi) ok inp deg e

end SPQR.Mixed
end ConvexOrthogonal
