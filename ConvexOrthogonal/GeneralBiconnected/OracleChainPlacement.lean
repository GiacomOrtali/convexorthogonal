import ConvexOrthogonal.GeneralBiconnected.OracleChainWrite

/-! §5.3, le:compatible-R-oracle. Match the cost of all paid slots of
a fixed layout with the sum of costs after restoring its chain children,
including placements with unused free slots. The paid-list permutation
specifies which slots are virtual, independently of any flow. -/

namespace ConvexOrthogonal.Oracle.ChainCells
open Chain Chain.Assignment LensCells
variable {D K E : Type} {A : Layout D K E} {c : ChainCells D}
  {u v : PoleSpec (Dart E)} {q : State u v} {r : D → Option Letter} {W : Words K}

def restored (c : ChainCells D) (n : Nat) (r : D → Option Letter) :=
  Gadget.restore n (c.left.map r)

theorem Balanced.restored (h : c.Balanced r) (n : Nat) :
    (c.restored n r).vertices = n ∧ (c.restored n r).Valid ∧
    (c.restored n r).left = read r c.left ∧ (c.restored n r).right = read r c.right ∧
    (c.restored n r).cost = Layout.charge (c.paid n) r := by
  obtain ⟨len,valid,l,cost⟩ := Gadget.restore_spec n (c.left.map r)
  rw [ChainCells.restored,read_entries,read_entries,h.opposite,h.charge]
  exact ⟨len,valid,l,by rw [Assignment.right_eq valid,l,Gadget.opposite_word],cost⟩

abbrev Plan (D : Type) := List (ChainCells D × Nat)

def Covers (cs : Plan D) (A : Layout D K E) : Prop :=
  (∀ p ∈ cs, p.1.Located A) ∧ A.paid.Perm (cs.flatMap fun p => p.1.paid p.2)

variable {cs : Plan D}

theorem Covers.cost (h : Covers cs A) (ok : A.Checks q r W) :
    Layout.charge A.paid r = (cs.map (fun p => (p.1.restored p.2 r).cost)).sum := by
  obtain ⟨loc,perm⟩ := h
  have eq : Layout.charge A.paid r =
      Layout.charge (cs.flatMap fun p => p.1.paid p.2) r := (perm.map _).sum_eq
  rw [eq]
  clear eq perm
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    have cost := ((loc p List.mem_cons_self).balanced ok).restored p.2
    specialize ih fun _ hp => loc _ (List.mem_cons_of_mem _ hp)
    rw [List.map_cons,List.sum_cons,cost.2.2.2.2,← ih]
    simp [Layout.charge]

theorem Covers.realized (h : Covers cs A) {z : K → Item E} (ok : A.Checks q r (actual z)) :
    A.realizedCost r z = A.offset (fun k => Item.cost (z k)) +
      (cs.map fun p => (p.1.restored p.2 r).cost).sum := by
  rw [Layout.realizedCost,h.cost ok]

theorem Covers.from_flow (h : Covers cs A) (idx : A.Indexed q)
    {s : Requests A.child} {fees : K → Nat} {f : D → Angular}
    (flow : (A.network q s fees).Feasible f) :
    let a := (A.network q s fees).decode f
    (A.offset fees + (cs.map fun p => (p.1.restored p.2 a).cost).sum : Nat) ≤
      (A.network q s fees).cost f := by
  obtain ⟨valid,le⟩ := Common.Choice.sound (idx.network s fees) flow
  rw [Layout.bends_eq,h.cost (Layout.network_valid.mp valid)] at le
  exact le

end ConvexOrthogonal.Oracle.ChainCells
