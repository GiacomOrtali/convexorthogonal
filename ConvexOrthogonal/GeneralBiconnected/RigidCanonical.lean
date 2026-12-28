import ConvexOrthogonal.GeneralBiconnected.RigidSymbolic

/-! §5.3. Identify the actual slot names in the unpriced offers
constructed from flags, for either set of names. The symbolic
instantiation gives a complete semantic family of rigid kits. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Mixed Oracle Rotations
variable {N E V J S : Type} {D : Data N E V} {H : Plane E}
  {B : N → Type} {ns : List N} {all : ∀ i, i ∈ ns}
  [DecidableEq E] [DecidableEq J] {G : Plane (Direction D.tree)} {x : TokenAt D}
  {r : G.Removal x} (c : Cuts D H) {Y : Rotations B D c.ports}
  (z : RStar D r) (g : Labelled D G) (degree : ∀ l ∈ H.vertices, l.length ≤ 4)
  {marks : Direction D.tree → E → Bool}
  (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
  (m : Mirrors D x.1 J)
  (ih : ∀ i, Situated H c.ports (Y.regions ns all) (Y.frames ns all) i)
  (orders : ∀ i : Wire D, x.1.Child i.1 → flagAt H c.ports marks i = true →
    External.PertinentOrders (specimen (ih i)) Y ns all i)

private theorem onFalse {α : Type} {x : Bool} (a : x = false → α)
    (b : x = true → α) (h : x = false) :
    Bool.rec (motive := fun t => x = t → α) a b x rfl = a h := by subst x; rfl

private theorem onTrue {α : Type} {x : Bool} (a : x = false → α)
    (b : x = true → α) (h : x = true) :
    Bool.rec (motive := fun t => x = t → α) a b x rfl = b h := by subst x; rfl

private theorem unpack {α : Type} {x y : Bool} (f : x = y → α) (h : y = x) :
    Eq.rec (motive := fun z _ => x = z → α) f h rfl = f h.symm := by cases h; rfl

theorem offers_cells (before : J × Bank → S) (slots : J → ChainCells S) (id : J → Fin 10 → S)
    (t : PairType) (b : Bool) (j : J) :
    let M := c.offers z g degree edges m ih orders before slots id t b
    let flag := flagAt H c.ports marks ((m.chosen b).wire j)
    match M.offer j with
    | .chain a .. => flag = false ∧ a.cells = slots j
    | .lens a .. => flag = true ∧ a.cells = LensCells.fromPorts (id j) a.u a.v := by
  dsimp only [offers,prepare]
  rcases Bool.eq_false_or_eq_true (flagAt H c.ports marks ((m.chosen b).wire j)) with h | h
  · rw [onTrue _ _ h,unpack]
    exact ⟨h,rfl⟩
  rw [onFalse _ _ h,unpack]
  let spec := c.chain_data degree edges (ih _) h (slots j) ((m.chosen b).role t j)
  exact ⟨h,spec.choose_spec.2.2.1⟩

theorem named_offers (t : PairType) (b : Bool) :
    (c.offers z g degree edges m ih orders Position.join Position.chain Position.lens t b).Named := by
  refine ⟨rfl,?_⟩
  intro j
  have h := c.offers_cells z g degree edges m ih orders
    Position.join Position.chain Position.lens t b j
  dsimp only at h
  generalize (c.offers z g degree edges m ih orders
    Position.join Position.chain Position.lens t b).offer j = a at h ⊢
  cases a <;> exact h.2

end ConvexOrthogonal.SPQR.Cuts
