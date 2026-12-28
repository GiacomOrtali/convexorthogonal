import ConvexOrthogonal.GeneralBiconnected.OracleChainPlacement
import ConvexOrthogonal.SeriesParallel.ChainPlaneTopology

/-! §§4.2, 5.2–5.3. Real chains in the oracle. The endpoints and
orientations are actual darts. The same results apply to the single-edge
child, with length one and no free internal turn. -/

namespace ConvexOrthogonal.Oracle.ChainCells
open Chain LensCells PartialShape
variable {D K E : Type} {A : Layout D K E} {c : ChainCells D}
  {u v : PoleSpec (Dart E)} {q : State u v} {r : D → Option Letter} {W : Words K}
  {uK vK : PoleSpec (Dart E)} {path : Path E} {G : Plane E}

theorem Located.to_shape (h : c.Located A) (ok : A.Checks q r W) (idx : A.Indexed q)
    (lists : path.Lists G) (ports : path.Ports uK vK)
    (a : PortRecord uK) (b : PortRecord vK) (k : PairType)
    (hl : OnRow A q c.left k.left) (hr : OnRow A q c.right k.right) :
    ∃ (p : PartialShape G) (s : State uK vK), p.HasState s ∧ s.ThreeCapState ∧
      s.portU = a ∧ s.portV = b ∧ s.kind = k ∧ p.left = path.left ∧ p.right = path.right ∧
      Parallel.RegularSides p s.portU s.portV ∧ p.L = read r c.left ∧ p.R = read r c.right ∧
      G.cost p.shape = Layout.charge (c.paid path.left.rest.length) r := by
  obtain ⟨x,s,hx,cap,eu,ev,ek,el,er,ec⟩ :=
    h.restore ok idx (by simp [ports.1]) (by simp [ports.2]) a b k hl hr path.left.rest.length
  obtain ⟨p,pl,pr,hs,_,l,r,cost⟩ := lists.realize ports hx
  have reg : G.RegularBoundary p.left p.right := by rw [pl,pr]; exact lists.regular
  exact ⟨p,s,hs,cap,eu,ev,ek,pl,pr,reg.sides hs.2.2.2.1 hs.2.2.2.2,
    l.trans el,r.trans er,cost.trans ec⟩

theorem Occurs.from_shape (h : c.Occurs A q) (idx : A.Indexed q)
    (lists : path.Lists G) (ports : path.Ports uK vK)
    {p : PartialShape G} {s : State uK vK} (pl : p.left = path.left)
    (pr : p.right = path.right) (hs : p.HasState s) (cap : s.ThreeCapState)
    (r : D → Option Letter) :
    ∃ f, c.Balanced f ∧ Bounded 3 s.kind.left (read f c.left) ∧
      Bounded 3 s.kind.right (read f c.right) ∧ SameInContext p.L (read f c.left) ∧
      SameInContext p.R (read f c.right) ∧
      Layout.charge (c.paid path.left.rest.length) f ≤ G.cost p.shape ∧
      ∀ d ∉ c.left ++ c.right, f d = r d := by
  obtain ⟨ha,l,t,cost⟩ := lists.expose ports pl pr hs
  rw [← l,← t,← cost]
  exact h.compress idx ((three_iff_four cap _).mpr ha) r

theorem dominance (ports : path.Ports uK vK) {s : State uK vK}
    (cap : s.ThreeCapState) (n : Nat) :
    Table.Below (State.dominanceTable (Item.table (Region.items path.region)) s) n ↔
      ∃ (z : State uK vK) (g : Entries), z.DominatesState s ∧ g.length = 6 ∧
        Accepts 3 z (strip g) ∧ Gadget.charge path.left.rest.length g ≤ n := by
  rw [Path.table ports]
  exact dominance_gadget (by simp [ports.1]) (by simp [ports.2]) cap _ _

end ConvexOrthogonal.Oracle.ChainCells
