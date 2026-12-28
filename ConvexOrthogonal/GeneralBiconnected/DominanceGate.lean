import ConvexOrthogonal.GeneralBiconnected.DominanceOrders
import ConvexOrthogonal.GeneralBiconnected.MixedLocal

/-! §5.6. A local reconstruction algorithm at a basic gate may
recurse into rigid children. Only the incoming finite entries that
occur in one winning alternative have to be reconstructed. -/
namespace ConvexOrthogonal.SPQR.Gate
open Recover Table
variable {N E V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} [DecidableEq E]

def retrieve (g : Gate D L d u v)
    (ih : ∀ i : Wire D, d.Child i.1 → DataFor L F i)
    (sub : (j : Wire D) → d.Child j.1 → Entry L j)
    (back : ∀ i h, Dominance.Read (F i) (Rows.read (sub i h))) :
    Dominance.Read (g.region F) (Rows.read (g.step true sub)) := by
  cases g with
  | edge a _ hu hv =>
    exact Dominance.finish _ (Dominance.edge a hu hv)
  | series k p sep | both k p sep =>
    have two : Two (F p.x) (F p.y) := by
      obtain ⟨_,ha,ta⟩ := (ih p.x p.cx).edges
      obtain ⟨_,hb,tb⟩ := (ih p.y p.cy).edges
      exact ⟨_,_,ta,tb,(Owns.of_pair p (by rw [k]; decide) ha hb).1⟩
    first
    | exact Dominance.finish _ (Dominance.series two (ih _ p.cx).separate (ih _ p.cy).separate
        _ _ (back _ p.cx) (back _ p.cy))
    | exact Dominance.finish _ (Dominance.both two (ih _ p.cx).separate (ih _ p.cy).separate
        _ _ (back _ p.cx) (back _ p.cy))
  | six k p sep =>
    have three : Three (F p.x) (F p.y) (F p.z) := by
      obtain ⟨_,ha,ta⟩ := (ih p.x p.cx).edges
      obtain ⟨_,hb,tb⟩ := (ih p.y p.cy).edges
      obtain ⟨_,hc,tc⟩ := (ih p.z p.cz).edges
      exact ⟨_,_,_,ta,tb,tc,(Owns.of_triple p (by rw [k]; decide) ha hb hc).1⟩
    exact Dominance.finish _ (Dominance.six three (ih _ p.cx).separate (ih _ p.cy).separate
      (ih _ p.cz).separate _ _ _ (back _ p.cx) (back _ p.cy) (back _ p.cz))

end ConvexOrthogonal.SPQR.Gate
