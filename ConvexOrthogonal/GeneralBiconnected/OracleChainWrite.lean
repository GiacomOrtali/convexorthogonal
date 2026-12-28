import ConvexOrthogonal.GeneralBiconnected.OracleChain
import ConvexOrthogonal.GeneralBiconnected.OracleLensPlacement

/-! §5.3, the chain-to-gadget direction. Give the six pairs of named
sectors their angles. The number of charged positions is exactly the
gadget cost. Both words may shorten simultaneously while preserving all
tests on their surrounding contexts. -/

namespace ConvexOrthogonal.Oracle.ChainCells
open Chain Chain.Assignment LensCells PartialShape
variable {D K E : Type} {A : Layout D K E} {c : ChainCells D}
  {u v : PoleSpec (Dart E)} {q : State u v}

/-- Occurrence counts of all twelve sector slots among all rows. -/
def Occurs (c : ChainCells D) (A : Layout D K E) (q : State u v) :=
  ∃ rest, ((A.rows q).flatMap Prod.snd).Perm
    ((c.left ++ c.right).map Sum.inl ++ rest)

theorem Occurs.nodup (o : c.Occurs A q) (idx : A.Indexed q) :
    (c.left ++ c.right).Nodup := by
  obtain ⟨_,h⟩ := o
  exact row_cells idx h

private theorem balanced_of_opposite (r : D → Option Letter)
    (e : c.right.map r = Gadget.opposite (c.left.map r)) : c.Balanced r := by
  simp only [right,left,Gadget.opposite,List.map_reverse,List.map_map] at e
  have he := List.reverse_inj.mp e
  intro p hp
  have eq : r p.2 = (r p.1).map Letter.flip := List.map_inj_left.mp he _ hp
  simpa [SectorSum] using (sector_iff _ _).mpr eq

theorem install (c : ChainCells D) (r : D → Option Letter)
    (nd : (c.left ++ c.right).Nodup) {g : Entries} (hg : g.length = 6) (n : Nat) :
    ∃ f, c.Balanced f ∧ read f c.left = strip g ∧ read f c.right = strip (Gadget.opposite g) ∧
      Layout.charge (c.paid n) f = Gadget.charge n g ∧ ∀ x ∉ c.left ++ c.right, f x = r x := by
  obtain ⟨f,eq,rest⟩ := assign r nd (g ++ Gadget.opposite g)
    (by simp [left,right,c.six,Gadget.opposite,hg])
  rw [List.map_append] at eq
  have len : (c.left.map f).length = g.length := by simp [left,c.six,hg]
  have hl := List.append_inj_left eq len
  have hr := List.append_inj_right eq len
  have bal : c.Balanced f := balanced_of_opposite f (by rw [hl,hr])
  exact ⟨f,bal,by rw [read_entries,hl],by rw [read_entries,hr],by rw [bal.charge,hl],rest⟩

/-- No assumption of greedy turn placement in the real chain. -/
theorem Occurs.compress {uK vK : PoleSpec (Dart E)} {s : State uK vK} {n : Nat}
    (o : c.Occurs A q) (idx : A.Indexed q) {x : Assignment} (hx : Realizes 3 n s x)
    (r : D → Option Letter) :
    ∃ f, c.Balanced f ∧ Bounded 3 s.kind.left (read f c.left) ∧
      Bounded 3 s.kind.right (read f c.right) ∧ SameInContext x.left (read f c.left) ∧
      SameInContext x.right (read f c.right) ∧ Layout.charge (c.paid n) f ≤ x.cost ∧
      ∀ d ∉ c.left ++ c.right, f d = r d := by
  obtain ⟨w,⟨hl,hr,el,er⟩,le,cost⟩ := hx.shorten
  obtain ⟨g,hg,l,rw',cg⟩ := Gadget.realize n 6 w le
  obtain ⟨f,bal,lf,rf,fc,rest⟩ := c.install r (o.nodup idx) hg n
  obtain ⟨_,_,_,_,bl,br,sl,sr⟩ := hx
  rw [l] at lf
  rw [rw'] at rf
  refine ⟨f,bal,?_⟩
  rw [lf,rf,fc,cg]
  exact ⟨hl,hr,same_context bl.1 hl.1 (sl.trans el.symm),
    same_context br.1 hr.1 (sr.trans er.symm),cost,rest⟩

end ConvexOrthogonal.Oracle.ChainCells
