import ConvexOrthogonal.GeneralBiconnected.LensSubstitution
import ConvexOrthogonal.SeriesParallel.RegularBoundary
import ConvexOrthogonal.SeriesParallel.EnumeratedTables

/-! §5.3, choosing the lens offset. The incoming table may contain
representations with caps. A query for an actual lens output has no caps,
and neither does any dominating realization. For a non-chain R-child the
dominance relation on the remaining pairs is equality. -/

namespace ConvexOrthogonal.Lens
open Letter
variable {du dv : Nat} {l r : Word} {D : Type} {u v : PoleSpec D}
  {q s : State u v}

/-- All lens requests belong to the three-cap part of the table. -/
theorem Reads.three (h : Reads du dv l r) (e : (q.L,q.R) = (summary l,summary r)) :
    q.ThreeCapState := by
  obtain ⟨hl,hr⟩ := h.admissible q.kind
  obtain ⟨cl,cr⟩ := h.admissible .II
  obtain ⟨el,er⟩ := Prod.mk.inj e
  have zl : caps l = 0 := cl.1
  have zr : caps r = 0 := cr.1
  exact ⟨fun h => ⟨l,h ▸ hl,el.symm,by omega⟩,fun h => ⟨r,h ▸ hr,er.symm,by omega⟩⟩

private theorem cap_zero {t : PathType} {w z : Word} (hw : Admissible t w)
    (hz : Admissible t z) (free : NoPair F z)
    (d : Dominates t (summary w) (summary z)) (e : t = .O) : caps w = 0 := by
  subst t
  exact Nat.eq_zero_of_le_zero ((show caps z = 0 from free) ▸
    Compatibility.caps_mono hw.1 hz.1 d)

theorem Reads.dominated_free {E : Type} {G : Plane E} {u v : PoleSpec (Dart E)}
    {p : PartialShape G} {q s : State u v} (h : Reads du dv l r)
    (e : (q.L,q.R) = (summary l,summary r)) (hp : p.HasState s)
    (d : s.DominatesState q) : CapFree p := by
  obtain ⟨_,_,_,dl,dr⟩ := d
  obtain ⟨el,er⟩ := Prod.mk.inj e
  rw [← hp.1,← hp.2.1,el] at dl
  rw [← hp.1,← hp.2.2.1,er] at dr
  obtain ⟨cl,cr⟩ := h.admissible .II
  obtain ⟨hl,hr⟩ := h.admissible p.kind
  exact ⟨cap_zero p.left_ok hl cl.1 dl,cap_zero p.right_ok hr cr.1 dr⟩

/-- In a fixed row the only possible distinct pairs with the same two
rotations are (TF,TF) and (FT,FT). The critical endpoint test separates
them for both choices of path type. -/
theorem listed_injective {a b : Summary × Summary} {t : PathType}
    (ha : a ∈ listed du dv) (hb : b ∈ listed du dv)
    (h : Dominates t a.1 b.1) : a = b := by
  suffices ∀ x ∈ listed du dv, ∀ y ∈ listed du dv, Dominates t x.1 y.1 → x = y from
    this a ha b hb h
  match du,dv with
  | 0,_ | _,0 | _+3,_ | _,_+3 => simp [listed]
  | 1,1 | 2,1 | 1,2 | 2,2 => unfold Dominates; cases t <;> decide

namespace Embedding
variable {E : Type} {B G : Plane E} {u v : PoleSpec (Dart E)}
  {p : PartialShape G} {q s : State u v}

/-- Shape family for the child table, independent of the requested state.
No cap restriction, choice of path types, or requested summary appears here. -/
def family (B : Plane E) (i : Item E) : Prop :=
  Fixed B i.1 ∧ i.1.FollowsRotation ∧ i.1.DartConnected ∧ NonChain i.1 ∧
  i.1.RegularBoundary i.2.left i.2.right

theorem Witness.family_mem {k : PairType} (w : Witness B p s k) : family B ⟨G,p⟩ :=
  ⟨w.fixed,w.follows,w.conn,w.nonchain,w.regular.boundary w.state.2.2.2.1 w.state.2.2.2.2⟩

variable (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
include hu hv

theorem exact_state (hq : Produces u.inside.length v.inside.length (q.L,q.R))
    (hf : family B ⟨G,p⟩) (hs : p.HasState s) (hd : s.DominatesState q) :
    s = q ∧ Witness B p q q.kind := by
  obtain ⟨l,r,read,labels⟩ := reads_iff.mp hq
  have free := read.dominated_free labels.symm hs hd
  obtain ⟨f,rot,conn,nc,reg⟩ := hf
  have w : Witness B p s q.kind :=
    ⟨f,rot,conn,nc,reg.sides hs.2.2.2.1 hs.2.2.2.2,hs,hs.1.trans hd.2.2.1,free⟩
  have eq := listed_injective ((produces_iff _ _ _).mp
    (Witness.listed_shape hu hv w).produces) ((produces_iff _ _ _).mp hq) hd.2.2.2.1
  have es : s = q := by
    obtain ⟨pu,pv,k,_,_⟩ := hd
    cases s; cases q
    simp only [Prod.mk.injEq] at eq
    obtain ⟨el,er⟩ := eq
    cases pu; cases pv; cases k; cases el; cases er; rfl
  subst s
  exact ⟨rfl,w⟩

theorem table_eq (B : Plane E) (hq : Produces u.inside.length v.inside.length (q.L,q.R)) :
    State.dominanceTable (Item.table (family B)) q = Item.table (family B) q := by
  apply Table.ext
  intro n
  rw [State.dominanceTable,Table.dominance_below]
  constructor
  · rintro ⟨s,hd,hb⟩
    obtain ⟨⟨G,p⟩,⟨hf,hs⟩,_⟩ := Table.exact_below.mp hb
    exact (exact_state hu hv hq hf hs hd).1 ▸ hb
  · exact fun hb => ⟨q,q.dominates_refl,hb⟩

end Embedding
end ConvexOrthogonal.Lens
