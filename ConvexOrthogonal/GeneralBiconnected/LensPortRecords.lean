import ConvexOrthogonal.GeneralBiconnected.LensCost

/-! §5.2, le:lens-gadgets. A full record on the lens uses different
inside darts from those of the original child. Transport the entire
exterior order and every individual sector, retaining the actual
inside block of the child. Thus a minimizing representation is usable
with any exterior subdivisions selected by the surrounding embedding. -/

namespace ConvexOrthogonal.Lens
open PartialShape
variable {D : Type} {u u' : PoleSpec D}

/-- Only the inside dart names change when using a lens. -/
structure Interface (u u' : PoleSpec D) : Prop where
  degree : u.inside.length = u'.inside.length
  outside : u.outside.Perm u'.outside

/-- Sectors are indexed from the first dart of the block. The equality
includes both sectors between the block and the exterior. -/
def Aligned (a : PortRecord u) (b : PortRecord u') : Prop :=
  a.rest = b.rest ∧ a.sectors = b.sectors

namespace Interface
variable (h : Interface u u')

theorem inside (h : Interface u u') (ho : 2 ≤ u.outside.length)
    (a : PortRecord u) (b : PortRecord u') : a.insideSectors = b.insideSectors := by
  have one {q : PoleSpec D} (r : PortRecord q) (out : 2 ≤ q.outside.length) :
      r.insideSectors = List.replicate (q.inside.length - 1) 1 := by
    obtain ⟨hl,hh,hf⟩ := forced_sectors r out
    by_cases h : q.inside.length = 1
    · simp [PortRecord.insideSectors,r.block_perm.length_eq,h]
    have hn := hf (by omega)
    have len : r.sectors.length = 4 := r.sizes.trans hn.1
    have ne : r.sectors ≠ [] := by intro e; simp [e] at len
    obtain ⟨i,l,he⟩ := List.exists_cons_of_ne_nil ne
    have hi := hn.2 i (by simp [he])
    rw [PortRecord.insideSectors,r.block_perm.length_eq,
      show q.inside.length = 2 by omega,he,hi]
    rfl
  rw [one a ho,one b (by rw [← h.outside.length_eq]; exact ho),h.degree]

def complete (h : Interface u u') (a : PortRecord u) (b : PortRecord u') : PortRecord u where
  block := a.block
  rest := b.rest
  sectors := b.sectors
  block_perm := a.block_perm
  rest_perm := b.rest_perm.trans h.outside.symm
  sizes := by
    rw [b.sizes,List.length_append,List.length_append,a.block_perm.length_eq,
      b.block_perm.length_eq,h.degree]
  positive := b.positive
  total := b.total

theorem aligned (h : Interface u u') (a : PortRecord u) (b : PortRecord u') :
    Aligned (h.complete a b) b := ⟨rfl,rfl⟩

theorem symm (h : Interface u u') : Interface u' u := ⟨h.degree.symm,h.outside.symm⟩

theorem exposed (h : Interface u u') (ho : 2 ≤ u.outside.length)
    (a : PortRecord u) (b : PortRecord u') : a.alpha = b.alpha := by
  have ha := a.inside_add_alpha
  rw [h.inside ho a b] at ha
  have := b.inside_add_alpha
  omega

end Interface

section
variable {E : Type} {G B : Plane E} {u v u' v' : PoleSpec (Dart E)} {p : PartialShape G}
  {d : Dart E} {a : PortRecord u} {k : PairType} {s : State u v}

theorem Interface.matches (h : Interface u u') (ho : 2 ≤ u.outside.length)
    (hp : p.MatchesAt d a) (b : PortRecord u') : p.MatchesAt d (h.complete a b) := by
  obtain ⟨block,ord,eq,hi,he⟩ := hp
  have self : Interface u u := ⟨rfl,.refl _⟩
  exact ⟨block,ord,eq,(self.inside ho _ a).trans hi,(self.exposed ho _ a).trans he⟩

namespace Embedding

/-- Preserve the actual shape and the ordered inside darts at both poles.
The new state has the two requested exterior orders and sector lists. -/
theorem Witness.reframe (w : Witness B p s k) (hu : 2 ≤ u.outside.length)
    (hv : 2 ≤ v.outside.length) (iu : Interface u u') (iv : Interface v v')
    (a : PortRecord u') (b : PortRecord v') :
    ∃ t : State u v, Witness B p t k ∧ t.L = s.L ∧ t.R = s.R ∧
      t.portU.block = s.portU.block ∧ t.portV.block = s.portV.block ∧
      Aligned t.portU a ∧ Aligned t.portV b := by
  have mu := iu.matches hu w.state.2.2.2.1 a
  have mv := iv.matches hv w.state.2.2.2.2 b
  let t : State u v := {
    portU := iu.complete s.portU a, portV := iv.complete s.portV b, kind := p.kind
    L := summary p.L, R := summary p.R
    realL := ⟨_,p.left_ok,rfl⟩, realR := ⟨_,p.right_ok,rfl⟩
    balance := by rw [mu.spec.2.2,mv.spec.2.2]; exact p.balance }
  refine ⟨t,⟨w.fixed,w.follows,w.conn,w.nonchain,?_,⟨rfl,rfl,rfl,mu,mv⟩,w.kind,w.free⟩,
    w.state.2.1,w.state.2.2.1,rfl,rfl,iu.aligned _ _,iv.aligned _ _⟩
  exact ⟨w.regular.inner,w.regular.left,w.regular.right,w.regular.left_end,w.regular.right_end⟩

open Assembly
noncomputable def bestWith (B : Plane E) (u v : PoleSpec (Dart E)) (k : PairType)
    (z : Labels) (a : PortRecord u') (b : PortRecord v') : Table.Cost :=
  Table.minimum fun n =>
    ∃ (G : Plane E) (p : PartialShape G) (s : State u v), Witness B p s k ∧
      G.cost p.shape = n ∧ (s.L,s.R) = z ∧ Aligned s.portU a ∧ Aligned s.portV b

theorem bestWith_eq (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
    (iu : Interface u u') (iv : Interface v v') (a : PortRecord u') (b : PortRecord v')
    (z : Labels) : bestWith B u v k z a b = best B u v k z := by
  apply congrArg Table.minimum
  funext n
  apply propext
  constructor
  · rintro ⟨G,p,s,w,hc,he,_⟩
    exact ⟨G,p,s,w,hc,he⟩
  · rintro ⟨G,p,s,w,hc,rfl⟩
    obtain ⟨t,w',hl,hr,_,_,ha,hb⟩ := w.reframe hu hv iu iv a b
    exact ⟨G,p,t,w',hc,by rw [hl,hr],ha,hb⟩

/-- Even with prescribed compatible exterior subdivisions, the gadget
lookup returns the exact minimum, including the infeasible case. -/
theorem lens_gadgets_ports {N V : Type} {D : SPQR.Data N E V} {c r : N}
    (e : RChild D c r u v) (B : Plane E) (k : PairType) (z : Labels)
    (iu : Interface u u') (iv : Interface v v') (a : PortRecord u') (b : PortRecord v') :
    bestWith B u v k z a b =
      lookup u'.inside.length v'.inside.length (offset B u v) z := by
  rw [bestWith_eq e.exterior.1 e.exterior.2 iu iv,lens_gadgets e,iu.degree,iv.degree]

end Embedding
end
end ConvexOrthogonal.Lens
