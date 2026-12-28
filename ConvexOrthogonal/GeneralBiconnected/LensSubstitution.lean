import ConvexOrthogonal.GeneralBiconnected.LensPortRecords

/-! §5.2, le:lens-gadgets. Collapse a child to actual lens words and
restore a minimum-cost child from arbitrary lens words. The port
correspondence fixes all exterior data. On either side, all counts
read within any surrounding word are unchanged, including pairs formed
at the two cuts. The operations here are on interfaces, not on coordinates. -/

namespace ConvexOrthogonal.Lens
open Letter PartialShape

/-- The two words read from the quadrilateral with its choices of flat
sector. At a pole of internal degree two both extra letters are absent. -/
def Reads (du dv : Nat) (l r : Word) : Prop :=
  ∃ x ∈ choices du, ∃ y ∈ choices dv,
    l = strip [y.2,some F,x.1] ∧ r = strip [x.2,some F,y.1]

variable {du dv : Nat} {l r : Word}

theorem reads_iff {z : Summary × Summary} :
    Produces du dv z ↔ ∃ l r, Reads du dv l r ∧ (summary l,summary r) = z := by
  rw [produces_outputs,outputs,List.mem_flatMap]
  constructor
  · rintro ⟨x,hx,hy⟩
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp hy
    exact ⟨_,_,⟨x,hx,y,hy,rfl,rfl⟩,eq⟩
  · rintro ⟨_,_,⟨x,hx,y,hy,rfl,rfl⟩,rfl⟩
    exact ⟨x,hx,List.mem_map.mpr ⟨y,hy,rfl⟩⟩

theorem Reads.produces (h : Reads du dv l r) : Produces du dv (summary l,summary r) :=
  reads_iff.mpr ⟨l,r,h,rfl⟩

private theorem choices_letter {n : Nat} {x : Sectors} (h : x ∈ choices n) :
    (x.1 = none ∨ x.1 = some T) ∧ (x.2 = none ∨ x.2 = some T) := by
  match n with
  | 0 | _+3 => simp [choices] at h
  | 1 | 2 => simp [choices] at h; grind

theorem Reads.admissible (h : Reads du dv l r) (k : PairType) :
    Admissible k.left l ∧ Admissible k.right r := by
  have one (x y : Option Letter) (t : PathType)
      (hx : x = none ∨ x = some T) (hy : y = none ∨ y = some T) :
      Admissible t (strip [x,some F,y]) := by
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> cases t <;>
      exact ⟨rfl,by intro ht; decide⟩
  obtain ⟨x,hx,y,hy,rfl,rfl⟩ := h
  exact ⟨one _ _ _ (choices_letter hy).2 (choices_letter hx).1,
    one _ _ _ (choices_letter hx).2 (choices_letter hy).1⟩

namespace Interface
variable {D : Type} {u u' : PoleSpec D}

def copy (h : Interface u u') (a : PortRecord u) (w : List D) (hw : w.Perm u'.inside) :
    PortRecord u' where
  block := w
  rest := a.rest
  sectors := a.sectors
  block_perm := hw
  rest_perm := a.rest_perm.trans h.outside
  sizes := by
    rw [a.sizes,List.length_append,List.length_append,a.block_perm.length_eq,hw.length_eq,h.degree]
  positive := a.positive
  total := a.total

end Interface

namespace Embedding
variable {E : Type} {G B : Plane E} {u v u' v' : PoleSpec (Dart E)} {k : PairType}
  {p : PartialShape G} {s : State u v}

/-- All the local readouts in le:21(b) needed by a surrounding face. -/
def Transfer (p : PartialShape G) (s : State u v) (l r : Word)
    (a : PortRecord u') (b : PortRecord v') : Prop :=
  Aligned s.portU a ∧ Aligned s.portV b ∧ SameInContext p.L l ∧ SameInContext p.R r

theorem transfer (hs : p.HasState s) (h : Reads du dv l r)
    (labels : (s.L,s.R) = (summary l,summary r)) {a : PortRecord u'} {b : PortRecord v'}
    (hu : Aligned s.portU a) (hv : Aligned s.portV b) : Transfer p s l r a b := by
  obtain ⟨hl,hr⟩ := h.admissible p.kind
  obtain ⟨el,er⟩ := Prod.mk.inj labels
  exact ⟨hu,hv,same_context p.left_ok hl (hs.2.1.trans el),
    same_context p.right_ok hr (hs.2.2.1.trans er)⟩

variable (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
  (iu : Interface u u') (iv : Interface v v')
include hu hv iu iv

/-- Place the artificial darts in either requested order. The lens
uses the old order of exterior darts and their original subdivisions. -/
theorem collapse (w : Witness B p s k) {U V : List (Dart E)}
    (pu : U.Perm u'.inside) (pv : V.Perm v'.inside) :
    Table.Below (offset B u v) (G.cost p.shape) ∧
    ∃ (l r : Word) (a : PortRecord u') (b : PortRecord v'),
      Reads u'.inside.length v'.inside.length l r ∧ a.block = U ∧ b.block = V ∧
      Transfer p s l r a b := by
  have out := (Witness.listed_shape hu hv w).produces
  rw [iu.degree,iv.degree] at out
  obtain ⟨l,r,read,labels⟩ := reads_iff.mp out
  have att : Attains B u v k (G.cost p.shape) (summary p.L,summary p.R) :=
    ⟨G,p,s,w,Nat.le_refl _,rfl⟩
  refine ⟨offset_iff.mpr ⟨_,Attains.retype hu hv att .II⟩,
    l,r,iu.copy s.portU U pu,iv.copy s.portV V pv,read,rfl,rfl,?_⟩
  exact transfer w.state read labels.symm ⟨rfl,rfl⟩ ⟨rfl,rfl⟩

/-- Restore a real child at the exact offset, for the same two
surrounding contexts, without any requirement on its interior dart names. -/
theorem restore (B : Plane E) (k : PairType) (a : PortRecord u') (b : PortRecord v')
    (h : Reads u'.inside.length v'.inside.length l r)
    {n : Nat} (hc : offset B u v = some n) :
    ∃ (G : Plane E) (p : PartialShape G) (s : State u v),
      Witness B p s k ∧ G.cost p.shape = n ∧ Transfer p s l r a b := by
  have hm : bestWith B u v k (summary l,summary r) a b = some n := by
    rw [bestWith_eq hu hv iu iv,exact_lens hu hv,iu.degree,iv.degree,
      lookup,ite_eq_left ((produces_outputs _ _ _).mp h.produces),hc]
  obtain ⟨G,p,s,w,c,labels,ha,hb⟩ := (Table.minimum_some.mp hm).1
  exact ⟨G,p,s,w,c,transfer w.state h labels ha hb⟩

end Embedding
end ConvexOrthogonal.Lens
