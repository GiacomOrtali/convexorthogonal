import ConvexOrthogonal.GeneralBiconnected.OracleMessage
import ConvexOrthogonal.GeneralBiconnected.LensCoverage
import ConvexOrthogonal.SeriesParallel.Gates

/-! §§5.3 and 5.6. Read all coefficients of a rigid arrangement
from incoming messages. A missing lens fee eliminates the arrangement.
Unfrozen chains have no fee. The finite list of fees in an input
layout is ignored, even when it happens to contain the right values. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Oracle
variable {N E V : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)}

abbrev Inputs (L : SPQR.Ports D) (d : Direction D.tree) :=
  (j : Wire D) → d.Child j.1 → Entry L j

/-- An incoming edge with the order of its two terminals. -/
structure Link (L : SPQR.Ports D) (d : Direction D.tree) (u v : PoleSpec (Dart E)) where
  wire : Wire D
  child : d.Child wire.1
  left : (L wire).1 = u
  right : (L wire).2 = v

structure LensRef (D : Data N E V) (d : Direction D.tree) where
  wire : Wire D
  child : d.Child wire.1
  role : PairType
  base : Plane E

structure Placement (L : SPQR.Ports D) (d : Direction D.tree) (q : State u v) where
  cells : Type
  keys : Type
  eq : DecidableEq keys
  layout : Oracle.Layout cells keys E
  indexed : layout.Indexed q
  paid : layout.PaidRetained
  frozen : ∀ k, Link L d (layout.child k).u (layout.child k).v
  lenses : List (LensRef D d)

variable (F : Wire D → Region E)

def LensRef.Valid (r : LensRef D d) (L : SPQR.Ports D) :=
  (F r.wire).EquivalentAt (Lens.Embedding.systems r.base) (L r.wire).1 (L r.wire).2 ∧
  2 ≤ (L r.wire).1.outside.length ∧ 2 ≤ (L r.wire).2.outside.length

noncomputable def LensRef.ideal (r : LensRef D d) (L : SPQR.Ports D) :=
  Lens.Embedding.offset r.base (L r.wire).1 (L r.wire).2

variable {q : State u v}

def Placement.Linked (a : Placement L d q) :=
  (∀ k, (a.layout.child k).family = (F (a.frozen k).wire).items) ∧
  ∀ r ∈ a.lenses, r.Valid F L

def Placement.withPrices (a : Placement L d q) (ns : List Nat) :=
  {a.layout with lensFees := ns}

theorem Placement.index (a : Placement L d q) (ns : List Nat) :
    (a.withPrices ns).Indexed q := by
  obtain ⟨k,x,y,z,p,r,t,l,m,h,i⟩ := a.indexed
  exact ⟨k,x,y,z,p,r,t,l,m,h,i⟩

noncomputable def Placement.prices (a : Placement L d q) :=
  a.lenses.mapM (fun r => r.ideal L) (m:=Option)

variable [DecidableEq E]

def CorrectIn (sub : Inputs L d) :=
  ∀ j h, Closed (Item.table (F j).items) (Rows.read (sub j h))

def Link.fetch {u' v' : PoleSpec (Dart E)} (a : Link L d u' v') (sub : Inputs L d) : State u' v' → Cost := by
  obtain ⟨j,hj,rfl,rfl⟩ := a
  exact Rows.read (sub j hj)

theorem Link.correct (a : Link L d u v) {sub : Inputs L d} (h : CorrectIn F sub) :
    Closed (Item.table (F a.wire).items) (a.fetch sub) := by
  obtain ⟨j,hj,rfl,rfl⟩ := a
  exact h j hj

def LensRef.charge (r : LensRef D d) (sub : Inputs L d) : Cost :=
  Lens.Embedding.compute (Rows.read (sub r.wire r.child)) r.role

theorem LensRef.charge_eq (r : LensRef D d) (valid : r.Valid F L)
    {sub : Inputs L d} (ok : CorrectIn F sub) : r.charge sub = r.ideal L := by
  have hh := ok r.wire r.child
  rw [valid.1.table,Lens.Embedding.systems_items] at hh
  exact Lens.Embedding.compute_offset valid.2.1 valid.2.2 (closed_iff.mp hh) r.role

def Placement.make (a : Placement L d q) (sub : Inputs L d) (ns : List Nat) : Arrangement q :=
  ⟨a.cells,a.keys,a.eq,a.withPrices ns,a.index ns,a.paid,fun k => (a.frozen k).fetch sub⟩

def Placement.collect (a : Placement L d q) (sub : Inputs L d) : Option (List Nat) :=
  a.lenses.mapM (fun r => r.charge sub)

def Placement.load (sub : Inputs L d) (a : Placement L d q) : Option (Arrangement q) :=
  (a.collect sub).map (a.make sub)

theorem Placement.read_prices (a : Placement L d q) (link : a.Linked F)
    {sub : Inputs L d} (ok : CorrectIn F sub) : a.collect sub = a.prices := by
  unfold collect prices
  have hv := link.2
  generalize a.lenses = xs at hv ⊢
  induction xs with
  | nil => rfl
  | cons r rs ih =>
    rw [List.mapM_cons,List.mapM_cons,r.charge_eq F (hv r List.mem_cons_self) ok,
      ih (fun x hx => hv x (List.mem_cons_of_mem _ hx))]

end ConvexOrthogonal.SPQR.Mixed
