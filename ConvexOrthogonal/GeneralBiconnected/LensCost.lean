import ConvexOrthogonal.GeneralBiconnected.LensEmbedding

/-! §5.2, le:intrinsic-lens and the non-chain half of le:lens-gadgets.
The offset is the minimum over type II with exact cost, variable
embeddings and all full port records of the given specifications. -/

namespace ConvexOrthogonal.Lens.Embedding
open Assembly
variable {E : Type} {B : Plane E} {u v : PoleSpec (Dart E)} {k j : PairType}
  {a b : Labels} {n : Nat}

def Exact (B : Plane E) (u v : PoleSpec (Dart E)) (k : PairType)
    (a : Labels) (n : Nat) : Prop :=
  ∃ (G : Plane E) (p : PartialShape G) (s : State u v), Witness B p s k ∧
    G.cost p.shape = n ∧ (s.L,s.R) = a

noncomputable def best (B : Plane E) (u v : PoleSpec (Dart E)) (k : PairType)
    (a : Labels) : Table.Cost := Table.minimum (Exact B u v k a)

noncomputable def offset (B : Plane E) (u v : PoleSpec (Dart E)) : Table.Cost :=
  Table.minimum (fun n => ∃ a, Exact B u v .II a n)

/-- Lookup of the bend-free gadget. Infinity is encoded as none. -/
def lookup (du dv : Nat) (c : Table.Cost) (a : Labels) : Table.Cost :=
  if a ∈ outputs du dv then c else none

theorem best_iff : Table.Below (best B u v k a) n ↔ Attains B u v k n a := by
  rw [best,Table.minimum_below]
  constructor
  · rintro ⟨_,⟨G,p,s,w,rfl,rfl⟩,hc⟩
    exact ⟨G,p,s,w,hc,by rw [w.state.2.1,w.state.2.2.1]⟩
  · rintro ⟨G,p,s,w,hc,rfl⟩
    exact ⟨_,⟨G,p,s,w,rfl,by rw [w.state.2.1,w.state.2.2.1]⟩,hc⟩

theorem offset_iff : Table.Below (offset B u v) n ↔ ∃ a, Attains B u v .II n a := by
  simp only [offset,Table.minimum_below,← best_iff,best]
  constructor
  · rintro ⟨k,⟨a,h⟩,hk⟩
    exact ⟨a,k,h,hk⟩
  · rintro ⟨a,k,h,hk⟩
    exact ⟨k,⟨a,h⟩,hk⟩

theorem lookup_iff {du dv : Nat} {c : Table.Cost} :
    Table.Below (lookup du dv c a) n ↔ Produces du dv a ∧ Table.Below c n := by
  rw [lookup,produces_outputs]
  split
  · rename_i h; simp [h]
  · rename_i h; simp [h,Table.Below]

variable (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
include hu hv

theorem equal_min (ha : a ∈ listed u.inside.length v.inside.length)
    (hb : b ∈ listed u.inside.length v.inside.length) :
    best B u v k a = best B u v j b := by
  apply Table.ext
  intro n
  rw [best_iff,best_iff]
  exact ⟨fun h => reach hu hv h hb j,fun h => reach hu hv h ha k⟩

theorem exact_lens (B : Plane E) (k : PairType) (a : Labels) :
    best B u v k a = lookup u.inside.length v.inside.length (offset B u v) a := by
  apply Table.ext
  intro n
  rw [best_iff,lookup_iff,produces_iff,offset_iff]
  constructor
  · intro h
    exact ⟨Attains.mem hu hv h,a,Attains.retype hu hv h .II⟩
  · rintro ⟨ha,b,hb⟩
    exact reach hu hv hb ha k

omit hu hv in
theorem lens_gadgets {N V : Type} {D : SPQR.Data N E V} {c r : N}
    (e : RChild D c r u v) (B : Plane E) (k : PairType) (a : Labels) :
    best B u v k a = lookup u.inside.length v.inside.length (offset B u v) a :=
  exact_lens e.exterior.1 e.exterior.2 B k a

end ConvexOrthogonal.Lens.Embedding
