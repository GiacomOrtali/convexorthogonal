import ConvexOrthogonal.GeneralBiconnected.CutMatrix

/-! §5.3. Tabulate both pole orders for each oriented tree edge
in one traversal. No enumeration of pairwise incident edges. -/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N E V X : Type} {D : Data N E V} (s : Slots D.tree)
    (f : Wire D → X) {ds : List (Direction D.tree)}

def Direction.Slots.address {N : Type} {T : Tree N} (s : Slots T) : Addresses (Direction T) :=
  ⟨s.size,s.index,s.bound,s.distinct⟩

namespace WireCache
abbrev DataAt (X : Type) := Array (Option (X × X))
def write (a : DataAt X) (d : Direction D.tree) :=
  s.address.store a d (f (d,false),f (d,true))

def fill (ds : List (Direction D.tree)) : DataAt X :=
  ds.foldl (write s f) (s.address.empty (X × X))

def read (a : DataAt X) (i : Wire D) : Option X :=
  (s.address.get a i.1).map (fun p => if i.2 then p.2 else p.1)

theorem contents (ds : List (Direction D.tree)) :
    (fill s f ds).size = s.size ∧
    ∀ d ∈ ds, s.address.get (fill s f ds) d = some (f (d,false),f (d,true)) := by
  induction ds using List.reverseRecOn with
  | nil => exact ⟨Array.size_replicate,by simp⟩
  | append_singleton ds x ih =>
    have len : (fill s f ds).size = s.address.size := ih.1
    have eq : fill s f (ds ++ [x]) = write s f (fill s f ds) x := by simp [fill]
    rw [eq,write]
    refine ⟨(s.address.size_store _ _).trans ih.1,?_⟩
    intro d hd
    by_cases h : x = d
    · subst x
      exact s.address.same len _ _
    rw [s.address.other h]
    exact ih.2 d (by simpa [Ne.symm h] using hd)

theorem correct (full : ∀ i, i ∈ ds) (i : Wire D) :
    read s (fill s f ds) i = some (f i) := by
  rw [read,(contents s f ds).2 i.1 (full i.1)]
  rcases i with ⟨i,_|_⟩ <;> rfl

/-- Count a charge for computing each of the two answers and
one array write per direction. -/
def visits (c : Wire D → ℕ) (ds : List (Direction D.tree)) :=
  (ds.map fun d => c (d,false) + c (d,true) + 1).sum

theorem limit {c : Wire D → ℕ} {n : ℕ} (h : ∀ i, c i ≤ n) (ds : List (Direction D.tree)) :
    visits c ds ≤ (2*n + 1)*ds.length := by
  induction ds with
  | nil => simp [visits]
  | cons d ds ih =>
    rw [visits,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    unfold visits at ih
    have := h (d,false)
    have := h (d,true)
    omega

end WireCache
end ConvexOrthogonal.SPQR
