import ConvexOrthogonal.GeneralBiconnected.ChoiceList
import ConvexOrthogonal.GeneralBiconnected.BatchTrials

/-! §5.5 le:all-R-outputs. Build the batch for a single query,
including both mirrors and all choices of additional frozen branches.
The skeleton-dependent constructor may reject a candidate early. -/
namespace ConvexOrthogonal.SPQR.Mixed
open MessageBounds Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v}

def pack (xs : List (Pattern J L d q)) : Batch J L d q :=
  ⟨Fin xs.length,List.finRange xs.length,fun i => xs.get i⟩

structure Schemes (J : Type) (L : SPQR.Ports D) (d : Direction D.tree) (q : State u v) where
  eligible : Bool → List J
  create : Bool → Finset J → Option (Pattern J L d q)

namespace Schemes
variable (S : Schemes J L d q) [DecidableEq J]

def candidates (b : Bool) : List J := if q.kind = .II then [] else S.eligible b

def side (b : Bool) :=
  (upTo 3 (S.candidates b)).filterMap (S.create b)

def batch := pack (S.side false ++ S.side true)

theorem side_iff (b : Bool) (p : Pattern J L d q) :
    p ∈ S.side b ↔ ∃ C ∈ choices (S.candidates b).toFinset, S.create b C = some p := by
  rw [side,List.mem_filterMap,← choices_list]
  simp only [List.mem_toFinset]

theorem present (p : Pattern J L d q) :
    (∃ i ∈ S.batch.list, S.batch.pattern i = p) ↔
      ∃ b, ∃ C ∈ choices (S.candidates b).toFinset, S.create b C = some p := by
  let xs := S.side false ++ S.side true
  have eq : (∃ i ∈ S.batch.list, S.batch.pattern i = p) ↔ p ∈ xs := by
    constructor
    · rintro ⟨i,_,rfl⟩
      exact List.get_mem xs i
    · intro m
      obtain ⟨i,e⟩ := List.mem_iff_get.mp m
      exact ⟨i,List.mem_finRange i,e⟩
  rw [eq,List.mem_append,S.side_iff,S.side_iff]
  exact ⟨fun h => h.elim (fun a => ⟨false,a⟩) (fun a => ⟨true,a⟩),
    fun ⟨b,h⟩ => by cases b; exact .inl h; exact .inr h⟩

def Distinct := ∀ b, (S.candidates b).Nodup

def SmallBatches := ∀ b C, C ∈ choices (S.candidates b).toFinset →
  ∀ p, S.create b C = some p → p.shape.layout.keys.length ≤ 9

theorem nine (h : S.SmallBatches) : S.batch.Nine := by
  intro i hi
  obtain ⟨b,C,hc,e⟩ := (S.present _).mp ⟨i,hi,rfl⟩
  exact h b C hc _ e

def count (b : Bool) := (choices (S.candidates b).toFinset).card

theorem count_ii (h : q.kind = .II) (b : Bool) : S.count b = 1 := by
  rw [count,← choices_list]
  simp [candidates,h,upTo]

theorem length (h : S.Distinct) :
    S.batch.list.length ≤ S.count false + S.count true := by
  have one (b : Bool) : (S.side b).length ≤ S.count b :=
    (List.length_filterMap_le _ _).trans (choices_length (h b)).le
  simp only [batch,pack,List.length_finRange,List.length_append]
  exact Nat.add_le_add (one _) (one _)

variable [DecidableEq E]

theorem trials (h : S.Distinct) (k : S.SmallBatches) (sub : Inputs L d) :
    (S.batch.catalog.book sub).trials ≤ (S.count false + S.count true) * Batch.factor :=
  (S.batch.trials sub (S.nine k)).trans (Nat.mul_le_mul_right _ (S.length h))

structure Covers (F : Wire D → Region E) (P : Region E) : Prop where
  sound : ∀ b C, C ∈ choices (S.candidates b).toFinset →
    ∀ p, S.create b C = some p → p.Sound F P
  orders : ∀ G l r, P G l r → PoleOrder G r.start q.portU.block → PoleOrder G l.start q.portV.block →
    ∃ (b : Bool) (R : Exposure J E), ∀ C ∈ choices (S.candidates b).toFinset,
      ∃ p, S.create b C = some p ∧ p.Describes G l r R (S.candidates b).toFinset C

theorem static {F : Wire D → Region E} {P : Region E} (h : S.Covers F P) :
    S.batch.catalog.Static J F P := by
  apply Batch.static
  constructor
  · intro i hi
    obtain ⟨b,C,hc,e⟩ := (S.present _).mp ⟨i,hi,rfl⟩
    exact h.sound b C hc _ e
  · intro G l r g a v
    obtain ⟨b,R,hR⟩ := h.orders G l r g a v
    refine ⟨R,(S.candidates b).toFinset,?_⟩
    intro C hc
    obtain ⟨p,e,desc⟩ := hR C hc
    obtain ⟨i,hi,rfl⟩ := (S.present p).mpr ⟨b,C,hc,e⟩
    exact ⟨i,hi,desc⟩

end Schemes
end ConvexOrthogonal.SPQR.Mixed
