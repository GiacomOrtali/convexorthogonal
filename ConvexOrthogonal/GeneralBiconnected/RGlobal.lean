import ConvexOrthogonal.GeneralBiconnected.RIncidences

/-! §5.6 th:general-variable-embedding. Sum the weights of the
actual incidences of the R skeletons of a normalized tree. No
assumption about the total number of nodes or the total length
of the skeleton faces is needed. -/
namespace ConvexOrthogonal.SPQR
open Finset MessageBounds Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq E] [DecidableEq (Direction D.tree)]

def rigidNodes (D : Data N E V) (ns : List N) :=
  ns.toFinset.filter fun x => D.kind x = .R

/-- Identify a skeleton edge with the message leaving its node for
the corresponding neighbor in the decomposition tree. -/
structure Skeletons (D : Data N E V) [DecidableEq (Direction D.tree)]
    (ds : List (Direction D.tree)) where
  graph : N → Plane (Direction D.tree)
  part : ∀ i, D.kind i = .R → (graph i).Partitions
  labels : ∀ i, D.kind i = .R → (graph i).edges.toFinset = star ds i
  nonempty : ∀ i, D.kind i = .R → ∀ f ∈ (graph i).outer :: (graph i).inner, f ≠ []

namespace Skeletons
variable {ns : List N} {ds : List (Direction D.tree)} (B : Skeletons D ds)

def size (i : N) := (B.graph i).edges.length

def work (i : N) := (B.size i)^2 +
  B.size i * (∑ f ∈ (B.graph i).faceSet, f.toFinset.card^4)

omit [DecidableEq E] in
theorem sizes (i : N) (hi : i ∈ rigidNodes D ns) :
    B.size i = (star ds i).card := by
  have r := (mem_filter.mp hi).2
  rw [← B.labels i r,List.toFinset_card_of_nodup (B.part i r).unique]
  rfl

omit [DecidableEq E] in
theorem sum_faces (i : N) (hi : i ∈ rigidNodes D ns) :
    (∑ f ∈ (B.graph i).faceSet, f.toFinset.card) = 2 * B.size i :=
  (B.part i (mem_filter.mp hi).2).face_sum (B.nonempty i (mem_filter.mp hi).2)

variable (normal : Normalized D ds) (hi : H.Input) (nn : ns.Nodup)
    (all : ∀ n, n ∈ ns) (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    (ne : Nonempty (Direction D.tree)) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
include normal hi nn all nd full ne deg

theorem linear :
    (∑ i ∈ rigidNodes D ns, B.size i) ≤ 8*H.vertices.length := by
  calc
    _ = ∑ i ∈ rigidNodes D ns, (star ds i).card := sum_congr rfl B.sizes
    _ ≤ ∑ i ∈ ns.toFinset, (star ds i).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := Nat.le_trans (Nat.le_add_right _ 6) (normal.total hi nn all nd full ne deg).2

theorem space :
    (∑ i ∈ rigidNodes D ns, (B.size i)^2) ≤ (8*H.vertices.length)^2 :=
  total_space _ _ (B.linear normal hi nn all nd full ne deg)

theorem time :
    (∑ i ∈ rigidNodes D ns, B.work i) ≤ 17 * (8*H.vertices.length)^5 :=
  total_time _ B.size (fun i => (B.graph i).faceSet) (fun _ f => f.toFinset.card)
    B.sum_faces (B.linear normal hi nn all nd full ne deg)

theorem time_bounded (L : Nat)
    (bound : ∀ i, D.kind i = .R → ∀ f ∈ (B.graph i).outer :: (B.graph i).inner, f.length ≤ L) :
    (∑ i ∈ rigidNodes D ns, B.work i) ≤ (1+2*L^3)*(8*H.vertices.length)^2 := by
  refine Nat.le_trans (total_bounded_faces _ B.size (fun i => (B.graph i).faceSet)
    (fun _ f => f.toFinset.card) B.sum_faces L ?_)
    (Nat.mul_le_mul_left _ (B.space normal hi nn all nd full ne deg))
  intro i hi f hf
  exact (List.toFinset_card_le _).trans (bound _ (mem_filter.mp hi).2 _ (List.mem_toFinset.mp hf))

end Skeletons
end ConvexOrthogonal.SPQR
