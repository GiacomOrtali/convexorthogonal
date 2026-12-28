import ConvexOrthogonal.SeriesParallel.NodeOffsets
import ConvexOrthogonal.GeneralBiconnected.FanLists

/-!
§2 de:5, §4.5 le:all-tables, th:28. Build the number and anchor
arrays for triangle fans from original node identifiers, one count
per original node and the list of refined directed incidences.
The builder uses a single offset buffer and one anchor array.
-/
namespace ConvexOrthogonal.SPQR.Cycles
open BlockNumbers
variable {N E V : Type} {D : Data N E V} (C : Cycles D)
    (j : Addresses N) (ns : List N) (nn : ns.Nodup) (all : ∀ i, i ∈ ns)

def widths (i : N) := C.extra i + 1

theorem node_widths : (C.nodes ns).length = (ns.map C.widths).sum := by
  simp only [nodes,points,List.length_flatMap,List.length_map,List.length_finRange]
  rfl

def addresses (j : Addresses N) (ns : List N) (nn : ns.Nodup)
    (all : ∀ i, i ∈ ns) : Addresses C.Node :=
  let b := build j C.widths ns
  { size := b.next
    index := fun x => base j b x.1 + x.2.val
    bound := by
      intro x
      have bound : base j b x.1 + C.widths x.1 ≤ b.next :=
        (good j C.widths nn).2.1 _ (all _)
      have val : x.2.val < C.widths x.1 := x.2.isLt
      omega
    distinct := by
      rintro ⟨i,u⟩ ⟨k,v⟩ e
      change base j b i + u.val = base j b k + v.val at e
      have hu : u.val < C.widths i := u.isLt
      have hv : v.val < C.widths k := v.isLt
      by_cases h : i = k
      · subst k
        exact congrArg (Sigma.mk i) (Fin.ext (Nat.add_left_cancel e))
      have sep : base j b i + C.widths i ≤ base j b k ∨
          base j b k + C.widths k ≤ base j b i :=
        (good j C.widths nn).2.2 i (all i) k (all k) h
      omega }

theorem addresses_size : (C.addresses j ns nn all).size = (C.nodes ns).length :=
  (next_eq j C.widths ns).trans (C.node_widths ns).symm

variable [DecidableEq N]

def nodeIndex (j : Addresses N) (ns : List N) (nn : ns.Nodup) (all : ∀ i, i ∈ ns)
    (ds : List (Direction C.refineData.tree)) (full : ∀ i, i ∈ ds) (ne : ds ≠ []) :
    NodeIndex C.refineData.tree (C.nodes ns).length :=
  NodeIndex.fromDirections (C.nodes ns) (C.addresses j ns nn all)
    (C.addresses_size j ns nn all) ds full ne

def indexWork (j : Addresses N) (ns : List N) (ds : List (Direction C.refineData.tree)) :=
  BlockNumbers.charge j C.widths ns + (build j C.widths ns).next + ds.length

theorem indexWork_eq (ds : List (Direction C.refineData.tree)) :
    C.indexWork j ns ds = j.size + 2*ns.length + (C.nodes ns).length + ds.length := by
  rw [indexWork,BlockNumbers.charge_eq,next_eq,C.node_widths]

include nn all in
theorem indexWork_measured (ds : List (Direction C.refineData.tree)) :
    C.indexWork j ns ds = BlockNumbers.charge j C.widths ns +
      NodeIndex.charge (C.addresses j ns nn all) ds := by
  rw [C.indexWork_eq,BlockNumbers.charge_eq,NodeIndex.charge_eq,C.addresses_size,← Nat.add_assoc]

end ConvexOrthogonal.SPQR.Cycles
