import ConvexOrthogonal.SeriesParallel.ParallelCut
import ConvexOrthogonal.SeriesParallel.TripleGluing

/-! §4.3, le:26. Three branches of a P-node, before choosing a shape.
The intermediate two-child plane and its two marked pole rotations
are constructed from the input lists. No partial shape of the intermediate
plane, or even a port record for it, is required. -/

namespace ConvexOrthogonal.Triple
variable {E : Type} {G H I : Plane E}

structure Cut (G H I : Plane E) where
  X : Parallel.Branch G
  Y : Parallel.Branch H
  Z : Parallel.Branch I
  disjoint : (G.edges ++ H.edges ++ I.edges).Nodup

namespace Cut

def first (c : Cut G H I) : Parallel.Cut G H := ⟨c.X,c.Y⟩

private theorem vertices (A : Parallel.Branch G) :
    ((A.U.darts ++ A.V.darts) ++ A.others.flatten).Perm (Plane.darts G.edges) := by
  have hh := A.split.flatten
  rw [List.flatten_cons] at hh
  have hb : (A.V.darts ++ A.others.flatten).Perm A.U.others.flatten := by
    rw [Series.Branch.darts,← A.V.block]
    exact (List.perm_append_comm.append_right _).trans hh.symm
  rw [List.append_assoc]
  exact (hb.append_left A.U.darts).trans A.U.vertices

private theorem exchange {D : Type} (a b c d : List D) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁ := b) (l₂ := c)).append_right d).append_left a)

variable (c : Cut G H I)

theorem partitions : c.first.graph.Partitions := by
  refine ⟨(List.nodup_append.mp c.disjoint).1,?_,?_⟩
  · have hu : ((c.Y.U.darts ++ c.X.U.darts) ++ (c.X.V.darts ++ c.Y.V.darts)).Perm
        ((c.X.U.darts ++ c.X.V.darts) ++ (c.Y.U.darts ++ c.Y.V.darts)) := by
      simpa only [List.append_assoc] using
        (List.perm_append_comm (l₁ := c.Y.U.darts)
          (l₂ := c.X.U.darts ++ c.X.V.darts)).append_right c.Y.V.darts
    have h := (hu.append_right (c.X.others.flatten ++ c.Y.others.flatten)).trans
      ((exchange _ _ _ _).trans ((vertices c.X).append (vertices c.Y)))
    simpa only [first,Parallel.Cut.graph,List.flatten_cons,List.flatten_append,List.append_assoc,
      Plane.darts,List.flatMap_append] using h
  · have ht : (c.Y.right.darts ++ (c.X.left.darts ++ c.X.right.darts)).Perm
        ((c.X.right.darts ++ c.X.left.darts) ++ c.Y.right.darts) :=
      List.perm_append_comm.trans (List.perm_append_comm.append_right _)
    have hm : ((c.Y.right.darts ++ c.X.left.darts) ++
        (c.X.right.darts ++ c.Y.left.darts)).Perm
        ((c.X.right.darts ++ c.X.left.darts) ++ (c.Y.right.darts ++ c.Y.left.darts)) := by
      simpa only [List.append_assoc] using ht.append_right c.Y.left.darts
    have h := (hm.append_right (G.inner.flatten ++ H.inner.flatten)).trans
      ((exchange _ _ _ _).trans (by
        simpa only [List.flatten_cons,c.X.U.cut,c.Y.U.cut,c.X.leftU,c.X.rightU,
          c.Y.leftU,c.Y.rightU] using c.X.U.partition.walks.append c.Y.U.partition.walks))
    simpa only [first,Parallel.Cut.graph,List.flatten_cons,List.flatten_append,List.append_assoc,
      Plane.darts,List.flatMap_append] using h

private theorem count (A : Parallel.Branch G) :
    A.others.length + G.inner.length + 1 = G.edges.length := by
  have := A.U.euler
  have h := A.U.split.length_eq
  have k := A.split.length_eq
  rw [List.length_cons] at h k
  omega

theorem euler : c.first.graph.vertices.length + c.first.graph.inner.length =
    c.first.graph.edges.length + 1 := by
  have := count c.X
  have := count c.Y
  simp only [first,Parallel.Cut.graph,List.length_cons,List.length_append]
  omega

def midU : Series.Branch c.first.graph where
  left := c.X.left
  right := c.Y.right
  d := c.Y.U.d
  tail := c.Y.U.tail ++ c.X.U.darts
  before := []
  after := c.Y.U.darts ++ c.X.U.darts
  others := (c.X.V.darts ++ c.Y.V.darts) :: (c.X.others ++ c.Y.others)
  block := List.append_nil _
  split := .refl _
  position := .inr c.Y.startU
  cut := rfl
  partition := c.partitions
  euler := c.euler

def midV : Series.Branch c.first.graph where
  left := c.X.left
  right := c.Y.right
  d := c.X.V.d
  tail := c.X.V.tail ++ c.Y.V.darts
  before := []
  after := c.X.V.darts ++ c.Y.V.darts
  others := (c.Y.U.darts ++ c.X.U.darts) :: (c.X.others ++ c.Y.others)
  block := List.append_nil _
  split := .swap _ _ _
  position := .inl c.X.startV
  cut := rfl
  partition := c.partitions
  euler := c.euler

def middle : Parallel.Branch c.first.graph where
  left := c.X.left
  right := c.Y.right
  U := c.midU
  V := c.midV
  startU := c.Y.startU
  startV := c.X.startV
  leftU := rfl
  rightU := rfl
  leftV := rfl
  rightV := rfl
  others := c.X.others ++ c.Y.others
  split := .refl _

def second : Parallel.Cut c.first.graph I := ⟨c.middle,c.Z⟩

def graph : Plane E := c.second.graph

theorem vertices_eq : c.graph.vertices =
    (c.Z.U.darts ++ (c.Y.U.darts ++ c.X.U.darts)) ::
    ((c.X.V.darts ++ c.Y.V.darts) ++ c.Z.V.darts) ::
    ((c.X.others ++ c.Y.others) ++ c.Z.others) := rfl

theorem inner_eq : c.graph.inner =
    (c.Y.right.darts ++ c.Z.left.darts) ::
    (((c.X.right.darts ++ c.Y.left.darts) :: (G.inner ++ H.inner)) ++ I.inner) := rfl

theorem outer_eq : c.graph.outer = c.Z.right.darts ++ c.X.left.darts := rfl

/-- Only the incidence sets of the intermediate expansion are quantified.
They have to be the union of X and Y, with Z and the outside darts as
their complements. They do not specify an angle or an order. -/
def Covers (ux vx uy vy uz vz u v : PoleSpec (Dart E)) : Prop :=
  ∃ (a b : PoleSpec (Dart E)), c.first.Covers ux vx uy vy a b ∧ c.second.Covers a b uz vz u v

def Sides (t : PartialShape c.graph) : Prop := t.left = c.X.left ∧ t.right = c.Z.right

end Cut
end ConvexOrthogonal.Triple

