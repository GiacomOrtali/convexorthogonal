import ConvexOrthogonal.GeneralBiconnected.StoredOriginal
import ConvexOrthogonal.SeriesParallel.CompactFits

/-! §5.6 th:general-variable-embedding. The non-recursive part
of writing a rigid node consists only of its skeleton rows. Subtrees
supply their interior records and words unchanged. The identities
below permit passing a tail accumulator to the child emitters. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
open Recover.Compact
variable {J E : Type} {S : Seam J E} (B : Skeleton S)
    {u v : PoleSpec (Dart E)} [DecidableEq J] [DecidableEq E] (q : State u v)

def written (ds : List (Dart E)) (f : Dart E → Int) : Rotation E :=
  (ds,Tape.angles f ds)

def fresh (xs : List (J × Bank)) : Rotation E :=
  (xs.flatMap B.block,(xs.flatMap (B.values q)).map Int.toNat)

def rows := B.vertices.map (B.fresh q)

def carried (j : J) : List (Rotation E) :=
  (B.branch j).others.map (fun ds => written ds (S.item j).2.angle)

def copied (j : J) : List (E × Word) :=
  Tape.chunks (S.item j).1.edges (S.item j).2.shape

def output : Tape E :=
  ⟨S.keys.flatMap (copied (S:=S)),B.rows q ++ S.keys.flatMap B.carried⟩

theorem fresh_eq (xs : List (J × Bank)) :
    B.fresh q xs = written (xs.flatMap B.block) (S.angle B.paths q) := by
  rw [fresh,← B.all_values,List.map_map]
  rfl

omit [DecidableEq J] in
theorem carried_eq (j : J) :
    B.carried j = (B.branch j).others.map (fun ds => written ds (S.angle B.paths q)) := by
  apply List.map_congr_left
  intro l hl
  unfold written Tape.angles
  apply congrArg (Prod.mk l)
  apply List.map_congr_left
  intro d hd
  have mem := (B.branch j).vertices.mem_iff.mp
    (List.mem_append_right _ (List.mem_flatten.mpr ⟨l,hl,hd⟩))
  obtain ⟨a,b⟩ := (B.branch j).other hl hd
  rw [(B.branch j).startU,B.right] at a
  rw [(B.branch j).startV,B.left] at b
  exact congrArg Int.toNat (S.old_angle B.paths q j mem a b).symm

theorem output_rows :
    (B.output q).rows = B.graph.vertices.map (fun ds => written ds (S.angle B.paths q)) := by
  change B.vertices.map (B.fresh q) ++ S.keys.flatMap B.carried =
    (B.vertices.map _ ++ S.keys.flatMap _).map _
  rw [List.map_append,List.map_map,List.map_flatMap]
  exact congrArg₂ List.append (List.map_congr_left fun x _ => B.fresh_eq q x)
    (congrArg (fun f => S.keys.flatMap f) (funext fun j => B.carried_eq q j))

omit [DecidableEq J] in
theorem copied_eq (j : J) :
    copied (S:=S) j = Tape.chunks (S.item j).1.edges S.shape := by
  apply List.map_congr_left
  intro e he
  simp [shape]
  rw [S.home j e he]

theorem output_words :
    (B.output q).words = Tape.chunks B.graph.edges S.shape := by
  change S.keys.flatMap (copied (S:=S)) = Tape.chunks S.edges S.shape
  rw [Tape.chunks,Seam.edges,List.map_flatMap]
  exact congrArg (fun f => S.keys.flatMap f) (funext fun j => copied_eq (S:=S) j)

end ConvexOrthogonal.Oracle.Seam.Skeleton

