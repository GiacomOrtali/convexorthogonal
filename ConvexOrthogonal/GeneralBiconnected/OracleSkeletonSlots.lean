import ConvexOrthogonal.GeneralBiconnected.OracleSkeleton

/-! §5.3, sec:oracle-angular. Verify the sector lists of the parent
from the concatenated pole blocks. Each entering sector is taken from
the skeleton, each following angle is copied from the restored child. -/
namespace ConvexOrthogonal.Oracle.Seam
open PartialShape
variable {J E D K : Type} {S : Seam J E} {u v : PoleSpec (Dart E)}

theorem start_injective (S : Seam J E) (x y : J × Bank)
    (h : (S.route x).start = (S.route y).start) : x = y := by
  have eq := S.route_owner x (List.mem_cons_self (a := (S.route x).start))
  rw [h,S.route_owner y List.mem_cons_self] at eq
  rcases x with ⟨i,a⟩
  rcases y with ⟨j,b⟩
  change j = i at eq
  subst j
  have ne := (separate (S.item i).2.partition (S.item i).2.cut).1
  cases a <;> cases b
  · rfl
  · exact (ne h.symm).elim
  · exact (ne h).elim
  · rfl

namespace Skeleton
variable (B : Skeleton S)

theorem first (x : J × Bank) : (B.branchAt x).d = (S.route x).start := by
  rcases x with ⟨j,_|_⟩
  · exact (B.branch j).startV.trans (congrArg Side.start (B.left j))
  · exact (B.branch j).startU.trans (congrArg Side.start (B.right j))

theorem tail (x : J × Bank) {d} (h : d ∈ (B.branchAt x).tail) :
    d ∈ Plane.darts (S.item x.1).1.edges ∧
    d ≠ (S.item x.1).2.right.start ∧ d ≠ (S.item x.1).2.left.start := by
  have hm := (B.branchAt x).tail_fact h
  refine ⟨(Plane.mem_darts _ _).mpr hm.1,?_⟩
  rcases x with ⟨j,_|_⟩
  · have ne := ((B.branch j).disjoint _ List.mem_cons_self _
      (List.mem_cons_of_mem _ h)).symm
    exact ⟨by rw [← B.right j,← (B.branch j).startU]; exact ne,
      by rw [← B.left j,← (B.branch j).startV]; exact hm.2⟩
  · have ne := (B.branch j).disjoint _ (List.mem_cons_of_mem _ h) _ List.mem_cons_self
    exact ⟨by rw [← B.right j,← (B.branch j).startU]; exact hm.2,
      by rw [← B.left j,← (B.branch j).startV]; exact ne⟩

variable [DecidableEq J] (q : State u v)

def entry (x : J × Bank) : Int :=
  if x = B.paths.r then q.portU.alpha
  else if x = B.paths.l then q.portV.alpha
  else sectorSize (S.join x)

def values (x : J × Bank) :=
  B.entry q x :: (B.branchAt x).tail.map (S.item x.1).2.angle

/-- At each parent pole start with the correct skeleton dart, rotate
the list at that dart and concatenate the incident blocks. -/
def At {p : PoleSpec (Dart E)} (a : PortRecord p) (x : J × Bank) :=
  ∃ ls rs, ls ++ rs ∈ B.vertices ∧ (rs ++ ls).head? = some x ∧
    (rs ++ ls).flatMap B.block = a.block ∧
    a.insideSectors = (((rs ++ ls).flatMap (B.values q)).drop 1).map Int.toNat

def AngularRows (A : Layout D K E) (r : D → Option Letter) :=
  ∀ xs ∈ B.vertices,
    (xs.flatMap B.block).Perm q.portU.block ∨
    (xs.flatMap B.block).Perm q.portV.block ∨
    ∃ ds ∈ A.vertices, (xs.flatMap (B.values q)).Perm (ds.map (sectorSize ∘ r))

variable [DecidableEq E]

theorem angle_entry (x : J × Bank) :
    S.angle B.paths q (B.branchAt x).d = B.entry q x := by
  have eq (y : J × Bank) : (S.route x).start = (S.route y).start ↔ x = y :=
    ⟨S.start_injective x y,fun h => h ▸ rfl⟩
  rw [B.first,angle,entry]
  simp only [Seam.left,Seam.right,path,eq,S.at_start]

theorem values_eq (x : J × Bank) :
    (B.block x).map (S.angle B.paths q) = B.values q x := by
  rw [block,Series.Branch.darts,List.map_cons,B.angle_entry,values]
  apply congrArg (List.cons _)
  exact List.map_congr_left (fun _ hd => S.old_angle B.paths q x.1
    (B.tail x hd).1 (B.tail x hd).2.1 (B.tail x hd).2.2)

theorem all_values (xs : List (J × Bank)) :
    (xs.flatMap B.block).map (S.angle B.paths q) = xs.flatMap (B.values q) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.map_append,B.values_eq,ih,List.flatMap_cons]

variable {B q} {A : Layout D K E} {r : D → Option Letter}

theorem At.spec {p : PoleSpec (Dart E)} {a : PortRecord p} {x}
    (h : B.At q a x) :
    PoleOrder B.graph (S.route x).start a.block ∧ S.Inside B.paths q a := by
  obtain ⟨ls,rs,mem,head,blockEq,eq⟩ := h
  refine ⟨⟨?_,ls.flatMap B.block,rs.flatMap B.block,?_,?_⟩,?_⟩
  · obtain ⟨tail,ht⟩ := List.head?_eq_some_iff.mp head
    rw [← blockEq,ht,List.flatMap_cons,block,Series.Branch.darts,B.first]
    rfl
  · rw [← List.flatMap_append]
    exact List.mem_append_left _ (List.mem_map_of_mem mem)
  · rw [← List.flatMap_append,blockEq]
  · rw [Inside,eq,← B.all_values,blockEq,← List.map_drop,List.map_map]
    rfl

theorem AngularRows.vertex (h : B.AngularRows q A r)
    {ds} (hd : ds ∈ B.graph.vertices) : S.Vertex B.paths A q r ds := by
  rcases List.mem_append.mp hd with hm | hm
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hm
    right
    rw [B.all_values]
    exact h _ hx
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
    have old := (B.branch j).U.split.mem_iff.mpr (List.mem_cons_of_mem _
      ((B.branch j).split.mem_iff.mpr (List.mem_cons_of_mem _ hj)))
    refine .inl ⟨j,old,?_,?_⟩
    · rw [← B.right j,← (B.branch j).startU]
      exact fun m => ((B.branch j).other hj m).1 rfl
    · rw [← B.left j,← (B.branch j).startV]
      exact fun m => ((B.branch j).other hj m).2 rfl

end Skeleton
end ConvexOrthogonal.Oracle.Seam
