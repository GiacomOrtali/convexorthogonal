import ConvexOrthogonal.GeneralBiconnected.ContextAtoms

/-! §4 le:21(b). The pieces of a disk context are one marked
expansion and one piece for each remaining real edge. The key
`none` denotes the marked expansion. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane
variable {E : Type} {G : Plane E} {s : Shape E} {i : Item E}

structure Disk (G : Plane E) (i : Item E) where
  cut : Parallel.Branch i.1
  left : cut.left = i.2.left
  right : cut.right = i.2.right
  order : i.1.FollowsRotation
  carry : G.Carried i.1 i.2.left i.2.right

namespace Disk
variable (A : Disk G i) (D : Drawing G s) [DecidableEq E]

abbrev Other (i : Item E) := {e : E // e ∉ i.1.edges}
abbrev Key (i : Item E) := Option (Other i)

def rest (G : Plane E) (i : Item E) : List (Other i) :=
  (G.edges.filter (fun e => decide (e ∉ i.1.edges))).attachWith _
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)

def names (G : Plane E) (i : Item E) : List (Key i) := none :: (rest G i).map some

def owner (i : Item E) (e : E) : Key i :=
  if h : e ∈ i.1.edges then none else some ⟨e,h⟩

noncomputable def piece (D : Drawing G s) (i : Item E) : Key i → Item E
  | none => i
  | some e => ⟨_,D.atom (e.1,false)⟩

noncomputable def pieces (D : Drawing G s) (i : Item E) : Seam (Key i) E where
  keys := names G i
  item := piece D i
  owner := owner i
  join := fun z => s.sector (match z.2 with
    | .left => (piece D i z.1).2.left.start
    | .right => (piece D i z.1).2.right.start)
  home := by
    intro k e m
    cases k with
    | none => exact dite_eq_left m
    | some a =>
      obtain rfl : e = a.1 := List.mem_singleton.mp m
      exact dite_eq_right a.2

omit [DecidableEq E] in
noncomputable def arm (A : Disk G i) (D : Drawing G s) :
    ∀ j : Key i, Parallel.Branch (piece D i j).1
  | none => A.cut
  | some e => Drawing.atomBranch (e.1,false)

omit [DecidableEq E] in
theorem arm_left (j : Key i) : (A.arm D j).left = (piece D i j).2.left := by
  cases j
  · exact A.left
  rfl

omit [DecidableEq E] in
theorem arm_right (j : Key i) : (A.arm D j).right = (piece D i j).2.right := by
  cases j
  · exact A.right
  rfl

include A in
theorem orders (j : Key i) : ((pieces D i).item j).1.FollowsRotation := by
  cases j with
  | none => exact A.order
  | some e => exact Q.follows _

theorem all (j : Key i) : j ∈ (pieces D i).keys := by
  cases j with
  | none => exact List.mem_cons_self
  | some e =>
    apply List.mem_cons_of_mem
    apply List.mem_map_of_mem
    rw [rest,List.mem_attachWith,List.mem_filter]
    exact ⟨D.complete _,decide_eq_true e.2⟩

theorem names_nodup (i : Item E) : (pieces D i).keys.Nodup := by
  have eq : (rest G i).map Subtype.val = G.edges.filter (fun e => decide (e ∉ i.1.edges)) :=
    List.attachWith_map_subtype_val _
  have n : (rest G i).Nodup := List.Nodup.of_map _ (eq.symm ▸ D.part.unique.filter _)
  exact List.nodup_cons.mpr ⟨by simp,n.map (fun _ _ h => Option.some.inj h)⟩

theorem edges (i : Item E) : (pieces D i).edges.Perm G.edges := by
  let S := pieces D i
  have nd : S.edges.Nodup := by
    unfold Seam.edges
    suffices ∀ js : List (Key i), js.Nodup → (js.flatMap (fun j => (S.item j).1.edges)).Nodup
      from this _ (names_nodup D i)
    intro js h
    induction js with
    | nil => exact List.nodup_nil
    | cons j js ih =>
      obtain ⟨out,n⟩ := List.nodup_cons.mp h
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨(S.item j).2.partition.unique,ih n,?_⟩
      intro e he _ m rfl
      obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp m
      exact out (((S.home k _ h).symm.trans (S.home j _ he)) ▸ hk)
  apply (List.perm_ext_iff_of_nodup nd D.part.unique).mpr
  intro e
  refine ⟨fun _ => D.complete _,fun _ => ?_⟩
  by_cases h : e ∈ i.1.edges
  · exact List.mem_flatMap.mpr ⟨none,List.mem_cons_self,h⟩
  exact List.mem_flatMap.mpr ⟨some ⟨e,h⟩,all D _,List.mem_cons_self⟩

end Disk
end ConvexOrthogonal.Oracle.Seam
