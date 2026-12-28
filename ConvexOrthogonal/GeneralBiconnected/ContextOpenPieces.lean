import ConvexOrthogonal.GeneralBiconnected.ContextOpenBlocks

/-! §4.1 le:21(b). Decomposition of an open disk. Here the two
outer paths are separate rows, with fixed initial darts. -/
namespace ConvexOrthogonal.Oracle.Seam.OpenDisk
open Plane SPQR
variable {E J : Type} {p : Item E} {S : Seam J E}

structure Pieces (p : Item E) (S : Seam J E) where
  arm : ∀ j, Parallel.Branch (S.item j).1
  left : ∀ j, (arm j).left = (S.item j).2.left
  right : ∀ j, (arm j).right = (S.item j).2.right
  all : ∀ j, j ∈ S.keys
  nd : S.keys.Nodup
  edges : S.edges.Perm p.1.edges
  order : ∀ j, (S.item j).1.FollowsRotation
  copied : ∀ j, Inherits p (S.item j)

def inside (S : Seam J E) := S.keys.flatMap (fun j => (S.item j).1.inner)
def rows (p : Item E) := p.2.right.darts :: p.2.left.darts :: p.1.inner

theorem partition (p : Item E) : (rows p).flatten.Perm (darts p.1.edges) := by
  have t := p.2.partition.walks
  rw [List.flatten_cons,p.2.cut,List.append_assoc] at t
  exact t

theorem unique (p : Item E) : (rows p).flatten.Nodup :=
  (partition p).symm.nodup (darts_nodup _ p.2.partition.unique)

namespace Pieces
variable (A : Pieces p S)

def star (x : J × Bank) : List (Dart E) :=
  match x.2 with
  | .left => (A.arm x.1).V.darts
  | .right => (A.arm x.1).U.darts

def hidden := S.keys.flatMap (fun j => (A.arm j).others)

include A in
theorem cover (x : J × Bank) : x ∈ incidences S.keys := by
  rcases x with ⟨j,b⟩
  exact List.mem_flatMap.mpr ⟨j,A.all j,by cases b <;> simp⟩

theorem paths (j : J) : p.1.Carried (S.item j).1 (A.arm j).left (A.arm j).right := by
  rw [A.left,A.right]
  exact carried (A.copied j)

theorem hidden_ne (l) (hl : l ∈ A.hidden) : l ≠ [] := by
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hl
  have v := (S.item j).2.sectors l
    ((A.arm j).U.split.mem_iff.mpr (List.mem_cons_of_mem _
      ((A.arm j).split.mem_iff.mpr (List.mem_cons_of_mem _ m))))
  rintro rfl
  simp at v

theorem faces_ne (l) (hl : l ∈ inside S) : l ≠ [] := by
  obtain ⟨j,_,m⟩ := List.mem_flatMap.mp hl
  have v := (((S.item j).2.internal l m).2.1)
  rintro rfl
  change (0 : ℤ) = 4 at v
  contradiction

theorem stars (rot : p.1.FollowsRotation) :
    ∃ vs : List (List (J × Bank)), vs.flatten.Perm (incidences S.keys) ∧
      SameRows p.1.vertices (vs.map (List.flatMap A.star) ++ A.hidden) := by
  have h := grouping S A.star (fun j => (A.arm j).others) (fun j => (A.arm j).vertices)
  have t : (darts p.1.edges).Perm (darts S.edges) := A.edges.symm.flatMap_right _
  refine Packing.extract_with_hidden
    (p.2.partition.vertices.symm.nodup (darts_nodup _ p.2.partition.unique))
    (p.2.partition.vertices.trans (t.trans h)) A.hidden_ne ?_ A.cover ?_ ?_
  · intro l m
    obtain ⟨j,_,ml⟩ := List.mem_flatMap.mp m
    exact whole rot p.2.partition (A.copied j).edges _ (A.paths j) (A.order j) ml (A.hidden_ne _ m)
  · rintro ⟨j,b⟩; cases b <;> exact List.cons_ne_nil _ _
  · rintro ⟨j,b⟩
    have both := blocks rot p.2.partition (A.copied j).edges _ (A.paths j) (A.order j)
    cases b
    · exact both.2
    · exact both.1

theorem count :
    A.hidden.length + (inside S).length + S.keys.length =
      S.edges.length := by
  have one (j) : (A.arm j).others.length + (S.item j).1.inner.length + 1 =
      (S.item j).1.edges.length := by
    have e := (S.item j).2.euler
    have l := (A.arm j).U.split.length_eq
    have k := (A.arm j).split.length_eq
    rw [List.length_cons] at l k
    omega
  have sum (ks : List J) : (ks.flatMap (fun j => (A.arm j).others)).length +
      (ks.flatMap (fun j => (S.item j).1.inner)).length + ks.length =
        (ks.flatMap (fun j => (S.item j).1.edges)).length := by
    induction ks with
    | nil => rfl
    | cons j ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have := one j
      omega
  exact sum S.keys


include A

theorem along (x : J × Bank) : ∃ t, Segment p (S.route x) t := by
  rcases x with ⟨j,_|_⟩
  · exact ⟨_,(A.copied j).left⟩
  · exact ⟨_,(A.copied j).right⟩

theorem walks :
    ∃ ws : List (List (J × Bank)), ws.flatten.Perm (incidences S.keys) ∧
      SameRows (rows p) (ws.map S.walk ++ inside S) := by
  have per (j) : ((S.route (j,.right)).darts ++ (S.route (j,.left)).darts ++
      (S.item j).1.inner.flatten).Perm (darts (S.item j).1.edges) := by
    have h := (S.item j).2.partition.walks
    rw [List.flatten_cons,(S.item j).2.cut] at h
    exact h
  have h := grouping S (fun x => (S.route x).darts) (fun j => (S.item j).1.inner) per
  have t : (darts p.1.edges).Perm (darts S.edges) := A.edges.symm.flatMap_right _
  refine Packing.extract_with_hidden (unique p) ((partition p).trans (t.trans h))
    faces_ne ?_ A.cover ?_ ?_
  · intro l m
    obtain ⟨j,_,ml⟩ := List.mem_flatMap.mp m
    obtain ⟨w,mw,e⟩ := (A.copied j).inner _ ml
    exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ mw),e.symm⟩
  · intro x; exact List.cons_ne_nil _ _
  intro x
  obtain ⟨_,seg⟩ := A.along x
  rcases seg with ⟨_,m⟩ | ⟨_,m⟩ | ⟨_,w,m,l,r,k⟩
  · exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,[],_,rfl,by rw [List.append_nil]; exact m⟩
  · exact ⟨_,List.mem_cons_self,[],_,rfl,by rw [List.append_nil]; exact m⟩
  obtain ⟨a,b,rfl,rfl⟩ := Outer.split_rotation r
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m),a,b,rfl,k⟩

end Pieces
end ConvexOrthogonal.Oracle.Seam.OpenDisk
