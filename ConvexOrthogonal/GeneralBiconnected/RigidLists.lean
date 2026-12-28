import ConvexOrthogonal.GeneralBiconnected.OracleRegular

/-! §§5.3 and 5.6. A purely combinatorial version of a seam.
The child data are parallel branches and need not admit any
orthogonal assignment. This is necessary to compute vertex orders
even for expansions with an empty state table. -/
namespace ConvexOrthogonal.Oracle
open Seam
variable {J E : Type}

structure Patch (J E : Type) where
  keys : List J
  item : J → (Σ G : Plane E, Parallel.Branch G)
  owner : E → J
  home : ∀ j, ∀ e ∈ (item j).1.edges, owner e = j

namespace Patch
variable {G : Plane E} {S : Patch J E}

theorem cut_of (c : Parallel.Branch G) : G.outer = c.right.darts ++ c.left.darts := by
  rw [← c.rightU,← c.leftU]
  exact c.U.cut

section
variable (S : Patch J E)

def edges := S.keys.flatMap (fun j => (S.item j).1.edges)

def route (x : J × Bank) : Side E :=
  match x.2 with
  | .left => (S.item x.1).2.left
  | .right => (S.item x.1).2.right

def walk (l : List (J × Bank)) := l.flatMap (fun x => (S.route x).darts)

def path (x : J × Bank) (xs : List (J × Bank)) : Side E :=
  ⟨(S.route x).start,(S.route x).rest ++ S.walk xs⟩

@[simp] theorem path_darts (x : J × Bank) (xs : List (J × Bank)) :
    (S.path x xs).darts = S.walk (x :: xs) := rfl

def left (P : Routes J) := S.path P.l P.ls
def right (P : Routes J) := S.path P.r P.rs

theorem route_darts (x : J × Bank) :
    (S.route x).darts ⊆ (S.item x.1).1.outer := by
  rw [cut_of (S.item x.1).2]
  rcases x with ⟨_,_|_⟩
  · exact List.subset_append_right _ _
  · exact List.subset_append_left _ _

theorem edge_of_dart (j : J) {d : Dart E}
    (h : d ∈ (S.item j).1.outer ++ (S.item j).1.inner.flatten) :
    S.owner d.1 = j := by
  apply S.home
  apply (Plane.mem_darts _ _).mp
  apply (S.item j).2.U.partition.walks.mem_iff.mp
  rwa [List.flatten_cons]

theorem route_owner (x : J × Bank) {d : Dart E} (h : d ∈ (S.route x).darts) :
    S.owner d.1 = x.1 :=
  S.edge_of_dart _ (List.mem_append_left _ (S.route_darts x h))

end

structure Skeleton (S : Patch J E) where
  paths : Routes J
  vertices : List (List (J × Bank))
  inner : List (List (J × Bank))
  nodup : S.keys.Nodup
  atVertices : vertices.flatten.Perm (incidences S.keys)
  onWalks : (paths.outer :: inner).flatten.Perm (incidences S.keys)
  euler : vertices.length + inner.length = S.keys.length + 1

namespace Skeleton
variable (B : Skeleton S)

def branch (_ : Skeleton S) (j : J) := (S.item j).2

theorem left (j : J) : (B.branch j).left = (S.item j).2.left := rfl
theorem right (j : J) : (B.branch j).right = (S.item j).2.right := rfl

def branchAt (x : J × Bank) : Series.Branch (S.item x.1).1 :=
  match x.2 with
  | .left => (B.branch x.1).V
  | .right => (B.branch x.1).U

def block (x : J × Bank) := (B.branchAt x).darts

theorem first (x : J × Bank) : (B.branchAt x).d = (S.route x).start := by
  rcases x with ⟨j,_|_⟩
  · exact (B.branch j).startV.trans (congrArg Side.start (B.left j))
  · exact (B.branch j).startU.trans (congrArg Side.start (B.right j))

def graph : Plane E where
  edges := S.edges
  vertices := B.vertices.map (List.flatMap B.block) ++
    S.keys.flatMap (fun j => (B.branch j).others)
  outer := S.walk B.paths.outer
  inner := B.inner.map S.walk ++ S.keys.flatMap (fun j => (S.item j).1.inner)

theorem cut : B.graph.outer = (S.right B.paths).darts ++ (S.left B.paths).darts := by
  rw [graph,Patch.right,Patch.left,path_darts,path_darts,Routes.outer,walk,List.flatMap_append]
  rfl

include B in
theorem edges_unique : S.edges.Nodup := by
  unfold edges
  suffices ∀ ks : List J, ks.Nodup → (ks.flatMap (fun j => (S.item j).1.edges)).Nodup from
    this _ B.nodup
  intro js nd
  induction js with
  | nil => exact List.nodup_nil
  | cons j ks ih =>
    obtain ⟨out,tail⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons]
    refine List.nodup_append.mpr ⟨(S.item j).2.U.partition.unique,ih tail,?_⟩
    intro e he e' he' eq
    obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp he'
    subst e'
    exact out (((S.home k _ h).symm.trans (S.home j _ he)) ▸ hk)

private theorem flat_join {X Y : Type} (ls : List (List X)) (f : X → List Y) :
    (ls.map (List.flatMap f)).flatten = ls.flatten.flatMap f := by
  induction ls with
  | nil => rfl
  | cons x ls ih => rw [List.map_cons,List.flatten_cons,List.flatten_cons,List.flatMap_append,ih]

private theorem regroup (f : J × Bank → List (Dart E)) (g : J → List (List (Dart E)))
    (h : ∀ j, (f (j,Bank.right) ++ f (j,Bank.left) ++ (g j).flatten).Perm
      (Plane.darts (S.item j).1.edges))
    (ls : List (List (J × Bank))) (p : ls.flatten.Perm (incidences S.keys)) :
    ((ls.map (List.flatMap f) ++ S.keys.flatMap g).flatten).Perm (Plane.darts S.edges) := by
  rw [List.flatten_append,flat_join]
  apply ((p.flatMap_right f).append_right _).trans
  unfold edges
  clear p
  induction S.keys with
  | nil => exact .refl _
  | cons j ks ih =>
    let t := (incidences ks).flatMap f
    let a := f (j,Bank.right) ++ f (j,Bank.left)
    let b := (g j).flatten
    let c := (ks.flatMap g).flatten
    have swap : (a ++ t ++ (b ++ c)).Perm (a ++ b ++ (t ++ c)) := by
      simpa only [List.append_assoc] using
        (((List.perm_append_comm (l₁:=t) (l₂:=b)).append_right c).append_left a)
    have step := swap.trans ((h j).append ih)
    simpa only [incidences,List.flatMap_cons,List.flatMap_append,List.flatMap_nil,
      List.append_nil,List.flatten_append,List.append_assoc,Plane.darts,a,b,c,t] using step

theorem partitions : B.graph.Partitions := by
  refine ⟨B.edges_unique,regroup B.block (fun j => (B.branch j).others)
    (fun j => (B.branch j).vertices) B.vertices B.atVertices,?_⟩
  have per (j) : ((S.route (j,.right)).darts ++ (S.route (j,.left)).darts ++
      (S.item j).1.inner.flatten).Perm (Plane.darts (S.item j).1.edges) := by
    have h := (S.item j).2.U.partition.walks
    rw [List.flatten_cons,(cut_of (S.item j).2)] at h
    exact h
  exact regroup (fun x => (S.route x).darts) (fun j => (S.item j).1.inner) per
    (B.paths.outer :: B.inner) B.onWalks

theorem euler_graph :
    B.graph.vertices.length + B.graph.inner.length = B.graph.edges.length + 1 := by
  have one (j) : (B.branch j).others.length + (S.item j).1.inner.length + 1 =
      (S.item j).1.edges.length := by
    have h := (S.item j).2.U.euler
    have l := (B.branch j).U.split.length_eq
    have k := (B.branch j).split.length_eq
    rw [List.length_cons] at l k
    omega
  have sum (ks : List J) : (ks.flatMap (fun j => (B.branch j).others)).length +
      (ks.flatMap (fun j => (S.item j).1.inner)).length + ks.length =
        (ks.flatMap (fun j => (S.item j).1.edges)).length := by
    induction ks with
    | nil => rfl
    | cons j ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have := one j
      omega
  have := sum S.keys
  have := B.euler
  simp only [graph,List.length_append,List.length_map,edges]
  omega

end Skeleton
end Patch
end ConvexOrthogonal.Oracle
