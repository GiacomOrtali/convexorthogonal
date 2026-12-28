import ConvexOrthogonal.GeneralBiconnected.OracleAssembly
import ConvexOrthogonal.SeriesParallel.ParallelFaces

/-! §5.3, rigid skeleton expansion. Each child contributes two ordered
pole blocks, all its other vertices, its inner faces, and two exposed
sides. The only partition and Euler hypotheses are on the skeleton
after deletion of its reference edge. -/
namespace ConvexOrthogonal.Oracle.Seam
variable {J E : Type} {S : Seam J E}

def incidences (ks : List J) := ks.flatMap fun j => [(j,Bank.right),(j,Bank.left)]
def Routes.outer (P : Routes J) := (P.r :: P.rs) ++ (P.l :: P.ls)

structure Skeleton (S : Seam J E) where
  branch : ∀ j, Parallel.Branch (S.item j).1
  left : ∀ j, (branch j).left = (S.item j).2.left
  right : ∀ j, (branch j).right = (S.item j).2.right
  paths : Routes J
  vertices : List (List (J × Bank))
  inner : List (List (J × Bank))
  nodup : S.keys.Nodup
  atVertices : vertices.flatten.Perm (incidences S.keys)
  onWalks : (paths.outer :: inner).flatten.Perm (incidences S.keys)
  euler : vertices.length + inner.length = S.keys.length + 1

theorem ports {i : Item E} {u v : PoleSpec (Dart E)} {s : State u v}
    (hs : i.2.HasState s) (reg : Parallel.RegularSides i.2 s.portU s.portV) :
    ∃ b : Parallel.Branch i.1, b.left = i.2.left ∧ b.right = i.2.right ∧
      b.U.darts = s.portU.block ∧ b.V.darts = s.portV.block := by
  obtain ⟨c⟩ := Parallel.child_exists hs.2.2.2.1 hs.2.2.2.2
    (reg.left_end _ List.mem_cons_self)
  exact ⟨c.branch,rfl,rfl,c.dartsU,c.dartsV⟩

namespace Skeleton
variable (B : Skeleton S)

def branchAt (x : J × Bank) : Series.Branch (S.item x.1).1 :=
  match x.2 with
  | .left => (B.branch x.1).V
  | .right => (B.branch x.1).U

def block (x : J × Bank) := (B.branchAt x).darts

def graph : Plane E where
  edges := S.edges
  vertices := B.vertices.map (List.flatMap B.block) ++
    S.keys.flatMap (fun j => (B.branch j).others)
  outer := S.walk B.paths.outer
  inner := B.inner.map S.walk ++ S.keys.flatMap (fun j => (S.item j).1.inner)

theorem cut : B.graph.outer = (S.right B.paths).darts ++ (S.left B.paths).darts := by
  rw [graph,Seam.right,Seam.left,path_darts,path_darts,Routes.outer,walk,List.flatMap_append]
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
    refine List.nodup_append.mpr ⟨(S.item j).2.partition.unique,ih tail,?_⟩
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
    have h := (S.item j).2.partition.walks
    rw [List.flatten_cons,(S.item j).2.cut] at h
    exact h
  exact regroup (fun x => (S.route x).darts) (fun j => (S.item j).1.inner) per
    (B.paths.outer :: B.inner) B.onWalks

theorem euler_graph :
    B.graph.vertices.length + B.graph.inner.length = B.graph.edges.length + 1 := by
  have one (j) : (B.branch j).others.length + (S.item j).1.inner.length + 1 =
      (S.item j).1.edges.length := by
    have h := (S.item j).2.euler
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
end ConvexOrthogonal.Oracle.Seam
