import ConvexOrthogonal.GeneralBiconnected.OracleBundle
import ConvexOrthogonal.GeneralBiconnected.OracleSkeletonSlots

/-! §5.3, rigid skeleton. The port blocks of a frozen child are fixed.
The inside angles of a lens are independent of its realized dart
order. We extract the two child branches from the actual witnesses,
then form the required skeleton incidence lists. -/
namespace ConvexOrthogonal.Oracle
open PartialShape Seam
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {u v : PoleSpec (Dart E)} {q : State u v} {r : D → Option Letter}
  {z : K → Item E} {s : Requests A.child}

namespace Component

def inner (A : Layout D K E) : Component D K E → Bank → List Nat
  | .frozen k,.left => (A.child k).portV.insideSectors
  | .frozen k,.right => (A.child k).portU.insideSectors
  | .chain x,.left => x.portV.insideSectors
  | .chain x,.right => x.portU.insideSectors
  | .lens x,.left => x.portV.insideSectors
  | .lens x,.right => x.portU.insideSectors

/-- Only frozen children can be adjacent to a parent pole. -/
def fixedBlock (A : Layout D K E) : Component D K E → Bank → List (Dart E)
  | .frozen k,.left => (A.child k).portV.block
  | .frozen k,.right => (A.child k).portU.block
  | _,_ => []

def pole {G : Plane E} (c : Parallel.Branch G) : Bank → Series.Branch G
  | .left => c.V
  | .right => c.U

structure Uses (m : Component D K E) (A : Layout D K E) (i : Item E)
    (b : Parallel.Branch i.1) : Prop where
  left : b.left = i.2.left
  right : b.right = i.2.right
  tail : ∀ t, ((pole b t).tail.map i.2.angle) = (m.inner A t).map Nat.cast
  blocks : ∀ k, m = .frozen k → ∀ t, (pole b t).darts = m.fixedBlock A t

private theorem marked {i : Item E} {p : PoleSpec (Dart E)} {a : PortRecord p}
    {d} (ha : i.2.MatchesAt d a) {b : Series.Branch i.1} (hb : b.darts = a.block) :
    b.tail.map i.2.angle = a.insideSectors.map Nat.cast := by
  rw [ha.spec.2.1,← hb,Series.Branch.darts,List.drop_succ_cons,List.drop_zero,
    PartialShape.angles,List.map_map]
  apply List.map_congr_left
  intro x hx
  have := i.2.sizes x ((Plane.mem_darts _ _).mpr (b.tail_fact hx).1)
  simp only [Function.comp_apply]
  omega

theorem Installed.branch {m : Component D K E} {i : Item E} (h : m.Installed A i) :
    ∃ b, m.Uses A i b := by
  have hs := h.positioned
  cases m with
  | frozen k =>
    obtain ⟨t,ht,hu,hv,_⟩ := hs
    obtain ⟨b,l,r,du,dv⟩ := Seam.ports ht (h.regular.sides ht.2.2.2.1 ht.2.2.2.2)
    refine ⟨b,l,r,?_,?_⟩
    · intro w
      cases w
      · rw [inner,← hv]; exact marked ht.2.2.2.2 dv
      · rw [inner,← hu]; exact marked ht.2.2.2.1 du
    · intro j _ w
      cases w
      · rw [fixedBlock,← hv]; exact dv
      · rw [fixedBlock,← hu]; exact du
  | chain x =>
    obtain ⟨t,ht,hu,hv,_⟩ := hs
    obtain ⟨b,l,r,du,dv⟩ := Seam.ports ht (h.regular.sides ht.2.2.2.1 ht.2.2.2.2)
    refine ⟨b,l,r,?_,by intros; contradiction⟩
    intro w
    cases w
    · rw [inner,← hv]; exact marked ht.2.2.2.2 dv
    · rw [inner,← hu]; exact marked ht.2.2.2.1 du
  | lens x =>
    obtain ⟨t,ht,_,_,_⟩ := hs
    obtain ⟨b,l,r,du,dv⟩ := Seam.ports ht (h.regular.sides ht.2.2.2.1 ht.2.2.2.2)
    refine ⟨b,l,r,?_,by intros; contradiction⟩
    intro w
    cases w
    · rw [inner,← x.iv.inside x.hv t.portV x.portV]; exact marked ht.2.2.2.2 dv
    · rw [inner,← x.iu.inside x.hu t.portU x.portU]; exact marked ht.2.2.2.1 du

end Component

structure Wiring (B : Bundle J D K E) (A : Layout D K E) where
  paths : Routes J
  vertices : List (List (J × Bank))
  inner : List (List (J × Bank))
  atVertices : vertices.flatten.Perm (incidences B.keys)
  onWalks : (paths.outer :: inner).flatten.Perm (incidences B.keys)
  euler : vertices.length + inner.length = B.keys.length + 1
  left : B.sites.path paths.l paths.ls = A.left
  right : B.sites.path paths.r paths.rs = A.right
  faces : ∀ xs ∈ inner, B.sites.cycle xs ∈ A.inner

namespace Wiring
variable (W : Wiring B A)

structure Expands (W : Wiring B A) (T : S.Skeleton) : Prop where
  paths : T.paths = W.paths
  vertices : T.vertices = W.vertices
  inner : T.inner = W.inner
  children : ∀ j, (B.model j).Uses A (S.item j) (T.branch j)

theorem expand (idx : B.Indexed A q) (real : B.Real S A r z) :
    ∃ T : S.Skeleton, W.Expands T := by
  obtain ⟨b,hb⟩ := Classical.axiomOfChoice (fun j => (real.installed j).branch)
  let T : S.Skeleton := {
    branch := b, left := fun j => (hb j).left, right := fun j => (hb j).right
    paths := W.paths, vertices := W.vertices, inner := W.inner
    nodup := by rw [real.keys]; exact idx.unique
    atVertices := by rw [real.keys]; exact W.atVertices
    onWalks := by rw [real.keys]; exact W.onWalks
    euler := by rw [real.keys]; exact W.euler }
  exact ⟨T,rfl,rfl,rfl,hb⟩

variable {W} {T : S.Skeleton}
theorem Expands.face (h : W.Expands T) (real : B.Real S A r z)
    {ds} (hd : ds ∈ T.graph.inner) : S.Face A r z ds := by
  rcases List.mem_append.mp hd with mem | mem
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp mem
    rw [h.inner] at hx
    exact .inr ⟨xs,_,W.faces xs hx,rfl,real.sites.cycle (real.joins xs)⟩
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp mem
    exact .inl ⟨j,hj⟩

theorem Expands.left (h : W.Expands T) (real : B.Real S A r z) :
    SameInContext (S.openWord T.paths.l T.paths.ls) (A.leftWord r z) := by
  rw [h.paths]
  have e := real.sites.path W.paths.l (real.joins W.paths.ls)
  rw [W.left] at e
  exact e

theorem Expands.right (h : W.Expands T) (real : B.Real S A r z) :
    SameInContext (S.openWord T.paths.r T.paths.rs) (A.rightWord r z) := by
  rw [h.paths]
  have e := real.sites.path W.paths.r (real.joins W.paths.rs)
  rw [W.right] at e
  exact e

end Wiring
end ConvexOrthogonal.Oracle
