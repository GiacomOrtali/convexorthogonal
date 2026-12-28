import ConvexOrthogonal.GeneralBiconnected.RigidSameCut
import ConvexOrthogonal.GeneralBiconnected.OracleTemplates

/-! §5.3 and §5.6. A lens or chain may restore a plane with different
cyclic representatives from those of the child region. The named
dart blocks of the two marked sides are nevertheless identical.
We transfer the parent's assignment to the actual regional expansion
of the skeleton without changing either word or the cost. -/
namespace ConvexOrthogonal
namespace Oracle.Component
variable {E D K : Type} {A : Layout D K E} {m : Component D K E} {i : Item E}
    {P : Region E}

def Represents (m : Component D K E) (A : Layout D K E) (P : Region E) : Prop :=
  match m with
  | .frozen k => (A.child k).family = P.items
  | .chain x => ∃ H, SameCut x.path.graph H ∧ P H x.path.left x.path.right
  | .lens x => Region.Includes P (Lens.Embedding.systems x.graph) x.u x.v

theorem Represents.includes (link : m.Represents A P) (h : m.Installed A i) :
    ∃ H, SameCut i.1 H ∧ P H i.2.left i.2.right := by
  have pos := h.positioned
  have mem := h.member
  cases m with
  | frozen k =>
    rw [belongs,link] at mem
    exact ⟨i.1,⟨i.2.partition,i.2.partition,.refl _,.refl _,.refl _,rfl⟩,mem⟩
  | chain x =>
    obtain ⟨H,same,hp⟩ := link
    exact ⟨H,by rw [mem.1]; exact same,by rw [mem.2.1,mem.2.2]; exact hp⟩
  | lens x =>
    obtain ⟨s,hs,_⟩ := pos
    exact link i.1 _ _ mem (Region.marking hs)

theorem Represents.branch (link : m.Represents A P) (h : m.Installed A i) :
    ∃ y : Σ H : Plane E, Parallel.Branch H, SameCut i.1 y.1 ∧
      i.2.left = y.2.left ∧ i.2.right = y.2.right ∧ P y.1 y.2.left y.2.right := by
  obtain ⟨H,same,member⟩ := link.includes h
  obtain ⟨c,l,r⟩ := Plane.branch_exists same.target (same.euler i.2.euler)
    (same.outer.symm.trans i.2.cut) (same.regular h.regular)
  exact ⟨⟨H,c⟩,same,l.symm,r.symm,by rw [l,r]; exact member⟩

end Oracle.Component

namespace SPQR.RStep
open Oracle
variable {N E V J C K : Type} {D : Data N E V} {d : Direction D.tree}
    {S : Seam J E} {B : Bundle J C K E} {A : Oracle.Layout C K E} {W : Wiring B A}
    {R : RStep D d J} {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {q : State u v}
    {r : C → Option Letter} {z : K → Item E} {pin : C → Option Int}

structure Matches (R : RStep D d J) (W : Wiring B A) (F : Wire D → Region E) : Prop where
  keys : B.keys = R.order.keys
  paths : W.paths = R.order.paths
  vertices : W.vertices = R.order.rotations
  inner : W.inner = R.order.inner
  child : ∀ j, (B.model j).Represents A (F (R.wire j))

def parts (T : S.Skeleton) : Parts J E where
  item j := ⟨(S.item j).1,T.branch j⟩
  owner := S.owner
  home := S.home

theorem Matches.identify (matchR : R.Matches W F) {T : S.Skeleton}
    (exp : W.Expands T) (keys : S.keys = B.keys) :
    T.graph = (R.expand (parts T)).graph ∧
    S.left T.paths = R.left (parts T) ∧ S.right T.paths = R.right (parts T) := by
  have route : S.route = (R.patch (parts T)).route := by
    funext x
    rcases x with ⟨j,_|_⟩
    · exact (T.left j).symm
    · exact (T.right j).symm
  have walk : S.walk = (R.patch (parts T)).walk := by
    unfold Seam.walk Patch.walk
    rw [route]
  have path := exp.paths.trans matchR.paths
  refine ⟨?_,?_,?_⟩
  · rw [Seam.Skeleton.graph,Seam.edges,keys,matchR.keys,exp.vertices,matchR.vertices,
      path,walk,exp.inner,matchR.inner]
    rfl
  · rw [Seam.left,Seam.path,path,walk,route]; rfl
  · rw [Seam.right,Seam.path,path,walk,route]; rfl

theorem Matches.replace (matchR : R.Matches W F) {T : S.Skeleton}
    (exp : W.Expands T) (real : B.Real S A r z) :
    ∃ G, SameCut T.graph G ∧ R.region F G (S.left T.paths) (S.right T.paths) := by
  obtain ⟨ys,hy⟩ := Classical.axiomOfChoice fun j =>
    (matchR.child j).branch (real.installed j)
  let Y : Parts J E := {
    item := ys
    owner := S.owner
    home := fun j e he => S.home j e ((hy j).1.edges.mem_iff.mpr he) }
  have same : Same (parts T) Y := ⟨fun j => (hy j).1,
    fun j => (T.left j).trans (hy j).2.1,fun j => (T.right j).trans (hy j).2.2.1⟩
  obtain ⟨eqG,eqL,eqR⟩ := matchR.identify exp real.keys
  obtain ⟨sameG,l,h⟩ := R.substitute same
  exact ⟨_,eqG.symm ▸ sameG,Y,(fun j => (hy j).2.2.2),rfl,eqL.trans l,eqR.trans h⟩

variable [DecidableEq E] [DecidableEq J]

theorem Matches.glues (matchR : R.Matches W F) (idx : B.Indexed A q)
    (marks : W.Matched q pin) : A.Glues q (R.region F) := by
  intro r z s records hl hr
  have ok : A.Local q r z s := ⟨records,hl,hr⟩
  obtain ⟨S,real,cost⟩ := Bundle.restore idx ok
  obtain ⟨T,exp⟩ := W.expand idx real
  have build := exp.assembly real marks ok
  obtain ⟨G,same,mem⟩ := matchR.replace exp real
  let p := build.build records hl hr
  have ports : Oracle.Ports q ⟨T.graph,p⟩ := build.ports records hl hr
  refine ⟨⟨G,same.copy p⟩,mem,⟨ports.1,?_,?_⟩,build.corresponds records hl hr,?_⟩
  · obtain ⟨xs,o,h⟩ := ports.2.1
    exact ⟨xs,same.order o,h⟩
  · obtain ⟨xs,o,h⟩ := ports.2.2
    exact ⟨xs,same.order o,h⟩
  · change G.cost S.shape = _
    rw [← same.cost]
    exact (S.cost build.edges).trans cost

end SPQR.RStep
end ConvexOrthogonal
