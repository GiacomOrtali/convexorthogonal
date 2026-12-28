import ConvexOrthogonal.GeneralBiconnected.OracleRegular
import ConvexOrthogonal.GeneralBiconnected.OracleConnectivity
import ConvexOrthogonal.GeneralBiconnected.OracleGluing
import ConvexOrthogonal.GeneralBiconnected.OracleSplit

/-! §5.3. The family of marked planes obtained by expanding the
skeleton incidence lists. Neither assignment of angles nor a
feasible-state witness is required for membership in this family.
The assignment and all graph invariants are constructed from a
successful arrangement. -/
namespace ConvexOrthogonal.Oracle
open Seam PartialShape
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {T : S.Skeleton} {u v : PoleSpec (Dart E)} {q : State u v}
  {r : D → Option Letter} {z : K → Item E} {s : Requests A.child}
  {F : Region E} {pin : D → Option Int}

def Layout.Geometric (A : Layout D K E) :=
  ∀ k, ∃ P : Region E, (A.child k).family = P.items

theorem Component.Installed.stable {i : Item E} {m : Component D K E}
    (h : m.Installed A i) (geo : A.Geometric) (p : PartialShape i.1)
    (l : p.left = i.2.left) (r : p.right = i.2.right) :
    m.belongs A ⟨i.1,p⟩ := by
  have mem := h.member
  cases m with
  | frozen k =>
    obtain ⟨F,e⟩ := geo k
    rw [belongs,e,Region.items,l,r]
    rw [belongs,e] at mem
    exact mem
  | chain x => exact ⟨mem.1,l.trans mem.2.1,r.trans mem.2.2⟩
  | lens x =>
    exact ⟨mem.1,h.follows,h.connected,mem.2.2.2.1,by rw [l,r]; exact h.regular⟩

namespace Wiring

def Contact (W : Wiring B A) (i j : J) : Prop :=
  ∃ l ∈ W.vertices, ∃ a b, (i,a) ∈ l ∧ (j,b) ∈ l

structure Topology (W : Wiring B A) : Prop where
  rotation : Seam.Ordered W.vertices (W.paths.outer :: W.inner)
  simple : Seam.Simple W.vertices (W.paths.outer :: W.inner)
  connected : ∀ i ∈ B.keys, ∀ j ∈ B.keys, Relation.EqvGen W.Contact i j

def plane (W : Wiring B A) (P : Pieces B A) : Plane E where
  edges := B.keys.flatMap (fun j => (P j).graph.edges)
  vertices := W.vertices.map (List.flatMap (Pieces.block P)) ++
    B.keys.flatMap (fun j => (P j).branch.others)
  outer := Pieces.walk P W.paths.outer
  inner := W.inner.map (Pieces.walk P) ++ B.keys.flatMap (fun j => (P j).graph.inner)

def family (W : Wiring B A) : Region E := fun G l r =>
  (∃ P : Pieces B A, W.plane P = G ∧
    Pieces.walk P (W.paths.l :: W.paths.ls) = l.darts ∧
    Pieces.walk P (W.paths.r :: W.paths.rs) = r.darts) ∧
  G.Partitions ∧ G.outer = r.darts ++ l.darts ∧
  G.vertices.length + G.inner.length = G.edges.length + 1 ∧
  G.FollowsRotation ∧ G.DartConnected ∧ G.RegularBoundary l r

theorem split_of_mem {i : Item E} (mem : W.family.items i) :
    ∃ P, W.Split P i := by
  obtain ⟨P,e,l,r⟩ := mem.1
  exact ⟨P,List.Perm.of_eq (congrArg Plane.edges e),
    List.Perm.of_eq (congrArg Plane.vertices e),List.Perm.of_eq (congrArg Plane.inner e),l,r⟩

theorem Expands.member (h : W.Expands T) (real : B.Real S A r z)
    (top : W.Topology) (geo : A.Geometric) :
    W.family T.graph (S.left T.paths) (S.right T.paths) := by
  refine ⟨?_,T.partitions,T.cut,T.euler_graph,?_,?_,?_⟩
  · let P : Pieces B A := fun j => {
      graph := (S.item j).1, branch := T.branch j
      member := fun p l r => (real.installed j).stable geo p
        (l.trans (T.left j)) (r.trans (T.right j))
      regular := by rw [T.left,T.right]; exact (real.installed j).regular
      follows := (real.installed j).follows
      connected := (real.installed j).connected }
    have route : Pieces.route P = S.route := by
      funext x
      rcases x with ⟨j,_|_⟩
      · exact T.left j
      · exact T.right j
    have walk : Pieces.walk P = S.walk := by
      unfold Pieces.walk Seam.walk
      rw [route]
    refine ⟨P,?_,?_,?_⟩
    · rw [plane,Skeleton.graph,h.vertices,h.inner,h.paths,walk,Seam.edges,real.keys]
      rfl
    · rw [walk,h.paths]; rfl
    · rw [walk,h.paths]; rfl
  · exact T.follows (by rw [h.vertices,h.paths,h.inner]; exact top.rotation)
      (fun j => (real.installed j).follows)
  · apply T.connected (fun j _ => (real.installed j).connected)
    rw [real.keys]
    have eq : T.Contacts = W.Contact := by
      funext i j
      rw [Skeleton.Contacts,h.vertices]; rfl
    rw [eq]
    exact top.connected
  · exact T.regular (by rw [h.vertices,h.paths,h.inner]; exact top.simple)
      (fun j => (real.installed j).regular)

variable [DecidableEq J] [DecidableEq E]

theorem Topology.glues (top : W.Topology) (geo : A.Geometric) (idx : B.Indexed A q)
    (marks : W.Matched q pin) (includeF : ∀ G l r, W.family G l r → F G l r) :
    A.Glues q F := by
  apply Layout.Assembles.glues (J:=J)
  intro r z s rec hl hr
  have ok : A.Local q r z s := ⟨rec,hl,hr⟩
  obtain ⟨S,real,cost⟩ := Bundle.restore idx ok
  obtain ⟨T,expand⟩ := W.expand idx real
  exact ⟨S,T.paths,T.graph,expand.assembly real marks ok,
    includeF _ _ _ (expand.member real top geo),cost⟩

end Wiring
end ConvexOrthogonal.Oracle
