import ConvexOrthogonal.GeneralBiconnected.LensCoverage
import ConvexOrthogonal.PlaneGraphs.OuterRotation

/-! §5.3. Regression test for the representation of marked embeddings.

Remove edge 0--1 from the cube on {0,...,7}, with neighbours ordered
by toggling bits 1,2,4, always in that order. This particular rotation
has three real faces on eight vertices and eleven edges. Two spurious
empty rows fool a numerical Euler test. Both outer paths and all
nonempty inner faces still satisfy the individual simplicity checks.
Thus the Marking.nonempty field matters. This is a defect of an earlier
list encoding, not a counterexample to the paper. -/
namespace ConvexOrthogonal.EmptyFaceCounterexample
open PartialShape Plane
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192

/-- Edges numbered 02,04,13,15,23,26,37,45,46,57,67. The first
dart points from the lower numbered endpoint to the higher one. -/
def f (e : Nat) : Dart Nat := (e,false)
def b (e : Nat) : Dart Nat := (e,true)

def U : PoleSpec (Dart Nat) := ⟨[f 0,f 1],[f 11,f 12],by decide,by decide,by decide⟩
def V : PoleSpec (Dart Nat) := ⟨[f 2,f 3],[b 11,b 12],by decide,by decide,by decide⟩
def right : Side Nat := ⟨f 0,[f 5,f 10,b 9,b 3]⟩
def left : Side Nat := ⟨f 2,[f 6,b 10,b 8,b 1]⟩

def G : Plane Nat where
  edges := List.range 11
  vertices := [U.inside,V.inside,[f 4,b 0,f 5],[b 4,b 2,f 6],
    [f 7,f 8,b 1],[b 7,f 9,b 3],[f 10,b 8,b 5],[b 10,b 9,b 6]]
  outer := right.darts ++ left.darts
  inner := [[f 1,f 7,f 9,b 6,b 4,b 0],[f 3,b 7,f 8,b 5,f 4,b 2],[],[]]

theorem partition : G.Partitions := ⟨by decide,by decide,by decide⟩

private def turn (x : Dart Nat) : Dart Nat :=
  let ls := if x.2 then [f 5,f 7,f 6,b 7,b 2,f 10,b 10,f 9,b 5,b 6,b 9]
    else [f 1,f 0,f 3,f 2,b 0,f 4,b 4,f 8,b 1,b 3,b 8]
  ls[x.1]?.getD x

private theorem follows {P : Plane Nat} {turn : Dart Nat → Dart Nat}
    (part : P.Partitions) (v : ∀ l ∈ P.vertices, Plane.Outer.Cycle turn l)
    (w : ∀ l ∈ P.outer :: P.inner, Plane.Outer.Cycle (turn ∘ Dart.twin) l) :
    P.FollowsRotation := by
  intro l m x y step
  have mem := (Lens.Boundary.next_mem step).1
  have edge := (mem_darts x _).mp (part.walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,m,mem⟩))
  obtain ⟨t,mt,ht⟩ := List.mem_flatten.mp
    (part.vertices.mem_iff.mpr ((mem_darts x.twin _).mpr edge))
  obtain ⟨z,_,p⟩ := Route.next_exists ht
  have eq : z = y := ((v t mt).next p).symm.trans ((w l m).next step)
  exact ⟨t,mt,eq ▸ p⟩

theorem rotation : G.FollowsRotation := by
  have v : ∀ l ∈ G.vertices, Plane.Outer.Cycle turn l := by unfold Outer.Cycle; decide
  have w : ∀ l ∈ G.outer :: G.inner, Plane.Outer.Cycle (turn ∘ Dart.twin) l := by
    unfold Outer.Cycle
    decide
  exact follows partition v w

private def spine : List (Dart Nat) :=
  [f 0,b 0,f 4,b 4,b 2,f 2,f 3,b 3,f 9,b 9,b 10,f 10,b 8,f 8]

private def steps (g : Plane Nat) : List (Dart Nat) → Prop
  | [] | [_] => True
  | x :: y :: xs => g.DartStep x y ∧ steps g (y :: xs)

private theorem reach {g : Plane Nat} {xs : List (Dart Nat)} {x y : Dart Nat}
    (chain : steps g (x :: xs)) (hit : y ∈ x :: xs) : Relation.EqvGen g.DartStep x y := by
  induction xs generalizing x with
  | nil => rw [List.mem_singleton] at hit; subst y; exact .refl _
  | cons z zs ih =>
    rcases List.mem_cons.mp hit with rfl | m
    · exact .refl _
    exact .trans _ _ _ (.rel _ _ chain.1) (ih chain.2 m)

private theorem joined {P : Plane Nat} (chain : steps P spine)
    (span : ∀ x ∈ darts P.edges, ∃ y ∈ spine, P.DartStep y x) : P.DartConnected := by
  have one (x) (hx : x ∈ darts P.edges) : Relation.EqvGen P.DartStep (f 0) x := by
    obtain ⟨y,m,e⟩ := span _ hx
    exact .trans _ y _ (reach (xs:=spine.tail) chain m) (.rel _ _ e)
  intro x hx y hy
  exact .trans _ _ _ (.symm _ _ (one x hx)) (one y hy)


theorem connected : G.DartConnected := by
  have chain : steps G spine := by
    simp only [spine,steps,DartStep]
    repeat' apply And.intro
    all_goals decide
  have span : ∀ x ∈ darts G.edges, ∃ y ∈ spine, G.DartStep y x := by unfold DartStep; decide
  exact joined chain span

theorem regular : G.RegularBoundary left right := by
  constructor <;> unfold SimpleFace <;> decide

theorem euler : G.vertices.length + G.inner.length = G.edges.length + 1 := rfl
theorem old_poles : AtPole G right.start U ∧ AtPole G left.start V :=
  ⟨⟨U.inside,⟨rfl,[],U.inside,List.mem_cons_self,rfl⟩,.refl _⟩,
    ⟨V.inside,⟨rfl,[],V.inside,List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩,.refl _⟩⟩

/-- A spherical embedding on the same underlying graph is obtained
by reversing the order at the four vertices 1, 2, 4 and 7. -/
def realRight : Side Nat := ⟨f 0,[f 4,b 2]⟩
def realLeft : Side Nat := ⟨f 3,[b 7,b 1]⟩

def H : Plane Nat where
  edges := G.edges
  vertices := [U.inside,[f 3,f 2],[f 5,b 0,f 4],[b 4,b 2,f 6],
    [b 1,f 8,f 7],[b 7,f 9,b 3],[f 10,b 8,b 5],[b 6,b 9,b 10]]
  outer := realRight.darts ++ realLeft.darts
  inner := [[f 1,f 8,b 5,b 0],[f 2,f 6,b 9,b 3],[f 5,f 10,b 6,b 4],[f 7,f 9,b 10,b 8]]

private def sphericalTurn (x : Dart Nat) : Dart Nat :=
  let ls := if x.2 then [f 4,f 8,f 6,b 7,b 2,f 10,b 9,f 9,b 5,b 10,b 6]
    else [f 1,f 0,f 3,f 2,f 5,b 0,b 4,b 1,f 7,b 3,b 8]
  ls[x.1]?.getD x

theorem spherical : Region.Marking H realLeft realRight U V ∧
    Lens.Embedding.systems H H realLeft realRight := by
  have hp : H.Partitions := ⟨by decide,by decide,by decide⟩
  have v : ∀ l ∈ H.vertices, Plane.Outer.Cycle sphericalTurn l := by unfold Outer.Cycle; decide
  have w : ∀ l ∈ H.outer :: H.inner, Plane.Outer.Cycle (sphericalTurn ∘ Dart.twin) l := by
    unfold Outer.Cycle
    decide
  have chain : steps H spine := by
    simp only [spine,steps,DartStep]
    repeat' apply And.intro
    all_goals decide
  have span : ∀ x ∈ darts H.edges, ∃ y ∈ spine, H.DartStep y x := by unfold DartStep; decide
  have reg : H.RegularBoundary realLeft realRight := by
    constructor <;> unfold SimpleFace <;> decide
  exact ⟨⟨hp,rfl,rfl,⟨U.inside,⟨rfl,[],U.inside,List.mem_cons_self,rfl⟩,.refl _⟩,
    ⟨[f 3,f 2],⟨rfl,[],[f 3,f 2],List.mem_cons_of_mem _ List.mem_cons_self,rfl⟩,by decide⟩,
    by decide⟩,Lens.Embedding.Fixed.refl H,follows hp v w,joined chain span,.inl (by decide),reg⟩

theorem fixed : Lens.Embedding.Fixed H G := by
  refine ⟨.refl _,G.vertices,.refl _,?_⟩
  repeat' apply List.Forall₂.cons
  all_goals first | exact .nil | decide

theorem old_checks : Lens.Embedding.systems H G left right ∧ G.Partitions ∧
    G.vertices.length + G.inner.length = G.edges.length + 1 ∧
    G.outer = right.darts ++ left.darts ∧ AtPole G right.start U ∧ AtPole G left.start V :=
  ⟨⟨fixed,rotation,connected,.inl (by decide),regular⟩,
    partition,euler,rfl,old_poles⟩

theorem rejected : ¬ Region.Marking G left right U V :=
  fun h => h.nonempty [] (by decide) rfl

theorem no_cut {H : Plane Nat} (real : ∀ l ∈ H.inner, l ≠ []) : ¬ SameCut G H := by
  intro h
  obtain ⟨l,m,r⟩ := h.inner.toRight [] (by decide)
  exact real l m r.perm.symm.eq_nil

end ConvexOrthogonal.EmptyFaceCounterexample

