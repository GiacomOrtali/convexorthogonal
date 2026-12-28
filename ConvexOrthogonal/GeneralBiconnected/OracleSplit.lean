import ConvexOrthogonal.GeneralBiconnected.OracleRestriction

/-! §5.3. Split an actual parent by incidence lists. This establishes
the occurrence and inheritance conditions of every child from the
skeleton rows. The child shapes, states, and side words are derived,
and the proof does not use a witness of a child table entry. -/
namespace ConvexOrthogonal.Oracle.Wiring
open PartialShape Seam
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

structure Tagged (W : Wiring B A) (q : State u v) : Prop where
  left : ∀ x ∈ W.paths.l :: W.paths.ls, kind ((B.model x.1).role A) x.2 = q.kind.left
  right : ∀ x ∈ W.paths.r :: W.paths.rs, kind ((B.model x.1).role A) x.2 = q.kind.right
  inner : ∀ xs ∈ W.inner, ∀ x ∈ xs, kind ((B.model x.1).role A) x.2 = .I

abbrev Pieces (B : Bundle J D K E) (A : Layout D K E) :=
  ∀ j, Component.Piece (B.model j) A

namespace Pieces
variable (P : Pieces B A)

def route (x : J × Bank) : Side E :=
  match x.2 with
  | .left => (P x.1).branch.left
  | .right => (P x.1).branch.right

def block (x : J × Bank) : List (Dart E) :=
  (Component.pole (P x.1).branch x.2).darts

def walk (xs : List (J × Bank)) := xs.flatMap fun x => (route P x).darts

def join (i : Item E) (x : J × Bank) := i.2.shape.sector (route P x).start

theorem sub {x : J × Bank} {xs : List (J × Bank)} (h : x ∈ xs) :
    List.IsInfix (route P x).darts (walk P xs) := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨walk P l,walk P r,by simp [walk,List.append_assoc]⟩

end Pieces

/-- The two permutations include all parent vertices and internal
faces, even in the presence of empty lists of child internal faces. -/
structure Split (W : Wiring B A) (P : Pieces B A) (i : Item E) : Prop where
  edges : (B.keys.flatMap (fun j => (P j).graph.edges)).Perm i.1.edges
  vertices : (W.vertices.map (List.flatMap (Pieces.block P)) ++
    B.keys.flatMap (fun j => (P j).branch.others)).Perm i.1.vertices
  inner : (W.inner.map (Pieces.walk P) ++
    B.keys.flatMap (fun j => (P j).graph.inner)).Perm i.1.inner
  left : Pieces.walk P (W.paths.l :: W.paths.ls) = i.2.left.darts
  right : Pieces.walk P (W.paths.r :: W.paths.rs) = i.2.right.darts

variable {P : Pieces B A}

def Marks (P : Pieces B A) (i : Item E) :=
  ∀ j, (B.model j).marked A (P j).branch i

theorem Split.occurs_all (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (all : ∀ j, j ∈ B.keys) (x : J × Bank) :
    Occurs i (Pieces.route P x) (kind ((B.model x.1).role A) x.2) := by
  have hm : x ∈ (W.paths.outer :: W.inner).flatten := by
    apply W.onWalks.mem_iff.mpr
    exact List.mem_flatMap.mpr ⟨x.1,all _,by rcases x with ⟨_,_|_⟩ <;> simp⟩
  rw [List.flatten_cons,Routes.outer] at hm
  rcases List.mem_append.mp hm with hx | hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact .inr (.inl ⟨by rw [ports.1]; exact tags.right x hx,
        by rw [← split.right]; exact Pieces.sub P hx⟩)
    · exact .inl ⟨by rw [ports.1]; exact tags.left x hx,
        by rw [← split.left]; exact Pieces.sub P hx⟩
  · obtain ⟨xs,hs,h⟩ := List.mem_flatten.mp hx
    exact .inr (.inr ⟨tags.inner _ hs x h,_,split.inner.mem_iff.mp
      (List.mem_append_left _ (List.mem_map_of_mem hs)),Pieces.sub P h⟩)

theorem Split.located_all (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (all : ∀ j, j ∈ B.keys) (marks : Marks P i) (j : J) :
    (P j).Located i :=
  ⟨fun _ h => split.edges.mem_iff.mp (List.mem_flatMap.mpr ⟨j,all j,h⟩),
   fun _ h => split.vertices.mem_iff.mp (List.mem_append_right _
     (List.mem_flatMap.mpr ⟨j,all j,h⟩)),
   fun _ h => split.inner.mem_iff.mp (List.mem_append_right _
     (List.mem_flatMap.mpr ⟨j,all j,h⟩)),
   split.occurs_all ports tags all (j,.left),split.occurs_all ports tags all (j,.right),marks j⟩

theorem Split.occurs (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (idx : B.Indexed A q) (x : J × Bank) :
    Occurs i (Pieces.route P x) (kind ((B.model x.1).role A) x.2) :=
  split.occurs_all ports tags idx.all x

theorem Split.located (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (idx : B.Indexed A q) (marks : Marks P i) (j : J) :
    (P j).Located i := split.located_all ports tags idx.all marks j

private theorem eq_side {x y : Side E} (h : x.darts = y.darts) : x = y := by
  cases x; cases y
  simp only [Side.darts,List.cons.injEq] at h
  exact congrArg₂ _ h.1 h.2

variable [DecidableEq J] [DecidableEq E]

omit [DecidableEq J] in
private theorem eq_angle {S : Seam J E} (R : Routes J) (ports : Ports q i)
    (left : S.left R = i.2.left) (right : S.right R = i.2.right)
    (shape : S.shape = i.2.shape) {d} (mem : d ∈ Plane.darts i.1.edges) :
    i.2.angle d = S.angle R q d := by
  rw [Seam.angle,left,right,shape]
  by_cases hr : d = i.2.right.start
  · rw [ite_eq_left hr,ports.2.1.spec.2.2,hr]
  rw [ite_eq_right hr]
  by_cases hl : d = i.2.left.start
  · rw [ite_eq_left hl,ports.2.2.spec.2.2,hl]
  rw [ite_eq_right hl]
  have tail : d ∈ i.2.right.rest ++ i.2.left.rest ++ i.1.inner.flatten := by
    have := i.2.partition.walks.mem_iff.mpr mem
    rw [List.flatten_cons,i.2.cut] at this
    simpa [Side.darts,hl,hr] using this
  rcases List.mem_append.mp tail with h | h
  · exact (List.mem_append.mp h).elim (i.2.right_measured d) (i.2.left_measured d)
  · obtain ⟨ds,hds,hd⟩ := List.mem_flatten.mp h
    exact (i.2.internal ds hds).1 _ hd

theorem Split.readout (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (idx : B.Indexed A q) (marks : Marks P i) (small : Small i) :
    ∃ (S : Seam J E) (T : Skeleton S), W.Readout q T i ∧
      S.join = Pieces.join P i ∧ ∀ j,
      (S.item j).2.kind = (B.model j).role A ∧
      (S.item j).2.L = (P j).branch.left.word i.2.shape ∧
      (S.item j).2.R = (P j).branch.right.word i.2.shape := by
  obtain ⟨z,hz⟩ := Classical.axiomOfChoice (fun j =>
    (split.located ports tags idx marks j).restrict small)
  have uses (j) := (hz j).2.2.2.2
  let S : Seam J E := {
    keys := B.keys, item := fun j => ⟨(P j).graph,z j⟩, owner := B.owner
    join := Pieces.join P i
    home := fun j => idx.home j _ (hz j).2.2.2.1.member }
  let T : S.Skeleton := {
    branch := fun j => (P j).branch, left := fun j => (uses j).left
    right := fun j => (uses j).right, paths := W.paths, vertices := W.vertices
    inner := W.inner, nodup := idx.unique, atVertices := W.atVertices
    onWalks := W.onWalks, euler := W.euler }
  have route (x : J × Bank) : S.route x = Pieces.route P x := by
    rcases x with ⟨j,_|_⟩
    · exact (uses j).left.symm
    · exact (uses j).right.symm
  have walk (xs) : S.walk xs = Pieces.walk P xs := by
    unfold Seam.walk Pieces.walk
    rw [show S.route = Pieces.route P from funext route]
  have left : S.left W.paths = i.2.left :=
    eq_side ((walk _).trans split.left)
  have right : S.right W.paths = i.2.right :=
    eq_side ((walk _).trans split.right)
  have shape : S.shape = i.2.shape := by
    have sec : S.shape.sector = i.2.shape.sector := by
      funext d
      change (if d = (z (B.owner d.1)).left.start then Pieces.join P i (B.owner d.1,.left)
        else if d = (z (B.owner d.1)).right.start then Pieces.join P i (B.owner d.1,.right)
        else (z (B.owner d.1)).shape.sector d) = _
      rw [← (uses _).left,← (uses _).right,(hz _).1]
      split
      · next h => exact congrArg i.2.shape.sector h.symm
      split
      · next h => exact congrArg i.2.shape.sector h.symm
      · rfl
    have bends : S.shape.bends = i.2.shape.bends := by
      funext e
      exact congrArg (fun s => s.bends e) (hz (B.owner e)).1
    exact congrArg₂ Shape.mk sec bends
  refine ⟨S,T,⟨shape,left,right,split.edges,?_,⟨rfl,rfl,rfl,uses⟩,?_,?_,rfl,rfl⟩,rfl,?_⟩
  · intro xs hx
    rw [walk]
    exact split.inner.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem hx))
  · intro xs hx
    have mem : xs.flatMap T.block ∈ i.1.vertices :=
      split.vertices.mem_iff.mp (List.mem_append_left _ (List.mem_map_of_mem hx))
    refine ⟨?_,mem⟩
    rw [← T.all_values]
    exact List.map_congr_left (fun d hd => eq_angle W.paths ports left right shape
      (i.2.partition.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,mem,hd⟩)))
  · intro j
    exact ⟨(hz j).2.2.2.1,(hz j).2.2.1⟩
  · intro j
    refine ⟨(hz j).2.1,?_,?_⟩
    · exact congrArg₂ Side.word (uses j).left.symm (hz j).1
    · exact congrArg₂ Side.word (uses j).right.symm (hz j).1

end ConvexOrthogonal.Oracle.Wiring
