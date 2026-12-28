import ConvexOrthogonal.GeneralBiconnected.RigidSymbolic
import ConvexOrthogonal.GeneralBiconnected.DirectQueryData

/-! §5.4. Sizes of the incidence lists emitted for one discrete
choice. Only the components selected for this query are counted. -/
namespace ConvexOrthogonal
namespace SPQR
open Mixed Oracle Oracle.Wiring
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {R : RStep D d J} {u v : PoleSpec (Dart E)}

/-- Count each child label once and reserve the reference edge. -/
theorem RStep.span {W : Plane (Direction D.tree)} (R : RStep D d J)
    (labels : ∀ i, i ∈ W.edges ↔ i.src = d.src) :
    R.order.keys.length + 1 ≤ W.edges.length := by
  let f := fun j => (R.wire j).1.flip
  have inj : Function.Injective f := by
    intro x y e
    exact R.distinct _ _ (congrArg Direction.flip e)
  have out : d ∉ R.order.keys.map f := by
    rintro h
    obtain ⟨j,_,e⟩ := List.mem_map.mp h
    exact (R.child j).2 (congrArg Direction.dst e)
  have nd := List.nodup_cons.mpr ⟨out,R.order.nodup.map inj⟩
  have sub : d :: R.order.keys.map f ⊆ W.edges := by
    intro i hi
    rcases List.mem_cons.mp hi with rfl | m
    · exact (labels _).mpr rfl
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp m
    exact (labels _).mpr (R.child j).1
  simpa using nd.length_le_of_subset sub

namespace RStep.Batch
variable {K S : Type}

private theorem portSize {p : PoleSpec (Dart E)} (a : PortRecord p) :
    (a.block.drop 1).length ≤ 3 ∧ a.exterior.length ≤ 4 := by
  have small := a.degree_le_four
  rw [PortRecord.order,List.length_append,a.block_perm.length_eq,a.rest_perm.length_eq] at small
  rw [List.length_drop,a.block_perm.length_eq,a.exterior_length]
  have := List.length_pos_iff.mpr p.inside_ne
  omega

private theorem depthSize (A : Oracle.Layout S K E) (s : A.Setting) (a : Component S K E) (b : Bank) :
    (a.tailKeys A s b).length ≤ 3 := by
  cases a with
  | frozen k =>
    cases b
    · exact (portSize _).1
    · exact (portSize _).1
  | chain | lens => cases b <;> exact Nat.zero_le _

private theorem auxSize (a : Component S K E) :
    a.auxiliary.length ≤ 6 ∧ a.auxiliary.flatten.length ≤ 12 := by
  cases a with
  | frozen => exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  | chain x =>
    have pairs (l : List (S × S)) :
        (l.map (fun p => [p.1,p.2])).flatten.length = 2*l.length := by
      induction l with
      | nil => rfl
      | cons p l ih =>
        rw [List.map_cons,List.flatten_cons,List.length_append,ih]
        change 2 + 2*l.length = 2*(l.length+1)
        omega
    simp only [Component.auxiliary,pairs,List.length_map,x.cells.six]
    decide
  | lens x =>
    simp only [Component.auxiliary,LensCells.artificial]
    cases x.cells.U <;> cases x.cells.V <;>
      simp [LensCells.triples]

private theorem counts (a : J → Component S K E) (xs : List J) :
    (xs.flatMap (fun j => (a j).key)).length ≤ xs.length ∧
    (xs.flatMap (fun j => (a j).extra)).length ≤ xs.length ∧
    (xs.flatMap (fun j => (a j).auxiliary)).length ≤ 6*xs.length ∧
    (xs.flatMap (fun j => (a j).auxiliary)).flatten.length ≤ 12*xs.length := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    have card : (a j).key.length ≤ 1 ∧ (a j).extra.length ≤ 1 := by
      cases a j <;> simp [Component.key,Component.extra]
    have := auxSize (a j)
    simp only [List.flatMap_cons,List.length_append,List.flatten_append,List.length_cons]
    omega

private theorem exposedSize (a : Component S K E) (b : Bank) : (a.exposedCorners b).length ≤ 1 := by
  cases a <;> cases b <;> simp [Component.exposedCorners,LensCells.exposed] <;> split <;> simp

private theorem runSize (A : Bundle J (Position J) K E) (n : J × Bank → ℕ)
    (small : ∀ x, n x ≤ 3) (xs : List (J × Bank)) :
    (A.run n xs).length ≤ 5*xs.length := by
  unfold Bundle.run
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := small x
    have := exposedSize (A.model x.1) x.2
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    simp only [Bundle.band,Bundle.visible,Bundle.mark,List.length_append,List.length_cons,
      List.length_map,List.length_range]
    omega

private theorem printedSize (A : Bundle J (Position J) K E) (n : J × Bank → ℕ)
    (small : ∀ x, n x ≤ 3) (q : State u v)
    (xs ys : List (J × Bank)) (ls : List (List (J × Bank))) :
    (A.printed n q xs ys ls).flatten.length ≤
      5*(xs :: ys :: ls).flatten.length + 8 + 12*A.keys.length := by
  have base : (ls.map (A.run n)).flatten.length ≤ 5*ls.flatten.length := by
    induction ls with
    | nil => simp
    | cons l ls ih =>
      rw [List.map_cons,List.flatten_cons,List.length_append,List.flatten_cons,List.length_append]
      have := runSize A n small l
      omega
  have h₁ := runSize A n small xs
  have h₂ := runSize A n small ys
  have h₃ := (portSize q.portU).2
  have h₄ := (portSize q.portV).2
  have h₅ := (counts A.model A.keys).2.2.2
  simp only [Bundle.printed,List.flatten_append,List.length_append,List.flatten_cons,
    Bundle.endRow,List.length_tail,Position.extra,List.length_map,List.length_range,
    Position.expand,List.flatten_nil,List.length_nil]
  omega

private theorem doubleIncidences (js : List J) : (Seam.incidences js).length = 2*js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    change (Seam.incidences js).length + 1 + 1 = _
    rw [List.length_cons]
    omega

variable [DecidableEq J]

/-- Every symbolic layout has linear size in the rigid skeleton.
This also covers unsuccessful choices and arbitrary frozen subsets. -/
theorem symbolicCompact (q : State u v) (M : R.Batch X ns all q.kind (Position J))
    (C : Finset J) {m : ℕ} (size : R.order.keys.length + 1 ≤ m) :
    (M.layout C (M.symbolicSlots q C)).Compact m := by
  have small : ∀ x, M.depth q C x ≤ 3 := fun _ => depthSize _ _ _ _
  have amount := printedSize (M.bundle C) (M.depth q C) small q
    R.order.first R.order.second R.order.vertices
  have total : R.order.rotations.flatten.length = 2*R.order.keys.length :=
    R.planar.vertices.length_eq.trans (doubleIncidences _)
  have euler := R.planar.euler
  obtain ⟨keys,lenses,rows,_⟩ := counts (M.model C) R.order.keys
  unfold ROrder.rotations at total euler
  change _ ≤ 5*_ + 8 + 12*R.order.keys.length at amount
  refine ⟨by omega,?_,amount.trans (by omega),?_,keys.trans (by omega)⟩
  · simp only [layout,symbolicSlots,Bundle.printed,List.length_append,List.length_map,
      List.length_cons,List.length_nil,bundle]
    simp only [List.length_cons] at euler
    omega
  · simp only [layout,symbolicSlots,List.length_append,List.length_map,List.length_nil]
    omega

end RStep.Batch
end SPQR
end ConvexOrthogonal
