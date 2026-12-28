import ConvexOrthogonal.GeneralBiconnected.RigidPaid
import ConvexOrthogonal.GeneralBiconnected.RigidAllocate

/-! §5.3. A full allocation of the pole and vertex slots needs only
unique names, degree at least two, and the original prescriptions on
chain and lens gadgets. All remaining row checks are consequences. -/
namespace ConvexOrthogonal

namespace Oracle
variable {J S K E : Type} {A : Layout S K E} {B : Bundle J S K E}
  {W : Wiring B A} {F : W.Front} {u v : PoleSpec (Dart E)} {q : State u v}

private theorem artificial_subset (m : Component S K E) :
    m.auxiliary.flatten ⊆ m.cells := by
  cases m with
  | frozen => exact List.Subset.refl _
  | chain a =>
    intro d h
    obtain ⟨ds,m,e⟩ := List.mem_flatten.mp h
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp m
    rcases List.mem_cons.mp e with rfl | e
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_,hp,rfl⟩)
    obtain rfl := List.mem_singleton.mp e
    exact List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨_,hp,rfl⟩))
  | lens x =>
    change x.cells.artificial.flatten ⊆ x.cells.cells
    generalize x.cells = c
    rcases c with ⟨w,a,z,k,x,y,(_|⟨u,v⟩),(_|⟨i,j⟩)⟩ <;>
      simp [List.subset_def,LensCells.artificial,LensCells.cells,LensCells.triples,
        LensCells.ends,LensCells.incoming,LensCells.outgoing]

def Component.Stocked (A : Layout S K E) (m : Component S K E) :=
  ∀ t ∈ m.cells, A.prescription t = .free ∨
    ∃ a : LensData S E, m = .lens a ∧ t ∈ a.cells.inner ∧
      A.prescription t = .prescribed (some .T)

theorem Bundle.aux_live (h : ∀ j ∈ B.keys, (B.model j).Stocked A) :
    ∀ d ∈ (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten,
      (A.prescription d).corner.isSome := by
  intro d m
  obtain ⟨l,hl,e⟩ := List.mem_flatten.mp m
  obtain ⟨j,hj,mem⟩ := List.mem_flatMap.mp hl
  have yes := artificial_subset _ (List.mem_flatten.mpr ⟨l,mem,e⟩)
  rcases h j hj d yes with g | ⟨_,_,_,g⟩ <;> rw [g] <;> rfl

theorem Component.Stocked.zero {m : Component S K E} (s : m.Stocked A)
    {z : S × S} (p : z ∈ m.paid) :
    (A.prescription z.1).offset = 0 ∧ (A.prescription z.2).offset = 0 := by
  have eq : ∀ t ∈ m.cells, A.prescription t = .free := by
    intro t ht
    rcases s t ht with e | ⟨a,rfl,_⟩
    · exact e
    exact (List.not_mem_nil p).elim
  obtain ⟨a,b⟩ := Component.paid_in_cells p
  rw [eq _ a,eq _ b]
  exact ⟨rfl,rfl⟩

end Oracle

namespace SPQR.RStep.Batch
open Mixed Oracle
variable {N E V J S : Type} {D : Data N E V} {d : Direction D.tree}
  {L : Ports D} {B : N → Type} {X : Rotations B D L} {ns : List N}
  {all : ∀ n, n ∈ ns} {R : RStep D d J} {u v : PoleSpec (Dart E)} {q : State u v}
  [DecidableEq J] [DecidableEq S] {M : R.Batch X ns all q.kind S} {C : Finset J} {V' : Slots S}

structure Installed (M : R.Batch X ns all q.kind S) (C : Finset J) (V' : Slots S) : Prop where
  plan : (M.front C V').Full q
  unique : V'.vertices.flatten.Nodup
  degree : ∀ l ∈ V'.vertices, 2 ≤ l.length
  stock : ∀ j, (M.model C j).Stocked (M.layout C V')
  empty : V'.padding = []

theorem Installed.allocate (p : M.Installed C V') : M.Allocation C V' := by
  have faces := M.coversFaces C V'
  have empty : (M.layout C V').inactive = [] := by simp [layout,p.empty]
  refine ⟨p.unique,p.degree,p.plan.paid p.unique,?_,
    p.plan.corners faces empty (List.Perm.refl _) (Bundle.aux_live (fun j _ => p.stock j)),?_,?_⟩
  · intro z hz
    refine ⟨p.plan.charged hz,?_⟩
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hz
    exact (p.stock j).zero hj
  · intro t h
    obtain ⟨j,m,mem⟩ := List.mem_flatMap.mp h
    rcases p.stock j t mem with e | ⟨a,e,z,g⟩
    · exact .inl e
    exact .inr ⟨a.cells,p.plan.plan.auxiliary.lens faces m e,z,g⟩
  simp [p.empty]

end SPQR.RStep.Batch
end ConvexOrthogonal
