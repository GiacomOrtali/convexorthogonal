import ConvexOrthogonal.GeneralBiconnected.RigidCandidates
import ConvexOrthogonal.GeneralBiconnected.RigidVertexRows

/-! §5.3. Type each bank of a child from its position in the
selected skeleton rotation. Simplicity rules out having both
banks of one child on the exterior. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree}
  {u v : PoleSpec (Dart E)} {q : State u v}
  {S K : Type} {B : Bundle J S K E} {A : Oracle.Layout S K E}
  (R : RStep D d J) [DecidableEq J]

def role (t : PairType) (j : J) : PairType :=
  if (j,Bank.left) ∈ R.order.exterior t then .OI
  else if (j,Bank.right) ∈ R.order.exterior t then .IO else .II

omit [DecidableEq J] in
theorem outer_subset (t : PairType) : R.order.exterior t ⊆ R.order.paths.outer := by
  intro x hx
  cases t with
  | II => exact False.elim (List.not_mem_nil hx)
  | IO => exact List.mem_append_left _ hx
  | OI => exact List.mem_append_right _ hx

omit [DecidableEq J] in
theorem one_bank (t : PairType) (j : J) (a : (j,Bank.left) ∈ R.order.exterior t)
    (b : (j,Bank.right) ∈ R.order.exterior t) : False := by
  have eq := R.planar.simple.face _ List.mem_cons_self _ (R.outer_subset t a)
    _ (R.outer_subset t b) rfl
  cases eq

theorem role_kind (t : PairType) (x : J × Bank) :
    kind (R.role t x.1) x.2 = if x ∈ R.order.exterior t then .O else .I := by
  rcases x with ⟨j,b⟩
  by_cases a : (j,Bank.left) ∈ R.order.exterior t
  · have c : (j,Bank.right) ∉ R.order.exterior t := R.one_bank t j a
    cases b <;> simp [role,a,c] <;> rfl
  by_cases c : (j,Bank.right) ∈ R.order.exterior t
  · cases b <;> simp [role,a,c] <;> rfl
  cases b <;> simp [role,a,c] <;> rfl

theorem tagged (W : Wiring B A) (paths : W.paths = R.order.paths)
    (faces : W.inner = R.order.inner)
    (roles : ∀ j, (B.model j).role A = R.role q.kind j) : W.Tagged q := by
  have nd := R.planar.walks.symm.nodup (Wiring.nodup_banks _ R.order.nodup)
  rw [ROrder.faces,List.flatten_cons,Seam.Routes.outer,List.nodup_append,
    List.nodup_append] at nd
  constructor
  · intro x hx
    rw [paths] at hx
    have ne : x ∉ R.order.paths.r :: R.order.paths.rs := fun h => nd.1.2.2 x h x hx rfl
    rw [roles,role_kind]
    cases q.kind <;> simp [ROrder.exterior,hx,ne] <;> rfl
  · intro x hx
    rw [paths] at hx
    have ne : x ∉ R.order.paths.l :: R.order.paths.ls := fun h => nd.1.2.2 x hx x h rfl
    rw [roles,role_kind]
    cases q.kind <;> simp [ROrder.exterior,hx,ne] <;> rfl
  intro xs m x hx
  rw [faces] at m
  rw [roles,role_kind,ite_eq_right]
  exact fun h => nd.2.2 _ (R.outer_subset _ h) _ (List.mem_flatten.mpr ⟨_,m,hx⟩) rfl

end ConvexOrthogonal.SPQR.RStep
