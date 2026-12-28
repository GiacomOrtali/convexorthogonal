import ConvexOrthogonal.GeneralBiconnected.RIncidences

/-! §5.5. Group the two possible outer sides by their incident
skeleton faces. The weight permits either side for each mirror and
each choice of the order of the poles. -/
namespace ConvexOrthogonal.Plane
open Finset MessageBounds
variable {E J : Type} [DecidableEq E] [DecidableEq J] {W : Plane E}

def exceptions (W : Plane E) (e : E) :=
  ∑ f ∈ W.faceSet, ∑ x ∈ f.toFinset, if x.1 = e then 4 * f.toFinset.card^3 else 0

def OnSide (W : Plane E) (e : E) (xs : List J) :=
  ∃ f ∈ W.faceSet, ∃ x ∈ f, x.1 = e ∧ xs.toFinset.card < f.toFinset.card

theorem OnSide.bound {e : E} {xs : List J} (h : W.OnSide e xs) :
    (choices xs.toFinset).card ≤ W.exceptions e := by
  obtain ⟨f,hf,x,hx,rfl,lt⟩ := h
  have work : (choices xs.toFinset).card ≤ 4 * f.toFinset.card^3 := by
    rw [choices_card]
    calc
      _ ≤ ∑ _j ∈ range 4, f.toFinset.card^3 := by
        apply sum_le_sum
        intro j hj
        have := mem_range.mp hj
        exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left lt.le j).trans
          (Nat.pow_le_pow_right (by omega) (by omega)))
      _ = _ := by simp
  unfold exceptions
  refine work.trans (Nat.le_trans ?_ (single_le_sum (fun _ _ => Nat.zero_le _) hf))
  have one := single_le_sum (s:=f.toFinset)
    (f:=fun a => if a.1 = x.1 then 4 * f.toFinset.card^3 else 0)
    (fun _ _ => Nat.zero_le _) (List.mem_toFinset.mpr hx)
  rw [ite_eq_left (show x.1 = x.1 from rfl)] at one
  exact one

omit [DecidableEq J] in
theorem Partitions.exceptions_sum (p : W.Partitions) :
    (∑ e ∈ W.edges.toFinset, W.exceptions e) =
      4 * (∑ f ∈ W.faceSet, f.toFinset.card ^ 4) := by
  unfold exceptions
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro f hf
  rw [sum_comm]
  calc
    _ = ∑ _x ∈ f.toFinset, 4 * f.toFinset.card ^ 3 := by
      apply sum_congr rfl
      intro x hx
      have m : x.1 ∈ W.edges.toFinset := List.mem_toFinset.mpr
        ((mem_darts _ _).mp (p.walks.mem_iff.mp
          (List.mem_flatten.mpr ⟨_,List.mem_toFinset.mp hf,List.mem_toFinset.mp hx⟩)))
      simp [m]
    _ = _ := by rw [sum_const,smul_eq_mul]; ring

end ConvexOrthogonal.Plane
