import ConvexOrthogonal.GeneralBiconnected.DirectQueryCorrect
import ConvexOrthogonal.PlaneGraphs.SolverInput

/-! §5.4. The actual integral data of each independently constructed
query-network are bounded by absolute constants. -/
namespace ConvexOrthogonal
namespace Oracle.Layout

/-- Stable under setting the ports and prices of a query. -/
def Compact {D K E : Type} (A : Layout D K E) (m : ℕ) : Prop :=
  1 ≤ m ∧ A.vertices.length ≤ 10*m ∧ A.vertices.flatten.length ≤ 64*m ∧
  A.inner.length + A.inactive.length ≤ 4*m ∧ A.keys.length ≤ m

end Oracle.Layout


namespace Common.Choice
open Prescriptions

variable {D V C F : Type} {G : Choice D}

/-- The two preliminary tests for a compiled choice. -/
def Admitted (G : Choice D) : Prop :=
  G.Clean ∧ ∀ l ∈ G.vertices, l.length ≤ 4

theorem Feasible.admitted {f} (h : G.Feasible f) (hg : G.Indexed) : G.Admitted := by
  refine ⟨((split_feasible G f).mp h).1,fun l hl => ?_⟩
  let r := G.decode f
  have lower (xs : List D) : (xs.length : ℤ) ≤ (xs.map (sectorSize ∘ r)).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons,Nat.cast_succ,List.map_cons,List.sum_cons,add_comm]
      exact add_le_add (sectorSize_bounds (r x)).1 ih
  have bound := lower l
  have eq : (l.map (sectorSize ∘ r)).sum = 4 := ((sound hg h).1.1 l hl).1
  omega

namespace Index

private theorem unitOffset (s : Source) : |s.offset| ≤ 1 := by
  cases s with
  | free => decide
  | prescribed e | omitted e => match e with | none | some .T | some .F => decide

private theorem vertexSupply (l : List D) (p : D → Source) (hi : l.length ≤ 4) :
    |Prescriptions.supply l p| ≤ 8 := by
  have size (a : List D) : |(a.map (Source.offset ∘ p)).sum| ≤ (a.length : ℤ) := by
    induction a with
    | nil => simp
    | cons d a ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,add_comm (a.length : ℤ)]
      exact (abs_add_le ..).trans (add_le_add (unitOffset _) ih)
  have := abs_le.mp (size l)
  unfold Prescriptions.supply
  rw [abs_le]
  omega

theorem binary_prices [DecidableEq C] (I : G.Index V C F) (e : Arc C) :
    I.net.cost e = 0 ∨ I.net.cost e = 1 := by
  rcases e with c | c | c | c
  · exact .inl rfl
  · change (if c ∈ I.paid then (1:ℝ) else 0) = 0 ∨ _
    by_cases h : c ∈ I.paid
    · right
      change (if c ∈ I.paid then (1:ℝ) else 0) = 1
      rw [ite_eq_left h]
    · exact .inl (ite_eq_right h)
  · exact .inl rfl
  · exact .inl rfl

theorem capacities [DecidableEq C] (I : G.Index V C F) (e : Arc C) :
    0 ≤ I.cap e ∧ I.cap e ≤ 2 := by
  refine ⟨I.nonnegative_capacity e,?_⟩
  rcases e with c | c | c | c <;> simp only [cap,Sum.elim_inl,Sum.elim_inr] <;>
    first | decide | split_ifs <;> decide

private theorem cornerSupply [DecidableEq C] (I : G.Index V C F) (c : C) :
    |I.supply (corner c)| ≤ 2 := by
  have h : |base G.p (I.slot c)| ≤ 1 := by
    cases I.slot c with
    | inl d => exact unitOffset (G.p d)
    | inr x => exact unitOffset (.prescribed x)
  have a : Bit (I.firstBit (I.face c) c) := by
    unfold firstBit
    split
    · exact Rule.bit_start _
    · exact ⟨le_rfl,by decide⟩
  have b : Bit (I.lastBit (I.face c) c) := by
    unfold lastBit
    split
    · exact Rule.bit_finish _
    · exact ⟨le_rfl,by decide⟩
  unfold Bit at a b
  rw [abs_le] at h ⊢
  simp only [supply,corner,Sum.elim_inl,Sum.elim_inr]
  cases I.ty c <;> simp only [PathType.signed] <;> omega

theorem small_input [DecidableEq C] (I : G.Index V C F) (ok : G.Admitted)
    (rows : ∀ a ∈ G.rows, |-a.1.ty.signed a.1.total| ≤ 6) :
    I.net.SmallData I.cap I.supply 12 := by
  constructor
  · intro e
    refine ⟨(I.capacities e).1,(I.capacities e).2.trans (by decide),?_⟩
    rcases I.binary_prices e with h | h
    · exact ⟨0,by simpa using h,by decide⟩
    · exact ⟨1,by simpa using h,by decide⟩
  · rintro (v|c|f)
    · cases v with
      | none => exact (abs_zero (α:=ℤ)).le.trans (by decide)
      | some v =>
        exact (vertexSupply (I.vertex v) G.p (ok.2 _ ((I.vertex_lists _).mpr ⟨v,rfl⟩))).trans
          (by decide)
    · exact (cornerSupply I c).trans (by decide)
    · exact (rows _ ((I.face_lists _).mpr ⟨f,rfl⟩)).trans (by decide)

end Index
end Common.Choice

namespace Oracle.Layout
open Common
variable {D K E V C F : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E}
  {q : State u v} {s : Requests A.child} {n : K → ℕ}

private theorem pathSupply (t : PathType) (r : Summary) (h : -5 ≤ r.r ∧ r.r ≤ 5) :
    |-(Rule.path t r).ty.signed (Rule.path t r).total| ≤ 6 := by
  have ⟨_,_⟩ := PathFlow.initial_bit t r
  have ⟨_,_⟩ := PathFlow.terminal_bit t r
  cases t <;> simp only [Rule.ty,Rule.total,PathType.signed] <;> split <;>
    rw [abs_le] <;> omega

theorem query_small_data [DecidableEq C] (I : (A.network q s n).Index V C F)
    (ok : (A.network q s n).Admitted) :
    I.net.SmallData I.cap I.supply 12 := by
  apply I.small_input ok
  intro a ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  rcases List.mem_cons.mp hx with rfl | hx
  · exact pathSupply _ _ q.rotation_bounds.1
  rcases List.mem_cons.mp hx with rfl | hx
  · exact pathSupply _ _ q.rotation_bounds.2
  rcases List.mem_append.mp hx with hm | hm <;> obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm
  · exact show |-(Rule.cycle .I).ty.signed (Rule.cycle .I).total| ≤ 6 from by decide
  · exact show |-(Rule.inactive).ty.signed Rule.inactive.total| ≤ 6 from by decide

def constant : ℕ := 1000

theorem Indexed.direct_size (h : A.Indexed q) (fit : Fits A.child s)
    (n : K → ℕ) {m : ℕ} (size : A.Compact m) :
    let G := A.network q s n
    Fintype.card (Choice.Index.Node G.VertexIx G.CornerIx G.FaceIx) +
      Fintype.card (Choice.Index.Arc G.CornerIx) ≤ Layout.constant * m := by
  dsimp only
  obtain ⟨arcs,nodes⟩ := h.network_size fit n
  have kept : A.retained.length ≤ A.vertices.flatten.length := List.length_filter_le _ _
  rw [arcs,nodes,count,Layout.constant]
  unfold Compact at size
  omega

end Oracle.Layout
end ConvexOrthogonal
