import ConvexOrthogonal.GeneralBiconnected.OracleSolver
import ConvexOrthogonal.GeneralBiconnected.OracleChainPlacement
import ConvexOrthogonal.GeneralBiconnected.MessageBounds

/-! §§5.3–5.5. Number of frozen-state tuples and exact network sizes.
A child outside the poles that carries a cap is detected by the
summary of its exterior word. Each frozen key reserves 18 occurrences
regardless of the requested state. -/
namespace ConvexOrthogonal.Oracle
open Common
variable {E D K : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E} {q : State u v}

theorem ChainCells.Covers.retained {cs : ChainCells.Plan D} (h : ChainCells.Covers cs A)
    (occ : ∀ p ∈ cs, p.1.Occurs A q) (idx : A.Indexed q) : A.PaidRetained := by
  intro z hz
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp (h.2.mem_iff.mp hz)
  have pair : z ∈ p.1.pairs := List.mem_of_mem_drop hm
  obtain ⟨rest,eq⟩ := occ p hp
  have one (d : D) (m : d ∈ p.1.left ++ p.1.right) : (A.prescription d).corner ≠ none := by
    obtain ⟨a,ma,hd⟩ := List.mem_flatMap.mp (eq.mem_iff.mpr
      (List.mem_append_left _ (List.mem_map_of_mem (f:=Sum.inl) m)))
    exact (idx.corner ma hd).1
  exact ⟨one _ (List.mem_append_left _ (List.mem_map_of_mem pair)),
    one _ (List.mem_append_right _ (List.mem_reverse.mpr (List.mem_map_of_mem pair)))⟩

namespace Layout

theorem Indexed.capped_summary (h : A.Indexed q) {s : Requests A.child} {z : K → Item E}
    (fit : Fits A.child s) (real : Supplies A.child s z) (eligible : K → Bool) (k) :
    k ∈ A.extra q (actual z) eligible ↔ eligible k ∧
      ∃ b, kind (s k).kind b = .O ∧ 0 < (Counts.recover .O (label (s k) b)).ff := by
  rw [h.extra_iff]
  apply and_congr_right
  intro _
  apply exists_congr
  intro b
  rw [(fit k).2.2.1]
  apply and_congr_right
  intro ty
  obtain ⟨hw,eq⟩ := (fit k).real_words (real k) b
  change kind (A.child k).role b = .O at ty
  rw [ty] at hw
  rw [← eq,Counts.recover_summary .O _ hw]
  rfl

theorem Checks.eligible [DecidableEq K] {r : D → Option Letter} {W : Words K}
    (ok : A.Checks q r W) (h : A.Indexed q) (ks : Finset K) :
    (A.extra q W (fun k => decide (k ∈ ks))).toFinset ∈ MessageBounds.choices ks := by
  rw [MessageBounds.choices,Finset.mem_filter,Finset.mem_powerset]
  constructor
  · intro k hk
    have := ((h.extra_iff _ _ k).mp (List.mem_toFinset.mp hk)).1
    exact of_decide_eq_true this
  · exact le_trans (List.toFinset_card_le _) (ok.three h _)

private theorem at_pole (p : PoleSpec (Dart E)) (a : PortRecord p) : p.inside.length ≤ 3 := by
  have le := a.degree_le_four
  rw [PortRecord.order,List.length_append,a.block_perm.length_eq,a.rest_perm.length_eq] at le
  have := List.length_pos_iff.mpr p.outside_ne
  omega

/-- U and V are the lists at the two poles. The length inequalities
allow a child to use several darts of a pole. -/
theorem Indexed.nine (h : A.Indexed q) (U V C : List K)
    (hu : U.length ≤ u.inside.length) (hv : V.length ≤ v.inside.length)
    (hc : C.length ≤ 3) (covered : A.keys ⊆ U ++ V ++ C) : A.keys.length ≤ 9 := by
  have le := List.Nodup.length_le_of_subset h.keys covered
  rw [List.length_append,List.length_append] at le
  have := at_pole u q.portU
  have := at_pole v q.portV
  omega

theorem Indexed.constant [DecidableEq E] [DecidableEq K] (h : A.Indexed q)
    (hk : A.keys.length ≤ 9) :
    (A.assignments h.all).length ≤ StateCode.bound ^ 9 :=
  le_trans (assignments_size h) (Nat.pow_le_pow_right (by decide) hk)

def retained (A : Layout D K E) :=
  A.vertices.flatten.filter (fun d => (A.prescription d).corner.isSome)

private def weight : Atom D K → Nat := Sum.elim (fun _ => 1) (fun _ => 9)

private theorem weight_free (ds : List D) :
    ((ds.map Sum.inl).map (weight (K:=K))).sum = ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons]; exact Nat.add_comm _ _

private theorem weight_fixed (ks : List K) :
    ((ks.flatMap (fun k => [Sum.inr (k,Bank.left),Sum.inr (k,Bank.right)])).map
      (weight (D:=D))).sum = 18 * ks.length := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.length_cons,Nat.mul_succ]
    exact Nat.add_comm _ _

private theorem slots {W : Words K} (small : ∀ k b, (W k b).length ≤ 9)
    (ls : List (Row D K)) :
    ((ls.map (compile W)).flatMap Prod.snd).length =
      ((ls.flatMap Prod.snd).map weight).sum := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons,List.flatMap_cons,List.length_append,compile_length small,ih,
      List.flatMap_cons,List.map_append,List.sum_append]
    rfl

def count (A : Layout D K E) := A.retained.length + 18 * A.keys.length

theorem Indexed.slot_count (h : A.Indexed q) {s : Requests A.child}
    (fit : Fits A.child s) (n : K → Nat) :
    ((A.network q s n).rows.flatMap Prod.snd).length = A.count := by
  rw [Layout.network,slots fit.size,(h.corners.map weight).sum_eq,inventory,List.map_append,
    List.sum_append,weight_free,weight_fixed]
  rfl

theorem Indexed.network_size (h : A.Indexed q) {s : Requests A.child}
    (fit : Fits A.child s) (n : K → Nat) :
    let G := A.network q s n
    Fintype.card (Choice.Index.Arc G.CornerIx) = 4*A.count ∧
    Fintype.card (Choice.Index.Node G.VertexIx G.CornerIx G.FaceIx) =
      A.vertices.length + A.count + A.inner.length + A.inactive.length + 3 := by
  dsimp only
  simp only [Choice.Index.Arc,Choice.Index.Node,Choice.CornerIx,Choice.VertexIx,Choice.FaceIx,
    Fintype.card_sum,Fintype.card_option,Fintype.card_fin,h.slot_count fit n]
  simp only [Layout.network,rows,List.length_cons,List.length_map,List.length_append]
  omega

end Layout
end ConvexOrthogonal.Oracle
