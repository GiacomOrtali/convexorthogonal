import ConvexOrthogonal.PlaneGraphs.SolverFiles
import ConvexOrthogonal.PlaneGraphs.TreePrepared

/-! §§3.4 and 6. Write integer line data for the real, angular
and face arcs. An indexed flag pass replaces membership scans in
the mathematical objective function. -/
namespace ConvexOrthogonal
open Flow Network
namespace Flow.Network.Listing

def fins (n : ℕ) : Listing (Fin n) :=
  .ofLength (List.finRange n) List.mem_finRange (by simp)

end Flow.Network.Listing

namespace Plane.Report
open Layout.Index
variable {E : Type} [DecidableEq E] {G : Plane E}
variable (I : G.subdivision.Indices)

def arcList (G : Plane E) : Listing G.ArcIx :=
  .ofLength _ G.subdivision.arcs_all (G.subdivision.arc_length.trans G.arc_numbers.1.symm)

def contractNodes : Listing I.InnerNode :=
  (Listing.fins _).plus (((Listing.fins _).select (fun c => I.ty c = .I)).plus (Listing.fins _))

def flags {X : Type} [DecidableEq X] : List X → X → Bool
  | [] => fun _ => false
  | x :: xs => Function.update (flags xs) x true

theorem flag_iff {X : Type} [DecidableEq X] (xs : List X) (x : X) :
    flags xs x = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [flags]
  | cons y ys ih =>
    by_cases h : x = y
    · subst y; simp [flags]
    · simp [flags,h,ih]

def price (p : G.subdivision.CornerIx → Bool) : G.ArcIx → ℤ
  | .inr (.inl c) => if p c then 1 else 0
  | _ => 0

def base : File (Nodes G.subdivision) G.ArcIx :=
  let p := flags I.paid
  ⟨supplyList G,arcList G,(fun a =>
    let e := I.endpoints a
    ⟨e.1,e.2,I.cap a,price (G := G) p a⟩),I.supply⟩

theorem base_valid : (base I).Valid I.net I.cap I.supply := by
  refine ⟨fun a => congrArg Prod.fst (I.endpoints_eq a),
    fun a => congrArg Prod.snd (I.endpoints_eq a),fun _ => rfl,?_,rfl⟩
  rintro (c | c | c | c)
  · exact Int.cast_zero
  · simp [base,price,flag_iff,net,combine,link]
  · exact Int.cast_zero
  · exact Int.cast_zero

def contracted : File I.InnerNode I.InnerArc :=
  let f := base I
  ⟨contractNodes I,f.arcs.select I.keep,fun a =>
    let e := f.info a.val
    ⟨I.identify e.src,I.identify e.dst,e.cap,e.cost⟩,I.innerSupply⟩

theorem contracted_valid : (contracted I).Valid I.innerNet I.innerCap I.innerSupply := by
  have v := base_valid I
  exact ⟨fun a => congrArg I.identify (v.src a.val),fun a => congrArg I.identify (v.dst a.val),
    fun a => v.cap a.val,fun a => v.cost a.val,rfl⟩

def penalty (G : Plane E) : ℤ := (G.subdivision.gamma : ℤ) + 1

def treeFile (T : I.net.Spanning G.treeRoot) :=
  (base I).tree G.treeRoot T.parent ((supplyList G).budget I.supply) (penalty G)

def contractFile (T : I.innerNet.Spanning (innerRoot I)) :=
  (contracted I).tree (innerRoot I) T.parent ((supplyList G).budget I.supply) (penalty G)

theorem tree_valid (T : I.net.Spanning G.treeRoot) :
    (treeFile I T).Valid (I.net.combine (T.artificial (I.net.gamma I.cap + 1)))
      (Sum.elim I.cap (fun _ => excess I.supply)) I.supply := by
  have h := (base_valid I).tree T ((supplyList G).budget I.supply) (penalty G)
  have m : (penalty G : ℝ) = I.net.gamma I.cap + 1 := by simp [penalty,I.gamma_eq]
  rw [m,(supply_budget I).1] at h
  unfold treeFile
  rw [(supply_budget I).1]
  exact h

theorem contract_valid (T : I.innerNet.Spanning (innerRoot I)) :
    (contractFile I T).Valid (I.innerNet.combine (T.artificial (I.innerNet.gamma I.innerCap + 1)))
      (Sum.elim I.innerCap (fun _ => excess I.innerSupply)) I.innerSupply := by
  have h := (contracted_valid I).tree T ((supplyList G).budget I.supply) (penalty G)
  have m : (penalty G : ℝ) = I.innerNet.gamma I.innerCap + 1 := by
    simp [penalty,I.inner_gamma,I.gamma_eq]
  rw [m,(supply_budget I).2] at h
  unfold contractFile
  rw [(supply_budget I).2]
  exact h

end Plane.Report
end ConvexOrthogonal
