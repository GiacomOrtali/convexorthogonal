import ConvexOrthogonal.GeneralBiconnected.RigidStandard

/-! §§5.3 and 5.5. List candidates once per skeleton rotation.
Non-chain flags may be computed on any one realization of the
corresponding wire. The two pole lists contain at most six children
altogether, so the complete frozen tuple has at most nine keys. -/
namespace ConvexOrthogonal.SPQR
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {R : RStep D d J}
  {H : Plane E} {A : Wire D → Frame E → Prop}

theorem RStep.Wired.six (w : R.Wired H L u v) (q : State u v) :
    R.atPole.length ≤ 6 := by
  have count (xs : List (J × Bank)) : xs.length ≤ (R.darts L xs).length := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons x xs ih =>
      have := List.length_pos_iff.mpr (R.spec L x).inside_ne
      unfold RStep.darts at *
      rw [List.length_cons,List.flatMap_cons,List.length_append]
      omega
  have size {p : PoleSpec (Dart E)} (a : PortRecord p) : p.inside.length ≤ 3 := by
    have le := a.degree_le_four
    rw [a.order_perm.length_eq,List.length_append] at le
    have := List.length_pos_iff.mpr p.outside_ne
    omega
  have a := count R.order.first
  have b := count R.order.second
  rw [w.first.length_eq] at a
  rw [w.second.length_eq] at b
  rw [atPole,List.length_map,List.length_append]
  exact Nat.add_le_add (a.trans (size q.portU)) (b.trans (size q.portV))

theorem same_nonChain {G K : Plane E} (cut : SameCut G K) :
    Lens.NonChain G ↔ Lens.NonChain K := by
  have one {X Y : Plane E} (same : SameCut X Y) (h : Lens.NonChain X) : Lens.NonChain Y := by
    rcases h with ne | ⟨ds,m,le⟩
    · exact .inl (fun e => ne (List.length_eq_zero_iff.mp
        (same.inner.length.trans (by rw [e]; rfl))))
    obtain ⟨t,mt,eq⟩ := same.vertices.toRight _ m
    exact .inr ⟨t,mt,by rw [← eq.perm.length_eq]; exact le⟩
  exact ⟨one cut,one cut.symm⟩

def ROrder.exterior (O : ROrder J) : PairType → List (J × Bank)
  | .II => []
  | .IO => O.paths.r :: O.paths.rs
  | .OI => O.paths.l :: O.paths.ls

namespace RStep

def Flags (R : RStep D d J) (F : Wire D → Region E) (flag : J → Bool) : Prop :=
  ∀ j G l r, F (R.wire j) G l r → (flag j = true ↔ Lens.NonChain G)

theorem flags_of_one {X : Parts J E} (h : R.Belongs X F) (inp : H.Input)
    (ih : ∀ j, Situated H L F A (R.wire j))
    {flag : J → Bool} (one : ∀ j, flag j = true ↔ Lens.NonChain (X.item j).1) :
    R.Flags F flag :=
  fun j _ _ _ mem => (one j).trans ((ih j).nonChain inp (h j) mem)

variable [DecidableEq J]

def candidates (R : RStep D d J) (flag : J → Bool) (t : PairType) : List J :=
  R.order.keys.filter fun j =>
    flag j && decide (j ∉ R.atPole) && decide (j ∈ (R.order.exterior t).map Prod.fst)

theorem candidates_nodup (R : RStep D d J) (flag : J → Bool) (t : PairType) :
    (R.candidates flag t).Nodup := R.order.nodup.filter _

theorem candidates_ii (R : RStep D d J) (flag : J → Bool) :
    R.candidates flag .II = [] := by simp [candidates,ROrder.exterior]

theorem Flags.equal {flag : J → Bool} (flags : R.Flags F flag)
    {Y : Parts J E} (mem : R.Belongs Y (fun w => standard (F w))) (t : PairType) :
    (R.candidates flag t).toFinset = R.eligible Y t := by
  apply Finset.ext
  intro j
  have nc : flag j = true ↔ Lens.NonChain (Y.item j).1 := by
    rcases mem j with ⟨g,_⟩ | ⟨_,_,_,_,_,cut,g⟩
    · exact flags j _ _ _ g
    exact (flags j _ _ _ g).trans (same_nonChain cut)
  have ex : R.order.exterior t = (R.exposure Y).outside t := by cases t <;> rfl
  rw [eligible_iff,candidates,List.mem_toFinset,List.mem_filter,
    and_iff_right (R.order.all j),Bool.and_eq_true,Bool.and_eq_true,
    nc,decide_eq_true_eq,decide_eq_true_eq,ex,List.mem_map,and_comm]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨⟨k,b⟩,h,e⟩
    change k = j at e
    subst k
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨(j,b),h,rfl⟩

end RStep
end ConvexOrthogonal.SPQR
