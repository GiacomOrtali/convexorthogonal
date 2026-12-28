import ConvexOrthogonal.GeneralBiconnected.OracleCapScan
import ConvexOrthogonal.GeneralBiconnected.OraclePortChoice

/-! §5.3, sec:oracle-children. Convert the selected set of skeleton
edges to the keys of the frozen request tuple. For the set extracted
from an actual parent representation, all these requests pass the
positive cap test, including when some pole children also have caps. -/

namespace ConvexOrthogonal.Oracle
open Seam Angles
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {T : S.Skeleton} {u v : PoleSpec (Dart E)} {q : State u v}
  {i : Item E} {pin : D → Option Int} {P : Wiring.Pieces B A}

namespace Bundle

def Freezes (B : Bundle J D K E) (C : Finset J) :=
  ∀ j ∈ C, j ∈ B.keys ∧ ∃ k, B.model j = .frozen k

variable [DecidableEq J] [DecidableEq K] {C : Finset J}

def capKeys (B : Bundle J D K E) (C : Finset J) (k : K) :=
  B.keys.any (fun j => decide (j ∈ C) && (B.model j).key.contains k)

theorem capKeys_iff {k : K} :
    B.capKeys C k = true ↔ ∃ j ∈ B.keys, j ∈ C ∧ B.model j = .frozen k := by
  simp only [capKeys,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  cases B.model j <;> simp [Component.key,eq_comm]

theorem Freezes.exact_filter (freeze : B.Freezes C) (rows : A.Indexed q)
    {s : Requests A.child} :
    A.marked (B.capKeys C) s = true ↔
      ∀ j ∈ C, ∃ k, B.model j = .frozen k ∧ hasCap (s k) = true := by
  rw [Layout.marked_iff rows]
  constructor
  · intro test j hj
    obtain ⟨m,k,e⟩ := freeze j hj
    exact ⟨k,e,test k (capKeys_iff.mpr ⟨j,m,hj,e⟩)⟩
  · intro test k hk
    obtain ⟨j,_,hj,e⟩ := capKeys_iff.mp hk
    obtain ⟨t,eq,cap⟩ := test j hj
    obtain rfl := Component.frozen.inj (eq.symm.trans e)
    exact cap

end Bundle

namespace Wiring
variable [DecidableEq J] [DecidableEq K] [DecidableEq E]

theorem Readout.capCutOf (rd : W.Readout q T i) (idx : B.Indexed A q) (rows : A.Indexed q)
    (full : W.Complete q pin)
    (free : ∀ j x, B.model j = .lens x → Lens.CapFree (S.item j).2)
    (compatible : ∀ x ∈ W.joins, (A.prescription (B.before x)).Allows (S.join x))
    {C : Finset J}
    (capped : ∀ j ∈ C, ∃ b, kind (S.item j).2.kind b = .O ∧ 0 < caps (side (S.item j) b)) :
    A.CapCutOf (B.capKeys C) i := by
  have cut : B.Cut A S :=
    ⟨rd.keys,fun j => (rd.items j).1,fun j _ _ => (rd.items j).2,free⟩
  obtain ⟨f,z,s,pos,real,wr,join,keep⟩ := full.faces.write idx rows cut compatible
  have closed := rd.closed full.faces wr join
  have valid := full.valid closed keep
  have recs : A.Records f z s := ⟨pos,real,
    fun _ m => ⟨rd.sectors idx full wr valid join m,fun d _ => valid d⟩,
    closed,fun _ m => full.flat valid z m⟩
  refine ⟨f,z,s,recs,(Layout.marked_iff rows).mpr ?_,rd.corresponds wr join,?_⟩
  · intro k hk
    obtain ⟨j,_,hj,model⟩ := Bundle.capKeys_iff.mp hk
    have same := wr j
    rw [model] at same
    change S.item j = z k at same
    apply (hasCap_real (i:=z k) (real k).2).mpr
    rw [← same]
    exact capped j hj
  · have e := S.cost rd.edges.symm
    rw [rd.shape] at e
    exact Nat.le_trans (wr.cost idx rd.keys) (Nat.le_of_eq e.symm)

theorem Split.capCutOf (split : W.Split P i) (ports : Ports q i)
    (tags : W.Tagged q) (idx : B.Indexed A q) (fu : Fresh i u) (fv : Fresh i v)
    (records : Records P i q) (small : Small i) (rows : A.Indexed q)
    (full : W.Complete q pin) {eligible : Finset J}
    (unfrozen : Unfrozen B A eligible ((W.view P).additional i eligible))
    (prescribed : W.Prescribed P q) :
    A.CapCutOf (B.capKeys ((W.view P).additional i eligible)) i := by
  obtain ⟨S,T,rd,join,words⟩ := split.readout ports tags idx (records.marks ports fu fv) small
  refine rd.capCutOf idx rows full ?_ ?_ ?_
  · intro j x lens
    exact tags.free idx.all ports unfrozen lens _ (words j).1 (words j).2.1 (words j).2.2
  · rw [join]
    exact split.compatible ports idx rows fu fv records prescribed
  · intro j hj
    have carrier := List.mem_toFinset.mp (Finset.mem_inter.mp hj).1
    obtain ⟨b,hb,cap⟩ := ((W.view P).carrier_iff i j).mp carrier
    refine ⟨b,?_,?_⟩
    · rw [(words j).1]
      exact (tags.outer idx ports P _).mp hb
    · cases b
      · rw [side,(words j).2.1]; exact cap
      · rw [side,(words j).2.2]; exact cap

end Wiring
end ConvexOrthogonal.Oracle
