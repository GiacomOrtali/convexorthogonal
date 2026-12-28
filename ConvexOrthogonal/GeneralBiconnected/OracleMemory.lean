import ConvexOrthogonal.GeneralBiconnected.OracleIndex
import ConvexOrthogonal.GeneralBiconnected.OracleCut

/-! §5.3.2 and §5.4. Index the cut paths on the same cyclic memory
arcs as the uncut rows. Only the capacity of the cut and two boundary
supplies are changed, even for one-corner paths. -/
namespace ConvexOrthogonal.Common.Choice.Index
variable {D V C F : Type} {G : Choice D} (I : G.Index V C F)
variable [DecidableEq C]

def broken (q : F) (c : C) : Prop :=
  (I.rule q).cut = true ∧ (I.boundary q).head? = some c

instance (q : F) (c : C) : Decidable (I.broken q c) := by unfold broken; infer_instance

def firstBit (q : F) (c : C) := if I.broken q c then (I.rule q).start else 0
def lastBit (q : F) (c : C) := if I.broken q (I.next c) then (I.rule q).finish else 0

def Memory (q : F) (c : C) (x : Int) := Bit x ∧ (I.broken q c → x = 0)

def Local (ρ p z : C → Int) (q : F) :=
  (∀ c ∈ I.boundary q, I.Memory q c (p c) ∧ 0 ≤ z c ∧ z c ≤ 2 ∧
    (I.rule q).ty.signed (ρ c) + (p c + I.firstBit q c) =
      (p (I.next c) + I.lastBit q c) + z c) ∧
  ((I.boundary q).map z).sum = (I.rule q).total

omit [DecidableEq C] in
private theorem radial {l : List C} {z : ℕ → ℤ} {Z : C → ℤ}
    (h : ∀ i (hi : i < l.length), z i = Z l[i]) :
    FaceArcs.radial l.length z = (l.map Z).sum := by
  apply congrArg List.sum
  apply List.ext_getElem (by simp)
  intro i hi hj
  rw [List.getElem_ofFn,List.getElem_map]
  exact h _ _

private theorem broken_at (q : F) (i : Nat) (hi : i < (I.boundary q).length) :
    I.broken q (I.boundary q)[i] ↔ (I.rule q).cut = true ∧ i = 0 := by
  rw [broken,List.head?_eq_getElem?,List.getElem?_eq_getElem (show 0 < (I.boundary q).length by omega),
    Option.some.injEq]
  exact and_congr_right (fun _ => ⟨fun h => by
    have := congrArg (I.boundary q).idxOf h
    rw [(I.f_unique q).idxOf_getElem,(I.f_unique q).idxOf_getElem] at this
    exact this.symm, by rintro rfl; rfl⟩)

theorem to_local (q : F) (ρ : C → ℤ)
    (h : (I.rule q).equations ((I.boundary q).map ρ)) :
    ∃ p z, I.Local ρ p z q := by
  obtain ⟨a,b,ends,p,z,rfl,rfl,rad,h0,step⟩ := h
  rw [List.length_map] at rad ends
  let l := I.boundary q
  let P := fun c => if I.broken q c then (0 : Int) else p (l.idxOf c)
  let Z := fun c => z (l.idxOf c)
  have idx (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := (I.f_unique q).idxOf_getElem i hi
  refine ⟨P,Z,?_,?_⟩
  · intro c hc
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hc
    obtain ⟨_,hz,hz',eq⟩ := step i (by simpa using hi)
    rw [List.getElem_map] at eq
    have bit : Bit (p i) := by
      cases i with
      | zero => exact h0
      | succ i => exact (step i (by rw [List.length_map]; omega)).1
    have m : I.Memory q l[i] (P l[i]) := by
      unfold Memory P
      rw [idx i hi]
      split
      · exact ⟨⟨le_rfl,by decide⟩,fun _ => rfl⟩
      · exact ⟨bit,fun h => absurd h (by assumption)⟩
    have before : P (I.boundary q)[i] + I.firstBit q (I.boundary q)[i] = p i := by
      unfold P firstBit
      rw [idx i hi]
      split
      · rename_i h
        obtain ⟨cut,rfl⟩ := (I.broken_at q i hi).mp h
        rw [Rule.endpoints,ite_eq_left cut] at ends
        exact (zero_add _).trans ends.1.symm
      · exact add_zero _
    have after : P (I.next (I.boundary q)[i]) + I.lastBit q (I.boundary q)[i] = p (i+1) := by
      unfold P lastBit
      rw [I.order]
      split
      · rename_i hj
        have no : ¬ I.broken q (I.boundary q)[i+1] := by simp [I.broken_at]
        rw [ite_eq_right no,ite_eq_right no,idx _ hj,add_zero]
      · rename_i hj
        have he : i+1 = (I.boundary q).length := by omega
        rw [he,idx 0 (by unfold l; omega)]
        simp only [I.broken_at,and_true]
        unfold Rule.endpoints at ends
        split at ends
        · rename_i hc; rw [ite_eq_left hc,ite_eq_left hc,zero_add,ends.2]
        · rename_i hc; rw [ite_eq_right hc,ite_eq_right hc,add_zero,ends]
    unfold Z
    rw [idx i hi,before,after]
    exact ⟨m,hz,hz',eq⟩
  · rw [← radial (z:=z) (fun i hi => (congrArg z (idx i hi)).symm)]
    exact rad

theorem of_local (q : F) (ρ p z : C → ℤ) (hv : (I.rule q).Valid (I.boundary q).length)
    (h : I.Local ρ p z q) : (I.rule q).equations ((I.boundary q).map ρ) := by
  let l := I.boundary q
  let r := I.rule q
  let finish := if h₀ : 0 < l.length then
      p l[0] + (if I.broken q l[0] then r.finish else 0)
    else r.finish
  let P := fun i : Nat => if hi : i < l.length then p l[i] + I.firstBit q l[i] else finish
  let Z := fun i : Nat => if hi : i < l.length then z l[i] else 0
  have P_at (i) (hi : i < l.length) : P i = p l[i] + I.firstBit q l[i] := dite_eq_left hi
  have Z_at (i) (hi : i < l.length) : Z i = z l[i] := dite_eq_left hi
  have P_end : P l.length = finish := dite_eq_right (Nat.lt_irrefl _)
  have last : ∀ i (hi : i < l.length),
      P (i+1) = p (I.next l[i]) + I.lastBit q l[i] := by
    intro i hi
    unfold lastBit l
    rw [I.order]
    split
    · rename_i hj
      rw [P_at _ hj]
      have no : ¬ I.broken q (I.boundary q)[i+1] := by simp [I.broken_at]
      unfold firstBit
      rw [ite_eq_right no,ite_eq_right no]
    · rename_i hj
      have e : i+1 = l.length := by unfold l at *; omega
      rw [e,P_end]
      exact dite_eq_left (show 0 < l.length by omega)
  have endpoints : r.endpoints (P 0) (P l.length) := by
    rw [P_end,Rule.endpoints]
    by_cases h₀ : 0 < l.length
    · rw [P_at _ h₀,show finish = _ from dite_eq_left h₀]
      have first : I.broken q l[0] ↔ r.cut = true :=
        (I.broken_at q 0 h₀).trans (and_iff_left rfl)
      unfold firstBit
      split
      · rename_i cut
        have b := first.mpr cut
        have zero := (h.1 _ (List.getElem_mem h₀)).1.2 b
        rw [ite_eq_left b,ite_eq_left b,zero,zero_add,zero_add]
        exact ⟨rfl,rfl⟩
      · rename_i cut
        have no := mt first.mp cut
        rw [ite_eq_right no,ite_eq_right no]
    · have he : (I.boundary q).length = 0 := Nat.eq_zero_of_not_pos h₀
      rw [he] at hv
      have eq : r.start = r.finish := Rule.empty hv
      have hP : P 0 = finish := dite_eq_right h₀
      have hF : finish = r.finish := dite_eq_right h₀
      rw [hP,hF,eq]
      split <;> simp
  have bit (i : Nat) (hi : i ≤ l.length) : Bit (P i) := by
    rcases Nat.eq_or_lt_of_le hi with rfl | lt
    · rw [P_end]
      unfold finish
      split
      · rename_i h₀
        have mem := (h.1 _ (List.getElem_mem h₀)).1
        split
        · rename_i br; rw [mem.2 br,zero_add]; exact r.bit_finish
        · rw [add_zero]; exact mem.1
      · exact r.bit_finish
    · rw [P_at i lt]
      have mem := (h.1 _ (List.getElem_mem lt)).1
      unfold firstBit
      split
      · rename_i br; rw [mem.2 br,zero_add]; exact r.bit_start
      · rw [add_zero]; exact mem.1
  refine ⟨_,_,endpoints,P,Z,rfl,?_,?_,bit 0 (Nat.zero_le _),?_⟩
  · rw [List.length_map]
  · rw [List.length_map,radial Z_at]
    exact h.2
  · intro i hi
    rw [List.length_map] at hi
    obtain ⟨_,lo,up,eq⟩ := h.1 _ (List.getElem_mem hi)
    rw [last i hi,Z_at i hi,P_at i hi,List.getElem_map]
    exact ⟨last i hi ▸ bit (i+1) hi,lo,up,eq⟩

theorem global_iff (ρ : C → ℤ) (hg : G.Indexed) :
    (∀ q, (I.rule q).equations ((I.boundary q).map ρ)) ↔
      ∃ p z, ∀ q, I.Local ρ p z q := by
  constructor
  · intro all
    choose p z spec using fun q => I.to_local q ρ (all q)
    refine ⟨fun c => p (I.face c) c,fun c => z (I.face c) c,?_⟩
    intro q
    constructor
    · intro c hc
      simp only [I.same_face,(I.on_face c q).mp hc]
      exact (spec q).1 c hc
    · have eq : (I.boundary q).map (fun c => z (I.face c) c) = (I.boundary q).map (z q) :=
        List.map_congr_left (fun c hc => by rw [(I.on_face _ _).mp hc])
      rw [eq]
      exact (spec q).2
  · rintro ⟨p,z,all⟩ q
    have mem := (I.face_lists _).mpr ⟨q,rfl⟩
    exact I.of_local q ρ p z (by simpa using hg.requests _ mem) (all q)

end ConvexOrthogonal.Common.Choice.Index
