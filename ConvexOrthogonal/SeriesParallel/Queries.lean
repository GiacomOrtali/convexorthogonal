import ConvexOrthogonal.SeriesParallel.EdgeTable

/-! §§4.5, 5.6. Convert an exact or dominance lookup at closure to a
finite scan of states. Only the complement is queried in dominance mode.
The check on its right path reads the cap count from the summary. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table
variable {D : Type} {u v : PoleSpec D} {t q : State u v}

def Relates (three : Bool) (t q : State u v) :=
  if three then t.DominatesState q else t = q

theorem Relates.dominates {b : Bool} (h : Relates b t q) : t.DominatesState q := by
  cases b
  · have eq : t = q := h
    rw [eq]; exact q.dominates_refl
  · exact h

def allowed (three : Bool) (a : Split) (k : Key) (q : State u v) : Bool :=
  decide (q.kind = .IO ∧ (q.portU.alpha : Int) = a.u ∧ (q.portV.alpha : Int) = a.v ∧
    (q.L,q.R) = k ∧ (three = true → (Counts.recover .O q.R).ff ≤ 3))

theorem cap_test (hk : q.kind = .IO) :
    (Counts.recover .O q.R).ff ≤ 3 ↔ q.ThreeCapState := by
  obtain ⟨l,hl,el⟩ := q.realL
  obtain ⟨r,hr,er⟩ := q.realR
  rw [← three_state q ⟨l,r⟩ ⟨hl,hr⟩ el er]
  rw [hk] at hr ⊢
  have ho : Admissible .O r := hr
  rw [← er,Counts.recover_summary .O r ho]
  simp [types,Types.Three,PairType.left,PairType.right,Counts.read]

theorem allowed_iff {three : Bool} {a : Split} {k : Key} :
    allowed three a k q = true ↔ q.kind = .IO ∧ (q.portU.alpha : Int) = a.u ∧
      (q.portV.alpha : Int) = a.v ∧ (q.L,q.R) = k ∧ (three = true → q.ThreeCapState) := by
  rw [allowed,decide_eq_true_eq]
  by_cases hk : q.kind = .IO
  · rw [cap_test hk]
  · simp [hk]

theorem request_states {x : Sides} (hk : t.kind = .IO)
    (hx : (types .IO).Valid x) (hl : summary x.L = t.L) (hr : summary x.R = t.R)
    (three : Bool) (k : Key) :
    (∃ y, Request three x y ∧ key y = k) ↔
      ∃ q, Relates three t q ∧ (q.L,q.R) = k ∧ (three = true → q.ThreeCapState) := by
  cases three with
  | false =>
    constructor
    · rintro ⟨y,h,rfl⟩
      have eq : x = y := h
      exact ⟨t,rfl,by rw [← eq,key,hl,hr],by simp⟩
    · rintro ⟨q,h,rfl,_⟩
      have eq : t = q := h
      exact ⟨x,rfl,by rw [← eq,key,hl,hr]⟩
  | true =>
    constructor
    · rintro ⟨y,h,rfl⟩
      have req : (types .IO).Better x y ∧ (types .IO).Three y := h
      have vl := req.1.1.2.1
      have vr := req.1.2.2.1
      have dl := req.1.1.2.2
      have dr := req.1.2.2.2
      rw [hl] at dl
      rw [hr] at dr
      let q : State u v := {
        portU := t.portU,portV := t.portV, kind := .IO
        L := summary y.L,R := summary y.R
        realL := ⟨_,vl,rfl⟩,realR := ⟨_,vr,rfl⟩
        balance := by rw [← dl.1, ← dr.1]; exact t.balance }
      have ht : t.DominatesState q := ⟨rfl,rfl,hk,by rw [hk]; exact dl,by rw [hk]; exact dr⟩
      exact ⟨q,ht,rfl,fun _ => (three_state q y ⟨vl,vr⟩ rfl rfl).mp req.2⟩
    · rintro ⟨q,h,rfl,hq⟩
      obtain ⟨l,vl,sl⟩ := q.realL
      obtain ⟨r,vr,sr⟩ := q.realR
      let y : Sides := ⟨l,r⟩
      have cap := (three_state q y ⟨vl,vr⟩ sl sr).mpr (hq rfl)
      obtain ⟨_,_,eq,dl,dr⟩ := h.dominates
      rw [← eq,hk] at cap vl vr
      rw [hk,← hl,← sl] at dl
      rw [hk,← hr,← sr] at dr
      have req : (types .IO).Better x y :=
        ⟨⟨hx.1,vl,dl⟩,⟨hx.2,vr,dr⟩⟩
      exact ⟨y,show (types .IO).Better x y ∧ (types .IO).Three y from ⟨req,cap⟩,
        by simp [key,y,sl,sr]⟩

def project [DecidableEq D] (three : Bool) (C : State u v → Cost) (a : Split) (k : Key) :=
  best (Enumeration.all u v) fun q => if allowed three a k q then C q else none

theorem project_iff [DecidableEq D] {three : Bool} {C : State u v → Cost}
    {a : Split} {k : Key} {n : Nat} :
    Below (project three C a k) n ↔ ∃ q, allowed three a k q = true ∧ Below (C q) n := by
  rw [project,best_iff]
  constructor
  · rintro ⟨q,_,h⟩
    split at h
    · exact ⟨q,by assumption,h⟩
    · simp [Below] at h
  · rintro ⟨q,ok,h⟩
    exact ⟨q,Enumeration.mem_all _,by rw [ite_eq_left ok]; exact h⟩

end ConvexOrthogonal.Plane.Removal
