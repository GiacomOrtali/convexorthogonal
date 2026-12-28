import ConvexOrthogonal.GeneralBiconnected.Streaming
import ConvexOrthogonal.GeneralBiconnected.RTrials

/-! §5.5. Depth-first minimization over the two mirrors and the
exceptional sets. The stored certificate consists of a mirror bit
and at most three child names. Re-evaluating that particular pattern
suffices to recover the remaining discrete data. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Table Plane.Removal Oracle MessageBounds
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} [DecidableEq E]

namespace Pattern
variable (p : Pattern J L d q) (sub : Inputs L d)

def attempt (s : p.shape.layout.Setting) : Cost :=
  let Z := (p.make s).make
  (Z.collect sub).bind (fun fees => (Z.make sub fees).run (@Engine.enumerate _ p.equality))

def score := best p.settings (p.attempt sub)

theorem score_iff (b : Nat) :
    Below (p.score sub) b ↔
      ∃ s, p.keep s ∧ ∃ ns, (p.make s).make.collect sub = some ns ∧
        Below (((p.make s).make.make sub ns).run (@Engine.enumerate _ p.equality)) b := by
  rw [score,best_iff]
  apply exists_congr
  intro s
  rw [p.mem,attempt]
  cases (p.make s).make.collect sub <;> simp [Below]

end Pattern

theorem Batch.run_below (B : Batch J L d q) (sub : Inputs L d) (b : Nat) :
    Below (B.catalog.run B.engines sub) b ↔
      ∃ i ∈ B.list, Below ((B.pattern i).score sub) b := by
  rw [Catalog.run,best_iff]
  constructor
  · rintro ⟨⟨⟨i,s⟩,ns⟩,hj,le⟩
    change ((⟨i,s⟩ : B.Key),ns) ∈ (B.catalog.choices.filterMap fun k =>
      ((B.catalog.atIndex k).collect sub).map (fun fees => (k,fees))) at hj
    obtain ⟨k,hk,e⟩ := List.mem_filterMap.mp hj
    obtain ⟨_,eq,e⟩ := Option.map_eq_some_iff.mp e
    cases e
    obtain ⟨hi,hs⟩ := (B.mem i s).mp hk
    exact ⟨i,hi,((B.pattern i).score_iff sub b).mpr ⟨s,hs,ns,eq,le⟩⟩
  · rintro ⟨i,hi,le⟩
    obtain ⟨s,hs,ns,e,le⟩ := ((B.pattern i).score_iff sub b).mp le
    refine ⟨((⟨i,s⟩ : B.Key),ns),?_,le⟩
    change ((⟨i,s⟩ : B.Key),ns) ∈ (B.catalog.choices.filterMap fun k =>
      ((B.catalog.atIndex k).collect sub).map (fun fees => (k,fees)))
    exact List.mem_filterMap.mpr ⟨_,(B.mem i s).mpr ⟨hi,hs⟩,
      Option.map_eq_some_iff.mpr ⟨ns,e,rfl⟩⟩

namespace Schemes
variable [DecidableEq J] (S : Schemes J L d q) (sub : Inputs L d)

def test (b : Bool) (C : Finset J) : Winner (Bool × Finset J) :=
  (S.create b C).bind fun p => (p.score sub).map fun n => (n,b,C)

def reduce : Winner (Bool × Finset J) :=
  stream 3 (S.candidates true) (S.test sub true)
    (stream 3 (S.candidates false) (S.test sub false) none)

omit [DecidableEq J] in
theorem test_iff (b : Bool) (C : Finset J) (n) :
    Below (price (S.test sub b C)) n ↔
      ∃ p, S.create b C = some p ∧ Below (p.score sub) n := by
  unfold test
  cases h : S.create b C with
  | none => simp [price,Below]
  | some p => simp [price,Below]

theorem reduce_eq : price (S.reduce sub) = S.batch.catalog.run S.batch.engines sub := by
  apply Table.ext
  intro n
  rw [reduce,stream_iff,stream_iff,S.batch.run_below]
  simp only [show Below (price (none : Winner (Bool × Finset J))) n ↔ False by
    simp [price,Below],false_or,S.test_iff]
  constructor
  · rintro (⟨C,h,p,e,le⟩|⟨C,h,p,e,le⟩)
    · rw [← List.mem_toFinset,choices_list] at h
      obtain ⟨i,hi,rfl⟩ := (S.present p).mpr ⟨false,C,h,e⟩
      exact ⟨i,hi,le⟩
    · rw [← List.mem_toFinset,choices_list] at h
      obtain ⟨i,hi,rfl⟩ := (S.present p).mpr ⟨true,C,h,e⟩
      exact ⟨i,hi,le⟩
  · rintro ⟨i,hi,le⟩
    obtain ⟨b,C,h,e⟩ := (S.present _).mp ⟨i,hi,rfl⟩
    rw [← choices_list,List.mem_toFinset] at h
    cases b
    · exact .inl ⟨C,h,_,e,le⟩
    · exact .inr ⟨C,h,_,e,le⟩

end Schemes
end ConvexOrthogonal.SPQR.Mixed
