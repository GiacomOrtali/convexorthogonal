import ConvexOrthogonal.SeriesParallel.VariableClosure
import ConvexOrthogonal.SeriesParallel.EnumeratedTables

/-! §§4.5, 5.6. Compute the full table of the root edge, in either
storage direction. Distinguish the seven-letter bound for this edge
from the three-cap restriction on complement queries. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table
variable {E : Type}

def edgeLookup (k : Key) : Cost :=
  best (Chain.words 7) fun w =>
    if Chain.Bounded 4 .O w ∧ (summary w,summary (bar w)) = k
    then some w.length else none

theorem edgeLookup_iff {k : Key} {b : Nat} :
    Below (edgeLookup k) b ↔
      ∃ w, Admissible .O w ∧ (summary w,summary (bar w)) = k ∧ w.length ≤ b := by
  rw [edgeLookup,best_iff]
  constructor
  · rintro ⟨w,_,h⟩
    split at h
    next ht =>
      exact ⟨w,(Chain.bounded_four _ _).mp ht.1,ht.2,by simpa [Below] using h⟩
    next => simp [Below] at h
  · rintro ⟨w,hw,rfl,le⟩
    obtain ⟨z,hz,eq,hc,len,short⟩ := shorten_outer w hw.1
    have := hw.2 rfl
    have bnd : Chain.Bounded 4 .O z := (Chain.bounded_four _ _).mpr ⟨hz,fun _ => by omega⟩
    exact ⟨z,(Chain.mem_words _ _).mpr (by omega),z.length,
      by rw [ite_eq_left ⟨bnd,by rw [eq,summary_bar eq]⟩],Nat.le_trans len le⟩

private theorem right_eq (d : Dart E) (w : Word) :
    (edgeWords d w).R = bar (edgeWords d w).L ∧ (edgeWords d w).L.length = w.length := by
  obtain ⟨e,b⟩ := d
  cases b <;> simp [edgeWords,edgeSides,Shape.turns,Dart.twin,bar_length]

private theorem left_input (d : Dart E) (w : Word) :
    ∃ z, (edgeWords d z).L = w ∧ z.length = w.length := by
  obtain ⟨e,b⟩ := d
  cases b with
  | false => exact ⟨w,rfl,rfl⟩
  | true => exact ⟨bar w, bar_bar _,bar_length _⟩

theorem edgeLookup_correct (d : Dart E) : edgeLookup = edgeTable d := by
  funext k
  apply Table.ext
  intro b
  rw [edgeLookup_iff,edgeTable,exact_below]
  constructor
  · rintro ⟨w,hw,rfl,le⟩
    obtain ⟨z,hl,len⟩ := left_input d w
    have hr := (right_eq d z).1.trans (congrArg bar hl)
    have had : Admissible .I (bar w) :=
      ⟨(noPair_bar .F _).mpr hw.1,fun e => by contradiction⟩
    refine ⟨z,⟨?_,?_⟩,by omega⟩
    · exact ⟨hl.symm ▸ hw,hr.symm ▸ had⟩
    · rw [key,hl,hr]
  · rintro ⟨z,⟨hz,rfl⟩,le⟩
    obtain ⟨hr,hl⟩ := right_eq d z
    exact ⟨_,hz.1,by rw [key,hr],hl ▸ le⟩

theorem edge_candidates : (Chain.words 7).length = 255 := by
  have := Chain.words_count 7
  omega

end ConvexOrthogonal.Plane.Removal
