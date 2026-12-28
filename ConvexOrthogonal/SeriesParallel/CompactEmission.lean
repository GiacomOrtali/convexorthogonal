import ConvexOrthogonal.SeriesParallel.CompactUnique

/-!
§4.5 th:28. The emitter makes one visit per selected node and
does bounded work at that node. We charge three passes per directed
word for orientation, and five passes over each completed block
for the lengths, tails, last sectors and list appends. Forming a
cons cell or reading a record field is constant time.
-/
namespace ConvexOrthogonal.Recover.Compact
variable {E : Type} {H : Plane E} {u v : PoleSpec (Dart E)} {P : Region E}
    {s : State u v} {n : Nat}

namespace Choice

def emission {u v : PoleSpec (Dart E)} {P : Region E} {s : State u v} {n : Nat}
    (t : Choice E P s n) : Nat :=
  match t with
  | .edge _ word .. => 2+3*word.length
  | .series _ _ _ a b _ _ =>
    emission a + emission b + (9+5*a.stop.order.length+5*b.start.order.length)
  | .parallel _ _ _ _ a b _ _ => emission a + emission b + 1
  | .triple _ _ _ _ _ a b c _ _ => emission a + emission b + emission c + 1

theorem emission_le (t : Choice E P s n) : t.emission ≤ 49*t.visits := by
  induction t with
  | edge => rw [emission,visits]; omega
  | series _ _ _ a b _ _ ha hb =>
    have := a.stop.degree_le_four
    have := b.start.degree_le_four
    rw [emission,visits]
    omega
  | parallel => rw [emission,visits]; omega
  | triple => rw [emission,visits]; omega

theorem bounded_words (t : Choice E P s n) :
    ∀ a ∈ t.records.words, a.2.length ≤ 7 := by
  induction t with
  | edge d word hu hv ok cost short =>
    simp only [records,Tape.put,Tape.empty,List.mem_singleton]
    rintro a rfl
    split <;> simp [short,bar_length]
  | series _ _ _ a b _ _ ha hb | parallel _ _ _ _ a b _ _ ha hb =>
    intro x h
    exact (List.mem_append.mp h).elim (ha _) (hb _)
  | triple _ _ _ _ _ a b c _ _ ha hb hc =>
    intro x h
    exact (List.mem_append.mp h).elim
      (fun h => (List.mem_append.mp h).elim (ha _) (hb _)) (hc _)

end Choice

namespace Certificate
variable (c : Certificate H n)

def emission := c.tree.emission + (9+5*c.s.portU.order.length+5*c.s.portV.order.length)

theorem emission_le : c.emission ≤ 49*c.visits := by
  have := c.tree.emission_le
  have := c.s.portU.degree_le_four
  have := c.s.portV.degree_le_four
  rw [emission,visits]
  omega

theorem bounded_words : ∀ a ∈ c.draw.data.words, a.2.length ≤ 7 := by
  rw [c.draw_eq]
  intro a ha
  rcases List.mem_cons.mp ha with rfl|h
  · exact c.short
  · exact c.tree.bounded_words _ h

end Certificate
end ConvexOrthogonal.Recover.Compact
