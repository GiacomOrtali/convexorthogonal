import ConvexOrthogonal.Preliminaries.Embedding
import ConvexOrthogonal.GeneralBiconnected.Compatibility
import ConvexOrthogonal.GeneralBiconnected.ThreeCaps

/-! §3.1 le:10. We reuse the word-only proof of §5.1 for local deletions.
The proof works on arbitrary finite incidence lists satisfying Plane.Incidences. -/
namespace ConvexOrthogonal
open Letter
namespace Normalization

def Uniform (w : Word) : Prop := ∃ x, w = List.replicate w.length x

private theorem split_or_uniform (w : Word) :
    Uniform w ∨ ∃ a b : Word, ∃ x : Letter, w = a ++ [x,x.flip] ++ b := by
  induction w with
  | nil => exact .inl ⟨F,rfl⟩
  | cons x w ih =>
    rcases ih with ⟨y,hy⟩ | ⟨a,b,c,h⟩
    · by_cases he : x = y
      · subst y
        exact .inl ⟨x, by rw [List.length_cons, List.replicate_succ, ← hy]⟩
      cases w with
      | nil => exact .inl ⟨x,rfl⟩
      | cons z zs =>
        rw [List.length_cons, List.replicate_succ] at hy
        have hz := (List.cons.inj hy).1
        have h : z = x.flip := by subst z; cases x <;> cases y <;> simp_all [Letter.flip]
        exact .inr ⟨[],zs,x, by rw [h]; rfl⟩
    · exact .inr ⟨x :: a,b,c,by rw [h]; rfl⟩

/-- Preservation in an arbitrary cut of a cyclic face. -/
private def Preserves (u v : Word) : Prop :=
  rot v = rot u ∧ ∀ (t : PathType) (a b : Word),
    CyclicNoPair t.critical (a ++ u ++ b) → CyclicNoPair t.critical (a ++ v ++ b)

private theorem Preserves.frame {u v : Word} (h : Preserves u v) (l r : Word) :
    Preserves (l ++ u ++ r) (l ++ v ++ r) := by
  refine ⟨by simp only [rot_append, h.1], ?_⟩
  intro t a b
  simpa only [List.append_assoc] using h.2 t (a ++ l) (r ++ b)

private theorem Preserves.join {u v p q : Word} (h : Preserves u v) (k : Preserves p q) :
    Preserves (u ++ p) (v ++ q) := by
  refine ⟨by rw [rot_append, h.1, k.1, rot_append], ?_⟩
  intro t a b hx
  have hn := h.2 t a (p ++ b) (by simpa only [List.append_assoc] using hx)
  have hn' := k.2 t (a ++ v) b (by simpa only [List.append_assoc] using hn)
  simpa only [List.append_assoc] using hn'

private theorem identity (w : Word) : Preserves w w := ⟨rfl, fun _ _ _ h => h⟩

private theorem cancel (x : Letter) : Preserves [x,x.flip] [] := by
  refine ⟨by cases x <;> rfl, ?_⟩
  intro t a b h
  have hn : Admissible t [x,x.flip] := by
    cases t <;> cases x <;> simp [Admissible, PathType.critical, Letter.flip,
      NoPair, pairs, caps, joinCount]
  have he : Admissible t [] := by simp [Admissible, NoPair, pairs, caps]
  have hd : Dominates t (summary []) (summary [x,x.flip]) :=
    ⟨by cases x <;> rfl, .inl rfl⟩
  have hh := Compatibility.compat_substitution_cyclic a b hn he hd h
  exact hh.1

private theorem delete_pair (a b : Word) (x : Letter) :
    Preserves (a ++ [x,x.flip] ++ b) (a ++ b) ∧
    Preserves (bar (a ++ [x,x.flip] ++ b)) (bar (a ++ b)) := by
  constructor
  · simpa using (cancel x).frame a b
  · have eq : bar [x,x.flip] = [x,x.flip] := by cases x <;> rfl
    rw [bar_append, bar_append, bar_append, eq]
    simpa using (cancel x).frame (bar b) (bar a)

variable {E : Type} {s s' : Shape E} {G : Plane E}
variable {outerTest : Bool}
private theorem boundary {l : List (Dart E)} (h : ∀ d, Preserves (s.chunk d) (s'.chunk d)) :
    Preserves (s.boundary l) (s'.boundary l) := by
  induction l with
  | nil => exact identity _
  | cons d l ih => exact (h d).join ih

private theorem cheaper (l : List E) (e : E) (h : e ∈ l)
    (lt : (s'.bends e).length < (s.bends e).length)
    (le : ∀ x, (s'.bends x).length ≤ (s.bends x).length) :
    (l.map (fun x => (s'.bends x).length)).sum < (l.map (fun x => (s.bends x).length)).sum := by
  have weak (k : List E) :
      (k.map (fun x => (s'.bends x).length)).sum ≤ (k.map (fun x => (s.bends x).length)).sum := by
    induction k with
    | nil => exact Nat.le_refl _
    | cons x k ih => exact Nat.add_le_add (le x) ih
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.add_lt_add_of_lt_of_le lt (weak l)
    · exact Nat.add_lt_add_of_le_of_lt (le x) (ih hm)

theorem uniform_of_best (hs : G.Convex s outerTest) (best : ∀ v, G.Convex v outerTest → G.cost s ≤ G.cost v)
    (e : E) (he : e ∈ G.edges) : Uniform (s.bends e) := by
  classical
  rcases split_or_uniform (s.bends e) with h | ⟨a,b,x,hx⟩
  · exact h
  let v : Shape E := { s with bends := fun f => if f = e then a ++ b else s.bends f }
  have step (d : Dart E) : Preserves (s.chunk d) (v.chunk d) := by
    apply (identity _).join
    by_cases h : d.1 = e
    · simp only [Shape.turns, v, h, hx, ↓reduceIte]
      split
      · exact (delete_pair a b x).2
      · exact (delete_pair a b x).1
    · simp only [Shape.turns, v, ite_eq_right h]
      exact identity _
  have ok : G.Convex v outerTest := by
    refine ⟨hs.1, fun q hq => ?_⟩
    obtain ⟨hr, hn⟩ := hs.2 q hq
    have hh := boundary (l := q.2) step
    refine ⟨hh.1.trans hr, ?_⟩
    -- For internal convexity alone nothing remains to check outside.
    split
    next hk =>
      rw [ite_eq_left hk] at hn
      simpa only [List.nil_append, List.append_nil] using
        hh.2 q.1 [] [] (by simpa only [List.nil_append, List.append_nil] using hn)
    next => trivial
  have lt : (v.bends e).length < (s.bends e).length := by simp [v, hx]; omega
  have weak (f : E) : (v.bends f).length ≤ (s.bends f).length := by
    by_cases h : f = e
    · subst f; exact Nat.le_of_lt lt
    · simp [v,h]
  exact False.elim (Nat.not_lt.mpr (best v ok) (cheaper G.edges e he lt weak))

/-- The complementary arc on an internal face is also linear noFF. -/
theorem turns_range (hs : G.Convex s outerTest) (d : Dart E) (hd : ∃ l ∈ G.inner, d ∈ l) :
    -1 ≤ rot (s.turns d) ∧ rot (s.turns d) ≤ 5 := by
  obtain ⟨l,hl,hm⟩ := hd
  obtain ⟨a,b,rfl⟩ := List.append_of_mem hm
  have hh := hs.2 (.I,a ++ d :: b) (by simp [Plane.faces, hl])
  have hh := (PathType.inner_word _ outerTest).mp hh
  let u := s.boundary a ++ (s.sector d).toList
  let v := s.boundary b
  have eq : s.boundary (a ++ d :: b) = u ++ (s.turns d ++ v) := by
    simp [u, v, Shape.boundary, Shape.chunk, List.append_assoc]
  rw [eq] at hh
  have hn := (cyclicNoPair_rotate F u _).mp hh.2
  rw [List.append_assoc] at hn
  have hp := (noPair_append _ _ _).mp ((cyclicNoPair_iff _ _).mp hn).1
  have ha := inner_bound _ hp.1
  have hb := inner_bound _ hp.2.1
  simp only [rot_append] at hh hb
  omega

private theorem abs_uniform {w : Word} (h : Uniform w) :
    rot w = (w.length : Int) ∨ rot w = -(w.length : Int) := by
  obtain ⟨x,hx⟩ := h
  have hrep (n : Nat) : rot (List.replicate n x) = if x = T then (n : Int) else -(n : Int) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, rot_cons, ih]
      cases x <;> simp [Letter.val] <;> omega
  have := hrep w.length
  rw [← hx] at this
  split at this <;> simp [this]

theorem fits_of_uniform [DecidableEq E] (hi : G.Incidences) (hs : G.Convex s outerTest)
    (hu : ∀ e ∈ G.edges, Uniform (s.bends e)) : G.Fits s := by
  intro e he
  have ha := turns_range hs _ (hi.forward e he)
  change -1 ≤ rot (s.bends e) ∧ rot (s.bends e) ≤ 5 at ha
  have hu' := abs_uniform (hu e he)
  unfold Plane.slots
  split
  · omega
  · next ho =>
    have hb := turns_range hs _ (hi.backward e he ho)
    change -1 ≤ rot (bar (s.bends e)) ∧ rot (bar (s.bends e)) ≤ 5 at hb
    rw [rot_bar] at hb
    omega

/-- Well-founded minimization of the original bend count. -/
theorem minimum {s : Shape E} (hs : G.Convex s outerTest) :
    ∃ v, G.Convex v outerTest ∧ ∀ u, G.Convex u outerTest → G.cost v ≤ G.cost u := by
  classical
  by_cases h : ∃ u, G.Convex u outerTest ∧ G.cost u < G.cost s
  · obtain ⟨u,hu,hlt⟩ := h
    exact minimum hu
  · exact ⟨s,hs,fun u hu => Nat.le_of_not_lt (fun lt => h ⟨u,hu,lt⟩)⟩
termination_by G.cost s

/-- le:10 on the combinatorial conditions of Tamassia and Sack. -/
theorem le_10 [DecidableEq E] (hi : G.Incidences) (h : ∃ s, G.Convex s outerTest) :
    ∃ v, G.Convex v outerTest ∧ (∀ u, G.Convex u outerTest → G.cost v ≤ G.cost u) ∧
      (∀ e ∈ G.edges, Uniform (v.bends e)) ∧ G.Fits v := by
  obtain ⟨s,hs⟩ := h
  obtain ⟨v,hv,best⟩ := minimum hs
  have hu := uniform_of_best hv best
  exact ⟨v,hv,best,hu,fits_of_uniform hi hv hu⟩

end Normalization
end ConvexOrthogonal
