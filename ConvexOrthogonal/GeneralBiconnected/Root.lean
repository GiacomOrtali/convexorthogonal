import ConvexOrthogonal.Preliminaries.Embedding
import ConvexOrthogonal.Preliminaries.Expansions
import ConvexOrthogonal.GeneralBiconnected.ThreeCaps

/-!
# §5.1, choosing a root edge (`le:three-cap-root`)

A cap cut may lie inside the list of bends on an edge, at an incident
sector, or next to any number of flats. We locate a real dart at the cut.
After deleting that dart, a walk avoiding it cannot straddle the cut.
This last assertion concerns contiguous portions of the original outer
walk. The identification of the type-O path of a restricted representation
with such a portion is the embedding part of `le:22`.
-/
namespace ConvexOrthogonal
open Letter
variable {E N V : Type}

/-- Read every bend of the path, omitting the departure pole's sector.
The arrival pole's sector is absent already from the last dart's chunk. -/
def Shape.pathWord (s : Shape E) : List (Dart E) → Word
  | [] => []
  | d :: ds => s.turns d ++ s.boundary ds

theorem Shape.path_infix (s : Shape E) (p l : List (Dart E)) (h : List.IsInfix p l) :
    List.IsInfix (s.pathWord p) (s.boundary l) := by
  have hp : List.IsInfix (s.pathWord p) (s.boundary p) := by
    cases p with
    | nil => exact ⟨[], [], rfl⟩
    | cons d ds =>
      refine ⟨(s.sector d).toList, [], ?_⟩
      simp [pathWord, boundary, chunk, List.append_assoc]
  apply hp.trans
  obtain ⟨a, b, rfl⟩ := h
  exact ⟨s.boundary a, s.boundary b, by simp [boundary]⟩

namespace ThreeCaps

/-- Pull a cut of a concatenated word back to a dart and a cut within its
chunk. Either part of the split chunk, or even the entire chunk, may be empty. -/
theorem locate_cut (s : Shape E) (l : List (Dart E)) (h : l ≠ []) (u v : Word)
    (cut : u ++ v = s.boundary l) :
    ∃ a b d x y, l = a ++ d :: b ∧ s.chunk d = x ++ y ∧
      u = s.boundary a ++ x ∧ v = y ++ s.boundary b := by
  induction l generalizing u with
  | nil => contradiction
  | cons d ds ih =>
    by_cases empty : ds = []
    · subst ds
      exact ⟨[], [], d, u, v, rfl, by simpa [Shape.boundary] using cut.symm,
        rfl, by simp [Shape.boundary]⟩
    change u ++ v = s.chunk d ++ s.boundary ds at cut
    rcases List.append_eq_append_iff.mp cut with ⟨y, eq, hy⟩ | ⟨u', eq, hu⟩
    · exact ⟨[], ds, d, u, y, rfl, eq, rfl, hy⟩
    · obtain ⟨a, b, e, x, y, he, hc, hp, hs⟩ := ih empty u' hu.symm
      refine ⟨d::a, b, e, x, y, by rw [he]; rfl, hc, ?_, hs⟩
      simp [eq, hp, Shape.boundary, List.append_assoc]

section Avoidance
variable {α : Type} {p a b : List α} {d : α}

private theorem prefix_before (h : List.IsPrefix p (a ++ d :: b)) (avoid : d ∉ p) :
    List.IsPrefix p a := by
  obtain ⟨t, eq⟩ := h
  rcases List.append_eq_append_iff.mp eq with ⟨x, hx, _⟩ | ⟨x, hx, he⟩
  · exact ⟨x, hx.symm⟩
  · cases x with
    | nil => exact ⟨[], by simp [hx]⟩
    | cons y ys =>
      have hd : d = y := (List.cons.inj he).1
      exact (avoid (by simp [hx, hd])).elim

/-- A factor avoiding a particular dart is on just one side of it. -/
theorem infix_avoids (h : List.IsInfix p (a ++ d :: b)) (avoid : d ∉ p) :
    List.IsInfix p a ∨ List.IsInfix p b := by
  induction a with
  | nil =>
    rcases List.infix_cons_iff.mp h with hp | hb
    · exact .inl (prefix_before (a := []) hp avoid).isInfix
    · exact .inr hb
  | cons x a ih =>
    rcases List.infix_cons_iff.mp h with hp | h'
    · exact .inl (prefix_before (a := x :: a) hp avoid).isInfix
    · exact (ih h').imp_left List.infix_cons

/-- Even a path crossing the initial cut becomes a linear factor after
cutting at an edge it avoids. No simplicity hypothesis is needed. -/
theorem after_cut {l : List α} (e : l = a ++ d :: b)
    (h : List.IsInfix p (l ++ l)) (avoid : d ∉ p) : List.IsInfix p (b ++ a) := by
  have he : l ++ l = a ++ d :: ((b ++ a) ++ d :: b) := by simp [e, List.append_assoc]
  rw [he] at h
  rcases infix_avoids h avoid with ha | h'
  · exact ha.trans List.infix_append_right
  rcases infix_avoids h' avoid with hba | hb
  · exact hba
  · exact hb.trans List.infix_append_left
end Avoidance

/-- The selected dart is an occurrence in the original face list and its
edge identifier belongs to the graph. The stronger infix assertion keeps
even the initial sector of the complementary path. -/
theorem root_dart {G : Plane E} {s : Shape E} (hi : G.Incidences) (hs : G.Convex s) :
    ∃ a b d, G.outer = a ++ d :: b ∧ d.1 ∈ G.edges ∧
      ∀ w, List.IsInfix w (s.boundary (b ++ a)) → NoPair T w ∧ caps w ≤ 3 := by
  have ho : (PathType.O, G.outer) ∈ G.faces := by simp [Plane.faces]
  have hw : rot (s.boundary G.outer) = -4 ∧ CyclicNoPair T (s.boundary G.outer) := hs.2 _ ho
  have hn : G.outer ≠ [] := by
    intro e
    have := hw.1
    rw [e] at this
    contradiction
  obtain ⟨u, v, he, _, _, _, hall⟩ := exists_three_cap_cut _ hw.2 hw.1
  obtain ⟨a, b, d, x, y, hd, _, hu, hv⟩ := locate_cut s _ hn u v he.symm
  have hm : d ∈ G.outer := by rw [hd]; simp
  refine ⟨a, b, d, hd, hi.listed _ ho d hm, ?_⟩
  intro w h
  apply hall
  apply h.trans
  exact ⟨y, x, by simp [hu, hv, Shape.boundary, List.append_assoc]⟩

end ThreeCaps

namespace SPQR.Data
variable (D : Data N E V)

/-- Descendants of an oriented tree edge, including the edge itself. -/
inductive Descendant (x y : N) : N → N → Prop
  | root : Descendant x y x y
  | child {a b c} : Descendant x y a b → D.tree.adj c a → c ≠ b → Descendant x y c a

theorem Descendant.subset {D : Data N E V} {x y a b : N}
    (h : D.Descendant x y a b) {e : E} (he : D.expansion a b e) : D.expansion x y e := by
  induction h with
  | root => exact he
  | child _ ca cb ih => exact ih (Tree.nested ca cb he)

/-- `le:three-cap-root`. For the complementary expansion and every descendant
we quantify over all contiguous outer paths made of its edges. No bound on
the chosen edge's own word is imposed. -/
theorem le_three_cap_root {G : Plane E} {s : Shape E} (hi : G.Incidences) (hs : G.Convex s) :
    ∃ a b d, G.outer = a ++ d :: b ∧ d.1 ∈ G.edges ∧
      (NoPair T (s.pathWord (b ++ a)) ∧ caps (s.pathWord (b ++ a)) ≤ 3) ∧
      ∀ x, D.tree.adj (D.q d.1) x → ∀ u v, D.Descendant x (D.q d.1) u v →
        ∀ p : List (Dart E), List.IsInfix p (G.outer ++ G.outer) →
          (∀ e ∈ p, D.expansion u v e.1) →
          NoPair T (s.pathWord p) ∧ caps (s.pathWord p) ≤ 3 := by
  obtain ⟨a, b, d, hd, he, bound⟩ := ThreeCaps.root_dart hi hs
  refine ⟨a, b, d, hd, he, bound _ (s.path_infix _ _ (List.infix_refl _)), ?_⟩
  intro x hx u v h p hp belongs
  have avoid : d ∉ p := fun hm =>
    (D.complement d.1 hx d.1).mp (h.subset (belongs d hm)) rfl
  exact bound _ (s.path_infix _ _ (ThreeCaps.after_cut hd hp avoid))

end SPQR.Data
end ConvexOrthogonal
