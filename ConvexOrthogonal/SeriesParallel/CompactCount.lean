import ConvexOrthogonal.SeriesParallel.CompactTrace

/-!
§4.5 th:28. Read the leaves as a list only in the specification.
The ordered choice tree contains every real edge of its expansion
exactly once and uses at most twice as many records as leaves.
-/
namespace ConvexOrthogonal.Recover.Compact.Choice
open Region
variable {E : Type} {u v : PoleSpec (Dart E)} {P Q : Region E}
    {n : Nat} {s : State u v}

/-- Analysis only. The compact constructor does not append lists. -/
def labels {u v : PoleSpec (Dart E)} {P : Region E} {s : State u v} {n : Nat}
    (t : Choice E P s n) : List E :=
  match t with
  | .edge d _ _ _ _ _ _ => [d.1]
  | .series _ _ _ a b _ _ => (labels a) ++ (labels b)
  | .parallel _ _ _ _ a b _ _ => (labels a) ++ (labels b)
  | .triple _ _ _ _ _ a b c _ _ => (labels a) ++ (labels b) ++ (labels c)

def visits {u v : PoleSpec (Dart E)} {P : Region E} {s : State u v} {n : Nat}
    (t : Choice E P s n) : Nat :=
  match t with
  | .edge .. => 1
  | .series _ _ _ a b _ _ => (visits a) + (visits b) + 1
  | .parallel _ _ _ _ a b _ _ => (visits a) + (visits b) + 1
  | .triple _ _ _ _ _ a b c _ _ => (visits a) + (visits b) + (visits c) + 1

theorem visits_le (t : Choice E P s n) : t.visits + 1 ≤ 2*t.labels.length := by
  induction t <;> simp only [visits,labels,List.length_append,List.length_cons,List.length_nil] <;> omega

private theorem transport {p q : List E} (b : Built P s n) (inc : Incl P Q)
    (h : Tracks P p) (e : Tracks Q q) : p.Perm q :=
  (h _ _ _ b.member).1.symm.trans (e _ _ _ (inc _ _ _ b.member)).1

theorem labels_perm [DecidableEq E] (t : Choice E P s n) {es : List E}
    (h : Tracks P es) : t.labels.Perm es := by
  induction t generalizing es with
  | edge d word hu hv ok cost short =>
    exact (h (ConvexOrthogonal.Q.graph d) _ _ ⟨rfl,rfl,rfl⟩).1
  | series dis dx dy a b ok cost ha hb =>
    have g := glueS dis dx dy a.decode b.decode ok cost
    obtain ⟨p,q,hp,hq,_⟩ := dis
    exact ((ha hp).append (hb hq)).trans
      (transport g (fun _ _ _ m => m) (hp.series hq) h)
  | parallel inc dis dx dy a b ok cost ha hb =>
    have g := glueP dis dx dy a.decode b.decode ok cost
    obtain ⟨p,q,hp,hq,_⟩ := dis
    exact ((ha hp).append (hb hq)).trans (transport g inc (hp.parallel hq) h)
  | triple inc dis dx dy dz a b c ok cost ha hb hc =>
    have g := glue3 dis dx dy dz a.decode b.decode c.decode ok cost
    obtain ⟨p,q,r,hp,hq,hr,_⟩ := dis
    exact (((ha hp).append (hb hq)).append (hc hr)).trans
      (transport g inc (hp.triple hq hr) h)

end ConvexOrthogonal.Recover.Compact.Choice
