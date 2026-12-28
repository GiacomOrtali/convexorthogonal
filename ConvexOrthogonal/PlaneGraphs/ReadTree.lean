import ConvexOrthogonal.Conclusions.InnerInvocation

/-! §§3.4 and 6. Check both artificial arcs for each non-root
vertex by a single traversal of the uncontracted vertex indices.
Revisiting the outer collector under contraction causes no problem.
Charge eight record operations per subdivision network node for
enumeration, projection to a contracted node and both probes. -/
namespace ConvexOrthogonal.Plane.Report
variable {X Y : Type}

abbrev Added (r : Y) := {y // y ≠ r} ⊕ {y // y ≠ r}

def checkNode [DecidableEq Y] (r : Y) (g : Added r → ℤ) (y : Y) : Bool :=
  if h : y = r then true else
    decide (g (.inl ⟨y,h⟩) = 0) && decide (g (.inr ⟨y,h⟩) = 0)

def test [DecidableEq Y] (r : Y) (g : Added r → ℤ) (f : X → Y) : List X → ℕ × Bool
  | [] => (0,true)
  | x :: xs =>
    let p := test r g f xs
    (p.1 + 8,checkNode r g (f x) && p.2)

variable [DecidableEq Y] (r : Y) (g : Added r → ℤ) (f : X → Y)
theorem test_cost (xs : List X) : (test r g f xs).1 = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [test,ih,List.length_cons,Nat.mul_succ]

theorem test_each (xs : List X) :
    (test r g f xs).2 = true ↔ ∀ x ∈ xs, checkNode r g (f x) = true := by
  induction xs with
  | nil => simp [test]
  | cons x xs ih => simp [test,ih]

theorem test_iff (xs : List X) (all : ∀ x, x ∈ xs) (onto : Function.Surjective f) :
    (test r g f xs).2 = true ↔ ∀ e, g e = 0 := by
  rw [test_each]
  constructor
  · intro h
    have both (v : {y // y ≠ r}) : g (.inl v) = 0 ∧ g (.inr v) = 0 := by
      obtain ⟨x,hx⟩ := onto v.val
      have m := h x (all x)
      simpa only [hx,checkNode,dite_eq_right v.property,Bool.and_eq_true,decide_eq_true_eq] using m
    rintro (v | v)
    · exact (both v).1
    · exact (both v).2
  · intro h x _
    unfold checkNode
    split
    · rfl
    · simp [h]

variable {E : Type} [DecidableEq E]

def nodes (G : Plane E) : List (Layout.Index.Nodes G.subdivision) :=
  (List.finRange _).map Sum.inl ++
    (List.finRange _).map (Sum.inr ∘ Sum.inl) ++
    (List.finRange _).map (Sum.inr ∘ Sum.inr)

theorem nodes_all (G : Plane E) (x : Layout.Index.Nodes G.subdivision) :
    x ∈ nodes G := by
  rcases x with v | c | q
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨v,List.mem_finRange v,rfl⟩))
  · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr
      ⟨c,List.mem_finRange c,rfl⟩))
  · exact List.mem_append_right _ (List.mem_map.mpr ⟨q,List.mem_finRange q,rfl⟩)

theorem nodes_length (G : Plane E) : (nodes G).length = G.subdivision.nodes := by
  simp only [nodes,List.length_append,List.length_map,List.length_finRange]
  rfl

theorem tree_test (G : Plane E) (u : G.TreeIx → ℤ) :
    (test G.treeRoot u id (nodes G)).2 = true ↔ ∀ e, u e = 0 :=
  test_iff _ _ _ _ (nodes_all G) Function.surjective_id

theorem inner_test {G : Plane E} (I : G.subdivision.Indices) (u : InnerTreeIx I → ℤ) :
    (test (innerRoot I) u I.identify (nodes G)).2 = true ↔ ∀ e, u e = 0 :=
  test_iff _ _ _ _ (nodes_all G) I.identify_onto

end ConvexOrthogonal.Plane.Report
