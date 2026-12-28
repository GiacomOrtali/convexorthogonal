import ConvexOrthogonal.SeriesParallel.TripleEquivalence

/-! §4.3, le:26. The six orders and their equivalence for every exact
cost. Each child is moved together with both of its pole specifications. -/
namespace ConvexOrthogonal.Triple

def orders {α : Type} (a b c : α) : List (α × α × α) :=
  [(a,b,c),(a,c,b),(b,a,c),(b,c,a),(c,a,b),(c,b,a)]

section
variable {α : Type} {a b c x y z : α}

@[simp] theorem length_orders (a b c : α) : (orders a b c).length = 6 := rfl

private theorem pair (h : [y,z].Perm [b,c]) : (y = b ∧ z = c) ∨ (y = c ∧ z = b) := by
  have hm := h.mem_iff.mp (List.mem_cons_self (a := y))
  simp at hm
  rcases hm with rfl | rfl
  · exact .inl ⟨rfl,by simpa using List.perm_singleton.mp h.cons_inv⟩
  · exact .inr ⟨rfl,by simpa using List.perm_singleton.mp (h.trans (.swap _ _ _)).cons_inv⟩

theorem mem_orders : (x,y,z) ∈ orders a b c ↔ [x,y,z].Perm [a,b,c] := by
  have bfirst : [a,b,c].Perm [b,a,c] := .swap _ _ _
  have cfirst : [a,b,c].Perm [c,a,b] := List.perm_middle (l₁ := [a,b]) (l₂ := [])
  constructor
  · simp [orders]
    rintro (⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩)
    · exact .refl _
    · exact .cons _ (.swap _ _ _)
    · exact bfirst.symm
    · exact (List.Perm.cons _ (.swap _ _ _)).trans bfirst.symm
    · exact cfirst.symm
    · exact (List.Perm.cons _ (.swap _ _ _)).trans cfirst.symm
  · intro h
    have hm := h.mem_iff.mp (List.mem_cons_self (a := x))
    simp at hm
    rcases hm with rfl | rfl | rfl
    · rcases pair h.cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [orders]
    · rcases pair (h.trans bfirst).cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [orders]
    · rcases pair (h.trans cfirst).cons_inv with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [orders]
end

structure BranchSpec (E : Type) where
  graph : Plane E
  U : PoleSpec (Dart E)
  V : PoleSpec (Dart E)

variable {E : Type} {u v : PoleSpec (Dart E)} {A B C X Y Z : BranchSpec E}

def ParentAny (A B C : BranchSpec E) (s : State u v) (n : Nat) : Prop :=
  ∃ X Y Z, (X,Y,Z) ∈ orders A B C ∧
    ParentAt X.graph Y.graph Z.graph X.U X.V Y.U Y.V Z.U Z.V s n

def ChildrenAny (A B C : BranchSpec E) (s : State u v) (n : Nat) : Prop :=
  ∃ X Y Z, (X,Y,Z) ∈ orders A B C ∧
    ChildrenAt X.graph Y.graph Z.graph X.U X.V Y.U Y.V Z.U Z.V s n

theorem order_edges (h : (X,Y,Z) ∈ orders A B C)
    (edges : (A.graph.edges ++ B.graph.edges ++ C.graph.edges).Nodup) :
    (X.graph.edges ++ Y.graph.edges ++ Z.graph.edges).Nodup := by
  have hp := ((mem_orders.mp h).map (fun c => c.graph.edges)).flatten
  simp only [List.map_cons,List.map_nil,List.flatten_cons,List.flatten_nil,List.append_nil] at hp
  rw [List.append_assoc] at edges ⊢
  exact hp.symm.nodup edges

theorem le_26 (s : State u v) (n : Nat)
    (edges : (A.graph.edges ++ B.graph.edges ++ C.graph.edges).Nodup)
    (ra : A.graph.FollowsRotation) (rb : B.graph.FollowsRotation) (rc : C.graph.FollowsRotation) :
    ParentAny A B C s n ↔ ChildrenAny A B C s n := by
  have follows (x : BranchSpec E) (hx : x ∈ [A,B,C]) : x.graph.FollowsRotation := by
    simp at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have equiv (X Y Z : BranchSpec E) (h : (X,Y,Z) ∈ orders A B C) :=
    le_26_ordered s n X.U X.V Y.U Y.V Z.U Z.V (order_edges h edges)
      (follows X ((mem_orders.mp h).mem_iff.mp (by simp)))
      (follows Y ((mem_orders.mp h).mem_iff.mp (by simp)))
      (follows Z ((mem_orders.mp h).mem_iff.mp (by simp)))
  exact ⟨fun ⟨X,Y,Z,h,hp⟩ => ⟨X,Y,Z,h,(equiv X Y Z h).mp hp⟩,
    fun ⟨X,Y,Z,h,hc⟩ => ⟨X,Y,Z,h,(equiv X Y Z h).mpr hc⟩⟩

end ConvexOrthogonal.Triple

