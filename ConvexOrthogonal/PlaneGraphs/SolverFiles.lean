import ConvexOrthogonal.PlaneGraphs.SolverLists

/-! §§3.4 and 6. Integer records in the solver and circulation files.
Neither indexing nor evaluation of any real-valued expression is
needed to generate a row. The real objective is used in the proof. -/
namespace ConvexOrthogonal.Flow.Network

structure Line (V : Type) where
  src : V
  dst : V
  cap : ℤ
  cost : ℤ

structure File (V A : Type) where
  vertices : Listing V
  arcs : Listing A
  info : A → Line V
  supply : V → ℤ

namespace File
variable {V A : Type} (F : File V A)

structure Valid (N : Network V A) (u : A → ℤ) (b : V → ℤ) : Prop where
  src : ∀ a, (F.info a).src = N.src a
  dst : ∀ a, (F.info a).dst = N.dst a
  cap : ∀ a, (F.info a).cap = u a
  cost : ∀ a, ((F.info a).cost : ℝ) = N.cost a
  balance : F.supply = b

abbrev Extra (r : V) := {v // v ≠ r} ⊕ {v // v ≠ r}

def tree [DecidableEq V] (r : V) (parent : {v // v ≠ r} → V)
    (B M : ℤ) : File V (A ⊕ Extra r) :=
  let rest := F.vertices.select (fun x => x ≠ r)
  ⟨F.vertices,F.arcs.plus (rest.plus rest),
    Sum.elim F.info (Sum.elim (fun v => ⟨v.val,parent v,B,M⟩)
      (fun v => ⟨parent v,v.val,B,M⟩)),F.supply⟩

def split : File (V ⊕ A) (A ⊕ A) where
  vertices := F.vertices.plus F.arcs
  arcs := F.arcs.plus F.arcs
  info := Sum.elim (fun a =>
      let l := F.info a
      ⟨.inl l.src,.inr a,l.cap,l.cost⟩)
    (fun a =>
      let l := F.info a
      ⟨.inr a,.inl l.dst,l.cap,0⟩)
  supply := zeroExtend A F.supply

def circle : File (V ⊕ Unit) (A ⊕ V) where
  vertices := F.vertices.plus ⟨[()],by simp,by simp,1⟩
  arcs := F.arcs.plus F.vertices
  info := Sum.elim (fun a =>
      let l := F.info a
      ⟨.inl l.src,.inl l.dst,l.cap,l.cost⟩)
    (fun v =>
      let s := F.supply v
      if 0 ≤ s then ⟨.inr (),.inl v,|s|,0⟩ else ⟨.inl v,.inr (),|s|,0⟩)
  supply := fun _ => 0

variable {F} {N : Network V A} {u : A → ℤ} {b : V → ℤ}
namespace Valid
theorem tree [DecidableEq V] (h : F.Valid N u b)
    {r : V} (T : N.Spanning r) (B M : ℤ) :
    (F.tree r T.parent B M).Valid (N.combine (T.artificial (M : ℝ)))
      (Sum.elim u (fun _ => B)) b := by
  refine ⟨?_,?_,?_,?_,h.balance⟩
  · rintro (a | v | v)
    · exact h.src a
    · rfl
    · rfl
  · rintro (a | v | v)
    · exact h.dst a
    · rfl
    · rfl
  · rintro (a | v | v)
    · exact h.cap a
    · rfl
    · rfl
  · rintro (a | v | v)
    · exact h.cost a
    · rfl
    · rfl

theorem split (h : F.Valid N u b) :
    F.split.Valid N.subdivide (duplicate u) (zeroExtend A b) := by
  refine ⟨?_,?_,?_,?_,congrArg (zeroExtend A) h.balance⟩
  · rintro (a|a)
    · exact congrArg Sum.inl (h.src a)
    · rfl
  · rintro (a|a)
    · rfl
    · exact congrArg Sum.inl (h.dst a)
  · rintro (a|a) <;> exact h.cap a
  · rintro (a|a)
    · exact h.cost a
    · exact Int.cast_zero

theorem circle (h : F.Valid N u b) :
    F.circle.Valid (N.close b) (Sum.elim u (load b)) (fun _ => 0) := by
  refine ⟨?_,?_,?_,?_,rfl⟩
  · rintro (a|v)
    · exact congrArg Sum.inl (h.src a)
    · by_cases s : 0 ≤ b v <;> simp [File.circle,close,combine,auxiliary,h.balance,s]
  · rintro (a|v)
    · exact congrArg Sum.inl (h.dst a)
    · by_cases s : 0 ≤ b v <;> simp [File.circle,close,combine,auxiliary,h.balance,s]
  · rintro (a|v)
    · exact h.cap a
    · by_cases s : 0 ≤ b v <;> simp [File.circle,load,h.balance,s]
  · rintro (a|v)
    · exact h.cost a
    · by_cases s : 0 ≤ b v <;> simp [File.circle,close,combine,auxiliary,h.balance,s]

end Valid
end File
end ConvexOrthogonal.Flow.Network
