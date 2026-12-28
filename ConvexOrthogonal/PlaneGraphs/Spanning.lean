import ConvexOrthogonal.PlaneGraphs.IncidenceConnectivity

/-!
# Spanning trees for the artificial arcs (§§3.4 and 5.4)

A rooted spanning tree chooses a parent along an original adjacency
for every nonroot vertex. Strict descent of natural-number heights
precludes cycles and forces the parent chain to end at the root.
-/

namespace ConvexOrthogonal.Flow.Network
variable {V A : Type} (N : Network V A)

def Adjacent (x y : V) :=
  ∃ a, (N.src a = x ∧ N.dst a = y) ∨ (N.src a = y ∧ N.dst a = x)

inductive Route : V → V → ℕ → Prop
  | nil (s) : Route s s 0
  | cons {x y z n} : N.Adjacent x y → Route y z n → Route x z (n+1)

structure Spanning (r : V) where
  parent : {x : V // x ≠ r} → V
  height : V → ℕ
  adjacent : ∀ x, N.Adjacent x.val (parent x)
  decreases : ∀ x, height (parent x) < height x.val

variable {N} {r : V}

theorem Route.append {x y z n m} (h : N.Route x y n) (k : N.Route y z m) :
    N.Route x z (m + n) := by
  induction h with
  | nil => exact k
  | cons a _ ih => exact .cons a (ih k)

private theorem route_exists (x y : V) (joined : N.Joined x y) :
    ∃ n, N.Route x y n ∧ N.Route y x n := by
  induction joined with
  | rel x y h =>
    obtain ⟨a,rfl,rfl⟩ := h
    exact ⟨1,.cons ⟨a,.inl ⟨rfl,rfl⟩⟩ (.nil _), .cons ⟨a,.inr ⟨rfl,rfl⟩⟩ (.nil _)⟩
  | refl x => exact ⟨0,.nil x,.nil x⟩
  | symm _ _ _ ih =>
    obtain ⟨n,h,k⟩ := ih
    exact ⟨n,k,h⟩
  | trans _ _ _ _ _ ih jk =>
    obtain ⟨n,h,k⟩ := ih
    obtain ⟨m,j,l⟩ := jk
    exact ⟨m+n,h.append j,by rw [Nat.add_comm]; exact l.append k⟩

/-- Take a first edge of any shortest walk to the root. -/
theorem spanning_exists (N : Network V A) (joined : ∀ x y, N.Joined x y) (r : V) :
    Nonempty (N.Spanning r) := by
  classical
  have ex (x : V) : ∃ n, N.Route x r n := by
    obtain ⟨n,h,_⟩ := route_exists _ _ (joined x r)
    exact ⟨n,h⟩
  let d (x : V) := Nat.find (ex x)
  have step (x : {x : V // x ≠ r}) : ∃ y, N.Adjacent x.val y ∧ d y < d x.val := by
    have h : N.Route x.val r (d x.val) := Nat.find_spec (ex x.val)
    obtain ⟨x,hx⟩ := x
    change ∃ y, N.Adjacent x y ∧ d y < d x
    change N.Route x r (d x) at h
    generalize he : d x = n at h
    cases h with
    | nil => contradiction
    | @cons _ y _ k a p =>
      have hle : d y ≤ k := Nat.find_min' (ex y) p
      exact ⟨y,a,by omega⟩
  choose parent ok using step
  exact ⟨⟨parent, d, fun x => (ok x).1, fun x => (ok x).2⟩⟩

namespace Spanning
variable (T : N.Spanning r)

def oriented : Network V {x : V // x ≠ r} :=
  ⟨Subtype.val, T.parent, fun _ => 0⟩

def artificial (M : ℝ) := T.oriented.bidirect M

theorem to_root (x : V) : T.oriented.Joined x r := by
  by_cases hx : x = r
  · subst x
    exact .refl _
  · let a := (⟨x,hx⟩ : {x : V // x ≠ r})
    have parent_link : T.oriented.Joined x (T.parent a) := .rel _ _ ⟨a,rfl,rfl⟩
    exact .trans _ _ _ parent_link (to_root (T.parent a))
termination_by T.height x
decreasing_by exact T.decreases a

theorem connected (M : ℝ) : (T.artificial M).Connected := by
  apply T.oriented.bidirect_connected
  intro x y
  exact .trans _ _ _ (T.to_root x) (.symm _ _ (T.to_root y))

theorem price (M : ℝ) (e) : (T.artificial M).cost e = M := rfl

theorem count [Fintype V] [DecidableEq V] (r : V) :
    Fintype.card ({x : V // x ≠ r} ⊕ {x : V // x ≠ r}) =
      2 * (Fintype.card V - 1) := by
  rw [Fintype.card_sum, Fintype.card_subtype_compl (fun x => x = r)]
  simp [two_mul]

end Spanning
end ConvexOrthogonal.Flow.Network
