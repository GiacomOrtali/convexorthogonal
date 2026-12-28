import Std

/-! §2 de:5. The tree is used here as an undirected adjacency relation.
Connectedness and the bridge property characterize trees. No hypothesis
about expansions or messages is imposed. -/
namespace ConvexOrthogonal.SPQR

variable {N E V : Type}

inductive Reach (r : N → N → Prop) (s : N) : N → Prop where
  | start : Reach r s s
  | step {x y} : Reach r s x → r x y → Reach r s y

def cut (r : N → N → Prop) (a b x y : N) :=
  r x y ∧ ¬(x = a ∧ y = b) ∧ ¬(x = b ∧ y = a)

structure Tree (N : Type) where
  adj : N → N → Prop
  symm : ∀ {x y}, adj x y → adj y x
  connected : ∀ x y, Reach adj x y
  bridge : ∀ {a b}, adj a b → ¬ Reach (cut adj a b) a b

namespace Tree
variable (T : Tree N)
def side (a b x : N) := Reach (cut T.adj a b) a x

variable {T} {a b c d x y : N}

theorem side_start : T.side a b a := .start

theorem side_step (h : T.side a b x) (e : T.adj x y)
    (hy : ¬(x = a ∧ y = b)) : T.side a b y := by
  by_cases hh : x = b ∧ y = a
  · rw [hh.2]; exact side_start
  · exact .step h ⟨e, hy, hh⟩

theorem split (x : N) : T.side a b x ∨ T.side b a x := by
  induction T.connected a x with
  | start => exact .inl side_start
  | @step u v _ e ih =>
    rcases ih with h | h
    · by_cases eq : u = a ∧ v = b
      · rw [eq.2]; exact .inr side_start
      · exact .inl (side_step h e eq)
    · by_cases eq : u = b ∧ v = a
      · rw [eq.2]; exact .inl side_start
      · exact .inr (side_step h e eq)

theorem disjoint (ab : T.adj a b) (ha : T.side a b x) (hb : T.side b a x) : False := by
  induction hb with
  | start => exact T.bridge ab ha
  | @step u v _ e ih =>
    exact ih (.step ha ⟨T.symm e.1,fun h => e.2.1 ⟨h.2,h.1⟩,fun h => e.2.2 ⟨h.2,h.1⟩⟩)

/-- Each child side is contained in the parent's side. -/
theorem nested (ca : T.adj c a) (cb : c ≠ b) (h : T.side c a x) :
    T.side a b x := by
  induction h with
  | start => exact side_step side_start (T.symm ca) (fun h => cb h.2)
  | step prev e ih =>
    apply side_step ih e.1
    rintro ⟨rfl,_⟩
    exact T.bridge ca prev

theorem unique_child (ca : T.adj c a) (da : T.adj d a)
    (hc : T.side c a x) (hd : T.side d a x) : c = d := by
  by_cases eq : c = d
  · exact eq
  · exact (disjoint da hd (nested ca eq hc)).elim

theorem branches (x : N) : x = a ∨ ∃ c, T.adj c a ∧ T.side c a x := by
  induction T.connected a x with
  | start => exact .inl rfl
  | @step u v _ e ih =>
    rcases ih with rfl | ⟨c,ca,hc⟩
    · exact .inr ⟨v,T.symm e,side_start⟩
    · by_cases h : v = a
      · exact .inl h
      · exact .inr ⟨c,ca,side_step hc e (fun he => h he.2)⟩

end Tree

inductive Kind where | Q | S | P | R
  deriving DecidableEq

/-- Only the part of the skeleton data used by the definition of expansion. -/
structure Data (N E V : Type) where
  tree : Tree N
  q : E → N
  kind : N → Kind
  q_kind : ∀ e, kind (q e) = .Q
  inj : Function.Injective q
  real : (a : N) → kind a = .Q → E
  inverse : ∀ a h, q (real a h) = a
  leaf : ∀ e x y, tree.adj (q e) x → tree.adj (q e) y → x = y
  endpoints : E → V × V
  skeletonEnds : N → N → V × V

namespace Data
variable (D : Data N E V)

def expansion (a b : N) (e : E) := D.tree.side a b (D.q e)
def poles (a b : N) : V × V :=
  if h : D.kind a = .Q then D.endpoints (D.real a h) else D.skeletonEnds a b

theorem poles_q (e : E) (b : N) : D.poles (D.q e) b = D.endpoints e := by
  unfold poles
  rw [dite_eq_left (D.q_kind e), D.inj (D.inverse _ _)]

/-- none is the new reference edge, distinct from all real edges. -/
def augmented (a b : N) : Option E → Prop
  | none => True
  | some e => D.expansion a b e

theorem partition {a b : N} (ab : D.tree.adj a b) (e : E) :
    D.expansion a b e ↔ ¬ D.expansion b a e := by
  exact ⟨fun h k => Tree.disjoint ab h k,fun h => (Tree.split _).resolve_right h⟩

theorem children {a b : N} (ab : D.tree.adj a b) (hq : D.kind a ≠ .Q) (e : E) :
    D.expansion a b e ↔ ∃ c, D.tree.adj c a ∧ c ≠ b ∧ D.expansion c a e := by
  constructor
  · intro h
    rcases Tree.branches (T := D.tree) (a := a) (D.q e) with he | ⟨c,ca,hc⟩
    · exact (hq (he ▸ D.q_kind e)).elim
    · exact ⟨c,ca,fun eq => Tree.disjoint ab h (eq ▸ hc),hc⟩
  · rintro ⟨c,ca,cb,hc⟩
    exact Tree.nested ca cb hc

theorem single_edge (e : E) {b : N} (hb : D.tree.adj (D.q e) b) (f : E) :
    D.expansion (D.q e) b f ↔ f = e := by
  constructor
  · intro h
    rcases Tree.branches (T := D.tree) (a := D.q e) (D.q f) with he | ⟨c,ca,hc⟩
    · exact D.inj he
    · have eq := D.leaf e c b (D.tree.symm ca) hb
      exact (Tree.disjoint hb h (eq ▸ hc)).elim
  · rintro rfl
    exact Tree.side_start

theorem complement (e : E) {b : N} (hb : D.tree.adj (D.q e) b) (f : E) :
    D.expansion b (D.q e) f ↔ f ≠ e := by
  rw [D.partition (D.tree.symm hb), D.single_edge e hb]
end Data
end ConvexOrthogonal.SPQR
