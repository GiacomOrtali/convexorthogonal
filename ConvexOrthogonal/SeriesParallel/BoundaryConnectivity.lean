import ConvexOrthogonal.Preliminaries.Expansions

/-!
§2 `de:5` and §4.1 `le:boundary-faces`, no cut vertex.
Use an edge predicate on identifiers, allowing parallel edges. A newly
adjoined edge uses the identifier none. A path in the full graph can
make excursions outside the chosen subgraph. Project outside vertices to
a surviving pole. Each projected step is a stay, a retained edge or a
traversal of the new edge. This applies to every separation into two
edge sets with the designated poles as the only common vertices.
-/

namespace ConvexOrthogonal
namespace Boundary
open SPQR

variable {E V : Type}

def Joins (uv : V × V) (x y : V) : Prop :=
  (x = uv.1 ∧ y = uv.2) ∨ (x = uv.2 ∧ y = uv.1)

def Adj (ends : E → V × V) (edges : E → Prop) (x y : V) : Prop :=
  ∃ e, edges e ∧ Joins (ends e) x y

def Vertex (ends : E → V × V) (edges : E → Prop) (x : V) :=
  ∃ y, Adj ends edges x y

def Step (ends : E → V × V) (edges : E → Prop) (keep : V → Prop) (x y : V) :=
  Adj ends edges x y ∧ keep x ∧ keep y

/-- Connectivity after discarding vertices outside keep. Importantly, the
two surviving endpoints can be isolated after deletion. -/
def ConnectedOn (ends : E → V × V) (edges : E → Prop) (keep : V → Prop) :=
  ∀ x y, Vertex ends edges x → Vertex ends edges y → keep x → keep y →
    Reach (Step ends edges keep) x y

/-- Connectivity and absence of cut vertices, including the two-vertex case. -/
def NoCut (ends : E → V × V) (edges : E → Prop) :=
  ConnectedOn ends edges (fun _ => True) ∧
  ∀ z, ConnectedOn ends edges (fun x => x ≠ z)

def withRef (ends : E → V × V) (uv : V × V) : Option E → V × V
  | none => uv
  | some e => ends e

def plus (inside : E → Prop) : Option E → Prop
  | none => True
  | some e => inside e

def Pole (uv : V × V) (x : V) := x = uv.1 ∨ x = uv.2

structure Separation (ends : E → V × V) (inside : E → Prop) (uv : V × V) : Prop where
  distinct : uv.1 ≠ uv.2
  first : Vertex ends inside uv.1
  second : Vertex ends inside uv.2
  common : ∀ x, Vertex ends inside x → Vertex ends (fun e => ¬inside e) x → Pole uv x

variable {ends : E → V × V} {inside : E → Prop} {uv : V × V}
  {x y : V} {keep : V → Prop}

theorem Joins.symm {e : V × V} (h : Joins e x y) : Joins e y x := by
  rcases h with h | h
  · exact .inr h.symm
  · exact .inl h.symm

theorem Separation.vertex_iff (h : Separation ends inside uv) :
    Vertex (withRef ends uv) (plus inside) x ↔ Vertex ends inside x := by
  constructor
  · rintro ⟨y, _ | e, he, hj⟩
    · change Joins uv x y at hj
      rcases hj with hj | hj
      · exact hj.1.symm ▸ h.first
      · exact hj.1.symm ▸ h.second
    · exact ⟨y,e,he,hj⟩
  · rintro ⟨y,e,he,hj⟩
    exact ⟨y,some e,he,hj⟩

private theorem pole_or_edge (hx : Pole uv x) (hy : Pole uv y) :
    x = y ∨ Adj (withRef ends uv) (plus inside) x y := by
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact .inl (hx.trans hy.symm)
  · exact .inr ⟨none, trivial, .inl ⟨hx,hy⟩⟩
  · exact .inr ⟨none, trivial, .inr ⟨hx,hy⟩⟩
  · exact .inl (hx.trans hy.symm)

/-- No finiteness hypothesis or restriction on the lengths of the excursions. -/
theorem Separation.project (h : Separation ends inside uv)
    (anchor : V) (ha : Pole uv anchor) (hk : keep anchor)
    (hv : Vertex ends inside x) (hw : Vertex ends inside y)
    (path : Reach (Step ends (fun _ => True) keep) x y) :
    Reach (Step (withRef ends uv) (plus inside) keep) x y := by
  classical
  let f (z : V) := if Vertex ends inside z then z else anchor
  have fix {z : V} (hz : Vertex ends inside z) : f z = z := by simp [f, hz]
  have allowed {z : V} (hz : keep z) : keep (f z) := by
    unfold f
    split <;> assumption
  have outside {z : V} (hz : Vertex ends (fun e => ¬inside e) z) : Pole uv (f z) := by
    unfold f
    split
    · exact h.common _ (by assumption) hz
    · exact ha
  have lift {z : V} (hp : Reach (Step ends (fun _ => True) keep) x z) :
      Reach (Step (withRef ends uv) (plus inside) keep) x (f z) := by
    induction hp with
    | start => rw [fix hv]; exact .start
    | @step a b _ he ih =>
      obtain ⟨⟨e, _, hj⟩, hka, hkb⟩ := he
      have step : f a = f b ∨ Adj (withRef ends uv) (plus inside) (f a) (f b) := by
        by_cases hin : inside e
        · rw [fix (z := a) ⟨b,e,hin,hj⟩, fix (z := b) ⟨a,e,hin,hj.symm⟩]
          exact .inr ⟨some e, hin, hj⟩
        · exact pole_or_edge (outside ⟨b,e,hin,hj⟩) (outside ⟨a,e,hin,hj.symm⟩)
      rcases step with rfl' | hadj
      · rw [← rfl']; exact ih
      · exact .step ih ⟨hadj, allowed hka, allowed hkb⟩
  exact fix hw ▸ lift path

theorem Separation.connected (h : Separation ends inside uv)
    (hk : keep uv.1 ∨ keep uv.2) (hc : ConnectedOn ends (fun _ => True) keep) :
    ConnectedOn (withRef ends uv) (plus inside) keep := by
  have inc {x : V} (hx : Vertex ends inside x) : Vertex ends (fun _ => True) x := by
    obtain ⟨y,e,_,hj⟩ := hx
    exact ⟨y,e,trivial,hj⟩
  intro x y hx hy kx ky
  rw [h.vertex_iff] at hx hy
  have path := hc x y (inc hx) (inc hy) kx ky
  rcases hk with hk | hk
  · exact h.project _ (.inl rfl) hk hx hy path
  · exact h.project _ (.inr rfl) hk hx hy path

/-- First claim of `le:boundary-faces` for any such edge subset, including
an expansion or a proper S-interval. -/
theorem Separation.no_cut (h : Separation ends inside uv)
    (hg : NoCut ends (fun _ => True)) :
    NoCut (withRef ends uv) (plus inside) := by
  refine ⟨h.connected (.inl trivial) hg.1, fun z => h.connected ?_ (hg.2 z)⟩
  by_cases hz : uv.1 = z
  · exact .inr (fun hv => h.distinct (hz.trans hv.symm))
  · exact .inl hz

end Boundary

namespace SPQR.Data
open Boundary
variable {N E V : Type} (D : Data N E V)

/-- Instantiate the reference-edge construction on the actual two sides
of an oriented tree edge. The vertex intersection is the standard SPQR
incidence fact from §2. No connectivity of the expansion is assumed. -/
theorem augmented_no_cut {a b : N} (hab : D.tree.adj a b)
    (hg : NoCut D.endpoints (fun _ => True))
    (distinct : (D.poles a b).1 ≠ (D.poles a b).2)
    (first : Vertex D.endpoints (D.expansion a b) (D.poles a b).1)
    (second : Vertex D.endpoints (D.expansion a b) (D.poles a b).2)
    (common : ∀ x, Vertex D.endpoints (D.expansion a b) x →
      Vertex D.endpoints (D.expansion b a) x → Pole (D.poles a b) x) :
    NoCut (withRef D.endpoints (D.poles a b)) (D.augmented a b) := by
  have h : Separation D.endpoints (D.expansion a b) (D.poles a b) := by
    refine ⟨distinct, first, second, ?_⟩
    rintro x hx ⟨y,e,he,hj⟩
    exact common x hx ⟨y,e,(D.partition (D.tree.symm hab) e).mpr he,hj⟩
  have eq : D.augmented a b = plus (D.expansion a b) := by
    funext x
    cases x <;> rfl
  rw [eq]
  exact h.no_cut hg

end SPQR.Data
end ConvexOrthogonal

