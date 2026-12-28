import ConvexOrthogonal.GeneralBiconnected.MirrorOrders

/-! §2 le:spqr and §5.6. A single set of local rotations generates
both the geometric regions and the families of vertex orders by
recursion down the decomposition tree. -/
namespace ConvexOrthogonal.SPQR
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)}

structure View (E : Type) where
  region : Region E
  frames : Frame E → Prop

inductive LocalOrder (J : Type) (L : Ports D) (d : Direction D.tree) (u v : PoleSpec (Dart E))
  | basic (g : Gate D L d u v)
  | rigid (m : Mirrors D d J)

namespace LocalOrder

def view (p : LocalOrder J L d u v) (sub : Wire D → View E) : View E :=
  let f := fun j => (sub j).region
  let a := fun j => (sub j).frames
  match p with
  | .basic g => ⟨g.region f,g.frames a⟩
  | .rigid m => ⟨m.family.region f,m.family.frames a⟩

theorem congr (p : LocalOrder J L d u v) {sub other : Wire D → View E}
    (h : ∀ j : Wire D, d.Child j.1 → sub j = other j) :
    p.view sub = p.view other := by
  cases p with
  | basic g =>
    cases g with
    | edge => rfl
    | series _ r _ | both _ r _ =>
      simp only [view,Gate.region,Gate.frames,h _ r.cx,h _ r.cy]
    | six _ r _ =>
      simp only [view,Gate.region,Gate.frames,h _ r.cx,h _ r.cy,h _ r.cz]
  | rigid m =>
    have step (r : RStep D d J) (j : J) : sub (r.wire j) = other (r.wire j) :=
      h _ (r.child j)
    simp only [view]
    congr 1
    · funext G l r
      simp only [RFamily.region,RStep.region,RStep.Belongs,step]
    · funext x
      simp only [RFamily.frames,RStep.frames,step]

def rotate (p : LocalOrder J L d u v) (t : Turn) (f : IncomingFrames D d) : Frame E :=
  match p with
  | .basic g => g.rotate t f
  | .rigid m => m.rotate t f

theorem rotate_mem (p : LocalOrder J L d u v) (t : Turn) (f : IncomingFrames D d)
    {sub : Wire D → View E} (ih : ∀ j h, (sub j).frames (f j h)) :
    (p.view sub).frames (p.rotate t f) := by
  cases p with
  | basic g => exact g.rotate_mem t f (A := fun j => (sub j).frames) ih
  | rigid m => exact m.rotate_mem t f (A := fun j => (sub j).frames) ih

end LocalOrder

abbrev Rotations (K : N → Type) (D : Data N E V) (L : Ports D) :=
  ∀ i : Wire D, LocalOrder (K i.1.src) L i.1 (L i).1 (L i).2

namespace Rotations
variable {K : N → Type} (R : Rotations K D L) (ns : List N) (all : ∀ n, n ∈ ns)

noncomputable def views (ns : List N) (all : ∀ n, n ∈ ns) (i : Wire D) : View E := by
  classical
  exact (R i).view (fun j => if h : i.1.Child j.1 then views ns all j else
    ⟨fun _ _ _ => False,fun _ => False⟩)
termination_by Direction.weight ns i.1
decreasing_by exact h.smaller ns (all _)

theorem equation (i : Wire D) :
    R.views ns all i = (R i).view (R.views ns all) := by
  conv => lhs; rw [views]
  apply LocalOrder.congr
  intro j hj
  rw [dite_eq_left hj]

noncomputable def rotate (ns : List N) (all : ∀ n, n ∈ ns) (t : N → Turn) (i : Wire D) : Frame E :=
  (R i).rotate (t i.1.src) (fun j _h => rotate ns all t j)
termination_by Direction.weight ns i.1
decreasing_by exact _h.smaller ns (all _)

theorem rotate_mem (t : N → Turn) (i : Wire D) :
    (R.views ns all i).frames (R.rotate ns all t i) := by
  rw [equation,rotate]
  exact LocalOrder.rotate_mem _ _ _ (sub := R.views ns all) fun j _h =>
    rotate_mem t j
termination_by Direction.weight ns i.1
decreasing_by exact _h.smaller ns (all _)

end Rotations
end ConvexOrthogonal.SPQR
