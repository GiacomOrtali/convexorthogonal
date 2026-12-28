import ConvexOrthogonal.GeneralBiconnected.RigidFamily

/-! §2 le:spqr. Pure rotation data. Choose a linear order of the
other P edges after cutting at the reference edge, or one of two
opposite orientations at R. Nothing depends on costs or shapes. -/
namespace ConvexOrthogonal.SPQR
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)}

inductive Permutation3 where
  | abc | acb | bac | bca | cab | cba

def Permutation3.arrange (x y z : Frame E) : Permutation3 → Frame E
  | .abc => x.triple y z
  | .acb => x.triple z y
  | .bac => y.triple x z
  | .bca => y.triple z x
  | .cab => z.triple x y
  | .cba => z.triple y x

theorem Permutation3.member {A B C : Frame E → Prop} {x y z : Frame E}
    (hx : A x) (hy : B y) (hz : C z) (p : Permutation3) :
    Frame.six A B C (p.arrange x y z) := by
  cases p with
  | abc => exact .inl ⟨_,_,_,hx,hy,hz,rfl⟩
  | acb => exact .inr (.inl ⟨_,_,_,hx,hz,hy,rfl⟩)
  | bac => exact .inr (.inr (.inl ⟨_,_,_,hy,hx,hz,rfl⟩))
  | bca => exact .inr (.inr (.inr (.inl ⟨_,_,_,hy,hz,hx,rfl⟩)))
  | cab => exact .inr (.inr (.inr (.inr (.inl ⟨_,_,_,hz,hx,hy,rfl⟩))))
  | cba => exact .inr (.inr (.inr (.inr (.inr ⟨_,_,_,hz,hy,hx,rfl⟩))))

structure Turn where
  flip : Bool
  perm : Permutation3

abbrev IncomingFrames (D : Data N E V) (d : Direction D.tree) :=
  ∀ j : Wire D, d.Child j.1 → Frame E

def Gate.rotate (g : Gate D L d u v) (t : Turn) (f : IncomingFrames D d) : Frame E := by
  cases g with
  | edge a _ _ _ => exact Frame.edge a
  | series _ p _ => exact (f p.x p.cx).series (f p.y p.cy)
  | both _ p _ =>
    let x := f p.x p.cx
    let y := f p.y p.cy
    exact if t.flip then y.parallel x else x.parallel y
  | six _ p _ => exact t.perm.arrange (f p.x p.cx) (f p.y p.cy) (f p.z p.cz)

theorem Gate.rotate_mem (g : Gate D L d u v) (t : Turn) (f : IncomingFrames D d)
    {A : Wire D → Frame E → Prop} (ih : ∀ i h, A i (f i h)) :
    g.frames A (g.rotate t f) := by
  cases g with
  | edge => exact rfl
  | series _ p _ => exact ⟨_,_,ih _ p.cx,ih _ p.cy,rfl⟩
  | both _ p _ =>
    simp only [rotate]
    split
    · exact .inr ⟨_,_,ih _ p.cy,ih _ p.cx,rfl⟩
    · exact .inl ⟨_,_,ih _ p.cx,ih _ p.cy,rfl⟩
  | six _ p _ => exact Permutation3.member (ih _ p.cx) (ih _ p.cy) (ih _ p.cz) _

/-- In a mirror pair the same incoming view is used on each edge.
The two pole lists are cut at the reference dart. All unmarked
vertices can start at any point in their cyclic order. -/
structure Mirrors (D : Data N E V) (d : Direction D.tree) (J : Type) where
  front : RStep D d J
  back : RStep D d J
  labels : front.wire = back.wire
  first : back.order.first = front.order.first.reverse
  second : back.order.second = front.order.second.reverse
  rest : ∀ l ∈ front.order.vertices, ∃ r ∈ back.order.vertices, r.IsRotated l.reverse
  other : ∀ l ∈ back.order.vertices, ∃ r ∈ front.order.vertices, l.IsRotated r.reverse

namespace Mirrors
variable (m : Mirrors D d J)

def family : RFamily D d J := ⟨[m.front,m.back],by simp⟩

def select (t : Turn) := if t.flip then m.back else m.front

def rotate (t : Turn) (f : IncomingFrames D d) :=
  let r := m.select t
  r.combine (fun j => f (r.wire j) (r.child j))

theorem rotate_mem (t : Turn) (f : IncomingFrames D d)
    {A : Wire D → Frame E → Prop} (ih : ∀ i h, A i (f i h)) :
    m.family.frames A (m.rotate t f) := by
  have incl : m.select t ∈ m.family.orders := by unfold select; split <;> simp [family]
  exact ⟨_,incl,_,fun j => ih _ ((m.select t).child j),rfl⟩

end Mirrors
end ConvexOrthogonal.SPQR
