import ConvexOrthogonal.GeneralBiconnected.OracleLens
import ConvexOrthogonal.SeriesParallel.Routes

/-!
# §5.3. Orientation of all three lens walks

The right side starts at U and goes through the pair a,x. The left
side starts at V and goes through b,y. At each attachment the optional
triple is ordered as the inner, incoming and outgoing sectors.
-/
namespace ConvexOrthogonal.Oracle.LensCells
variable {E : Type} {W : Plane E} {c : LensCells (Dart E)}

def turns (W : Plane E) (x y : Dart E) :=
  ∃ l ∈ W.vertices, CyclicNext l x.twin y

def junction (W : Plane E) (atPole opposite : Dart E) :
    Option (Dart E × Dart E) → Prop
  | none => turns W opposite atPole
  | some (i,j) => [atPole,i,j] ∈ W.vertices ∧ opposite.twin = j

def entrance (a : Dart E) : Option (Dart E × Dart E) → Dart E
  | none => a.twin
  | some (i,_) => i.twin

structure Rotation (W : Plane E) (c : LensCells (Dart E)) : Prop where
  w : c.w.twin = c.y
  z : c.z.twin = c.x
  a : [c.a,c.x] ∈ W.vertices
  b : [c.b,c.y] ∈ W.vertices
  U : junction W c.w c.a c.U
  V : junction W c.z c.b c.V

namespace Rotation
variable (h : Rotation W c)

private theorem inner_turn {x a : Dart E} {e} (m : junction W x a e) : turns W a x := by
  cases e with
  | none => exact m
  | some t =>
    rcases t with ⟨i,j⟩
    obtain ⟨v,eq⟩ := m
    exact ⟨_,v,by rw [eq]; exact ⟨[x,i],[],rfl,rfl⟩⟩

include h in
theorem cycle (nd : c.inner.Nodup) {x y} (step : CyclicNext c.inner x y) : turns W x y := by
  have m : x ∈ c.inner := by
    obtain ⟨i,j,e,_⟩ := step
    rw [e]; simp
  simp only [inner,List.mem_cons,List.mem_nil_iff,or_false] at m
  rcases m with rfl | rfl | rfl | rfl
  · have eq := Route.next_unique nd step (show CyclicNext c.inner c.w c.b from ⟨[],_,rfl,rfl⟩)
    exact ⟨_,h.b,by rw [h.w,eq]; exact ⟨[c.b],[],rfl,rfl⟩⟩
  · have eq := Route.next_unique nd step (show CyclicNext c.inner c.b c.z from ⟨[c.w],_,rfl,rfl⟩)
    rw [eq]; exact inner_turn h.V
  · have eq := Route.next_unique nd step (show CyclicNext c.inner c.z c.a from ⟨[c.w,c.b],_,rfl,rfl⟩)
    exact ⟨_,h.a,by rw [h.z,eq]; exact ⟨[c.a],[],rfl,rfl⟩⟩
  · have eq := Route.next_unique nd step
      (show CyclicNext c.inner c.a c.w from ⟨[c.w,c.b,c.z],[],rfl,rfl⟩)
    rw [eq]; exact inner_turn h.U

private theorem add {x y : Dart E} {xs : List (Dart E)}
    (first : turns W x y) (rest : Route.Along (turns W) (y :: xs)) :
    Route.Along (turns W) (x :: y :: xs) := by
  rintro a b ⟨i,j,e⟩
  cases i with
  | nil =>
    simp only [List.nil_append,List.cons_append,List.cons.injEq] at e
    rw [e.1,e.2.1]; exact first
  | cons _ l => exact rest a b ⟨l,j,(List.cons.inj e).2⟩

private theorem leave {x a y : Dart E} {e} (m : junction W x a e) (hy : y.twin = x) :
    Route.Along (turns W) (y :: incoming e) := by
  have single (d : Dart E) : Route.Along (turns W) [d] := by
    intro i j h
    have le := h.length_le
    simp at le
  cases e with
  | none => exact single _
  | some t =>
    obtain ⟨i,j⟩ := t
    obtain ⟨v,_⟩ := m
    exact add (y:=i) ⟨_,v,by rw [hy]; exact ⟨[],_,rfl,rfl⟩⟩ (single _)

private theorem side {x a y : Dart E} {e t} (m : junction W x a e)
    (pair : [a,y] ∈ W.vertices) (rest : Route.Along (turns W) (y :: incoming t)) :
    Route.Along (turns W) (entrance a e :: (outgoing e ++ [y] ++ incoming t)) := by
  have go : turns W a.twin y := ⟨_,pair,by simp only [Dart.twin, Bool.not_not]; exact ⟨[],_,rfl,rfl⟩⟩
  cases e with
  | none => exact add go rest
  | some q =>
    obtain ⟨i,j⟩ := q
    obtain ⟨v,eq⟩ := m
    have step : turns W i.twin j := ⟨_,v,by
      simp only [Dart.twin,Bool.not_not]; exact ⟨[x],_,rfl,rfl⟩⟩
    rw [eq] at go
    exact add step (add go rest)

include h

theorem left_walk : Route.Along (turns W) (entrance c.b c.V :: c.left) :=
  side h.V h.b (leave h.U (by rw [← h.w]; simp [Dart.twin]))

theorem right_walk : Route.Along (turns W) (entrance c.a c.U :: c.right) :=
  side h.U h.a (leave h.V (by rw [← h.z]; simp [Dart.twin]))

theorem reverse_excluded (nd : W.vertices.flatten.Nodup) (different : c.a ≠ c.b)
    (rot : W.FollowsRotation) : [c.w,c.a,c.z,c.b] ∉ W.outer :: W.inner := by
  intro m
  obtain ⟨l,hl,e⟩ := rot _ m c.w c.a ⟨[],_,rfl,rfl⟩
  rw [h.w] at e
  exact different (Route.across_blocks nd hl h.b e ⟨[c.b],[],rfl,rfl⟩)

end Rotation
end ConvexOrthogonal.Oracle.LensCells
