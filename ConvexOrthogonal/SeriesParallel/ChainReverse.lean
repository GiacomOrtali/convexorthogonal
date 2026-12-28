import ConvexOrthogonal.SeriesParallel.ChainPlaneTopology
import ConvexOrthogonal.SeriesParallel.SameCutRotation

/-! §4.1 and §5.2. Recognize a chain from a regular two-sided
embedding with no internal faces. Each vertex sees at most one dart
on each side and at a pole only one dart in total. The outer cycle
therefore agrees with its reverse traversal by twins. -/

namespace ConvexOrthogonal.Chain
open Plane Plane.Outer
variable {E : Type} {G : Plane E} {l r : Side E}

structure OneFace (G : Plane E) (l r : Side E) : Prop where
  hp : G.Partitions
  follows : G.FollowsRotation
  no_inner : G.inner = []
  cut : G.outer = r.darts ++ l.darts
  sides : G.RegularBoundary l r

namespace OneFace
variable {w : List (Dart E)} {x y : Dart E}

theorem walks (h : OneFace G l r) : G.outer.Perm (darts G.edges) := by
  simpa only [h.no_inner,List.flatten_cons,List.flatten_nil,List.append_nil] using h.hp.walks

theorem mem (h : OneFace G l r) (hw : w ∈ G.vertices) (hx : x ∈ w) :
    x ∈ r.darts ∨ x ∈ l.darts := by
  have hm := h.walks.mem_iff.mpr (h.hp.vertices.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,hw,hx⟩))
  rwa [h.cut,List.mem_append] at hm

theorem degree (h : OneFace G l r) (hw : w ∈ G.vertices) : w.length ≤ 2 := by
  match w with
  | [] | [_] | [_,_] => simp
  | x :: y :: z :: ds =>
    exfalso
    let a := x :: y :: z :: ds
    have nd : a.Nodup := by
      obtain ⟨i,j,e⟩ := List.mem_iff_append.mp hw
      have hh := h.hp.vertices.symm.nodup (darts_nodup _ h.hp.unique)
      rw [e,List.flatten_append,List.flatten_cons] at hh
      exact (List.nodup_append.mp (List.nodup_append.mp hh).2.1).1
    have hx : x ∈ a := List.mem_cons_self
    have hy : y ∈ a := by simp [a]
    have hz : z ∈ a := by simp [a]
    have rr {i j} (hi : i ∈ a) (hj : j ∈ a) (ri : i ∈ r.darts) (rj : j ∈ r.darts) :=
      h.sides.right _ hw _ hi _ hj (List.mem_cons_of_mem _ ri) (List.mem_cons_of_mem _ rj)
    have ll {i j} (hi : i ∈ a) (hj : j ∈ a) (ri : i ∈ l.darts) (rj : j ∈ l.darts) :=
      h.sides.left _ hw _ hi _ hj (List.mem_cons_of_mem _ ri) (List.mem_cons_of_mem _ rj)
    simp only [a,List.nodup_cons,List.mem_cons,not_or] at nd
    have xy : x ≠ y := nd.1.1
    have xz : x ≠ z := nd.1.2.1
    have yz : y ≠ z := nd.2.1.1
    rcases h.mem hw hx with rx | lx
    · exact yz (ll hy hz ((h.mem hw hy).resolve_left (fun ry => xy (rr hx hy rx ry)))
        ((h.mem hw hz).resolve_left (fun rz => xz (rr hx hz rx rz))))
    · exact yz (rr hy hz ((h.mem hw hy).resolve_right (fun ly => xy (ll hx hy lx ly)))
        ((h.mem hw hz).resolve_right (fun lz => xz (ll hx hz lx lz))))

theorem pole (h : OneFace G l r) (hw : w ∈ G.vertices)
    (hx : x ∈ w) (hy : y ∈ w) (pole : y = l.start ∨ y = r.start) : x = y := by
  have both : y ∈ l.start :: r.darts ∧ y ∈ r.start :: l.darts := by
    rcases pole with rfl | rfl <;> simp [Side.darts]
  rcases h.mem hw hx with hr | hl
  · exact h.sides.right _ hw _ hx _ hy (List.mem_cons_of_mem _ hr) both.1
  · exact h.sides.left _ hw _ hx _ hy (List.mem_cons_of_mem _ hl) both.2

private theorem flip_step (h : OneFace G l r) (hw : w ∈ G.vertices)
    (step : CyclicNext w x y) : CyclicNext w y x := by
  have small := h.degree hw
  have eq : w.reverse.IsRotated w := by
    match w with
    | [] | [_] => exact List.IsRotated.refl _
    | [a,b] => exact List.isRotated_append (l := [b]) (l' := [a])
    | _ :: _ :: _ :: _ => simp at small
  obtain ⟨a,b,e,f⟩ := split_rotation eq
  have st := step.reverse
  rw [e] at st
  rw [f]
  exact st.rotate

private theorem twin_map (step : CyclicNext w x y) :
    CyclicNext (w.map Dart.twin) x.twin y.twin := by
  obtain ⟨i,j,rfl,e⟩ := step
  refine ⟨i.map Dart.twin,j.map Dart.twin,by simp,?_⟩
  have hh : ((j ++ i ++ [x]).map Dart.twin).head? = some y.twin := by
    rw [List.head?_map,e]; rfl
  simpa only [List.map_append,List.map_cons,List.map_nil] using hh

private theorem start (h : OneFace G l r) (last : w.getLast? = some x)
    (head : w.head? = some y) (cut : w = G.outer ∨ ∃ a b, w = a ++ b ∧ G.outer = b ++ a)
    (pole : y = l.start ∨ y = r.start) : x.twin = y := by
  have st := CyclicNext.wrap last head
  have hs : CyclicNext G.outer x y := by
    rcases cut with eq | ⟨a,b,e,f⟩
    · rwa [← eq]
    · rw [e] at st; rw [f]; exact st.rotate
  obtain ⟨v,hv,step⟩ := h.follows _ List.mem_cons_self _ _ hs
  have hx : x.twin ∈ v := by obtain ⟨_,_,e,_⟩ := step; simp [e]
  exact h.pole hv hx step.mem_target pole

theorem reversed (h : OneFace G l r) : G.outer = (G.outer.map Dart.twin).reverse := by
  classical
  have rev : Cycle (rotation G ∘ Dart.twin) (G.outer.map Dart.twin).reverse := by
    apply cycle_of_next
    intro x y step
    have st : CyclicNext G.outer y.twin x.twin := by
      simpa [Function.comp_def,Dart.twin] using twin_map step.reverse
    obtain ⟨v,hv,link⟩ := h.follows _ List.mem_cons_self _ _ st
    rw [show y.twin.twin = y by simp [Dart.twin]] at link
    exact (vertex_cycle h.hp hv).next (h.flip_step hv link)
  have no : G.outer ≠ [] := by simp [h.cut,Side.darts]
  have first : G.outer.head? = some r.start := by rw [h.cut]; rfl
  have head : (G.outer.map Dart.twin).reverse.head? = some r.start := by
    rw [List.head?_reverse,List.getLast?_map,List.getLast?_eq_some_getLast no]
    exact congrArg some (h.start (List.getLast?_eq_some_getLast no) first (.inl rfl) (.inr rfl))
  have nd : (G.outer.map Dart.twin).reverse.Nodup := by
    apply List.nodup_reverse.mpr
    exact h.hp.outer_nodup.map (f := Dart.twin) (fun _ _ e =>
      by simpa [Dart.twin] using congrArg Dart.twin e)
  exact SameCut.same_start h.hp.outer_nodup
    ((face_cycle h.hp h.follows List.mem_cons_self).intersect rev h.hp.outer_nodup nd
      (List.mem_of_mem_head? first) (List.mem_of_mem_head? head)) (first.trans head.symm)

theorem opposite (h : OneFace G l r) : r = Path.opposite l := by
  have he := h.reversed
  rw [h.cut,List.map_append,List.reverse_append] at he
  have ne : r.darts ≠ [] := by simp [Side.darts]
  have last : (l.darts ++ r.darts).getLast? = some (r.darts.getLast ne) := by
    rw [List.getLast?_append,List.getLast?_eq_some_getLast ne,Option.some_or]
  have eq := h.start last (y := l.start) rfl (.inr ⟨_,_,rfl,h.cut⟩) (.inl rfl)
  have head : (r.darts.map Dart.twin).reverse.head? = some l.start := by
    rw [List.head?_reverse,List.getLast?_map,List.getLast?_eq_some_getLast ne]
    exact congrArg some eq
  obtain ⟨ds,e⟩ := List.head?_eq_some_iff.mp head
  rw [e] at he
  have nd := h.hp.outer_nodup
  rw [h.cut] at nd
  have hr : r.darts = (Path.opposite l).darts := by
    rw [Path.opposite_darts]
    exact (Route.split_unique nd he).1
  exact congrArg₂ Side.mk (List.cons.inj hr).1 (List.cons.inj hr).2

end OneFace
end ConvexOrthogonal.Chain
