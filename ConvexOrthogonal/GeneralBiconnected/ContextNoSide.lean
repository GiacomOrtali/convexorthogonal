import ConvexOrthogonal.GeneralBiconnected.ContextHiddenFace

/-! §4.1 le:21(b). A single pole-to-pole side cannot be an entire
ambient face. The arrival would identify two distinct pole stars in
the induced rotations. -/
namespace ConvexOrthogonal.Oracle.Seam.Disk
open Plane
variable {E : Type} [DecidableEq E] {G : Plane E} {s : Shape E} {i : Item E}
    (A : Disk G i) (D : Drawing G s) (ind : G.Induced i.1)

omit [DecidableEq E] in
private theorem before {l : List (Dart E)} {x y : Dart E} (h : CyclicNext l x y) :
    x ∈ l := by
  obtain ⟨a,b,e,_⟩ := h
  rw [e]; simp

include A in
omit [DecidableEq E] in
theorem different_poles {v : List (Dart E)} (mv : v ∈ i.1.vertices)
    (r : i.2.right.start ∈ v) (l : i.2.left.start ∈ v) : False := by
  let c := A.cut
  have hr : c.U.d ∈ v := by rw [c.startU,A.right]; exact r
  have hl : c.left.start ∈ v := by rw [A.left]; exact l
  rcases List.mem_cons.mp (c.U.split.mem_iff.mp mv) with eq | m
  · rw [eq] at hl
    apply c.outside
    rw [Series.Branch.darts,← c.U.block]
    exact List.perm_append_comm.mem_iff.mp hl
  exact c.U.other_fact m hr rfl

include A D ind in
private theorem side (p q : Side E)
    (cut : i.1.outer.IsRotated (q.darts ++ p.darts))
    (different : ∀ v ∈ i.1.vertices, q.start ∈ v → p.start ∈ v → False) :
    ¬G.outer.IsRotated p.darts := by
  intro e
  have ne : p.darts ≠ [] := List.cons_ne_nil _ _
  let d := p.darts.getLast ne
  have last : p.darts.getLast? = some d := List.getLast?_eq_some_getLast ne
  have within : CyclicNext (q.darts ++ p.darts) d q.start :=
    CyclicNext.wrap (by rw [List.getLast?_append,last,Option.some_or]) rfl
  have child : CyclicNext i.1.outer d q.start := by
    obtain ⟨a,b,u,v⟩ := Outer.split_rotation cut
    rw [u]; rw [v] at within
    exact within.rotate
  have onSide : CyclicNext p.darts d p.start := CyclicNext.wrap last rfl
  have ambient : CyclicNext G.outer d p.start := by
    obtain ⟨a,b,u,v⟩ := Outer.split_rotation e
    rw [u]; rw [v] at onSide
    exact onSide.rotate
  obtain ⟨v,mv,turn⟩ := A.order _ List.mem_cons_self _ _ child
  obtain ⟨w,mw,step⟩ := D.order _ List.mem_cons_self _ _ ambient
  obtain ⟨t,mt,eq⟩ := ind v mv
  have same := Lens.Boundary.unique D.part mw mt (before step)
    (List.mem_filter.mp (eq.mem_iff.mp (before turn))).1
  subst t
  apply different _ mv turn.mem_target
  apply eq.mem_iff.mpr
  refine List.mem_filter.mpr ⟨step.mem_target,decide_eq_true ?_⟩
  have mm : p.start ∈ i.1.outer :=
    cut.mem_iff.mpr (List.mem_append_right _ List.mem_cons_self)
  exact (mem_darts p.start _).mp (i.2.partition.walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,List.mem_cons_self,mm⟩))

include A D ind in
theorem not_side (two : 2 ≤ G.outer.length) (x : Key i × Bank) :
    ¬G.outer.IsRotated ((pieces D i).route x).darts := by
  rcases x with ⟨_|e,b⟩
  · cases b
    · exact side A D ind i.2.left i.2.right (by rw [i.2.cut])
        (fun _ m r l => A.different_poles m r l)
    · exact side A D ind i.2.right i.2.left (by rw [i.2.cut]; exact List.isRotated_append)
        (fun _ m l r => A.different_poles m r l)
  · intro h
    have eq := h.perm.length_eq
    have len : (((pieces D i).route (some e,b)).darts).length = 1 := by cases b <;> rfl
    omega

end ConvexOrthogonal.Oracle.Seam.Disk
