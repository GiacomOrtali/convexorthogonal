import ConvexOrthogonal.SeriesParallel.Gates

/-! §4.4. The local incidence conditions for an ordered SP decomposition.
Lists encode sets, so no order of the pole darts is prescribed. -/
namespace ConvexOrthogonal
variable {E : Type}
namespace PoleSpec
variable {D : Type} {a b c u : PoleSpec D}

def Junction (a b : PoleSpec D) :=
  b.inside.Perm a.outside ∧ a.inside.Perm b.outside

structure Pair (a b u : PoleSpec D) : Prop where
  joint : (a.inside ++ b.inside).Perm u.inside
  first : (b.inside ++ u.outside).Perm a.outside
  second : (a.inside ++ u.outside).Perm b.outside

theorem Pair.flip (h : Pair a b u) : Pair b a u :=
  ⟨List.perm_append_comm.trans h.joint,h.second,h.first⟩

def Group (a b c u : PoleSpec D) := ∃ m, Pair a b m ∧ Pair m c u

theorem Group.flip (h : Group a b c u) : Group b a c u := by
  obtain ⟨m,h,g⟩ := h
  exact ⟨m,h.flip,g⟩

/-- Each child has the other two children and the exterior as its
complement. The intermediate groupings below are derived. -/
structure Trio (a b c u : PoleSpec D) : Prop where
  joint : (a.inside ++ b.inside ++ c.inside).Perm u.inside
  first : (b.inside ++ c.inside ++ u.outside).Perm a.outside
  second : (a.inside ++ c.inside ++ u.outside).Perm b.outside
  third : (a.inside ++ b.inside ++ u.outside).Perm c.outside

theorem Trio.group (h : Trio a b c u) : Group a b c u := by
  have nd : (a.inside ++ b.inside ++ (c.inside ++ u.outside)).Nodup := by
    rw [← List.append_assoc]
    exact (h.joint.symm.append_right _).nodup u.distinct
  let m : PoleSpec D := ⟨a.inside ++ b.inside,c.inside ++ u.outside,
    fun eq => a.inside_ne (List.append_eq_nil_iff.mp eq).1,
    fun eq => c.inside_ne (List.append_eq_nil_iff.mp eq).1,nd⟩
  refine ⟨m,⟨.refl _,?_,?_⟩,h.joint,.refl _,h.third⟩
  · simpa only [m,List.append_assoc] using h.first
  · simpa only [m,List.append_assoc] using h.second

theorem Trio.flip (h : Trio a b c u) : Trio b a c u :=
  ⟨(List.perm_append_comm.append_right _).trans h.joint,h.second,h.first,
    (List.perm_append_comm.append_right _).trans h.third⟩

theorem Trio.swapLast (h : Trio a b c u) : Trio a c b u := by
  refine ⟨?_,(List.perm_append_comm.append_right _).trans h.first,h.third,h.second⟩
  rw [List.append_assoc]
  exact (List.perm_append_comm.append_left _).trans (by rw [← List.append_assoc]; exact h.joint)
end PoleSpec

namespace Plan
def Wired : {u v : PoleSpec (Dart E)} → Plan E u v → Prop
  | _,_,.edge _ _ _ => True
  | _,_,@Plan.series _ _ w w' _ x y _ => x.Wired ∧ y.Wired ∧ w.Junction w'
  | u,v,@Plan.both _ ua va ub vb _ _ x y _ =>
      x.Wired ∧ y.Wired ∧ ua.Pair ub u ∧ va.Pair vb v
  | u,v,@Plan.six _ ua va ub vb uc vc _ _ x y z _ =>
      x.Wired ∧ y.Wired ∧ z.Wired ∧ ua.Trio ub uc u ∧ va.Trio vb vc v
end Plan

namespace SPQR
variable {N V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
  {u v : PoleSpec (Dart E)}

def Gate.Wired (g : Gate D L d u v) : Prop := by
  cases g with
  | edge => exact True
  | series _ p _ => exact (L p.x).2.Junction (L p.y).1
  | both _ p _ => exact (L p.x).1.Pair (L p.y).1 u ∧ (L p.x).2.Pair (L p.y).2 v
  | six _ p _ =>
    exact (L p.x).1.Trio (L p.y).1 (L p.z).1 u ∧ (L p.x).2.Trio (L p.y).2 (L p.z).2 v

theorem Gate.wired (g : Gate D L d u v) (sub : (j : Wire D) → d.Child j.1 → Subplan L j)
    (h : g.Wired) (ih : ∀ j k, (sub j k).Wired) : (g.tree sub).Wired := by
  cases g with
  | edge => exact True.intro
  | series _ p _ | both _ p _ => exact ⟨ih _ p.cx,ih _ p.cy,h⟩
  | six _ p _ => exact ⟨ih _ p.cx,ih _ p.cy,ih _ p.cz,h⟩

theorem Instructions.wired (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (w : ∀ i, (I i).Wired) (i : Wire D) :
    (I.expand ns all i).Wired := by
  rw [expand]
  apply Gate.wired _ _ (w i)
  intro j hj
  exact Instructions.wired I ns all w j
termination_by Direction.weight ns i.1
decreasing_by exact hj.smaller ns (all _)

end SPQR
end ConvexOrthogonal
