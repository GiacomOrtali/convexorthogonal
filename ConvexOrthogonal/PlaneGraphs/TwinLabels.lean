import ConvexOrthogonal.PlaneGraphs.LocalLabels
import ConvexOrthogonal.PlaneGraphs.TrialData

/-!
# §3.4, co:14. The local bijections commute with reversing an edge

Swapping a consecutive pair at one vertex forces a swap at the other
vertex. Otherwise the target embedding would order the same pair both
ways in a vertex list of degree at least three.
-/
namespace ConvexOrthogonal.Plane.Outer.Incidence.LocalLabels
variable {V E : Type} {B : Incidence V E} {G H : Plane E}
  {R : B.Rows G} {S : B.Rows H} {r : Bool}
  (P : ∀ v, LocalLabels R S r v)

def pass (d : Dart E) := (P (B.base d)).act d

theorem keep_tip (d) : B.tip (pass P d) = B.tip d := (P _).target _

theorem outside_graph {d : Dart E} (h : d.1 ∉ B.edges) : pass P d = d :=
  (P _).outside _ (fun hm => h ((R.occ _ _).mp hm).1)

theorem at_row {d v} (h : d ∈ R.row v) : pass P d = (P v).act d := by
  rw [pass,((R.occ _ _).mp h).2]

theorem match_row (v) : ((order r (R.row v)).map (pass P)).IsRotated (S.row v) := by
  have eq : (order r (R.row v)).map (pass P) = (order r (R.row v)).map (P v).act :=
    List.map_inj_left.mpr fun _ h => at_row P ((order_mem _ _ _).mp h)
  rw [eq]
  exact (P v).cycle

theorem member {d v} (h : d ∈ R.row v) : pass P d ∈ R.row v :=
  (S.mem R).mp ((match_row P v).mem_iff.mp
    (List.mem_map_of_mem ((order_mem _ _ _).mpr h)))

theorem keep_base (d : Dart E) : B.base (pass P d) = B.base d := by
  by_cases hd : d.1 ∈ B.edges
  · exact ((R.occ _ _).mp (member P ((R.occ (B.base d) d).mpr ⟨hd,rfl⟩))).2
  · rw [outside_graph P hd]

theorem undo_pass : Function.Involutive (pass P) := by
  intro d
  rw [pass,keep_base]
  exact (P _).undo _

theorem track (v) {d e} (step : CyclicNext (order r (R.row v)) d e) :
    CyclicNext (S.row v) (pass P d) (pass P e) :=
  next_change (match_row P v) (step.map _)

variable [DecidableEq E] [Fintype V] {planar : (V → List V) → Prop}

private theorem moved_pair (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (faces : External.FaceBoundaries B)
    {v : V} {d e : Dart E} (hd : d ∈ R.row v) (he : e ∈ R.row v)
    (ne : d ≠ e) (sw : pass P d = e)
    (step : CyclicNext (order r (R.row v)) d e) :
    pass P d.twin = e.twin ∧ pass P e.twin = d.twin := by
  have inv := undo_pass P
  have sw' : pass P e = d := sw ▸ inv d
  have tip : B.tip d = B.tip e := (keep_tip P d).symm.trans (congrArg B.tip sw)
  have other := track P _ (R.reflected_opposite tri faces r hd he tip step)
  have st := track P _ step
  rw [sw,sw'] at st
  have opp := S.opposite tri faces ((R.mem S).mp he) ((R.mem S).mp hd) tip.symm st
  rw [← tip] at opp
  have a := R.twin_row hd
  have b := R.twin_row he
  rw [← tip] at b
  have eq : B.tip d.twin = B.tip e.twin := by
    rw [B.tip_twin,B.tip_twin,((R.occ _ _).mp hd).2,((R.occ _ _).mp he).2]
  have dn : d.twin ≠ e.twin := fun h =>
    ne (by simpa [Dart.twin] using congrArg Dart.twin h)
  have two := (R.consecutive tri w del a b eq dn).2
  rcases two _ (member P a) (keep_tip P _) with same | changed
  · rcases two _ (member P b) ((keep_tip P _).trans eq.symm) with bad | same'
    · exact False.elim (dn (inv.injective (same.trans bad.symm)))
    · rw [same,same'] at other
      exact False.elim (no_backtrack (S.nodup _) (S.lower tri _) opp other)
  · exact ⟨changed,changed ▸ inv d.twin⟩

private theorem moved_twin (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (faces : External.FaceBoundaries B)
    {d : Dart E} (ne : d ≠ pass P d) : pass P d.twin = (pass P d).twin := by
  have hd : d.1 ∈ B.edges := by
    by_contra h
    exact ne (outside_graph P h).symm
  have mem := (R.occ (B.base d) d).mpr ⟨hd,rfl⟩
  have me := member P mem
  have next := (R.consecutive tri w del mem me (keep_tip P _).symm ne).1
  have step : CyclicNext (order r (R.row (B.base d))) d (pass P d) ∨
      CyclicNext (order r (R.row (B.base d))) (pass P d) d := by
    cases r
    · exact next
    · exact next.elim (fun h => .inr h.reverse) (fun h => .inl h.reverse)
  rcases step with a | b
  · exact (moved_pair P tri w del faces mem me ne rfl a).1
  · exact (moved_pair P tri w del faces me mem ne.symm (undo_pass P d) b).2

theorem twin (tri : B.Triconnected) (w : External.Whitney B planar)
    (del : External.DeleteCopies B planar) (faces : External.FaceBoundaries B)
    (d : Dart E) : pass P d.twin = (pass P d).twin := by
  by_cases ne : d ≠ pass P d
  · exact moved_twin P tri w del faces ne
  by_cases nt : d.twin ≠ pass P d.twin
  · have eq := moved_twin P tri w del faces nt
    simpa [Dart.twin] using (congrArg Dart.twin eq).symm
  · rw [← not_ne_iff.mp ne,← not_ne_iff.mp nt]

end ConvexOrthogonal.Plane.Outer.Incidence.LocalLabels
