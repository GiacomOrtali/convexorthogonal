import ConvexOrthogonal.PlaneGraphs.Triconnected
import ConvexOrthogonal.External.BiconnectedBoundaries
import ConvexOrthogonal.GeneralBiconnected.CutSurface

/-! §2 le:spqr. Named vertex rows survive the cut, with the same
vertex set. Apply the standard boundary theorem only after establishing
biconnectivity of the remaining graph. -/
namespace ConvexOrthogonal.Plane
open Lens.Boundary
variable {V E : Type} {G : Plane E} {d : Dart E}

theorem Removal.row (r : G.Removal d) (hp : G.Partitions) {l} (hl : l ∈ G.vertices) :
    ∃ w ∈ r.graph.vertices, w ⊆ l ∧
      ∀ a : Dart E, a ∈ l → a.1 ∈ r.edges → a ∈ w := by
  have front {x : Dart E} {w} (p : After l x w) (i : x.1 = d.1) :
      w ⊆ l ∧ ∀ a : Dart E, a ∈ l → a.1 ∈ r.edges → a ∈ w := by
    refine ⟨fun _ h => p.perm.mem_iff.mpr (List.mem_cons_of_mem _ h),?_⟩
    intro a ha he
    apply (List.mem_cons.mp (p.perm.mem_iff.mp ha)).resolve_left
    intro eq
    rw [eq,i] at he
    exact (List.nodup_cons.mp (r.es.nodup hp.unique)).1 he
  rcases List.mem_cons.mp (r.vs.mem_iff.mp hl) with eq|other
  · subst l
    exact ⟨_,List.mem_cons_self,front r.atU rfl⟩
  rcases List.mem_cons.mp other with eq|other'
  · subst l
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,front r.atV rfl⟩
  exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ other'),fun _ h => h,fun _ h _ => h⟩

namespace Outer.Incidence.Rows
variable {B : Incidence V E} (R : B.Rows G)

theorem no_loops (R : B.Rows G) : G.Loopless := by
  intro l hl x hx ht
  obtain ⟨v,rfl⟩ := R.complete _ hl
  obtain ⟨i,a⟩ := (R.occ _ _).mp hx
  exact B.loopless x i (a.trans ((R.occ _ _).mp ht).2.symm)

theorem lengths (R : B.Rows G) (l) (hl : l ∈ G.outer :: G.inner) : 2 ≤ l.length := by
  have ne := R.nonempty l hl
  match l with
  | [] => contradiction
  | [x] =>
    have step : CyclicNext [x] x x := ⟨[],[],rfl,rfl⟩
    obtain ⟨v,hv,s⟩ := R.rot _ hl _ _ step
    exact (R.no_loops v hv x (next_mem s).2 (next_mem s).1).elim
  | _::_::_ => simp

variable [Fintype V] (tri : B.Triconnected)
include R tri

theorem degree_three (v) (hv : v ∈ G.vertices) : 3 ≤ v.length := by
  classical
  obtain ⟨i,rfl⟩ := R.complete v hv
  exact R.lower tri i

theorem surface (faces : External.BiconnectedBoundaries V E) : G.CutSurface :=
  ⟨R.part,R.rot,R.connected tri,R.no_loops,faces B tri.biconnected R,
    fun v hv => Nat.le_trans (by decide : 2 ≤ 3) (R.degree_three tri v hv),
    R.euler,fun l hl => R.lengths l (List.mem_cons_of_mem _ hl)⟩

theorem retained (r : G.Removal d) :
    Nonempty ((B.without (R.edges.trans r.es)).Rows r.graph) := by
  choose row listed sub lift using fun v => r.row R.part (R.listed v)
  have part := r.partitions R.part
  refine ⟨⟨row,.refl _,listed,?_,?_,?_,part,(r.rotation_iff R.part).mp R.rot,?_,
    r.euler R.euler⟩⟩
  · intro l hl
    obtain ⟨w,hw,sw,len⟩ := r.vertex_restriction _ hl
    have low := R.degree_three tri w hw
    obtain ⟨v,rfl⟩ := R.complete _ hw
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil l (show l ≠ [] from by
      intro eq; rw [eq] at len; simp at len; omega)
    have edge := (mem_darts x _).mp (part.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hl,hx⟩))
    exact ⟨v,unique part (listed v) hl (lift v x (sw hx) edge) hx⟩
  · intro v x
    constructor
    · intro h
      exact ⟨(mem_darts _ _).mp (part.vertices.mem_iff.mp
        (List.mem_flatten.mpr ⟨_,listed v,h⟩)),((R.occ _ _).mp (sub v h)).2⟩
    · rintro ⟨a,b⟩
      exact lift v x ((R.occ _ _).mpr ⟨R.edges.mem_iff.mpr (r.es.mem_iff.mpr
        (List.mem_cons_of_mem _ a)),b⟩) a
  · intro v
    exact (List.Nodup.length_le_of_subset (Lens.Boundary.nodup part (listed v)) (sub v)).trans (R.upper v)
  · intro l hl
    rcases List.mem_cons.mp hl with eq|i
    · rw [eq]; simp [Removal.graph,Side.darts]
    exact R.nonempty l (List.mem_cons_of_mem _ (r.fs.mem_iff.mpr (List.mem_cons_of_mem _ i)))

theorem joined (faces : External.BiconnectedBoundaries V E) (r : G.Removal d) :
    r.graph.SimpleFace r.graph.outer := by
  obtain ⟨S⟩ := R.retained tri r
  exact faces _ (tri.without (R.edges.trans r.es)) S _ List.mem_cons_self

end Outer.Incidence.Rows
end ConvexOrthogonal.Plane
