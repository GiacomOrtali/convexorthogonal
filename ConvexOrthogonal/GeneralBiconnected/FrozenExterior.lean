import ConvexOrthogonal.Preliminaries.Indexing
import ConvexOrthogonal.GeneralBiconnected.Lens
import ConvexOrthogonal.GeneralBiconnected.Tables
import ConvexOrthogonal.SeriesParallel.SeriesTable

/-! §5.3, le:compatible-R-oracle. Completing a frozen child's
record after choosing the rotation of a neighboring lens permutes
only exterior dart names. Every witness and the exact and dominance
minima survive this change. The angular entries stay in place. -/
namespace ConvexOrthogonal
namespace PortRecord
variable {D : Type} {p : PoleSpec D}

def reindex (a : PortRecord p) {xs : List D} (h : xs.Perm p.outside) : PortRecord p where
  block := a.block
  rest := xs
  sectors := a.sectors
  block_perm := a.block_perm
  rest_perm := h
  sizes := by
    rw [a.sizes,List.length_append,List.length_append,h.length_eq,a.rest_perm.length_eq]
  positive := a.positive
  total := a.total

theorem reindex_self (a : PortRecord p) : a.reindex a.rest_perm = a := rfl
theorem reindex_twice (a : PortRecord p) {xs ys : List D} (h : xs.Perm p.outside)
    (k : ys.Perm p.outside) : (a.reindex h).reindex k = a.reindex k := rfl

end PortRecord

namespace State
variable {D : Type} {u v : PoleSpec D} {s q : State u v}
  {xs ys : List D} (a : xs.Perm u.outside) (b : ys.Perm v.outside)

def reindex (q : State u v) {xs ys : List D}
    (a : xs.Perm u.outside) (b : ys.Perm v.outside) : State u v :=
  { q with portU := q.portU.reindex a,portV := q.portV.reindex b }

theorem DominatesState.reindex (h : s.DominatesState q) :
    (s.reindex a b).DominatesState (q.reindex a b) :=
  ⟨congrArg (fun r : PortRecord u => r.reindex a) h.1,
    congrArg (fun r : PortRecord v => r.reindex b) h.2.1,h.2.2⟩

theorem reindex_three : (s.reindex a b).ThreeCapState ↔ s.ThreeCapState := Iff.rfl

end State

namespace Item
open Table
variable {E : Type} {u v : PoleSpec (Dart E)} {xs ys : List (Dart E)}
  (P : Item E → Prop) (q : State u v) (a : xs.Perm u.outside) (b : ys.Perm v.outside)

theorem reindex_realizes (i : Item E) : realizes P i (q.reindex a b) ↔ realizes P i q := Iff.rfl

theorem reindex_cost : table P (q.reindex a b) = table P q := rfl

private theorem carry (n : Nat) (h : Below (State.dominanceTable (table P) q) n) :
    Below (State.dominanceTable (table P) (q.reindex a b)) n := by
  obtain ⟨s,dom,low⟩ := dominance_below.mp h
  exact dominance_below.mpr ⟨s.reindex a b,dom.reindex a b,low⟩

theorem reindex_dominance :
    State.dominanceTable (table P) (q.reindex a b) = State.dominanceTable (table P) q := by
  apply Table.ext
  exact fun n => ⟨carry P (q.reindex a b) q.portU.rest_perm q.portV.rest_perm n,
    carry P q a b n⟩

end Item

namespace PortRecord
open Equiv
variable {D : Type} {p q : PoleSpec D} {a : PortRecord p} {b : PortRecord q}

private theorem zipped (f : D → D) (ds : List D) (ns : List Nat) :
    (ds.map f).zip ns = (ds.zip ns).map (fun x => (f x.1,x.2)) := by
  induction ds generalizing ns with
  | nil => rfl
  | cons d ds ih => cases ns <;> simp [ih]

theorem Compatible.change_names {c : PortRecord p} {d : PortRecord q}
    (h : a.Compatible b) (f : D → D)
    (left : c.order = a.order.map f) (right : d.order = b.order.map f)
    (ls : c.sectors = a.sectors) (rs : d.sectors = b.sectors) :
    c.Compatible d := by
  obtain ⟨x,y,u,v⟩ := h
  let g : D × Nat → D × Nat := fun t => (f t.1,t.2)
  exact ⟨x.map g,y.map g,by
    rw [entries,left,ls,zipped,← List.map_append,← u]; rfl,by
    rw [entries,right,rs,zipped,← List.map_append,← v]; rfl⟩

private theorem forced_equal (a b : PortRecord p) (inside : p.inside.length = 2)
    (outside : 2 ≤ p.outside.length) : a.sectors = b.sectors := by
  have one (r : PortRecord p) : r.sectors = List.replicate 4 1 := by
    obtain ⟨n,k⟩ := (Lens.forced_sectors r outside).2.2 inside
    exact List.eq_replicate_iff.mpr ⟨r.sizes.trans n,k⟩
  exact (one a).trans (one b).symm

variable [DecidableEq D] {x y : D}

theorem swap_outside (r : PortRecord q) (hx : x ∈ q.outside) (hy : y ∈ q.outside) :
    (r.rest.map (swap x y)).Perm q.outside := by
  have nd := (List.nodup_append.mp q.distinct).2.1
  apply (List.perm_ext_iff_of_nodup
    ((r.rest_perm.symm.nodup nd).map (swap x y).injective) nd).mpr
  have closed (d : D) (m : d ∈ q.outside) : swap x y d ∈ q.outside := by
    rw [swap_apply_def]
    split_ifs <;> assumption
  intro d
  constructor
  · intro h
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp h
    exact closed t (r.rest_perm.mem_iff.mp m)
  exact fun h => List.mem_map.mpr ⟨_,r.rest_perm.mem_iff.mpr (closed d h),swap_apply_self _ _ _⟩

theorem swap_order (r : PortRecord q) (hx : x ∈ q.outside) (hy : y ∈ q.outside) :
    (r.reindex (r.swap_outside hx hy)).order = r.order.map (swap x y) := by
  have dis := (List.nodup_append.mp q.distinct).2.2
  have fixed : r.block.map (swap x y) = r.block := by
    have idMap := List.map_congr_left (l:=r.block) (f:=swap x y) (g:=id) fun t m =>
      swap_apply_of_ne_of_ne (dis _ (r.block_perm.mem_iff.mp m) x hx)
        (dis _ (r.block_perm.mem_iff.mp m) y hy)
    exact idMap.trans (List.map_id _)
  rw [order,order,List.map_append,fixed]
  rfl

theorem Compatible.frozen_neighbors (h : a.Compatible b)
    (ax : x ∈ p.outside) (ay : y ∈ p.outside)
    (bx : x ∈ q.outside) (by' : y ∈ q.outside) :
    (a.reindex (a.swap_outside ax ay)).Compatible (b.reindex (b.swap_outside bx by')) :=
  h.change_names (swap x y) (a.swap_order ax ay) (b.swap_order bx by') rfl rfl

/-- The order on the lens changes from [x,y] to [y,x]. Complete the
exterior order of the actual lens witness using the previous exterior
order. A frozen neighbor needs only an exterior permutation. -/
theorem Compatible.lens_neighbor {actual : PortRecord p} (h : a.Compatible b)
    (old : a.block = [x,y]) (now : actual.block = [y,x]) (outside : 2 ≤ p.outside.length)
    (bx : x ∈ q.outside) (by' : y ∈ q.outside) :
    (actual.reindex a.rest_perm).Compatible (b.reindex (b.swap_outside bx by')) := by
  have dis := (List.nodup_append.mp p.distinct).2.2
  have mx := a.block_perm.mem_iff.mp (show x ∈ a.block by simp [old])
  have my := a.block_perm.mem_iff.mp (show y ∈ a.block by simp [old])
  have fixed : a.rest.map (swap x y) = a.rest := by
    have idMap := List.map_congr_left (l:=a.rest) (f:=swap x y) (g:=id) fun t m =>
      swap_apply_of_ne_of_ne (dis x mx _ (a.rest_perm.mem_iff.mp m)).symm
        (dis y my _ (a.rest_perm.mem_iff.mp m)).symm
    exact idMap.trans (List.map_id _)
  apply h.change_names (swap x y) _ (b.swap_order bx by') _ rfl
  · change actual.block ++ a.rest = (a.block ++ a.rest).map (swap x y)
    rw [now,old,List.map_append,fixed]
    simp
  exact forced_equal actual a (a.block_perm.length_eq.symm.trans (by rw [old]; rfl)) outside

/-- Use the very order of the chosen lens witness, either the planned
one or its reversal. A single permutation works at all frozen neighbors. -/
theorem complete_lens (a actual : PortRecord p)
    (pair : p.inside.length = 2) (out : 2 ≤ p.outside.length) :
    ∃ f : Equiv.Perm D, (actual.reindex a.rest_perm).order = a.order.map f ∧
      (actual.reindex a.rest_perm).sectors = a.sectors ∧
      ∀ {q : PoleSpec D} (b : PortRecord q), p.inside ⊆ q.outside →
        ∃ h : (b.rest.map f).Perm q.outside, (b.reindex h).order = b.order.map f := by
  have sector := forced_equal actual a pair out
  by_cases same : actual.block = a.block
  · refine ⟨Equiv.refl _,?_,sector,?_⟩
    · change actual.block ++ a.rest = a.order.map id
      rw [same,List.map_id]; rfl
    intro q b _
    change ∃ h : (b.rest.map id).Perm _, (b.reindex h).order = b.order.map id
    rw [List.map_id,List.map_id]
    exact ⟨b.rest_perm,rfl⟩
  have size := a.block_perm.length_eq.trans pair
  obtain ⟨x,y,old⟩ := List.length_eq_two.mp size
  have ne := actual.block_perm.trans a.block_perm.symm
  rw [old] at ne
  have now : actual.block = [y,x] := by
    obtain ⟨m,n,e⟩ := List.length_eq_two.mp (actual.block_perm.length_eq.trans pair)
    rw [e] at ne
    rcases List.mem_cons.mp (ne.mem_iff.mp List.mem_cons_self) with eq | eq
    · subst m
      exact (same (e.trans (by rw [old,ne.cons_inv.eq_singleton]))).elim
    have my := List.mem_singleton.mp eq
    subst m
    rw [e,(ne.trans (.swap _ _ _)).cons_inv.eq_singleton]
  have mx := a.block_perm.mem_iff.mp (show x ∈ a.block by simp [old])
  have my := a.block_perm.mem_iff.mp (show y ∈ a.block by simp [old])
  refine ⟨swap x y,?_,sector,fun b h => ⟨b.swap_outside (h mx) (h my),b.swap_order (h mx) (h my)⟩⟩
  have dis := (List.nodup_append.mp p.distinct).2.2
  have fixed : a.rest.map (swap x y) = a.rest := by
    have idMap := List.map_congr_left (l:=a.rest) (f:=swap x y) (g:=id) fun t m =>
      swap_apply_of_ne_of_ne (dis x mx _ (a.rest_perm.mem_iff.mp m)).symm
        (dis y my _ (a.rest_perm.mem_iff.mp m)).symm
    exact idMap.trans (List.map_id _)
  change actual.block ++ a.rest = (a.block ++ a.rest).map (swap x y)
  rw [now,old,List.map_append,fixed]
  simp

end PortRecord

end ConvexOrthogonal
