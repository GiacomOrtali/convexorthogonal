import ConvexOrthogonal.SeriesParallel.Region
import ConvexOrthogonal.SeriesParallel.ParallelRegular
import ConvexOrthogonal.GeneralBiconnected.ChainDominance

/-! §4.2, le:23. A real edge as a marked region. Either direction can
be chosen as u → v. Its two sides use opposite darts. Each pole contributes
one sector of size four even though the edge may have arbitrarily many bends. -/
namespace ConvexOrthogonal.Q
variable {E : Type} {d : Dart E} {u v : PoleSpec (Dart E)} {s : State u v}

/-- The outer walk crosses the edge twice. -/
def graph (d : Dart E) : Plane E where
  edges := [d.1]
  vertices := [[d],[d.twin]]
  inner := []
  outer := [d,d.twin]

def region (d : Dart E) : Region E := fun G l r =>
  G = graph d ∧ l = ⟨d.twin,[]⟩ ∧ r = ⟨d,[]⟩

private theorem neq (d : Dart E) : d ≠ d.twin := by
  rcases d with ⟨_,b⟩
  cases b <;> simp [Dart.twin]

theorem partitions (d : Dart E) : (graph d).Partitions := by
  have h : [d,d.twin].Perm (Plane.darts [d.1]) := by
    rcases d with ⟨_,b⟩
    cases b
    · exact .refl _
    · exact .swap _ _ _
  exact ⟨by simp [graph],h,h⟩

theorem follows (d : Dart E) : (graph d).FollowsRotation := by
  intro l hl x y step
  have nd : [d,d.twin].Nodup := by simp [neq]
  obtain rfl : l = [d,d.twin] := List.mem_singleton.mp hl
  have hx : x ∈ [d,d.twin] := by obtain ⟨_,_,e,_⟩ := step; simp [e]
  rcases List.mem_cons.mp hx with rfl | hx
  · obtain rfl := Route.next_unique nd step (show CyclicNext [x,x.twin] x x.twin from
      ⟨[],[x.twin],rfl,rfl⟩)
    exact ⟨[x.twin],by simp [graph],[],[],rfl,rfl⟩
  · obtain rfl := List.mem_singleton.mp hx
    have ey := Route.next_unique nd step (show CyclicNext [d,d.twin] d.twin d from
      ⟨[d],[],rfl,rfl⟩)
    subst y
    rw [show d.twin.twin = d from by simp [Dart.twin]]
    exact ⟨[d],by simp [graph],[],[],rfl,rfl⟩

theorem connected (d : Dart E) : (graph d).DartConnected := by
  intro x hx y hy
  have each (z) (hz : z ∈ Plane.darts (graph d).edges) :
      Relation.EqvGen (graph d).DartStep d z := by
    have mem : z ∈ [d,d.twin] := (partitions d).walks.mem_iff.mpr hz
    rcases List.mem_cons.mp mem with rfl | h
    · exact .refl _
    · exact .rel _ _ (.inr ⟨List.mem_cons_self,List.mem_singleton.mp h⟩)
  exact .trans _ _ _ (.symm _ _ (each x hx)) (each y hy)

theorem tracks (d : Dart E) : Region.Tracks (region d) [d.1] := by
  rintro _ _ _ ⟨rfl,_,_⟩
  exact ⟨.refl _,follows d⟩

theorem separate (hu : u.inside = [d]) (hv : v.inside = [d.twin]) : Region.Separate u v := by
  simp [Region.Separate,hu,hv,neq]

theorem regular {G : Plane E} {p : PartialShape G} (h : region d G p.left p.right)
    (hu : u.inside = [d]) (hv : v.inside = [d.twin]) (s : State u v) :
    Parallel.RegularSides p s.portU s.portV := by
  obtain ⟨rfl,hl,hr⟩ := h
  have single (x : Dart E) : (graph d).SimpleFace [x] :=
    fun _ _ _ _ _ _ i k => (List.mem_singleton.mp i).trans (List.mem_singleton.mp k).symm
  refine ⟨by simp [graph],by rw [hl]; exact single _,by rw [hr]; exact single _,?_,?_⟩
  · rw [hl,(show s.portU.block = [d] from by have h := s.portU.block_perm; rw [hu] at h; exact h.eq_singleton)]
    simp [Side.darts,(neq d).symm]
  · rw [hr,(show s.portV.block = [d.twin] from by have h := s.portV.block_perm; rw [hv] at h; exact h.eq_singleton)]
    simp [Side.darts,neq]

private def bends (d : Dart E) (w : Word) : Shape E where
  sector _ := none
  bends _ := if d.2 then w else bar w

private theorem words (d : Dart E) (w : Word) :
    (Side.mk d.twin []).word (bends d w) = w ∧
    (Side.mk d []).word (bends d w) = bar w := by
  rcases d with ⟨_,b⟩
  cases b <;> simp [Side.word,bends,Shape.turns,Shape.boundary,Dart.twin]

def build (d : Dart E) (w : Word) (h : Chain.Accepts 4 s w) : PartialShape (graph d) where
  shape := bends d w
  angle _ := 4
  left := ⟨d.twin,[]⟩
  right := ⟨d,[]⟩
  kind := s.kind
  partition := partitions d
  euler := rfl
  sectors := by
    intro l hl
    simp [graph] at hl
    rcases hl with rfl | rfl <;> rfl
  sizes := by simp
  internal := by simp [graph]
  cut := rfl
  left_measured := by simp [Side.measured]
  right_measured := by simp [Side.measured]
  left_ok := by rw [(words d w).1]; exact h.1.1
  right_ok := by rw [(words d w).2]; exact h.2.1.1

theorem state (hu : u.inside = [d]) (hv : v.inside = [d.twin]) {w : Word}
    (h : Chain.Accepts 4 s w) : (build d w h).HasState s := by
  refine ⟨rfl,(congrArg summary (words d w).1).trans h.2.2.1,
    (congrArg summary (words d w).2).trans h.2.2.2,?_,?_⟩
  · have hm := Chain.port_match s.portU (by simp [hu])
    rw [hu] at hm
    exact ⟨[d],⟨rfl,[],[d],by simp [graph],rfl⟩,hm⟩
  · have hm := Chain.port_match s.portV (by simp [hv])
    rw [hv] at hm
    exact ⟨[d.twin],⟨rfl,[],[d.twin],by simp [graph],rfl⟩,hm⟩

theorem expose {G : Plane E} {p : PartialShape G} (h : region d G p.left p.right) :
    p.R = bar p.L ∧ G.cost p.shape = p.L.length := by
  obtain ⟨rfl,hl,hr⟩ := h
  unfold PartialShape.L PartialShape.R
  rw [hl,hr]
  rcases d with ⟨_,b⟩
  cases b <;> simp [graph,Plane.cost,Side.word,Shape.turns,Shape.boundary,Dart.twin]

theorem table (hu : u.inside = [d]) (hv : v.inside = [d.twin]) :
    Item.table (Region.items (region d)) = Chain.entry (u:=u) (v:=v) 4 0 := by
  have lu : u.inside.length = 1 := by simp [hu]
  have lv : v.inside.length = 1 := by simp [hv]
  funext s
  apply Table.ext
  intro n
  rw [Item.table,Table.exact_below,Chain.entry_below lu lv]
  constructor
  · rintro ⟨⟨G,p⟩,⟨hr,hs⟩,le⟩
    have ⟨eq,hc⟩ := expose (p:=p) hr
    change G.cost p.shape ≤ n at le
    rw [hc] at le
    obtain ⟨hk,hl,hR,_,_⟩ := hs
    refine ⟨.last p.L,⟨rfl,trivial,Chain.port_match _ lu,Chain.port_match _ lv,?_⟩,le⟩
    change Chain.Accepts 4 s p.L
    rw [Chain.Accepts,← hk,← eq]
    exact ⟨(Chain.bounded_four ..).mpr p.left_ok,(Chain.bounded_four ..).mpr p.right_ok,hl,hR⟩
  · rintro ⟨a,ha,le⟩
    let p := build d a.left ha.accepts
    have hr : region d (graph d) p.left p.right := ⟨rfl,rfl,rfl⟩
    refine ⟨⟨graph d,p⟩,⟨hr,state hu hv ha.accepts⟩,?_⟩
    change (graph d).cost p.shape ≤ n
    have hh : p.L = a.left := (words d a.left).1
    rw [(expose (p:=p) hr).2,hh]
    have := a.lower_bound
    have := ha.1
    omega

end ConvexOrthogonal.Q
