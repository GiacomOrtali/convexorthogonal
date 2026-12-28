import ConvexOrthogonal.SeriesParallel.RootInsertion
import ConvexOrthogonal.SeriesParallel.Glue
import ConvexOrthogonal.GeneralBiconnected.ThreeCapTransitions

/-! §4.5 le:27. Split the two outside angles of an **independently
chosen** partial representation, insert a real edge with any bend word,
and recover the two cyclic face constraints. The dart on the outer face
determines which direction of the stored bend word is read first. -/
namespace ConvexOrthogonal.Plane.Removal
open Join
variable {E : Type} {G : Plane E} {d : Dart E} (r : Removal G d)

structure Split where
  ui : Turn
  vi : Turn
  uo : Turn
  vo : Turn

def Split.u (a : Split) := sectorSize a.uo + sectorSize a.ui
def Split.v (a : Split) := sectorSize a.vi + sectorSize a.vo

def Compatible (a : Split) (p : PartialShape r.graph) : Prop :=
  p.left = r.L ∧ p.right = r.R ∧ p.kind = .IO ∧
  p.angle r.R.start = a.u ∧ p.angle r.L.start = a.v

def edgeWords (d : Dart E) (w : Word) : Sides :=
  edgeSides ⟨fun _ => none,fun _ => w⟩ d

theorem words_eq (s : Shape E) : edgeWords d (s.bends d.1) = edgeSides s d := rfl

def Accepted (a : Split) (w : Word) (p : PartialShape r.graph) : Prop :=
  r.Compatible a p ∧
  Join.closure (edgeWords d w) (r.otherSides p.shape) a.ui a.vi a.uo a.vo

private theorem measured {a : Split} {p : PartialShape r.graph}
    (h : r.Compatible a p) {x : Dart E} (hx : x ∈ r.graph.vertices.flatten)
    (hu : x ≠ r.R.start) (hv : x ≠ r.L.start) :
    p.angle x = sectorSize (p.shape.sector x) := by
  have hm := p.partition.walks.mem_iff.mpr (p.partition.vertices.mem_iff.mp hx)
  rw [List.flatten_cons,p.cut] at hm
  rcases List.mem_append.mp hm with hs|hi
  · rcases List.mem_append.mp hs with hr|hl
    · exact p.right_measured x ((List.mem_cons.mp hr).resolve_left (h.2.1.symm ▸ hu))
    · exact p.left_measured x ((List.mem_cons.mp hl).resolve_left (h.1.symm ▸ hv))
  · obtain ⟨l,hl,hx⟩ := List.mem_flatten.mp hi
    exact (p.internal l hl).1 x hx

variable [DecidableEq E]

def insert (a : Split) (w : Word) (p : PartialShape r.graph) : Shape E :=
  r.extend p.shape w a.ui a.vi a.uo a.vo

variable {a : Split} {w : Word} {p : PartialShape r.graph}

theorem insert_angles (h : G.Partitions) (hp : r.Compatible a p)
    {x : Dart E} (hx : x ∈ r.graph.vertices.flatten) :
    r.angle (r.insert a w p) x = p.angle x := by
  unfold insert
  by_cases hu : x = r.R.start
  · rw [hu,r.angle_u,r.extend_uo _ _ _ _ _ _ h,r.extend_ui]
    exact hp.2.2.2.1.symm
  by_cases hv : x = r.L.start
  · rw [hv,r.angle_v _ h,r.extend_vi _ _ _ _ _ _ h,r.extend_vo]
    exact hp.2.2.2.2.symm
  have hx' : x ∈ r.ur ++ r.vr ++ r.vertices.flatten := by
    simpa [graph,hu,hv,or_assoc] using hx
  rw [r.unchanged _ ⟨hu,hv⟩,r.extend_vertex _ _ _ _ _ _ h hx']
  exact (r.measured hp hx hu hv).symm

theorem insert_valid (h : G.Partitions) (hp : r.Accepted a w p) :
    G.Convex (r.insert a w p) ∧ G.cost (r.insert a w p) = w.length + r.graph.cost p.shape := by
  refine ⟨(r.glue h ?_ ?_ ?_).1,r.extend_cost _ _ _ _ _ _ h⟩
  · intro l hl
    rw [← p.sectors l hl]
    apply congrArg List.sum
    exact List.map_congr_left fun x hx =>
      r.insert_angles h hp.1 (List.mem_flatten.mpr ⟨l,hl,hx⟩)
  · intro l hl
    rw [insert,r.extend_inner _ _ _ _ _ _ h hl]
    exact (p.internal l hl).2
  · unfold insert
    rw [← words_eq,r.extend_bends,r.extend_otherSides _ _ _ _ _ _ h,
      r.extend_ui,r.extend_vi _ _ _ _ _ _ h,r.extend_uo _ _ _ _ _ _ h,r.extend_vo]
    exact hp.2

def splitAt (s : Shape E) : Split :=
  ⟨s.sector d.twin,s.sector r.L.start,s.sector r.R.start,s.sector d⟩

theorem read_back (h : G.Partitions) {s : Shape E} (hc : G.Convex s)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    r.Accepted (r.splitAt s) (s.bends d.1) (r.restrict h hc euler) :=
  ⟨⟨rfl,rfl,rfl,r.angle_u s,r.angle_v s h⟩,r.closure hc⟩

/-- All attainable numbers of bends for the fixed embedding, including
nonoptimal drawings. No bound on the number of bends is imposed. -/
theorem le_27 (h : G.Partitions)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) (n : Nat) :
    (∃ s, G.Convex s ∧ G.cost s = n) ↔
      ∃ a w p, r.Accepted a w p ∧ w.length + r.graph.cost p.shape = n := by
  constructor
  · rintro ⟨s,hc,rfl⟩
    exact ⟨_,_,_,r.read_back h hc euler,(r.cost s).symm⟩
  · rintro ⟨a,w,p,ok,rfl⟩
    exact ⟨_,r.insert_valid h ok⟩

end ConvexOrthogonal.Plane.Removal
