import ConvexOrthogonal.SeriesParallel.CompactFits
import ConvexOrthogonal.SeriesParallel.CompactSeal

/-!
§4.5 le:27, th:28. Close the outstanding vertex blocks. On each
inserted dart the record starts with the new edge and lists the two
split sectors before all internal sectors of the old pole.
-/
namespace ConvexOrthogonal.Recover.Compact.Tape
open Plane Plane.Removal PortRecord
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)}
    {s : State u v} {d : Dart E} {a : Plane.Removal.Split}
    {w : Word} {p : PartialShape G} {l : Tape E}

def finalize (l : Tape E) (d : Dart E) (s : State u v) (a : Plane.Removal.Split) (w : Word) :
    Tape E :=
  ⟨(d.1,w) :: l.words,
    (d.twin :: s.portU.block, ticks a.ui :: ticks a.uo :: s.portU.insideSectors) ::
    (d :: s.portV.block, ticks a.vo :: ticks a.vi :: s.portV.insideSectors) :: l.rows⟩

structure Represents (l : Tape E) (d : Dart E) (G : Plane E) (z : Shape E) : Prop where
  words : l.words = chunks G.edges z
  vertices : l.rows.map Prod.fst = G.vertices
  start : G.outer.head? = some d
  angles : ∀ r ∈ l.rows, r.2 = r.1.map (fun x => ticks (z.sector x))

variable [DecidableEq E]

private theorem kept {r : Removal H d} {q : PartialShape r.graph}
    (part : H.Partitions) (hp : r.Compatible a q)
    {xs : List (Dart E)} (h : xs ⊆ r.ur ++ r.vr ++ r.vertices.flatten) :
    angles q.angle xs = xs.map (fun x => ticks ((r.insert a w q).sector x)) := by
  refine List.map_congr_left fun x hx => ?_
  have mem := h hx
  have ne := (r.vertex_distinct part).2 _ mem
  have old : x ∈ r.graph.vertices.flatten := by
    simp only [List.mem_append] at mem
    rcases mem with (m|m)|m <;> simp [graph,m]
  have e := r.insert_angles (w:=w) part hp old
  rw [r.unchanged _ ne] at e
  exact congrArg Int.toNat e.symm

theorem completed (h : Fits l p s) (st : p.HasState s) (b : Parallel.Child p s.portU s.portV)
    (rest : b.others = l.rows.map Prod.fst) (part : (b.branch.insertEdge d).Partitions)
    (hp : (b.branch.undo d).Compatible a ((b.branch.same d).copy p)) :
    Represents (finalize l d s a w) d (b.branch.insertEdge d)
      ((b.branch.undo d).insert a w ((b.branch.same d).copy p)) := by
  let r := b.branch.undo d
  let q := (b.branch.same d).copy p
  let z := r.insert a w q
  have ueq : p.right.start :: r.ur = s.portU.block := b.dartsU
  have veq : p.left.start :: r.vr = s.portV.block := b.dartsV
  have iu : s.portU.insideSectors = r.ur.map (fun x => ticks (z.sector x)) := by
    have e := st.2.2.2.1.spec.2.1
    rw [← ueq] at e
    exact e.trans (kept (w:=w) part hp
      (fun {_} m => List.mem_append_left _ (List.mem_append_left _ m)))
  have iv : s.portV.insideSectors = r.vr.map (fun x => ticks (z.sector x)) := by
    have e := st.2.2.2.2.spec.2.1
    rw [← veq] at e
    exact e.trans (kept (w:=w) part hp
      (fun {_} m => List.mem_append_left _ (List.mem_append_right _ m)))
  constructor
  · change (d.1,w) :: l.words = (d.1,z.bends d.1) :: chunks G.edges z
    have hd : z.bends d.1 = w := by simp [z,Plane.Removal.insert]
    rw [hd,h.words]
    apply congrArg (List.cons _)
    refine List.map_congr_left fun e he => congrArg (e,·) ?_
    exact (r.extend_bends_other q.shape w a.ui a.vi a.uo a.vo e (r.edge_ne part he)).symm
  · change (d.twin :: s.portU.block) :: (d :: s.portV.block) :: l.rows.map Prod.fst =
      (d.twin :: p.right.start :: r.ur) :: (d :: p.left.start :: r.vr) :: b.others
    rw [rest,ueq,veq]
  · rfl
  · intro row m
    simp only [finalize,List.mem_cons] at m
    rcases m with rfl|rfl|m
    · change ticks a.ui :: ticks a.uo :: s.portU.insideSectors =
        (d.twin :: s.portU.block).map (fun x => ticks (z.sector x))
      have hu : z.sector d.twin = a.ui := by simp [z,Plane.Removal.insert]
      have hv : z.sector p.right.start = a.uo :=
        r.extend_uo q.shape w a.ui a.vi a.uo a.vo part
      rw [← ueq,List.map_cons,List.map_cons,hu,hv,iu]
    · change ticks a.vo :: ticks a.vi :: s.portV.insideSectors =
        (d :: s.portV.block).map (fun x => ticks (z.sector x))
      have hu : z.sector d = a.vo := by simp [z,Plane.Removal.insert]
      have hv : z.sector p.left.start = a.vi :=
        r.extend_vi q.shape w a.ui a.vi a.uo a.vo part
      rw [← veq,List.map_cons,List.map_cons,hu,hv,iv]
    · have hrow : row.1 ∈ r.vertices := by
        change row.1 ∈ b.others
        rw [rest]
        exact List.mem_map.mpr ⟨row,m,rfl⟩
      exact (h.turns _ m).trans (kept (w:=w) part hp
        (fun {_} hx => List.mem_append_right _ (List.mem_flatten.mpr ⟨_,hrow,hx⟩)))

end ConvexOrthogonal.Recover.Compact.Tape
