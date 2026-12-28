import ConvexOrthogonal.SeriesParallel.ArrayPass
import ConvexOrthogonal.SeriesParallel.TreeBound
import ConvexOrthogonal.SeriesParallel.SPRotations

/-! §4.5 th:28. A single shared array of messages for the entire
outside-edge search. The linear bounds count array writes and root
trials. The caller supplies the slot numbers of the directed edges. -/
namespace ConvexOrthogonal.SPQR.Instructions
open Direction Plane Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  [DecidableEq (Direction D.tree)] [DecidableEq E]

def fill (I : Instructions D L) (s : Slots D.tree) (three : Bool)
    (order : List (Direction D.tree)) : Array (Option (Message L)) :=
  s.execute (I.rule three) (fun d => ⟨d,[],[]⟩) order

def read (s : Slots D.tree) (cache : Array (Option (Message L))) (i : Wire D) : Entry L i :=
  fetch (s.get (fun d => ⟨d,[],[]⟩) cache i.1) i

def arraySolve (I : Instructions D L) (s : Slots D.tree) (three : Bool)
    (order : List (Direction D.tree)) (ts : List (Trial D)) : Cost :=
  let cache := I.fill s three order
  best ts fun t => sparse edgeLookup (project three (Rows.read (read s cache t.wire)))

variable (I : Instructions D L) (s : Slots D.tree) (three : Bool)
  (order : List (Direction D.tree)) (ts : List (Trial D))

theorem get_fill (i : Wire D) :
    read s (I.fill s three order) i = I.result three order i := by
  rw [fill,read,Slots.execute_eq]
  rfl

theorem array_eq : I.arraySolve s three order ts = I.solve three order ts := by
  simp only [arraySolve,get_fill]
  rfl

theorem array_size : (I.fill s three order).size = s.size :=
  Slots.allocated _ _ _ _

variable {I ts order} {ns : List N} {all : ∀ n, n ∈ ns} {H : Plane E}

theorem entry_bound (ns : List N) (all : ∀ n, n ∈ ns)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) (i : Wire D) :
    (read s (I.fill s three order) i).length ≤ StateCode.bound := by
  rw [get_fill,I.computed ns all three ok nd full]
  exact Plan.size _ _

theorem array_cost (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    I.arraySolve s three order ts = familyCost (Embeds H) := by
  rw [array_eq,th_28_cost input lay ext ok nd full]

theorem linear_passes (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (root : N)
    (ds : List (Direction D.tree)) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) (ht : ts ≠ []) :
    ∃ (slots : Slots D.tree) (up down : List (Direction D.tree)),
      (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧ (∀ i ∈ down, i.contains root) ∧
      slots.size = (up ++ down).length ∧ slots.size + 6 ≤ 8*H.vertices.length ∧
      ts.length ≤ 4*H.vertices.length ∧
      ∀ mode, I.arraySolve slots mode (up ++ down) ts = familyCost (Embeds H) := by
  obtain ⟨t,_⟩ := List.exists_mem_of_ne_nil _ ht
  obtain ⟨slots,size⟩ := Slots.exists_numbering ds full
  obtain ⟨up,down,perm,a,b,hp⟩ := Direction.two_passes root ns all ds
  have lab := congrArg List.length lay.darts
  rw [List.length_map,darts_length] at lab
  have := input.part.max_edges deg
  refine ⟨slots,up,down,perm,a,b,size.trans perm.length_eq.symm,
    by rw [size]; exact I.linear_writes ns all t input deg nn ds nd,by omega,?_⟩
  exact fun mode => array_cost slots mode input lay ext hp (perm.symm.nodup nd)
    (fun i => perm.mem_iff.mpr (full i))

end ConvexOrthogonal.SPQR.Instructions
