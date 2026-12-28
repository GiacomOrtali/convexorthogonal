import ConvexOrthogonal.SeriesParallel.ArrayLinear
import ConvexOrthogonal.SeriesParallel.ArrayEvents
import ConvexOrthogonal.SeriesParallel.WordCost

/-!
§4.5 le:all-tables, co:closure and th:28. A named linear bound
for an already indexed input and a valid order of the two sweeps.
The estimate uses the actual scans and includes a uniform charge
for every enumeration call. The index supply is explicit so there
is no assumption of constant-time linear search.

Charges are in the finite-scan model of ArrayMeter. They do not
count machine instructions or memory-management overhead. The
counters themselves are not computed by the original algorithm.
-/
namespace ConvexOrthogonal.SPQR
open Direction Plane Plane.Removal Table
variable {N E V : Type} {D : Data N E V} {L : Ports D}
    [DecidableEq (Direction D.tree)] [DecidableEq E]

def Meter.coefficient := (Meter.events.length + Meter.generateLimit) * Meter.linearFactor

namespace Instructions
variable {I : Instructions D L} {ts : List (Trial D)}
    {ns : List N} {all : ∀ n, n ∈ ns} {H : Plane E}

theorem indexed_work (input : Input H) (lay : I.Layout H ts)
    (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (ht : ts ≠ []) (order : List (Direction D.tree)) (nd : order.Nodup)
    (s : Slots D.tree) (size : s.size ≤ 8*H.vertices.length) (mode : Bool)
    (enumerated : ∀ i, i ∈ ns) :
    let run := Meter.solve I s mode order ts
    run.out = I.arraySolve s mode order ts ∧
    run.charge ≤ Meter.coefficient * H.vertices.length ∧
    (∀ i, (L i).1.inside.length + (L i).1.outside.length ≤ 4 ∧
      (L i).2.inside.length + (L i).2.outside.length ≤ 4) ∧
    (∀ i, (read s (I.fill s mode order) i).length ≤ StateCode.bound) := by
  obtain ⟨t,_⟩ := List.exists_mem_of_ne_nil _ ht
  have writes := I.linear_writes ns enumerated t input deg nn order nd
  have lab := congrArg List.length lay.darts
  rw [List.length_map,darts_length] at lab
  have := input.part.max_edges deg
  have cost := Meter.linear (s:=s) (ds:=order) (ts:=ts) I mode size (by omega) (by omega)
  refine ⟨Meter.solve_out ..,?_,fun i => ⟨Meter.input_degree (lay.poles i).1 deg,
    Meter.input_degree (lay.poles i).2 deg⟩,?_⟩
  · rw [Meter.coefficient,Nat.mul_assoc]
    exact cost.charge
  · intro i
    have valid := (Meter.fill_bound I s mode order).1
    rw [Meter.fill_out] at valid
    exact (valid.2 _).fetch i

theorem indexed_two_passes (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (root : N)
    (ds : List (Direction D.tree)) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) (ht : ts ≠ [])
    (s : Slots D.tree) (size : s.size = ds.length) :
    ∃ up down, (up ++ down).Perm ds ∧ (∀ i ∈ up, ¬i.contains root) ∧
      (∀ i ∈ down, i.contains root) ∧ (up ++ down).Pairwise Ready ∧
      ∀ mode,
        let run := Meter.solve I s mode (up ++ down) ts
        run.out = I.arraySolve s mode (up ++ down) ts ∧
        run.out = familyCost (Embeds H) ∧ run.charge ≤ Meter.coefficient * H.vertices.length ∧
        (∀ n, run.out = some n → n ≤ 7 * H.edges.length ∧ n ≤ 14 * H.vertices.length) ∧
        (∀ i, (read s (I.fill s mode (up ++ down)) i).length ≤ StateCode.bound) ∧
        (∀ i q n, (q,some n) ∈ read s (I.fill s mode (up ++ down)) i →
          n ≤ 14 * H.vertices.length) := by
  obtain ⟨t,_⟩ := List.exists_mem_of_ne_nil _ ht
  have writes := I.linear_writes ns all t input deg nn ds nd
  obtain ⟨u,v,p,a,b,hp⟩ := Direction.two_passes root ns all ds
  have distinct := p.symm.nodup nd
  have every := fun i => p.mem_iff.mpr (full i)
  refine ⟨u,v,p,a,b,hp,?_⟩
  intro mode
  obtain ⟨eq,cost,_,short⟩ := indexed_work input lay nn deg ht _ distinct s (by omega) mode all
  exact ⟨eq,eq.trans (array_cost s mode input lay ext hp distinct every),cost,
    fun _ e => I.array_price ns all input deg hp distinct every s mode ts _ (eq.symm.trans e),
    short,I.row_price ns all input deg hp distinct every s mode⟩

end Instructions
end ConvexOrthogonal.SPQR
