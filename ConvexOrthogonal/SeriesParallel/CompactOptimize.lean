import ConvexOrthogonal.SeriesParallel.CompactPass
import ConvexOrthogonal.SeriesParallel.CompactSeal
import ConvexOrthogonal.SeriesParallel.TraversalOptimize

/-!
§4.5 th:28. Return the ordered choices directly, with no intermediate
child planes. One exact cache suffices. The winner of the root scan
and the minimizing tuple in each selected state are recovered by a
second scan. The number of records below counts those selected gates
and their closing edge. Materializing all intermediate rotation and
face lists in the decoder is outside this count.
-/
namespace ConvexOrthogonal.SPQR.Instructions
open Recover Plane Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {H : Plane E} (I : Instructions D L) (ns : List N) (all : ∀ i, i ∈ ns)

inductive CompactResult (H : Plane E) where
  | impossible (h : ¬∃ G, Embeds H G ∧ ∃ s, G.Convex s)
  | optimal (n : Nat) (certificate : Compact.Certificate H n)
      (least : ∀ G, Embeds H G → ∀ s, G.Convex s → n ≤ G.cost s)

namespace CompactResult

def value : CompactResult H → Cost
  | .impossible _ => none
  | .optimal n _ _ => some n

def visits : CompactResult H → Nat
  | .impossible _ => 0
  | .optimal _ c _ => c.visits

def labels : CompactResult H → List E
  | .impossible _ => []
  | .optimal _ c _ => c.labels

variable [DecidableEq E]

def decode : CompactResult H → Outcome H
  | .impossible h => .impossible h
  | .optimal n c h => .optimal n c.decode h

theorem decoded (x : CompactResult H) : x.decode.value = x.value := by
  cases x <;> rfl

theorem optimum (x : CompactResult H) : x.value = familyCost (Embeds H) := by
  cases x with
  | impossible h =>
    symm
    rw [familyCost,value,minimum_none]
    exact fun ⟨_,G,p,s,hs,_⟩ => h ⟨G,p,s,hs⟩
  | optimal n c least =>
    symm
    rw [familyCost,value,minimum_some]
    exact ⟨⟨c.decode.graph,c.decode.embeds,c.decode.shape,c.decode.convex,c.decode.cost⟩,by
      rintro _ ⟨G,p,s,hs,rfl⟩
      exact least _ p _ hs⟩

theorem records (x : CompactResult H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    x.visits ≤ 2*H.edges.length ∧ x.visits ≤ 4*H.vertices.length ∧
    x.labels.Nodup ∧ (x.value ≠ none → x.labels.Perm H.edges) := by
  cases x with
  | impossible _ => simp [visits,labels,value]
  | optimal _ c _ => exact ⟨(c.visits_le deg).1,(c.visits_le deg).2,c.unique,fun _ => c.labels_perm⟩

end CompactResult

variable [DecidableEq (Direction D.tree)] [DecidableEq E]

def certificate (cache : ∀ i : Wire D, Entry L i) (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H ts) (ready : I.ExactCache ns all cache)
    {n : Nat} (h : (best ts fun t =>
      sparse edgeLookup (project false (Rows.read (cache t.wire)))) = some n) :
    Compact.Certificate H n :=
  let t := argmin ts (fun t => sparse edgeLookup (project false (Rows.read (cache t.wire)))) h
  Compact.close t.val.dart input (I.rooted ns all input lay t.val t.property.1)
    (Rows.read (cache t.val.wire)) (I.choices ns all cache ready t.val.wire) t.property.2

def compact (b : NodeIndex D.tree ns.length) (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts) :
    CompactResult H := by
  cases ts with
  | nil =>
    have bad : familyCost (Embeds H) = none := (dfs_cost input lay ext b false).symm
    rw [familyCost,minimum_none] at bad
    exact .impossible (by
      rintro ⟨G,hg,s,h⟩
      exact bad ⟨_,G,hg,s,h,rfl⟩)
  | cons t ts =>
    let ds := I.traversal.order (ns.length+1) t.wire.1
    let s := b.slots I.traversal I.bounded
    have sweeps := I.traversal.sweeps (ns.length+1) t.wire.1
    have ok : ds.Pairwise Ready := sweeps.1
    have nd : ds.Nodup := sweeps.2.1
    have full : ∀ i, i ∈ ds := I.traversal.full all t.leaf
    let data := I.fill s false ds
    let cache := read s data
    have ready : I.ExactCache ns all cache := fun i =>
      (I.get_fill s false ds i).trans (I.computed ns all false ok nd full i)
    let score (j : Trial D) := sparse edgeLookup (project false (Rows.read (cache j.wire)))
    have eq : I.solve false ds (t :: ts) = best (t :: ts) score :=
      (I.array_eq s false ds (t :: ts)).symm
    have comp := complete input lay ext
    cases h : best (t :: ts) score with
    | none => exact .impossible ((infeasible input comp ok nd full false).mp (eq.trans h))
    | some n =>
      exact .optimal n (I.certificate ns all cache _ input lay ready h)
        ((optimum input comp ok nd full false n).mp (eq.trans h)).2

theorem compact_correct (b : NodeIndex D.tree ns.length) (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    let out := I.compact ns all b ts input lay ext
    out.value = familyCost (Embeds H) ∧ out.decode.value = I.dfsSolve b false ts ∧
    I.dfsWork b false ts ≤ Meter.directFactor * H.vertices.length ∧
    out.visits ≤ 2*H.edges.length ∧ out.visits ≤ 4*H.vertices.length ∧
    out.labels.Nodup ∧ (out.value ≠ none → out.labels.Perm H.edges) := by
  let out := I.compact ns all b ts input lay ext
  exact ⟨out.optimum,out.decoded.trans (out.optimum.trans (dfs_cost input lay ext b false).symm),
    dfs_work input lay all nn deg b false,out.records deg⟩

end ConvexOrthogonal.SPQR.Instructions
