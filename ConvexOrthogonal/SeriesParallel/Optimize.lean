import ConvexOrthogonal.SeriesParallel.ArraySolver
import ConvexOrthogonal.SeriesParallel.RecoverPass
import ConvexOrthogonal.SeriesParallel.RecoverSeal

/-! §4.5 th:28. A proof-carrying algorithm on a normalized SP
decomposition. The successful branch returns the actual rotation
lists, faces, sector function and bend words of an optimum. -/
namespace ConvexOrthogonal.SPQR.Instructions
open Recover Plane Plane.Removal Table Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}
  {H : Plane E} (I : Instructions D L) (ns : List N) (all : ∀ i, i ∈ ns)

inductive Outcome (H : Plane E) where
  | impossible (h : ¬∃ G, Embeds H G ∧ ∃ s, G.Convex s)
  | optimal (n : Nat) (solution : Solution H n)
      (least : ∀ G, Embeds H G → ∀ s, G.Convex s → n ≤ G.cost s)

def Outcome.value {H : Plane E} : Outcome H → Cost
  | .impossible _ => none
  | .optimal n _ _ => some n

theorem rooted {ts : List (Trial D)} (input : Input H)
    (lay : I.Layout H ts) (t : Trial D) (mem : t ∈ ts) :
    Rooted H t.dart (L t.wire).1 (L t.wire).2 (I.expand ns all t.wire).region :=
  ⟨_,rfl,I.real_edge_perm ns all input t,
    I.interior ns all (fun i => (lay.poles i).2) t.wire,(lay.root t mem).1,(lay.root t mem).2⟩

variable [DecidableEq (Direction D.tree)] [DecidableEq E]

def reconstruct (cache : ∀ i : Wire D, Entry L i) (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H ts) (ready : I.ExactCache ns all cache)
    {n : Nat} (h : (best ts fun t =>
      sparse edgeLookup (project false (Rows.read (cache t.wire)))) = some n) :
    Solution H n :=
  let t := argmin ts (fun t => sparse edgeLookup (project false (Rows.read (cache t.wire)))) h
  closeEdge t.val.dart input (I.rooted ns all input lay t.val t.property.1)
    (Rows.read (cache t.val.wire)) (I.recover ns all cache ready t.val.wire) t.property.2

/-- Only one array is filled. A negative answer is certified for
all embeddings. Optimality uses the external order theorem only for
comparison against arbitrary embeddings. -/
def optimize (slots : Slots D.tree) (order : List (Direction D.tree)) (ts : List (Trial D))
    (input : Input H) (lay : I.Layout H ts) (ext : I.Orders ns all H ts)
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order) :
    Outcome H := by
  let data := I.fill slots false order
  let cache := read slots data
  have ready : I.ExactCache ns all cache := fun i =>
    (I.get_fill slots false order i).trans (I.computed ns all false ok nd full i)
  let score (t : Trial D) := sparse edgeLookup (project false (Rows.read (cache t.wire)))
  have eq : I.solve false order ts = best ts score := (I.array_eq slots false order ts).symm
  have comp := complete input lay ext
  cases h : best ts score with
  | none => exact .impossible ((infeasible input comp ok nd full false).mp (eq.trans h))
  | some n =>
    exact .optimal n (I.reconstruct ns all cache ts input lay ready h)
      ((optimum input comp ok nd full false n).mp (eq.trans h)).2

theorem th_28 (input : Input H) {ts : List (Trial D)} (lay : I.Layout H ts)
    (ext : I.Orders ns all H ts) {order : List (Direction D.tree)}
    (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (slots : Slots D.tree) :
    (I.optimize ns all slots order ts input lay ext ok nd full).value =
      familyCost (Embeds H) := by
  generalize I.optimize ns all slots order ts input lay ext ok nd full = out
  cases out with
  | impossible h =>
    symm
    rw [familyCost,Outcome.value,minimum_none]
    exact fun ⟨_,G,p,s,hs,_⟩ => h ⟨G,p,s,hs⟩
  | optimal n x least =>
    symm
    rw [familyCost,Outcome.value,minimum_some]
    exact ⟨⟨x.graph,x.embeds,x.shape,x.convex,x.cost⟩,by
      rintro _ ⟨G,p,s,hs,rfl⟩
      exact least _ p _ hs⟩

end ConvexOrthogonal.SPQR.Instructions
