import ConvexOrthogonal.SeriesParallel.NodeGates
import ConvexOrthogonal.GeneralBiconnected.CutBudget

/-!
§4.5 le:all-tables, th:28. Two indexed tables of ordered port
specifications and selected child tuples. The construction below
binds each array before returning the corresponding lookup function.
Neither the search nor the computation of incidences is repeated by
subsequent accesses. The proof of the successful test is erased.
-/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction
variable {N E V X : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq N] [DecidableEq (Direction D.tree)] [DecidableEq E] [DecidableEq V]
    {ns : List N} {ds : List (Direction D.tree)}
    (j : Addresses V) (t : Traversal D.tree) (s : Slots D.tree)
    (c : Cuts D H) (all : ∀ i, i ∈ ns) (ok : ds.Pairwise Ready)
    (nd : ds.Nodup) (full : ∀ i, i ∈ ds)

private def extract (o : Option X) (p : X → Prop) (h : ∃ v, o = some v ∧ p v) :
    {v : X // p v} :=
  let hv : o.isSome := by obtain ⟨v,rfl,_⟩ := h; rfl
  ⟨o.get hv,by obtain ⟨v,rfl,u⟩ := h; exact u⟩

def cachePorts (j : Addresses V) (t : Traversal D.tree) (s : Slots D.tree)
    (c : Cuts D H) (all : ∀ i, i ∈ ns) (ok : ds.Pairwise Ready)
    (nd : ds.Nodup) (full : ∀ i, i ∈ ds) : {L : Ports D // L = c.ports} :=
  -- Keep the arrays outside the callbacks passed to the next pass.
  let xs := index j D H
  let data := s.execute (route D t j xs) (fun _ => []) ds
  let pack := s.get (fun _ => []) data
  let port := splitAt j c xs rfl pack (collect_eq j t s all ok nd full c)
  let a := WireCache.fill (D:=D) s (fun w => (port w.1 w.2,port w.1 (!w.2))) ds
  have ha : a = table j t s c all ok nd full := rfl
  let get (i : Wire D) := extract (WireCache.read s a i) (fun u => u = c.ports i)
    ⟨c.ports i,by rw [ha]; exact table_eq j t s c all ok nd full i,rfl⟩
  ⟨fun i => (get i).val,funext (fun i => (get i).property)⟩

def selectAt (t : Traversal D.tree) (basic : ∀ i, Basic D i) (i : Wire D) :=
  (Candidate.pick t i (basic i)).val

def cacheChoices (t : Traversal D.tree) (s : Slots D.tree)
    (basic : ∀ i, Basic D i) (ds : List (Direction D.tree)) (full : ∀ i, i ∈ ds)
    (a : WireCache.DataAt (Candidate D)) (ha : a = WireCache.fill s (selectAt t basic) ds) :
    (i : Wire D) → {g : Candidate D // Candidate.Pass t i g} :=
  fun i => extract (WireCache.read s a i) (Candidate.Pass t i)
    ⟨selectAt t basic i,by rw [ha]; exact WireCache.correct s (selectAt t basic) full i,(Candidate.pick t i (basic i)).property.2⟩

omit [DecidableEq N] [DecidableEq E] in
theorem cacheChoices_eq (basic : ∀ i, Basic D i)
    (a : WireCache.DataAt (Candidate D)) (ha : a = WireCache.fill s (selectAt t basic) ds)
    (i : Wire D) :
    (cacheChoices t s basic ds full a ha i).val = selectAt t basic i := by
  subst a
  have eq := WireCache.correct s (selectAt t basic) full i
  simp only [cacheChoices,extract,eq,Option.get_some]

def cacheGates {L : Ports D} (c : Cuts D H) (eq : L = c.ports) (t : Traversal D.tree)
    (s : Slots D.tree) (basic : ∀ i, Basic D i) (ds : List (Direction D.tree))
    (full : ∀ i, i ∈ ds) (a : WireCache.DataAt (Candidate D))
    (ha : a = WireCache.fill s (selectAt t basic) ds) : Instructions D L :=
  let get := cacheChoices t s basic ds full a ha
  fun i =>
    let g := get i
    (Candidate.decode c eq t i g.val g.property).val

omit [DecidableEq N] [DecidableEq E] in
theorem cacheGates_eq {L : Ports D} (eq : L = c.ports) (basic : ∀ i, Basic D i)
    (a : WireCache.DataAt (Candidate D)) (ha : a = WireCache.fill s (selectAt t basic) ds) :
    cacheGates c eq t s basic ds full a ha = build c eq t basic := by
  funext i
  let pick := Candidate.pick t i (basic i)
  have e : cacheChoices t s basic ds full a ha i = ⟨pick.val,pick.property.2⟩ :=
    Subtype.ext (cacheChoices_eq t s full basic a ha i)
  exact congrArg (fun g : {g : Candidate D // Candidate.Pass t i g} =>
    (Candidate.decode c eq t i g.val g.property).val) e

end ConvexOrthogonal.SPQR.Cuts
