import ConvexOrthogonal.SeriesParallel.ArrayPass
import ConvexOrthogonal.GeneralBiconnected.CutRoute

/-! §4.5. Compute the two ordered lists at each pole from the
linear collection of boundary messages. Outside darts are obtained
by taking the complement in a vertex list of degree at most four.
No assumption on the numbering of the two ends of the reverse wire. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    (j : Addresses V) (t : Traversal D.tree) (s : Slots D.tree)
    (c : Cuts D H) {ds : List (Direction D.tree)}
    {ns : List N} (all : ∀ i, i ∈ ns) (ok : ds.Pairwise Ready)
    (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    [DecidableEq E]
section
variable [DecidableEq N] [DecidableEq (Direction D.tree)]

def collect (D : Data N E V) (j : Addresses V) (t : Traversal D.tree)
    (s : Slots D.tree) (a : Buckets E) (ds : List (Direction D.tree)) :=
  let cache := s.execute (route D t j a) (fun _ => []) ds
  s.get (fun _ => []) cache

variable [DecidableEq V]
include all ok nd full in
theorem collect_eq (c : Cuts D H) :
    collect D j t s (index j D H) ds = c.boundaryList := by
  rw [collect,Slots.execute_eq]
  exact Direction.unique ns all _ (all_messages _ _ _ ok nd full) (route_eq j t c)

end
theorem inside_test (c : Cuts D H) (d : Direction D.tree) (b : Bool)
    (x : Dart E) (hx : endpoint D x = D.endAt d b) :
    decide (x ∈ c.boundaryList d) = true ↔ SideOf D d x.1 := by
  rw [decide_eq_true_eq,c.on_boundary]
  exact ⟨And.left,fun h => ⟨h,by cases b; exact .inl hx; exact .inr hx⟩⟩

variable [DecidableEq V]
theorem outside_test (c : Cuts D H) (d : Direction D.tree) (b : Bool) :
    (row j (index j D H) (D.endAt d b)).filter (fun x => decide (x ∉ c.boundaryList d)) =
      (c.spec d b).outside := by
  obtain ⟨a,e,_⟩ := c.turned d b
  have g : (c.spec d b).outside = (c.spec d.flip a).inside := by
    change subset H D d.dst d.src (D.endAt d b) = subset H D d.dst d.src (D.endAt d.flip a)
    rw [e]
  rw [g,← e]
  apply sliced
  intro x hx
  rw [decide_eq_true_eq,← decide_eq_true_eq (p:=x ∈ c.boundaryList d),
    inside_test c d b x (hx.trans e)]
  exact (D.partition (D.tree.symm d.edge) x.1).symm

def splitAt (j : Addresses V) (c : Cuts D H) (a : Buckets E) (ha : a = index j D H)
    (pack : Direction D.tree → List (Dart E)) (hp : pack = c.boundaryList)
    (d : Direction D.tree) (b : Bool) : PoleSpec (Dart E) :=
  let xs := row j a (D.endAt d b)
  let i := xs.filter (fun x => decide (x ∈ pack d))
  let o := xs.filter (fun x => decide (x ∉ pack d))
  have hi : i = (c.spec d b).inside := by
    subst a pack
    exact sliced j c d b _ (inside_test c d b)
  have ho : o = (c.spec d b).outside := by
    subst a pack
    exact outside_test j c d b
  ⟨i,o,hi.symm ▸ (c.spec d b).inside_ne,ho.symm ▸ (c.spec d b).outside_ne,by
    rw [hi,ho]; exact (c.spec d b).distinct⟩

variable [DecidableEq N] [DecidableEq (Direction D.tree)]
def localPorts (j : Addresses V) (t : Traversal D.tree) (s : Slots D.tree)
    (c : Cuts D H) {ns : List N} (all : ∀ i, i ∈ ns) {ds : List (Direction D.tree)}
    (ok : ds.Pairwise Ready) (nd : ds.Nodup) (full : ∀ i, i ∈ ds) : Ports D :=
  let a := index j D H
  let pack := collect D j t s a ds
  let port := splitAt j c a rfl pack (collect_eq j t s all ok nd full c)
  fun w => (port w.1 w.2,port w.1 (!w.2))

theorem localPorts_eq : localPorts j t s c all ok nd full = c.ports := by
  have one (d : Direction D.tree) (b : Bool) :
      splitAt j c (index j D H) rfl (collect D j t s (index j D H) ds)
        (collect_eq j t s all ok nd full c) d b = c.spec d b := by
    simp only [splitAt,collect_eq j t s all ok nd full c,
      sliced j c d b _ (inside_test c d b),outside_test j c d b]
  funext w
  exact congrArg₂ Prod.mk (one _ _) (one _ _)

end ConvexOrthogonal.SPQR.Cuts
