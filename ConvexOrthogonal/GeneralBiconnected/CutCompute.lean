import ConvexOrthogonal.GeneralBiconnected.CutMatrix

/-! §§2, 5.3. Replace the classical predicates of Cuts.ports by
computed cut membership. Real darts are always filtered in the same
order, so the resulting dependent types use the very same lists. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq V] (mask : Direction D.tree → E → Bool)

def chosen (D : Data N E V) (H : Plane E) (mask : Direction D.tree → E → Bool)
    (d : Direction D.tree) (v : V) :=
  (darts H.edges).filter (fun x => mask d x.1 && decide (endpoint D x = v))

variable (c : Cuts D H) (exactMask : ∀ d e, mask d e = true ↔ D.expansion d.src d.dst e)
include exactMask in
theorem chosen_eq (H : Plane E) (d : Direction D.tree) (v : V) :
    chosen D H mask d v = subset H D d.src d.dst v := by
  classical
  unfold chosen subset
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,exactMask,decide_eq_true_eq,decide_eq_true_eq]
  rfl

def compute (mask : Direction D.tree → E → Bool)
    (exactMask : ∀ d e, mask d e = true ↔ D.expansion d.src d.dst e)
    (c : Cuts D H) (d : Direction D.tree) (b : Bool) : PoleSpec (Dart E) where
  inside := chosen D H mask d (D.endAt d b)
  outside := chosen D H mask d.flip (D.endAt d b)
  inside_ne := by rw [chosen_eq mask exactMask]; exact (c.spec d b).inside_ne
  outside_ne := by rw [chosen_eq mask exactMask]; exact (c.spec d b).outside_ne
  distinct := by
    rw [chosen_eq mask exactMask,chosen_eq mask exactMask]
    exact (c.spec d b).distinct

theorem compute_eq (d : Direction D.tree) (b : Bool) :
    compute mask exactMask c d b = c.spec d b := by
  simp only [compute,spec,chosen_eq mask exactMask]
  rfl

def buildPorts (mask : Direction D.tree → E → Bool)
    (exactMask : ∀ d e, mask d e = true ↔ D.expansion d.src d.dst e) (c : Cuts D H) : Ports D :=
  fun i => (compute mask exactMask c i.1 i.2,compute mask exactMask c i.1 (!i.2))

theorem buildPorts_eq : buildPorts mask exactMask c = c.ports := by
  funext i
  rw [buildPorts,compute_eq,compute_eq]
  rfl

variable [DecidableEq N] (s : Addresses N) (t : Addresses E)
    {ds : List (Direction D.tree)} (ok : ds.Pairwise Ready) (full : ∀ i, i ∈ ds)

def portsFromMatrix (c : Cuts D H) (s : Addresses N) (t : Addresses E)
    {ds : List (Direction D.tree)} (ok : ds.Pairwise Ready) (full : ∀ i, i ∈ ds) : Ports D :=
  let m := Nearest.fill s t D ds H.edges
  buildPorts (Nearest.lookup s t m) (Nearest.correct s t c.input ok full) c

theorem portsFromMatrix_eq : c.portsFromMatrix s t ok full = c.ports :=
  buildPorts_eq _ c _

end ConvexOrthogonal.SPQR.Cuts
