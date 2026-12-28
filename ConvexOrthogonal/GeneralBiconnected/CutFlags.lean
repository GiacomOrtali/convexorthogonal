import ConvexOrthogonal.GeneralBiconnected.WireCache
import ConvexOrthogonal.GeneralBiconnected.CutCompute
import ConvexOrthogonal.GeneralBiconnected.RigidInputFlag

/-! §5.3. Replace the tests in each call to the builder with
an array lookup. The entire family of builders is extensionally
equal to the one using the original definition of expansion. -/
namespace ConvexOrthogonal.SPQR
open Direction Mixed Plane
variable {N E V J : Type} {D : Data N E V} {H : Plane E}
    {d : Direction D.tree} {u v : PoleSpec (Dart E)} {L : Ports D}
    {K : N → Type} {R : Rotations K D L}
    {ds : List (Direction D.tree)}

def LocalOrder.byFlags (p : LocalOrder J L d u v) (a : p.Kits)
    (test : Wire D → Bool) : p.Builder :=
  match p with
  | .basic _ => a
  | .rigid m => ⟨fun _ j => test (m.front.wire j),a⟩

def Rotations.useCache (R : Rotations K D L) (a : R.Kits) (s : Slots D.tree)
    (f : WireCache.DataAt Bool) : R.Builders :=
  fun i => (R i).byFlags (a i) (fun j => (WireCache.read s f j).getD false)

variable [DecidableEq E]

theorem Rotations.useCache_eq (R : Rotations K D L) (a : R.Kits) (s : Slots D.tree)
    (full : ∀ i, i ∈ ds) (marks : Direction D.tree → E → Bool) :
    R.useCache a s (WireCache.fill s (flagAt H L marks) ds) = R.builders a H marks := by
  have eq : (fun j => (WireCache.read s
      (WireCache.fill s (flagAt H L marks) ds) j).getD false) = flagAt H L marks := by
    funext j
    rw [WireCache.correct s _ full]
    rfl
  unfold useCache
  rw [eq]
  funext i
  suffices ∀ (p : LocalOrder (K i.1.src) L i.1 (L i).1 (L i).2) (z : p.Kits),
      p.byFlags z (flagAt H L marks) = p.assemble z H marks from this _ _
  intro p z
  cases p <;> rfl

namespace Cuts
variable [DecidableEq N] [DecidableEq V] (c : Cuts D H) (s : Slots D.tree)
    (j : Addresses N) (t : Addresses E)
    (ok : ds.Pairwise Ready) (full : ∀ i, i ∈ ds)

def flags (c : Cuts D H) (s : Slots D.tree) (j : Addresses N) (t : Addresses E)
    {ds : List (Direction D.tree)} (ok : ds.Pairwise Ready) (full : ∀ i, i ∈ ds) :=
  let marks := Nearest.lookup j t (Nearest.fill j t D ds H.edges)
  let ports := buildPorts marks (Nearest.correct j t c.input ok full) c
  WireCache.fill s (flagAt H ports marks) ds

theorem flags_eq :
    c.flags s j t ok full = WireCache.fill s
      (flagAt H c.ports (Nearest.lookup j t (Nearest.fill j t D ds H.edges))) ds := by
  unfold flags
  simp only [buildPorts_eq]

variable [DecidableEq (Direction D.tree)] {base : List (Direction D.tree)} {B : Skeletons D base}
    {X : Rotations B.Children D c.ports} {ts : List (Trial D)}
    {ns : List N} {all : ∀ n, n ∈ ns}

theorem supplied_cached (inc : ∀ i, (X i).Incidences H (B.graph i.1.src))
    (dart : ts.map Trial.dart = darts H.edges) (root : ∀ r ∈ ts, (r.root c.ports).At H)
    (a : X.Kits) (material : ∀ i, (X i).Materials (a i) H
      (Nearest.lookup j t (Nearest.fill j t D ds H.edges)) X ns all) :
    X.Supplied ns all (X.useCache a s (c.flags s j t ok full)) H ts := by
  rw [flags_eq,Rotations.useCache_eq X a s full]
  exact supplied_of_kits inc dart root _ (Nearest.correct j t c.input ok full) a material

end Cuts
end ConvexOrthogonal.SPQR
