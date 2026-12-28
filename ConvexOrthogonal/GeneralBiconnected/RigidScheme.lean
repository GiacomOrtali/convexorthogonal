import ConvexOrthogonal.GeneralBiconnected.RigidRotation
import ConvexOrthogonal.GeneralBiconnected.MixedSurface

/-! §§2 and 5.6. A rigid rotation system with the reference edge
removed. Lists at U and V are cut immediately after the reference
edge. The skeleton is independent of the children substituted for
its other edges. An orientation of each tree edge picks the view
of the incoming region and its ordered pair of ports. -/
namespace ConvexOrthogonal.SPQR
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {A : Wire D → Frame E → Prop} {H : Plane E}
  {u v : PoleSpec (Dart E)}

structure ROrder (J : Type) where
  keys : List J
  paths : Seam.Routes J
  U : List (J × Bank)
  V : List (J × Bank)
  vertices : List (List (J × Bank))
  inner : List (List (J × Bank))
  nodup : keys.Nodup
  all : ∀ j, j ∈ keys

namespace ROrder
variable (R : ROrder J)

def first := R.paths.r :: R.U
def second := R.paths.l :: R.V
def rotations := R.first :: R.second :: R.vertices
def faces := R.paths.outer :: R.inner

def contact (i j : J) : Prop :=
  ∃ l ∈ R.rotations, ∃ a b, (i,a) ∈ l ∧ (j,b) ∈ l

structure Planar : Prop where
  vertices : R.rotations.flatten.Perm (Seam.incidences R.keys)
  walks : R.faces.flatten.Perm (Seam.incidences R.keys)
  euler : R.rotations.length + R.inner.length = R.keys.length + 1
  order : Seam.Ordered R.rotations R.faces
  simple : Seam.Simple R.rotations R.faces
  connected : ∀ i j, Relation.EqvGen R.contact i j
  lengths : ∀ xs ∈ R.inner, 2 ≤ xs.length

end ROrder

structure RStep (D : Data N E V) (d : Direction D.tree) (J : Type) where
  rigid : D.kind d.src = .R
  order : ROrder J
  planar : order.Planar
  wire : J → Wire D
  child : ∀ j, d.Child (wire j).1
  distinct : ∀ i j, (wire i).1 = (wire j).1 → i = j
  all : ∀ c, d.Child c → ∃ j, (wire j).1 = c

namespace RStep

structure Parts (J E : Type) where
  item : J → (Σ G : Plane E, Parallel.Branch G)
  owner : E → J
  home : ∀ j, ∀ e ∈ (item j).1.edges, owner e = j

variable (R : RStep D d J) (X : Parts J E)

def patch : Patch J E := ⟨R.order.keys,X.item,X.owner,X.home⟩

def expand : (R.patch X).Skeleton where
  paths := R.order.paths
  vertices := R.order.rotations
  inner := R.order.inner
  nodup := R.order.nodup
  atVertices := R.planar.vertices
  onWalks := R.planar.walks
  euler := R.planar.euler

def Belongs (F : Wire D → Region E) := ∀ j,
  F (R.wire j) (X.item j).1 (X.item j).2.left (X.item j).2.right

def left := (R.patch X).left R.order.paths
def right := (R.patch X).right R.order.paths

def region (F : Wire D → Region E) : Region E := fun G l r =>
  ∃ X : Parts J E, R.Belongs X F ∧ G = (R.expand X).graph ∧ l = R.left X ∧ r = R.right X

def block (f : J → Frame E) (x : J × Bank) :=
  match x.2 with
  | .right => (f x.1).U
  | .left => (f x.1).V

def combine (f : J → Frame E) : Frame E where
  U := R.order.first.flatMap (block f)
  V := R.order.second.flatMap (block f)
  rest := R.order.vertices.map (List.flatMap (block f)) ++ R.order.keys.flatMap (fun j => (f j).rest)

def frames (A : Wire D → Frame E → Prop) (f : Frame E) :=
  ∃ w, (∀ j, A (R.wire j) (w j)) ∧ f = R.combine w

def spec (L : Ports D) (x : J × Bank) :=
  match x.2 with
  | .right => (L (R.wire x.1)).1
  | .left => (L (R.wire x.1)).2

def darts (L : Ports D) (xs : List (J × Bank)) :=
  xs.flatMap fun x => (R.spec L x).inside

/-- Incidence tests on the input vertex sets, independent of the
choice of embedding or of any actual port record of a child. -/
structure Wired (H : Plane E) (L : Ports D) (u v : PoleSpec (Dart E)) : Prop where
  separate : Region.Separate u v
  first : (R.darts L R.order.first).Perm u.inside
  second : (R.darts L R.order.second).Perm v.inside
  inside : ∀ xs ∈ R.order.vertices, ∃ ys ∈ H.vertices, (R.darts L xs).Perm ys

end RStep
end ConvexOrthogonal.SPQR
