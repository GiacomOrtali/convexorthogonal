import ConvexOrthogonal.GeneralBiconnected.RigidAssembled
import ConvexOrthogonal.GeneralBiconnected.RigidVertexPlan
import ConvexOrthogonal.GeneralBiconnected.RigidLensOrders

/-! §§5.3 and 5.6. Sufficient input lists for a single rigid kit.
Vertex slots include the hidden positions but no angular assignment.
The relation to the subtree is by wire identifiers, one specimen of
each lens and the external pertinent-rotation hypothesis. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle PartialShape MessageBounds
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {H : Plane E}
  {u v : PoleSpec (Dart E)} {q : State u v} {B : N → Type}
  {X : Rotations B D L} {ns : List N} {all : ∀ n, n ∈ ns}
  {K : Kit J L d q} {chosen : Finset J} {M : Scan J L d q}

namespace Kit
/-- Order data, a split of the vertex slots, the links of the frozen
children, one marked specimen for each lens, and an unpriced inventory.
The key, pair and pole list conditions do not quantify over record
assignments or descendant embeddings. -/
structure Supplied (K : Kit J L d q) (R : RStep D d J) (X : Rotations B D L)
    (ns : List N) (all : ∀ n, n ∈ ns) (chosen : Finset J) : Prop where
  keys : K.shape.bundle.keys = R.order.keys
  paths : K.shape.wiring.paths = R.order.paths
  vertices : K.shape.wiring.vertices = R.order.rotations
  inner : K.shape.wiring.inner = R.order.inner
  families : ∀ k, (K.shape.layout.child k).family =
    (X.regions ns all (K.data.frozen k).wire).items
  source : ∀ j, K.data.childOf R (X.regions ns all) j (K.shape.bundle.model j)
  model : ∀ r ∈ K.data.lenses, Lens.NonChain r.base ∧ ∃ l s, X.regions ns all r.wire r.base l s
  orders : ∀ r ∈ K.data.lenses, External.PertinentOrders r.base X ns all r.wire
  owner : ∀ j e, D.expansion (R.wire j).1.src (R.wire j).1.dst e → K.shape.bundle.owner e = j
  split : (K.shape.bundle.keys.flatMap (fun j => (K.shape.bundle.model j).key)).Perm
    K.shape.layout.keys
  quotes : K.data.Quotes
  roles : K.shape.wiring.Tagged q
  chains : K.ChainPorts R
  plan : let _ := K.eq; K.front.VertexPlan q
  frozen : ∀ j, (K.shape.bundle.model j).locked ↔ j ∈ R.atPole ∨ j ∈ chosen

theorem Supplied.assembly [DecidableEq E] [DecidableEq J] (h : K.Supplied R X ns all chosen)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L (X.regions ns all) (X.frames ns all) i) :
    K.Assembly R (X.regions ns all) chosen := by
  let _ := K.eq
  have plan : K.front.VertexPlan q := h.plan
  apply Kit.assemble _ h.chains plan h.frozen
  exact ⟨h.keys,h.paths,h.vertices,h.inner,h.families,h.source,h.model,
    fun r m => (h.orders _ m).includes (ih _ r.child),h.owner,h.split,
    h.quotes,plan.auxiliary,h.roles⟩

end Kit

namespace Scan
variable [DecidableEq E] [DecidableEq J]

def nonChainFlag (G : Plane E) : Bool :=
  !G.inner.isEmpty || G.vertices.any (fun l => 3 ≤ l.length)

omit [DecidableEq E] in
theorem nonChainFlag_iff (G : Plane E) : nonChainFlag G = true ↔ Lens.NonChain G := by
  simp [nonChainFlag,Lens.NonChain]

structure Supplied (M : Scan J L d q) (X : Rotations B D L) (ns : List N)
    (all : ∀ n, n ∈ ns) : Prop where
  exampleAt : ∀ b j, ∃ G l r, X.regions ns all ((M.order b).wire j) G l r ∧
    M.flag b j = nonChainFlag G
  kits : ∀ b, ∀ C ∈ choices (M.schemes.candidates b).toFinset,
    ∀ K, M.make b C = some K → K.Supplied (M.order b) X ns all C
  templates : ∀ b, Compatible (M.order b) L q →
    ∀ C ∈ choices (M.schemes.candidates b).toFinset, M.make b C ≠ none

theorem Supplied.assembled (h : M.Supplied X ns all) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L (X.regions ns all) (X.frames ns all) i) :
    M.Assembled (X.regions ns all) := by
  refine ⟨?_,fun b C hc K e => (h.kits b C hc K e).assembly ih,h.templates⟩
  intro b j G l r m
  obtain ⟨Y,a,c,g,eq⟩ := h.exampleAt b j
  rw [eq,nonChainFlag_iff]
  exact (ih _ ((M.order b).child j)).nonChain input g m

end Scan
end ConvexOrthogonal.SPQR.Mixed

