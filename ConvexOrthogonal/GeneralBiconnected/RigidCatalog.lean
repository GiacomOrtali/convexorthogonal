import ConvexOrthogonal.GeneralBiconnected.RigidTransfer

/-! §§5.3 and 5.6. Coverage for an explicit family of skeleton orders.
The forward test checks the four skeleton lists and the identity of
the source of every child. In particular no equality of cyclic row
representatives is assumed for lenses. The inverse test is stated
on the bare incidence lists of one expanded rotation. The exterior
side of each child and all eligible keys are fixed by those lists. -/
namespace ConvexOrthogonal.SPQR
open Oracle PartialShape
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {q : State u v}
  {R : RStep D d J} {X : RStep.Parts J E} {S : RFamily D d J}

namespace RStep

def exposure (R : RStep D d J) (X : Parts J E) : Exposure J E :=
  ⟨R.order.paths,(R.patch X).route⟩

def atPole (R : RStep D d J) :=
  (R.order.first ++ R.order.second).map Prod.fst

private def nonChain (G : Plane E) : Bool :=
  !G.inner.isEmpty || G.vertices.any (fun l => 3 ≤ l.length)

private theorem nonChain_eq (G : Plane E) : nonChain G = true ↔ Lens.NonChain G := by
  simp [nonChain,Lens.NonChain]

variable [DecidableEq J]

def eligible (R : RStep D d J) (X : Parts J E) (t : PairType) : Finset J :=
  ((((R.exposure X).outside t).map Prod.fst).filter
    (fun j => nonChain (X.item j).1 && decide (j ∉ R.atPole))).toFinset

theorem eligible_iff (R : RStep D d J) (X : Parts J E) (t : PairType) (j : J) :
    j ∈ R.eligible X t ↔ (∃ b, (j,b) ∈ (R.exposure X).outside t) ∧
      Lens.NonChain (X.item j).1 ∧ j ∉ R.atPole := by
  simp only [eligible,List.mem_toFinset,List.mem_filter,Bool.and_eq_true,nonChain_eq,
    decide_eq_true_eq,List.mem_map]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨⟨k,b⟩,h,e⟩
    change k = j at e
    subst k
    exact ⟨b,h⟩
  · rintro ⟨b,h⟩
    exact ⟨(j,b),h,rfl⟩

end RStep

namespace Mixed
variable {a : Placement L d q} {M : Catalog L d q}

namespace Placement

def Source (a : Placement L d q) (R : RStep D d J) (F : Wire D → Region E)
    (j : J) (m : Component a.cells a.keys E) : Prop :=
  match m with
  | .frozen k => (a.frozen k).wire = R.wire j
  | .chain x => ∃ H, SameCut x.path.graph H ∧ F (R.wire j) H x.path.left x.path.right
  | .lens x => ∃ r ∈ a.lenses, r.wire = R.wire j ∧ r.base = x.graph ∧
      (L r.wire).1 = x.u ∧ (L r.wire).2 = x.v

theorem Source.represents {j : J} {m : Component a.cells a.keys E}
    (source : a.Source R F j m) (link : a.Linked F) (ns : List Nat) :
    m.Represents (a.withPrices ns) (F (R.wire j)) := by
  cases m with
  | frozen k =>
    rw [Component.Represents,← source]
    exact link.1 k
  | chain x => exact source
  | lens x =>
    obtain ⟨r,hr,e,h,hu,hv⟩ := source
    rw [Component.Represents,← e,← h,← hu,← hv]
    exact (link.2 r hr).1.1

variable [DecidableEq J]

def Wired (a : Placement L d q) (S : RFamily D d J) (F : Wire D → Region E) : Prop :=
  ∀ ns, a.prices = some ns → ∃ R ∈ S.orders,
    ∃ (B : Bundle J a.cells a.keys E) (W : Wiring B (a.withPrices ns)) (pin : a.cells → Option Int),
      B.Indexed (a.withPrices ns) q ∧ W.Matched q pin ∧
      B.keys = R.order.keys ∧ W.paths = R.order.paths ∧
      W.vertices = R.order.rotations ∧ W.inner = R.order.inner ∧
      ∀ j, a.Source R F j (B.model j)

theorem Wired.glue [DecidableEq E] (wired : a.Wired S F) (link : a.Linked F)
    (ns : List Nat) (price : a.prices = some ns) :
    (a.withPrices ns).Glues q (S.region F) := by
  obtain ⟨R,hr,B,W,_,idx,marks,keys,paths,vertices,inner,source⟩ := wired ns price
  have matched : R.Matches W F := ⟨keys,paths,vertices,inner,
    fun j => (source j).represents link ns⟩
  intro r z s records hl hh
  obtain ⟨i,mem,ports,eq,cost⟩ := matched.glues idx marks _ _ _ records hl hh
  exact ⟨i,⟨R,hr,mem⟩,ports,eq,cost⟩

end Placement

variable [DecidableEq J] [DecidableEq E]

structure Catalog.Rotations (M : Catalog L d q) (S : RFamily D d J)
    (F : Wire D → Region E) : Prop where
  link : ∀ j ∈ M.choices, (M.atIndex j).Linked F
  expand : ∀ j ∈ M.choices, (M.atIndex j).Wired S F
  list : ∀ R ∈ S.orders, ∀ X, R.Belongs X F →
    PoleOrder (R.expand X).graph (R.right X).start q.portU.block →
    PoleOrder (R.expand X).graph (R.left X).start q.portV.block →
    ∀ chosen ∈ MessageBounds.choices (R.eligible X q.kind),
      ∃ T : Template J E, T.Listed M (R.expand X).graph (R.left X) (R.right X)
        (R.exposure X) (R.eligible X q.kind) chosen

theorem Catalog.Rotations.fits {x y : V} (h : M.Rotations S F)
    (data : SideData D d u v (S.region F))
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) : M.Fits F (S.region F) := by
  refine ⟨h.link,fun j hj => (h.expand j hj).glue (h.link j hj),?_⟩
  rintro ⟨G,p⟩ hi ports small
  change S.region F G p.left p.right at hi
  have fu : Angles.Fresh ⟨G,p⟩ u := fresh data hu hi
  have fv : Angles.Fresh ⟨G,p⟩ v := fresh data hv hi
  obtain ⟨R,hr,X,mem,rfl,l,r⟩ := hi
  have exposure : (R.exposure X).Shows ⟨(R.expand X).graph,p⟩ :=
    ⟨congrArg Side.darts l.symm,congrArg Side.darts r.symm⟩
  let eligible := R.eligible X q.kind
  have tested := (R.exposure X).tested exposure small eligible
  obtain ⟨T,listed⟩ := h.list R hr X mem (by rw [← r]; exact ports.2.1.spec.1)
    (by rw [← l]; exact ports.2.2.spec.1) _ tested
  rw [← l,← r] at listed
  obtain ⟨j,hj,ready⟩ := listed.reads ports fu fv (different hu hv ne)
  exact ⟨j,hj,ready.cut ports small fu fv (fun _ hm => hm)⟩

end Mixed
end ConvexOrthogonal.SPQR
