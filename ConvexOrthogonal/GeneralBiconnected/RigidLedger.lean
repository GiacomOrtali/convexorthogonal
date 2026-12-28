import ConvexOrthogonal.GeneralBiconnected.RigidInventory

/-! §5.3. Recover the inventory of a loaded arrangement from the
unpriced lists. Each component is associated with its tree wire.
The stored edge owner is checked against expansion membership.
For lenses a single realization of the child suffices in one
direction; the other is a coverage condition on marked rotations. -/
namespace ConvexOrthogonal.SPQR.Mixed.Template.Prepared
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {R : RStep D d J} {H : Plane E}
  {A : Wire D → Frame E → Prop} {u v : PoleSpec (Dart E)} {q : State u v}
  {T : Template J E} {h : T.Prepared L d q}

structure Sources (h : T.Prepared L d q) (R : RStep D d J) (F : Wire D → Region E) : Prop where
  keys : T.bundle.keys = R.order.keys
  paths : T.wiring.paths = R.order.paths
  vertices : T.wiring.vertices = R.order.rotations
  inner : T.wiring.inner = R.order.inner
  frozen : ∀ k, (T.layout.child k).family = (F (h.frozen k).wire).items
  source : ∀ j, h.childOf R F j (T.bundle.model j)
  model : ∀ r ∈ h.lenses, Lens.NonChain r.base ∧ ∃ l s, F r.wire r.base l s
  covers : ∀ r ∈ h.lenses, Region.Includes (F r.wire) (Lens.Embedding.systems r.base)
    (L r.wire).1 (L r.wire).2
  owner : ∀ j e, D.expansion (R.wire j).1.src (R.wire j).1.dst e → T.bundle.owner e = j
  split : (T.bundle.keys.flatMap (fun j => (T.bundle.model j).key)).Perm T.layout.keys
  quotes : h.Quotes
  aux : T.bundle.Auxiliary T.layout
  roles : T.wiring.Tagged q

namespace Sources
variable (data : h.Sources R F) (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i)
include data

theorem all (j : J) : j ∈ T.bundle.keys := by rw [data.keys]; exact R.order.all _

include ih

theorem lenses (input : H.Input) (r) (m : r ∈ h.lenses) : r.Valid F L := by
  obtain ⟨nc,l,s,g⟩ := data.model _ m
  obtain ⟨_,x,_,_,pu,pv⟩ := h.source _ m
  refine ⟨⟨data.covers _ m,(ih _ r.child).lens_superset input g nc⟩,?_⟩
  rw [pu,pv]
  exact ⟨x.hu,x.hv⟩

theorem owner_of (j : J) (i : Item E) (m : (T.bundle.model j).belongs T.layout i)
    (e : E) (mem : e ∈ i.1.edges) : T.bundle.owner e = j := by
  obtain ⟨es,own,track⟩ := (ih _ (R.child j)).side.edges
  apply data.owner
  apply (own.2 e).mp
  have src := data.source j
  cases t : T.bundle.model j with
  | frozen k =>
    rw [t] at src m
    change (h.frozen k).wire = R.wire j at src
    rw [Component.belongs,data.frozen k,src] at m
    exact (track _ _ _ m).1.mem_iff.mp mem
  | chain x =>
    rw [t] at src m
    obtain ⟨G,cut,g⟩ := src
    rw [m.1] at mem
    exact (track _ _ _ g).1.mem_iff.mp (cut.edges.mem_iff.mp mem)
  | lens x =>
    rw [t] at src m
    obtain ⟨r,mr,eq,eb,_⟩ := src
    obtain ⟨_,l,s,g⟩ := data.model _ mr
    rw [eq,eb] at g
    exact (track _ _ _ g).1.mem_iff.mp (m.1.1.mem_iff.mp mem)

theorem ready (j : J) (ok : ∀ x, T.bundle.model j = .lens x →
    Lens.Embedding.offset x.graph x.u x.v = some x.fee) : (T.bundle.model j).Ready T.layout q := by
  cases e : T.bundle.model j with
  | frozen k =>
    intro i m
    rw [data.frozen k] at m
    have surf := ih _ (h.frozen k).child
    obtain ⟨_,_,tracks⟩ := surf.side.edges
    exact ⟨surf.regular _ _ _ m,(tracks _ _ _ m).2,surf.connected _ _ _ m⟩
  | chain x =>
    exact ⟨data.aux.chain (data.all j) e,data.roles.chain (data.all j) e⟩
  | lens x =>
    exact ⟨data.aux.lens h.faces (data.all j) e,ok x e⟩

theorem inventory (ns : List Nat)
    (ok : h.lenses.mapM (fun r => r.ideal L) (m:=Option) = some ns) :
    T.bundle.Indexed { T.layout with lensFees := ns } q := by
  obtain ⟨perm,fees⟩ := data.quotes.available ok
  exact ⟨data.keys.symm ▸ R.order.nodup,data.all,
    fun j => Component.ready_prices (data.ready ih j (fees j (data.all j))) ns,
    fun j i m => data.owner_of ih j i (Component.member_prices ns m),
    data.split,perm,h.paid⟩

theorem lists (input : H.Input) : h.Lists R F :=
  ⟨data.keys,data.paths,data.vertices,data.inner,data.frozen,
    data.lenses ih input,data.source,data.inventory ih⟩

end Sources
end ConvexOrthogonal.SPQR.Mixed.Template.Prepared

