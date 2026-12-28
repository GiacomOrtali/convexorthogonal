import ConvexOrthogonal.GeneralBiconnected.RAttached

/-! §2 de:5, §§4.5 and 5.6. Construct both ordered pairs of pole
specifications from the two sides of each tree cut. Using one master
list of real darts gives identical lists whenever two incident
expansions have the same real darts at a pole (in particular at
the free ends of a series composition). -/
namespace ConvexOrthogonal.SPQR
open Plane Lens
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {a b : N} {v : V}

def endpoint (D : Data N E V) (x : Dart E) :=
  if x.2 then (D.endpoints x.1).2 else (D.endpoints x.1).1

def Data.endAt (D : Data N E V) (d : Direction D.tree) (b : Bool) :=
  if b then (D.poles d.src d.dst).2 else (D.poles d.src d.dst).1

/-- The vertex intersection at a tree cut is exactly the pair of
poles. This is purely an incidence hypothesis of the decomposition. -/
structure Cuts (D : Data N E V) (H : Plane E) : Prop where
  input : H.Input
  vertices : ∀ l ∈ H.vertices, ∃ v, ∀ x : Dart E, x ∈ l ↔ atVertex D v x
  distinct : ∀ d : Direction D.tree, (D.poles d.src d.dst).1 ≠ (D.poles d.src d.dst).2
  common : ∀ d : Direction D.tree, ∀ v,
    ConvexOrthogonal.Boundary.Vertex D.endpoints (D.expansion d.src d.dst) v ∧
    ConvexOrthogonal.Boundary.Vertex D.endpoints (D.expansion d.dst d.src) v ↔ ConvexOrthogonal.Boundary.Pole (D.poles d.src d.dst) v

namespace Cuts
variable (c : Cuts D H) (d : Direction D.tree) (b : Bool)

theorem endpoints (c : Cuts D H) : D.endAt d b ≠ D.endAt d (!b) := by
  cases b
  · exact c.distinct d
  · exact (c.distinct d).symm

theorem member (d : Direction D.tree) (b : Bool) : ConvexOrthogonal.Boundary.Pole (D.poles d.src d.dst) (D.endAt d b) := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem turned (c : Cuts D H) : ∃ f, D.endAt d.flip f = D.endAt d b ∧
    D.endAt d.flip (!f) = D.endAt d (!b) := by
  have one (t) : D.endAt d t = D.endAt d.flip false ∨ D.endAt d t = D.endAt d.flip true :=
    (c.common d.flip _).mp ((c.common d _).mpr (member d t)).symm
  have ne := c.endpoints d b
  rcases one b with a|a <;> rcases one (!b) with k|k
  · exact (ne (a.trans k.symm)).elim
  · exact ⟨false,a.symm,k.symm⟩
  · exact ⟨true,a.symm,k.symm⟩
  · exact (ne (a.trans k.symm)).elim

noncomputable def subset (H : Plane E) (D : Data N E V) (a b : N) (v : V) :=
  (darts H.edges).filter (fun x => by
    classical
    exact decide (D.expansion a b x.1 ∧ atVertex D v x))

theorem mem (c : Cuts D H) (a k : N) (v : V) (x : Dart E) :
    x ∈ subset H D a k v ↔ D.expansion a k x.1 ∧ atVertex D v x := by
  classical
  simp [subset,mem_darts,c.input.allEdges]

theorem present (c : Cuts D H) (a k : N) (v : V)
    (h : ConvexOrthogonal.Boundary.Vertex D.endpoints (D.expansion a k) v) : subset H D a k v ≠ [] := by
  obtain ⟨w,e,he,h|h⟩ := h
  · exact List.ne_nil_of_mem ((c.mem a k v (e,false)).mpr ⟨he,h.1.symm⟩)
  · exact List.ne_nil_of_mem ((c.mem a k v (e,true)).mpr ⟨he,h.1.symm⟩)

noncomputable def spec (c : Cuts D H) (d : Direction D.tree) (b : Bool) : PoleSpec (Dart E) where
  inside := subset H D d.src d.dst (D.endAt d b)
  outside := subset H D d.dst d.src (D.endAt d b)
  inside_ne := c.present _ _ _ ((c.common d _).mpr (member d b)).1
  outside_ne := c.present _ _ _ ((c.common d _).mpr (member d b)).2
  distinct := by
    have nd := darts_nodup _ c.input.part.unique
    apply List.nodup_append.mpr
    refine ⟨nd.filter _,nd.filter _,?_⟩
    intro x hx y hy eq
    subst y
    exact Tree.disjoint d.edge ((c.mem _ _ _ x).mp hx).1 ((c.mem _ _ _ x).mp hy).1

theorem port (c : Cuts D H) :
    AtPort D d.src d.dst (D.endAt d b) (c.spec d b) := ⟨c.mem _ _ _,c.mem _ _ _⟩

theorem named (c : Cuts D H) : (c.spec d b).OnGraph H := by
  have port := c.port d b
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ (c.spec d b).inside_ne
  obtain ⟨l,hl,m⟩ := List.mem_flatten.mp (c.input.part.vertices.mem_iff.mpr
    ((mem_darts x _).mpr (c.input.allEdges _)))
  obtain ⟨w,s⟩ := c.vertices l hl
  have eq : D.endAt d b = w := (((port.inside x).mp hx).2).symm.trans ((s x).mp m)
  refine ⟨l,hl,(List.perm_ext_iff_of_nodup (c.spec d b).distinct
    (Lens.Boundary.nodup c.input.part hl)).mpr ?_⟩
  intro y
  rw [port.full,s,eq]

noncomputable def ports (c : Cuts D H) : Ports D :=
  fun i => (c.spec i.1 i.2,c.spec i.1 (!i.2))

theorem all_named (c : Cuts D H) (i : Wire D) : Named H (c.ports i).1 (c.ports i).2 :=
  ⟨c.named ..,c.named ..⟩

theorem separate (c : Cuts D H) (i : Wire D) : Region.Separate (c.ports i).1 (c.ports i).2 := by
  intro x hx hy
  exact c.endpoints i.1 i.2 ((((c.port i.1 i.2).inside x).mp hx).2.symm.trans
    (((c.port i.1 (!i.2)).inside x).mp hy).2)

end Cuts
end ConvexOrthogonal.SPQR
