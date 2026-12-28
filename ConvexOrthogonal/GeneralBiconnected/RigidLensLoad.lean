import ConvexOrthogonal.GeneralBiconnected.RigidSpecimen

/-! §5.3. A supplied pair of pole lists suffices for the executable
construction. Reading one incoming message either rejects the lens
or fills the raw descriptor with precisely the fee used in the proof
of the inventory. No minimization over shapes is called by load. -/
namespace ConvexOrthogonal
namespace Oracle.LensData.Raw
variable {J E K : Type}

def ofPorts (id : Fin 10 → J) (G : Plane E) (u v : PoleSpec (Dart E))
    (hu : 2 ≤ u.outside.length) (hv : 2 ≤ v.outside.length)
    (du : (u.inside ++ u.outside).length ≤ 4) (dv : (v.inside ++ v.outside).length ≤ 4)
    (role : PairType) : Raw J E where
  cells := LensCells.fromPorts id u v
  graph := G
  u := u
  v := v
  gu := u
  gv := v
  hu := hu
  hv := hv
  iu := ⟨rfl,.refl _⟩
  iv := ⟨rfl,.refl _⟩
  du := LensCells.degree_spec u (id 6) (id 7) du hu
  dv := LensCells.degree_spec v (id 8) (id 9) dv hv
  portU := u.initialPort du
  portV := v.initialPort dv
  role := role

variable [DecidableEq E] (x : Raw J E) (C : State x.u x.v → Table.Cost)

def load := (Lens.Embedding.compute C x.role).map x.fill

theorem load_eq (fee : Lens.Embedding.compute C x.role = x.query.price) :
    x.load C = x.query.price.map (fun _ => x.complete) := by
  rw [load,fee]
  cases f : x.query.price with
  | none => rfl
  | some n =>
    have e : x.query.witness = n := by rw [LensQuery.witness,f]; rfl
    rw [complete,e]
    rfl

theorem load_ready {A : Layout J K E} {u v : PoleSpec (Dart E)} {q : State u v}
    (loc : x.cells.Located A) (fee : Lens.Embedding.compute C x.role = x.query.price)
    {y : LensData J E} (done : x.load C = some y) :
    y = x.complete ∧ (Component.lens y).Ready A q := by
  rw [x.load_eq C fee] at done
  obtain ⟨_,avail,rfl⟩ := Option.map_eq_some_iff.mp done
  exact ⟨rfl,x.ready loc (by rw [avail]; simp)⟩

end Oracle.LensData.Raw

namespace SPQR.Cuts
open Mixed Oracle Rotations
variable {N E V J : Type} {D : Data N E V} {H : Plane E} {i : Wire D}
  {K : N → Type} {ns : List N} {all : ∀ i, i ∈ ns}
  {G : Plane (Direction D.tree)} {x : TokenAt D} {r : G.Removal x}
  (c : Cuts D H) {R : Rotations K D c.ports} (z : RStar D r) (g : Labelled D G)
  (degree : ∀ l ∈ H.vertices, l.length ≤ 4) (id : Fin 10 → J)

theorem raw_from_ports (a : LensRef D x.1) :
    c.rawLens z g degree a id = LensData.Raw.ofPorts id a.base
      (c.ports a.wire).1 (c.ports a.wire).2
      (c.outside_at z g a.child.1 a.wire.2) (c.outside_at z g a.child.1 (!a.wire.2))
      (c.port_bound degree _ _) (c.port_bound degree _ _) a.role := rfl

theorem read_reference [DecidableEq E] {marks : Direction D.tree → E → Bool}
    (edges : ∀ i e, marks i e = true ↔ D.expansion i.src i.dst e)
    (s : Situated H c.ports (R.regions ns all) (R.frames ns all) i)
    (child : x.1.Child i.1) (k : PairType) (branch : flagAt H c.ports marks i = true)
    (orders : External.PertinentOrders (specimen s) R ns all i)
    {sub : Inputs c.ports x.1} (ok : CorrectIn (R.regions ns all) sub) :
    let a := reference s child k
    let l := c.rawLens z g degree a id
    l.load (Rows.read (sub i child)) = (a.ideal c.ports).map (fun _ => l.complete) := by
  have valid := c.reference_valid z g edges s child k branch orders
  exact LensData.Raw.load_eq _ _ (LensRef.charge_eq _ _ valid ok)

end SPQR.Cuts
end ConvexOrthogonal
