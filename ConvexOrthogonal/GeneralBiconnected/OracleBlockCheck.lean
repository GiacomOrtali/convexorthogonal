import ConvexOrthogonal.GeneralBiconnected.OracleBlockPins
import ConvexOrthogonal.GeneralBiconnected.OracleBlockPattern

/-! §5.3. Verification of one template. The finite check compares the
rows of signals in both directions. The rows at the parent poles are
already determined by the order test on the selected records. -/
namespace ConvexOrthogonal

namespace Oracle.Component

instance {D K E : Type} [DecidableEq D] (m : Component D K E) (ds : List D) :
    Decidable (m.Artificial ds) := by
  cases m <;> unfold Artificial <;> infer_instance

end Oracle.Component

namespace SPQR.Mixed.Template.Prepared
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
    [DecidableEq E] [DecidableEq T.cells] [DecidableEq J] (h : T.Prepared L d q)
    (w : T.wiring.Front) (s : T.layout.Setting)
    {R : RStep D d J} {F : Wire D → Region E}

def sameRow (h : T.Prepared L d q) (s : T.layout.Setting)
    (xs : List (J × Bank)) (ds : List T.cells) : Prop :=
  (xs.flatMap ((T.wiring.update s (h.uniform s).prescription []).block q (h.signals s))).Perm
    (ds.map (name (h.signals s)))

instance (xs : List (J × Bank)) (ds : List T.cells) : Decidable (h.sameRow s xs ds) := by
  unfold sameRow
  infer_instance

def balancedRow (h : T.Prepared L d q) (s : T.layout.Setting)
    (xs : List (J × Bank)) (ds : List T.cells) : Prop :=
  Wiring.Balances
    (xs.flatMap ((T.wiring.update s (h.uniform s).prescription []).block q (h.signals s)))
    (ds.map (name (h.signals s)))

instance (xs : List (J × Bank)) (ds : List T.cells) : Decidable (h.balancedRow s xs ds) := by
  unfold balancedRow
  infer_instance

def compare (h : T.Prepared L d q) (w : T.wiring.Front) (s : T.layout.Setting) : Bool :=
  decide ((∀ xs ∈ w.rest, ∃ ds ∈ T.layout.vertices, h.sameRow s xs ds) ∧
    ∀ ds ∈ T.layout.vertices, (∃ j ∈ T.bundle.keys, (T.bundle.model j).Artificial ds) ∨
      ∃ xs ∈ T.wiring.vertices, h.balancedRow s xs ds)

def test (h : T.Prepared L d q) (w : T.wiring.Front) : Bool :=
  (h.common w).settings.all (h.compare w)

theorem compare_iff : h.compare w s = true ↔
    (∀ xs ∈ w.rest, ∃ ds ∈ T.layout.vertices, h.sameRow s xs ds) ∧
    ∀ ds ∈ T.layout.vertices, (∃ j ∈ T.bundle.keys, (T.bundle.model j).Artificial ds) ∨
      ∃ xs ∈ T.wiring.vertices, h.balancedRow s xs ds := by
  exact decide_eq_true_iff

theorem checked (valid : h.test w = true) (keep : w.check q s)
    {ns : List Nat} (idx : T.bundle.Indexed { T.layout with lensFees := ns } q) :
    h.UniformRows s (h.signals s) ∧
    (T.wiring.update s (h.uniform s).prescription ns).Matched q (h.signals s) := by
  have entry := ((h.common w).mem s).mpr keep
  obtain ⟨toLayout,toRows⟩ := (h.compare_iff w s).mp (List.all_eq_true.mp valid _ entry)
  have link := idx.setPorts s (h.uniform s).prescription
  refine ⟨⟨h.marked s idx [],?_⟩,w.matched keep h.rows.all (h.pins s)
    (List.nodup_append.mp (h.faces.distinct h.rows)).2.1 link (h.marked s idx ns) ?_⟩
  · intro ds m
    rcases toRows ds m with ⟨j,_,e⟩ | ⟨xs,hx,e⟩
    · exact .inl ⟨j,e⟩
    exact .inr ⟨xs,hx,e⟩
  · intro xs hx
    obtain ⟨ds,m,e⟩ := toLayout xs hx
    refine ⟨ds,m,?_⟩
    unfold sameRow at e
    have eq : (T.wiring.update s (h.uniform s).prescription ns).block q (h.signals s) =
        (T.wiring.update s (h.uniform s).prescription []).block q (h.signals s) := by
      funext x
      rw [Wiring.block,Wiring.block]
      apply congrArg (List.cons _)
      cases T.bundle.model x.1 <;> cases x.2 <;> rfl
    rw [eq]
    exact e

def childOf (h : T.Prepared L d q) (R : RStep D d J) (F : Wire D → Region E)
    (j : J) : Component T.cells T.keys E → Prop
  | .frozen k => (h.frozen k).wire = R.wire j
  | .chain x => ∃ H, SameCut x.path.graph H ∧ F (R.wire j) H x.path.left x.path.right
  | .lens x => ∃ r ∈ h.lenses, r.wire = R.wire j ∧ r.base = x.graph ∧
      (L r.wire).1 = x.u ∧ (L r.wire).2 = x.v

structure Lists (h : T.Prepared L d q) (R : RStep D d J) (F : Wire D → Region E) : Prop where
  keys : T.bundle.keys = R.order.keys
  paths : T.wiring.paths = R.order.paths
  vertices : T.wiring.vertices = R.order.rotations
  inner : T.wiring.inner = R.order.inner
  frozen : ∀ k, (T.layout.child k).family = (F (h.frozen k).wire).items
  lenses : ∀ r ∈ h.lenses, r.Valid F L
  source : ∀ j, h.childOf R F j (T.bundle.model j)
  inventory : ∀ ns, h.lenses.mapM (fun r => r.ideal L) (m:=Option) = some ns →
    T.bundle.Indexed { T.layout with lensFees := ns } q

variable {h w}

theorem Lists.verified (data : h.Lists R F) (valid : h.test w = true) :
    h.Verified w R F := by
  refine ⟨data.keys,data.paths,data.vertices,data.inner,data.frozen,data.lenses,?_,?_⟩
  · intro s j
    have e := data.source j
    cases t : T.bundle.model j <;> rw [t] at e <;> exact e
  intro s pass ns price
  have idx := data.inventory ns price
  exact ⟨idx,h.signals s,h.checked w s valid pass idx⟩

end SPQR.Mixed.Template.Prepared
end ConvexOrthogonal
