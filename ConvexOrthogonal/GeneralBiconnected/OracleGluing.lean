import ConvexOrthogonal.GeneralBiconnected.OracleSignals

/-! §5.3, le:compatible-R-oracle, composition of all restored child
representations. After deletion of the reference edge, the incidence
lists of the skeleton are expanded into a Plane. The relationship
with a particular SPQR family is a membership condition on the
resulting plane and its two marked sides. -/
namespace ConvexOrthogonal.Oracle.Wiring
open PartialShape Seam
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {T : S.Skeleton} {u v : PoleSpec (Dart E)} {q : State u v}
  {r : D → Option Letter} {z : K → Item E} {s : Requests A.child}
  {F : Region E} {pin : D → Option Int}

/-- Closure of a marked embedding family under the given expansion of
skeleton lists. Only the incidences and membership of the component
planes matter here. -/
def Included (W : Wiring B A) (F : Region E) : Prop :=
  ∀ (S : Seam J E) (T : S.Skeleton), W.Expands T → S.keys = B.keys →
    (∀ j, (B.model j).belongs A (S.item j)) →
    F T.graph (S.left T.paths) (S.right T.paths)

variable [DecidableEq J] [DecidableEq E]

theorem Expands.assembly (h : W.Expands T) (real : B.Real S A r z)
    (marks : W.Matched q pin) (ok : A.Local q r z s) :
    S.Assembly T.paths T.graph A q r z := by
  have up : T.At q q.portU T.paths.r := by
    have := h.ordered real marks.marks ok marks.u
    rw [h.paths]
    exact this
  have vp : T.At q q.portV T.paths.l := by
    have := h.ordered real marks.marks ok marks.v
    rw [h.paths]
    exact this
  exact ⟨List.Perm.refl _,T.partitions,T.euler_graph,T.cut,
    up.spec.1,vp.spec.1,up.spec.2,vp.spec.2,
    fun _ hd => (h.angular real marks ok).vertex hd,fun _ hd => h.face real hd,
    h.left real,h.right real⟩

theorem assembles (idx : B.Indexed A q) (marks : W.Matched q pin)
    (members : W.Included F) : A.Assembles J q F := by
  intro r z s rec hl hr
  have ok : A.Local q r z s := ⟨rec,hl,hr⟩
  obtain ⟨S,real,cost⟩ := Bundle.restore idx ok
  obtain ⟨T,expand⟩ := W.expand idx real
  exact ⟨S,T.paths,T.graph,expand.assembly real marks ok,
    members _ T expand real.keys (fun j => (real.installed j).member),cost⟩

theorem glues (idx : B.Indexed A q) (marks : W.Matched q pin)
    (members : W.Included F) : A.Glues q F :=
  (assembles idx marks members).glues

/-- Apply directly to a feasible flow. Integer cancellations can only
decrease the cost during decoding. For a minimizing choice this is
an equality by Layout.recover. -/
theorem project (idx : B.Indexed A q) (marks : W.Matched q pin)
    (members : W.Included F) (h : A.Indexed q)
    (fit : Fits A.child s) {n : K → Nat} (price : Priced A.child s n)
    {f : D → Angular} (flow : (A.network q s n).Feasible f) :
    ∃ (i : Item E) (t : State u v), F.items i ∧ i.2.HasState t ∧ t.DominatesState q ∧
      t.ThreeCapState ∧ (Item.cost i : Int) ≤ (A.network q s n).cost f := by
  obtain ⟨z,t,ht,_,real,ok,le⟩ := Layout.decode h fit price flow
  obtain ⟨i,p,hi,hp,dom,cap,_,cost⟩ :=
    (glues idx marks members).restore h ok ht.positioned real
  exact ⟨i,p,hi,hp,dom,cap,by rw [cost]; exact le⟩

end ConvexOrthogonal.Oracle.Wiring
