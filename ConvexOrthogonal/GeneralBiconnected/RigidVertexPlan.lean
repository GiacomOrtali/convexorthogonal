import ConvexOrthogonal.GeneralBiconnected.RigidPoleRows

/-! §5.3. Static split of layout vertices into skeleton rows and
auxiliary rows. Each row is checked once, including the number
of omitted corners. This implies all record-dependent comparisons
used by the common pattern. -/
namespace ConvexOrthogonal
namespace Oracle
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E} {W : Wiring B A}
  {F : W.Front}

theorem Component.artificial_of_auxiliary {m : Component D K E} {ds : List D}
    (mem : ds ∈ m.auxiliary) : m.Artificial ds := by
  cases m with
  | frozen _ => contradiction
  | chain x =>
    obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
    exact ⟨_,h,.refl _⟩
  | lens x => exact ⟨_,mem,.refl _⟩

namespace Wiring.Front
theorem filled [DecidableEq E] {u v : PoleSpec (Dart E)} {q : State u v}
    {s : A.Setting} (h : F.check q s = true) : A.Filled q s := by
  unfold check at h
  exact (of_decide_eq_true h).1

variable [DecidableEq D]

variable {u v : PoleSpec (Dart E)} {q : State u v}

/-- Either the two leading rows are absent or both pole rows are
listed with the sectors of the reference. Nonleading corners between
children at the poles must still be present, as required by Indexed. -/
def VertexPlan (F : W.Front) (q : State u v) :=
  (∃ f : List (J × Bank) → List D,
    A.vertices.Perm (F.rest.map f ++ B.keys.flatMap (fun j => (B.model j).auxiliary)) ∧
    ∀ xs ∈ F.rest, W.VertexCells xs (f xs)) ∨
  (∃ (f : List (J × Bank) → List D) (dsU dsV : List D),
    A.vertices.Perm ([dsU,dsV] ++ F.rest.map f ++
      B.keys.flatMap (fun j => (B.model j).auxiliary)) ∧
    (∀ xs ∈ F.rest, W.VertexCells xs (f xs)) ∧
    W.PoleCells F.first dsU q.portU.alpha ∧ W.PoleCells F.second dsV q.portV.alpha)

theorem VertexPlan.auxiliary (plan : F.VertexPlan q) : B.Auxiliary A := by
  rcases plan with ⟨_,perm,_⟩ | ⟨_,_,_,perm,_⟩ <;>
    exact fun _ h => perm.mem_iff.mpr (List.mem_append_right _ h)

end Wiring.Front
end Oracle

namespace SPQR.Mixed
open Oracle Wiring
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
  {K : Kit J L d q} {R : RStep D d J} {F : Wire D → Region E}
  {chosen : Finset J} [DecidableEq E] [DecidableEq J]

namespace Template.Prepared
variable [DecidableEq T.cells] {w : T.wiring.Front}

theorem test_vertices (h : T.Prepared L d q) (plan : w.VertexPlan q)
    (all : ∀ j, j ∈ T.bundle.keys) (nd : T.bundle.keys.Nodup) : h.test w = true := by
  apply List.all_eq_true.mpr
  intro s hit
  apply (h.compare_iff w s).mpr
  have check : w.check q s = true := ((h.common w).mem _).mp hit
  have checked := Front.filled check
  have decomp : ∃ (f : List (J × Bank) → List T.cells) (poles : List (List T.cells)),
      T.layout.vertices.Perm (poles ++ w.rest.map f ++
        T.bundle.keys.flatMap (fun j => (T.bundle.model j).auxiliary)) ∧
      (∀ xs ∈ w.rest, T.wiring.VertexCells xs (f xs)) ∧
      ∀ ds ∈ poles, ds ∈ T.layout.vertices →
        ∃ xs ∈ T.wiring.vertices, h.balancedRow s xs ds := by
    rcases plan with ⟨f,perm,rows⟩ | ⟨f,du,dv,perm,rows,pu,pv⟩
    · exact ⟨f,[],perm,rows,by simp⟩
    refine ⟨f,[du,dv],perm,rows,?_⟩
    obtain ⟨ne,first,second⟩ := w.pole_tails nd
    intro ds inP m
    rcases List.mem_cons.mp inP with rfl | inP
    · refine ⟨w.first,by rw [w.eq]; exact List.mem_cons_self,
        h.matched_pole checked all w.atU first ?_ m pu⟩
      simp only [Wiring.start,Wiring.update,↓reduceIte]
    obtain rfl := List.mem_singleton.mp inP
    refine ⟨w.second,by rw [w.eq]; exact List.mem_cons_of_mem _ List.mem_cons_self,
      h.matched_pole checked all w.atV second ?_ m pv⟩
    simp only [Wiring.start,Wiring.update,ne,↓reduceIte]
  obtain ⟨f,poles,perm,rows,pole⟩ := decomp
  have found (xs) (m : xs ∈ w.rest) : f xs ∈ T.layout.vertices :=
    perm.mem_iff.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem m)))
  have ok (xs) (m : xs ∈ w.rest) :=
    h.matched_row checked all nd m (found xs m) (rows xs m)
  constructor
  · exact fun xs m => ⟨_,found xs m,ok xs m⟩
  intro ds m
  rcases List.mem_append.mp (perm.mem_iff.mp m) with real | aux
  · rcases List.mem_append.mp real with endpt | ordinary
    · exact .inr (pole ds endpt m)
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp ordinary
    exact .inr ⟨xs,by rw [w.eq]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx),
      Wiring.balance_of_perm (ok xs hx)⟩
  obtain ⟨j,hj,t⟩ := List.mem_flatMap.mp aux
  exact .inl ⟨j,hj,Component.artificial_of_auxiliary t⟩

end Template.Prepared

theorem Kit.assemble (data : K.data.Sources R F) (chains : K.ChainPorts R)
    (plan : let _ := K.eq; K.front.VertexPlan q)
    (frozen : ∀ j, (K.shape.bundle.model j).locked ↔ j ∈ R.atPole ∨ j ∈ chosen) :
    K.Assembly R F chosen := by
  let _ := K.eq
  exact ⟨data,chains,K.data.test_vertices plan data.all (data.keys.symm ▸ R.order.nodup),frozen⟩

end SPQR.Mixed
end ConvexOrthogonal

