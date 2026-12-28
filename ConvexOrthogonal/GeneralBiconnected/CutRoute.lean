import ConvexOrthogonal.GeneralBiconnected.CutBuckets
import ConvexOrthogonal.SeriesParallel.Traversal

/-! §§2, 4.5. Route only the darts incident to either pole.
A dart of a child on a parent's pole must also be on a pole of
that child: the other side of the parent is disjoint from the child
and touches this vertex. This avoids computing the membership of
all real edges when processing series-parallel decompositions. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Direction Plane
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    (j : Addresses V) (t : Traversal D.tree)
    (c : Cuts D H) {d y : Direction D.tree} {b : Bool}

noncomputable def boundaryList (c : Cuts D H) (d : Direction D.tree) :=
  (c.spec d false).inside ++ (c.spec d true).inside

theorem on_boundary (x : Dart E) :
    x ∈ c.boundaryList d ↔ SideOf D d x.1 ∧
      (endpoint D x = D.endAt d false ∨ endpoint D x = D.endAt d true) := by
  rw [boundaryList,List.mem_append,c.inside,c.inside,and_or_left]

theorem inherited (c : Cuts D H) (child : d.Child y) {x : Dart E}
    (e : endpoint D x = D.endAt d b) (h : SideOf D y x.1) :
    x ∈ c.boundaryList y := by
  obtain ⟨w,f,hf,inc⟩ := ((c.common d _).mpr (member d b)).2
  have out : D.expansion y.dst y.src f := (D.partition (D.tree.symm y.edge) f).mpr
    (fun p => Tree.disjoint d.edge (side_le child p) hf)
  apply (c.on_boundary x).mpr
  refine ⟨h,?_⟩
  rw [e]
  exact (c.common y _).mp ⟨RBlocks.incident h e,w,f,out,inc⟩

variable [DecidableEq N] [DecidableEq E]

def bit (D : Data N E V) (t : Traversal D.tree) (d : Direction D.tree)
    (sub : (z : Direction D.tree) → d.Child z → List (Dart E)) (x : Dart E) :=
  decide (D.q x.1 = d.src) || (t.children d).attach.any (fun z =>
    decide (x ∈ sub z.val ((t.exact_children d z.val).mp z.property)))

theorem bit_iff {x : Dart E} (e : endpoint D x = D.endAt d b) :
    bit D t d (fun z _ => c.boundaryList z) x = true ↔ SideOf D d x.1 := by
  rw [bit,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,split_leaf]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨⟨z,hz⟩,_,hit⟩
    exact ⟨z,(t.exact_children d z).mp hz,((c.on_boundary x).mp (of_decide_eq_true hit)).1⟩
  · rintro ⟨z,hz,h⟩
    exact ⟨⟨z,(t.exact_children d z).mpr hz⟩,List.mem_attach ..,
      decide_eq_true (c.inherited hz e h)⟩

def route (D : Data N E V) (t : Traversal D.tree) (j : Addresses V)
    (a : Buckets E) : Rule D.tree (List (Dart E)) := fun d sub =>
  let test := bit D t d sub
  (row j a (D.endAt d false)).filter test ++ (row j a (D.endAt d true)).filter test

variable [DecidableEq V]

omit [DecidableEq N] [DecidableEq E] in
theorem sliced (c : Cuts D H) (d : Direction D.tree) (b : Bool)
    (f : Dart E → Bool) (hf : ∀ x, endpoint D x = D.endAt d b →
      (f x = true ↔ SideOf D d x.1)) :
    (row j (index j D H) (D.endAt d b)).filter f = (c.spec d b).inside := by
  classical
  rw [index,(distributed ..).2,List.filter_filter]
  change _ = subset H D d.src d.dst (D.endAt d b)
  unfold subset
  apply List.filter_congr
  intro x _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  change _ ↔ SideOf D d x.1 ∧ endpoint D x = D.endAt d b
  exact ⟨fun h => ⟨(hf x h.2).mp h.1,h.2⟩, fun h => ⟨(hf x h.2).mpr h.1,h.2⟩⟩

theorem route_eq (d : Direction D.tree) :
    c.boundaryList d = route D t j (index j D H) d (fun z _ => c.boundaryList z) := by
  unfold route
  exact congrArg₂ List.append
    (sliced j c d false _ (fun _ e => bit_iff t c e)).symm
    (sliced j c d true _ (fun _ e => bit_iff t c e)).symm

end ConvexOrthogonal.SPQR.Cuts
