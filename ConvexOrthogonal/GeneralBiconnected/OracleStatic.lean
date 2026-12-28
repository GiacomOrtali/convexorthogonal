import ConvexOrthogonal.GeneralBiconnected.OracleOrders

/-! §5.3, the finite scan over complete frozen records. An Incidence
contains the splits and ordered pole lists on a marked plane, before
the angles and the bend sequences are known. A pair of frozen port
records is admissible in the scan if all its sectors are read from
one common assignment of vertex angles. -/
namespace ConvexOrthogonal.Oracle.Wiring
open PartialShape Angles
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}
  {G : Plane E} {l r : Side E} {P : Pieces B A}

structure Incidence (W : Wiring B A) (P : Pieces B A) (G : Plane E)
    (l r : Side E) (q : State u v) where
  edges : (B.keys.flatMap (fun j => (P j).graph.edges)).Perm G.edges
  vertices : (W.vertices.map (List.flatMap (Pieces.block P)) ++
    B.keys.flatMap (fun j => (P j).branch.others)).Perm G.vertices
  inner : (W.inner.map (Pieces.walk P) ++
    B.keys.flatMap (fun j => (P j).graph.inner)).Perm G.inner
  left : Pieces.walk P (W.paths.l :: W.paths.ls) = l.darts
  right : Pieces.walk P (W.paths.r :: W.paths.rs) = r.darts
  frozen : ∀ j k, B.model j = .frozen k →
    Place G l r q (P j).branch.U (A.child k).u × Place G l r q (P j).branch.V (A.child k).v
  chain : ∀ j x, B.model j = .chain x →
    Place G l r q (P j).branch.U x.u × Place G l r q (P j).branch.V x.v
  lens : ∀ j x, B.model j = .lens x →
    Place G l r q (P j).branch.U x.u × Place G l r q (P j).branch.V x.v
  all : ∀ j, j ∈ B.keys
  keys : (B.keys.flatMap (fun j => (B.model j).key)).Perm A.keys
  nodup : A.keys.Nodup
  used : ∀ k, k ∈ A.keys

namespace Incidence
variable (I : W.Incidence P G l r q) (H : W.Incidence P i.1 i.2.left i.2.right q)

include H in
theorem split : W.Split P i := ⟨H.edges,H.vertices,H.inner,H.left,H.right⟩

include H in
theorem frames : Frames P i q :=
  ⟨fun j k e => ⟨(H.frozen j k e).1.frame,(H.frozen j k e).2.frame⟩,
   fun j x e => ⟨(H.chain j x e).1.frame,(H.chain j x e).2.frame⟩,
   fun j x e => ⟨(H.lens j x e).1.frame,(H.lens j x e).2.frame⟩⟩

def Consistent (s : A.Setting) : Prop :=
  ∃ (g : Dart E → Nat) (h : CommonAngles G l r q g),
    ∀ j k (e : B.model j = .frozen k),
      s k = ((I.frozen j k e).1.record h,(I.frozen j k e).2.record h)

variable [DecidableEq K] [DecidableEq E]

theorem scan (ports : Ports q i) (fu : Fresh i u) (fv : Fresh i v)
    (dis : Different u v) :
    ∃ s ∈ A.settings H.used, H.Consistent s ∧ Selected P i s := by
  obtain ⟨g,commonAngles,ok⟩ := common ports fu fv dis
  have one (k) : ∃ j, B.model j = .frozen k := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (H.keys.mem_iff.mpr (H.used k))
    refine ⟨j,?_⟩
    cases e : B.model j <;> simp [e,Component.key] at hj ⊢
    exact hj.symm
  obtain ⟨owner,ho⟩ := Classical.axiomOfChoice one
  let s : A.Setting := fun k =>
    ((H.frozen _ k (ho k)).1.record commonAngles,(H.frozen _ k (ho k)).2.record commonAngles)
  have read (j k) (e : B.model j = .frozen k) :
      s k = ((H.frozen j k e).1.record commonAngles,(H.frozen j k e).2.record commonAngles) := by
    have eq : j = owner k := Bundle.unique_cell (d:=k) (H.keys.symm.nodup H.nodup)
      (H.all j) (H.all _) (by simp [e,Component.key]) (by simp [ho,Component.key])
    subst j
    rfl
  refine ⟨s,Layout.mem_settings s H.used,⟨g,commonAngles,read⟩,?_⟩
  intro j k e
  rw [read j k e]
  exact ⟨(H.frozen j k e).1.read ports commonAngles ok,
    (H.frozen j k e).2.read ports commonAngles ok⟩

end Incidence
end ConvexOrthogonal.Oracle.Wiring
