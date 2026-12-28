import ConvexOrthogonal.GeneralBiconnected.OracleCapBatch

/-! §5.3, the filtered executable scan. For a batch indexed by the
selected set C, discard exactly the tuples failing its mixed-state cap
test before each trial. The result agrees with the unfiltered scan on
correct incoming tables: the set extracted from an optimal parent has
a passing tuple. The comparison includes infinite answers. -/

namespace ConvexOrthogonal.Oracle
open Common Table Plane.Removal
variable {E D K : Type} {u v : PoleSpec (Dart E)} {q : State u v}
    [DecidableEq E]

theorem Layout.capInterchange [DecidableEq K] {A : Layout D K E} (h : A.Indexed q)
    (M : Messages A.child) {f g : Choice D → Cost} (hf : A.Minimizes q f) (hg : A.Minimizes q g)
    (mark : K → Bool) : A.capScan q h.all M f mark = A.capScan q h.all M g mark := by
  apply Table.ext
  intro b
  rw [capScan,capScan,best_iff,best_iff]
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  have fit := (mem_assignments h s).mp (List.mem_filter.mp hs).1
  unfold trial
  rw [hf _ _ fit,hg _ _ fit]

def Arrangement.capRun (X : Arrangement q) (e : Engine X.D) (mark : X.K → Bool) : Cost :=
  let _ := X.eqK
  X.layout.capScan q X.indexed.all X.messages e.solve mark

theorem Arrangement.capRun_eq (X : Arrangement q) (e : Engine X.D) (mark : X.K → Bool) :
    let _ := X.eqK
    X.capRun e mark = X.layout.capScan q X.indexed.all X.messages Common.Choice.solve mark := by
  let _ := X.eqK
  exact Layout.capInterchange X.indexed X.messages
    (fun s n _ => e.spec _ (X.indexed.network s n)) (Layout.minimizes X.indexed X.paid) mark

end ConvexOrthogonal.Oracle

namespace ConvexOrthogonal.SPQR.Mixed.Batch
open Oracle Table Plane.Removal
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {F : Wire D → Region E} {P : Region E}
    [DecidableEq J] [DecidableEq E]
    {B : Batch J L d q} {C : B.I → Finset J} {sub : Inputs L d} {x y : V}

def capRun (B : Batch J L d q) (C : B.I → Finset J) (e : B.catalog.Engines)
    (sub : Inputs L d) : Cost :=
  best (B.catalog.book sub).choices fun i =>
    ((B.catalog.book sub).atChoice i).capRun (e i.1) (B.masks C sub i)

theorem capRun_eq (B : Batch J L d q) (C : B.I → Finset J) (e : B.catalog.Engines)
    (sub : Inputs L d) : B.capRun C e sub = B.capValue C sub := by
  unfold capRun capValue Menu.capValue
  apply congrArg (best (B.catalog.book sub).choices)
  funext i
  exact Arrangement.capRun_eq _ _ _

theorem Selects.run_optimum (sel : B.Selects C F P) (data : SideData D d u v P)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) (ok : CorrectIn F sub) (small : q.ThreeCapState) (e : B.catalog.Engines) :
    B.capRun C e sub = Plane.Removal.lookup true (Item.table P.items) q := by
  rw [capRun_eq]
  exact sel.optimum data hu hv ne ok small

theorem Selects.equivalent (sel : B.Selects C F P) (data : SideData D d u v P)
    (hu : Lens.AtPort D d.src d.dst x u) (hv : Lens.AtPort D d.src d.dst y v)
    (ne : x ≠ y) (ok : CorrectIn F sub) (small : q.ThreeCapState) (e : B.catalog.Engines) :
    B.capRun C e sub = B.catalog.run e sub := by
  rw [sel.run_optimum data hu hv ne ok small,Catalog.run_eq,
    (B.static sel.covers).optimum data hu hv ne ok small]

end ConvexOrthogonal.SPQR.Mixed.Batch
