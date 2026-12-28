import ConvexOrthogonal.GeneralBiconnected.FiniteChoice
import ConvexOrthogonal.GeneralBiconnected.MixedOracle

/-! §5.3. Replace the abstract flow minimum by an algorithm on
the actual angular network. Equality holds even on inconsistent
incoming tables. A finite reference implementation is provided. -/
namespace ConvexOrthogonal.Oracle
open Common Table Plane.Removal
variable {E D K : Type} {u v : PoleSpec (Dart E)} {q : State u v}

structure Engine (D : Type) where
  solve : Choice D → Cost
  spec : ∀ G, G.Indexed → solve G = flowMin G

def Engine.enumerate [DecidableEq D] : Engine D :=
  ⟨Choice.search,fun _ h => Choice.search_correct h⟩

variable [DecidableEq E]

theorem Layout.interchange [DecidableEq K] {A : Layout D K E} (h : A.Indexed q)
    (M : Messages A.child) {f g : Choice D → Cost} (hf : A.Minimizes q f) (hg : A.Minimizes q g) :
    A.scan q h.all M f = A.scan q h.all M g := by
  apply Table.ext
  intro b
  rw [scan,scan,best_iff,best_iff]
  apply exists_congr
  intro s
  apply and_congr_right
  intro hs
  have fit := (mem_assignments h s).mp hs
  unfold trial
  rw [hf _ _ fit,hg _ _ fit]

def Arrangement.run (X : Arrangement q) (e : Engine X.D) : Cost :=
  let _ : DecidableEq X.K := X.eqK
  X.layout.scan q X.indexed.all X.messages e.solve

theorem Arrangement.run_eq (X : Arrangement q) (e : Engine X.D) :
    X.run e = X.value := by
  let _ : DecidableEq X.K := X.eqK
  exact Layout.interchange X.indexed X.messages
    (fun s n _ => e.spec _ (X.indexed.network s n)) (Layout.minimizes X.indexed X.paid)

end ConvexOrthogonal.Oracle

namespace ConvexOrthogonal.SPQR.Mixed
open Oracle Table Plane.Removal
variable {N E V : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v}

abbrev Catalog.Engines (M : Catalog L d q) := ∀ j, Engine (M.atIndex j).cells
abbrev Rigid.Engines (R : Rigid L d u v) := ∀ q h, (R q h).Engines

variable [DecidableEq E]

def Catalog.run (M : Catalog L d q) (e : M.Engines) (sub : Inputs L d) : Cost :=
  best (M.book sub).choices fun i => ((M.book sub).atChoice i).run (e i.1)

theorem Catalog.run_eq (M : Catalog L d q) (e : M.Engines) (sub : Inputs L d) :
    M.run e sub = (M.book sub).value := by
  unfold run Menu.value answer
  apply congrArg (best (M.book sub).choices)
  funext i
  exact Arrangement.run_eq ((M.book sub).atChoice i) (e i.1)

def Rigid.run (R : Rigid L d u v) (e : Rigid.Engines R) (sub : Inputs L d) : Rows u v :=
  Rows.write true fun q =>
    if h : q.retain = true then (R q (q.retain_iff.mp h)).run (e q _) sub else none

theorem Rigid.run_eq (R : Rigid L d u v) (e : Rigid.Engines R) (sub : Inputs L d) :
    Rigid.run R e sub = Rigid.compute R sub := by
  unfold run compute Oracle.evaluate
  apply congrArg (Rows.write true)
  funext s
  unfold Oracle.extend
  split
  · exact Catalog.run_eq _ _ _
  · rfl

end ConvexOrthogonal.SPQR.Mixed
