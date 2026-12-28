import ConvexOrthogonal.GeneralBiconnected.OraclePortScan

/-! §5.3. Insert the enumerated frozen records, prescribed sector
values and a provisional list of lens prices. Incidence properties
and the construction of the selected records apply even when no
prices are yet available. -/

namespace ConvexOrthogonal.Oracle
open Angles Prescriptions
variable {J D K E : Type} {G : Plane E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

def Layout.update (A : Layout D K E) (s : A.Setting) (p : D → Source)
    (ns : List Nat) : Layout D K E :=
  { A.setPorts s p with lensFees := ns }

namespace Component
variable {m : Component D K E} {c : Parallel.Branch G} {s : A.Setting} {p : D → Source}

theorem belongs_update (s : A.Setting) (p : D → Source) (ns : List Nat) :
    m.belongs (A.update s p ns) i ↔ m.belongs A i := by
  cases m <;> rfl

theorem role_update (m : Component D K E) (s : A.Setting) (p : D → Source) (ns : List Nat) :
    m.role (A.update s p ns) = m.role A := by cases m <;> rfl

def Piece.update (b : Piece m A) (s : A.Setting) (p : D → Source) (ns : List Nat) :
    Piece m (A.update s p ns) where
  graph := b.graph
  branch := b.branch
  member := fun z hl hr => (belongs_update s p ns).mpr (b.member z hl hr)
  regular := b.regular
  follows := b.follows
  connected := b.connected

private theorem recorded_update {ns : List Nat} (h : m.Recorded (A.setPorts s p) c i q) :
    m.Recorded (A.update s p ns) c i q := by
  cases m <;> exact h

end Component

namespace Wiring
variable {P : Pieces B A} {s : A.Setting} {p : D → Source} {ns : List Nat}

def update (W : Wiring B A) (s : A.Setting) (p : D → Source) (ns : List Nat) :
    Wiring B (A.update s p ns) :=
  ⟨W.paths,W.vertices,W.inner,W.atVertices,W.onWalks,W.euler,W.left,W.right,W.faces⟩

def Pieces.update (P : Pieces B A) (s : A.Setting) (p : D → Source) (ns : List Nat) :
    Pieces B (A.update s p ns) := fun j => (P j).update s p ns

theorem Split.update (split : W.Split P i) (s : A.Setting) (p : D → Source) (ns : List Nat) :
    (W.update s p ns).Split (Pieces.update P s p ns) i :=
  ⟨split.edges,split.vertices,split.inner,split.left,split.right⟩

theorem Tagged.update (tags : W.Tagged q) (s : A.Setting) (p : D → Source) (ns : List Nat) :
    (W.update s p ns).Tagged q := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun xs h x hx => ?_⟩
  · rw [Component.role_update]; exact tags.left _ hx
  · rw [Component.role_update]; exact tags.right _ hx
  · rw [Component.role_update]; exact tags.inner _ h _ hx

theorem Unfrozen.update {eligible chosen : Finset J} (h : Unfrozen B A eligible chosen)
    (s : A.Setting) (p : D → Source) (ns : List Nat) :
    Unfrozen B (A.update s p ns) eligible chosen := by
  intro j x e k
  rw [Component.role_update] at k
  exact h _ _ e k

theorem Selected.recordsWith (h : Selected P i s) (frames : Frames P i q)
    (p : D → Source) (ns : List Nat) :
    Records (Pieces.update P s p ns) i q :=
  fun j => Component.recorded_update (h.records frames p j)

theorem view_update (W : Wiring B A) (P : Pieces B A) (s : A.Setting)
    (p : D → Source) (ns : List Nat) :
    (W.update s p ns).view (Pieces.update P s p ns) = W.view P := rfl

theorem prescribed_update (W : Wiring B A) (P : Pieces B A) (s : A.Setting)
    (p : D → Source) (ns : List Nat) (q : State u v) :
    (W.update s p ns).Prescribed (Pieces.update P s p ns) q ↔
      (W.setPorts s p).Prescribed (Pieces.setPorts P s p) q := by
  rfl

end Wiring
end ConvexOrthogonal.Oracle
