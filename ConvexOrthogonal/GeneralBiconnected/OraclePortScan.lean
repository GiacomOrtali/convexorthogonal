import ConvexOrthogonal.GeneralBiconnected.OraclePortSelection

/-! §5.3, the cut direction. Insert the enumerated frozen records
and their prescribed angular values in a skeleton layout. The incidence
decomposition, ownership of the real edges, path types, lens offsets
and the selected additional frozen set remain unchanged. -/

namespace ConvexOrthogonal.Oracle
open Angles Prescriptions
variable {J D K E : Type} {G : Plane E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

def Layout.setPorts (A : Layout D K E) (s : A.Setting) (p : D → Source) : Layout D K E :=
  { A with
    child := fun k => { A.child k with portU := (s k).1, portV := (s k).2 }
    prescription := p }

namespace Component
variable {m : Component D K E} {c : Parallel.Branch G} {s : A.Setting} {p : D → Source}

theorem belongs_setPorts (s : A.Setting) (p : D → Source) :
    m.belongs (A.setPorts s p) i ↔ m.belongs A i := by
  cases m <;> rfl

theorem role_setPorts (m : Component D K E) (s : A.Setting) (p : D → Source) :
    m.role (A.setPorts s p) = m.role A := by cases m <;> rfl

theorem Ready.setPorts (ready : m.Ready A q) (s : A.Setting) (p : D → Source) :
    m.Ready (A.setPorts s p) q := by
  cases m with
  | frozen | chain => exact ready
  | lens =>
    obtain ⟨loc,fee⟩ := ready
    exact ⟨⟨loc.face,loc.atA,loc.atB,loc.atW,loc.atZ⟩,fee⟩

def Piece.setPorts (b : Piece m A) (s : A.Setting) (p : D → Source) :
    Piece m (A.setPorts s p) where
  graph := b.graph
  branch := b.branch
  member := fun z hl hr => (belongs_setPorts s p).mpr (b.member z hl hr)
  regular := b.regular
  follows := b.follows
  connected := b.connected

private theorem recorded_setPorts
    (frozen : ∀ k, m = .frozen k → Read i c.U (s k).1 ∧ Read i c.V (s k).2)
    (chain : ∀ x, m = .chain x → Frame i q c.U x.u ∧ Frame i q c.V x.v)
    (lens : ∀ x, m = .lens x → Frame i q c.U x.u ∧ Frame i q c.V x.v) :
    m.Recorded (A.setPorts s p) c i q := by
  cases m with
  | frozen k => exact frozen k rfl
  | chain x => exact chain x rfl
  | lens x => exact lens x rfl

end Component

theorem Bundle.Indexed.setPorts (idx : B.Indexed A q) (s : A.Setting) (p : D → Source) :
    B.Indexed (A.setPorts s p) q :=
  ⟨idx.unique,idx.all,fun j => (idx.ready j).setPorts s p,
    fun j i h => idx.home j i ((Component.belongs_setPorts s p).mp h),
    idx.frozen,idx.fees,idx.paid⟩

namespace Wiring
variable {P : Pieces B A} {s : A.Setting} {p : D → Source}

def setPorts (W : Wiring B A) (s : A.Setting) (p : D → Source) :
    Wiring B (A.setPorts s p) :=
  ⟨W.paths,W.vertices,W.inner,W.atVertices,W.onWalks,W.euler,W.left,W.right,W.faces⟩

def Pieces.setPorts (P : Pieces B A) (s : A.Setting) (p : D → Source) :
    Pieces B (A.setPorts s p) := fun j => (P j).setPorts s p

theorem Split.setPorts (split : W.Split P i) (s : A.Setting) (p : D → Source) :
    (W.setPorts s p).Split (Pieces.setPorts P s p) i :=
  ⟨split.edges,split.vertices,split.inner,split.left,split.right⟩

theorem Tagged.setPorts (tags : W.Tagged q) (s : A.Setting) (p : D → Source) :
    (W.setPorts s p).Tagged q := by
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun xs h x hx => ?_⟩
  · rw [Component.role_setPorts]; exact tags.left _ hx
  · rw [Component.role_setPorts]; exact tags.right _ hx
  · rw [Component.role_setPorts]; exact tags.inner _ h _ hx

theorem Unfrozen.setPorts {eligible chosen : Finset J} (h : Unfrozen B A eligible chosen)
    (s : A.Setting) (p : D → Source) : Unfrozen B (A.setPorts s p) eligible chosen := by
  intro j x e k
  rw [Component.role_setPorts] at k
  exact h _ _ e k

theorem Selected.records (h : Selected P i s) (frames : Frames P i q) (p : D → Source) :
    Records (Pieces.setPorts P s p) i q :=
  fun j => Component.recorded_setPorts (h j) (frames.chain j) (frames.lens j)

theorem view_setPorts (W : Wiring B A) (P : Pieces B A) (s : A.Setting) (p : D → Source) :
    (W.setPorts s p).view (Pieces.setPorts P s p) = W.view P := rfl

variable [DecidableEq J] [DecidableEq E] {pin : D → Option Int} {eligible : Finset J}

theorem Selected.cutOf (chosen : Selected P i s) (frames : Frames P i q)
    (split : W.Split P i) (ports : Ports q i) (tags : W.Tagged q) (idx : B.Indexed A q)
    (fu : Fresh i u) (fv : Fresh i v) (small : Small i)
    (unfrozen : Unfrozen B A eligible ((W.view P).additional i eligible))
    (rows : (A.setPorts s p).Indexed q) (full : (W.setPorts s p).Complete q pin)
    (prescribed : (W.setPorts s p).Prescribed (Pieces.setPorts P s p) q) :
    (A.setPorts s p).CutOf i :=
  (split.setPorts s p).of_records ports (tags.setPorts _ _) (idx.setPorts _ _) fu fv
    (chosen.records frames p) small rows full (unfrozen.setPorts _ _) prescribed

/-- Both the set C and the frozen record assignment arise in their
respective finite scans. For this choice it remains to construct and
check only the static arrangement of rows and prescriptions. -/
theorem Frames.scan [DecidableEq K] (frames : Frames P i q)
    (split : W.Split P i) (ports : Ports q i) (tags : W.Tagged q) (idx : B.Indexed A q)
    (fu : Fresh i u) (fv : Fresh i v) (small : Small i) (rows : A.Indexed q)
    (unfrozen : Unfrozen B A eligible ((W.view P).additional i eligible)) :
    (W.view P).additional i eligible ∈ MessageBounds.choices eligible ∧
    ∃ s ∈ A.settings rows.all, Selected P i s ∧
      ∀ (p : D → Source) (pin : D → Option Int), (A.setPorts s p).Indexed q →
        (W.setPorts s p).Complete q pin →
        (W.setPorts s p).Prescribed (Pieces.setPorts P s p) q →
        (A.setPorts s p).CutOf i := by
  obtain ⟨s,hs,chosen⟩ := frames.enumerated ports fu fv idx rows
  exact ⟨(W.view P).tested split.shows small eligible,s,hs,chosen,fun _ _ =>
    chosen.cutOf frames split ports tags idx fu fv small unfrozen⟩

end Wiring
end ConvexOrthogonal.Oracle
