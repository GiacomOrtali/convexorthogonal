import ConvexOrthogonal.GeneralBiconnected.OracleScan
import ConvexOrthogonal.SeriesParallel.Region
import ConvexOrthogonal.SeriesParallel.Projection

/-! §5.3, le:compatible-R-oracle. Separate the topology of one
arrangement from its network test. The cut and gluing conditions only
mention the local incidence records, ordinary internal faces, and the
effect of substitution on the two open walks. Neither condition uses
a flow, an optimum, or a dominance-table value. -/
namespace ConvexOrthogonal.Oracle
open PartialShape Common
variable {E D K : Type} {u v : PoleSpec (Dart E)} {q t : State u v}

/-- Recorded ports and types, without any condition on the summaries. -/
def Ports (q : State u v) (i : Item E) :=
  i.2.kind = q.kind ∧ i.2.MatchesAt i.2.right.start q.portU ∧
  i.2.MatchesAt i.2.left.start q.portV

/-- Domain on which cuts of real representations are required. -/
def Small (i : Item E) :=
  (i.2.kind.left = .O → caps i.2.L ≤ 3) ∧ (i.2.kind.right = .O → caps i.2.R ≤ 3)

theorem ports_of_state {i : Item E} (hs : i.2.HasState t) (hd : t.DominatesState q) :
    Ports q i := by
  rw [Ports,← hd.1,← hd.2.1,← hd.2.2.1]
  exact ⟨hs.1,hs.2.2.2⟩

theorem small_of_state {i : Item E} (hs : i.2.HasState t) (small : t.ThreeCapState) :
    Small i := by
  have one {k : PathType} {w : Word} {x : Summary} (hw : Admissible k w) (e : summary w = x)
      (cap : k = .O → ∃ z, Admissible .O z ∧ summary z = x ∧ caps z ≤ 3) :
      k = .O → caps w ≤ 3 := by
    rintro rfl
    obtain ⟨z,hz,eq,le⟩ := cap rfl
    exact Nat.le_trans (Compatibility.caps_mono hw.1 hz.1
      (by rw [eq, e]; exact Dominates.refl _ _)) le
  exact ⟨one i.2.left_ok hs.2.1 (by rw [hs.1]; exact small.1),
    one i.2.right_ok hs.2.2.1 (by rw [hs.1]; exact small.2)⟩

namespace Layout
variable (A : Layout D K E) (r : D → Option Letter) (z : K → Item E)

def leftWord := line r (actual z) (.inactive,A.left)
def rightWord := line r (actual z) (.inactive,A.right)

/-- Local conditions for cutting or assembling, before the two boundary
tests. The non-frozen gadget sectors form part of r. -/
def Records (s : Requests A.child) :=
  Positioned A.child s ∧ Supplies A.child s z ∧
  (∀ l ∈ A.vertices, SectorSum l r ∧ ∀ d ∈ l, (A.prescription d).Allows (r d)) ∧
  (∀ l ∈ A.inner, Join.Closed .I (line r (actual z) (.cycle .I,l))) ∧
  ∀ l ∈ A.inactive, line r (actual z) (.inactive,l) = []

def Corresponds (i : Item E) :=
  SameInContext (A.leftWord r z) i.2.L ∧ SameInContext (A.rightWord r z) i.2.R

/-- The outstanding gluing obligation for the arrangement. The
boundary checks here are only admissibility and the three-cap bound.
The output state and its dominance are derived below. -/
def Glues (A : Layout D K E) (q : State u v) (F : Region E) :=
  ∀ r z s, A.Records r z s →
    Chain.Bounded 3 q.kind.left (A.leftWord r z) →
    Chain.Bounded 3 q.kind.right (A.rightWord r z) →
    ∃ i, F.items i ∧ Ports q i ∧ A.Corresponds r z i ∧ Item.cost i = A.realizedCost r z

/-- The incidences read from a cut of i. The price can drop on
compressing a chain or on replacing a non-frozen child by a lens. -/
def CutOf (A : Layout D K E) (i : Item E) :=
  ∃ r z s, A.Records r z s ∧ A.Corresponds r z i ∧ A.realizedCost r z ≤ Item.cost i

variable {A r z} {F : Region E} {s : Requests A.child} {i : Item E}

private theorem linear {w v : Word} (h : SameInContext w v) (k : PathType) :
    summary w = summary v ∧ (Admissible k w ↔ Admissible k v) ∧ caps w = caps v := by
  simpa only [List.nil_append,List.append_nil] using h.linear [] [] k

theorem Checks.records (ok : A.Checks q r (actual z)) (pos : Positioned A.child s)
    (real : Supplies A.child s z) : A.Records r z s :=
  ⟨pos,real,ok.1,fun _ hl => ok.inner hl,
    fun l hl => ok.2 (.inactive,l) (by simp [rows,hl])⟩

theorem Records.checks (rec : A.Records r z s) (same : A.Corresponds r z i)
    (hs : i.2.HasState t) (hd : t.DominatesState q) : A.Checks q r (actual z) := by
  have eq := hs.1.trans hd.2.2.1
  refine ⟨rec.2.2.1,?_⟩
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · have e := linear same.1 q.kind.left
    refine ⟨e.2.1.mpr (by rw [← eq]; exact i.2.left_ok),?_⟩
    change Dominates q.kind.left (summary (A.leftWord r z)) q.L
    rw [e.1,hs.2.1,← hd.2.2.1]
    exact hd.2.2.2.1
  rcases List.mem_cons.mp ha with rfl | ha
  · have e := linear same.2 q.kind.right
    refine ⟨e.2.1.mpr (by rw [← eq]; exact i.2.right_ok),?_⟩
    change Dominates q.kind.right (summary (A.rightWord r z)) q.R
    rw [e.1,hs.2.2.1,← hd.2.2.1]
    exact hd.2.2.2.2
  rcases List.mem_append.mp ha with hm | hm
  · obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hm
    exact rec.2.2.2.1 _ hl
  · obtain ⟨_,hl,rfl⟩ := List.mem_map.mp hm
    exact rec.2.2.2.2 _ hl

theorem CutOf.attains (cut : A.CutOf i) (hs : i.2.HasState t) (hd : t.DominatesState q) :
    ∃ b, A.Attains q b ∧ b ≤ Item.cost i := by
  obtain ⟨r,z,s,rec,same,le⟩ := cut
  exact ⟨_,⟨r,z,s,rec.1,rec.2.1,rec.checks same hs hd,rfl⟩,le⟩

theorem Glues.restore (glue : A.Glues q F) (h : A.Indexed q)
    (ok : A.Checks q r (actual z)) (pos : Positioned A.child s)
    (real : Supplies A.child s z) :
    ∃ (i : Item E) (t : State u v), F.items i ∧ i.2.HasState t ∧ t.DominatesState q ∧
      t.ThreeCapState ∧ A.Corresponds r z i ∧ Item.cost i = A.realizedCost r z := by
  obtain ⟨hl,hr,t,dom,cap,tl,tr⟩ := ok.sides h
  obtain ⟨i,hi,ports,same,cost⟩ := glue r z s (ok.records pos real) hl hr
  refine ⟨i,t,hi,⟨ports.1.trans dom.2.2.1.symm,?_,?_,?_,?_⟩,dom,cap,same,cost⟩
  · exact (linear same.1 q.kind.left).1.symm.trans tl.symm
  · exact (linear same.2 q.kind.right).1.symm.trans tr.symm
  · rw [dom.1]; exact ports.2.1
  · rw [dom.2.1]; exact ports.2.2

theorem Glues.attains (glue : A.Glues q F) (h : A.Indexed q)
    {b : Nat} (att : A.Attains q b) :
    ∃ (i : Item E) (t : State u v), F.items i ∧ i.2.HasState t ∧
      t.DominatesState q ∧ t.ThreeCapState ∧ Item.cost i = b := by
  obtain ⟨r,z,s,pos,real,ok,rfl⟩ := att
  obtain ⟨i,t,hi,ht,dom,cap,_,cost⟩ := glue.restore h ok pos real
  exact ⟨i,t,hi,ht,dom,cap,cost⟩

end Layout
end ConvexOrthogonal.Oracle
