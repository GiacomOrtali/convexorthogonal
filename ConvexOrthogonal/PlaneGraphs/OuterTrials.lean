import ConvexOrthogonal.PlaneGraphs.Size
import ConvexOrthogonal.PlaneGraphs.Correctness

/-!
# §3.4, co:14. Changing the outer face

The rotation system is supplied together with its facial walks. Choice of
the outer walk does not change the vertex rotations. The input need not have
any preferred orientation. We orient the edges anew for *each* call to th:1
and undo these changes when returning a representation.
-/
namespace ConvexOrthogonal
variable {E : Type}

namespace Dart
def switch (p : E → Bool) (d : Dart E) : Dart E := (d.1, d.2 ^^ p d.1)

@[simp] theorem switch_twice (p : E → Bool) (d : Dart E) :
    switch p (switch p d) = d := by
  rcases d with ⟨e,b⟩
  simp [switch]

end Dart

namespace Shape
def switch (s : Shape E) (p : E → Bool) : Shape E :=
  ⟨s.sector ∘ Dart.switch p, fun e => if p e then bar (s.bends e) else s.bends e⟩

@[simp] theorem switch_twice (s : Shape E) (p : E → Bool) :
    (s.switch p).switch p = s := by
  cases s
  unfold switch
  congr 1
  · funext d
    simp
  · funext e
    cases hp : p e <;> simp [hp]

theorem switch_chunk (s : Shape E) (p : E → Bool) (d : Dart E) :
    (s.switch p).chunk (Dart.switch p d) = s.chunk d := by
  rcases d with ⟨e,b⟩
  cases b <;> cases hp : p e <;> simp [chunk, turns, switch, Dart.switch, hp]

@[simp] theorem switch_boundary (s : Shape E) (p : E → Bool) (l : List (Dart E)) :
    (s.switch p).boundary (l.map (Dart.switch p)) = s.boundary l := by
  simp [boundary, List.flatMap_map, switch_chunk]

end Shape

namespace Plane
variable {G : Plane E}

/-- The non-bridge condition used here. -/
def SeparateSides (G : Plane E) : Prop :=
  ∀ l ∈ G.outer :: G.inner, ∀ e : E, (e,false) ∈ l → (e,true) ∉ l

def switch (G : Plane E) (p : E → Bool) : Plane E :=
  ⟨G.edges, G.vertices.map (List.map (Dart.switch p)),
    G.inner.map (List.map (Dart.switch p)), G.outer.map (Dart.switch p)⟩

private theorem switch_darts (es : List E) (p : E → Bool) :
    ((darts es).map (Dart.switch p)).Perm (darts es) := by
  induction es with
  | nil => exact .nil
  | cons e es ih =>
    change ([(Dart.switch p (e,false)),(Dart.switch p (e,true))] ++ _).Perm
      ([(e,false),(e,true)] ++ darts es)
    refine List.Perm.append ?_ ih
    cases hp : p e
    · simp [Dart.switch, hp]
    · simpa [Dart.switch, hp] using List.Perm.swap (e,false) (e,true) []

theorem Partitions.switch (h : G.Partitions) (p : E → Bool) : (G.switch p).Partitions := by
  refine ⟨h.unique, ?_, ?_⟩
  · rw [Plane.switch]
    dsimp only
    rw [← List.map_flatten]
    exact (h.vertices.map _).trans (switch_darts _ _)
  · change ((List.map (List.map (Dart.switch p)) (G.outer :: G.inner)).flatten).Perm _
    rw [← List.map_flatten]
    exact (h.walks.map _).trans (switch_darts _ _)

@[simp] theorem switch_cost (G : Plane E) (p : E → Bool) (s : Shape E) :
    (G.switch p).cost (s.switch p) = G.cost s := by
  unfold cost
  congr 1
  apply List.map_inj_left.mpr
  intro e _
  cases hp : p e <;> simp [Shape.switch, hp]

theorem convex_faces (G : Plane E) (s : Shape E) (test : Bool) :
    G.Convex s test ↔
      (∀ l ∈ G.vertices, SectorSum l s.sector) ∧
      PathType.O.faceWord (s.boundary G.outer) test ∧
      ∀ l ∈ G.inner, PathType.I.faceWord (s.boundary l) test := by
  simp [Convex, faces]

@[simp] theorem switch_convex (G : Plane E) (p : E → Bool) (s : Shape E) (test : Bool) :
    (G.switch p).Convex (s.switch p) test ↔ G.Convex s test := by
  have eq (l : List (Dart E)) :
      SectorSum (l.map (Dart.switch p)) (s.switch p).sector ↔ SectorSum l s.sector := by
    simp [SectorSum, Shape.switch, Function.comp_def]
  simp [convex_faces, switch, eq]

variable [DecidableEq E] {l : List (Dart E)}

/-- Erase one occurrence, so that the number of faces stays fixed. -/
def atFace (G : Plane E) (l : List (Dart E)) : Plane E :=
  {G with outer := l, inner := (G.outer :: G.inner).erase l}

def flipAt (l : List (Dart E)) (e : E) : Bool := decide ((e,false) ∈ l)

def trial (G : Plane E) (l : List (Dart E)) : Plane E :=
  (G.atFace l).switch (flipAt l)

theorem Partitions.atFace (h : G.Partitions) (hl : l ∈ G.outer :: G.inner) :
    (G.atFace l).Partitions :=
  ⟨h.unique,h.vertices,(List.perm_cons_erase hl).symm.flatten.trans h.walks⟩

theorem FollowsRotation.atFace (h : G.FollowsRotation) (hl : l ∈ G.outer :: G.inner) :
    (G.atFace l).FollowsRotation :=
  fun q hq => h q ((List.perm_cons_erase hl).mem_iff.mpr hq)

theorem trial_incidences (h : G.Partitions) (deg : ∀ v ∈ G.vertices, 2 ≤ v.length)
    (sep : G.SeparateSides) (hl : l ∈ G.outer :: G.inner) : (G.trial l).Incidences := by
  apply ((h.atFace hl).switch _).incidences
  · simpa [switch, atFace] using deg
  · intro e _ he
    obtain ⟨⟨d,b⟩,hd,hb⟩ := List.mem_map.mp he
    change (d, b ^^ flipAt l d) = (e,false) at hb
    obtain ⟨rfl,hb⟩ := Prod.mk.inj hb
    cases b
    · exact (show (d,false) ∉ l by simpa [flipAt] using hb) hd
    · exact sep l hl d (by simpa [flipAt] using hb) hd

/-- Uniform instance size as the outer face changes. -/
theorem trial_size (h : G.Partitions) (deg : ∀ v ∈ G.vertices, v.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1)
    (hl : l ∈ G.outer :: G.inner) :
    let n := G.vertices.length
    let L := (G.trial l).subdivision
    L.nodes ≤ 37*n + 2 ∧ L.arcs ≤ 96*n ∧ L.gamma ≤ 20*n ∧ L.positiveSupply ≤ 48*n + 4 := by
  have hv : (G.trial l).vertices.length = G.vertices.length := by simp [trial,switch,atFace]
  have hi : (G.trial l).inner.length = G.inner.length := by
    simpa [trial,switch,atFace] using (List.perm_cons_erase hl).length_eq.symm
  rw [← hv]
  apply network_size ((h.atFace hl).switch _)
  · simpa [switch,atFace] using deg
  · change (G.trial l).vertices.length + (G.trial l).inner.length = G.edges.length + 1
    rw [hv,hi,euler]

/-- Equality of budget thresholds on the original labels and the
orientation required for the fixed-embedding flow theorem. -/
theorem trial_budget (h : G.Partitions) (deg : ∀ v ∈ G.vertices, 2 ≤ v.length)
    (sep : G.SeparateSides) (hl : l ∈ G.outer :: G.inner) (test : Bool) (k : Int) :
    (∃ f, (G.trial l).subdivision.Feasible f test ∧ (G.trial l).subdivision.cost f ≤ k) ↔
      ∃ s, (G.atFace l).Convex s test ∧ (G.cost s : Int) ≤ k := by
  rw [th_1_budget_for (trial_incidences h deg sep hl)]
  constructor
  · rintro ⟨s,hs,hle⟩
    refine ⟨s.switch (flipAt l), ?_, ?_⟩
    · rw [← switch_convex _ (flipAt l),Shape.switch_twice]
      exact hs
    · change ((G.atFace l).cost _ : Int) ≤ k
      rw [← switch_cost _ (flipAt l),Shape.switch_twice]
      exact hle
  · rintro ⟨s,hs,hle⟩
    exact ⟨s.switch (flipAt l), (switch_convex _ _ _ _).mpr hs,
      by rw [trial,switch_cost]; exact hle⟩

end Plane
end ConvexOrthogonal
