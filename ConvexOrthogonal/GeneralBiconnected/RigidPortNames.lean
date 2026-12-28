import ConvexOrthogonal.GeneralBiconnected.RigidPositions

/-! §5.3. Give each unfrozen gadget its own local indices. The
auxiliary and the exposed vertices exhaust those indices. -/
namespace ConvexOrthogonal.Oracle.Component
open Position
variable {J K E : Type} {j : J} {m : Component (Position J) K E}

def LocalNames (j : J) : Component (Position J) K E → Prop
  | .frozen _ => True
  | .chain x => x.cells = Position.chain j
  | .lens x => x.cells = LensCells.fromPorts (Position.lens j) x.u x.v

def rim (m : Component (Position J) K E) :=
  m.exposedCorners .right ++ m.exposedCorners .left ++ m.auxiliary.flatten

theorem LocalNames.unique (h : m.LocalNames j) : m.rim.Nodup := by
  cases m with
  | frozen => exact List.nodup_nil
  | chain x =>
    change x.cells = Position.chain j at h
    change (x.cells.pairs.map (fun p => [p.1,p.2])).flatten.Nodup
    rw [h]
    simp [Position.chain,List.range_succ]
  | lens x =>
    change x.cells = LensCells.fromPorts (Position.lens j) x.u x.v at h
    simp only [rim,exposedCorners,auxiliary,h,LensCells.fromPorts]
    split_ifs <;>
      simp [Position.lens,LensCells.exposed,LensCells.artificial,LensCells.triples]

theorem LocalNames.local_cell (h : m.LocalNames j)
    {p} (hp : p ∈ m.rim ∨ p ∈ m.cells) : ∃ i, p = Position.cell j i := by
  cases m with
  | frozen => simp [rim,exposedCorners,auxiliary,cells] at hp
  | chain x =>
    change x.cells = Position.chain j at h
    simp [rim,exposedCorners,auxiliary,cells,h,Position.chain,ChainCells.left,ChainCells.right] at hp
    grind
  | lens x =>
    change x.cells = LensCells.fromPorts (Position.lens j) x.u x.v at h
    simp only [rim,exposedCorners,auxiliary,cells,h,LensCells.fromPorts] at hp
    split_ifs at hp <;>
      simp [Position.lens,LensCells.exposed,LensCells.artificial,LensCells.triples,
        LensCells.cells,LensCells.ends,LensCells.incoming,LensCells.outgoing] at hp <;> grind

theorem LocalNames.exposed (h : m.LocalNames j) (b : Bank)
    {p} (hp : p ∈ m.exposedCorners b) : ∃ i, p = Position.cell j i := by
  apply h.local_cell
  left
  apply List.mem_append_left
  cases b
  · exact List.mem_append_right _ hp
  exact List.mem_append_left _ hp

theorem LocalNames.stocked {A : Layout (Position J) K E}
    {u v : PoleSpec (Dart E)} {q : State u v}
    (h : m.LocalNames j) (fix : A.prescription = source q) : m.Stocked A := by
  intro t ht
  obtain ⟨i,rfl⟩ := h.local_cell (.inr ht)
  left
  rw [fix]
  rfl

theorem minimum {l} (a : l ∈ m.auxiliary) : 2 ≤ l.length := by
  cases m with
  | frozen => contradiction
  | chain =>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp a
    exact Nat.le_refl _
  | lens x =>
    change l ∈ x.cells.artificial at a
    generalize x.cells = c at a
    rcases c with ⟨w,o,z,k,x,y,(_|⟨u,v⟩),(_|⟨i,j⟩)⟩ <;>
      simp [LensCells.artificial,LensCells.triples] at a <;> grind

end ConvexOrthogonal.Oracle.Component
