import ConvexOrthogonal.GeneralBiconnected.RigidTails

/-! §5.3. Local vertex rows. A chain contributes only its entering
sector. A lens with no stem at this end contributes one further
corner of size one. The remaining sector labels, if any, are exactly
those of the frozen record. -/
namespace ConvexOrthogonal
namespace Oracle
open Angles
variable {E D K J : Type} {A : Layout D K E} {s : A.Setting}
  {u v : PoleSpec (Dart E)} {q : State u v}

def LensCells.exposed (w : D) (stem : Option (D × D)) :=
  if stem.isSome then [] else [w]

def Component.exposedCorners : Component D K E → Bank → List D
  | .lens x,.left => LensCells.exposed x.cells.z x.cells.V
  | .lens x,.right => LensCells.exposed x.cells.w x.cells.U
  | _,_ => []

def Bundle.visible (B : Bundle J D K E) (x : J × Bank) :=
  B.before x :: (B.model x.1).exposedCorners x.2

private theorem pole_inside (a : PortRecord u) (one : u.inside.length = 1) :
    a.insideSectors = [] := by
  simp [PortRecord.insideSectors,a.block_perm.length_eq,one]

private theorem pole_lens (a : PortRecord u) (outside : 2 ≤ u.outside.length)
    {w : D} {stem : Option (D × D)} (deg : u.inside.length = LensCells.degree stem)
    {pin : D → Option Int} (ok : ∀ t ∈ LensCells.exposed w stem, pin t = some 1) :
    a.insideSectors.map (fun n : Nat => (Sum.inr n : Signal D)) =
      (LensCells.exposed w stem).map (name pin) := by
  cases stem with
  | some _ => rw [pole_inside a deg]; rfl
  | none =>
    have two : u.inside.length = 2 := deg
    obtain ⟨len,ones⟩ := (Lens.forced_sectors a outside).2.2 two
    have ne : a.sectors ≠ [] := List.length_pos_iff.mp (by rw [a.sizes.trans len]; decide)
    obtain ⟨n,ns,e⟩ := List.exists_cons_of_ne_nil ne
    have one := ones n (by rw [e]; exact List.mem_cons_self)
    have ps := ok w List.mem_cons_self
    simp [PortRecord.insideSectors,a.block_perm.length_eq,two,e,one,LensCells.exposed,name,ps]

variable [DecidableEq E]

private theorem pole_frozen {p : PoleSpec (Dart E)} (a : PortRecord p)
    (read : a.sectors = (Angles.next a.order).map (A.valuation q s)) :
    a.insideSectors.map (fun n : Nat => (Sum.inr n : Signal D)) =
      (a.block.drop 1).map (A.stamp q s) := by
  obtain ⟨d,ds,e⟩ := List.exists_cons_of_ne_nil (show a.block ≠ [] from
    fun t => p.inside_ne (a.block_perm.symm.trans (List.Perm.of_eq t)).eq_nil)
  rw [Angles.inside read e,e,List.map_map]
  rfl

theorem Component.inner_labels (m : Component D K E) (b : Bank)
    (fill : A.Filled q s) (all : ∀ k, k ∈ A.keys) (p : D → Prescriptions.Source)
    {pin : D → Option Int} (ok : ∀ t ∈ m.exposedCorners b, pin t = some 1) :
    (m.inner (A.update s p []) b).map (fun n : Nat => (Sum.inr n : Signal D)) =
      (m.exposedCorners b).map (name pin) ++ (m.tailKeys A s b).map (A.stamp q s) := by
  cases m with
  | frozen k =>
    obtain ⟨a,c⟩ := (fill.values all).2.2 k
    cases b
    · exact pole_frozen (A:=A) (s:=s) (q:=q) (s k).2 c
    exact pole_frozen (A:=A) (s:=s) (q:=q) (s k).1 a
  | chain x =>
    obtain ⟨a,c⟩ := x.ports
    cases b
    · rw [inner,pole_inside x.portV (by rw [c]; rfl)]; rfl
    rw [inner,pole_inside x.portU (by rw [a]; rfl)]; rfl
  | lens x =>
    cases b
    · simp only [inner,tailKeys,List.map_nil,List.append_nil]
      exact pole_lens x.portV (by rw [← x.iv.outside.length_eq]; exact x.hv) x.dv ok
    simp only [inner,tailKeys,List.map_nil,List.append_nil]
    exact pole_lens x.portU (by rw [← x.iu.outside.length_eq]; exact x.hu) x.du ok

end Oracle

namespace SPQR.Mixed.Template.Prepared
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}
  [DecidableEq T.cells] [DecidableEq E]

theorem exposed_pin (h : T.Prepared L d q) (s : T.layout.Setting)
    {j : J} (mem : j ∈ T.bundle.keys) {b : Bank} {t : T.cells}
    (m : t ∈ (T.bundle.model j).exposedCorners b) (vtx : t ∈ T.layout.vertices.flatten) :
    h.signals s t = some 1 := by
  have yes : t ∈ T.bundle.cells ∧ t ∈ T.bundle.quadrilaterals := by
    refine ⟨List.mem_flatMap.mpr ⟨j,mem,?_⟩,List.mem_flatMap.mpr ⟨j,mem,?_⟩⟩ <;>
      cases eq : T.bundle.model j <;> cases b <;>
      simp [eq,Component.exposedCorners,LensCells.exposed,Component.cells,LensCells.inner,
        LensCells.cells] at m ⊢ <;> simp [m.2]
  have e := h.faces.enforce_keep s h.rows yes.1
  have keep : ((h.baseEntry s).prescription t).corner ≠ none := by
    change (T.wiring.enforce q s t).corner ≠ none
    rw [e]
    rcases h.gadgets _ yes.1 with src | ⟨_,_,_,src⟩ <;> rw [src] <;> decide
  have old := (h.uniform_keep s keep).trans e
  rcases h.gadgets _ yes.1 with src | ⟨_,_,_,src⟩ <;>
    simp only [signals,Bundle.pin,Layout.update,Layout.setPorts,vtx,↓reduceIte,old,src,
      yes.2]
  rfl

end SPQR.Mixed.Template.Prepared
end ConvexOrthogonal

