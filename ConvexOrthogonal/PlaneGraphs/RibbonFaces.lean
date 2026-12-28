import ConvexOrthogonal.PlaneGraphs.Ribbon

/-!
# Faces of the incidence network (§3.4)

With one angular edge per corner, the regions on the collector side
are triangles. There is also one hexagon straddling each old edge.
Both descriptions follow by tracing the dart permutations.
-/

namespace ConvexOrthogonal.Layout.Index.Ribbon
open Flow
variable {D V C F : Type} {G : Layout D} {I : G.Index V C F} (R : I.Ribbon)

def region : Half C → R.Edge ⊕ C
  | (.fromV,c) | (.along,c) => .inl (R.edge c)
  | (.toV,c) => .inl (R.edge (R.σ.symm c))
  | (.against,c) | (.toF,c) => .inr c
  | (.fromF,c) => .inr (I.next.symm c)

def first : R.Edge ⊕ C → Half C
  | .inl e => (.fromV,e.val)
  | .inr c => (.against,c)

theorem region_first (x : R.Edge ⊕ C) : R.region (R.first x) = x := by
  cases x <;> simp [first,region]

theorem region_turn (x : Half C) : R.region ((R.turn ∘ across) x) = R.region x := by
  obtain ⟨t,c⟩ := x
  cases t <;> simp [region,across,turn]
  exact R.edge_partner c

theorem hexagon_half (c : C) :
    Orbit (R.turn ∘ across) (.fromV,c) (.fromV,R.partner c) := by
  let ψ := R.turn ∘ across
  exact (Orbit.step (σ := ψ) (.fromV,c)).trans ((Orbit.step (σ := ψ) (.along,c)).trans
    (Orbit.step (σ := ψ) (.toV,I.next c)))

theorem hexagon (c : C) :
    Orbit (R.turn ∘ across) (.fromV,c) (R.first (.inl (R.edge c))) := by
  simp only [first]
  rcases R.edge_cases c with h | h <;> rw [h]
  · exact .refl _
  · exact R.hexagon_half c

theorem along_face (x : Half C) : Orbit (R.turn ∘ across) x (R.first (R.region x)) := by
  obtain ⟨t,c⟩ := x
  let ψ := R.turn ∘ across
  cases t with
  | fromV => exact R.hexagon c
  | along => exact (Orbit.step (σ := ψ) (.fromV,c)).symm.trans (R.hexagon c)
  | toV => exact (Orbit.step (σ := ψ) (.toV,c)).trans (R.hexagon _)
  | against => exact .refl _
  | toF => exact (Orbit.step (σ := ψ) (.against,c)).symm
  | fromF => exact Orbit.step (σ := ψ) (.fromF,c)

theorem region_orbit (x y : Half C) :
    R.region x = R.region y ↔ Orbit (R.turn ∘ across) x y := by
  constructor
  · intro h
    have o := R.along_face x
    rw [h] at o
    exact o.trans (R.along_face y).symm
  · exact fun h => h.invariant _ R.region_turn

variable (I) [DecidableEq C]

private theorem arc_half (e : Arc C) :
    ∃ d, tail I d = I.net.src e ∧ tail I (across d) = I.net.dst e := by
  rcases e with c | c | c | c
  · exact ⟨(.fromV,c),rfl,rfl⟩
  · exact ⟨(.toV,c),rfl,rfl⟩
  · by_cases h : I.ty c = .I
    · exact ⟨(.along,I.next.symm c),by simp [net,Network.combine,oriented,link,h,tail],
        by simp [net,Network.combine,oriented,link,h,tail,across]⟩
    · exact ⟨(.against,I.next.symm c),by simp [net,Network.combine,oriented,link,h,tail],
        by simp [net,Network.combine,oriented,link,h,tail,across]⟩
  · by_cases h : I.ty c = .I
    · exact ⟨(.toF,c),by simp [net,Network.combine,oriented,link,h,tail],
        by simp [net,Network.combine,oriented,link,h,tail,across]⟩
    · exact ⟨(.fromF,c),by simp [net,Network.combine,oriented,link,h,tail],
        by simp [net,Network.combine,oriented,link,h,tail,across]⟩

private theorem half_adjacent (x : Half C) :
    I.net.Adjacent (tail I x) (tail I (across x)) := by
  obtain ⟨t,c⟩ := x
  have mem : I.net.Adjacent (corner c) (corner (I.next c)) := by
    refine ⟨.inr (.inr (.inl (I.next c))),?_⟩
    by_cases h : I.ty (I.next c) = .I <;> simp [net,Network.combine,oriented,link,h]
  have rad : I.net.Adjacent (corner c) (collector (I.face c)) := by
    refine ⟨.inr (.inr (.inr c)),?_⟩
    by_cases h : I.ty c = .I <;> simp [net,Network.combine,oriented,link,h]
  cases t with
  | fromV => exact ⟨.inl c, .inl ⟨rfl,rfl⟩⟩
  | toV => exact ⟨.inl c, .inr ⟨rfl,rfl⟩⟩
  | along => exact mem
  | against => exact mem.symm
  | toF => exact rad
  | fromF => exact rad.symm

theorem support (x y : Node V C F) :
    I.net.Adjacent x y ↔ ∃ d, tail I d = x ∧ tail I (across d) = y := by
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨d,u,v⟩ := arc_half I a
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨d,u,v⟩
    · exact ⟨across d,v,by rw [across_twice d,u]⟩
  · rintro ⟨d,rfl,rfl⟩
    exact half_adjacent I d

variable {I} [Fintype V] [Fintype C] [Fintype F]

noncomputable def rotationMap (rot : I.Ribbon)
    (euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card C + 4) :
    I.net.RotationMap (Half C) (rot.Edge ⊕ C) := by
  refine {
    turn := rot.turn
    twin := across
    involutive := across_twice
    no_fixed := across_ne
    tail := tail I
    face := rot.region
    vertices := fun x => ⟨_,rot.tail_start x⟩
    regions := fun x => ⟨_,rot.region_first x⟩
    vertex_orbit := rot.turn_orbit
    face_orbit := rot.region_orbit
    support := support I
    euler := ?_
  }
  simp only [Node,Half,Fintype.card_sum,Fintype.card_prod,end_count]
  have := rot.edge_count
  omega

theorem spherical (conn : ∀ x y, I.net.Joined x y)
    (euler : 2 * Fintype.card V + 2 * Fintype.card F = Fintype.card C + 4)
    (rot : I.Ribbon) : I.net.Spherical :=
  ⟨conn,_,_,_,_,⟨rot.rotationMap euler⟩⟩

end ConvexOrthogonal.Layout.Index.Ribbon
