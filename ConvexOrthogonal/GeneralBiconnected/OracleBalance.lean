import ConvexOrthogonal.GeneralBiconnected.OracleNetwork

/-! §5.3.3, sec:oracle-correctness. Preserve integral capacities and
balance at every vertex, corner and collector of a choice. -/
namespace ConvexOrthogonal.Common.Choice.Index
open Flow Prescriptions
variable {D V C F : Type} {G : Choice D} (I : G.Index V C F)

def Allowed (a : C → Angular) : Prop :=
  (∀ c, (source G.p (I.slot c)).Arc (I.degree c) (a c)) ∧
  ∀ c, (I.rule (I.face c)).mask → a c = ⟨0,0⟩

def rotation (a : C → Angular) (c : C) := base G.p (I.slot c) + (a c).net

def AtVertices (a : C → Angular) :=
  ∀ v, ((I.corners v).map (Angular.net ∘ a)).sum = Prescriptions.supply (I.vertex v) G.p

theorem fixed_zero {a : C → Angular} (h : I.Allowed a) (c : C)
    (e : I.owner c = none) : a c = ⟨0,0⟩ := by
  obtain ⟨x,hx⟩ := (I.fixed _).mp e
  exact (h.1 c).2 (by rw [hx]; intro h; contradiction)

variable [DecidableEq C]

theorem bounds_iff (a : C → Angular) (p z : C → Int) :
    Bounds I.cap (assign a p z) ↔ I.Allowed a ∧
      ∀ c, I.Memory (I.face c) c (p c) ∧ 0 ≤ z c ∧ z c ≤ 2 := by
  constructor
  · intro h
    have pos (c) : 0 ≤ (a c).forward ∧ (a c).forward ≤ if I.Free c then 1 else 0 := h (.inl c)
    have neg (c) : 0 ≤ (a c).reverse ∧ (a c).reverse ≤
        if I.Free c ∧ I.degree c = 2 then 1 else 0 := h (.inr (.inl c))
    have off (c) (no : ¬ I.Free c) : a c = ⟨0,0⟩ := by
      have pf := pos c
      have pr := neg c
      rw [ite_eq_right no] at pf
      rw [ite_eq_right (fun k => no k.1)] at pr
      exact show a c = ⟨_,_⟩ from by
        cases e : a c with
        | mk x y =>
          rw [e] at pf pr
          simp only at pf pr
          congr 1 <;> omega
    refine ⟨⟨fun c => ⟨?_,fun no => off c (fun k => no k.1)⟩,
      fun c mask => off c (fun k => k.2 mask)⟩,fun c => ⟨?_,h (.inr (.inr (.inr c)))⟩⟩
    · have pf := pos c
      have pr := neg c
      refine ⟨⟨pf.1,?_⟩,⟨pr.1,?_⟩,fun no => ?_⟩
      · split at pf <;> omega
      · split at pr <;> omega
      · rw [ite_eq_right (fun k => no k.2)] at pr; omega
    · have hp : 0 ≤ p c ∧ p c ≤ if I.broken (I.face c) c then 0 else 1 :=
        h (.inr (.inr (.inl c)))
      unfold Memory Bit
      split at hp
      · omega
      · rename_i no
        exact ⟨hp,fun hb => (no hb).elim⟩
  · rintro ⟨ha,hp⟩ e
    have off (c) (no : ¬ I.Free c) : a c = ⟨0,0⟩ := by
      by_cases hm : (I.rule (I.face c)).mask
      · exact ha.2 c hm
      · exact (ha.1 c).2 (fun hc => no ⟨hc,hm⟩)
    rcases e with c | c | c | c
    · change 0 ≤ (a c).forward ∧ (a c).forward ≤ if I.Free c then 1 else 0
      split
      · exact (ha.1 c).1.1
      · rename_i no; rw [off c no]; exact ⟨le_rfl,le_rfl⟩
    · change 0 ≤ (a c).reverse ∧ (a c).reverse ≤ if I.Free c ∧ I.degree c = 2 then 1 else 0
      split
      · exact (ha.1 c).1.2.1
      · rename_i no
        by_cases h : I.Free c
        · rw [(ha.1 c).1.2.2 (fun eq => no ⟨h,eq⟩)]
          exact ⟨le_rfl,le_rfl⟩
        · rw [off c h]; exact ⟨le_rfl,le_rfl⟩
    · change 0 ≤ p c ∧ p c ≤ if I.broken (I.face c) c then 0 else 1
      split
      · rename_i cut; rw [(hp c).1.2 cut]; exact ⟨le_rfl,le_rfl⟩
      · exact (hp c).1.1
    · exact (hp c).2

theorem nonnegative_capacity (e : Arc C) : 0 ≤ I.cap e := by
  rcases e with c | c | c | c <;> simp only [cap,Sum.elim_inl,Sum.elim_inr] <;>
    first | decide | split_ifs <;> decide

theorem nonnegative_cost (e : Arc C) : 0 ≤ I.net.cost e := by
  rcases e with c | c | c | c
  · exact le_rfl
  · change (0 : ℝ) ≤ if c ∈ I.paid then 1 else 0
    split <;> simp
  · exact le_rfl
  · exact le_rfl

variable [DecidableEq V] [DecidableEq F] [Fintype C]

private theorem bal_corner (a : C → Angular) (p z : C → Int) (c : C) :
    I.net.div (assign a p z) (corner c) = I.supply (corner c) ↔
      (I.ty c).signed (I.rotation a c) + (p c + I.firstBit (I.face c) c) =
        (p (I.next c) + I.lastBit (I.face c) c) + z c := by
  rw [I.div_corner]
  change _ = base G.p (I.slot c) + (I.ty c).signed
    (I.firstBit (I.face c) c - I.lastBit (I.face c) c) ↔ _
  cases I.ty c <;> simp [PathType.signed,rotation] <;> omega

private theorem bal_collector (a : C → Angular) (p z : C → Int) (q : F) :
    I.net.div (assign a p z) (collector q) = I.supply (collector q) ↔
      ((I.boundary q).map z).sum = (I.rule q).total := by
  rw [I.div_collector]
  change _ = -(I.rule q).ty.signed (I.rule q).total ↔ _
  cases (I.rule q).ty <;> simp [PathType.signed]

theorem network_iff (a : C → Angular) (p z : C → Int) :
    I.net.Feasible I.cap I.supply (assign a p z) ↔
      I.Allowed a ∧ I.AtVertices a ∧ ∀ q, I.Local (I.rotation a) p z q := by
  rw [Network.Feasible,I.bounds_iff]
  constructor
  · rintro ⟨⟨ha,hp⟩,bal⟩
    refine ⟨ha,fun v => ?_,fun q => ⟨?_,(I.bal_collector a p z q).mp (bal _)⟩⟩
    · rw [← I.div_vertex a p z]
      exact bal _
    · intro c hc
      rw [← (I.on_face _ _).mp hc]
      exact ⟨(hp c).1,(hp c).2.1,(hp c).2.2,(I.bal_corner a p z c).mp (bal _)⟩
  · rintro ⟨ha,hv,hq⟩
    have one (c) := (hq (I.face c)).1 c ((I.on_face _ _).mpr rfl)
    refine ⟨⟨ha,fun c => ⟨(one c).1,(one c).2.1,(one c).2.2.1⟩⟩,?_⟩
    rintro (v|c|q)
    · cases v with
      | none => exact I.div_dummy a p z (I.fixed_zero ha)
      | some v => exact (I.div_vertex a p z v).trans (hv v)
    · exact (I.bal_corner a p z c).mpr (one c).2.2.2
    · exact (I.bal_collector a p z q).mpr (hq q).2

end ConvexOrthogonal.Common.Choice.Index
