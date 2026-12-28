import ConvexOrthogonal.SeriesParallel.Queries

/-! §§4.5, 5.6. Recover the aggregate complement lookups from the
ordinary state tables. No query-dependent shape is built into the
family of partial representations. With just one dart outside a pole
its sector can be split again in any way giving the required sum. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table
variable {E : Type} {G : Plane E} {d : Dart E} {r : Removal G d}
  {u v : PoleSpec (Dart E)} {a : Split} {p : PartialShape r.graph}

/-- Identifying the two remaining vertex blocks with the pole specifications. -/
def Located (r : Removal G d) (u v : PoleSpec (Dart E)) :=
  (r.R.start :: r.ur).Perm u.inside ∧ (r.L.start :: r.vr).Perm v.inside ∧
  u.outside = [d.twin] ∧ v.outside = [d]

theorem has_state (loc : r.Located u v) (hp : r.Compatible a p) :
    ∃ t : State u v, p.HasState t := by
  apply (p.exists_state u v).mpr
  have lu := sectorSize_bounds a.uo
  have li := sectorSize_bounds a.ui
  have rv := sectorSize_bounds a.vi
  have ro := sectorSize_bounds a.vo
  have hu : 2 ≤ a.u := by unfold Split.u; omega
  have hv : 2 ≤ a.v := by unfold Split.v; omega
  unfold PartialShape.alphaU PartialShape.alphaV
  rw [hp.1,hp.2.1,hp.2.2.2.1,hp.2.2.2.2,loc.2.2.1,loc.2.2.2]
  exact ⟨⟨⟨_,⟨rfl,[],_,by simp [graph],List.append_nil _⟩,loc.1⟩,hu⟩,
    ⟨⟨_,⟨rfl,[],_,by simp [graph],List.append_nil _⟩,loc.2.1⟩,hv⟩⟩

/-- All shapes with the distinguished cut, including those for which
the requested summaries or prescribed splits fail. -/
def complements (P : Plane E → Prop) (d : Dart E) (z : Item E) :=
  ∃ G, P G ∧ ∃ (r : Removal G d) (p : PartialShape r.graph),
      p.left = r.L ∧ p.right = r.R ∧ (⟨_,p⟩ : Item E) = z

def lookup [DecidableEq E] (three : Bool) (C : State u v → Cost) : State u v → Cost :=
  if three then Enumeration.relax C else C

theorem lookup_below [DecidableEq E] {three : Bool} {P : Item E → Prop}
    {q : State u v} {b : Nat} :
    Below (lookup three (Item.table P) q) b ↔
      ∃ z t, P z ∧ z.2.HasState t ∧ Relates three t q ∧ Item.cost z ≤ b := by
  cases three with
  | false =>
    change Below (exactCost _ _ q) b ↔ _
    rw [exact_below]
    constructor
    · exact fun ⟨z,⟨hp,hs⟩,le⟩ => ⟨z,q,hp,hs,rfl,le⟩
    · rintro ⟨z,t,hp,hs,eq,le⟩
      have he : t = q := eq
      exact ⟨z,⟨hp,he ▸ hs⟩,le⟩
  | true =>
    simp only [lookup,ite_true,Enumeration.relax_correct,State.dominanceTable,dominance_below]
    constructor
    · rintro ⟨t,ht,hb⟩
      obtain ⟨z,⟨hp,hs⟩,le⟩ := exact_below.mp hb
      exact ⟨z,t,hp,hs,ht,le⟩
    · rintro ⟨z,t,hp,hs,ht,le⟩
      exact ⟨t,ht,exact_below.mpr ⟨z,⟨hp,hs⟩,le⟩⟩

private theorem angles {t : State u v} (hl : p.left = r.L) (hr : p.right = r.R)
    (ht : p.HasState t) :
    (t.portU.alpha : Int) = p.angle r.R.start ∧ (t.portV.alpha : Int) = p.angle r.L.start := by
  rw [← hl,← hr]
  exact ⟨ht.2.2.2.1.spec.2.2,ht.2.2.2.2.spec.2.2⟩

private theorem requests {k : Key} {t : State u v} (ht : p.HasState t)
    (hp : r.Compatible a p) (three : Bool) :
    (∃ y, Request three (r.otherSides p.shape) y ∧ key y = k) ↔
      ∃ q, Relates three t q ∧ (q.L,q.R) = k ∧ (three = true → q.ThreeCapState) := by
  apply request_states (ht.1.symm.trans hp.2.2.1) (r.complement_valid hp)
  · rw [← ht.2.1,PartialShape.L,hp.1]
    rfl
  · rw [← ht.2.2.1,PartialShape.R,hp.2.1]
    rfl

variable [DecidableEq E] {P : Plane E → Prop}

theorem projection (loc : ∀ G, P G → ∀ r : Removal G d, r.Located u v) (three : Bool) :
    project three (lookup (u := u) (v := v) three (Item.table (complements P d))) =
      aggregated P three d := by
  funext a k
  apply Table.ext
  intro b
  rw [project_iff,aggregated_iff]
  constructor
  · rintro ⟨q,hq,hb⟩
    obtain ⟨hk,hu,hv,eq,hc⟩ := allowed_iff.mp hq
    obtain ⟨z,t,⟨G,hG,r,p,hl,hr,rfl⟩,ht,hrel,le⟩ := lookup_below.mp hb
    obtain ⟨pu,pv,kind,_⟩ := hrel.dominates
    obtain ⟨mu,mv⟩ := angles hl hr ht
    have hp : r.Compatible a p :=
      ⟨hl,hr,ht.1.trans (kind.trans hk),mu.symm.trans (pu.symm ▸ hu),
        mv.symm.trans (pv.symm ▸ hv)⟩
    have hy := (requests ht hp three).mpr ⟨q,hrel,eq,hc⟩
    exact ⟨G,hG,r,exact_below.mpr ⟨p,⟨hp,hy⟩,le⟩⟩
  · rintro ⟨G,hG,r,hb⟩
    obtain ⟨p,⟨hp,hy⟩,le⟩ := exact_below.mp hb
    obtain ⟨t,ht⟩ := has_state (loc G hG r) hp
    obtain ⟨q,hrel,eq,hc⟩ := (requests ht hp three).mp hy
    obtain ⟨mu,mv⟩ := angles hp.1 hp.2.1 ht
    obtain ⟨pu,pv,kind,_⟩ := hrel.dominates
    refine ⟨q,allowed_iff.mpr ⟨kind.symm.trans (ht.1.symm.trans hp.2.2.1),?_,?_,eq,hc⟩,
      lookup_below.mpr ⟨⟨_,p⟩,t,⟨G,hG,r,p,hp.1,hp.2.1,rfl⟩,ht,hrel,le⟩⟩
    · rw [← pu,mu,hp.2.2.2.1]
    · rw [← pv,mv,hp.2.2.2.2]

end ConvexOrthogonal.Plane.Removal
