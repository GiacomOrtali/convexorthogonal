import ConvexOrthogonal.SeriesParallel.SameCut
import ConvexOrthogonal.SeriesParallel.BothOrders

/-! §4.5. The remaining coverage question can be stated purely for
marked rotation systems, independently of any representation, acceptance
condition, dominance comparison or cost. -/
namespace ConvexOrthogonal.Plane.Removal
open Table
variable {E : Type} {P : Plane E → Prop} {d : Dart E}
  {F : Region E} {u v : PoleSpec (Dart E)}

structure CoversCuts (F : Region E) (P : Plane E → Prop) (d : Dart E) : Prop where
  insert : ∀ H l t, F H l t → H.Partitions →
    ∃ G, P G ∧ ∃ r : Removal G d, SameCut H r.graph ∧ l = r.L ∧ t = r.R
  remove : ∀ G, P G → ∀ r : Removal G d,
    ∃ H, SameCut r.graph H ∧ F H r.L r.R

theorem CoversCuts.table (h : CoversCuts F P d) (s : State u v) :
    Item.table (Region.items F) s = Item.table (complements P d) s := by
  apply Table.ext
  intro b
  rw [Item.table,Item.table,exact_below,exact_below]
  constructor
  · rintro ⟨⟨H,p⟩,⟨hp,hs⟩,le⟩
    obtain ⟨G,pg,r,same,hl,hr⟩ := h.insert H p.left p.right hp p.partition
    refine ⟨⟨_,same.copy p⟩,⟨⟨G,pg,r,same.copy p,hl,hr,rfl⟩,same.state hs⟩,?_⟩
    change r.graph.cost p.shape ≤ b
    rw [← same.cost]
    exact le
  · rintro ⟨_,⟨⟨G,pg,r,p,hl,hr,rfl⟩,hs⟩,le⟩
    obtain ⟨H,same,inH⟩ := h.remove G pg r
    refine ⟨⟨_,same.copy p⟩,⟨?_,same.state hs⟩,?_⟩
    · change F H p.left p.right
      rwa [hl,hr]
    · change H.cost p.shape ≤ b
      rw [← same.cost]
      exact le

variable [DecidableEq E]

theorem project_congr {three : Bool} {A B : State u v → Cost}
    (h : ∀ s, (three = true → s.ThreeCapState) → A s = B s) :
    project three A = project three B := by
  funext a k
  apply Table.ext
  intro b
  rw [project_iff,project_iff]
  apply exists_congr
  intro q
  exact and_congr_right (fun k => by rw [h q (allowed_iff.mp k).2.2.2.2])

end ConvexOrthogonal.Plane.Removal
