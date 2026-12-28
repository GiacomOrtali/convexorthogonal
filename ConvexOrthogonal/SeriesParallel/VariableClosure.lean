import ConvexOrthogonal.SeriesParallel.ClosureCost
import ConvexOrthogonal.SeriesParallel.Sparse

/-! §§4.5, 5.6. Closure over a family of plane rotations. For each
outside edge, aggregate the compatible complement entries over all
embeddings containing that edge on the outside. The resulting table has
a fixed finite key domain, irrespective of the size of the family.

This is the semantic specification of the complement entries. Computing
them recursively without enumerating embeddings is a separate task. -/
namespace ConvexOrthogonal.Plane.Removal
open Table
variable {E : Type} (P : Plane E → Prop)

noncomputable def aggregated (relaxed : Bool) (d : Dart E) (a : Split) (x : Key) : Cost :=
  minimum fun n => ∃ G, P G ∧ ∃ r : Removal G d, r.complementTable relaxed a x = some n

theorem aggregated_iff {relaxed : Bool} {d : Dart E} {a : Split} {x : Key} {b : Nat} :
    Below (aggregated P relaxed d a x) b ↔
      ∃ G, P G ∧ ∃ r : Removal G d, Below (r.complementTable relaxed a x) b := by
  rw [aggregated, minimum_below]
  constructor
  · rintro ⟨k,⟨G,hG,r,he⟩,le⟩
    exact ⟨G,hG,r,k,he,le⟩
  · rintro ⟨G,hG,r,k,he,le⟩
    exact ⟨k,⟨G,hG,r,he⟩,le⟩

/-- It is legitimate to take the minimum over embeddings separately
for each lookup. Only one complement is used at the chosen closure. -/
theorem interchange (relaxed : Bool) (d : Dart E) (b : Nat) :
    Below (sparse (edgeTable d) (aggregated P relaxed d)) b ↔
      ∃ G, P G ∧ ∃ r : Removal G d, Below (r.closing relaxed) b := by
  rw [sparse_correct,scan_iff]
  constructor
  · rintro ⟨a,x,y,i,j,hx,hy,ok,ha,hb,le⟩
    obtain ⟨G,hG,r,h⟩ := (aggregated_iff P).mp hb
    exact ⟨G,hG,r,scan_iff.mpr ⟨a,x,y,i,j,hx,hy,ok,ha,h,le⟩⟩
  · rintro ⟨G,hG,r,h⟩
    obtain ⟨a,x,y,i,j,hx,hy,ok,ha,hb,le⟩ := scan_iff.mp h
    exact ⟨a,x,y,i,j,hx,hy,ok,ha,(aggregated_iff P).mpr ⟨G,hG,r,hb⟩,le⟩

def closeAll (es : List E) (A : Dart E → Key → Cost) (B : Dart E → Split → Key → Cost) :=
  best es fun e => sparse (A (e,true)) (B (e,true))

noncomputable def familyCost := minimum fun n => ∃ G, P G ∧ ∃ s, G.Convex s ∧ G.cost s = n

/-- Input facts common to the embeddings being compared. An edge read
on the exterior always has its true dart there. -/
structure Inputs (es : List E) : Prop where
  part : ∀ G, P G → G.Partitions
  rotation : ∀ G, P G → G.FollowsRotation
  loopless : ∀ G, P G → G.Loopless
  degree : ∀ G, P G → ∀ l ∈ G.vertices, 2 ≤ l.length
  orient : ∀ G, P G → ∀ e ∈ G.edges, (e,false) ∉ G.outer
  euler : ∀ G, P G → G.vertices.length + G.inner.length = G.edges.length + 1
  edges : ∀ G, P G → G.edges ⊆ es

variable {P} [DecidableEq E] {es : List E}

theorem closeAll_correct (h : Inputs P es) (relaxed : Bool) :
    closeAll es edgeTable (aggregated P relaxed) = familyCost P := by
  apply Table.ext
  intro b
  rw [closeAll,best_iff,familyCost,minimum_below]
  constructor
  · rintro ⟨e,_,he⟩
    obtain ⟨G,hG,r,hb⟩ := (interchange P relaxed (e,true) b).mp he
    obtain ⟨s,hc,le⟩ := r.closing_sound (h.part G hG) hb
    exact ⟨_,⟨G,hG,s,hc,rfl⟩,le⟩
  · rintro ⟨_,⟨G,hG,s,hc,rfl⟩,le⟩
    obtain ⟨⟨e,t⟩,hd,r,he,_,cap,_⟩ := three_cap_restriction (h.part G hG) (h.rotation G hG)
      (h.loopless G hG) (h.degree G hG) (h.orient G hG) hc (h.euler G hG)
    cases t with
    | false => exact (h.orient G hG e he hd).elim
    | true =>
      obtain ⟨k,hk,hb⟩ := r.closing_complete (h.part G hG) (h.euler G hG) hc relaxed (fun _ => cap)
      exact ⟨e,h.edges G hG he,(interchange P relaxed _ _).mpr ⟨G,hG,r,k,hk,Nat.le_trans hb le⟩⟩

theorem closeAll_none (h : Inputs P es) (relaxed : Bool) :
    closeAll es edgeTable (aggregated P relaxed) = none ↔
      ¬∃ G, P G ∧ ∃ s, G.Convex s := by
  rw [closeAll_correct h,familyCost,minimum_none]
  exact not_congr ⟨fun ⟨_,G,hg,s,hs,_⟩ => ⟨G,hg,s,hs⟩,fun ⟨G,hg,s,hs⟩ => ⟨_,G,hg,s,hs,rfl⟩⟩

theorem closeAll_some (h : Inputs P es) (relaxed : Bool) (n : Nat) :
    closeAll es edgeTable (aggregated P relaxed) = some n ↔
      (∃ G, P G ∧ ∃ s, G.Convex s ∧ G.cost s = n) ∧
        ∀ G, P G → ∀ s, G.Convex s → n ≤ G.cost s := by
  rw [closeAll_correct h,familyCost,minimum_some]
  refine and_congr_right fun _ => ⟨fun lb G hg s hs => lb _ ⟨G,hg,s,hs,rfl⟩,?_⟩
  rintro lb _ ⟨G,hg,s,hs,rfl⟩
  exact lb G hg s hs

end ConvexOrthogonal.Plane.Removal
