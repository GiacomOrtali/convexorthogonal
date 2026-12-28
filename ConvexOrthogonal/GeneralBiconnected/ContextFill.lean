import ConvexOrthogonal.GeneralBiconnected.OracleRegular
import ConvexOrthogonal.GeneralBiconnected.OracleConnectivity
import ConvexOrthogonal.GeneralBiconnected.RigidSameCut
import ConvexOrthogonal.GeneralBiconnected.LensEmbedding

/-! §4 le:21(b). A combinatorial context with a distinguished
component. The remaining components can all be individual edges.
No flow, triconnectivity, or bound on the number of caps is used.
The incidence lists of the context survive the replacement. -/
namespace ConvexOrthogonal.Oracle.Seam
open PartialShape Lens.Embedding
variable {J E : Type} {S Y : Seam J E} {k : J} {x : Item E}
    {u v : PoleSpec (Dart E)} {s : State u v}

/-- Coincidence of the labelled graph and of the two states at the
hole. A replacement is allowed to change every interior rotation. -/
structure Replacement (S : Seam J E) (k : J) (x : Item E) (s : State u v) : Prop where
  used : k ∈ S.keys
  fixed : Fixed (S.item k).1 x.1
  old : (S.item k).2.HasState s
  fresh : x.2.HasState s
  regular : x.1.RegularBoundary x.2.left x.2.right

namespace Replacement
variable (h : Replacement S k x s) [DecidableEq J]

def put (h : Replacement S k x s) : Seam J E where
  keys := S.keys
  item j := if j = k then x else S.item j
  owner := S.owner
  join := S.join
  home := by
    intro j e m
    by_cases t : j = k
    · subst j
      rw [ite_eq_left rfl] at m
      exact S.home k e (h.fixed.1.mem_iff.mp m)
    rw [ite_eq_right t] at m
    exact S.home j e m

@[simp] theorem hit : h.put.item k = x := ite_eq_left rfl

theorem keep {j} (ne : j ≠ k) : h.put.item j = S.item j := ite_eq_right ne

theorem at_each (j) (P : Item E → Prop)
    (a : ∀ i, P (S.item i)) (b : P x) : P (h.put.item j) := by
  by_cases e : j = k
  · subst j; rwa [h.hit]
  rw [h.keep e]
  exact a j

theorem embedded (reg : S.Regular) : h.put.Regular :=
  fun j => h.at_each j (fun y => y.1.RegularBoundary y.2.left y.2.right) reg h.regular

theorem same (j) : Fixed (S.item j).1 (h.put.item j).1 := by
  by_cases e : j = k
  · subst j; rw [h.hit]; exact h.fixed
  rw [h.keep e]; exact Fixed.refl _

theorem cut (T : Skeleton S) (j : J) :
    ∃ b : Parallel.Branch (h.put.item j).1, b.left = (h.put.item j).2.left ∧
      b.right = (h.put.item j).2.right := by
  by_cases e : j = k
  · subst j; rw [h.hit]
    obtain ⟨b,l,r,_⟩ := ports h.fresh
      (h.regular.sides h.fresh.2.2.2.1 h.fresh.2.2.2.2)
    exact ⟨b,l,r⟩
  rw [h.keep e]
  exact ⟨T.branch j,T.left j,T.right j⟩

noncomputable def fill (h : Replacement S k x s) (T : Skeleton S) : Skeleton h.put where
  branch j := Classical.choose (h.cut T j)
  left j := (Classical.choose_spec (h.cut T j)).1
  right j := (Classical.choose_spec (h.cut T j)).2
  paths := T.paths
  vertices := T.vertices
  inner := T.inner
  nodup := T.nodup
  atVertices := T.atVertices
  onWalks := T.onWalks
  euler := T.euler

theorem lengthCost [DecidableEq E] (T : Skeleton S) :
    (h.fill T).graph.cost h.put.shape + Item.cost (S.item k) =
      T.graph.cost S.shape + Item.cost x := by
  rw [h.put.cost (G:=(h.fill T).graph) (.refl _),S.cost (G:=T.graph) (.refl _)]
  obtain ⟨a,b,e⟩ := List.mem_iff_append.mp h.used
  have nd := T.nodup
  rw [e] at nd
  obtain ⟨_,m,d⟩ := List.nodup_append.mp nd
  have keep (l : List J) (out : k ∉ l) :
      l.map (fun i => Item.cost (h.put.item i)) = l.map (fun i => Item.cost (S.item i)) := by
    refine List.map_congr_left (fun j hj => ?_)
    rw [h.keep (show j ≠ k from fun he => out (he ▸ hj))]
  have left := keep a (fun hx => d _ hx _ List.mem_cons_self rfl)
  have right := keep b (List.nodup_cons.mp m).1
  rw [show h.put.keys = S.keys from rfl,e]
  simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons,left,right,h.hit]
  omega

end Replacement
end ConvexOrthogonal.Oracle.Seam
