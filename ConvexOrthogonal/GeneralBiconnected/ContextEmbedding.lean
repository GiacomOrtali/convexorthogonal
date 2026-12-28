import ConvexOrthogonal.GeneralBiconnected.ContextRecut

/-! §4.1 le:21(b). Substitution into a global convex embedding.
No context skeleton, auxiliary pieces, or port-to-block matching
is needed as input. Each complementary edge becomes an atom. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane Lens.Embedding
variable {E J : Type} [DecidableEq E] {G H : Plane E} {s : Shape E}
    {i x : Item E} {u v : PoleSpec (Dart E)} {q : State u v}

theorem inherits_item (S : Seam J E) (j : J) : Disk.Inherited (S.item j) S.shape := by
  constructor
  · intro e m
    simp only [shape]
    rw [S.home j e m]
  · intro d m a b
    simp only [shape]
    rw [S.home j _ m,ite_eq_right a,ite_eq_right b]

namespace Disk

def Substitution (G : Plane E) (s : Shape E) (i x : Item E) (B : Plane E) (z : Shape E) :=
  Inherited x z ∧
  (∀ e ∈ G.edges, e ∉ i.1.edges → z.bends e = s.bends e) ∧
  (∀ d : Dart E, d.1 ∈ G.edges → d.1 ∉ i.1.edges → z.sector d = s.sector d) ∧
  B.cost z + Item.cost i = G.cost s + Item.cost x

theorem le_21_complete_embedding (input : H.Input) (orig : H.Embeds G) (good : G.Convex s)
    (outside : ∃ e ∈ H.edges, e ∉ i.1.edges)
    (inc : G.Induced i.1) (paths : G.Carried i.1 i.2.left i.2.right)
    (old : i.2.HasState q) (reg : i.1.RegularBoundary i.2.left i.2.right)
    (order : i.1.FollowsRotation) (copied : Inherited i s)
    (same : Fixed i.1 x.1) (fresh : x.2.HasState q)
    (regular : x.1.RegularBoundary x.2.left x.2.right) (f : x.1.FollowsRotation) :
    ∃ B z, H.Embeds B ∧ B.Convex z ∧ Substitution G s i x B z ∧
      ∃ (T : Skeleton (pieces (drawing input orig good) i))
        (h : Replacement (pieces (drawing input orig good) i) none x q),
        Recut G T.graph ∧ B = ((h.readback s).fill (T.readback s)).graph ∧
        z = (h.readback s).put.shape := by
  let D := drawing input orig good
  obtain ⟨b,l,r,_⟩ := ports old (reg.sides old.2.2.2.1 old.2.2.2.2)
  let A : Disk G i := ⟨b,l,r,order,paths⟩
  have two := orig.faceSize _ List.mem_cons_self
  obtain ⟨T,outer,vertices,walks⟩ := extract A D inc copied two orig.euler
  have t : Recut G T.graph := ⟨T.partitions,outer,vertices,walks⟩
  have ne : G.outer ≠ [] := List.ne_nil_of_length_pos (by omega)
  let h : Replacement (pieces D i) none x q := ⟨List.mem_cons_self,same,old,fresh,regular⟩
  obtain ⟨emb,valid,away,_⟩ := h.le_21_complete_read (T:=T) (all D) (A.orders D) f input
    (t.embeds orig) outside (t.convex ne good) (inherited_bends D copied)
    (inherited_turns D copied)
  refine ⟨_,_,emb,valid,⟨?_,?_,?_,?_⟩,T,h,t,rfl,rfl⟩
  · have m := inherits_item (h.readback s).put none
    rw [(h.readback s).hit] at m
    exact m
  · exact fun e m out => away.1 e ((edges D i).mem_iff.mpr m) out
  · exact fun d m out => away.2 d ((edges D i).mem_iff.mpr m) out
  · have read : ((pieces D i).readback s).shape = s := by
      exact readback_shape
        (fun e => inherited_bends D copied _ _ (T.owner_edge input (t.embeds orig) e))
        (fun d => inherited_turns D copied _ d (T.owner_edge input (t.embeds orig) d.1))
    have price := (h.readback s).lengthCost (T.readback s)
    rw [read] at price
    have sameCost : T.graph.cost s = G.cost s := ((edges D i).map _).sum_eq
    rw [← sameCost]
    exact price

end Disk
end ConvexOrthogonal.Oracle.Seam
