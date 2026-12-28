import ConvexOrthogonal.PlaneGraphs.ReadTree

/-! §§3.4 and 6. Enumeration of the three node ranges, filtered
indices and the one-pass positive supply sum. -/
namespace ConvexOrthogonal
namespace Flow.Network
variable {X Y : Type}

structure Listing (X : Type) where
  xs : List X
  all : ∀ x, x ∈ xs
  nd : xs.Nodup
  visits : ℕ

namespace Listing

/-- Initial ranges: index generation, tagging and up to two list copies. -/
def ofLength [Fintype X] (xs : List X) (all : ∀ x, x ∈ xs)
    (len : xs.length = Fintype.card X) : Listing X := by
  refine ⟨xs,all,?_,4*xs.length⟩
  classical
  have eq : xs.toFinset = Finset.univ := by ext x; simp [all x]
  have e : xs.toFinset.card = xs.length := by rw [eq,len,Finset.card_univ]
  exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (xs : Multiset X))).mp e

theorem length [Fintype X] (l : Listing X) : l.xs.length = Fintype.card X := by
  classical
  have eq : l.xs.toFinset = Finset.univ := by ext x; simp [l.all x]
  rw [← List.toFinset_card_of_nodup l.nd,eq,Finset.card_univ]

def plus (x : Listing X) (y : Listing Y) : Listing (X ⊕ Y) where
  visits := x.visits + y.visits + 2*x.xs.length + y.xs.length
  xs := x.xs.map Sum.inl ++ y.xs.map Sum.inr
  all := by
    rintro (a | b)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨a,x.all a,rfl⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨b,y.all b,rfl⟩)
  nd := by
    refine List.nodup_append.mpr ⟨x.nd.map Sum.inl_injective,y.nd.map Sum.inr_injective,?_⟩
    intro i a j b eq
    subst j
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
    obtain ⟨v,_,e⟩ := List.mem_map.mp b
    cases e

def select (x : Listing X) (p : X → Prop) [DecidablePred p] : Listing {i // p i} where
  visits := x.visits + 2*x.xs.length
  xs := x.xs.filterMap fun i => if h : p i then some ⟨i,h⟩ else none
  all := by
    intro i
    exact List.mem_filterMap.mpr ⟨i.val,x.all i.val,by rw [dite_eq_left i.property]⟩
  nd := by
    apply List.Nodup.of_map (f := Subtype.val)
    rw [List.map_filterMap]
    apply List.Nodup.sublist _ x.nd
    generalize x.xs = l
    induction l with
    | nil => exact .slnil
    | cons a l ih =>
      by_cases h : p a
      · simpa only [List.filterMap_cons,dite_eq_left h,Option.map_some] using ih.cons_cons a
      · simpa only [List.filterMap_cons,dite_eq_right h,Option.map_none] using ih.cons a

def budget (x : Listing X) (b : X → ℤ) := (x.xs.map (fun v => max (b v) 0)).sum

theorem budget_eq [Fintype X] (l : Listing X) (b : X → ℤ) : l.budget b = excess b := by
  classical
  have eq : l.xs.toFinset = Finset.univ := by ext x; simp [l.all x]
  rw [budget,← List.sum_toFinset _ l.nd,eq,excess]

end Listing
end Flow.Network
namespace Plane.Report
open Flow.Network
variable {E : Type} [DecidableEq E]

def supplyList (G : Plane E) : Listing (Layout.Index.Nodes G.subdivision) :=
  .ofLength (nodes G) (nodes_all G) ((nodes_length G).trans (node_count G).symm)

theorem supply_budget {G : Plane E} (I : G.subdivision.Indices) :
    (supplyList G).budget I.supply = excess I.supply ∧
    (supplyList G).budget I.supply = excess I.innerSupply := by
  rw [Listing.budget_eq,I.inner_excess]
  exact ⟨rfl,rfl⟩

end Plane.Report
end ConvexOrthogonal
