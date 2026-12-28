import ConvexOrthogonal.Conclusions.InnerEquivalence
import ConvexOrthogonal.Conclusions.Internal
import ConvexOrthogonal.PlaneGraphs.TreeDecision

/-!
# Solving the indexed contracted network (§6, `th:internal-faces-fixed`)

The priced tree augmentation is performed on the contracted graph.
The optimality conclusion compares the decoded assignment with
all internally convex representations, irrespective of bend counts.
-/
namespace ConvexOrthogonal
open Flow

namespace Layout.Index
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

theorem inner_project (g : I.InnerArc → ℤ) :
    ∃ a : D → Angular, ∃ p z, I.Padded p z ∧ g = I.innerAssign (a ∘ I.name) p z := by
  obtain ⟨a,p,z,he⟩ := I.project (Network.fill I.keep g)
  refine ⟨a,p,z,?_,?_⟩
  · intro c hc
    have hp := congrFun he (.inr (.inr (.inl c)))
    have hz := congrFun he (.inr (.inr (.inr c)))
    simp [Network.fill,keep,assign,hc] at hp hz
    exact ⟨hp.symm,hz.symm⟩
  · rw [innerAssign,← he,Network.restrict_fill]

variable [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype V] [Fintype C] [Fintype F]

theorem inner_attainable_iff (k : ℝ) :
    (∃ g, I.innerNet.Feasible I.innerCap I.innerSupply g ∧ I.innerNet.value (lift g) = k) ↔
      ∃ a, G.Feasible a false ∧ (G.cost a : ℝ) = k := by
  constructor
  · rintro ⟨g,hg,val⟩
    obtain ⟨a,p,z,pad,rfl⟩ := I.inner_project g
    rw [innerAssign,I.inner_value,I.value] at val
    exact ⟨a,(I.inner_feasible_iff a).mpr ⟨p,z,pad,hg⟩,val⟩
  · rintro ⟨a,ha,val⟩
    obtain ⟨p,z,pad,hg⟩ := (I.inner_feasible_iff a).mp ha
    exact ⟨_,hg,by rw [innerAssign,I.inner_value,I.value,val]⟩

theorem inner_project_optimal {g}
    (h : I.innerNet.Optimal I.innerCap I.innerSupply g) :
    ∃ a, G.Feasible a false ∧ I.innerNet.value (lift g) = (G.cost a : ℝ) ∧
      ∀ a', G.Feasible a' false → G.cost a ≤ G.cost a' := by
  obtain ⟨a,ha,val⟩ := (I.inner_attainable_iff _).mp ⟨g,h.1,rfl⟩
  refine ⟨a,ha,val.symm,?_⟩
  intro a' h'
  obtain ⟨g',hg',val'⟩ := (I.inner_attainable_iff _).mpr ⟨a',h',rfl⟩
  have le := h.2 _ hg'.real
  rw [← val,val'] at le
  exact_mod_cast le

end Layout.Index

namespace Plane
variable {E : Type} [DecidableEq E] {G : Plane E} (I : G.subdivision.Indices)

theorem inner_real_feasible (hi : G.Incidences) :
    (∃ g, I.innerNet.RealFeasible I.innerCap I.innerSupply g) ↔ ∃ s, G.Convex s false := by
  rw [← internal_feasible hi]
  constructor
  · intro h
    obtain ⟨_,_,opt,_⟩ := Network.integral_optimum h
    obtain ⟨a,ha,_⟩ := I.inner_project_optimal opt
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    obtain ⟨_,_,_,h⟩ := (I.inner_feasible_iff _).mp ha
    exact ⟨_,h.real⟩

def innerRoot : I.InnerNode := I.identify G.treeRoot

theorem th_internal_tree (part : G.Partitions) (rot : G.FollowsRotation)
    (conn : G.DartConnected) (faces_ne : ∀ q ∈ G.faces, q.2 ≠ [])
    (degree : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ I : G.subdivision.Indices, ∃ T : I.innerNet.Spanning (innerRoot I),
      let H := T.artificial (I.innerNet.gamma I.innerCap + 1)
      let B := Network.excess I.innerSupply
      (∃ f g, I.innerNet.AugOptimal H I.innerCap B I.innerSupply f g) ∧
      ∀ f g, I.innerNet.AugOptimal H I.innerCap B I.innerSupply f g →
        ((∀ e, g e = 0) ∧ ∃ a, G.subdivision.Feasible a false ∧ G.Convex (G.decode a) false ∧
          I.innerNet.value (lift f) = (G.cost (G.decode a) : ℝ) ∧
          ∀ s, G.Convex s false → G.cost (G.decode a) ≤ G.cost s) ∨
        ((∃ e, g e ≠ 0) ∧ ¬∃ s, G.Convex s false) := by
  obtain ⟨I⟩ := part.index
  have hi := part.incidences degree orient
  have links := I.inner_connected (network_connected I hi part rot conn faces_ne)
  obtain ⟨T⟩ := Network.spanning_exists I.innerNet links (innerRoot I)
  have ho : G.outer ≠ [] := faces_ne (.O, G.outer) (by simp [faces])
  have bal := I.inner_balanced (part.supply I ho euler)
  have hu (e) : 0 ≤ I.innerCap e := I.nonnegative_capacity e.val
  have hc (e) : 0 ≤ I.innerNet.cost e := I.nonnegative_cost e.val
  obtain ⟨ex,decision⟩ := Network.augmented_decision I.innerNet (T.connected _) bal
    le_rfl hu hc (fun _ => le_rfl) (T.price _)
  refine ⟨I,T,ex,?_⟩
  intro f g h
  rcases decision f g h with ⟨zero,opt⟩ | ⟨hit,no⟩
  · obtain ⟨a,ha,val,best⟩ := I.inner_project_optimal opt
    obtain ⟨ok,cost,minimum⟩ := th_internal_faces_fixed hi ha best
    exact .inl ⟨zero,a,ha,ok,by rw [val,← cost]; simp,minimum⟩
  · exact .inr ⟨hit,mt (inner_real_feasible I hi).mpr no⟩

end Plane
end ConvexOrthogonal
