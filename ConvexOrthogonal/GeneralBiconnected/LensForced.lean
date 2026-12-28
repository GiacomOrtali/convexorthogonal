import ConvexOrthogonal.Preliminaries.Embedding
import ConvexOrthogonal.GeneralBiconnected.Lens
import ConvexOrthogonal.SeriesParallel.BoundaryConnectivity

/-! §5.2, obs:forced-sectors. Darts outside a child of an R-node.
The input incidences use the pole pairs of adjacent expansions. The
minimum skeleton degree concerns *skeleton edges*, not real darts.
A first real dart is derived from incidence of each pole in its expansion.
The SPQR tree cut argument separates these real darts. -/

namespace ConvexOrthogonal.Lens
open SPQR
variable {N E V : Type} {D : Data N E V} {r c : N} {x : V} {u : PoleSpec (Dart E)}

def atVertex (D : Data N E V) (x : V) (d : Dart E) : Prop :=
  (if d.2 then (D.endpoints d.1).2 else (D.endpoints d.1).1) = x

/-- At one skeleton vertex, neighbors index the incident skeleton edges.
The pole set of a tree edge does not depend on which expansion is used
to name its two ends. We use the expansion on the neighbor side. -/
structure RStar (D : Data N E V) (r : N) (x : V) where
  node : D.kind r = .R
  neighbors : List N
  incident : ∀ b, b ∈ neighbors ↔ D.tree.adj b r ∧ ConvexOrthogonal.Boundary.Pole (D.poles b r) x
  distinct : neighbors.Nodup
  degree : 3 ≤ neighbors.length

/-- The two marked sets at the pole are those of the selected expansion
and of the complementary side of the tree edge. -/
structure AtPort (D : Data N E V) (c r : N) (x : V) (u : PoleSpec (Dart E)) : Prop where
  inside : ∀ d, d ∈ u.inside ↔ D.expansion c r d.1 ∧ atVertex D x d
  outside : ∀ d, d ∈ u.outside ↔ D.expansion r c d.1 ∧ atVertex D x d

namespace RStar
variable (star : RStar D r x)

private theorem other_neighbors (l : List N) (nodup : l.Nodup) (len : 3 ≤ l.length) (c : N) :
    ∃ b ∈ l, ∃ d ∈ l, b ≠ c ∧ d ≠ c ∧ b ≠ d := by
  match l with
  | [] | [_] | [_,_] => simp at len
  | a :: b :: d :: rest =>
    simp only [List.nodup_cons,List.mem_cons] at nodup
    have hab : a ≠ b := fun he => nodup.1 (.inl he)
    have had : a ≠ d := fun he => nodup.1 (.inr (.inl he))
    have hbd : b ≠ d := fun he => nodup.2.1 (.inl he)
    by_cases ha : a = c
    · subst c; exact ⟨b,by simp,d,by simp,hab.symm,had.symm,hbd⟩
    by_cases hb : b = c
    · subst c; exact ⟨a,by simp,d,by simp,ha,hbd.symm,had⟩
    exact ⟨a,by simp,b,by simp,ha,hb,hab⟩

private theorem real_dart {b : N}
    (vertex : ConvexOrthogonal.Boundary.Vertex D.endpoints (D.expansion b r) x) :
    ∃ d : Dart E, D.expansion b r d.1 ∧ atVertex D x d := by
  obtain ⟨_,e,he,h|h⟩ := vertex
  · exact ⟨(e,false),he,h.1.symm⟩
  · exact ⟨(e,true),he,h.1.symm⟩

/-- The two chosen skeleton edges are on different sides of r. Hence
their real darts have distinct edge labels, even for parallel edges. -/
theorem exterior (port : AtPort D c r x u)
    (ends : ∀ b ∈ star.neighbors, ConvexOrthogonal.Boundary.Vertex D.endpoints
      (D.expansion b r) x) :
    ∃ d ∈ u.outside, ∃ e ∈ u.outside, d.1 ≠ e.1 := by
  obtain ⟨b,hb,k,hk,hbc,hkc,hbk⟩ := other_neighbors star.neighbors star.distinct star.degree c
  have br := ((star.incident b).mp hb).1
  have kr := ((star.incident k).mp hk).1
  obtain ⟨d,hd,vd⟩ := real_dart (ends b hb)
  obtain ⟨e,he,ve⟩ := real_dart (ends k hk)
  refine ⟨d,(port.outside d).mpr ⟨Tree.nested br hbc hd,vd⟩,
    e,(port.outside e).mpr ⟨Tree.nested kr hkc he,ve⟩,?_⟩
  intro eq
  rw [eq] at hd
  exact hbk (Tree.unique_child br kr hd he)

theorem outside_length (port : AtPort D c r x u)
    (ends : ∀ b ∈ star.neighbors, ConvexOrthogonal.Boundary.Vertex D.endpoints
      (D.expansion b r) x) : 2 ≤ u.outside.length := by
  obtain ⟨d,hd,e,he,ne⟩ := star.exterior port ends
  have pos := List.length_pos_iff.mpr u.outside_ne
  by_cases h : u.outside.length = 1
  · obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp h
    rw [ha,List.mem_singleton] at hd he
    exact False.elim (ne (congrArg Prod.fst (hd.trans he.symm)))
  omega

/-- Connectivity at the pole is enough. Here we obtain the incidences
directly from ordinary edge-separations with those poles. -/
theorem outside_of_separations (port : AtPort D c r x u)
    (sep : ∀ b ∈ star.neighbors, ConvexOrthogonal.Boundary.Separation D.endpoints
      (D.expansion b r) (D.poles b r)) : 2 ≤ u.outside.length := by
  apply star.outside_length port
  intro b hb
  rcases ((star.incident b).mp hb).2 with h | h
  · rw [h]; exact (sep b hb).first
  · rw [h]; exact (sep b hb).second

theorem obs_forced_sectors (port : AtPort D c r x u) (a : PortRecord u)
    (sep : ∀ b ∈ star.neighbors, ConvexOrthogonal.Boundary.Separation D.endpoints
      (D.expansion b r) (D.poles b r)) :
    1 ≤ u.inside.length ∧ u.inside.length ≤ 2 ∧
    (u.inside.length = 2 → a.order.length = 4 ∧ ∀ t ∈ a.sectors, t = 1) :=
  forced_sectors a (star.outside_of_separations port sep)

end RStar
end ConvexOrthogonal.Lens

