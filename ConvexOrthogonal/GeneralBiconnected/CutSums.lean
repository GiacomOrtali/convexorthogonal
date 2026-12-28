import ConvexOrthogonal.GeneralBiconnected.CutRoots

/-! §§2 and 4. Local set identities for two and three children.
The union and disjointness properties of the inside blocks follow
from the actual connected components of the decomposition tree. -/
namespace ConvexOrthogonal.SPQR
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {d x y : Direction D.tree} {e : E}

def SideOf (D : Data N E V) (x : Direction D.tree) := D.expansion x.src x.dst

theorem side_le (h : d.Child x) (m : SideOf D x e) : SideOf D d e := h.subset m

theorem side_unique (hx : d.Child x) (hy : d.Child y) (a : SideOf D x e)
    (b : SideOf D y e) : x = y := by
  have adj {t : Direction D.tree} (h : d.Child t) : D.tree.adj t.src d.src :=
    h.1 ▸ t.edge
  have side {t : Direction D.tree} (h : d.Child t) (u : SideOf D t e) :
      D.tree.side t.src d.src (D.q e) := h.1 ▸ u
  have eq := Tree.unique_child (adj hx) (adj hy) (side hx a) (side hy b)
  have last := hx.1.trans hy.1.symm
  cases x; cases y; congr

theorem split_side (k : D.kind d.src ≠ .Q) (e : E) :
    SideOf D d e ↔ ∃ z, d.Child z ∧ SideOf D z e := by
  rw [SideOf,D.children d.edge k]
  constructor
  · rintro ⟨i,h,ne,u⟩
    exact ⟨⟨i,d.src,h⟩,⟨rfl,ne⟩,u⟩
  rintro ⟨t,h,u⟩
  exact ⟨t.src,h.1 ▸ t.edge,h.2,h.1 ▸ u⟩

theorem PairIn.split (p : PairIn D d) (k : D.kind d.src ≠ .Q) (e : E) :
    SideOf D d e ↔ SideOf D p.x.1 e ∨ SideOf D p.y.1 e := by
  refine ⟨?_,fun h => h.elim (side_le p.cx) (side_le p.cy)⟩
  intro m
  obtain ⟨z,hz,h⟩ := (split_side k e).mp m
  rcases p.all z hz with rfl|rfl
  · exact .inl h
  · exact .inr h

theorem TripleIn.split (p : TripleIn D d) (k : D.kind d.src ≠ .Q) (e : E) :
    SideOf D d e ↔ SideOf D p.x.1 e ∨ SideOf D p.y.1 e ∨ SideOf D p.z.1 e := by
  refine ⟨?_,fun h => h.elim (side_le p.cx)
    (fun t => t.elim (side_le p.cy) (side_le p.cz))⟩
  intro m
  obtain ⟨z,hz,h⟩ := (split_side k e).mp m
  rcases p.all z hz with rfl|rfl|rfl
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr h)

namespace Cuts
variable (c : Cuts D H) {a b : Bool}

theorem full_eq (c : Cuts D H) (h : D.endAt d a = D.endAt x b) :
    ((c.spec d a).inside ++ (c.spec d a).outside).Perm
      ((c.spec x b).inside ++ (c.spec x b).outside) := by
  apply (List.perm_ext_iff_of_nodup (c.spec d a).distinct (c.spec x b).distinct).mpr
  intro e
  rw [(c.port d a).full,(c.port x b).full,h]

theorem outside (c : Cuts D H) (h : D.endAt d a = D.endAt x b)
    {ys : List (Dart E)} (p : ((c.spec x b).inside ++ ys).Perm (c.spec d a).inside) :
    (ys ++ (c.spec d a).outside).Perm (c.spec x b).outside := by
  have e := (p.append_right _).trans (c.full_eq h)
  rw [List.append_assoc] at e
  exact (List.perm_append_left_iff _).mp e

theorem apart (c : Cuts D H) (p : d.Child x) (q : d.Child y) (ne : x ≠ y) (a b : Bool) :
    List.Disjoint (c.spec x a).inside (c.spec y b).inside :=
  List.disjoint_left.mpr fun e hx hy => ne
    (side_unique p q (((c.port _ _).inside e).mp hx).1 (((c.port _ _).inside e).mp hy).1)

theorem inside (c : Cuts D H) (d : Direction D.tree) (b : Bool) (x : Dart E) :
    x ∈ (c.spec d b).inside ↔ SideOf D d x.1 ∧ endpoint D x = D.endAt d b :=
  (c.port d b).inside x

theorem inside_nd (c : Cuts D H) (d : Direction D.tree) (b : Bool) :
    (c.spec d b).inside.Nodup := (List.nodup_append.mp (c.spec d b).distinct).1

end Cuts
end ConvexOrthogonal.SPQR
