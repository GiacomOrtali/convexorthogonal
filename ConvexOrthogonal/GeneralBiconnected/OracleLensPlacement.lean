import ConvexOrthogonal.GeneralBiconnected.OracleLensWrite

/-! §5.3. A lens occupies three disjoint pieces of the oracle rows:
the internal quadrilateral and one piece on each of the two neighboring
rows. Use the inventory of the layout to prove that all these cells are
distinct and to install the collapsed child at the computed offset. -/

namespace ConvexOrthogonal.Oracle.LensCells
open Lens Lens.Embedding
variable {D K E : Type} {A : Layout D K E} {c : LensCells D}
  {u v : PoleSpec (Dart E)} {q : State u v}

/-- Occurrence counts only. There is no assumption on the reads, angles,
or any feasibility of rows in this condition. -/
def Occurs (c : LensCells D) (A : Layout D K E) (q : State u v) :=
  ∃ rest, ((A.rows q).flatMap Prod.snd).Perm
    ((c.inner ++ c.left ++ c.right).map Sum.inl ++ rest)

theorem cells_perm (c : LensCells D) : c.cells.Perm (c.inner ++ c.left ++ c.right) := by
  let m := [c.y] ++ incoming c.U ++ outgoing c.U
  have he := ((List.perm_append_comm (l₁ := [c.x]) (l₂ := m)).append_right
    (incoming c.V)).append_left (outgoing c.V)
  have hh := (List.perm_append_comm (l₁ := [c.x] ++ m ++ incoming c.V)
    (l₂ := outgoing c.V)).trans he
  simpa only [cells,inner,left,right,ends,m,List.append_assoc,List.cons_append,
    List.nil_append] using hh.append_left c.inner

private def freeSlot : Atom D K → Option D
  | .inl d => some d
  | .inr _ => none

private theorem forget_fixed (ks : List K) :
    (ks.flatMap (fun k => [Sum.inr (k,Bank.left), Sum.inr (k,Bank.right)] )).filterMap
      (freeSlot (D := D)) = [] := by
  induction ks with
  | nil => rfl
  | cons k ks _ => simp [freeSlot]

private theorem forget_free (ds : List D) :
    (ds.map Sum.inl).filterMap (freeSlot (K := K)) = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp [freeSlot,ih]

theorem row_cells {ds : List D} {rest : List (Atom D K)}
    (idx : A.Indexed q)
    (h : ((A.rows q).flatMap Prod.snd).Perm (ds.map Sum.inl ++ rest)) : ds.Nodup := by
  have he := (idx.corners.symm.trans h).filterMap freeSlot
  rw [Layout.inventory,List.filterMap_append,List.filterMap_append,
    forget_free,forget_free,forget_fixed,List.append_nil] at he
  have nd := he.nodup (idx.vertices.filter _)
  exact (List.nodup_append.mp nd).1

theorem Occurs.nodup (o : c.Occurs A q) (idx : A.Indexed q) : c.cells.Nodup := by
  obtain ⟨_,h⟩ := o
  exact (cells_perm c).symm.nodup (row_cells idx h)

section
variable [DecidableEq E] {G B : Plane E} {uK vK u' v' : PoleSpec (Dart E)}
  {k : PairType} {C : State uK vK → Table.Cost} {p : PartialShape G} {s : State uK vK}

/-- The two prescribed inside dart orders can be chosen independently.
Each full exterior record and both surrounding word contexts are
preserved. The rest of the oracle's sector assignment is untouched. -/
theorem Occurs.compress (o : c.Occurs A q) (idx : A.Indexed q)
    (hu : 2 ≤ uK.outside.length) (hv : 2 ≤ vK.outside.length)
    (iu : Interface uK u') (iv : Interface vK v')
    (du : u'.inside.length = degree c.U) (dv : v'.inside.length = degree c.V)
    {U V : List (Dart E)} (pu : U.Perm u'.inside) (pv : V.Perm v'.inside)
    (incoming : ∀ s : State uK vK, s.ThreeCapState →
      C s = State.dominanceTable (Item.table (family B)) s)
    (w : Witness B p s k) (r : D → Option Letter) :
    Table.Below (compute C k) (G.cost p.shape) ∧
    ∃ (f : D → Option Letter) (a : PortRecord u') (b : PortRecord v'),
      a.block = U ∧ b.block = V ∧ Transfer p s (read f c.left) (read f c.right) a b ∧
      Installed c f (read f c.left) (read f c.right) ∧ ∀ x ∉ c.cells, f x = r x := by
  rw [compute_offset hu hv incoming]
  obtain ⟨le,l,t,a,b,h,eu,ev,ht⟩ := collapse hu hv iu iv w pu pv
  rw [du,dv] at h
  obtain ⟨f,hf,keep⟩ := c.install r (o.nodup idx) h
  exact ⟨le,f,a,b,eu,ev,by rw [hf.first,hf.second]; exact ht,
    by rw [hf.first,hf.second]; exact hf,keep⟩

end
end ConvexOrthogonal.Oracle.LensCells
