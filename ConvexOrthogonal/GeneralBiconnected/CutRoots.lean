import ConvexOrthogonal.GeneralBiconnected.CutPorts

/-! §§4.5, 5.6. Construct the real gates and all root trials from
the same two cuts. The outer dart must be opposite to the first
pole of the complementary message. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Plane Plane.Removal
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    (c : Cuts D H) {d : Direction D.tree} {e : E} (b : Bool)

theorem opposed (c : Cuts D H) (d : Direction D.tree) (b : Bool) :
    ∃ f, (c.spec d b).inside.Perm (c.spec d.flip f).outside ∧
      (c.spec d (!b)).inside.Perm (c.spec d.flip (!f)).outside := by
  obtain ⟨f,x,y⟩ := c.turned d b
  refine ⟨f,?_,?_⟩
  · change (subset H D d.src d.dst (D.endAt d b)).Perm
      (subset H D d.src d.dst (D.endAt d.flip f))
    rw [x]
  · change (subset H D d.src d.dst (D.endAt d (!b))).Perm
      (subset H D d.src d.dst (D.endAt d.flip (!f)))
    rw [y]

theorem real (c : Cuts D H) (q : D.q e = d.src) :
    (c.spec d b).inside = [(e,b)] := by
  have adj : D.tree.adj (D.q e) d.dst := q.symm ▸ d.edge
  have eq (x : Dart E) : x ∈ (c.spec d b).inside ↔ x = (e,b) := by
    rw [(c.port d b).inside,← q,D.single_edge e adj]
    have name : D.endAt d b = endpoint D (e,b) := by
      unfold Data.endAt
      rw [← q,D.poles_q]
      rfl
    rw [name]
    obtain ⟨f,a⟩ := x
    by_cases same : f = e
    · subst f
      have ne : (D.endpoints e).1 ≠ (D.endpoints e).2 := by
        have h := c.distinct d
        rw [← q,D.poles_q] at h
        exact h
      cases a <;> cases b <;> simp [Lens.atVertex,endpoint,ne,Ne.symm ne]
    simp [same]
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mp
      (c.spec d b).distinct).1 (by simp)).mpr
  simp [eq]

noncomputable def leaf (c : Cuts D H) (d : Direction D.tree) (b : Bool) (k : D.kind d.src = .Q) :
    Gate D c.ports d (c.ports (d,b)).1 (c.ports (d,b)).2 :=
  .edge (D.real d.src k,b) (D.inverse _ k)
    (c.real b (D.inverse _ k)) (c.real (!b) (D.inverse _ k))

theorem neighbor (ne : Nonempty (Direction D.tree)) (n : N) : ∃ v, D.tree.adj n v := by
  obtain ⟨a⟩ := ne
  rcases Tree.branches (T:=D.tree) (a:=n) a.src with eq|⟨v,hv,_⟩
  · exact ⟨_,eq ▸ a.edge⟩
  exact ⟨_,D.tree.symm hv⟩

private theorem poleAt {u : PoleSpec (Dart E)} {x : Dart E}
    (onGraph : u.OnGraph H) (h : [x].Perm u.outside) : PoleAt H x u := by
  have eq : u.outside = [x] := (List.perm_singleton.mp h.symm)
  obtain ⟨v,hv,m⟩ := onGraph
  rw [eq] at m
  exact ⟨eq,v,hv,m.symm.trans List.perm_append_comm⟩

theorem trial (c : Cuts D H) (ne : Nonempty (Direction D.tree)) (x : Dart E) :
    ∃ t : Trial D, t.dart = x ∧ (t.root c.ports).At H := by
  obtain ⟨e,b⟩ := x
  obtain ⟨v,hv⟩ := neighbor ne (D.q e)
  let d : Direction D.tree := ⟨D.q e,v,hv⟩
  obtain ⟨f,h,g⟩ := c.opposed d (!b)
  rw [Bool.not_not] at g
  rw [c.real (!b) (e:=e) (d:=d) rfl] at h
  rw [c.real b (e:=e) (d:=d) rfl] at g
  exact ⟨⟨(e,b),(d.flip,f),rfl⟩,rfl,poleAt (c.named _ _) h,poleAt (c.named _ _) g⟩

theorem trials (c : Cuts D H) (ne : Nonempty (Direction D.tree)) :
    ∃ ts : List (Trial D), ts.map Trial.dart = darts H.edges ∧
      ∀ t ∈ ts, (t.root c.ports).At H := by
  choose t eq good using c.trial ne
  refine ⟨(darts H.edges).map t,?_,?_⟩
  · simp [List.map_map,Function.comp_def,eq]
  intro y hy
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hy
  exact good x

end ConvexOrthogonal.SPQR.Cuts
