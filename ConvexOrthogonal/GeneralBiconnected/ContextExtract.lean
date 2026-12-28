import ConvexOrthogonal.GeneralBiconnected.ContextNoSide

/-! §4.1 le:21(b). Recover the skeleton from the two partitions,
locate its outer face, and derive its Euler equation. -/
namespace ConvexOrthogonal.Oracle.Seam.Disk
open Plane
variable {E : Type} [DecidableEq E] {G : Plane E} {s : Shape E} {i : Item E}
    (A : Disk G i) (D : Drawing G s) (ind : G.Induced i.1) (h : Inherited i s)
    (two : 2 ≤ G.outer.length)

include A ind h two in
theorem exposed : ∃ (P : Routes (Key i)) (ls : List (List (Key i × Bank))),
    (P.outer :: ls).flatten.Perm (incidences (pieces D i).keys) ∧
    G.outer.IsRotated ((pieces D i).walk P.outer) ∧
    SameRows (G.outer :: G.inner) (((P.outer :: ls).map (pieces D i).walk) ++ facesIn D i) := by
  obtain ⟨ws,perm,w⟩ := walks A D
  obtain ⟨t,m,r⟩ := w.toRight _ List.mem_cons_self
  obtain ⟨l,ml,rfl⟩ := List.mem_map.mp
    ((List.mem_append.mp m).resolve_right (fun k => no_hidden_outer D h k r))
  obtain ⟨p,q,rfl⟩ := List.mem_iff_append.mp ml
  obtain ⟨x,y,z,eq⟩ : ∃ x y z, l = x :: y :: z := by
    cases l with
    | nil =>
      have len : G.outer.length = 0 := r.perm.length_eq
      omega
    | cons x l =>
      cases l with
      | nil =>
        exfalso
        apply not_side A D ind two x
        simpa [walk] using r
      | cons y l => exact ⟨_,_,_,rfl⟩
  subst l
  let P : Routes (Key i) := ⟨y,z,x,[]⟩
  have move : (p ++ (x :: y :: z) :: q).Perm (P.outer :: (p ++ q)) := List.perm_middle
  have rearrange := (move.map (pieces D i).walk).append_right (facesIn D i)
  exact ⟨P,p ++ q,move.symm.flatten.trans perm,r,w.trans
    ⟨rearrange.length_eq,fun _ e => ⟨_,rearrange.mem_iff.mp e,.refl _⟩,
      fun _ e => ⟨_,rearrange.mem_iff.mpr e,.refl _⟩⟩⟩

theorem count :
    (A.hidden D).length + (facesIn D i).length + (pieces D i).keys.length =
      (pieces D i).edges.length := by
  let S := pieces D i
  have one (j) : (A.arm D j).others.length + (S.item j).1.inner.length + 1 =
      (S.item j).1.edges.length := by
    have e := (S.item j).2.euler
    have l := (A.arm D j).U.split.length_eq
    have k := (A.arm D j).split.length_eq
    rw [List.length_cons] at l k
    change (piece D i j).1.vertices.length + (S.item j).1.inner.length = _ at e
    omega
  have sum (ks : List (Key i)) : (ks.flatMap (fun j => (A.arm D j).others)).length +
      (ks.flatMap (fun j => (S.item j).1.inner)).length + ks.length =
        (ks.flatMap (fun j => (S.item j).1.edges)).length := by
    induction ks with
    | nil => rfl
    | cons j ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons]
      have := one j
      omega
  exact sum S.keys

include A ind h two in
theorem extract (eu : G.vertices.length + G.inner.length = G.edges.length + 1) :
    ∃ T : Skeleton (pieces D i),
      G.outer.IsRotated T.graph.outer ∧ SameRows G.vertices T.graph.vertices ∧
      SameRows (G.outer :: G.inner) (T.graph.outer :: T.graph.inner) := by
  obtain ⟨vs,p,v⟩ := A.stars D
  obtain ⟨P,ls,q,o,w⟩ := exposed A D ind h two
  have eq : vs.length + ls.length = (pieces D i).keys.length + 1 := by
    have a := v.length
    have b := w.length
    have c := A.count D
    have e := (edges D i).length_eq
    simp only [List.length_cons,List.length_append,List.length_map] at a b
    omega
  let T : Skeleton (pieces D i) :=
    ⟨A.arm D,A.arm_left D,A.arm_right D,P,vs,ls,names_nodup D i,p,q,eq⟩
  have k : T.block = A.star D := by
    funext x
    rcases x with ⟨j,_|_⟩ <;> rfl
  refine ⟨T,o,?_,w⟩
  change SameRows G.vertices (vs.map (List.flatMap T.block) ++ A.hidden D)
  rw [k]
  exact v

end ConvexOrthogonal.Oracle.Seam.Disk
