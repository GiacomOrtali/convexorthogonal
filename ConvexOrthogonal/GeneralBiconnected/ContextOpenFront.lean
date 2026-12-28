import ConvexOrthogonal.GeneralBiconnected.ContextOpenPieces

/-! §4.1 le:21(b). Cut an extracted cyclic list at the prescribed
initial dart of a linear path, then cancel its whole row. -/
namespace ConvexOrthogonal.Oracle.Seam.OpenDisk
variable {E J : Type} {S : Seam J E} {ws : List (List (J × Bank))}
  {l : Side E} {rs hs : List (List (Dart E))}

private theorem cancel {a b : List (Dart E)} (rot : a.IsRotated b)
    (same : SameRows (a :: rs) (b :: hs)) (nonempty : a ≠ [])
    (n : (a :: rs).flatten.Nodup) (m : (b :: hs).flatten.Nodup) :
    SameRows rs hs := by
  obtain ⟨d,k⟩ := List.exists_mem_of_ne_nil _ nonempty
  rw [List.flatten_cons,List.nodup_append] at n m
  refine ⟨Nat.succ.inj same.length,?_,?_⟩
  · intro l ml
    obtain ⟨t,mt,e⟩ := same.toRight _ (List.mem_cons_of_mem _ ml)
    rcases List.mem_cons.mp mt with rfl | u
    · exact (n.2.2 d k d (List.mem_flatten.mpr
        ⟨_,ml,e.mem_iff.mpr (rot.mem_iff.mp k)⟩) rfl).elim
    exact ⟨_,u,e⟩
  intro l ml
  obtain ⟨t,mt,e⟩ := same.toLeft _ (List.mem_cons_of_mem _ ml)
  rcases List.mem_cons.mp mt with rfl | u
  · exact (m.2.2 d (rot.mem_iff.mp k) d (List.mem_flatten.mpr ⟨_,ml,e.mem_iff.mp k⟩) rfl).elim
  exact ⟨_,u,e⟩

private theorem flatten_walk (S : Seam J E) (w : List (List (J × Bank))) :
    (w.map S.walk).flatten = S.walk w.flatten := by
  induction w with
  | nil => rfl
  | cons a t ih => rw [List.map_cons,List.flatten_cons,ih,List.flatten_cons,walk,walk,walk,
      List.flatMap_append]

theorem expose (same : SameRows (l.darts :: rs) (ws.map S.walk ++ hs))
    (n : (l.darts :: rs).flatten.Nodup) (m : (ws.map S.walk ++ hs).flatten.Nodup)
    (start : ∀ j, l.start ∈ (S.route j).darts → l.start = (S.route j).start)
    (visible : l.start ∉ hs.flatten) :
    ∃ (x : J × Bank) (xs : List (J × Bank)) (us : List (List (J × Bank))),
      l.darts = S.walk (x :: xs) ∧ ws.flatten.Perm ((x :: xs) ++ us.flatten) ∧
      SameRows rs (us.map S.walk ++ hs) ∧ (us.map S.walk ++ hs).flatten.Nodup := by
  obtain ⟨t,mt,r⟩ := same.toRight _ List.mem_cons_self
  have present := r.mem_iff.mp (show l.start ∈ l.darts from List.mem_cons_self)
  obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ((List.mem_append.mp mt).resolve_right
    (fun h => visible (List.mem_flatten.mpr ⟨_,h,present⟩)))
  obtain ⟨u,v,rfl⟩ := List.mem_iff_append.mp ma
  have re : (u ++ a :: v).Perm (a :: (u ++ v)) := List.perm_middle
  have perm : ((u ++ a :: v).map S.walk ++ hs).Perm
      (S.walk a :: ((u ++ v).map S.walk ++ hs)) := (re.map S.walk).append_right _
  have n' := perm.flatten.nodup m
  have rest := cancel r (same.trans
    ⟨perm.length_eq,fun _ e => ⟨_,perm.mem_iff.mp e,.refl _⟩,
      fun _ e => ⟨_,perm.mem_iff.mpr e,.refl _⟩⟩) (List.cons_ne_nil _ _) n n'
  obtain ⟨x,mx,hx⟩ := List.mem_flatMap.mp present
  obtain ⟨j,k,rfl⟩ := List.mem_iff_append.mp mx
  have rotate : (S.walk (j ++ x :: k)).IsRotated (S.walk (x :: (k ++ j))) := by
    change (S.walk (j ++ x :: k)).IsRotated (S.walk ((x :: k) ++ j))
    rw [walk,walk,List.flatMap_append,List.flatMap_append]
    exact List.isRotated_append
  refine ⟨x,k ++ j,u ++ v,?_,re.flatten.trans
    (List.perm_append_comm.append_right _),rest,?_⟩
  · apply SameCut.same_start (List.nodup_append.mp (by rwa [List.flatten_cons] at n)).1
      (r.trans rotate)
    exact congrArg some (start x hx)
  · rw [List.flatten_cons] at n'
    exact (List.nodup_append.mp n').2.1

theorem packed_nodup {p : Item E} (A : Pieces p S)
    (perm : ws.flatten.Perm (incidences S.keys)) :
    (ws.map S.walk ++ inside S).flatten.Nodup := by
  have per (j) : ((S.route (j,.right)).darts ++ (S.route (j,.left)).darts ++
      (S.item j).1.inner.flatten).Perm (Plane.darts (S.item j).1.edges) := by
    have h := (S.item j).2.partition.walks
    rw [List.flatten_cons,(S.item j).2.cut] at h
    exact h
  have h := grouping S (fun x => (S.route x).darts) (fun j => (S.item j).1.inner) per
  have t : (Plane.darts p.1.edges).Perm (Plane.darts S.edges) := A.edges.symm.flatMap_right _
  rw [List.flatten_append,flatten_walk]
  exact ((t.trans h).trans (List.perm_append_comm.trans
    ((perm.symm.flatMap_right _).append_right _))).nodup
      (Plane.darts_nodup _ p.2.partition.unique)

end ConvexOrthogonal.Oracle.Seam.OpenDisk
