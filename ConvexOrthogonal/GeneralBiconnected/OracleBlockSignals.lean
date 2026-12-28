import ConvexOrthogonal.GeneralBiconnected.OracleBlockProfile
import ConvexOrthogonal.GeneralBiconnected.OracleBlockEntry

/-! §5.3. On the two parent vertices, every child is frozen. The
cyclic-order filter, the common angle profile and the prescriptions
of the entering corners imply the ordered sector equations of the
two parent records. -/
namespace ConvexOrthogonal.Oracle.Wiring
open Angles Prescriptions
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v p : PoleSpec (Dart E)} {q : State u v}
  {s : A.Setting} {a : PortRecord p} {pin : D → Option Int}
  {src : D → Source} {ns : List Nat}

private theorem unique_banks {js : List J} (nd : js.Nodup) : (Seam.incidences js).Nodup := by
  induction js with
  | nil => exact List.nodup_nil
  | cons j js ih =>
    obtain ⟨out,h⟩ := List.nodup_cons.mp nd
    rw [Seam.incidences,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨by simp,ih h,?_⟩
    intro x hx y hy e
    subst y
    obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp hy
    simp at hx m
    rcases hx with rfl | rfl <;> simp at m <;> exact out (m.symm ▸ hi)

theorem acceptsPole.blocks_eq {xs} (h : acceptsPole B A s xs a) :
    blocks B (A.update s src ns) xs = a.block := by
  have locked := locked_iff.mp h.1
  have pos := h.2.1
  rw [locked_orders locked,List.mem_singleton] at pos
  rw [pos]
  unfold blocks
  apply congrArg (fun f => xs.flatMap f)
  funext x
  cases B.model x.1 <;> cases x.2 <;> rfl

variable [DecidableEq E] [DecidableEq D] [DecidableEq J]

def Pins (W : Wiring B A) (q : State u v) (s : A.Setting) (pin : D → Option Int) : Prop :=
  ∀ x ∈ W.joins, ∀ t, W.enforce q s (B.before x) = .prescribed t →
    pin (B.before x) = some (sectorSize t)

private def tick (A : Layout D K E) (q : State u v) (s : A.Setting) (d : Dart E) :
    Signal D := .inr (A.valuation q s d)

omit [DecidableEq D] [DecidableEq J] in
private theorem data (fill : A.Filled q s) (all : ∀ k, k ∈ A.keys)
    {x : J × Bank} {k} (m : B.model x.1 = .frozen k) :
    ∃ (d : Dart E) (ds : List (Dart E)),
      (B.model x.1).fixedBlock (A.update s src ns) x.2 = d :: ds ∧
      (B.model x.1).entrances A s x.2 = [d] ∧
      ((B.model x.1).inner (A.update s src ns) x.2).map
        (fun n : Nat => (Sum.inr n : Signal D)) = ds.map (tick A q s) ∧
      (d ∈ (s k).1.order ∨ d ∈ (s k).2.order) := by
  have one {w : PoleSpec (Dart E)} {r : PortRecord w}
      (read : r.sectors = (Angles.next r.order).map (A.valuation q s)) :
      ∃ d ds, r.block = d :: ds ∧ r.block.take 1 = [d] ∧
        r.insideSectors.map (fun n : Nat => (Sum.inr n : Signal D)) = ds.map (tick A q s) ∧
        d ∈ r.order := by
    obtain ⟨d,ds,e⟩ := List.exists_cons_of_ne_nil (show r.block ≠ [] from
      fun t => w.inside_ne (r.block_perm.symm.trans (List.Perm.of_eq t)).eq_nil)
    refine ⟨d,ds,e,by rw [e]; rfl,?_,List.mem_append_left _ (by rw [e]; exact List.mem_cons_self)⟩
    rw [Angles.inside read e,List.map_map]
    rfl
  rcases x with ⟨j,b⟩
  change B.model j = _ at m
  simp only [m]
  cases b
  · obtain ⟨d,ds,e,h,u,inV⟩ := one ((fill.values all).2.2 k).2
    exact ⟨d,ds,e,h,u,.inr inV⟩
  · obtain ⟨d,ds,e,h,u,inU⟩ := one ((fill.values all).2.2 k).1
    exact ⟨d,ds,e,h,u,.inl inU⟩

private theorem outer (fill : A.Filled q s) (all : ∀ k, k ∈ A.keys)
    (pins : W.Pins q s pin) (nd : (W.joins.map B.before).Nodup)
    (idx : B.Indexed (A.update s src ns) q)
    {x : J × Bank} {k} (m : B.model x.1 = .frozen k)
    (nr : x ≠ W.paths.r) (nl : x ≠ W.paths.l) :
    (W.update s src ns).block q pin x =
      ((B.model x.1).fixedBlock (A.update s src ns) x.2).map (tick A q s) := by
  obtain ⟨d,ds,e,one,inside,member⟩ := data (src:=src) (ns:=ns) fill all m
  have hit : x ∈ W.joins := (W.update s src ns).mem_joins idx nr nl
  obtain ⟨t,fix,h⟩ := fill.prescribed all member
  have pinEq := pins _ hit t (by rw [W.enforce_in q s nd hit,one,fix])
  rw [block,e,List.map_cons,inside]
  change ((if x = W.paths.r then Sum.inr _ else if x = W.paths.l then Sum.inr _
    else name pin (B.before x)) :: _) = _
  rw [ite_eq_right nr,ite_eq_right nl,name,pinEq,tick,h]
  cases t with
  | none => rfl
  | some t => cases t <;> rfl

private theorem tail (fill : A.Filled q s) (all : ∀ k, k ∈ A.keys)
    (pins : W.Pins q s pin) (nd : (W.joins.map B.before).Nodup)
    (idx : B.Indexed (A.update s src ns) q)
    {xs} (fixed : frozen B xs) (nr : W.paths.r ∉ xs) (nl : W.paths.l ∉ xs) :
    xs.flatMap ((W.update s src ns).block q pin) =
      (blocks B (A.update s src ns) xs).map (tick A q s) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,e⟩ := fixed _ List.mem_cons_self
    simp only [List.mem_cons,not_or] at nr nl
    obtain ⟨a,b⟩ := nr
    obtain ⟨c,d⟩ := nl
    specialize ih (fun _ m => fixed _ (List.mem_cons_of_mem _ m)) b d
    unfold blocks at *
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih,
      outer fill all pins nd idx e (Ne.symm a) (Ne.symm c)]

private theorem ordered (fill : A.Filled q s) (all : ∀ k, k ∈ A.keys)
    (pins : W.Pins q s pin) (nd : (W.joins.map B.before).Nodup)
    (idx : B.Indexed (A.update s src ns) q)
    {x xs} (locked : acceptsPole B A s (x :: xs) a)
    (read : a.sectors = (Angles.next a.order).map (A.valuation q s))
    (m : x :: xs ∈ W.vertices) (nr : W.paths.r ∉ xs) (nl : W.paths.l ∉ xs) :
    (W.update s src ns).Ordered q pin a x := by
  have fixed := locked_iff.mp locked.1
  have eq := locked.blocks_eq (src:=src) (ns:=ns)
  refine ⟨[],x :: xs,m,by simp,by simpa using fixed,by simpa using eq,?_⟩
  obtain ⟨k,h⟩ := fixed x List.mem_cons_self
  obtain ⟨d,ds,one,_,inside,_⟩ := data (src:=src) (ns:=ns) fill all h
  have e : a.block = d :: (ds ++ blocks B (A.update s src ns) xs) := by
    rw [← eq,blocks,List.flatMap_cons,one]
    rfl
  rw [List.append_nil,List.flatMap_cons,block,List.cons_append,List.drop_succ_cons,
    List.drop_zero,inside,tail fill all pins nd idx (fun _ t => fixed _ (List.mem_cons_of_mem _ t))
      nr nl,Angles.inside read e,List.map_append,List.map_append,List.map_map,List.map_map]
  rfl

theorem Front.matched (F : W.Front) (keep : F.check q s)
    (all : ∀ k, k ∈ A.keys) (pins : W.Pins q s pin) (nd : (W.joins.map B.before).Nodup)
    (idx : B.Indexed (A.update s src ns) q) (mark : Marked (A.update s src ns) pin)
    (ordinary : ∀ xs ∈ F.rest, ∃ ds ∈ A.vertices,
      (xs.flatMap ((W.update s src ns).block q pin)).Perm (ds.map (name pin))) :
    (W.update s src ns).Matched q pin := by
  unfold check at keep
  obtain ⟨fill,u,v,_⟩ := of_decide_eq_true keep
  have unique := W.atVertices.symm.nodup (unique_banks idx.unique)
  rw [F.eq,List.flatten_cons,List.flatten_cons,List.cons_append,List.nodup_cons,
    List.mem_append,not_or,List.nodup_append,List.cons_append,List.nodup_cons,
    List.mem_append,not_or] at unique
  have nu : W.paths.l ∉ F.U := fun m =>
    unique.2.2.2 _ m _ List.mem_cons_self rfl
  have nv : W.paths.r ∉ F.V := fun m =>
    unique.1.2 (List.mem_cons_of_mem _ (List.mem_append_left _ m))
  have a : F.first ∈ W.vertices := by rw [F.eq]; exact List.mem_cons_self
  have b : F.second ∈ W.vertices := by rw [F.eq]; exact List.mem_cons_of_mem _ List.mem_cons_self
  obtain ⟨hu,hv,_⟩ := fill.values all
  refine ⟨mark,ordered fill all pins nd idx u hu a unique.1.1 nu,
    ordered fill all pins nd idx v hv b nv unique.2.2.1.1.1,?_⟩
  intro xs m
  change xs ∈ W.vertices at m
  rw [F.eq] at m
  rcases List.mem_cons.mp m with rfl | m
  · exact .inl ⟨F.atU,.inl (List.Perm.of_eq (u.blocks_eq (src:=src) (ns:=ns)))⟩
  rcases List.mem_cons.mp m with rfl | m
  · exact .inl ⟨F.atV,.inr (List.Perm.of_eq (v.blocks_eq (src:=src) (ns:=ns)))⟩
  exact .inr (ordinary _ m)

end ConvexOrthogonal.Oracle.Wiring
