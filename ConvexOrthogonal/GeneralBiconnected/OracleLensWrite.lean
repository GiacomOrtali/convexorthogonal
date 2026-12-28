import ConvexOrthogonal.GeneralBiconnected.OracleLens

/-! §5.3, the converse lens construction. Given a pair of words of
the lens, install every angle on the named cells, including flat angles.
The construction is local and preserves the assignment on all other
cells. At an attachment identified with an original pole it writes the
single forced right angle. -/

namespace ConvexOrthogonal.Oracle.LensCells
open Letter Lens
variable {D : Type} {c : LensCells D} {r : D → Option Letter}

def ends (e : Option (D × D)) : List D := incoming e ++ outgoing e

def cells (c : LensCells D) : List D := [c.w,c.b,c.z,c.a,c.x,c.y] ++ (ends c.U ++ ends c.V)

def triples (w : D) (e : Option (D × D)) : List (List D) :=
  match e with
  | none => []
  | some (i,j) => [[w,i,j]]

def artificial (c : LensCells D) : List (List D) :=
  [c.a,c.x] :: [c.b,c.y] :: (triples c.w c.U ++ triples c.z c.V)

structure Installed (c : LensCells D) (r : D → Option Letter) (l t : Word) : Prop where
  w : r c.w = some T
  z : r c.z = some T
  vertices : ∀ ds ∈ c.artificial, SectorSum ds r
  face : Join.Closed .I (read r c.inner)
  first : read r c.left = l
  second : read r c.right = t

theorem assign (r : D → Option Letter) {ds : List D} (h : ds.Nodup)
    (xs : List (Option Letter)) (len : ds.length = xs.length) :
    ∃ f : D → Option Letter, ds.map f = xs ∧ ∀ x ∉ ds, f x = r x := by
  classical
  induction ds generalizing xs with
  | nil =>
    have e : xs = [] := List.length_eq_zero_iff.mp len.symm
    exact ⟨r,e.symm,fun _ _ => rfl⟩
  | cons d ds ih =>
    cases xs with
    | nil => simp at len
    | cons x xs =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp h
      obtain ⟨f,eq,rest⟩ := ih nd xs (Nat.succ.inj len)
      let g := fun i => if i = d then x else f i
      have eg : ds.map g = ds.map f := List.map_congr_left (fun i hi =>
        ite_eq_right (fun e : i = d => out (e ▸ hi)))
      refine ⟨g,?_,?_⟩
      · rw [List.map_cons,eg,eq]
        simp [g]
      · intro i hi
        simp only [List.mem_cons,not_or] at hi
        simp [g,hi.1,rest i hi.2]

private def values (e : Option (D × D)) (a : Sectors) : List (Option Letter) :=
  if e.isSome then [a.1,a.2] else []

private theorem len (e : Option (D × D)) (a : Sectors) :
    (ends e).length = (values e a).length := by cases e <;> rfl

private theorem project {w : D} {e : Option (D × D)} {a : Sectors}
    (hw : r w = some T) (h : a ∈ choices (degree e))
    (eq : (ends e).map r = values e a) :
    read r (incoming e) = a.1.toList ∧ read r (outgoing e) = a.2.toList ∧
    ∀ ds ∈ triples w e, SectorSum ds r := by
  cases e with
  | none =>
    have he : a = (none,none) := List.mem_singleton.mp h
    subst a
    exact ⟨rfl,rfl,by simp [triples]⟩
  | some p =>
    change [r p.1,r p.2] = [a.1,a.2] at eq
    simp only [List.cons.injEq] at eq
    refine ⟨?_,?_,?_⟩
    · simp [read,incoming,eq.1]
    · simp [read,outgoing,eq.2.1]
    intro ds hd
    have e : ds = [w,p.1,p.2] := List.mem_singleton.mp hd
    rw [e]
    simp only [SectorSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Function.comp_apply,hw,eq.1,eq.2.1]
    change a ∈ [(some T,none),(none,some T)] at h
    rcases List.mem_cons.mp h with rfl | other
    · decide
    · obtain rfl := List.mem_singleton.mp other
      decide

theorem read_append (r : D → Option Letter) (ds es : List D) :
    read r (ds ++ es) = read r ds ++ read r es := by simp [read]

private theorem arm_word {i o : List D} {d : D} {a b : Option Letter}
    (hi : read r i = a.toList) (ho : read r o = b.toList) (h : r d = some F) :
    read r (i ++ [d] ++ o) = strip [a,some F,b] := by
  rw [read_append,read_append,hi,ho,show read r [d] = [F] by simp [read,h]]
  cases a <;> cases b <;> rfl

theorem install (c : LensCells D) (r : D → Option Letter) (nd : c.cells.Nodup)
    {l t : Word} (h : Reads (degree c.U) (degree c.V) l t) :
    ∃ f, Installed c f l t ∧ ∀ x ∉ c.cells, f x = r x := by
  obtain ⟨a,ha,b,hb,rfl,rfl⟩ := h
  let xs := [some T,some T,some T,some T,some F,some F] ++ (values c.U a ++ values c.V b)
  obtain ⟨f,eq,rest⟩ := assign r nd xs (by
    simp only [cells,xs,List.length_append]
    rw [len c.U a,len c.V b]
    rfl)
  simp only [cells,xs,List.cons_append,List.nil_append,List.map_cons,List.cons.injEq] at eq
  obtain ⟨hw,hb',hz,ha',hx,hy,es⟩ := eq
  rw [List.map_append] at es
  have lu : ((ends c.U).map f).length = (values c.U a).length := by rw [List.length_map,len]
  obtain ⟨iu,ou,tu⟩ := project hw ha (List.append_inj_left es lu)
  obtain ⟨iv,ov,tv⟩ := project hz hb (List.append_inj_right es lu)
  refine ⟨f,⟨hw,hz,?_,?_,arm_word ov iu hy,arm_word ou iv hx⟩,rest⟩
  · intro ds hd
    simp only [artificial,List.mem_cons,List.mem_append] at hd
    rcases hd with rfl | rfl | hu | hv
    · simp only [SectorSum,List.map_cons,List.map_nil,Function.comp_apply,ha',hx]
      decide
    · simp only [SectorSum,List.map_cons,List.map_nil,Function.comp_apply,hb',hy]
      decide
    · exact tu _ hu
    · exact tv _ hv
  · rw [show read f c.inner = [T,T,T,T] by simp [read,inner,hw,ha',hz,hb']]
    exact ⟨rfl,rfl⟩

end ConvexOrthogonal.Oracle.LensCells
