import ConvexOrthogonal.GeneralBiconnected.LensStem

/-! §5.2, le:intrinsic-lens. Primitive changes in a plane assignment:
remove the first bend in the specified direction, or redistribute the
two exposed sectors at a vertex. Verify angle bounds, conservation and
the cost on the entire edge list. -/
namespace ConvexOrthogonal.Lens.Boundary
variable {E : Type} {G : Plane E} {p : PartialShape G} {d e : Dart E}
  {i o : Side E} {z : Shape E} {f : Dart E → Int}

structure Valid (p : PartialShape G) (z : Shape E) (f : Dart E → Int) : Prop where
  sizes : ∀ x ∈ Plane.darts G.edges, 1 ≤ f x ∧ f x ≤ 4
  sum : ∀ v ∈ G.vertices, (v.map f).sum = 4
  measure : ∀ x, p.angle x = sectorSize (p.shape.sector x) → f x = sectorSize (z.sector x)
  cost : G.cost z ≤ G.cost p.shape

def Same (p : PartialShape G) (z : Shape E) (f : Dart E → Int) (x : Dart E) : Prop :=
  f x = p.angle x ∧ z.sector x = p.shape.sector x ∧ z.turns x = p.shape.turns x

structure Patch (p : PartialShape G) (i o : Side E) (z : Shape E) (f : Dart E → Int) : Prop where
  valid : Valid p z f
  away : ∀ x ∉ o.darts ++ i.darts, Same p z f x
  startI : f i.start = p.angle i.start ∧ z.sector i.start = p.shape.sector i.start
  startO : f o.start = p.angle o.start ∧ z.sector o.start = p.shape.sector o.start
  change : Branch.Change (i.word p.shape) (o.word p.shape) (i.word z) (o.word z)

theorem same_word (s : Side E) (h : ∀ x ∈ s.darts, Same p z f x) : s.word z = s.word p.shape :=
  Side.Inherited.word_eq ⟨fun x hx => (h x hx).2.2,fun x hx =>
    (h x (List.mem_cons_of_mem _ hx)).2.1⟩

private theorem sum_eq {a b : List Int} (h : a.Perm b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ ih ik => exact ih.trans ik

private theorem two {x y : Dart E} {l : List (Dart E)}
    (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) : ∃ rest, l.Perm (x :: y :: rest) := by
  obtain ⟨m,n,rfl⟩ := List.mem_iff_append.mp hx
  have h : y ∈ x :: (m ++ n) := List.perm_middle.mem_iff.mp hy
  obtain ⟨a,b,he⟩ := List.mem_iff_append.mp ((List.mem_cons.mp h).resolve_left ne.symm)
  exact ⟨a ++ b,List.perm_middle.trans (.cons _ (by rw [he]; exact List.perm_middle))⟩

private theorem preserved {v : List (Dart E)} (hv : v ∈ G.vertices) (hd : d ∈ v)
    (he : e ∈ v) (ne : d ≠ e)
    (eq : f d + f e = p.angle d + p.angle e)
    (other : ∀ x, x ≠ d → x ≠ e → f x = p.angle x) :
    ∀ l ∈ G.vertices, (l.map f).sum = 4 := by
  intro l hl
  by_cases same : l = v
  · subst l
    obtain ⟨rest,hp⟩ := two hd he ne
    have nd := hp.nodup (nodup p.partition hv)
    rw [List.nodup_cons,List.nodup_cons] at nd
    have hr : rest.map f = rest.map p.angle := by
      apply List.map_congr_left
      intro x hx
      exact other x (fun h => nd.1 (List.mem_cons_of_mem _ (h ▸ hx)))
        (fun h => nd.2.1 (h ▸ hx))
    have sums := p.sectors v hv
    rw [sum_eq (hp.map p.angle),List.map_cons,List.map_cons,List.sum_cons,List.sum_cons] at sums
    rw [sum_eq (hp.map f),List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,hr]
    omega
  have heq : l.map f = l.map p.angle :=
    List.map_congr_left fun x hx => other x
      (fun h => same (unique p.partition hl hv hx (h ▸ hd)))
      (fun h => same (unique p.partition hl hv hx (h ▸ he)))
  rw [heq,p.sectors _ hl]

/-- Change just the specified pair of sectors. -/
theorem redistribute {v : List (Dart E)} (hv : v ∈ G.vertices) (hd : d ∈ v)
    (he : e ∈ v) (ne : d ≠ e) (l r : Option Letter)
    (eq : sectorSize l + sectorSize r = p.angle d + p.angle e) :
    ∃ (z : Shape E) (f : Dart E → Int), Valid p z f ∧
      (∀ x, x ≠ d → x ≠ e → Same p z f x) ∧
      (∀ x, z.turns x = p.shape.turns x) ∧ z.sector d = l ∧ z.sector e = r := by
  classical
  let z : Shape E := ⟨fun x => if x = d then l else if x = e then r else p.shape.sector x,
    p.shape.bends⟩
  let f (x) := if x = d then sectorSize l else if x = e then sectorSize r else p.angle x
  have away (x) (hx : x ≠ d) (hy : x ≠ e) : Same p z f x :=
    ⟨by simp [f,hx,hy],by simp [z,hx,hy],rfl⟩
  refine ⟨z,f,⟨?_,?_,?_,Nat.le_refl _⟩,away,fun _ => rfl,by simp [z],by simp [z,ne.symm]⟩
  · intro x hx
    have := p.sizes _ hx
    have := sectorSize_bounds l
    have := sectorSize_bounds r
    unfold f
    split <;> first | omega | split <;> omega
  · exact preserved hv hd he ne (by simpa [f,ne.symm] using eq)
      (fun x hx hy => (away x hx hy).1)
  · intro x hx
    simp only [f,z]
    split <;> first | rfl | split <;> first | rfl | exact hx

private theorem bend_cost (a b : Shape E) (edges : List E)
    (h : ∀ x, (a.bends x).length ≤ (b.bends x).length) :
    (edges.map (fun x => (a.bends x).length)).sum ≤
    (edges.map (fun x => (b.bends x).length)).sum := by
  induction edges with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (h x) ih

theorem shorten (p : PartialShape G) (d : Dart E) :
    ∃ z : Shape E, Valid p z p.angle ∧
      (∀ x, x ≠ d → x ≠ d.twin → Same p z p.angle x) ∧ z.sector = p.shape.sector ∧
      z.turns d = (p.shape.turns d).tail := by
  classical
  let w := (p.shape.turns d).tail
  let a := if d.2 then bar w else w
  let z : Shape E := ⟨p.shape.sector,fun e => if e = d.1 then a else p.shape.bends e⟩
  have len : a.length ≤ (p.shape.bends d.1).length := by
    cases hb : d.2 <;> simp [a,w,Shape.turns,hb]
  have cost : G.cost z ≤ G.cost p.shape := by
    apply bend_cost z p.shape G.edges
    intro x
    by_cases h : x = d.1
    · simpa [z,h] using len
    · simp [z,h]
  refine ⟨z,⟨p.sizes,p.sectors,fun _ h => h,cost⟩,?_,rfl,?_⟩
  · intro x hx hy
    have he : x.1 ≠ d.1 := by
      rcases x with ⟨e,b⟩
      rcases d with ⟨e',b'⟩
      intro hh
      change e = e' at hh
      subst e'
      cases b <;> cases b' <;> simp [Dart.twin] at hx hy
    exact ⟨rfl,rfl,by simp [z,Shape.turns,he]⟩
  · change z.turns d = w
    cases hb : d.2 <;> simp [Shape.turns,z,hb,a]

end ConvexOrthogonal.Lens.Boundary

