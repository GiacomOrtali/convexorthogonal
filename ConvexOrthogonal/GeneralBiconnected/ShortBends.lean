import ConvexOrthogonal.GeneralBiconnected.OracleInterface

/-!
# §5.4. Bounding every incoming offset

For any partial representation, shorten the turns on each real edge,
using both incident face words. This also handles bridges. The modified
representation preserves the exact state and all angle records. Thus
every finite minimum for a region can be bounded independently of how
its decomposition was computed.
-/
namespace ConvexOrthogonal.PartialShape
variable {E : Type} {G : Plane E} {u v : PoleSpec (Dart E)} {s : State u v}

private theorem infix_boundary (z : Shape E) {d : Dart E} {l : List (Dart E)}
    (h : d ∈ l) : List.IsInfix (z.turns d) (z.boundary l) := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp h
  exact ⟨z.boundary a ++ (z.sector d).toList,z.boundary b,
    by simp [Shape.boundary,Shape.chunk,List.append_assoc]⟩

private theorem infix_side (z : Shape E) {d : Dart E} {l : Side E}
    (h : d ∈ l.darts) : List.IsInfix (z.turns d) (l.word z) := by
  rcases List.mem_cons.mp h with rfl | h
  · exact List.infix_append_left
  obtain ⟨a,b,eq⟩ := infix_boundary z h
  exact ⟨z.turns l.start ++ a,b,by simp [Side.word,List.append_assoc,← eq]⟩

theorem turn_type (p : PartialShape G) {d : Dart E} (hd : d.1 ∈ G.edges) :
    ∃ t, Admissible t (p.shape.turns d) := by
  obtain ⟨l,hl,mem⟩ := List.mem_flatten.mp
    (p.partition.walks.mem_iff.mpr ((Plane.mem_darts d _).mpr hd))
  rcases List.mem_cons.mp hl with rfl | hl
  · rw [p.cut] at mem
    rcases List.mem_append.mp mem with hr | hl
    · exact ⟨_,p.right_ok.infix_of (infix_side p.shape hr)⟩
    · exact ⟨_,p.left_ok.infix_of (infix_side p.shape hl)⟩
  have hw : Admissible .I (p.shape.boundary l) :=
    ⟨((cyclicNoPair_iff ..).mp (p.internal l hl).2.2).1,by simp⟩
  exact ⟨_,hw.infix_of (infix_boundary p.shape mem)⟩

private theorem two_sides {w : Word} (hl : ∃ t, Admissible t w)
    (hr : ∃ t, Admissible t (bar w)) :
    ∃ k : PairType, Admissible k.left w ∧ Admissible k.right (bar w) := by
  obtain ⟨a,h⟩ := hl
  obtain ⟨b,t⟩ := hr
  cases a <;> cases b
  · exact ⟨.II,h,t⟩
  · exact ⟨.IO,h,t⟩
  · exact ⟨.OI,h,t⟩
  · exact ⟨.OI,h,⟨(noPair_bar _ _).mpr h.1,by intro bad; contradiction⟩⟩

theorem short_edge (p : PartialShape G) (e : E) (he : e ∈ G.edges) :
    ∃ w, SameInContext (p.shape.bends e) w ∧
      SameInContext (bar (p.shape.bends e)) (bar w) ∧
      w.length ≤ (p.shape.bends e).length ∧ w.length ≤ 7 := by
  obtain ⟨k,a,b⟩ := two_sides (w:=p.shape.bends e)
    (p.turn_type (d:=(e,false)) he) (p.turn_type (d:=(e,true)) he)
  obtain ⟨w,l,r,sl,sr,le,bound⟩ := Chain.shorten_chain 4 k (p.shape.bends e)
    ((Chain.bounded_four ..).mpr a) ((Chain.bounded_four ..).mpr b)
  exact ⟨w,same_context a l.1 sl.symm,same_context b r.1 sr.symm,le,bound⟩

private theorem short_shape (p : PartialShape G) : ∃ z : Shape E,
    z.sector = p.shape.sector ∧
    (∀ d, SameInContext (p.shape.turns d) (z.turns d)) ∧
    G.cost z ≤ G.cost p.shape ∧ G.cost z ≤ 7 * G.edges.length := by
  have exists_word (e) : ∃ w, SameInContext (p.shape.bends e) w ∧
      SameInContext (bar (p.shape.bends e)) (bar w) ∧
      w.length ≤ (p.shape.bends e).length ∧ (e ∈ G.edges → w.length ≤ 7) := by
    by_cases h : e ∈ G.edges
    · obtain ⟨w,x,y,l,c⟩ := p.short_edge e h
      exact ⟨w,x,y,l,fun _ => c⟩
    · exact ⟨_,SameInContext.self _,SameInContext.self _,Nat.le_refl _,fun i => (h i).elim⟩
  obtain ⟨w,ok⟩ := Classical.axiomOfChoice exists_word
  let z : Shape E := ⟨p.shape.sector,w⟩
  refine ⟨z,rfl,?_,?_⟩
  · rintro ⟨e,b⟩
    cases b
    · exact (ok e).1
    · exact (ok e).2.1
  · have aux (l : List E) (sub : l ⊆ G.edges) :
        (l.map (fun e => (w e).length)).sum ≤
          (l.map (fun e => (p.shape.bends e).length)).sum ∧
        (l.map (fun e => (w e).length)).sum ≤ 7 * l.length := by
      induction l with
      | nil => simp
      | cons e l ih =>
        have a := (ok e).2.2.1
        have b := (ok e).2.2.2 (sub List.mem_cons_self)
        specialize ih (fun _ hm => sub (List.mem_cons_of_mem _ hm))
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
        omega
    exact aux G.edges (fun _ h => h)

private theorem side_claim {x y : Word} {k : PathType}
    (eq : SameInContext x y) (ok : Admissible k x) :
    Admissible k y ∧ summary y = summary x := by
  have h : summary x = summary y ∧ (Admissible k x ↔ Admissible k y) ∧ caps x = caps y := by
    simpa using eq.linear [] [] k
  exact ⟨h.2.1.mp ok,h.1.symm⟩

theorem HasState.shorten {p : PartialShape G} (h : p.HasState s) :
    ∃ z : PartialShape G, z.HasState s ∧ z.left = p.left ∧ z.right = p.right ∧
      z.angle = p.angle ∧ G.cost z.shape ≤ G.cost p.shape ∧
      G.cost z.shape ≤ 7 * G.edges.length := by
  obtain ⟨z,sector,turn,le,bd⟩ := short_shape p
  have face (l : List (Dart E)) : SameInContext (p.shape.boundary l) (z.boundary l) := by
    induction l with
    | nil => exact SameInContext.self _
    | cons d l ih =>
      have same : SameInContext (p.shape.sector d).toList (z.sector d).toList := by
        rw [sector]
        exact SameInContext.self _
      exact (same.append (turn d)).append ih
  have side (l : Side E) : SameInContext (l.word p.shape) (l.word z) :=
    (turn l.start).append (face l.rest)
  obtain ⟨hl,el⟩ := side_claim (side p.left) p.left_ok
  obtain ⟨hr,er⟩ := side_claim (side p.right) p.right_ok
  have inner (l) (mem : l ∈ G.inner) :
      (∀ d ∈ l, p.angle d = sectorSize (z.sector d)) ∧
        rot (z.boundary l) = 4 ∧ CyclicNoPair .F (z.boundary l) := by
    obtain ⟨ang,r,c⟩ := p.internal l mem
    have hc := (face l).cyclic [] [] .I
    simp only [List.nil_append,List.append_nil] at hc
    exact ⟨sector ▸ ang,hc.1.symm.trans r,hc.2.1.mp c⟩
  let q : PartialShape G := ⟨z,p.angle,p.left,p.right,p.kind,p.partition,p.euler,
    p.sectors,p.sizes,inner,p.cut,by rw [Side.measured,sector]; exact p.left_measured,
    by rw [Side.measured,sector]; exact p.right_measured,hl,hr⟩
  exact ⟨q,⟨h.1,el.trans h.2.1,er.trans h.2.2.1,h.2.2.2⟩,rfl,rfl,rfl,le,bd⟩

end ConvexOrthogonal.PartialShape
