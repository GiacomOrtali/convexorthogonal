import ConvexOrthogonal.GeneralBiconnected.LensPatch

/-! §5.2, le:intrinsic-lens. Transport the first-turn and sector-exchange
moves along the two paths of the given plane assignment. The recursion
passes through only straight edges and flat pairs, and does not change
the cyclic order of any vertex or any face. -/
namespace ConvexOrthogonal.Lens.Boundary
open Letter
variable {E : Type} {G : Plane E} {p : PartialShape G} {d e : Dart E}
  {i j : Side E} {ds : List (Dart E)}

private def finish (j : Side E) (d : Dart E) : Side E := ⟨j.start,j.rest ++ [d.twin]⟩

private theorem wi (z : Shape E) : (finish j d).word z =
    j.word z ++ (z.sector d.twin).toList ++ bar (z.turns d) := by
  simp [Side.word,finish,Shape.boundary,Shape.chunk,twin_turns]

private theorem wo (z : Shape E) : (Side.mk d (e :: ds)).word z =
    z.turns d ++ (z.sector e).toList ++ (Side.mk e ds).word z := by
  simp [Side.word,Shape.boundary,Shape.chunk]

private theorem nd (h : Sweep p (finish j d) d (e :: ds)) :
    d ∉ (e :: ds) ++ j.darts ∧ d.twin ∉ (e :: ds) ++ j.darts ∧ e ∉ j.darts := by
  have hn := h.distinct
  have he : (finish j d).darts = j.darts ++ [d.twin] := rfl
  rw [he,List.cons_append,← List.append_assoc,List.nodup_cons,List.nodup_append] at hn
  refine ⟨fun hm => hn.1 (List.mem_append_left _ hm),?_,?_⟩
  · exact fun hm => hn.2.2.2 _ hm _ List.mem_cons_self rfl
  · intro hm
    exact (List.nodup_cons.mp hn.2.1).1 (List.mem_append_right _ hm)

private theorem next_pair (h : Sweep p (finish j d) d (e :: ds)) :
    ∃ v ∈ G.vertices, d.twin ∈ v ∧ e ∈ v ∧ d.twin ≠ e := by
  obtain ⟨v,hv,step⟩ := h.trace.first
  exact ⟨v,hv,(next_mem step).1,(next_mem step).2,fun eq =>
    (nd h).2.1 (eq.symm ▸ (List.mem_cons_self : e ∈ (e :: ds) ++ j.darts))⟩

private theorem delete_bend (h : Sweep p (finish j d) d (e :: ds))
    {w} (hd : p.shape.turns d = F :: w) :
    ∃ z f, Patch p (finish j d) ⟨d,e :: ds⟩ z f := by
  obtain ⟨z,hv,away,sec,hz⟩ := shorten p d
  have keep (x) (hx : x ∈ (e :: ds) ++ j.darts) := away x
    (fun eq => (nd h).1 (eq ▸ hx)) (fun eq => (nd h).2.1 (eq ▸ hx))
  have hi := same_word j (fun _ hx => keep _ (List.mem_append_right _ hx))
  have ho := same_word ⟨e,ds⟩ (fun _ hx => keep _ (List.mem_append_left _ hx))
  refine ⟨z,p.angle,hv,?_,⟨rfl,by rw [sec]⟩,⟨rfl,by rw [sec]⟩,?_,.inl ?_⟩
  · exact fun x hx => away x (by intro eq; apply hx; simp [Side.darts,eq])
      (by intro eq; apply hx; simp [Side.darts,finish,eq])
  · rw [wi,wi,hi,sec,hz,hd]
    simp [bar,Letter.flip]
  · rw [wo,wo,ho,sec,hz,hd]
    simp

private theorem replace_angles (h : Sweep p (finish j d) d (e :: ds))
    (hd : p.shape.turns d = []) (hi : p.shape.sector d.twin = some T)
    (out : Option Letter) (total : sectorSize none + sectorSize out =
      sectorSize (some T) + sectorSize (p.shape.sector e))
    (cases : (p.shape.sector e = some F ∧ out = none) ∨
      (p.shape.sector e = none ∧ out = some T)) :
    ∃ z f, Patch p (finish j d) ⟨d,e :: ds⟩ z f := by
  obtain ⟨v,hv,hm,he,ne⟩ := next_pair h
  have ai := h.measI d.twin (by simp [finish])
  have ao := h.measO e List.mem_cons_self
  obtain ⟨z,f,hz,away,turns,si,so⟩ := redistribute (p:=p) hv hm he ne none out
    (by rw [ai,ao,hi]; exact total)
  have keep (x) (hx : x ∈ j.darts) :=
    away x (fun eq => (nd h).2.1 (List.mem_append_right _ (eq ▸ hx)))
      (fun eq => (nd h).2.2 (eq ▸ hx))
  have kept := keep j.start List.mem_cons_self
  have ho : (Side.mk e ds).word z = (Side.mk e ds).word p.shape := by
    apply Side.Inherited.word_eq
    refine ⟨fun x _ => turns x,?_⟩
    intro x hx
    have ax : x ≠ d.twin := fun eq => (nd h).2.1 (List.mem_append_left _
      (List.mem_cons_of_mem _ (eq ▸ hx)))
    have ne' : x ≠ e := by
      intro eq
      have n := (List.nodup_cons.mp (List.nodup_cons.mp h.distinct).2).1
      exact n (List.mem_append_left _ (eq ▸ hx))
    exact (away x ax ne').2.1
  have dn : d ≠ e := fun eq => (nd h).1 (eq.symm ▸
    (List.mem_cons_self : e ∈ (e :: ds) ++ j.darts))
  have nt : d ≠ d.twin := by
    rcases d with ⟨a,b⟩
    cases b <;> simp [Dart.twin]
  refine ⟨z,f,hz,?_,⟨kept.1,kept.2.1⟩,⟨(away d nt dn).1,(away d nt dn).2.1⟩,?_,?_⟩
  · exact fun x hx => away x (by intro eq; apply hx; simp [Side.darts,finish,eq])
      (by intro eq; apply hx; simp [Side.darts,eq])
  · rw [wi,wi,same_word j keep,si,turns,hi,hd]
    simp [bar]
  · rw [wo,wo,ho,so,turns,hd]
    rcases cases with ⟨e₁,e₂⟩ | ⟨e₁,e₂⟩ <;> simp [e₁,e₂]

private theorem extend_flat (h : Sweep p (finish j d) d (e :: ds))
    (hd : p.shape.turns d = []) (hi : p.shape.sector d.twin = none)
    (ho : p.shape.sector e = none) {z f} (patch : Patch p j ⟨e,ds⟩ z f) :
    Patch p (finish j d) ⟨d,e :: ds⟩ z f := by
  obtain ⟨d₁,d₂,_⟩ := patch.away d (nd h).1
  have de := (patch.away d (nd h).1).2.2
  have di := (patch.away d.twin (nd h).2.1).2.1
  have eo : z.sector e = p.shape.sector e := patch.startO.2
  refine ⟨patch.valid,?_,patch.startI,⟨d₁,d₂⟩,?_⟩
  · intro x hx
    apply patch.away
    intro hm
    apply hx
    have he : (finish j d).darts = j.darts ++ [d.twin] := rfl
    simp only [Side.darts,List.mem_append,List.mem_cons] at hm
    simp [finish,Side.darts]
    grind
  · unfold Branch.Change
    rw [wi,wi,wo,wo,di,eo,de,hi,ho,hd]
    simpa [bar,Branch.Change] using patch.change

theorem move (h : Sweep p i d ds)
    (hl : (i.word p.shape).getLast? = some T)
    (hr : ((Side.mk d ds).word p.shape).head? = some F) :
    ∃ z f, Patch p i ⟨d,ds⟩ z f := by
  induction ds generalizing i d with
  | nil => exact False.elim (last_step h)
  | cons e ds ih =>
    obtain ⟨ys,hys⟩ := split_in h
    let j : Side E := ⟨i.start,ys⟩
    have he : i = finish j d := by simp [finish,j,← hys]
    rw [he] at h hl ⊢
    rw [wi] at hl
    rw [wo] at hr
    cases hd : p.shape.turns d with
    | cons x w =>
      have : x = F := by simpa [hd] using hr
      subst x
      exact delete_bend h hd
    | nil =>
      have il : p.shape.sector d.twin = none ∨ p.shape.sector d.twin = some T := by
        cases hh : p.shape.sector d.twin with
        | none => exact .inl rfl
        | some x =>
          have : x = T := by simpa [bar,hd,hh] using hl
          exact .inr (congrArg some this)
      have ir : p.shape.sector e = none ∨ p.shape.sector e = some F := by
        cases hh : p.shape.sector e with
        | none => exact .inl rfl
        | some x =>
          have : x = F := by simpa [hd,hh] using hr
          exact .inr (congrArg some this)
      obtain ⟨v,hv,hm,hk,ne⟩ := next_pair h
      have angles := room_or_pair p hv hm hk ne
      rw [h.measI d.twin (by simp [finish]),h.measO e List.mem_cons_self] at angles
      rcases il with hi | hi <;> rcases ir with ho | ho
      · rw [hi,ho] at angles
        have pair := (angles.resolve_left (by decide)).2
        obtain ⟨z,f,patch⟩ := ih (shrink h j rfl rfl hv pair)
          (by simpa [hd,hi,bar] using hl) (by simpa [hd,ho] using hr)
        exact ⟨z,f,extend_flat h hd hi ho patch⟩
      · rw [hi,ho] at angles
        rcases angles with h | ⟨h,_⟩ <;> exact absurd h (by decide)
      · exact replace_angles h hd hi (some T) (by rw [ho]; rfl) (.inr ⟨ho,rfl⟩)
      · exact replace_angles h hd hi none (by rw [ho]; rfl) (.inl ⟨ho,rfl⟩)

end ConvexOrthogonal.Lens.Boundary

