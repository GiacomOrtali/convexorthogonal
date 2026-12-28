import ConvexOrthogonal.SeriesParallel.Removal

/-! §4.1 `le:22`. Delete the two darts from the incidence partitions,
join the two facial walks, and merge sectors at the two affected poles. -/
namespace ConvexOrthogonal.Plane.Removal
variable {E : Type} {G : Plane E} {d : Dart E} (r : Removal G d)

def graph : Plane E :=
  ⟨r.edges, (r.R.start :: r.ur) :: (r.L.start :: r.vr) :: r.vertices,
    r.inner, r.R.darts ++ r.L.darts⟩

private theorem dart_perm (es : List E) {fs : List E} (h : es.Perm fs) :
    (darts es).Perm (darts fs) := by
  exact (h.map (fun e => [(e,false),(e,true)])).flatten

private theorem front (x : Dart E) (es : List E) :
    (darts (x.1 :: es)).Perm (x :: x.twin :: darts es) := by
  obtain ⟨e,b⟩ := x
  cases b with
  | false => exact .refl _
  | true => exact List.Perm.swap _ _ _

private theorem frontTwo {a b s t : List (Dart E)} {ls zs : List (List (Dart E))}
    {x y : Dart E} (hl : ls.Perm (a :: b :: zs))
    (ha : After a x s) (hb : After b y t) :
    ls.flatten.Perm (x :: y :: (s ++ t ++ zs.flatten)) := by
  apply hl.flatten.trans
  rw [List.flatten_cons,List.flatten_cons,List.append_assoc]
  apply (ha.perm.append (hb.perm.append (.refl _))).trans
  exact List.Perm.cons _ List.perm_middle

theorem partitions (h : G.Partitions) : r.graph.Partitions := by
  have hw := frontTwo (List.Perm.cons G.outer r.fs) r.outerCut r.innerCut
  have hv := frontTwo r.vs r.atU r.atV
  have hd := (dart_perm G.edges r.es).trans (front d r.edges)
  have he := (List.nodup_cons.mp (r.es.nodup h.unique)).2
  refine ⟨he,?_,?_⟩
  · have hh := hv.symm.trans (h.vertices.trans (hd.trans (List.Perm.swap _ _ _)))
    have hh' := hh.cons_inv.cons_inv
    rw [List.append_assoc] at hh'
    exact hh'
  · exact (hw.symm.trans (h.walks.trans hd)).cons_inv.cons_inv

theorem euler (h : G.vertices.length + G.inner.length = G.edges.length + 1) :
    r.graph.vertices.length + r.graph.inner.length = r.graph.edges.length + 1 := by
  rw [r.vs.length_eq,r.fs.length_eq,r.es.length_eq] at h
  simp [graph] at h ⊢
  omega

private theorem sum_perm {u v : List Int} (h : u.Perm v) : u.sum = v.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h g => exact h.trans g

theorem cost (s : Shape E) : G.cost s = (s.bends d.1).length + r.graph.cost s := by
  have h := r.es.map (fun e => ((s.bends e).length : Int))
  have hs := sum_perm h
  have nat (es : List E) :
      (es.map (fun e => ((s.bends e).length : Int))).sum =
      ((es.map (fun e => (s.bends e).length)).sum : Int) := by
    induction es <;> simp_all only [List.map_nil, List.sum_nil, List.map_cons, List.sum_cons,
      Int.natCast_add, Int.natCast_zero]
  rw [nat, nat, List.map_cons, List.sum_cons] at hs
  unfold Plane.cost
  change _ = _ + (r.edges.map _).sum
  omega

variable {s : Shape E}

private theorem perm_sector {xs ys : List (Dart E)} (h : xs.Perm ys) (hp : SectorSum xs s.sector) :
    SectorSum ys s.sector :=
  (sum_perm (h.map (sectorSize ∘ s.sector))).symm.trans hp

theorem u_sector (hc : G.Convex s) : SectorSum (d.twin :: r.R.start :: r.ur) s.sector :=
  perm_sector r.atU.perm (hc.1 _ (r.vs.mem_iff.mpr (by simp)))

theorem v_sector (hc : G.Convex s) : SectorSum (d :: r.L.start :: r.vr) s.sector :=
  perm_sector r.atV.perm (hc.1 _ (r.vs.mem_iff.mpr (by simp)))

private theorem split_unique {x y : Dart E} {xs ys zs : List (Dart E)}
    (h : ((x :: xs) ++ (y :: ys) ++ zs).Nodup) :
    x ≠ y ∧ ∀ d ∈ xs ++ ys ++ zs, d ≠ x ∧ d ≠ y := by
  have hn := (List.Perm.cons x (List.perm_middle (a:=y) (l₁:=xs) (l₂:=ys ++ zs))).nodup
    (by simpa only [List.append_assoc, List.cons_append] using h)
  simp only [List.nodup_cons, List.mem_cons, not_or] at hn
  refine ⟨hn.1.1, ?_⟩
  rw [List.append_assoc]
  intro d hd
  exact ⟨fun e => hn.1.2 (e ▸ hd),fun e => hn.2.1 (e ▸ hd)⟩

theorem vertex_distinct (h : G.Partitions) :
    r.R.start ≠ r.L.start ∧ ∀ x ∈ r.ur ++ r.vr ++ r.vertices.flatten,
      x ≠ r.R.start ∧ x ≠ r.L.start := by
  have hp := r.partitions h
  have hv := hp.vertices.symm.nodup (darts_nodup _ hp.unique)
  apply split_unique
  rw [List.append_assoc]
  exact hv

theorem walk_distinct (h : G.Partitions) :
    r.R.start ≠ r.L.start ∧ ∀ x ∈ r.R.rest ++ r.L.rest ++ r.inner.flatten,
      x ≠ r.R.start ∧ x ≠ r.L.start := by
  have hp := r.partitions h
  have hv := hp.walks.symm.nodup (darts_nodup _ hp.unique)
  exact split_unique hv

variable [DecidableEq E]

def angle (s : Shape E) (x : Dart E) : Int :=
  sectorSize (s.sector x) +
    if x = r.R.start then sectorSize (s.sector d.twin)
    else if x = r.L.start then sectorSize (s.sector d) else 0

theorem angle_u (s : Shape E) : r.angle s r.R.start =
    sectorSize (s.sector r.R.start) + sectorSize (s.sector d.twin) := by simp [angle]

theorem angle_v (s : Shape E) (h : G.Partitions) : r.angle s r.L.start =
    sectorSize (s.sector r.L.start) + sectorSize (s.sector d) := by
  simp [angle, Ne.symm (r.vertex_distinct h).1]

theorem unchanged (s : Shape E) {x : Dart E} (h : x ≠ r.R.start ∧ x ≠ r.L.start) :
    r.angle s x = sectorSize (s.sector x) := by simp [angle,h.1,h.2]

theorem sectors (h : G.Partitions) (hc : G.Convex s) :
    ∀ l ∈ r.graph.vertices, (l.map (r.angle s)).sum = 4 := by
  have same (l : List (Dart E)) (hl : l ⊆ r.ur ++ r.vr ++ r.vertices.flatten) :
      l.map (r.angle s) = l.map (sectorSize ∘ s.sector) :=
    List.map_congr_left (fun x hx => r.unchanged s ((r.vertex_distinct h).2 x (hl hx)))
  have hu := r.u_sector hc
  have hv := r.v_sector hc
  simp only [SectorSum, List.map_cons, List.sum_cons, Function.comp_apply] at hu hv
  intro l hl
  change l ∈ (_ :: _) :: (_ :: _) :: _ at hl
  simp only [List.mem_cons] at hl
  rcases hl with rfl | rfl | hm
  · rw [List.map_cons,List.sum_cons,angle_u,same r.ur (by intro x hx; simp [hx])]
    omega
  · rw [List.map_cons,List.sum_cons,angle_v r s h,same r.vr (by intro x hx; simp [hx])]
    omega
  · have hp : l ⊆ r.vertices.flatten := fun _ hx => List.mem_flatten.mpr ⟨_,hm,hx⟩
    rw [same l (fun x hx => List.mem_append.mpr (.inr (hp hx)))]
    exact hc.1 _ (r.vs.mem_iff.mpr (by simp [hm]))

omit [DecidableEq E] in
private theorem tail_nonneg (s : Shape E) (ds : List (Dart E)) :
    0 ≤ (ds.map (sectorSize ∘ s.sector)).sum := by
  induction ds with
  | nil => exact Int.le_refl _
  | cons x ds ih =>
    rw [List.map_cons,List.sum_cons,Function.comp_apply]
    have := sectorSize_bounds (s.sector x)
    omega

theorem sizes (h : G.Partitions) (hc : G.Convex s) (x : Dart E) :
    1 ≤ r.angle s x ∧ r.angle s x ≤ 4 := by
  by_cases hu : x = r.R.start
  · subst x
    rw [angle_u]
    have he := r.u_sector hc
    simp only [SectorSum,List.map_cons,List.sum_cons,Function.comp_apply] at he
    have := tail_nonneg s r.ur
    have := sectorSize_bounds (s.sector r.R.start)
    have := sectorSize_bounds (s.sector d.twin)
    omega
  by_cases hv : x = r.L.start
  · subst x
    rw [angle_v r s h]
    have he := r.v_sector hc
    simp only [SectorSum,List.map_cons,List.sum_cons,Function.comp_apply] at he
    have := tail_nonneg s r.vr
    have := sectorSize_bounds (s.sector r.L.start)
    have := sectorSize_bounds (s.sector d)
    omega
  rw [r.unchanged _ ⟨hu,hv⟩]
  have := sectorSize_bounds (s.sector x)
  omega

end ConvexOrthogonal.Plane.Removal

