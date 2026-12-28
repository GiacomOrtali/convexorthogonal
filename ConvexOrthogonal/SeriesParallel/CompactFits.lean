import ConvexOrthogonal.SeriesParallel.CompactTape

/-! §4.5 th:28. The two open pole blocks are distinguished.
Every other vertex already has its rotation and all its angles. -/
namespace ConvexOrthogonal.Recover.Compact.Tape
open PortRecord Region
variable {E : Type} {G H : Plane E} {u v w : PoleSpec (Dart E)}
    {s : State u v} {p : PartialShape G} {q : PartialShape H}
    {a : PortRecord w} {d : Dart E} {z : Shape E} {f : Dart E → Int}
    {t : Option Letter} {l : Tape E}

def angles (f : Dart E → Int) (r : List (Dart E)) :=
  r.map fun x => (f x).toNat

def chunks (es : List E) (z : Shape E) := es.map (fun x => (x,z.bends x))

structure Fits (l : Tape E) (p : PartialShape G) (s : State u v) : Prop where
  words : l.words = chunks G.edges p.shape
  vertices : G.vertices.Perm (s.portU.block :: s.portV.block :: l.rows.map Prod.fst)
  turns : ∀ r ∈ l.rows, r.2 = angles p.angle r.1

def Fits.child (h : Fits l p s) (st : p.HasState s) : Parallel.Child p s.portU s.portV where
  U := ⟨[],s.portU.block,s.portV.block :: l.rows.map Prod.fst,h.vertices,
    List.append_nil _,st.2.2.2.1,.inr rfl⟩
  V := ⟨[],s.portV.block,s.portU.block :: l.rows.map Prod.fst,
    h.vertices.trans (.swap _ _ _),List.append_nil _,st.2.2.2.2,.inl rfl⟩
  others := l.rows.map Prod.fst
  split := .refl _

theorem Fits.words_of (h : Fits l p s) (copy : ∀ e ∈ G.edges, z.bends e = p.shape.bends e) :
    l.words = chunks G.edges z := by
  rw [h.words,chunks,chunks]
  exact List.map_congr_left (fun e he => congrArg (e,·) (copy e he).symm)

theorem Fits.series (h : Fits l p s) (c : Series.Piece p d a)
    (keep : ∀ row ∈ l.rows, row.1 ∈ c.others) (copy : Series.Copy p d z f t) :
    ∀ row ∈ l.rows, row.2 = angles f row.1 := by
  intro r hr
  rw [h.turns _ hr,angles,angles]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨he,hd⟩ := c.other (keep r hr) hx
  exact congrArg Int.toNat (copy.rest _ he hd).1.symm

theorem Fits.parallel (h : Fits l p s) (st : p.HasState s) (copy : Parallel.Copy p z f) :
    ∀ row ∈ l.rows, row.2 = angles f row.1 := by
  intro r hr
  rw [h.turns _ hr,angles,angles]
  refine List.map_congr_left fun x hx => ?_
  have mem : r.1 ∈ (h.child st).others := List.mem_map.mpr ⟨r,hr,rfl⟩
  obtain ⟨he,hu,hv⟩ := (h.child st).other mem hx
  exact congrArg Int.toNat (copy.rest _ he hu hv).1.symm

theorem cut_angles (c : Series.Piece p d a) (copy : Series.Copy p d z f t) :
    angles f a.block = ticks t :: a.insideSectors := by
  have hn := (List.nodup_append.mp a.nodup).1
  obtain ⟨r,eq⟩ := List.head?_eq_some_iff.mp c.matchesAt.spec.1.1
  rw [c.matchesAt.spec.2.1,eq,angles,List.map_cons,copy.angle]
  apply congrArg (List.cons (ticks t))
  rw [eq,List.nodup_cons] at hn
  change r.map (fun x => (f x).toNat) = r.map (fun x => (p.angle x).toNat)
  refine List.map_congr_left fun x hx => ?_
  have he : x.1 ∈ G.edges := (Plane.mem_darts _ _).mp
    (c.vertices.mem_iff.mp (List.mem_append_left _ (by rw [eq]; exact List.mem_cons_of_mem _ hx)))
  exact congrArg Int.toNat (copy.rest _ he (fun e => hn.1 (e ▸ hx))).1

end ConvexOrthogonal.Recover.Compact.Tape
