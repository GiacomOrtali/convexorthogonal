import ConvexOrthogonal.SeriesParallel.ChainPlaneRead

/-! §4.2, le:23. Equivalence of the chain and partial-shape semantics
for every prescribed state. The placement on every edge and internal
vertex is arbitrary. In particular there is no bound on the number of
bends of an individual representation. -/

namespace ConvexOrthogonal.Chain.Path
open Assignment
variable {E : Type} {G : Plane E} {c : Path E} {p : PartialShape G}
  {u v : PoleSpec (Dart E)} {s : State u v}

/-- The two poles are the singleton blocks at the ends. -/
def Ports (c : Path E) (u v : PoleSpec (Dart E)) :=
  u.inside = [c.right.start] ∧ v.inside = [c.left.start]

theorem internal_darts (c : Path E) :
    c.middle.flatten.Perm (c.left.rest ++ c.right.rest) :=
  joints_perm _ _

theorem poles (c : Path E) :
    c.left.start ∉ c.middle.flatten ∧ c.right.start ∉ c.middle.flatten := by
  have hn := c.lists.partition.vertices.symm.nodup
    (Plane.darts_nodup _ c.lists.partition.unique)
  obtain ⟨hu,hv⟩ := List.nodup_cons.mp hn
  exact ⟨(List.nodup_cons.mp hv).1,fun h => hu (List.mem_cons_of_mem _ h)⟩

private noncomputable def angle (c : Path E) (z : Shape E) (d : Dart E) : Int := by
  classical
  exact if d ∈ c.middle.flatten then sectorSize (z.sector d) else 4

private theorem interior {d : Dart E} {z : Shape E} (h : d ∈ c.middle.flatten) :
    c.angle z d = sectorSize (z.sector d) := by
  simp [angle,h]

private theorem at_ends (c : Path E) (z : Shape E) :
    c.angle z c.right.start = 4 ∧ c.angle z c.left.start = 4 := by
  simp [angle,c.poles.1,c.poles.2]

noncomputable def Lists.build (h : c.Lists G) (z : Shape E) {k : PairType}
    (val : (c.readout z).Valid) (bl : Admissible k.left (c.readout z).left)
    (br : Admissible k.right (c.readout z).right) : PartialShape G where
  shape := z
  angle := c.angle z
  left := c.left
  right := c.right
  kind := k
  partition := h.partition
  euler := h.euler
  sectors := by
    intro l hl
    rcases h.vertex.mp hl with rfl | rfl | hm
    · simp [(c.at_ends z).1]
    · simp [(c.at_ends z).2]
    · have eq : l.map (c.angle z) = l.map (sectorSize ∘ z.sector) :=
        List.map_congr_left (fun d hd => interior (List.mem_flatten.mpr ⟨_,hm,hd⟩))
      rw [eq]
      exact (read_valid z c.left.start c.left.rest).mp val _ hm
  sizes := by
    intro d _
    unfold angle
    split
    · have := sectorSize_bounds (z.sector d)
      omega
    · decide
  internal := by simp [h.inner]
  cut := h.outer
  left_measured := fun _ hd => interior
    (c.internal_darts.mem_iff.mpr (List.mem_append_left _ hd))
  right_measured := fun _ hd => interior
    (c.internal_darts.mem_iff.mpr (List.mem_append_right _ hd))
  left_ok := by rw [readout,read_left] at bl; exact bl
  right_ok := by rw [readout,read_right] at br; exact br

theorem Lists.realize (h : c.Lists G) (ends : c.Ports u v) {a : Assignment} {k : Nat}
    (ha : Realizes k c.left.rest.length s a) :
    ∃ p : PartialShape G, p.left = c.left ∧ p.right = c.right ∧ p.HasState s ∧
      c.readout p.shape = a ∧ p.L = a.left ∧ p.R = a.right ∧ G.cost p.shape = a.cost := by
  obtain ⟨z,eq⟩ := c.readout_surjective a ha.1
  rw [← eq] at ha
  obtain ⟨_,val,mu,mv,hl,hr,el,er⟩ := ha
  let p := h.build z (k := s.kind) val hl.1 hr.1
  have l : p.L = (c.readout z).left := (read_left z c.left.start c.left.rest).symm
  have r : p.R = (c.readout z).right := (read_right z c.left.start c.left.rest).symm
  refine ⟨p,rfl,rfl,?_,eq,l.trans (congrArg Assignment.left eq),
    r.trans (congrArg Assignment.right eq),(h.cost z).symm.trans (congrArg Assignment.cost eq)⟩
  refine ⟨rfl,(congrArg summary l).trans el,(congrArg summary r).trans er,?_,?_⟩
  · rw [ends.1] at mu
    refine ⟨[c.right.start],⟨rfl,[],_,h.vertex.mpr (.inl rfl),rfl⟩,?_⟩
    change s.portU.Matches _ [] (c.angle z c.right.start).toNat
    rw [(c.at_ends z).1]
    exact mu
  · rw [ends.2] at mv
    refine ⟨[c.left.start],⟨rfl,[],_,h.vertex.mpr (.inr (.inl rfl)),rfl⟩,?_⟩
    change s.portV.Matches _ [] (c.angle z c.left.start).toNat
    rw [(c.at_ends z).2]
    exact mv

theorem Lists.expose (h : c.Lists G) (ends : c.Ports u v) (pl : p.left = c.left)
    (pr : p.right = c.right) (hs : p.HasState s) :
    Realizes 4 c.left.rest.length s (c.readout p.shape) ∧
    (c.readout p.shape).left = p.L ∧ (c.readout p.shape).right = p.R ∧
    (c.readout p.shape).cost = G.cost p.shape := by
  have measured (d : Dart E) (hd : d ∈ c.middle.flatten) :
      p.angle d = sectorSize (p.shape.sector d) := by
    rcases List.mem_append.mp (c.internal_darts.mem_iff.mp hd) with hi | hi
    · exact p.left_measured _ (pl ▸ hi)
    · exact p.right_measured _ (pr ▸ hi)
  have val : (c.readout p.shape).Valid := by
    apply (read_valid _ _ _).mpr
    intro l hl
    have e : l.map p.angle = l.map (sectorSize ∘ p.shape.sector) :=
      List.map_congr_left (fun d hd => measured d (List.mem_flatten.mpr ⟨_,hl,hd⟩))
    exact (congrArg List.sum e.symm).trans (p.sectors _ (h.vertex.mpr (.inr (.inr hl))))
  have el : (c.readout p.shape).left = p.L := by
    rw [readout,read_left,PartialShape.L,pl]
  have er : (c.readout p.shape).right = p.R := by
    rw [readout,read_right,PartialShape.R,pr,right]
  refine ⟨⟨read_count ..,val,port_match _ (by simp [ends.1]),port_match _ (by simp [ends.2]),?_⟩,
    el,er,h.cost _⟩
  rw [el,er,← hs.1,bounded_four,bounded_four]
  exact ⟨p.left_ok,p.right_ok,hs.2.1,hs.2.2.1⟩

def region (c : Path E) : Region E := fun G l r => c.Lists G ∧ l = c.left ∧ r = c.right

/-- Equality of tables on the path with arbitrary edge orientations.
This includes the real-edge case with no interior vertices. -/
theorem table (ends : c.Ports u v) :
    Item.table (Region.items c.region) = Chain.entry (u:=u) (v:=v) 4 c.left.rest.length := by
  funext s
  apply Table.ext
  intro n
  rw [Item.table,Table.exact_below,Chain.entry_below (by simp [ends.1]) (by simp [ends.2])]
  constructor
  · rintro ⟨⟨G,p⟩,⟨⟨h,pl,pr⟩,hs⟩,le⟩
    obtain ⟨ha,_,_,cost⟩ := h.expose ends pl pr hs
    exact ⟨_,ha,by rw [cost]; exact le⟩
  · rintro ⟨a,ha,le⟩
    obtain ⟨p,pl,pr,hs,_,_,_,cost⟩ := c.lists.realize ends ha
    exact ⟨⟨_,p⟩,⟨⟨c.lists,pl,pr⟩,hs⟩,Nat.le_trans (Nat.le_of_eq cost) le⟩

end ConvexOrthogonal.Chain.Path
