import ConvexOrthogonal.GeneralBiconnected.OracleBundle

/-! §5.3, the cut direction. Compress a single child on its actual
gadget cells. The parent shape can contain arbitrary bend sequences.
In particular, the chain is shortened only here, after the cut. The
result is stable under any changes outside this child's cells. -/

namespace ConvexOrthogonal.Oracle
open PartialShape LensCells Chain
variable {J D K E : Type} {A : Layout D K E} {r f : D → Option Letter}
  {z : K → Item E} {u v : PoleSpec (Dart E)} {q : State u v} {i : Item E}

theorem Small.state (small : Small i) (hs : i.2.HasState q) : q.ThreeCapState := by
  obtain ⟨k,l,r,_⟩ := hs
  unfold State.ThreeCapState
  rw [← k]
  exact ⟨fun h => ⟨i.2.L,h ▸ i.2.left_ok,l,small.1 h⟩,
    fun h => ⟨i.2.R,h ▸ i.2.right_ok,r,small.2 h⟩⟩

namespace Component
variable {m : Component D K E}

def cells : Component D K E → List D
  | .frozen _ => []
  | .chain x => x.cells.left ++ x.cells.right
  | .lens x => x.cells.cells

/-- Only the frozen components refer to the array of frozen items.
Every non-frozen lens must really be cap-free on its type-O banks. -/
def Eligible (m : Component D K E) (z : K → Item E) (i : Item E) : Prop :=
  match m with
  | .frozen k => i = z k
  | .chain _ => Small i
  | .lens _ => Lens.CapFree i.2

def Written (m : Component D K E) (r : D → Option Letter) (z : K → Item E) (i : Item E) :
    Prop :=
  match m with
  | .frozen k => i = z k
  | .chain x => x.cells.Balanced r ∧
      SameInContext i.2.L (read r x.cells.left) ∧ SameInContext i.2.R (read r x.cells.right) ∧
      Layout.charge (x.cells.paid x.path.left.rest.length) r ≤ Item.cost i
  | .lens x => x.cells.Installed r (read r x.cells.left) (read r x.cells.right) ∧
      SameInContext i.2.L (read r x.cells.left) ∧ SameInContext i.2.R (read r x.cells.right) ∧
      x.fee ≤ Item.cost i

theorem Written.price_le (h : m.Written r z i) : m.price r z ≤ Item.cost i := by
  cases m with
  | frozen k => change i = z k at h; rw [h]; exact Nat.le_refl _
  | chain | lens => exact h.2.2.2

theorem Written.word (h : m.Written r z i) (b : Bank) :
    SameInContext (side i b) (text r z (m.material.slots b)) := by
  cases m with
  | frozen k =>
    change i = z k at h
    rw [h]
    exact (Material.Restored.frozen k).word b
  | chain | lens =>
    cases b
    · rw [material,Material.slots,text_slots]; exact h.2.1
    · rw [material,Material.slots,text_slots]; exact h.2.2.1

private theorem read_congr {ds : List D} (eq : ∀ d ∈ ds, f d = r d) :
    read f ds = read r ds := by
  rw [ChainCells.read_entries,ChainCells.read_entries,List.map_congr_left eq]

private theorem sum_congr {ds : List D} (eq : ∀ d ∈ ds, f d = r d) (h : SectorSum ds r) :
    SectorSum ds f := by
  have e : ds.map (sectorSize ∘ f) = ds.map (sectorSize ∘ r) :=
    List.map_congr_left fun d hd => congrArg sectorSize (eq d hd)
  rw [SectorSum,e]
  exact h

private theorem in_triples {d w : D} {t : Option (D × D)} {ds : List D}
    (hd : ds ∈ triples w t) (hx : d ∈ ds) : d = w ∨ d ∈ ends t := by
  cases t with
  | none => simp [triples] at hd
  | some p =>
    obtain rfl := List.mem_singleton.mp hd
    exact List.mem_cons.mp hx

private theorem in_artificial {d : D} {c : LensCells D} {ds : List D}
    (hd : ds ∈ c.artificial) (hx : d ∈ ds) : d ∈ c.cells := by
  simp only [artificial,List.mem_cons,List.mem_append] at hd
  rcases hd with rfl | rfl | hu | hv
  · simp [LensCells.cells] at hx ⊢; grind
  · simp [LensCells.cells] at hx ⊢; grind
  · have := in_triples hu hx
    simp [LensCells.cells]; grind
  · have := in_triples hv hx
    simp [LensCells.cells]; grind

theorem Written.transport (h : m.Written r z i) (eq : ∀ d ∈ m.cells, f d = r d) :
    m.Written f z i := by
  cases m with
  | frozen => exact h
  | chain x =>
    obtain ⟨bal,l,t,cost⟩ := h
    have hl := fun d (hd : d ∈ x.cells.left) => eq d (List.mem_append_left _ hd)
    have hr := fun d (hd : d ∈ x.cells.right) => eq d (List.mem_append_right _ hd)
    have bal' : x.cells.Balanced f := by
      intro p hp
      apply sum_congr _ (bal _ hp)
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hl _ (List.mem_map.mpr ⟨p,hp,rfl⟩)
      · obtain rfl := List.mem_singleton.mp hd
        exact hr _ (List.mem_reverse.mpr (List.mem_map.mpr ⟨p,hp,rfl⟩))
    refine ⟨bal',?_,?_,?_⟩
    · rw [read_congr hl]; exact l
    · rw [read_congr hr]; exact t
    · rw [bal'.charge,List.map_congr_left hl,← bal.charge]; exact cost
  | lens x =>
    obtain ⟨ins,l,t,cost⟩ := h
    have all (d) (hd : d ∈ x.cells.inner ++ x.cells.left ++ x.cells.right) :
        f d = r d := eq d ((cells_perm _).mem_iff.mpr hd)
    have hl := read_congr (fun d hd => all d (List.mem_append_left _ (List.mem_append_right _ hd)))
    have hr := read_congr (fun d hd => all d (List.mem_append_right _ hd))
    have hi := read_congr (fun d hd => all d (List.mem_append_left _ (List.mem_append_left _ hd)))
    refine ⟨⟨?_,?_,?_,?_,rfl,rfl⟩,?_,?_,cost⟩
    · rw [eq _ (by simp [cells,LensCells.cells])]; exact ins.w
    · rw [eq _ (by simp [cells,LensCells.cells])]; exact ins.z
    · exact fun ds hd => sum_congr (fun d hx => eq d (in_artificial hd hx)) (ins.vertices ds hd)
    · rw [hi]; exact ins.face
    · rw [hl]; exact l
    · rw [hr]; exact t

theorem compress (ready : m.Ready A q) (ins : m.Installed A i) (el : m.Eligible z i)
    (nd : m.cells.Nodup) (r : D → Option Letter) :
    ∃ f, m.Written f z i ∧ ∀ d ∉ m.cells, f d = r d := by
  have ports := ins.positioned
  have mem := ins.member
  cases m with
  | frozen => exact ⟨r,el,fun _ _ => rfl⟩
  | chain x =>
    obtain ⟨s,hs,_⟩ := ports
    obtain ⟨e,pl,pr⟩ := mem
    have lists : x.path.Lists i.1 := by rw [e]; exact x.path.lists
    obtain ⟨ha,le,re,ce⟩ := lists.expose x.ports pl pr hs
    have hx := (three_iff_four (Small.state el hs) _).mpr ha
    obtain ⟨w,⟨hl,hr,sl,sr⟩,len,cheap⟩ := hx.shorten
    obtain ⟨g,hg,l,t,cg⟩ := Gadget.realize x.path.left.rest.length 6 w len
    obtain ⟨f,bal,lf,rf,fc,rest⟩ := x.cells.install r nd hg x.path.left.rest.length
    obtain ⟨_,_,_,_,bl,br,al,ar⟩ := hx
    rw [l] at lf
    rw [t] at rf
    refine ⟨f,⟨bal,?_,?_,?_⟩,rest⟩
    · rw [lf,← le]
      exact same_context bl.1 hl.1 (al.trans sl.symm)
    · rw [rf,← re]
      exact same_context br.1 hr.1 (ar.trans sr.symm)
    · rw [fc,cg]
      exact Nat.le_trans cheap (Nat.le_of_eq ce)
  | lens x =>
    obtain ⟨s,hs,_,_,kind⟩ := ports
    obtain ⟨fix,rot,conn,nc,reg⟩ := mem
    obtain ⟨_,fee⟩ := ready
    have w : Lens.Embedding.Witness x.graph i.2 s x.role :=
      ⟨fix,rot,conn,nc,reg.sides hs.2.2.2.1 hs.2.2.2.2,hs,hs.1.trans kind,el⟩
    obtain ⟨⟨n,hc,le⟩,l,t,a,b,h,_,_,tr⟩ :=
      Lens.Embedding.collapse x.hu x.hv x.iu x.iv w x.portU.block_perm x.portV.block_perm
    rw [x.du,x.dv] at h
    obtain ⟨f,hf,keep⟩ := x.cells.install r nd h
    obtain rfl := Option.some.inj (hc.symm.trans fee)
    refine ⟨f,⟨?_,?_,?_,le⟩,keep⟩
    · rw [hf.first,hf.second]; exact hf
    · rw [hf.first]; exact tr.2.2.1
    · rw [hf.second]; exact tr.2.2.2

end Component
end ConvexOrthogonal.Oracle
