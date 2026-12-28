import ConvexOrthogonal.GeneralBiconnected.OracleExtraction

/-! §5.3, le:compatible-R-oracle, the cut direction. From the
incidence readout of a real parent representation, derive the layout
records and the two boundary correspondences. The prescribed sectors
between consecutive blocks must agree with the original representation,
and the unselected lenses must be cap-free on their type-O sides.
There is no assumption of a feasible flow or of a layout cost. -/

namespace ConvexOrthogonal.Oracle.Wiring
open PartialShape Seam
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {T : S.Skeleton} {u v : PoleSpec (Dart E)} {q : State u v}
  {r : D → Option Letter} {z : K → Item E} {i : Item E} {pin : D → Option Int}
  [DecidableEq J] [DecidableEq E]

namespace Readout

theorem closed (rd : W.Readout q T i) (full : W.CoversFaces) (wr : B.Written S r z)
    (join : B.sites.Joins S r W.joins) : ClosedRows A r z := by
  intro l hl
  rcases List.mem_append.mp (full.mem_iff.mp hl) with hm | hm
  · obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp hm
    have same := wr.correspond.cycle (xs:=xs) (fun _ m =>
      join _ (List.mem_append_right _ (List.mem_flatten.mpr ⟨xs,hx,m⟩)))
    have eq := same.cyclic [] [] .I
    simp only [List.nil_append,List.append_nil] at eq
    have ok : Join.Closed .I (i.2.shape.boundary (S.walk xs)) :=
      (i.2.internal _ (rd.inner _ hx)).2
    rw [← rd.shape,S.cycle] at ok
    exact ⟨eq.1.symm.trans ok.1,eq.2.1.mp ok.2⟩
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hm
    exact (wr j).face hj

theorem corresponds (rd : W.Readout q T i) (wr : B.Written S r z)
    (join : B.sites.Joins S r W.joins) : A.Corresponds r z i := by
  constructor
  · have h := wr.correspond.path W.paths.l (xs:=W.paths.ls) (fun _ hx =>
      join _ (List.mem_append_left _ (List.mem_append_right _ hx)))
    rw [W.left,← S.open_path,← Seam.left,rd.shape,rd.left] at h
    exact h.flip
  · have h := wr.correspond.path W.paths.r (xs:=W.paths.rs) (fun _ hx =>
      join _ (List.mem_append_left _ (List.mem_append_left _ hx)))
    rw [W.right,← S.open_path,← Seam.right,rd.shape,rd.right] at h
    exact h.flip

theorem values (rd : W.Readout q T i) (idx : B.Indexed A q)
    (read : ∀ d, readSignal r (name pin d) = sectorSize (r d))
    (join : B.sites.Joins S r W.joins) (x : J × Bank) :
    T.values q x = (W.block q pin x).map (readSignal r) := by
  have one : T.entry q x = readSignal r (W.start q pin x) := by
    rw [Skeleton.entry,start,rd.expand.paths]
    split
    · rfl
    · rename_i nr
      split
      · rfl
      · rename_i nl
        rw [read]
        exact congrArg sectorSize (join _ (W.mem_joins idx nr nl))
  have tail : (T.branchAt x).tail.map (S.item x.1).2.angle =
      ((B.model x.1).inner A x.2).map Nat.cast := (rd.expand.children x.1).tail x.2
  rw [Skeleton.values,one,tail,block,List.map_cons,List.map_map]
  rfl

theorem sectors (rd : W.Readout q T i) (idx : B.Indexed A q)
    (full : W.Complete q pin) (wr : B.Written S r z)
    (valid : ∀ d, (A.prescription d).Allows (r d))
    (join : B.sites.Joins S r W.joins) {ds} (hd : ds ∈ A.vertices) : SectorSum ds r := by
  rcases full.rows _ hd with ⟨j,hj⟩ | ⟨xs,hx,e⟩
  · exact (wr j).artificial hj
  have read := (rd.closed full.faces wr join).read full.marks valid
  have values (ls : List (J × Bank)) :
      ls.flatMap (T.values q) = (ls.flatMap (W.block q pin)).map (readSignal r) := by
    induction ls with
    | nil => rfl
    | cons x ls ih =>
      rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih,rd.values idx read join]
  obtain ⟨eq,mem⟩ := rd.vertices xs (by rw [rd.expand.vertices]; exact hx)
  have old := i.2.sectors _ mem
  rw [eq,values,e.read r,List.map_map] at old
  have one : ds.map (readSignal r ∘ name pin) = ds.map (sectorSize ∘ r) :=
    List.map_congr_left (fun d _ => read d)
  rw [one] at old
  exact old

theorem cutOf (rd : W.Readout q T i) (idx : B.Indexed A q) (rows : A.Indexed q)
    (full : W.Complete q pin)
    (free : ∀ j x, B.model j = .lens x → Lens.CapFree (S.item j).2)
    (compatible : ∀ x ∈ W.joins, (A.prescription (B.before x)).Allows (S.join x)) :
    A.CutOf i := by
  have cut : B.Cut A S :=
    ⟨rd.keys,fun j => (rd.items j).1,fun j _ _ => (rd.items j).2,free⟩
  obtain ⟨f,z,s,pos,real,wr,join,keep⟩ := full.faces.write idx rows cut compatible
  have closed := rd.closed full.faces wr join
  have valid := full.valid closed keep
  have recs : A.Records f z s := ⟨pos,real,
    fun _ m => ⟨rd.sectors idx full wr valid join m,fun d _ => valid d⟩,
    closed,fun _ m => full.flat valid z m⟩
  refine ⟨f,z,s,recs,rd.corresponds wr join,?_⟩
  have e := S.cost rd.edges.symm
  rw [rd.shape] at e
  exact Nat.le_trans (wr.cost idx rd.keys) (Nat.le_of_eq e.symm)

end Readout
end ConvexOrthogonal.Oracle.Wiring
