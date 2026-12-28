import ConvexOrthogonal.GeneralBiconnected.RigidVisible

/-! §5.3. Global slot accounting before the two cuts. Count every
entering corner, the sectors contributed to the old vertices, the
artificial vertices and the two words of each frozen child. -/
namespace ConvexOrthogonal.Oracle
open Seam
variable {J S K E : Type} {A : Layout S K E} {B : Bundle J S K E} {W : Wiring B A}
  {u v : PoleSpec (Dart E)}

private theorem exchange {T : Type} (a b c d : List T) :
    (a ++ b ++ (c ++ d)).Perm (a ++ c ++ (b ++ d)) := by
  simpa only [List.append_assoc] using
    (((List.perm_append_comm (l₁:=b) (l₂:=c)).append_right d).append_left a)

private theorem paired (ps : List (S × S)) :
    ((ps.map (fun p => [p.1,p.2])).flatten).Perm
      (ps.map Prod.fst ++ ps.map Prod.snd) := by
  induction ps with
  | nil => exact .refl _
  | cons p ps ih =>
    simp only [List.map_cons,List.flatten_cons,List.cons_append,List.nil_append]
    exact ((ih.cons _).trans List.perm_middle.symm).cons _

private def words (ks : List K) : List (Atom S K) :=
  ks.flatMap (fun k => [.inr (k,Bank.left),.inr (k,Bank.right)])

private theorem localCount (m : Component S K E) :
    (m.material.slots .right ++ m.material.slots .left ++ m.extra.flatten).Perm
      ((m.exposedCorners .right ++ m.exposedCorners .left ++ m.auxiliary.flatten).map Sum.inl ++
        words m.key) := by
  classical
  cases m with
  | frozen => exact List.Perm.swap _ _ _
  | chain a =>
    simp only [Component.material,Material.slots,Component.extra,List.flatten_nil,
      List.append_nil,Component.exposedCorners,List.nil_append,Component.auxiliary,
      Component.key,words,List.flatMap_nil,ChainCells.left,ChainCells.right]
    rw [← List.map_append]
    exact (((List.reverse_perm _).append_right _).trans
      (List.perm_append_comm.trans (paired _).symm)).map _
  | lens a =>
    apply List.perm_iff_count.mpr
    intro z
    simp only [Component.material,Material.slots,Component.extra,Component.exposedCorners,
      Component.auxiliary,Component.key,words,List.flatMap_nil]
    generalize a.cells = c
    rcases c with ⟨w,a,z,k,x,y,(_|⟨u,v⟩),(_|⟨i,j⟩)⟩ <;>
      simp [LensCells.exposed,LensCells.left,LensCells.right,LensCells.inner,
        LensCells.incoming,LensCells.outgoing,LensCells.artificial,LensCells.triples,
        List.count_cons] <;> ac_rfl

private theorem one (B : Bundle J S K E) (j : J) :
    ((incidences [j]).flatMap B.sites.entry ++ (B.model j).extra.flatten).Perm
      (((incidences [j]).flatMap B.visible ++ (B.model j).auxiliary.flatten).map Sum.inl ++
        words (B.model j).key) := by
  simp only [incidences,List.flatMap_cons,List.flatMap_nil,List.append_nil,Sites.entry,
    Bundle.visible,List.cons_append,List.map_cons,List.map_append,List.append_assoc]
  apply List.Perm.cons
  refine List.perm_middle.trans (List.Perm.trans ?_ List.perm_middle.symm)
  apply List.Perm.cons
  simpa only [Sites.block,Bundle.sites,List.map_append,List.append_assoc] using localCount (B.model j)

private theorem bankCount (B : Bundle J S K E) (ks : List J) :
    ((incidences ks).flatMap B.sites.entry ++ (ks.flatMap (fun j => (B.model j).extra)).flatten).Perm
      (((incidences ks).flatMap B.visible ++
        (ks.flatMap (fun j => (B.model j).auxiliary)).flatten).map Sum.inl ++
        words (ks.flatMap (fun j => (B.model j).key))) := by
  induction ks with
  | nil => exact .refl _
  | cons j ks ih =>
    have h : incidences (j :: ks) = incidences [j] ++ incidences ks := rfl
    rw [h,List.flatMap_append,List.flatMap_cons,List.flatten_append,List.flatMap_append,
      List.flatMap_cons,List.flatten_append,List.flatMap_cons,words,List.flatMap_append]
    refine (exchange _ _ _ _).trans (((one B j).append ih).trans ((exchange _ _ _ _).trans ?_))
    apply List.Perm.append_right
    rw [← List.map_append]
    exact (exchange _ _ _ _).map _

theorem Wiring.CoversFaces.tally (f : W.CoversFaces) (inactive : A.inactive = [])
    (split : (B.keys.flatMap (fun j => (B.model j).key)).Perm A.keys) (q : State u v) :
    (Sum.inl (B.before W.paths.r) :: Sum.inl (B.before W.paths.l) ::
      (A.rows q).flatMap Prod.snd).Perm
    ((W.vertices.flatten.flatMap B.visible ++
      (B.keys.flatMap (fun j => (B.model j).auxiliary)).flatten).map Sum.inl ++
       A.keys.flatMap (fun k => [.inr (k,.left),.inr (k,.right)])) := by
  have p := W.onWalks.flatMap_right B.sites.entry
  have live : W.inner.flatten.flatMap B.sites.entry = (W.inner.map B.sites.cycle).flatten := by
    generalize W.inner = ls
    induction ls with
    | nil => rfl
    | cons l ls ih => rw [List.flatten_cons,List.map_cons,List.flatten_cons,List.flatMap_append,ih]; rfl
  rw [List.flatten_cons,List.flatMap_append,Routes.outer,List.flatMap_append,
    List.flatMap_cons,List.flatMap_cons,live] at p
  change ((Sum.inl (B.before W.paths.r) :: B.sites.path W.paths.r W.paths.rs) ++
      (Sum.inl (B.before W.paths.l) :: B.sites.path W.paths.l W.paths.ls) ++
        (W.inner.map B.sites.cycle).flatten).Perm _ at p
  rw [W.right,W.left] at p
  have eq : (A.rows q).flatMap Prod.snd = A.left ++ A.right ++ A.inner.flatten := by
    simp [Layout.rows,Layout.leftRow,Layout.rightRow,inactive,List.flatMap_map]
  rw [eq]
  have turns := (List.Perm.cons (Sum.inl (B.before W.paths.r) : Atom S K)
    (List.perm_append_comm (l₁:=(Sum.inl (B.before W.paths.l) :: A.left)) (l₂:=A.right))).append
    (List.Perm.flatten f)
  rw [List.flatten_append,← List.append_assoc] at turns
  exact turns.trans ((p.append_right _).trans ((bankCount B B.keys).trans
    ((((W.atVertices.symm.flatMap_right _).append_right _).map _).append
      (split.flatMap_right _))))

end ConvexOrthogonal.Oracle
