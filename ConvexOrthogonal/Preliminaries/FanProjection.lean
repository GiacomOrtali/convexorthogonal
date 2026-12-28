import ConvexOrthogonal.Preliminaries.FanPath

/-! §2. Projection of a cut onto the original tree, and projection
onto one of the replacing paths. The latter is constant off the
path on each branch of the old star. -/
namespace ConvexOrthogonal.SPQR.Fan
variable {N : Type} {T : Tree N} {F : Fan N} {i j : N} {x : F.Node}

theorem distinct (e : T.adj i j) : i ≠ j := by
  rintro rfl
  exact T.bridge e .start

theorem project (_e : T.adj i j)
    (h : Reach (cut (F.Adj T) (F.atEdge i j) (F.atEdge j i)) (F.atEdge i j) x) :
    T.side i j x.1 := by
  induction h with
  | start => exact .start
  | step _ a ih =>
    obtain ⟨step,ne,_⟩ := a
    cases step with
    | along => exact ih
    | across u v adj =>
      apply Tree.side_step ih adj
      change ¬(u = i ∧ v = j)
      rintro ⟨rfl,rfl⟩
      exact ne ⟨rfl,rfl⟩

noncomputable def projectAt (F : Fan N) (T : Tree N) (i : N) (x : F.Node) : Nat := by
  classical
  by_cases h : x.1 = i
  · exact x.2.val
  · exact (F.place i ((Tree.branches (T:=T) (a:=i) x.1).resolve_left h).choose).val

theorem here (F : Fan N) (T : Tree N) (i : N) (k : Fin (F.extra i+1)) :
    F.projectAt T i ⟨i,k⟩ = k.val := by simp [projectAt]

theorem there (e : T.adj j i) (h : T.side j i x.1) :
    F.projectAt T i x = (F.place i j).val := by
  classical
  have ne : x.1 ≠ i := fun a => T.bridge e (a ▸ h)
  let t := (Tree.branches (T:=T) (a:=i) x.1).resolve_left ne
  have eq := Tree.unique_child t.choose_spec.1 e t.choose_spec.2 h
  simp only [projectAt,dite_eq_right ne]
  exact congrArg (fun z => (F.place i z).val) eq

theorem equal_across (F : Fan N) (i : N) {u v : N} (e : T.adj u v) :
    F.projectAt T i (F.atEdge u v) = F.projectAt T i (F.atEdge v u) := by
  by_cases a : u = i
  · subst u
    rw [there (T.symm e) (show T.side v i (F.atEdge v i).1 from .start)]
    exact F.here T _ _
  by_cases b : v = i
  · subst v
    rw [there e (show T.side u i (F.atEdge u i).1 from .start)]
    exact (F.here T _ _).symm
  obtain ⟨w,wi,hw⟩ := (Tree.branches (T:=T) (a:=i) u).resolve_left a
  exact (there (x:=F.atEdge u v) wi hw).trans
    (there (x:=F.atEdge v u) wi (Tree.side_step hw e (fun h => b h.2))).symm

theorem off_path (F : Fan N) (T : Tree N) {i j : N} (ne : j ≠ i)
    (k l : Fin (F.extra j + 1)) :
    F.projectAt T i ⟨j,k⟩ = F.projectAt T i ⟨j,l⟩ := by
  obtain ⟨w,wi,hw⟩ := (Tree.branches (T:=T) (a:=i) j).resolve_left ne
  exact (there (x:=⟨j,k⟩) wi hw).trans (there (x:=⟨j,l⟩) wi hw).symm

end ConvexOrthogonal.SPQR.Fan
