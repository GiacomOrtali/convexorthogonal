import ConvexOrthogonal.GeneralBiconnected.ContextConnection

/-! §4 le:21(b). An enclosing partial representation can consist of
the replaced piece alone. Its two sides are then the two singleton
skeleton paths. Their augmented endpoints distinguish both poles. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)

theorem contract_open_any (ordered : Ordered T.vertices (T.paths.outer :: T.inner))
    (conn : T.graph.DartConnected)
    (simple : T.graph.RegularBoundary (S.left T.paths) (S.right T.paths)) :
    OpenSimple T.vertices T.inner T.paths := by
  by_cases many : 2 ≤ S.keys.length
  · exact T.contract_open ordered conn many simple
  have short : (incidences S.keys).length ≤ 2 := by
    generalize S.keys = ks at many ⊢
    rcases ks with _ | ⟨j,_|⟨k,ks⟩⟩
    · exact Nat.zero_le _
    · exact Nat.le_refl _
    exact (many (by simp)).elim
  rw [← T.onWalks.length_eq,List.flatten_cons,Routes.outer] at short
  simp only [List.length_append,List.length_cons] at short
  have l : T.paths.ls = [] := List.length_eq_zero_iff.mp (by omega)
  have r : T.paths.rs = [] := List.length_eq_zero_iff.mp (by omega)
  have empty : T.inner.flatten = [] := List.length_eq_zero_iff.mp (by omega)
  have ml := T.contract_terminal (xs:=T.paths.l :: T.paths.ls) (x:=T.paths.r) simple.left
  have mr := T.contract_terminal (xs:=T.paths.r :: T.paths.rs) (x:=T.paths.l) simple.right
  have cover : T.vertices.flatten ⊆ T.paths.r :: T.paths.l :: T.paths.ls := by
    intro i hi
    have := T.onWalks.mem_iff.mpr (T.atVertices.mem_iff.mp hi)
    simpa only [List.flatten_cons,Routes.outer,r,List.cons_append,List.nil_append,empty,
      List.append_nil] using this
  have none {f} (m : f ∈ T.inner) {i} (h : i ∈ f) : False := by
    have := List.mem_flatten.mpr ⟨_,m,h⟩
    rw [empty] at this
    contradiction
  refine ⟨⟨?_,?_,?_⟩,?_,?_,ml,mr⟩
  · intro v mv i mi j mj _
    exact ml v mv i mi j mj (cover (List.mem_flatten.mpr ⟨_,mv,mi⟩))
      (cover (List.mem_flatten.mpr ⟨_,mv,mj⟩))
  · exact fun _ m _ h => (none m h).elim
  · exact fun _ _ _ m _ _ _ _ h => (none m h).elim
  · rw [l]; simp [Distinct]
  rw [r]; simp [Distinct]

end ConvexOrthogonal.Oracle.Seam.Skeleton
