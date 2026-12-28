import ConvexOrthogonal.GeneralBiconnected.ContextContacts
import ConvexOrthogonal.GeneralBiconnected.RigidVertexRows

/-! §4 le:21(b). If the context contains a second piece then every
piece has an exit to another one. This follows by projecting an
ambient walk. The exit may be at either bank. -/
namespace ConvexOrthogonal.Oracle.Seam.Skeleton
variable {J E : Type} {S : Seam J E} (T : Skeleton S)
    {x y : J × Bank} {j : J} {xs : List (J × Bank)}

theorem rows_unique : T.vertices.flatten.Nodup :=
  T.atVertices.symm.nodup (Wiring.nodup_banks _ T.nodup)

theorem used {x : J × Bank} (m : x ∈ T.vertices.flatten) : x.1 ∈ S.keys := by
  obtain ⟨i,hi,e⟩ := List.mem_flatMap.mp (T.atVertices.mem_iff.mp m)
  simp at e
  rcases e with rfl | rfl <;> exact hi

theorem on_row {x : J × Bank} {f} (h : f ∈ T.paths.outer :: T.inner) (m : x ∈ f) :
    x ∈ T.vertices.flatten :=
  T.atVertices.mem_iff.mpr (T.onWalks.mem_iff.mp (List.mem_flatten.mpr ⟨_,h,m⟩))

private theorem propagate {v : J × Bank} {l : List (J × Bank)}
    (keep : ∀ a b, CyclicNext xs a b → a.1 = j → b.1 = j)
    (steps : Route.Along (CyclicNext xs) (v :: l)) (first : v.1 = j) :
    ∀ z ∈ v :: l, z.1 = j := by
  induction l generalizing v with
  | nil => simpa
  | cons i l ih =>
    intro z h
    rcases List.mem_cons.mp h with rfl | h
    · exact first
    exact ih steps.tail (keep _ _ steps.first first) z h

private theorem shared (keep : ∀ xs ∈ T.vertices, ∀ a b,
    CyclicNext xs a b → a.1 = j → b.1 = j)
    (h : xs ∈ T.vertices) (m : x ∈ xs) (n : y ∈ xs) (key : x.1 = j) : y.1 = j := by
  obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp m
  exact propagate (keep _ h) (Route.along_rotate a (x :: b)) key _
    (List.perm_append_comm.mem_iff.mp n)

private theorem constant (keep : ∀ xs ∈ T.vertices, ∀ a b,
    CyclicNext xs a b → a.1 = j → b.1 = j) {i k}
    (h : Relation.EqvGen T.Contacts i k) : i = j ↔ k = j := by
  induction h with
  | rel i k h =>
    obtain ⟨l,m,a,b,g,f⟩ := h
    exact ⟨T.shared keep m g f,T.shared keep m f g⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

theorem crossing (conn : T.graph.DartConnected) (many : 2 ≤ S.keys.length)
    (m : j ∈ S.keys) : ∃ xs ∈ T.vertices, ∃ a b, CyclicNext xs a b ∧ a.1 = j ∧ b.1 ≠ j := by
  by_contra no
  have keep : ∀ xs ∈ T.vertices, ∀ a b, CyclicNext xs a b → a.1 = j → b.1 = j := by
    intro xs mx a b cy eq
    by_contra ne
    exact no ⟨xs,mx,a,b,cy,eq,ne⟩
  have all : S.keys ⊆ [j] := by
    intro i hi
    exact List.mem_singleton.mpr ((T.constant keep (T.contract_connected conn j m i hi)).mp rfl)
  have : S.keys.length ≤ 1 := T.nodup.length_le_of_subset all
  exact (by omega : False)

end ConvexOrthogonal.Oracle.Seam.Skeleton
