import ConvexOrthogonal.Preliminaries.FanProjection

/-! §2 de:5. The refined graph really is a tree. Across old
links the cuts are unchanged. Along a new path an oriented
cut selects a prefix or the complementary suffix of attachments. -/
namespace ConvexOrthogonal.SPQR.Fan
variable {N : Type} {T : Tree N} {F : Fan N} {i j : N} {x y : F.Node}
    {k l : Fin (F.extra i+1)}

private theorem opposite {a b : F.Node} (h : cut (F.Adj T) a b x y) :
    cut (F.Adj T) b a x y := ⟨h.1,h.2.2,h.2.1⟩

theorem same_bank (p : k.val+1 = l.val)
    (h : cut (F.Adj T) ⟨i,k⟩ ⟨i,l⟩ x y) :
    F.projectAt T i x ≤ k.val ↔ F.projectAt T i y ≤ k.val := by
  obtain ⟨a,xy,yx⟩ := h
  cases a with
  | across u v e => rw [F.equal_across i e]
  | along j u v e =>
    by_cases ne : j = i
    · subst j
      rw [here,here]
      have a : ¬(u.val = k.val ∧ v.val = l.val) := by
        rintro ⟨a,b⟩
        exact xy ⟨congrArg (Sigma.mk i) (Fin.ext a),congrArg (Sigma.mk i) (Fin.ext b)⟩
      have b : ¬(u.val = l.val ∧ v.val = k.val) := by
        rintro ⟨a,b⟩
        exact yx ⟨congrArg (Sigma.mk i) (Fin.ext a),congrArg (Sigma.mk i) (Fin.ext b)⟩
      omega
    rw [F.off_path T ne u v]

theorem prefix_le (p : k.val+1 = l.val)
    (h : Reach (cut (F.Adj T) ⟨i,k⟩ ⟨i,l⟩) ⟨i,k⟩ x) : F.projectAt T i x ≤ k.val := by
  induction h with
  | start => rw [here]; exact Nat.le_refl _
  | step _ e ih => exact (same_bank p e).mp ih

theorem suffix_gt (p : k.val+1 = l.val)
    (h : Reach (cut (F.Adj T) ⟨i,l⟩ ⟨i,k⟩) ⟨i,l⟩ x) : ¬F.projectAt T i x ≤ k.val := by
  induction h with
  | start => rw [here]; omega
  | step _ e ih => exact fun g => ih ((same_bank p (opposite e)).mpr g)

def tree (F : Fan N) (T : Tree N) : Tree F.Node where
  adj := F.Adj T
  symm := Adj.reverse
  connected := F.connected T
  bridge := by
    intro a b e r
    cases e with
    | across i j h => exact T.bridge h (project h r)
    | along i k l h =>
      rcases h with p | p
      · have u := prefix_le p r
        rw [here] at u
        omega
      · have u := suffix_gt p r
        rw [here] at u
        exact u (Nat.le_refl _)

theorem side_old (e : T.adj i j) :
    (F.tree T).side (F.atEdge i j) (F.atEdge j i) x ↔ T.side i j x.1 := by
  refine ⟨project e,fun h => (Tree.split x).resolve_right ?_⟩
  exact fun g => Tree.disjoint e h (project (T.symm e) g)

theorem prefix_iff (p : k.val+1 = l.val) :
    (F.tree T).side ⟨i,k⟩ ⟨i,l⟩ x ↔ F.projectAt T i x ≤ k.val :=
  ⟨prefix_le p,fun h => (Tree.split x).resolve_right (fun g => suffix_gt p g h)⟩

theorem suffix_iff (p : k.val+1 = l.val) :
    (F.tree T).side ⟨i,l⟩ ⟨i,k⟩ x ↔ k.val < F.projectAt T i x :=
  ⟨fun h => Nat.lt_of_not_ge (suffix_gt p h),
    fun h => (Tree.split x).resolve_right (fun g => Nat.not_le_of_lt h (prefix_le p g))⟩

end ConvexOrthogonal.SPQR.Fan
