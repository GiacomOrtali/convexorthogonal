import ConvexOrthogonal.GeneralBiconnected.ContextOpenFront

/-! §4.1 le:21(b). The segment property fixes both starts
of a partial context, including a bridge used on both sides. -/
namespace ConvexOrthogonal.Oracle.Seam.OpenDisk
open SPQR
variable {E J : Type} {S : Seam J E} {p : Item E}

private theorem first {l z : Side E} (n : l.darts.Nodup)
    (seg : List.IsInfix z.darts l.darts) (e : l.start ∈ z.darts) :
    l.start = z.start := by
  obtain ⟨a,b,t⟩ := seg
  cases a with
  | nil => exact (List.cons.inj t).1.symm
  | cons x a =>
    have u := List.cons.inj t
    have nd := (List.nodup_cons.mp n).1
    rw [← u.2] at nd
    exact (nd (List.mem_append_left _ (List.mem_append_right _ e))).elim

private theorem eq_of_darts {u v : Side E} (h : u.darts = v.darts) : u = v := by
  cases u; cases v; simp [Side.darts] at h; simp [h]

namespace Pieces
variable (A : Pieces p S)
include A

theorem front (d : Dart E) (hd : d = p.2.left.start ∨ d = p.2.right.start) :
    d ∉ (inside S).flatten ∧ ∀ j, d ∈ (S.route j).darts → d = (S.route j).start := by
  have n := unique p
  simp only [rows,List.flatten_cons,List.nodup_append] at n
  have a : ∀ t, t ∈ p.2.left.darts → t ∉ p.2.right.darts :=
    fun t l r => n.2.2 _ r _ (List.mem_append_left _ l) rfl
  have b : d ∉ p.1.inner.flatten := by
    intro m
    rcases hd with rfl | rfl
    · exact n.2.1.2.2 _ List.mem_cons_self _ m rfl
    exact n.2.2 _ List.mem_cons_self _ (List.mem_append_right _ m) rfl
  constructor
  · intro m
    obtain ⟨l,ml,e⟩ := List.mem_flatten.mp m
    obtain ⟨j,_,mj⟩ := List.mem_flatMap.mp ml
    obtain ⟨t,mt,r⟩ := (A.copied j).inner _ mj
    exact b (List.mem_flatten.mpr ⟨_,mt,r.mem_iff.mpr e⟩)
  intro j hj
  obtain ⟨_,h⟩ := A.along j
  rcases h with ⟨_,k⟩ | ⟨_,k⟩ | ⟨_,w,m,l,r,k⟩
  · rcases hd with rfl | rfl
    · exact first n.2.1.1 k hj
    exact (a _ (k.subset hj) List.mem_cons_self).elim
  · rcases hd with rfl | rfl
    · exact (a _ List.mem_cons_self (k.subset hj)).elim
    exact first n.1 k hj
  exact (b (List.mem_flatten.mpr ⟨_,m,r.mem_iff.mpr (k.subset hj)⟩)).elim

theorem split_paths : ∃ (P : Routes J) (ls : List (List (J × Bank))),
    (P.outer :: ls).flatten.Perm (incidences S.keys) ∧
    p.2.left = S.left P ∧ p.2.right = S.right P ∧
    SameRows p.1.inner (ls.map S.walk ++ inside S) := by
  obtain ⟨ws,perm,w⟩ := A.walks
  obtain ⟨r,k⟩ := A.front _ (.inr rfl)
  obtain ⟨l,j⟩ := A.front _ (.inl rfl)
  have n := unique p
  obtain ⟨x,xs,us,hx,p1,rest,nd⟩ := expose w n (packed_nodup A perm) k r
  have n' : (p.2.left.darts :: p.1.inner).flatten.Nodup :=
    (List.nodup_append.mp (show (p.2.right.darts ++
      (p.2.left.darts :: p.1.inner).flatten).Nodup from n)).2.1
  obtain ⟨y,ys,ls,hy,p2,other,_⟩ := expose rest n' nd j l
  let P : Routes J := ⟨y,ys,x,xs⟩
  refine ⟨P,ls,?_,?_,?_,other⟩
  · change ((x :: xs) ++ (y :: ys) ++ ls.flatten).Perm _
    rw [List.append_assoc]
    exact (p1.trans (p2.append_left _)).symm.trans perm
  · change p.2.left.darts = (S.left P).darts at hy
    exact eq_of_darts hy
  · change p.2.right.darts = (S.right P).darts at hx
    exact eq_of_darts hx

end Pieces
end ConvexOrthogonal.Oracle.Seam.OpenDisk
