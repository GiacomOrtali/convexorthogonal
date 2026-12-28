import ConvexOrthogonal.SeriesParallel.ParallelTable

/-! §5.1 le:closed-transitions. Local replacement on summaries. Each
side needs only its own realizability certificate. In particular these
results also hold for states with an infinite exact table entry. -/
namespace ConvexOrthogonal
open Join
variable {D : Type} {u v : PoleSpec D}

namespace State

theorem replace_summaries (s : State u v) {l r : Summary}
    (vl : Realizable s.kind.left l) (vr : Realizable s.kind.right r)
    (dl : Dominates s.kind.left l s.L) (dr : Dominates s.kind.right r s.R) :
    ∃ t : State u v, t.DominatesState s ∧ t.L = l ∧ t.R = r := by
  let t : State u v := {
    portU := s.portU, portV := s.portV, kind := s.kind,
    L := l, R := r, realL := vl, realR := vr
    balance := by rw [dl.1, dr.1]; exact s.balance }
  exact ⟨t,⟨rfl,rfl,rfl,dl,dr⟩,rfl,rfl⟩

end State

namespace Join
variable {k : PathType} {x y x' y' : Summary} {l : Turn}

/-- The public test is expressed purely on summaries. -/
theorem merge_path (vx : Realizable k x) (vy : Realizable k y)
    (vx' : Realizable k x') (vy' : Realizable k y')
    (dx : Dominates k x' x) (dy : Dominates k y' y)
    (h : acceptPath k (readPath k x l y) = true) :
    let a := readPath k x' l y'
    acceptPath k a = true ∧ Realizable k a.info ∧ Dominates k a.info (readPath k x l y).info := by
  obtain ⟨p,hp,rfl⟩ := vx
  obtain ⟨q,hq,rfl⟩ := vy
  obtain ⟨u,hu,rfl⟩ := vx'
  obtain ⟨v,hv,rfl⟩ := vy'
  have ok := (accept_path_iff l hp hq).mp h
  have hh := (series_path (a' := u) (b' := v) l ⟨hu,hp,dx⟩ ⟨hv,hq,dy⟩ ok).1
  dsimp only
  rw [accept_path_iff l hu hv,path_exact l hu hv,path_exact l hp hq]
  exact ⟨hh.1,⟨_,hh.1,rfl⟩,hh.2.2⟩

theorem merge_face (vx : Realizable k x) (vy : Realizable k y)
    (vx' : Realizable k x') (vy' : Realizable k y')
    (dx : Dominates k x' x) (dy : Dominates k y' y) (a b : Turn)
    (h : acceptFace k (readFace k x a y b) = true) :
    acceptFace k (readFace k x' a y' b) = true := by
  obtain ⟨p,hp,rfl⟩ := vx
  obtain ⟨q,hq,rfl⟩ := vy
  obtain ⟨u,hu,rfl⟩ := vx'
  obtain ⟨v,hv,rfl⟩ := vy'
  rw [accept_face_iff a b hp hq] at h
  rw [accept_face_iff a b hu hv]
  exact parallel_face a b ⟨hu,hp,dx⟩ ⟨hv,hq,dy⟩ h

def Narrow (k : PathType) (s : Summary) :=
  k = .O → ∃ w, Admissible .O w ∧ summary w = s ∧ caps w ≤ 3

theorem narrow_path (vx : Realizable k x) (vy : Realizable k y)
    (h : acceptPath k (readPath k x l y) = true)
    (cap : Narrow k (readPath k x l y).info) : Narrow k x ∧ Narrow k y := by
  obtain ⟨p,hp,rfl⟩ := vx
  obtain ⟨q,hq,rfl⟩ := vy
  have ok := (accept_path_iff l hp hq).mp h
  rw [path_exact l hp hq] at cap
  by_cases hk : k = .O
  · subst k
    obtain ⟨w,hw,eq,le⟩ := cap rfl
    have d : Dominates .O (summary (path p l q)) (summary w) := by
      rw [eq]; exact Dominates.refl ..
    have bound := Nat.le_trans (Compatibility.caps_mono ok.1 hw.1 d) le
    have first : List.IsInfix p (path p l q) := by
      unfold path
      rw [List.append_assoc]
      exact List.infix_append_left
    have last : List.IsInfix q (path p l q) := List.infix_append_right
    exact ⟨fun _ => ⟨p,hp,rfl,Nat.le_trans (caps_infix_le first) bound⟩,
      fun _ => ⟨q,hq,rfl,Nat.le_trans (caps_infix_le last) bound⟩⟩
  · exact ⟨fun e => (hk e).elim,fun e => (hk e).elim⟩

end Join

namespace Series
variable {w w' : PoleSpec D} {x x' : State u w} {y y' : State w' v} {s : State u v}

theorem Accepted.improve (h : Accepted x y s) (dx : x'.DominatesState x)
    (dy : y'.DominatesState y) : ∃ t, Accepted x' y' t ∧ t.DominatesState s := by
  obtain ⟨l,r,hj,hk,hs,hu,hv,al,ar,sl,sr⟩ := h
  obtain ⟨xu,xv,kx,dl,dr⟩ := dx
  obtain ⟨yu,yv,ky,el,er⟩ := dy
  have a := x'.realL
  have b := x'.realR
  have c := y'.realL
  have d := y'.realR
  have e := y.realL
  have f := y.realR
  rw [kx] at a b dl dr
  rw [ky,← hk] at c d el er
  rw [← hk] at e f
  obtain ⟨okL,vl,left⟩ := merge_path e x.realL c a el dl al
  obtain ⟨okR,vr,right⟩ := merge_path x.realR f b d dr er ar
  rw [sl] at left
  rw [sr] at right
  obtain ⟨t,ht,tl,tr⟩ := s.replace_summaries (l := (readPath x.kind.left y'.L l x'.L).info)
    (r := (readPath x.kind.right x'.R r y'.R).info) (by rw [← hs]; exact vl)
    (by rw [← hs]; exact vr) (by rw [← hs]; exact left) (by rw [← hs]; exact right)
  refine ⟨t,⟨l,r,?_,kx.trans (hk.trans ky.symm),kx.trans (hs.trans ht.2.2.1.symm),
    xu.trans (hu.trans ht.1.symm),yv.trans (hv.trans ht.2.1.symm),?_,?_,?_,?_⟩,ht⟩
  · rwa [xv,yu]
  · rwa [kx]
  · rwa [kx]
  · rw [kx,tl]
  · rw [kx,tr]

theorem Accepted.children (h : Accepted x y s) (cap : s.ThreeCapState) :
    x.ThreeCapState ∧ y.ThreeCapState := by
  obtain ⟨l,r,_,hk,hs,_,_,al,ar,sl,sr⟩ := h
  have e := y.realL
  have f := y.realR
  rw [← hk] at e f
  have hl : Narrow x.kind.left (readPath x.kind.left y.L l x.L).info := by
    rw [sl]; exact hs.symm ▸ cap.1
  have hr : Narrow x.kind.right (readPath x.kind.right x.R r y.R).info := by
    rw [sr]; exact hs.symm ▸ cap.2
  obtain ⟨a,b⟩ := narrow_path e x.realL al hl
  obtain ⟨c,d⟩ := narrow_path x.realR f ar hr
  exact ⟨⟨b,c⟩,⟨hk ▸ a,hk ▸ d⟩⟩
end Series

variable {au av bu bv cu cv : PoleSpec D}
  {x x' : State au av} {y y' : State bu bv} {z z' : State cu cv} {s : State u v}

namespace Parallel

theorem Accepted.improve (h : Accepted x y s) (dx : x'.DominatesState x)
    (dy : y'.DominatesState y) : ∃ t, Accepted x' y' t ∧ t.DominatesState s := by
  obtain ⟨tu,tv,hu,hv,xl,xr,yl,yr,sl,sr,hf⟩ := h
  obtain ⟨xu,xv,kx,dl,dr⟩ := dx
  obtain ⟨yu,yv,ky,el,er⟩ := dy
  have a := x'.realL
  have b := x'.realR
  have c := y'.realL
  have d := y'.realR
  have e := x.realR
  have f := y.realL
  rw [kx,xl] at a dl
  rw [ky,yr] at d er
  rw [kx,xr] at b dr
  rw [ky,yl] at c el
  rw [xr] at e
  rw [yl] at f
  rw [sl] at dl
  rw [sr] at er
  obtain ⟨t,ht,tl,tr⟩ := s.replace_summaries a d dl er
  refine ⟨t,⟨tu,tv,?_,?_,?_,?_,?_,?_,tl.symm,tr.symm,merge_face e f b c dr el tv tu hf⟩,ht⟩
  · rwa [yu,xu,ht.1]
  · rwa [xv,yv,ht.2.1]
  · rw [kx,ht.2.2.1,xl]
  · rw [kx,xr]
  · rw [ky,yl]
  · rw [ky,ht.2.2.1,yr]

theorem Accepted.children (h : Accepted x y s) (cap : s.ThreeCapState) :
    x.ThreeCapState ∧ y.ThreeCapState := by
  obtain ⟨_,_,_,_,xl,xr,yl,yr,sl,sr,_⟩ := h
  unfold State.ThreeCapState
  rw [xl,xr,yl,yr,sl,sr]
  exact ⟨⟨cap.1,by simp⟩,⟨by simp,cap.2⟩⟩

end Parallel

namespace Triple

theorem Accepted.improve (h : Accepted x y z s) (dx : x'.DominatesState x)
    (dy : y'.DominatesState y) (dz : z'.DominatesState z) :
    ∃ t, Accepted x' y' z' t ∧ t.DominatesState s := by
  obtain ⟨_,_,_,ha,hb⟩ := h.factor
  obtain ⟨_,a,dm⟩ := ha.improve dx dy
  obtain ⟨t,b,dt⟩ := hb.improve dm dz
  exact ⟨t,of_pair a b,dt⟩

theorem Accepted.children (h : Accepted x y z s) (cap : s.ThreeCapState) :
    x.ThreeCapState ∧ y.ThreeCapState ∧ z.ThreeCapState := by
  obtain ⟨_,_,_,ha,hb⟩ := h.factor
  obtain ⟨m,c⟩ := hb.children cap
  obtain ⟨a,b⟩ := ha.children m
  exact ⟨a,b,c⟩

end Triple
end ConvexOrthogonal
