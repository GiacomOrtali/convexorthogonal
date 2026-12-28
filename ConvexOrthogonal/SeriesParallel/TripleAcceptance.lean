import ConvexOrthogonal.SeriesParallel.TriplePorts
import ConvexOrthogonal.SeriesParallel.ParallelShape

/-! §4.3, le:26. The direct P3 test uses the three child states and
the parent, with no search over an auxiliary table. Its factorization
into two P2 tests constructs the intermediate state including its
realizability witnesses and its rotation identity. -/
namespace ConvexOrthogonal.Triple
open Join Letter PortRecord
variable {D : Type} {ux vx uy vy uz vz u v : PoleSpec D}
  {x : State ux vx} {y : State uy vy} {z : State uz vz} {s : State u v}

/-- X, Y, Z from L to R. The order of blocks is reversed at u. -/
def Accepted (x : State ux vx) (y : State uy vy) (z : State uz vz) (s : State u v) : Prop :=
  z.portU.Triple y.portU x.portU s.portU ∧ x.portV.Triple y.portV z.portV s.portV ∧
  x.kind.left = s.kind.left ∧ x.kind.right = .I ∧ y.kind = .II ∧
  z.kind.left = .I ∧ z.kind.right = s.kind.right ∧ x.L = s.L ∧ z.R = s.R ∧
  acceptFace .I (readFace .I x.R (some T) y.L (some T)) = true ∧
  acceptFace .I (readFace .I y.R (some T) z.L (some T)) = true

def test [DecidableEq D] (s : State u v) (x : State ux vx) (y : State uy vy)
    (z : State uz vz) : Bool := by
  letI : Decidable (Accepted x y z s) := by unfold Accepted PortRecord.Triple; infer_instance
  exact decide (Accepted x y z s)

theorem test_iff [DecidableEq D] (s : State u v) (x : State ux vx)
    (y : State uy vy) (z : State uz vz) : test s x y z = true ↔ Accepted x y z s := by
  simp only [test,Accepted,PortRecord.Triple,decide_eq_true_eq]

theorem Accepted.mixed (h : Accepted x y z s) :
    (s.kind = .IO ∧ x.kind = .II ∧ y.kind = .II ∧ z.kind = .IO) ∨
    (s.kind = .OI ∧ x.kind = .OI ∧ y.kind = .II ∧ z.kind = .II) := by
  obtain ⟨hu,hv,xl,xr,ym,zl,zr,_⟩ := h
  have mixed := p3_mixed s
    (by rw [← s.portU.block_perm.length_eq,hu.lengths.2.2.2.2]; exact Nat.le_refl _)
    (by rw [← s.portV.block_perm.length_eq,hv.lengths.2.2.2.2]; exact Nat.le_refl _)
  cases hs : s.kind <;> cases hx : x.kind <;> cases hz : z.kind <;>
    simp [hs,hx,hz,ym,PairType.left,PairType.right] at mixed xl xr zl zr ⊢

private theorem face_balance (hx : Realizable .I x.R) (hy : Realizable .I y.L)
    (hf : acceptFace .I (readFace .I x.R (some T) y.L (some T)) = true) :
    x.R.r + y.L.r = 2 := by
  obtain ⟨rw,hr,er⟩ := hx
  obtain ⟨lw,hl,el⟩ := hy
  rw [← er,← el] at hf ⊢
  have eq := ((accept_face_iff _ _ hr hl).mp hf).1
  simp only [face,path,rot_append] at eq
  change rot rw + 1 + rot lw + 1 = 4 at eq
  change rot rw + rot lw = 2
  omega

/-- State of X∥Y. In particular its two outer sectors have size three
since the other two darts at each pole are outside the pair. -/
def AtUnit (x : State ux vx) (y : State uy vy) (s : State u v) :=
  y.portU.Parallel x.portU s.portU (some T) ∧ x.portV.Parallel y.portV s.portV (some T) ∧
  x.kind.left = s.kind.left ∧ x.kind.right = .I ∧ y.kind.left = .I ∧ y.kind.right = s.kind.right ∧
  x.L = s.L ∧ y.R = s.R ∧ acceptFace .I (readFace .I x.R (some T) y.L (some T)) = true

def Accepted.factorData (h : Accepted x y z s) :
    (a : PoleSpec D) × (b : PoleSpec D) × {m : State a b // AtUnit x y m ∧ AtUnit m z s} := by
  obtain ⟨hu,hv,xl,xr,ym,zl,zr,sl,sr,f,g⟩ := h
  obtain ⟨a,ma,au,bu⟩ := hu.lastTwo
  obtain ⟨b,mb,av,bv⟩ := hv.firstTwo
  have hxr : Realizable .I x.R := xr ▸ x.realR
  have hyl : Realizable .I y.L := by have := y.realL; rw [ym] at this; exact this
  have hyr : Realizable x.kind.right y.R := by
    have := y.realR
    rw [ym] at this
    rw [xr]; exact this
  have hr := face_balance hxr hyl f
  have hm : x.L.r + y.R.r + (2 - (ma.alpha : Int)) + (2 - (mb.alpha : Int)) = -4 := by
    have := x.balance
    have := y.balance
    have := hu.alpha_values
    have := hv.alpha_values
    have ha := au.balance
    have hb := av.balance
    rw [show ticks (some T) = 1 from rfl] at ha hb
    omega
  let m : State a b := ⟨ma,mb,x.kind,x.L,y.R,x.realL,hyr,hm⟩
  refine ⟨a,b,m,⟨au,av,rfl,xr,?_,?_,rfl,rfl,f⟩,
    ⟨bu,bv,xl,xr,zl,zr,sl,sr,g⟩⟩
  · rw [ym]; rfl
  · change y.kind.right = x.kind.right
    rw [ym,xr]; rfl

theorem Accepted.factor (h : Accepted x y z s) :
    ∃ (a b : PoleSpec D) (m : State a b), Parallel.Accepted x y m ∧ Parallel.Accepted m z s := by
  obtain ⟨a,b,m,p,q⟩ := h.factorData
  exact ⟨a,b,m,⟨some T,some T,p⟩,⟨some T,some T,q⟩⟩

theorem of_pair {a b : PoleSpec D} {m : State a b}
    (h : Parallel.Accepted x y m) (k : Parallel.Accepted m z s) : Accepted x y z s := by
  obtain ⟨tu,tv,au,av,xl,xr,yl,yr,sl,sr,f⟩ := h
  obtain ⟨ru,rv,bu,bv,ml,mr,zl,zr,tl,tr,g⟩ := k
  obtain ⟨hu,rfl,rfl⟩ := PortRecord.Triple.of_last_two au bu
  obtain ⟨hv,rfl,rfl⟩ := PortRecord.Triple.of_first_two av bv
  have ym : y.kind = .II := by
    have hy := yr.trans mr
    cases he : y.kind <;> simp [he,PairType.left,PairType.right] at yl hy ⊢
  exact ⟨hu,hv,xl.trans ml,xr,ym,zl,zr,sl.trans tl,tr,f,by rw [sr]; exact g⟩

theorem factor_iff :
    Accepted x y z s ↔ ∃ (a b : PoleSpec D) (m : State a b),
        Parallel.Accepted x y m ∧ Parallel.Accepted m z s := by
  exact ⟨Accepted.factor,fun ⟨_,_,_,h,k⟩ => of_pair h k⟩

end ConvexOrthogonal.Triple
