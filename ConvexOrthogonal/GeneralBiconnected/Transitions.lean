import ConvexOrthogonal.SeriesParallel.Joins
import ConvexOrthogonal.GeneralBiconnected.Tables

/-! §5.1 le:closed-transitions. Fix a choice of compatible ports and
a child order. These comparisons concern the boundary words, independently
of how the child cost functions were obtained. Each comparison gives equality
of table values (including infinity), not just preservation of feasibility. -/
namespace ConvexOrthogonal.Join
open Table

abbrev Offers := Sides → Cost
structure Types where
  left : PathType
  right : PathType

def Types.Valid (k : Types) (x : Sides) :=
  Admissible k.left x.L ∧ Admissible k.right x.R

def Types.Better (k : Types) (x y : Sides) :=
  Improves k.left x.L y.L ∧ Improves k.right x.R y.R

noncomputable def relax (k : Types) (A : Offers) := dominance k.Better A

theorem Types.refl {k : Types} {x : Sides} (h : k.Valid x) : k.Better x x :=
  ⟨⟨h.1,h.1,Dominates.refl ..⟩,⟨h.2,h.2,Dominates.refl ..⟩⟩

theorem Types.trans {k : Types} {x y z : Sides} (h : k.Better x y) (g : k.Better y z) :
    k.Better x z :=
  ⟨⟨h.1.1,g.1.2.1,h.1.2.2.trans g.1.2.2⟩,⟨h.2.1,g.2.2.1,h.2.2.2.trans g.2.2.2⟩⟩

noncomputable def combine (ka kb : Types) (A B : Offers) (test : Sides → Sides → Prop) : Cost :=
  minimum fun n => ∃ a b i j, ka.Valid a ∧ kb.Valid b ∧ test a b ∧
    A a = some i ∧ B b = some j ∧ i+j = n

theorem combine_relax (ka kb : Types) (A B : Offers) (test : Sides → Sides → Prop)
    (step : ∀ {a b x y}, ka.Better x a → kb.Better y b → test a b → test x y) :
    combine ka kb (relax ka A) (relax kb B) test = combine ka kb A B test := by
  apply Table.ext
  intro n
  unfold combine
  rw [minimum_below, minimum_below]
  constructor
  · rintro ⟨_,⟨a,b,i,j,_,_,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨x,hx,ax⟩ := (minimum_some.mp ha).1
    obtain ⟨y,hy,by'⟩ := (minimum_some.mp hb).1
    exact ⟨_,⟨x,y,i,j,⟨hx.1.1,hx.2.1⟩,⟨hy.1.1,hy.2.1⟩,step hx hy ok,ax,by',rfl⟩,le⟩
  · rintro ⟨_,⟨a,b,i,j,va,vb,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨i',hi,li⟩ := dominance_le_exact (C := A) (Types.refl va) i ⟨i,ha,Nat.le_refl _⟩
    obtain ⟨j',hj,lj⟩ := dominance_le_exact (C := B) (Types.refl vb) j ⟨j,hb,Nat.le_refl _⟩
    exact ⟨_,⟨a,b,i',j',va,vb,ok,hi,hj,rfl⟩,by omega⟩

def types (k : PairType) : Types := ⟨k.left,k.right⟩

theorem series_table (k : PairType) (A B : Offers) (l r : Turn) (q : Sides) :
    let t := types k
    let ok := fun a b => t.Better (series a b l r) q
    combine t t (relax t A) (relax t B) ok = combine t t A B ok := by
  apply combine_relax
  intro a b x y ha hb h
  exact Types.trans (series_improves k l r ha.1 ha.2 hb.1 hb.2 h.1.1 h.2.1) h

theorem parallel_table (k : PairType) (A B : Offers) (u v : Turn) (q : Sides) :
    let ta : Types := ⟨k.left,.I⟩
    let tb : Types := ⟨.I,k.right⟩
    let ok := fun a b => p2 a b u v ∧ (types k).Better (parallel a b) q
    combine ta tb (relax ta A) (relax tb B) ok = combine ta tb A B ok := by
  apply combine_relax
  intro a b x y ha hb h
  exact ⟨p2_improves ha.2 hb.1 h.1,Types.trans (y := parallel a b) ⟨ha.1,hb.2⟩ h.2⟩

/-- At closure only the complement is queried through dominance. -/
theorem closure_table (A B : Offers) (ui vi uo vo : Turn) :
    let ta : Types := ⟨.O,.I⟩
    let tb : Types := ⟨.I,.O⟩
    let ok := fun a b => closure a b ui vi uo vo
    combine ta tb A (relax tb B) ok = combine ta tb A B ok := by
  dsimp only
  apply Table.ext
  intro n
  unfold combine
  rw [minimum_below,minimum_below]
  constructor
  · rintro ⟨_,⟨a,b,i,j,va,_,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨y,hy,by'⟩ := (minimum_some.mp hb).1
    have hx := Types.refl va
    exact ⟨_,⟨a,y,i,j,va,⟨hy.1.1,hy.2.1⟩,closure_improves hx.1 hx.2 hy.1 hy.2 ok,ha,by',rfl⟩,le⟩
  · rintro ⟨_,⟨a,b,i,j,va,vb,ok,ha,hb,rfl⟩,le⟩
    obtain ⟨j',hj,lj⟩ := dominance_le_exact (C := B) (Types.refl vb) j ⟨j,hb,Nat.le_refl _⟩
    exact ⟨_,⟨a,b,i,j',va,vb,ok,ha,hj,rfl⟩,by omega⟩

noncomputable def triple (k : PairType) (A B C : Offers) (q : Sides) : Cost :=
  minimum fun n => ∃ a b c i j m,
    (Types.mk k.left .I).Valid a ∧ (types .II).Valid b ∧ (Types.mk .I k.right).Valid c ∧
    p3 a b c ∧ (types k).Better (parallel a c) q ∧
    A a = some i ∧ B b = some j ∧ C c = some m ∧ i+j+m = n

theorem triple_table (k : PairType) (A B C : Offers) (q : Sides) :
    triple k (relax ⟨k.left,.I⟩ A) (relax (types .II) B) (relax ⟨.I,k.right⟩ C) q =
      triple k A B C q := by
  apply Table.ext
  intro n
  unfold triple
  rw [minimum_below,minimum_below]
  constructor
  · rintro ⟨_,⟨a,b,c,i,j,m,_,_,_,ok,h,ha,hb,hc,rfl⟩,le⟩
    obtain ⟨x,hx,ax⟩ := (minimum_some.mp ha).1
    obtain ⟨y,hy,by'⟩ := (minimum_some.mp hb).1
    obtain ⟨z,hz,cz⟩ := (minimum_some.mp hc).1
    exact ⟨_,⟨x,y,z,i,j,m,⟨hx.1.1,hx.2.1⟩,⟨hy.1.1,hy.2.1⟩,⟨hz.1.1,hz.2.1⟩,
      p3_improves hx.2 hy.1 hy.2 hz.1 ok,
      Types.trans (y := parallel a c) ⟨hx.1,hz.2⟩ h,ax,by',cz,rfl⟩,le⟩
  · rintro ⟨_,⟨a,b,c,i,j,m,va,vb,vc,ok,h,ha,hb,hc,rfl⟩,le⟩
    obtain ⟨i',hi,li⟩ := dominance_le_exact (C := A) (Types.refl va) i ⟨i,ha,Nat.le_refl _⟩
    obtain ⟨j',hj,lj⟩ := dominance_le_exact (C := B) (Types.refl vb) j ⟨j,hb,Nat.le_refl _⟩
    obtain ⟨m',hm,lm⟩ := dominance_le_exact (C := C) (Types.refl vc) m ⟨m,hc,Nat.le_refl _⟩
    exact ⟨_,⟨a,b,c,i',j',m',va,vb,vc,ok,h,hi,hj,hm,rfl⟩,by omega⟩

end ConvexOrthogonal.Join
