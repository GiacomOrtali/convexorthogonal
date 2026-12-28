import ConvexOrthogonal.Preliminaries.FanInterval
import ConvexOrthogonal.SeriesParallel.BoundaryConnectivity

/-! §2 de:5. An interval from rank 0 to rank t-1 meets the
complementary interval at exactly vertices v[0] and v[t]. The
proof uses only the old incidence intersections and simplicity
of the cycle, without identifying expansion interiors with edges. -/
namespace ConvexOrthogonal.SPQR.Cycles
open Boundary
variable {N E V : Type} {D : Data N E V} (C : Cycles D) {i : N}
    (hi : D.kind i = .S) (common : ∀ a b, D.tree.adj a b → ∀ v,
      Vertex D.endpoints (D.expansion a b) v ∧ Vertex D.endpoints (D.expansion b a) v ↔
      Pole (D.poles a b) v)

theorem at_rank {j : N} (a : D.tree.adj j i) (hi : D.kind i = .S) (v : V) :
    Pole (D.poles j i) v ↔ v = C.vertex i (C.rank i j) ∨
      v = C.vertex i (C.rank i j + 1) := by
  rcases C.ends i hi j a with h|h
  · rw [h]; rfl
  · rw [h]; exact or_comm

include hi common

theorem in_interval {P : Nat → Prop} {r : Nat} (hr : r < C.extra i + 3) (hit : P r)
    {v : V} (hv : v = C.vertex i r ∨ v = C.vertex i (r+1)) :
    Vertex D.endpoints (C.interval i P) v := by
  obtain ⟨e,g⟩ := C.listed i hi r hr
  have p := (C.at_rank e hi v).mpr (by rw [g]; exact hv)
  obtain ⟨z,f,m,t⟩ := ((common _ _ e v).mpr p).1
  exact ⟨z,f,⟨_,e,g.symm ▸ hit,m⟩,t⟩

private theorem meets_rank {j u : N} (a : D.tree.adj j i) (b : D.tree.adj u i)
    (diff : j ≠ u) {v : V}
    (h : Vertex D.endpoints (D.expansion j i) v) (g : Vertex D.endpoints (D.expansion u i) v) :
    ∃ r, C.rank i j ≤ r ∧ r ≤ C.rank i j + 1 ∧ v = C.vertex i r := by
  obtain ⟨w,e,s,t⟩ := g
  have out : D.expansion i j e := Tree.nested b diff.symm s
  have p := (common _ _ a v).mp ⟨h,w,e,out,t⟩
  rcases (C.at_rank a hi v).mp p with eq|eq
  · exact ⟨_,Nat.le_refl _,Nat.le_succ _,eq⟩
  · exact ⟨_,Nat.le_succ _,Nat.le_refl _,eq⟩

theorem intersection {t : Nat} (pos : 0 < t) (lt : t < C.extra i + 3) (v : V) :
    Vertex D.endpoints (C.interval i (fun r => r < t)) v ∧
    Vertex D.endpoints (C.interval i (fun r => t ≤ r)) v ↔
    Pole (C.vertex i 0,C.vertex i t) v := by
  constructor
  · rintro ⟨⟨x,e,⟨j,a,p,m⟩,s⟩,⟨y,f,⟨u,b,q,n⟩,z⟩⟩
    have ne : j ≠ u := by intro h; subst u; omega
    have w : Vertex D.endpoints (D.expansion j i) v := ⟨x,e,m,s⟩
    have g : Vertex D.endpoints (D.expansion u i) v := ⟨y,f,n,z⟩
    obtain ⟨r,_,rj,vr⟩ := C.meets_rank hi common a b ne w g
    obtain ⟨l,ul,ls,vl⟩ := C.meets_rank hi common b a ne.symm g w
    have ran := C.range i hi u b
    by_cases h : l = C.extra i + 3
    · exact .inl (vl.trans (by rw [h,C.join i hi]))
    have eq := C.simple i hi r l (by omega) (by omega) (vr.symm.trans vl)
    have rt : r = t := by omega
    exact .inr (rt ▸ vr)
  · rintro (eq|eq)
    · change v = C.vertex i 0 at eq
      exact ⟨C.in_interval hi common (r:=0) (by omega) pos (.inl eq),
        C.in_interval hi common (r:=C.extra i+2) (by omega) (by omega)
          (.inr (eq.trans (C.join i hi).symm))⟩
    change v = C.vertex i t at eq
    exact ⟨C.in_interval hi common (r:=t-1) (by omega) (by omega)
      (.inr (by rw [Nat.sub_add_cancel pos]; exact eq)),
      C.in_interval hi common (r:=t) lt (Nat.le_refl _) (.inl eq)⟩

end ConvexOrthogonal.SPQR.Cycles
