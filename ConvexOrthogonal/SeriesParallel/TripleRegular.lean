import ConvexOrthogonal.SeriesParallel.TripleGluing
import ConvexOrthogonal.SeriesParallel.ParallelRegular

/-! §4.3, le:26. On the very graph produced by the ordered P3
construction, prove connectivity, simplicity of all faces, and the
two side conditions needed at a further composition. -/
namespace ConvexOrthogonal.Triple
variable {E : Type} {G H I K : Plane E}
  {p : PartialShape G} {q : PartialShape H} {r : PartialShape I}
  {ux vx uy vy uz vz u v : PoleSpec (Dart E)}
  {x : State ux vx} {y : State uy vy} {z : State uz vz} {s : State u v}

/-- The vertex list matters here. An unconstrained extra list of
vertices in `Result.vertices` would not prescribe the local rotations. -/
theorem Result.regular {t : PartialShape K} (out : Result p q r s t)
    (hx : p.HasState x) (hy : q.HasState y) (h : Accepted x y z s)
    (X : Parallel.Child p x.portU x.portV) (Y : Parallel.Child q y.portU y.portV)
    (Z : Parallel.Child r z.portU z.portV)
    (vert : K.vertices = s.portU.block :: s.portV.block :: ((X.others ++ Y.others) ++ Z.others))
    (ga : Parallel.RegularSides p x.portU x.portV)
    (gb : Parallel.RegularSides q y.portU y.portV)
    (gc : Parallel.RegularSides r z.portU z.portV)
    (cg : G.DartConnected) (ch : H.DartConnected) (ci : I.DartConnected) :
    K.DartConnected ∧ Parallel.RegularSides t s.portU s.portV ∧
    ∀ l ∈ K.outer :: K.inner, K.SimpleFace l := by
  classical
  have edges := t.partition.1
  rw [out.edges] at edges
  obtain ⟨a,b,m,h₁,h₂⟩ := h.factor
  obtain ⟨tu,tv,au,av,hl,_,_,hr,sl,sr,ok⟩ := (Parallel.accepted_iff hx hy).mp h₁
  obtain ⟨ru,rv,bu,bv,_⟩ := h₂
  let j : Parallel.Gluing p q x y m tu tv := ⟨X,Y,au,av,(List.nodup_append.mp edges).1⟩
  let pq := j.combined hl hr ok
  have hm : pq.HasState m := j.state hl hr ok sl sr
  let M : Parallel.Child pq m.portU m.portV := {
    U := ⟨[],m.portU.block,m.portV.block :: (X.others ++ Y.others),.refl _,
      List.append_nil _,hm.2.2.2.1,.inr rfl⟩
    V := ⟨[],m.portV.block,m.portU.block :: (X.others ++ Y.others),.swap _ _ _,
      List.append_nil _,hm.2.2.2.2,.inl rfl⟩
    others := X.others ++ Y.others
    split := .refl _ }
  let k : Parallel.Gluing pq r m z s ru rv := ⟨M,Z,bu,bv,edges⟩
  have eq : K = k.graph := by
    have e := out.edges
    have f := out.inner
    have o := out.outer
    cases K
    simp only at e vert f o
    rw [e,vert,f,o]
    rfl
  subst K
  have gm : Parallel.RegularSides pq m.portU m.portV := j.regular ga gb rfl rfl
  exact ⟨k.connected (j.connected cg ch) ci,k.regular gm gc out.left out.right,
    k.simple_faces gm gc⟩

theorem regular_forward (hx : p.HasState x) (hy : q.HasState y) (hz : r.HasState z)
    (h : Accepted x y z s) (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (ga : Parallel.RegularSides p x.portU x.portV)
    (gb : Parallel.RegularSides q y.portU y.portV)
    (gc : Parallel.RegularSides r z.portU z.portV)
    (cg : G.DartConnected) (ch : H.DartConnected) (ci : I.DartConnected)
    (rg : G.FollowsRotation) (rh : H.FollowsRotation) (ri : I.FollowsRotation) :
    ∃ (K : Plane E) (t : PartialShape K), Result p q r s t ∧ K.FollowsRotation ∧
      K.DartConnected ∧ Parallel.RegularSides t s.portU s.portV ∧
      ∀ l ∈ K.outer :: K.inner, K.SimpleFace l := by
  obtain ⟨X,Y,Z,K,t,out,vert⟩ := forward_detailed hx hy hz h edges
    (ga.left_end _ List.mem_cons_self) (gb.left_end _ List.mem_cons_self)
    (gc.left_end _ List.mem_cons_self)
  exact ⟨K,t,out,out.rotation rg rh ri,out.regular hx hy h X Y Z vert ga gb gc cg ch ci⟩

end ConvexOrthogonal.Triple
