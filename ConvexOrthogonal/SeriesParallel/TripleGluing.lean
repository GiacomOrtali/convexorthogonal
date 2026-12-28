import ConvexOrthogonal.SeriesParallel.TripleAcceptance
import ConvexOrthogonal.SeriesParallel.ParallelRotation

/-! §4.3, le:26. Construct the parent by identifying X and Y, then
the result and Z. The first face survives the second identification.
The two face words below start at the sector preceding the first dart,
so their initial T is the final T in the paper's cyclic convention. -/

namespace ConvexOrthogonal.Triple
open Join Letter PartialShape

variable {E : Type} {G H I K : Plane E}
  {p : PartialShape G} {q : PartialShape H} {r : PartialShape I}
  {ux vx uy vy uz vz u v : PoleSpec (Dart E)}
  {x : State ux vx} {y : State uy vy} {z : State uz vz} {s : State u v}

/-- All data visible after the ordered gluing. The last two assertions
specify the actual words of the two new faces in the parent assignment. -/
structure Result (p : PartialShape G) (q : PartialShape H) (r : PartialShape I)
    (s : State u v) (t : PartialShape K) : Prop where
  state : t.HasState s
  cost : K.cost t.shape = G.cost p.shape + H.cost q.shape + I.cost r.shape
  edges : K.edges = G.edges ++ H.edges ++ I.edges
  inner : K.inner = (q.right.darts ++ r.left.darts) ::
    (((p.right.darts ++ q.left.darts) :: (G.inner ++ H.inner)) ++ I.inner)
  outer : K.outer = r.right.darts ++ p.left.darts
  vertices : ∃ rest, K.vertices = s.portU.block :: s.portV.block :: rest
  rotation : G.FollowsRotation → H.FollowsRotation → I.FollowsRotation → K.FollowsRotation
  left : t.left = p.left
  right : t.right = r.right
  wordL : t.L = p.L
  wordR : t.R = r.R
  first : t.shape.boundary (p.right.darts ++ q.left.darts) = [T] ++ path p.R (some T) q.L
  second : t.shape.boundary (q.right.darts ++ r.left.darts) = [T] ++ path q.R (some T) r.L

theorem Result.faces {t : PartialShape K} (h : Result p q r s t) :
    Closed .I (face p.R (some T) q.L (some T)) ∧
    Closed .I (face q.R (some T) r.L (some T)) := by
  have first : Closed .I (t.shape.boundary (p.right.darts ++ q.left.darts)) :=
    (t.internal _ (by simp [h.inner])).2
  have second : Closed .I (t.shape.boundary (q.right.darts ++ r.left.darts)) :=
    (t.internal _ (by simp [h.inner])).2
  rw [h.first] at first
  rw [h.second] at second
  exact ⟨first.rotate,second.rotate⟩

private theorem junction [DecidableEq E] (j : Parallel.Gluing p q x y s (some T) (some T)) :
    j.shape.boundary (p.right.darts ++ q.left.darts) = [T] ++ path p.R (some T) q.L := by
  have side (w : Side E) :
      j.shape.boundary w.darts = (j.shape.sector w.start).toList ++ w.word j.shape := by
    simp [Side.darts,Side.word,Shape.boundary,Shape.chunk,List.append_assoc]
  rw [Shape.boundary_append,side,side,j.atA.2.1,j.atB.2.1,
    (j.copyA.side j.A (.inr rfl)).1,(j.copyB.side j.B (.inl rfl)).1]
  simp [path,R,L]

private theorem preserve {f : Dart E → Int} {t : Shape E}
    (c : Parallel.Child p x.portU x.portV) (h : Parallel.Copy p t f)
    {l : List (Dart E)} (hl : l ∈ G.inner) : t.boundary l = p.shape.boundary l := by
  unfold Shape.boundary
  apply congrArg List.flatten
  apply List.map_congr_left
  intro d hd
  obtain ⟨he,hu,hv⟩ := c.interior (List.mem_append_right _ (List.mem_append_right _
    (List.mem_flatten.mpr ⟨l,hl,hd⟩)))
  rw [Shape.chunk,Shape.chunk,(h.rest _ he hu hv).2,h.turns he]

private theorem first_ok (hx : p.HasState x) (hy : q.HasState y)
    (xr : x.kind.right = .I) (yl : y.kind.left = .I)
    (ok : acceptFace .I (readFace .I x.R (some T) y.L (some T)) = true) :
    Closed .I (face p.R (some T) q.L (some T)) := by
  have pr : Admissible .I p.R := by rw [← xr,← hx.1]; exact p.right_ok
  have ql : Admissible .I q.L := by rw [← yl,← hy.1]; exact q.left_ok
  rw [← hx.2.2.1,← hy.2.1] at ok
  exact (accept_face_iff _ _ pr ql).mp ok

/-- le:26, ordered forward implication. The intermediate assignment is
constructed on G∪H, including its type and state. No candidate for it
or for the final parent occurs among the inputs. -/
def assembleData [DecidableEq E] (hx : p.HasState x) (hy : q.HasState y) (hz : r.HasState z)
    (h : Accepted x y z s) (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (X : Parallel.Child p x.portU x.portV) (Y : Parallel.Child q y.portU y.portV)
    (Z : Parallel.Child r z.portU z.portV) :
    (K : Plane E) × {t : PartialShape K // Result p q r s t ∧
      K.vertices = s.portU.block :: s.portV.block :: ((X.others ++ Y.others) ++ Z.others)} := by
  obtain ⟨a,b,m,h₁,h₂⟩ := h.factorData
  obtain ⟨au,av,xl,xr,yl,yr,sl,sr,f⟩ := h₁
  obtain ⟨bu,bv,ml,mr,zl,zr,tl,tr,g⟩ := h₂
  have dis := (List.nodup_append.mp edges).1
  let j : Parallel.Gluing p q x y m (some T) (some T) := ⟨X,Y,au,av,dis⟩
  have hl := (congrArg PairType.left hx.1).trans xl
  have hr := (congrArg PairType.right hy.1).trans yr
  have ok := first_ok hx hy xr yl f
  let pq := j.combined hl hr ok
  have hm : pq.HasState m := j.state hl hr ok (hx.2.1.trans sl) (hy.2.2.1.trans sr)
  let M : Parallel.Child pq m.portU m.portV := {
    U := ⟨[],m.portU.block,m.portV.block :: (X.others ++ Y.others),.refl _,
      List.append_nil _,hm.2.2.2.1,.inr rfl⟩
    V := ⟨[],m.portV.block,m.portU.block :: (X.others ++ Y.others),.swap _ _ _,
      List.append_nil _,hm.2.2.2.2,.inl rfl⟩
    others := X.others ++ Y.others
    split := .refl _ }
  let k : Parallel.Gluing pq r m z s (some T) (some T) := ⟨M,Z,bu,bv,edges⟩
  have hl' := (congrArg PairType.left hm.1).trans ml
  have hr' := (congrArg PairType.right hz.1).trans zr
  have ok' := first_ok hm hz mr zl g
  let t := k.combined hl' hr' ok'
  have eqL : pq.L = p.L := (j.copyA.side X (.inl rfl)).1
  have eqR : pq.R = q.R := (j.copyB.side Y (.inr rfl)).1
  refine ⟨k.graph,t,⟨k.state hl' hr' ok' (hm.2.1.trans tl) (hz.2.2.1.trans tr),
    ?_,rfl,rfl,rfl,⟨_,rfl⟩,fun hg hh hi => k.follows (j.follows hg hh) hi,rfl,rfl,
    (k.copyA.side M (.inl rfl)).1.trans eqL,(k.copyB.side Z (.inr rfl)).1,?_,?_⟩,rfl⟩
  · exact k.cost.trans (congrArg (· + I.cost r.shape) j.cost)
  · exact (preserve M k.copyA (by simp [Parallel.Gluing.graph])).trans (junction j)
  · exact (junction k).trans (by rw [eqR])

theorem forward_detailed (hx : p.HasState x) (hy : q.HasState y) (hz : r.HasState z)
    (h : Accepted x y z s) (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (dx : p.left.start ∉ x.portU.block) (dy : q.left.start ∉ y.portU.block)
    (dz : r.left.start ∉ z.portU.block) :
    ∃ (X : Parallel.Child p x.portU x.portV) (Y : Parallel.Child q y.portU y.portV)
      (Z : Parallel.Child r z.portU z.portV) (K : Plane E) (t : PartialShape K),
      Result p q r s t ∧
        K.vertices = s.portU.block :: s.portV.block :: ((X.others ++ Y.others) ++ Z.others) := by
  classical
  obtain ⟨X⟩ := Parallel.child_exists hx.2.2.2.1 hx.2.2.2.2 dx
  obtain ⟨Y⟩ := Parallel.child_exists hy.2.2.2.1 hy.2.2.2.2 dy
  obtain ⟨Z⟩ := Parallel.child_exists hz.2.2.2.1 hz.2.2.2.2 dz
  obtain ⟨K,t,hr,hv⟩ := assembleData hx hy hz h edges X Y Z
  exact ⟨X,Y,Z,K,t,hr,hv⟩

theorem forward (hx : p.HasState x) (hy : q.HasState y) (hz : r.HasState z)
    (h : Accepted x y z s) (edges : (G.edges ++ H.edges ++ I.edges).Nodup)
    (dx : p.left.start ∉ x.portU.block) (dy : q.left.start ∉ y.portU.block)
    (dz : r.left.start ∉ z.portU.block) :
    ∃ (K : Plane E) (t : PartialShape K), Result p q r s t := by
  obtain ⟨_,_,_,K,t,h,_⟩ := forward_detailed hx hy hz h edges dx dy dz
  exact ⟨K,t,h⟩

end ConvexOrthogonal.Triple
