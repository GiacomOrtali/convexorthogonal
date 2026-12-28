import ConvexOrthogonal.GeneralBiconnected.RigidCatalog
import ConvexOrthogonal.SeriesParallel.RemovalSame

/-! §§5.2–5.3. All realizations of one oriented SPQR side have the
same underlying edge-labelled incidence graph. Interior vertices are
identified in the original graph and poles by their dart sets. This
also fixes the list of eligible children before choosing rotations in
the descendant subtrees. -/
namespace ConvexOrthogonal.SPQR
open PartialShape Lens
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)}
  {A : Wire D → Frame E → Prop} {B : Frame E → Prop}
  {P : Region E} {H G K : Plane E} {l r a b : Side E}

namespace Surface

private theorem match_rows {X : Type} {x y : List (List X)}
    (nx : x.flatten.Nodup)
    (ex : ∀ l ∈ x, l ≠ []) (ey : ∀ l ∈ y, l ≠ [])
    (p : x.flatten.Perm y.flatten) (one : ∀ l ∈ x, ∃ t ∈ y, t.Perm l) :
    ∃ z, y.Perm z ∧ List.Forall₂ List.Perm z x := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => exact ⟨[],.nil,.nil⟩
    | cons l ls =>
      obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (ey l List.mem_cons_self)
      have : i ∈ ([] : List X) := p.mem_iff.mpr (List.mem_flatten.mpr ⟨l,List.mem_cons_self,hi⟩)
      contradiction
  | cons l ls ih =>
    obtain ⟨t,ht,pt⟩ := one l List.mem_cons_self
    obtain ⟨m,n,rfl⟩ := List.mem_iff_append.mp ht
    have split : (m ++ t :: n).Perm (t :: (m ++ n)) := List.perm_middle
    have f := p.trans split.flatten
    rw [List.flatten_cons,List.flatten_cons] at f
    have rest := (List.perm_append_left_iff l).mp (f.trans (pt.append_right _))
    rw [List.flatten_cons,List.nodup_append] at nx
    have ex' : ∀ w ∈ ls, w ≠ [] := fun w h => ex w (List.mem_cons_of_mem _ h)
    have ey' : ∀ w ∈ m ++ n, w ≠ [] :=
      fun w h => ey w (split.mem_iff.mpr (List.mem_cons_of_mem _ h))
    have step : ∀ w ∈ ls, ∃ v ∈ m ++ n, v.Perm w := by
      intro w hw
      obtain ⟨v,hv,pv⟩ := one w (List.mem_cons_of_mem _ hw)
      rcases List.mem_cons.mp (split.mem_iff.mp hv) with e | e
      · subst v
        obtain ⟨i,hi⟩ := List.exists_mem_of_ne_nil _ (ex' _ hw)
        exact (nx.2.2 i (pt.mem_iff.mp (pv.mem_iff.mpr hi)) i
          (List.mem_flatten.mpr ⟨_,hw,hi⟩) rfl).elim
      exact ⟨v,e,pv⟩
    obtain ⟨z,hz,h⟩ := ih nx.2.1 ex' ey' rest step
    exact ⟨t :: z,split.trans (.cons _ hz),.cons pt h⟩

private theorem row {i : Dart E} {xs : List (Dart E)} (hp : G.Partitions)
    (h : AtPole G i u) (hx : xs ∈ G.vertices) (hi : i ∈ xs) :
    xs.Perm u.inside := by
  obtain ⟨_,⟨he,x,y,m,rfl⟩,p⟩ := h
  have eq := Boundary.unique hp hx m hi
    (List.perm_append_comm.mem_iff.mp (List.mem_of_mem_head? he))
  rw [eq]
  exact List.perm_append_comm.trans p

private theorem pole {i : Dart E} (h : AtPole G i u) :
    ∃ xs ∈ G.vertices, i ∈ xs ∧ xs.Perm u.inside := by
  obtain ⟨_,⟨he,x,y,m,rfl⟩,p⟩ := h
  exact ⟨x ++ y,m,List.perm_append_comm.mem_iff.mp (List.mem_of_mem_head? he),
    List.perm_append_comm.trans p⟩

private theorem avoids {i k t : Dart E} {xs ys : List (Dart E)}
    (hp : G.Partitions) (kp : K.Partitions)
    (g : AtPole G i u) (j : AtPole K k u)
    (hx : xs ∈ G.vertices) (hy : ys ∈ K.vertices)
    (tx : t ∈ xs) (ty : t ∈ ys) (ne : i ∉ xs) : k ∉ ys := by
  intro hk
  obtain ⟨zs,hz,iz,pz⟩ := pole g
  have tz := pz.mem_iff.mpr ((row kp j hy hk).mem_iff.mp ty)
  exact ne ((Boundary.unique hp hz hx tz tx) ▸ iz)

theorem nonempty (s : Surface H D d u v P B) (inp : H.Input) (g : P G l r) :
    ∀ x ∈ G.vertices, x ≠ [] := by
  rintro _ m rfl
  obtain ⟨w,hw,p⟩ := s.interior _ _ _ g _ m (by simp) (by simp)
  have := inp.degree _ hw
  rw [← p.nil_eq] at this
  contradiction

theorem fixed (s : Surface H D d u v P B) (inp : H.Input)
    (g : P G l r) (k : P K a b) : Embedding.Fixed G K := by
  obtain ⟨_,_,tracks⟩ := s.side.edges
  have edge := (tracks _ _ _ g).1.trans (tracks _ _ _ k).1.symm
  have hp := s.parts _ _ _ g
  have kp := s.parts _ _ _ k
  have flat := hp.vertices.trans ((edge.flatMap_right
    (fun e => [(e,false),(e,true)])).trans kp.vertices.symm)
  refine ⟨edge.symm,match_rows (hp.vertices.symm.nodup (Plane.darts_nodup _ hp.unique))
    (s.nonempty inp g) (s.nonempty inp k) flat ?_⟩
  have ⟨gl,gr⟩ := s.marked _ _ _ g
  have ⟨kl,kr⟩ := s.marked _ _ _ k
  intro x hx
  by_cases left : l.start ∈ x
  · obtain ⟨y,hy,_,p⟩ := pole kr
    exact ⟨y,hy,p.trans (row hp gr hx left).symm⟩
  by_cases right : r.start ∈ x
  · obtain ⟨y,hy,_,p⟩ := pole kl
    exact ⟨y,hy,p.trans (row hp gl hx right).symm⟩
  obtain ⟨t,tx⟩ := List.exists_mem_of_ne_nil _ (s.nonempty inp g _ hx)
  obtain ⟨y,hy,ty⟩ := List.mem_flatten.mp (flat.mem_iff.mp (List.mem_flatten.mpr ⟨_,hx,tx⟩))
  obtain ⟨c,hc,px⟩ := s.interior _ _ _ g x hx left right
  obtain ⟨z,hz,py⟩ := s.interior _ _ _ k y hy
    (avoids hp kp gr kr hx hy tx ty left) (avoids hp kp gl kl hx hy tx ty right)
  have eq := Boundary.unique inp.part hc hz (px.mem_iff.mp tx) (py.mem_iff.mp ty)
  subst z
  exact ⟨y,hy,py.trans px.symm⟩

private theorem sizes {xs ys : List (List (Dart E))} (p : List.Forall₂ List.Perm xs ys) :
    xs.map List.length = ys.map List.length := by
  induction p with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons,h.length_eq,ih]

theorem nonChain (s : Surface H D d u v P B) (inp : H.Input)
    (g : P G l r) (k : P K a b) : NonChain G ↔ NonChain K := by
  obtain ⟨e,z,p,f⟩ := s.fixed inp g k
  have size := sizes f
  have eq := congrArg List.length size
  simp only [List.length_map] at eq
  have inner : K.inner.length = G.inner.length := by
    have := s.euler _ _ _ g
    have := s.euler _ _ _ k
    have := e.length_eq
    have := p.length_eq
    omega
  have deg : (K.vertices.map List.length).Perm (G.vertices.map List.length) := by
    rw [← size]
    exact p.map _
  unfold NonChain
  refine or_congr ?_ ?_
  · apply not_congr
    rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,inner]
  constructor
  · rintro ⟨w,hw,lt⟩
    obtain ⟨y,hy,he⟩ := List.mem_map.mp (deg.mem_iff.mpr (List.mem_map.mpr ⟨_,hw,rfl⟩))
    exact ⟨y,hy,by rw [he]; exact lt⟩
  · rintro ⟨w,hw,lt⟩
    obtain ⟨y,hy,he⟩ := List.mem_map.mp (deg.mem_iff.mp (List.mem_map.mpr ⟨_,hw,rfl⟩))
    exact ⟨y,hy,by rw [he]; exact lt⟩

theorem lens_superset (s : Surface H D d u v P B) (inp : H.Input)
    (g : P G l r) (nc : NonChain G) :
    Region.Includes (Embedding.systems G) P u v := by
  intro K a b k _
  obtain ⟨_,_,tracks⟩ := s.side.edges
  exact ⟨K,SameCut.refl (s.parts _ _ _ k),s.fixed inp g k,(tracks _ _ _ k).2,
    s.connected _ _ _ k,(s.nonChain inp g k).mp nc,s.regular _ _ _ k⟩

end Surface

theorem RStep.eligible_eq [DecidableEq J] {R : RStep D d J} {X Y : RStep.Parts J E}
    (x : R.Belongs X F) (y : R.Belongs Y F) (input : H.Input)
    (ih : ∀ j, Situated H L F A (R.wire j)) (t : PairType) :
    R.eligible X t = R.eligible Y t := by
  apply Finset.ext
  intro j
  have eq : (R.exposure X).outside t = (R.exposure Y).outside t := by cases t <;> rfl
  rw [R.eligible_iff,R.eligible_iff,eq,(ih j).nonChain input (x j) (y j)]

end ConvexOrthogonal.SPQR
