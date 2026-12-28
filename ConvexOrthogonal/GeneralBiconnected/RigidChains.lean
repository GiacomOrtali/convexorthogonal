import ConvexOrthogonal.GeneralBiconnected.RigidFixed
import ConvexOrthogonal.SeriesParallel.ChainRecognition

/-! §5.3. Standard representatives for chain children. There is only
one oriented path at a given wire, even if the child realization uses
a different order of the edge list, a permutation of the vertices, or
a swapped pair of darts at a subdivision vertex. -/
namespace ConvexOrthogonal.SPQR
open PartialShape Lens
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)}
  {A : Wire D → Frame E → Prop} {B : Frame E → Prop}
  {P : Region E} {H G K : Plane E} {l r a b : Side E}

/-- Only chains use a canonical representative. All other children
retain the rotation system of the actual member of the region. -/
def standard (P : Region E) : Region E := fun G l r =>
  (P G l r ∧ NonChain G) ∨ ∃ c : Chain.Path E,
    G = c.graph ∧ l = c.left ∧ r = c.right ∧ ∃ K, SameCut K G ∧ P K l r

namespace Surface

private theorem two {X : Type} {x y : List X} (p : x.Perm y) (le : y.length ≤ 2) :
    x.IsRotated y := by
  match y with
  | [] => rw [p.eq_nil]
  | [b] => rw [p.eq_singleton]
  | [b,c] =>
    cases x with
    | nil => simp at p
    | cons h t =>
      have hm := p.mem_iff.mp List.mem_cons_self
      rcases List.mem_cons.mp hm with e | e
      · subst h
        rw [p.cons_inv.eq_singleton]
      · have : h = c := List.mem_singleton.mp e
        subst h
        rw [(p.trans (.swap _ _ _)).cons_inv.eq_singleton]
        exact List.isRotated_append (l := [c]) (l' := [b])
  | _ :: _ :: _ :: _ => simp at le

private theorem rows {X : Type} {xs ys : List (List X)}
    (p : List.Forall₂ List.Perm xs ys) (small : ∀ l ∈ ys, l.length ≤ 2) :
    SameRows xs ys := by
  induction p with
  | nil => exact .refl _
  | cons h _ ih =>
    have rest := ih fun l m => small l (List.mem_cons_of_mem _ m)
    have rot := two h (small _ List.mem_cons_self)
    refine ⟨by simp [rest.length],?_,?_⟩
    · intro l m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,List.mem_cons_self,rot⟩
      obtain ⟨v,hv,r⟩ := rest.toRight l m
      exact ⟨_,List.mem_cons_of_mem _ hv,r⟩
    · intro l m
      rcases List.mem_cons.mp m with rfl | m
      · exact ⟨_,List.mem_cons_self,rot⟩
      obtain ⟨v,hv,r⟩ := rest.toLeft l m
      exact ⟨_,List.mem_cons_of_mem _ hv,r⟩

private theorem single (f : Chain.OneFace G l r) {i : Dart E}
    (h : AtPole G i u) (e : i = l.start ∨ i = r.start) : u.inside = [i] := by
  obtain ⟨_,⟨he,x,y,m,rfl⟩,p⟩ := h
  have pm := List.perm_append_comm.trans p
  have hi : i ∈ x ++ y := List.perm_append_comm.mem_iff.mp (List.mem_of_mem_head? he)
  apply List.Perm.eq_singleton
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mp u.distinct).1
    (by simp : [i].Nodup)).mpr
  intro t
  rw [List.mem_singleton]
  exact ⟨fun ht => f.pole m (pm.mem_iff.mpr ht) hi e,fun eq => eq ▸ pm.mem_iff.mp hi⟩

private theorem face (s : Surface H D d u v P B) (g : P G l r)
    (chain : ¬NonChain G) : Chain.OneFace G l r := by
  obtain ⟨_,_,tracks⟩ := s.side.edges
  exact ⟨s.parts _ _ _ g,(tracks _ _ _ g).2,Classical.byContradiction fun h => chain (.inl h),
    s.outer _ _ _ g,s.regular _ _ _ g⟩

theorem chain_same (s : Surface H D d u v P B) (inp : H.Input)
    (g : P G l r) (k : P K a b) (chain : ¬NonChain G) :
    SameCut K G ∧ a = l ∧ b = r := by
  have fg := s.face g chain
  have fk := s.face k (fun h => chain ((s.nonChain inp g k).mpr h))
  have ⟨gu,gv⟩ := s.marked _ _ _ g
  have ⟨ku,kv⟩ := s.marked _ _ _ k
  have eU := (single fk ku (.inr rfl)).symm.trans (single fg gu (.inr rfl))
  have eV := (single fk kv (.inl rfl)).symm.trans (single fg gv (.inl rfl))
  obtain ⟨_,z,p,f⟩ := s.fixed inp g k
  have h := rows f fun _ m => fg.degree m
  have rot : SameRows K.vertices G.vertices :=
    ⟨p.length_eq.trans h.length,
      fun x m => h.toRight _ (p.mem_iff.mp m),
      fun x m => by obtain ⟨w,hw,rw⟩ := h.toLeft _ m; exact ⟨w,p.mem_iff.mpr hw,rw⟩⟩
  exact SameCut.of_rotations fk.hp fg.hp fk.follows fg.follows
    (s.euler _ _ _ k) (s.euler _ _ _ g) rot (by simp [fk.no_inner]) (by simp [fg.no_inner])
    fk.cut fg.cut (List.cons.inj eV).1 (List.cons.inj eU).1

theorem chain (s : Surface H D d u v P B) (inp : H.Input)
    (g : P G l r) (small : ¬NonChain G) :
    ∃ c : Chain.Path E, c.Ports u v ∧ ∀ K a b, P K a b →
      SameCut K c.graph ∧ a = c.left ∧ b = c.right := by
  have f := s.face g small
  have ⟨gu,gv⟩ := s.marked _ _ _ g
  have same := f.same (s.euler _ _ _ g) (s.nonempty inp g)
  refine ⟨f.path,⟨?_,single f gv (.inl rfl)⟩,?_⟩
  · exact (single f gu (.inr rfl)).trans (congrArg (fun x : Side E => [x.start]) f.right)
  intro K a b k
  obtain ⟨cut,left,right⟩ := s.chain_same inp g k small
  exact ⟨cut.trans same,left,right.trans f.right⟩

theorem standardize (s : Surface H D d u v P B) (inp : H.Input) (g : P G l r) :
    ∃ K, SameCut G K ∧ standard P K l r := by
  by_cases nc : NonChain G
  · exact ⟨G,SameCut.refl (s.parts _ _ _ g),.inl ⟨g,nc⟩⟩
  obtain ⟨c,_,all⟩ := s.chain inp g nc
  obtain ⟨cut,left,right⟩ := all _ _ _ g
  exact ⟨_,cut,.inr ⟨c,rfl,left,right,G,cut,g⟩⟩

end Surface

theorem RStep.standardize {R : RStep D d J} {X : RStep.Parts J E} (x : R.Belongs X F)
    (inp : H.Input) (ih : ∀ j, Situated H L F A (R.wire j)) :
    ∃ Y, RStep.Same X Y ∧ R.Belongs Y (fun w => standard (F w)) := by
  have one (j) : ∃ t : Σ G : Plane E, Parallel.Branch G,
      SameCut (X.item j).1 t.1 ∧ (X.item j).2.left = t.2.left ∧
      (X.item j).2.right = t.2.right ∧ standard (F (R.wire j)) t.1 t.2.left t.2.right := by
    obtain ⟨K,same,member⟩ := (ih j).standardize inp (x j)
    obtain ⟨c,l,r⟩ := Plane.branch_exists same.target
      (same.euler ((ih j).euler _ _ _ (x j))) (same.outer.symm.trans ((ih j).outer _ _ _ (x j)))
      (same.regular ((ih j).regular _ _ _ (x j)))
    exact ⟨⟨K,c⟩,same,l.symm,r.symm,by rw [l,r]; exact member⟩
  obtain ⟨ys,hy⟩ := Classical.axiomOfChoice one
  let Y : RStep.Parts J E := {
    item := ys
    owner := X.owner
    home := fun j e he => X.home j e ((hy j).1.edges.mem_iff.mpr he) }
  exact ⟨Y,⟨fun j => (hy j).1,fun j => (hy j).2.1,fun j => (hy j).2.2.1⟩,
    fun j => (hy j).2.2.2⟩

end ConvexOrthogonal.SPQR
