import ConvexOrthogonal.GeneralBiconnected.ContextAtoms
import ConvexOrthogonal.GeneralBiconnected.InheritMeaning

/-! §4 le:21(b). A real edge in a partial context inherits both
path labels. Neither simple open side can use both darts of one
edge, even when the other side revisits some of its vertices. -/
namespace ConvexOrthogonal.Oracle.Seam
open Plane SPQR
variable {E : Type} {p : Item E} {d : Dart E}

private theorem separate_open {G : Plane E} {a b : Side E}
    (nd : (a.darts ++ b.darts).Nodup)
    (step : ∀ x y, CyclicNext (a.darts ++ b.darts) x y → G.Successor x y)
    (simple : G.SimpleFace (b.start :: a.darts))
    (h : d ∈ a.darts) (t : d.twin ∈ a.darts) : False := by
  have turn {x y} (m : x ∈ a.darts) (n : x.twin ∈ a.darts)
      (next : CyclicNext (a.darts ++ b.darts) x y) : y = x.twin := by
    have mem : y ∈ b.start :: a.darts := by
      obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp m
      rw [eq] at nd next ⊢
      cases r with
      | nil =>
        have e := Route.next_unique nd next
          (show CyclicNext _ x b.start from ⟨l,b.darts,by simp,rfl⟩)
        exact e.symm ▸ List.mem_cons_self
      | cons j r =>
        have e := Route.next_unique nd next
          (show CyclicNext _ x j from ⟨l,j :: (r ++ b.darts),by simp,rfl⟩)
        simp [e]
    obtain ⟨v,hv,link⟩ := step _ _ next
    exact simple _ hv _ link.mem_target _ (List.mem_reverse.mp link.reverse.mem_target)
      mem (List.mem_cons_of_mem _ n)
  have both (x y) (next : CyclicNext (a.darts ++ b.darts) x y) (m : x = d ∨ x = d.twin) :
      y = d ∨ y = d.twin := by
    rcases m with rfl | rfl
    · exact .inr (turn h t next)
    exact .inl (by simpa [Dart.twin] using turn t (by simpa [Dart.twin] using h) next)
  have e := Route.close_next (fun x => x = d ∨ x = d.twin) both
    (List.mem_append_left _ h) (.inl rfl) b.start (List.mem_append_right _ List.mem_cons_self)
  exact (List.nodup_append.mp nd).2.2 _ (e.elim (fun q => q.symm ▸ h) (fun q => q.symm ▸ t))
    _ List.mem_cons_self rfl

private theorem atomic_side (p : Item E) (d : Dart E) (m : d.1 ∈ p.1.edges) :
    ∃ t, SPQR.Segment p ⟨d,[]⟩ t ∧ Admissible t ((Side.mk d []).word p.2.shape) := by
  have one {ds : List (Dart E)} (hit : d ∈ ds) : List.IsInfix (Side.mk d []).darts ds := by
    obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hit
    exact ⟨l,r,by simp [e,Side.darts]⟩
  have hit := p.2.partition.walks.mem_iff.mpr ((mem_darts d _).mpr m)
  rw [List.flatten_cons,p.2.cut] at hit
  rcases List.mem_append.mp hit with outer | inner
  · rcases List.mem_append.mp outer with r | l
    · exact ⟨_,.inr (.inl ⟨rfl,one r⟩),p.2.right_ok.infix_of (Side.in_side (one r))⟩
    exact ⟨_,.inl ⟨rfl,one l⟩,p.2.left_ok.infix_of (Side.in_side (one l))⟩
  obtain ⟨f,hf,inside⟩ := List.mem_flatten.mp inner
  have closed := (p.2.internal f hf).2
  have cyc : CyclicFactor (Side.mk d []).darts f := ⟨[],f,rfl,by rw [List.append_nil]; exact one inside⟩
  exact ⟨.I,.inr (.inr ⟨rfl,f,hf,f,.refl _,one inside⟩),
    (Side.inherit_cyclic (s:=p.2.shape) (z:=p.2.shape) (t:=.I) cyc ⟨fun _ _ => rfl,fun _ _ => rfl⟩ closed.2 closed.1).2.1⟩

private theorem outer_pos (h : SPQR.Segment p ⟨d,[]⟩ .O) :
    (p.2.kind.left = .O ∧ d ∈ p.2.left.darts) ∨
    (p.2.kind.right = .O ∧ d ∈ p.2.right.darts) := by
  rcases h with ⟨l,m⟩ | ⟨r,m⟩ | ⟨e,_⟩
  · exact .inl ⟨l.symm,m.subset List.mem_cons_self⟩
  · exact .inr ⟨r.symm,m.subset List.mem_cons_self⟩
  cases e

theorem open_atom (p : Item E) (reg : p.1.RegularBoundary p.2.left p.2.right)
    (order : p.1.FollowsRotation) (d : Dart E) (he : d.1 ∈ p.1.edges) :
    ∃ z : PartialShape (Q.graph d), z.left = ⟨d.twin,[]⟩ ∧ z.right = ⟨d,[]⟩ ∧
      SPQR.Inherits p ⟨Q.graph d,z⟩ := by
  obtain ⟨l,hl,al⟩ := atomic_side p d.twin he
  obtain ⟨r,hr,ar⟩ := atomic_side p d he
  have kind : ∃ t : PairType, t.left = l ∧ t.right = r := by
    cases l <;> cases r
    · exact ⟨.II,rfl,rfl⟩
    · exact ⟨.IO,rfl,rfl⟩
    · exact ⟨.OI,rfl,rfl⟩
    have nd := p.2.partition.outer_nodup
    have next := order _ List.mem_cons_self
    rw [p.2.cut] at nd next
    exfalso
    rcases outer_pos hr with ⟨a,m⟩ | ⟨a,m⟩ <;> rcases outer_pos hl with ⟨b,n⟩ | ⟨b,n⟩
    · exact separate_open (List.perm_append_comm.nodup nd) (fun _ _ g => next _ _ g.rotate)
        reg.left m n
    · cases hk : p.2.kind <;> simp [hk,PairType.left,PairType.right] at a b
    · cases hk : p.2.kind <;> simp [hk,PairType.left,PairType.right] at a b
    exact separate_open nd next reg.right m n
  obtain ⟨t,rfl,rfl⟩ := kind
  let z : PartialShape (Q.graph d) := {
    shape := p.2.shape
    angle := fun _ => 4
    left := ⟨d.twin,[]⟩
    right := ⟨d,[]⟩
    kind := t
    partition := Q.partitions d
    euler := rfl
    sectors := by
      intro v hv
      simp [Q.graph] at hv
      rcases hv with rfl | rfl <;> rfl
    sizes := by simp
    internal := by simp [Q.graph]
    cut := rfl
    left_measured := by simp [Side.measured]
    right_measured := by simp [Side.measured]
    left_ok := al
    right_ok := ar }
  exact ⟨z,rfl,rfl,rfl,fun _ h => (List.mem_singleton.mp h).symm ▸ he,
    fun _ m => (List.not_mem_nil m).elim,hl,hr⟩

end ConvexOrthogonal.Oracle.Seam
