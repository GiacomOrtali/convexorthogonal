import ConvexOrthogonal.GeneralBiconnected.CutSums

/-! §§2, 5.3. Decide cut membership using only the listed
directions of the decomposition. A pass marks all branches
containing a given Q leaf. The result can be read independently
of the cost tables and of the choice of pole orders. -/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N E V : Type} {D : Data N E V}

theorem split_leaf (d : Direction D.tree) (e : E) :
    SideOf D d e ↔ D.q e = d.src ∨ ∃ y, d.Child y ∧ SideOf D y e := by
  constructor
  · intro here
    rcases Tree.branches (T:=D.tree) (a:=d.src) (D.q e) with eq|⟨j,hj,h⟩
    · exact .inl eq
    refine .inr ⟨⟨j,d.src,hj⟩,⟨rfl,?_⟩,h⟩
    intro eq
    change j = d.dst at eq
    subst j
    exact Tree.disjoint d.edge here h
  · rintro (eq|⟨y,child,q⟩)
    · unfold SideOf Data.expansion
      rw [eq]
      exact Tree.side_start
    exact side_le child q

variable [DecidableEq N]

def markRule (D : Data N E V) (ds : List (Direction D.tree)) (e : E) :
    Rule D.tree Bool :=
  fun d sub => decide (D.q e = d.src) || ds.any fun y =>
    if h : y.dst = d.src ∧ y.src ≠ d.dst then sub y h else false

theorem markRule_iff (D : Data N E V) (ds : List (Direction D.tree)) (full : ∀ i, i ∈ ds)
    (e : E) (d : Direction D.tree) (tab : Direction D.tree → Bool) :
    markRule D ds e d (fun i _ => tab i) = true ↔
      D.q e = d.src ∨ ∃ y, d.Child y ∧ tab y = true := by
  simp only [markRule,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨y,_,h⟩
    split at h
    next child => exact ⟨y,child,h⟩
    next => contradiction
  · rintro ⟨y,c,h⟩
    exact ⟨y,full y,by split; exact h; next bad => exact (bad c).elim⟩

def marks (D : Data N E V) [DecidableEq (Direction D.tree)] (ds : List (Direction D.tree)) (d : Direction D.tree) (e : E) :=
  ds.foldl (write (markRule D ds e)) (fun _ => false) d

theorem marks_iff (D : Data N E V) [DecidableEq (Direction D.tree)] (ns : List N) (all : ∀ i, i ∈ ns)
    {ds : List (Direction D.tree)} (ok : ds.Pairwise Ready) (nd : ds.Nodup)
    (full : ∀ i, i ∈ ds) (d : Direction D.tree) (e : E) :
    marks D ds d e = true ↔ D.expansion d.src d.dst e := by
  classical
  let target (x : Direction D.tree) := decide (SideOf D x e)
  have fixed (x) : target x = markRule D ds e x (fun y _ => target y) := by
    apply Bool.eq_iff_iff.mpr
    rw [markRule_iff D ds full]
    simp only [target,decide_eq_true_eq]
    exact split_leaf _ _
  have eq := Direction.unique ns all _ (all_messages (markRule D ds e)
    (fun _ => false) ds ok nd full) fixed
  unfold marks
  rw [eq]
  exact decide_eq_true_iff

end ConvexOrthogonal.SPQR
