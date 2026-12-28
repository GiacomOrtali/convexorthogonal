import ConvexOrthogonal.GeneralBiconnected.RigidChains
import ConvexOrthogonal.PlaneGraphs.Size

/-! §5.3. Deciding which side of a cut is a chain uses no child
rotation. A chain has singleton ends and contains no internal vertex
of degree three or more. Conversely, these degree tests and Euler's
identity force zero internal faces, hence the chain representation. -/
namespace ConvexOrthogonal.SPQR
open PartialShape Lens
variable {N E V : Type} {D : Data N E V} {d : Direction D.tree}
  {u v : PoleSpec (Dart E)} {P : Region E} {B : Frame E → Prop}
  {H G : Plane E} {l r : Side E}

/-- Test the original vertex lists. The Boolean edge marks indicate
which Q nodes lie on the selected side of this tree cut. -/
def branchFlag [DecidableEq E] (H : Plane E) (u v : PoleSpec (Dart E))
    (mark : E → Bool) : Bool :=
  decide (2 ≤ u.inside.length ∨ 2 ≤ v.inside.length ∨
    ∃ xs ∈ H.vertices, 3 ≤ xs.length ∧ ∃ x ∈ xs, mark x.1 = true ∧
      x ∉ u.inside ∧ x ∉ v.inside)

namespace Surface

private theorem degrees {X : Type} (ls : List (List X)) (small : ∀ l ∈ ls, l.length ≤ 2) :
    ls.flatten.length ≤ 2 * ls.length ∧
    ((∃ l ∈ ls, l.length < 2) → ls.flatten.length < 2 * ls.length) := by
  induction ls with
  | nil => simp
  | cons x ls ih =>
    obtain ⟨le,lt⟩ := ih (fun l h => small l (List.mem_cons_of_mem _ h))
    have cap := small x List.mem_cons_self
    rw [List.flatten_cons,List.length_append,List.length_cons]
    refine ⟨by omega,?_⟩
    rintro ⟨k,m,hk⟩
    rcases List.mem_cons.mp m with rfl | m
    · omega
    have := lt ⟨k,m,hk⟩
    omega

private theorem at_pole {x : Dart E} (h : AtPole G x u) :
    ∃ t ∈ G.vertices, x ∈ t ∧ t.Perm u.inside := by
  obtain ⟨_,⟨he,a,b,m,rfl⟩,p⟩ := h
  exact ⟨_,m,List.perm_append_comm.mem_iff.mp (List.mem_of_mem_head? he),
    List.perm_append_comm.trans p⟩

private theorem terminal {x : Dart E} {xs : List (Dart E)}
    (hp : G.Partitions) (h : AtPole G x u) (m : xs ∈ G.vertices) (y : Dart E) (hy : y ∈ xs) :
    x ∈ xs ↔ y ∈ u.inside := by
  obtain ⟨z,hz,hx,perm⟩ := at_pole h
  exact ⟨fun a => perm.mem_iff.mp ((Boundary.unique hp m hz a hx) ▸ hy),
    fun b => (Boundary.unique hp hz m (perm.mem_iff.mpr b) hy) ▸ hx⟩

theorem flag_iff [DecidableEq E] (s : Surface H D d u v P B) (inp : H.Input)
    (g : P G l r) {mark : E → Bool} (edges : ∀ e, mark e = true ↔ D.expansion d.src d.dst e) :
    branchFlag H u v mark = true ↔ NonChain G := by
  have hp := s.parts _ _ _ g
  obtain ⟨hu,hv⟩ := s.marked _ _ _ g
  obtain ⟨_,own,track⟩ := s.side.edges
  have dart (x : Dart E) : x ∈ G.vertices.flatten ↔ mark x.1 = true :=
    hp.vertices.mem_iff.trans ((Plane.mem_darts x _).trans
      (((track _ _ _ g).1.mem_iff.trans (own.2 _)).trans (edges _).symm))
  rw [branchFlag,decide_eq_true_eq]
  constructor
  · intro test
    apply Classical.byContradiction
    intro chain
    obtain ⟨c,⟨a,b⟩,_⟩ := s.chain inp g chain
    rcases test with k | k | ⟨xs,m,h,y,hy,hit,nu,nv⟩
    · simp [a] at k
    · simp [b] at k
    obtain ⟨ys,my,mz⟩ := List.mem_flatten.mp ((dart y).mpr hit)
    obtain ⟨ws,mw,p⟩ := s.interior _ _ _ g ys my
      (fun z => nv ((terminal hp hv my y mz).mp z))
      (fun z => nu ((terminal hp hu my y mz).mp z))
    have eq := Boundary.unique inp.part m mw hy (p.mem_iff.mp mz)
    exact chain (.inr ⟨ys,my,by rw [p.length_eq,← eq]; exact h⟩)
  intro nc
  apply Classical.byContradiction
  intro no
  have outside {x : Dart E} {w : PoleSpec (Dart E)} (a : AtPole G x w)
      (n : w.inside.length < 2) (ys) (m : ys ∈ G.vertices) (h : 3 ≤ ys.length) :
      x ∉ ys := by
    intro hx
    obtain ⟨t,mt,ht,perm⟩ := at_pole a
    rw [Boundary.unique hp m mt hx ht,perm.length_eq] at h
    omega
  have nu := Nat.lt_of_not_ge (fun z => no (.inl z))
  have nv := Nat.lt_of_not_ge (fun z => no (.inr (.inl z)))
  have small (ys) (m : ys ∈ G.vertices) : ys.length ≤ 2 := by
    by_contra! h
    have left := outside hv nv ys m h
    have right := outside hu nu ys m h
    obtain ⟨xs,mx,p⟩ := s.interior _ _ _ g ys m left right
    obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ (s.nonempty inp g _ m)
    exact no (.inr (.inr ⟨xs,mx,by rw [← p.length_eq]; exact h,y,p.mem_iff.mp hy,
      (dart y).mp (List.mem_flatten.mpr ⟨_,m,hy⟩),
      fun z => right ((terminal hp hu m y hy).mpr z),
      fun z => left ((terminal hp hv m y hy).mpr z)⟩))
  obtain ⟨t,mt,_,perm⟩ := at_pole hu
  have lt := (degrees G.vertices small).2 ⟨t,mt,by rw [perm.length_eq]; exact nu⟩
  rw [hp.vertices.length_eq,Plane.darts_length] at lt
  have euler := s.euler _ _ _ g
  rcases nc with faces | ⟨ys,m,k⟩
  · exact faces (List.length_eq_zero_iff.mp (by omega))
  have := small ys m
  omega

end Surface
end ConvexOrthogonal.SPQR
