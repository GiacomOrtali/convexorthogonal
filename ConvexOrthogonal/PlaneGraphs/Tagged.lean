import ConvexOrthogonal.PlaneGraphs.ParallelInsert

/-!
# A distinct edge for every directed arc (§3.4)

The tag on a dart is the arc it represents. A support certificate
with injective edge tags can be extended to cover every arc, including
all the extra parallel arcs in the tree augmentation.
-/
namespace ConvexOrthogonal.Flow.Network
variable {V A D F : Type} [Fintype V] [Fintype D] [Fintype F] {N : Network V A}

namespace RotationMap
variable {R : N.RotationMap D F} (L : R.Tags)

noncomputable def Tags.insert [DecidableEq D] (a : A) (d : D)
    (src : R.tail d = N.src a) (dst : R.tail (R.twin d) = N.dst a)
    (new : ¬∃ x, L.arc x = a) : (Insert.map R d).Tags where
  arc := Sum.elim L.arc (fun _ => a)
  paired := by
    rintro (x|b)
    · exact L.paired x
    · rfl
  distinct := by
    rintro (x|b) (y|c) h
    · rcases L.distinct x y h with e|e
      · exact .inl (congrArg Sum.inl e)
      · exact .inr (congrArg Sum.inl e)
    · exact (new ⟨x,h⟩).elim
    · exact (new ⟨y,h.symm⟩).elim
    · cases b <;> cases c <;> first | exact .inl rfl | exact .inr rfl
  ends := by
    rintro (x|(_|_))
    · exact L.ends x
    · exact .inl ⟨src.symm,dst.symm⟩
    · exact .inr ⟨src.symm,dst.symm⟩

variable (R) {r : V}

def augment (T : N.Spanning r) (M : ℝ) :
    (N.combine (T.artificial M)).RotationMap D F :=
  { R with support := fun x y => (T.support M x y).trans (R.support x y) }

variable {R}

def Tags.augment (T : N.Spanning r) (M : ℝ) : (R.augment T M).Tags where
  arc := Sum.inl ∘ L.arc
  paired x := congrArg Sum.inl (L.paired x)
  distinct x y h := L.distinct x y (Sum.inl.inj h)
  ends x := L.ends x

end RotationMap

def Tagged (N : Network V A) (s : Finset A) :=
  ∃ (D F : Type) (_ : Fintype D) (_ : Fintype F)
    (R : N.RotationMap D F) (L : R.Tags), ∀ a ∈ s, ∃ d, L.arc d = a

theorem Tagged.insert [DecidableEq A] {s : Finset A} (h : N.Tagged s) (a : A) :
    N.Tagged (insert a s) := by
  classical
  obtain ⟨D,F,iD,iF,R,L,cover⟩ := h
  by_cases ha : ∃ d, L.arc d = a
  · refine ⟨D,F,iD,iF,R,L,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact ha
    · exact cover b h
  · obtain ⟨d,hx,hy⟩ := (R.support (N.src a) (N.dst a)).mp ⟨a,.inl ⟨rfl,rfl⟩⟩
    refine ⟨_,_,_,_,_,L.insert a d hx hy ha,?_⟩
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | h
    · exact ⟨.inr false,rfl⟩
    · obtain ⟨i,hi⟩ := cover b h
      exact ⟨.inl i,hi⟩

theorem RotationMap.Tags.cover {R : N.RotationMap D F} (L : R.Tags) (s : Finset A) :
    N.Tagged s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨D,F,_,_,R,L,by simp⟩
  | insert a s _ ih => exact ih.insert a

namespace RotationMap.Tags
variable {R : N.RotationMap D F} (L : R.Tags)

theorem count [Fintype A] (full : Function.Surjective L.arc) :
    Fintype.card D = 2 * Fintype.card A := by
  choose pick ok using full
  let f : Bool × A → D := fun p => if p.1 then R.twin (pick p.2) else pick p.2
  have eq (b a) : L.arc (f (b,a)) = a := by cases b <;> simp [f,L.paired,ok]
  have inj : Function.Injective f := by
    rintro ⟨b,a⟩ ⟨c,e⟩ h
    have ae := congrArg L.arc h
    rw [eq,eq] at ae
    subst e
    cases b <;> cases c
    · rfl
    · exact (R.no_fixed (pick a) h.symm).elim
    · exact (R.no_fixed (pick a) h).elim
    · rfl
  have onto : Function.Surjective f := by
    intro x
    rcases L.distinct _ x (ok (L.arc x)) with h | h
    · exact ⟨(false,L.arc x),h⟩
    · exact ⟨(true,L.arc x),h⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f ⟨inj,onto⟩), Fintype.card_prod,
    Fintype.card_bool]

end RotationMap.Tags
end ConvexOrthogonal.Flow.Network
