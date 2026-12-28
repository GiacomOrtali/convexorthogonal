import ConvexOrthogonal.PlaneGraphs.Invocation
import ConvexOrthogonal.Conclusions.InnerSolver

/-! §§3.4 and 6. Read the returned integral angular arcs, two entries
per subdivision dart. Charge one corner name, two solver cells and
one indexed store. The table outside the input is initialized to zero. -/
namespace ConvexOrthogonal.Layout.Index
open Flow
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)
variable [DecidableEq D]

def loadAngles (a : C → Angular) : List C → ℕ × (D → Angular)
  | [] => (0, fun _ => ⟨0,0⟩)
  | c :: cs =>
    let p := loadAngles a cs
    (p.1 + 4, Function.update p.2 (I.name c) (a c))

theorem load_count (a : C → Angular) (cs : List C) :
    (I.loadAngles a cs).1 = 4*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp only [loadAngles,List.length_cons,ih,Nat.mul_succ]

theorem load_get (a : C → Angular) (cs : List C) (c : C) (h : c ∈ cs) :
    (I.loadAngles a cs).2 (I.name c) = a c := by
  induction cs with
  | nil => simp at h
  | cons d cs ih =>
    by_cases e : c = d
    · subst d
      simp only [loadAngles,Function.update_self]
    · simp only [loadAngles, Function.update_of_ne (show I.name c ≠ I.name d from fun q => e (I.unique q))]
      exact ih ((List.mem_cons.mp h).resolve_left e)

theorem load_all (a : C → Angular) {cs : List C} (h : ∀ c, c ∈ cs) :
    (I.loadAngles a cs).2 ∘ I.name = a :=
  funext fun c => I.load_get a cs c (h c)

def angles (g : Arc C → ℤ) (c : C) : Angular :=
  ⟨g (.inl c), g (.inr (.inl c))⟩

def innerAngles (g : I.InnerArc → ℤ) (c : C) : Angular :=
  ⟨g ⟨.inl c,trivial⟩, g ⟨.inr (.inl c),trivial⟩⟩

variable [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]
variable {cs : List C}

theorem load_optimal (full : ∀ c, c ∈ cs)
    {g : Arc C → ℤ} (h : I.net.Optimal I.cap I.supply g) :
    let a := (I.loadAngles (angles g) cs).2
    G.Feasible a ∧ I.net.value (lift g) = (G.cost a : ℝ) ∧
      ∀ a', G.Feasible a' → G.cost a ≤ G.cost a' := by
  let a := (I.loadAngles (angles g) cs).2
  let p := fun c => g (.inr (.inr (.inl c)))
  let z := fun c => g (.inr (.inr (.inr c)))
  have eq : g = assign (a ∘ I.name) p z := by
    rw [show a ∘ I.name = angles g from I.load_all _ full]
    funext j
    rcases j with c | c | c | c <;> rfl
  have ha := (I.feasible_iff a).mpr ⟨p,z,eq ▸ h.1⟩
  have cost : I.net.value (lift g) = (G.cost a : ℝ) := by
    rw [eq,I.value]
  refine ⟨ha,cost,?_⟩
  intro b hb
  obtain ⟨p',z',hg'⟩ := (I.feasible_iff b).mp hb
  have le := h.2 _ hg'.real
  rw [cost,I.value] at le
  exact_mod_cast le

variable [Fintype V] [Fintype F]

theorem load_inner_optimal (full : ∀ c, c ∈ cs)
    {g} (h : I.innerNet.Optimal I.innerCap I.innerSupply g) :
    let a := (I.loadAngles (I.innerAngles g) cs).2
    G.Feasible a false ∧ I.innerNet.value (lift g) = (G.cost a : ℝ) ∧
      ∀ a', G.Feasible a' false → G.cost a ≤ G.cost a' := by
  let a := (I.loadAngles (I.innerAngles g) cs).2
  obtain ⟨f,p,z,pad,eq⟩ := I.inner_project g
  have named : a ∘ I.name = f ∘ I.name := by
    rw [show a ∘ I.name = I.innerAngles g from I.load_all _ full,eq]
    rfl
  rw [← named] at eq
  have ha := (I.inner_feasible_iff a).mpr ⟨p,z,pad,eq ▸ h.1⟩
  have cost : I.innerNet.value (lift g) = (G.cost a : ℝ) := by
    rw [eq,innerAssign,I.inner_value,I.value]
  refine ⟨ha,cost,?_⟩
  intro b hb
  obtain ⟨w,hw,val⟩ := (I.inner_attainable_iff _).mpr ⟨b,hb,rfl⟩
  have le := h.2 _ hw.real
  rw [cost,val] at le
  exact_mod_cast le

end ConvexOrthogonal.Layout.Index
