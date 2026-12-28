import ConvexOrthogonal.GeneralBiconnected.OracleMemory

/-! §5.3, sec:oracle-network. Four arc families with integral capacities.
There is one dummy angular vertex for constant slots. Its arcs have
capacity zero. The offsets are added once outside the linear objective. -/
namespace ConvexOrthogonal.Common.Choice.Index
open Flow
variable {D V C F : Type} {G : Choice D} (I : G.Index V C F)

abbrev Node (V C F : Type) := Option V ⊕ C ⊕ F
abbrev Arc (C : Type) := C ⊕ C ⊕ C ⊕ C
def vertexNode (v : Option V) : Node V C F := .inl v
def corner (c : C) : Node V C F := .inr (.inl c)
def collector (q : F) : Node V C F := .inr (.inr q)
def ty (c : C) := (I.rule (I.face c)).ty
def degree (c : C) : Nat := ((I.owner c).map (fun v => (I.vertex v).length)).getD 0

def link (s t : C → Node V C F) (price : C → ℝ) : Network (Node V C F) C :=
  ⟨s,t,price⟩

def oriented (s t : C → Node V C F) : Network (Node V C F) C :=
  link (fun c => if I.ty c = .I then s c else t c)
    (fun c => if I.ty c = .I then t c else s c) (fun _ => 0)

def Free (c : C) : Prop :=
  source G.p (I.slot c) = .free ∧ ¬ (I.rule (I.face c)).mask

instance (c : C) : Decidable (I.Free c) := by unfold Free; infer_instance

variable [DecidableEq C]

noncomputable def net : Network (Node V C F) (Arc C) :=
  (link (vertexNode ∘ I.owner) corner (fun _ => 0)).combine
    ((link corner (vertexNode ∘ I.owner) (fun c => if c ∈ I.paid then 1 else 0)).combine
      ((I.oriented (corner ∘ I.next.symm) corner).combine
        (I.oriented corner (collector ∘ I.face))))

def cap : Arc C → ℤ :=
  Sum.elim (fun c => if I.Free c then 1 else 0)
    (Sum.elim (fun c => if I.Free c ∧ I.degree c = 2 then 1 else 0)
      (Sum.elim (fun c => if I.broken (I.face c) c then 0 else 1) (fun _ => 2)))

def supply : Node V C F → ℤ :=
  Sum.elim (fun v => (v.map (fun x => Prescriptions.supply (I.vertex x) G.p)).getD 0)
    (Sum.elim (fun c => base G.p (I.slot c) + (I.ty c).signed
      (I.firstBit (I.face c) c - I.lastBit (I.face c) c))
      (fun q => -(I.rule q).ty.signed (I.rule q).total))

def assign (a : C → Angular) (p z : C → ℤ) : Arc C → ℤ :=
  Sum.elim (fun c => (a c).forward)
    (Sum.elim (fun c => (a c).reverse) (Sum.elim p z))

variable [Fintype C]

theorem value (a : D → Angular) (p z : C → ℤ) :
    I.net.value (lift (assign (angle a ∘ I.slot) p z)) = ((G.cost a - G.offset) : ℝ) := by
  have eq : lift (assign (angle a ∘ I.slot) p z) = Sum.elim (lift (fun c => (angle a (I.slot c)).forward))
      (Sum.elim (lift (fun c => (angle a (I.slot c)).reverse)) (Sum.elim (lift p) (lift z))) := by
    funext x
    rcases x with c | c | c | c <;> rfl
  rw [eq, net, Network.value_combine, Network.value_combine, Network.value_combine]
  simp [Network.value, link, oriented, lift, ite_mul]
  have paid : (Finset.univ.filter (fun c => c ∈ I.paid)) = I.paid.toFinset := by ext; simp
  rw [← Finset.sum_filter, paid, List.sum_toFinset _ I.paid_unique]
  have e : (I.paid.map (fun c => (angle a (I.slot c)).reverse)).sum = (G.cost a - G.offset) := by
    change (I.paid.map ((Angular.reverse ∘ angle a) ∘ I.slot)).sum = _
    rw [← List.map_map, I.paid_list, List.map_map, cost, add_sub_cancel_left]
    induction G.paid with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, Function.comp_apply, Angular.cost] at ih ⊢
      simp [ih]
      rfl
  simpa [Function.comp_def] using congrArg (fun x : ℤ => (x : ℝ)) e


variable [DecidableEq V] [DecidableEq F]

private theorem orient_div (s t : C → Node V C F) (g : C → ℤ) (x : Node V C F) :
    (I.oriented s t).div g x =
      (∑ c, if s c = x then (I.ty c).signed (g c) else 0) -
      (∑ c, if t c = x then (I.ty c).signed (g c) else 0) := by
  unfold Network.div
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro c _
  cases h : I.ty c <;> simp [oriented, link, h, PathType.signed]
  split <;> split <;> omega

private theorem divergence (a : C → Angular) (p z : C → ℤ) (x : Node V C F) :
    I.net.div (assign a p z) x =
    ((∑ c, if vertexNode (I.owner c) = x then (a c).forward else 0) -
     (∑ c, if corner c = x then (a c).forward else 0)) +
    (((∑ c, if corner c = x then (a c).reverse else 0) -
      (∑ c, if vertexNode (I.owner c) = x then (a c).reverse else 0)) +
     (((∑ c, if corner (I.next.symm c) = x then (I.ty c).signed (p c) else 0) -
       (∑ c, if corner c = x then (I.ty c).signed (p c) else 0)) +
      ((∑ c, if corner c = x then (I.ty c).signed (z c) else 0) -
       (∑ c, if collector (I.face c) = x then (I.ty c).signed (z c) else 0)))) := by
  rw [net, assign, Network.div_combine, Network.div_combine, Network.div_combine,
    orient_div, orient_div]
  simp only [Network.div, Finset.sum_sub_distrib, link, Function.comp_apply]
  rfl

theorem div_vertex (a : C → Angular) (p z : C → ℤ) (v : V) :
    I.net.div (assign a p z) (vertexNode (some v)) = ((I.corners v).map (Angular.net ∘ a)).sum := by
  rw [I.divergence]
  simp [vertexNode, corner, collector]
  have own : Finset.univ.filter (fun c => I.owner c = some v) = (I.corners v).toFinset := by
    ext c
    simp [I.at_vertex]
  rw [← Finset.sum_filter, ← Finset.sum_filter, own, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    List.sum_toFinset _ (I.v_unique v)]
  rfl

theorem div_corner (a : C → Angular) (p z : C → ℤ) (c : C) :
    I.net.div (assign a p z) (corner c) =
      -(a c).net + (I.ty c).signed (p (I.next c) + z c - p c) := by
  rw [I.divergence]
  simp [vertexNode, corner, collector, Equiv.symm_apply_eq, ty, I.same_face, Angular.net]
  cases (I.rule (I.face c)).ty <;> simp [PathType.signed] <;> omega

theorem div_collector (a : C → Angular) (p z : C → ℤ) (q : F) :
    I.net.div (assign a p z) (collector q) = -(I.rule q).ty.signed ((I.boundary q).map z).sum := by
  rw [I.divergence]
  simp [vertexNode, corner, collector]
  have own : Finset.univ.filter (fun c => I.face c = q) = (I.boundary q).toFinset := by
    ext c
    simp [I.on_face]
  rw [← Finset.sum_filter]
  have eq : (∑ c ∈ Finset.univ.filter (fun c => I.face c = q), (I.ty c).signed (z c)) =
      ∑ c ∈ Finset.univ.filter (fun c => I.face c = q), (I.rule q).ty.signed (z c) := by
    apply Finset.sum_congr rfl
    intro c h
    rw [ty, (Finset.mem_filter.mp h).2]
  rw [eq, own, ← List.sum_toFinset _ (I.f_unique q)]
  cases (I.rule q).ty <;> simp [PathType.signed]


theorem div_dummy (a : C → Angular) (p z : C → ℤ)
    (fixed : ∀ c, I.owner c = none → a c = ⟨0,0⟩) :
    I.net.div (assign a p z) (vertexNode none) = 0 := by
  rw [I.divergence]
  have zero (c) : (if I.owner c = none then (a c).forward else 0) = 0 ∧
      (if I.owner c = none then (a c).reverse else 0) = 0 := by
    by_cases h : I.owner c = none
    · simp [h,fixed c h]
    · simp [h]
  simp [vertexNode,corner,collector,fun c => (zero c).1,fun c => (zero c).2]

end ConvexOrthogonal.Common.Choice.Index
