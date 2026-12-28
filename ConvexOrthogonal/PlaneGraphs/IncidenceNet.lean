import ConvexOrthogonal.PlaneGraphs.Network
import ConvexOrthogonal.PlaneGraphs.AugmentedOptimum

/-!
# A directed multigraph for de:11

V, C and F are finite indices for vertices, corners and faces of G*.
The map `name` embeds C into the ambient type of dart identifiers, which
may itself be infinite. All hypotheses below concern only indexing and
order. In particular no assignment of angles, bends or flows is required.
-/

namespace ConvexOrthogonal.Layout
open Flow

structure Index {D : Type*} (G : Layout D) (V C F : Type*) where
  name : C → D
  unique : Function.Injective name
  owner : C → V
  face : C → F
  kind : F → PathType
  corners : V → List C
  boundary : F → List C
  next : Equiv.Perm C
  paid : List C
  v_unique : ∀ v, (corners v).Nodup
  f_unique : ∀ q, (boundary q).Nodup
  paid_unique : paid.Nodup
  at_vertex : ∀ c v, c ∈ corners v ↔ owner c = v
  on_face : ∀ c q, c ∈ boundary q ↔ face c = q
  vertex_lists : ∀ l, l ∈ G.vertices ↔ ∃ v, (corners v).map name = l
  face_lists : ∀ l, l ∈ G.faces ↔ ∃ q, (kind q, (boundary q).map name) = l
  paid_list : paid.map name = G.virtual.flatMap (fun p => [p.1, p.2])
  same_face : ∀ c, face (next c) = face c
  order : ∀ q i (hi : i < (boundary q).length),
    next (boundary q)[i] =
      if h : i+1 < (boundary q).length then (boundary q)[i+1] else (boundary q)[0]'(by omega)

namespace Index
variable {D V C F : Type*} {G : Layout D} (I : G.Index V C F)

abbrev Node (V C F : Type*) := V ⊕ C ⊕ F
abbrev Arc (C : Type*) := C ⊕ C ⊕ C ⊕ C
def vertex (v : V) : Node V C F := .inl v
def corner (c : C) : Node V C F := .inr (.inl c)
def collector (q : F) : Node V C F := .inr (.inr q)

def ty (c : C) := I.kind (I.face c)
def degree (c : C) := (I.corners (I.owner c)).length

/-- The memory arc indexed by c carries the bit immediately preceding c.
Hence the one following it is indexed by next c, also for the outer face. -/
def link (s t : C → Node V C F) (price : C → ℝ) : Network (Node V C F) C :=
  ⟨s,t,price⟩

def oriented (s t : C → Node V C F) : Network (Node V C F) C :=
  link (fun c => if I.ty c = .I then s c else t c)
    (fun c => if I.ty c = .I then t c else s c) (fun _ => 0)

variable [DecidableEq C]

noncomputable def net : Network (Node V C F) (Arc C) :=
  (link (vertex ∘ I.owner) corner (fun _ => 0)).combine
    ((link corner (vertex ∘ I.owner) (fun c => if c ∈ I.paid then 1 else 0)).combine
      ((I.oriented (corner ∘ I.next.symm) corner).combine
        (I.oriented corner (collector ∘ I.face))))

def cap : Arc C → ℤ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun c => if I.degree c = 2 then 1 else 0) (fun _ => 1))

def supply : Node V C F → ℤ :=
  Sum.elim (fun v => 2 * ((I.corners v).length : ℤ) - 4)
    (Sum.elim (fun _ => 0) (fun q => -(I.kind q).signed 4))

def assign (a : C → Angular) (p z : C → ℤ) : Arc C → ℤ :=
  Sum.elim (fun c => (a c).forward)
    (Sum.elim (fun c => (a c).reverse) (Sum.elim p z))

variable [Fintype C]

theorem value (a : D → Angular) (p z : C → ℤ) :
    I.net.value (lift (assign (a ∘ I.name) p z)) = (G.cost a : ℝ) := by
  have eq : lift (assign (a ∘ I.name) p z) = Sum.elim (lift (fun c => (a (I.name c)).forward))
      (Sum.elim (lift (fun c => (a (I.name c)).reverse)) (Sum.elim (lift p) (lift z))) := by
    funext x
    rcases x with c | c | c | c <;> rfl
  rw [eq, net, Network.value_combine, Network.value_combine, Network.value_combine]
  simp [Network.value, link, oriented, lift, ite_mul]
  have paid : (Finset.univ.filter (fun c => c ∈ I.paid)) = I.paid.toFinset := by ext; simp
  rw [← Finset.sum_filter, paid, List.sum_toFinset _ I.paid_unique]
  have e : (I.paid.map (fun c => (a (I.name c)).reverse)).sum = G.cost a := by
    change (I.paid.map ((Angular.reverse ∘ a) ∘ I.name)).sum = _
    rw [← List.map_map, I.paid_list, Layout.cost]
    induction G.virtual with
    | nil => rfl
    | cons x l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
        List.sum_cons, Function.comp_apply, Angular.cost] at ih ⊢
      simp [ih]
  rw [← e]
  simp [Function.comp_def]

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
    ((∑ c, if vertex (I.owner c) = x then (a c).forward else 0) -
     (∑ c, if corner c = x then (a c).forward else 0)) +
    (((∑ c, if corner c = x then (a c).reverse else 0) -
      (∑ c, if vertex (I.owner c) = x then (a c).reverse else 0)) +
     (((∑ c, if corner (I.next.symm c) = x then (I.ty c).signed (p c) else 0) -
       (∑ c, if corner c = x then (I.ty c).signed (p c) else 0)) +
      ((∑ c, if corner c = x then (I.ty c).signed (z c) else 0) -
       (∑ c, if collector (I.face c) = x then (I.ty c).signed (z c) else 0)))) := by
  rw [net, assign, Network.div_combine, Network.div_combine, Network.div_combine,
    orient_div, orient_div]
  simp only [Network.div, Finset.sum_sub_distrib, link, Function.comp_apply]
  rfl

theorem div_vertex (a : C → Angular) (p z : C → ℤ) (v : V) :
    I.net.div (assign a p z) (vertex v) = ((I.corners v).map (Angular.net ∘ a)).sum := by
  rw [I.divergence]
  simp [vertex, corner, collector]
  have own : Finset.univ.filter (fun c => I.owner c = v) = (I.corners v).toFinset := by
    ext c
    simp [I.at_vertex]
  rw [← Finset.sum_filter, ← Finset.sum_filter, own, ← sub_eq_add_neg, ← Finset.sum_sub_distrib,
    List.sum_toFinset _ (I.v_unique v)]
  rfl

theorem div_corner (a : C → Angular) (p z : C → ℤ) (c : C) :
    I.net.div (assign a p z) (corner c) =
      -(a c).net + (I.ty c).signed (p (I.next c) + z c - p c) := by
  rw [I.divergence]
  simp [vertex, corner, collector, Equiv.symm_apply_eq, ty, I.same_face, Angular.net]
  cases I.kind (I.face c) <;> simp [PathType.signed] <;> omega

theorem div_collector (a : C → Angular) (p z : C → ℤ) (q : F) :
    I.net.div (assign a p z) (collector q) = -(I.kind q).signed ((I.boundary q).map z).sum := by
  rw [I.divergence]
  simp [vertex, corner, collector]
  have own : Finset.univ.filter (fun c => I.face c = q) = (I.boundary q).toFinset := by
    ext c
    simp [I.on_face]
  rw [← Finset.sum_filter]
  have eq : (∑ c ∈ Finset.univ.filter (fun c => I.face c = q), (I.ty c).signed (z c)) =
      ∑ c ∈ Finset.univ.filter (fun c => I.face c = q), (I.kind q).signed (z c) := by
    apply Finset.sum_congr rfl
    intro c h
    rw [ty, (Finset.mem_filter.mp h).2]
  rw [eq, own, ← List.sum_toFinset _ (I.f_unique q)]
  cases I.kind q <;> simp [PathType.signed]

end Index
end ConvexOrthogonal.Layout
