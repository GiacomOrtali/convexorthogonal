import ConvexOrthogonal.Conclusions.Contraction

/-!
# The actual contracted incidence network (§6)

Delete the outer corner indices. Each is identified with its own
collector. Delete exactly the outer radial and memory arcs. No
angular arc, internal corner or internal arc is deleted.
-/
namespace ConvexOrthogonal.Layout.Index
open Flow
variable {D V C F : Type} {G : Layout D} (I : G.Index V C F)

abbrev InnerCorner := {c // I.ty c = .I}
abbrev InnerNode := Node V I.InnerCorner F

def keep : Arc C → Prop
  | .inl _ | .inr (.inl _) => True
  | .inr (.inr (.inl c)) | .inr (.inr (.inr c)) => I.ty c = .I

instance : DecidablePred I.keep := by
  rintro (c | c | c | c) <;> unfold keep <;> infer_instance

abbrev InnerArc := {e // I.keep e}

def identify : Node V C F → I.InnerNode
  | .inl v => vertex v
  | .inr (.inl c) => if h : I.ty c = .I then corner ⟨c,h⟩ else collector (I.face c)
  | .inr (.inr q) => collector q

theorem identify_onto : Function.Surjective I.identify := by
  rintro (v | c | q)
  · exact ⟨vertex v,rfl⟩
  · exact ⟨corner c.val,by simp [identify,corner,c.property]⟩
  · exact ⟨collector q,rfl⟩

def innerSupply : I.InnerNode → ℤ :=
  Sum.elim (fun v => I.supply (vertex v))
    (Sum.elim (fun _ => 0) (fun q => I.supply (collector q)))

def innerCap : I.InnerArc → ℤ := I.cap ∘ Subtype.val

variable [DecidableEq C]

noncomputable def innerNet := I.net.collapse I.identify I.keep

theorem deleted_loops : I.net.DeletesLoops I.identify I.keep := by
  rintro (c | c | c | c) hc
  · exact (hc trivial).elim
  · exact (hc trivial).elim
  · change ¬ I.ty c = .I at hc
    have hf : I.face (I.next.symm c) = I.face c := by
      simpa using (I.same_face (I.next.symm c)).symm
    have ht : I.ty (I.next.symm c) = I.ty c := congrArg I.kind hf
    simp [net,Network.combine,oriented,link,hc,identify,corner,hf,ht]
  · change ¬ I.ty c = .I at hc
    simp [net,Network.combine,oriented,link,hc,identify,corner,collector]

theorem deleted_free : ∀ a, ¬I.keep a → I.net.cost a = 0 := by
  rintro (c | c | c | c) hc
  · exact (hc trivial).elim
  · exact (hc trivial).elim
  · rfl
  · rfl

theorem inner_connected (conn : ∀ x y, I.net.Joined x y) (x y) :
    I.innerNet.Joined x y :=
  I.net.collapse_joined I.identify I.keep I.deleted_loops I.identify_onto conn x y

variable [Fintype C]

theorem inner_value (f : Arc C → ℤ) :
    I.innerNet.value (lift (f ∘ Subtype.val)) = I.net.value (lift f) :=
  I.net.collapse_value I.identify I.keep I.deleted_free f

variable [DecidableEq V] [DecidableEq F] [Fintype V] [Fintype F]

theorem aggregate_vertex (d : Node V C F → ℤ) (v : V) :
    Network.aggregate I.identify d (vertex v) = d (vertex v) := by
  have eq (x) : I.identify x = vertex v ↔ x = vertex v := by
    rcases x with w | c | q
    · simp [identify,vertex]
    · simp only [identify]
      split <;> simp [corner,collector,vertex]
    · simp [identify,vertex,collector]
  simp [Network.aggregate,eq]

theorem aggregate_corner (d : Node V C F → ℤ) (c : I.InnerCorner) :
    Network.aggregate I.identify d (corner c) = d (corner c.val) := by
  have eq (x) : I.identify x = corner c ↔ x = corner c.val := by
    rcases x with w | j | q
    · simp [identify,corner,vertex]
    · simp only [identify]
      split
      · simp [corner,Subtype.ext_iff]
      next h =>
        have ne : j ≠ c.val := by rintro rfl; exact h c.property
        simp [collector,corner,ne]
    · simp [identify,corner,collector]
  simp [Network.aggregate,eq]

theorem aggregate_collector (d : Node V C F → ℤ) (q : F) :
    Network.aggregate I.identify d (collector q) = d (collector q) +
      (if I.kind q = .O then ((I.boundary q).map (fun c => d (corner c))).sum else 0) := by
  have eq (c) : I.identify (.inr (.inl c)) = collector q ↔
      I.kind q = .O ∧ I.face c = q := by
    by_cases h : I.face c = q
    · cases k : I.kind q <;> simp [identify,ty,h,k,collector,corner]
    · simp only [identify]
      split <;> simp [h,corner,collector]
  have ev (v) : I.identify (.inl v) ≠ collector q := Sum.inl_ne_inr
  have ef (y) : I.identify (.inr (.inr y)) = collector q ↔ y = q := by
    simp [identify,collector]
  rw [Network.aggregate,Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [eq,ev,ef,ite_false,Finset.sum_const_zero,zero_add,Finset.sum_ite_eq',
    Finset.mem_univ,ite_true]
  cases h : I.kind q with
  | I => simp [collector]
  | O =>
    have own : Finset.univ.filter (fun c => I.face c = q) = (I.boundary q).toFinset := by
      ext c
      simp [I.on_face]
    simp only [true_and, ite_true]
    rw [← Finset.sum_filter,own,List.sum_toFinset _ (I.f_unique q),add_comm]
    rfl

theorem aggregate_supply : Network.aggregate I.identify I.supply = I.innerSupply := by
  funext x
  rcases x with v | c | q
  · exact I.aggregate_vertex _ v
  · exact I.aggregate_corner _ c
  · change Network.aggregate _ _ (collector q) = I.supply (collector q)
    rw [I.aggregate_collector]
    simp [supply,corner]

theorem inner_balanced (bal : ∑ x, I.supply x = 0) : ∑ x, I.innerSupply x = 0 := by
  rw [← I.aggregate_supply,Network.aggregate_sum,bal]

end ConvexOrthogonal.Layout.Index
