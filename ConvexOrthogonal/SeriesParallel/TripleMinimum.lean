import ConvexOrthogonal.SeriesParallel.TripleOrders
import ConvexOrthogonal.SeriesParallel.ParallelMinimum

/-! §4.3, co:parallel. All embeddings in each of three independent
families are allowed. The six scans read the same three child tables.
Their common minimum is compared to the set of parent representations,
which is specified without referring to child tables or costs. -/

namespace ConvexOrthogonal.Triple
open Table Plane.Removal
section
variable {D : Type} [DecidableEq D] {ux vx uy vy uz vz u v : PoleSpec D}

def sixOrders (A : State ux vx → Cost) (B : State uy vy → Cost) (C : State uz vz → Cost)
    (s : State u v) :=
  best [compute A B C s,compute A C B s,compute B A C s,compute B C A s,
    compute C A B s,compute C B A s] id

theorem sixOrders_below (A : State ux vx → Cost) (B : State uy vy → Cost)
    (C : State uz vz → Cost) (s : State u v) (n : Nat) :
    Below (sixOrders A B C s) n ↔
      Below (compute A B C s) n ∨ Below (compute A C B s) n ∨ Below (compute B A C s) n ∨
      Below (compute B C A s) n ∨ Below (compute C A B s) n ∨ Below (compute C B A s) n := by
  rw [sixOrders,best_iff]
  simp [or_and_right,exists_or]

/-- Number of triple tests over the entire parent table, excluding the
construction of the lists and evaluation of individual records. Each
test checks at most two new faces. -/
theorem tests_bound (ux vx uy vy uz vz u v : PoleSpec D) :
    6 * ((Enumeration.all u v).length * (Enumeration.all ux vx).length *
         (Enumeration.all uy vy).length * (Enumeration.all uz vz).length) ≤
      6 * StateCode.bound ^ 4 := by
  have eq : StateCode.bound ^ 4 =
      StateCode.bound * StateCode.bound * StateCode.bound * StateCode.bound := by
    rw [Nat.pow_succ,Nat.pow_succ,Nat.pow_two]
  rw [eq]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (Enumeration.length_bound _ _) (Enumeration.length_bound _ _))
    (Enumeration.length_bound _ _)) (Enumeration.length_bound _ _))
end

variable {E : Type} [DecidableEq E] {ux vx uy vy uz vz u v : PoleSpec (Dart E)}

noncomputable def orderedCost (P Q R : Plane E → Prop)
    (ux vx uy vy uz vz : PoleSpec (Dart E)) (s : State u v) :=
  minimum fun n => ∃ G H I, P G ∧ Q H ∧ R I ∧ ParentAt G H I ux vx uy vy uz vz s n

def Attainable (P Q R : Plane E → Prop) (ux vx uy vy uz vz : PoleSpec (Dart E))
    (s : State u v) (n : Nat) : Prop :=
  ∃ G H I, P G ∧ Q H ∧ R I ∧ ParentAny ⟨G,ux,vx⟩ ⟨H,uy,vy⟩ ⟨I,uz,vz⟩ s n

noncomputable def parentCost (P Q R : Plane E → Prop)
    (ux vx uy vy uz vz : PoleSpec (Dart E)) (s : State u v) :=
  minimum (Attainable P Q R ux vx uy vy uz vz s)

variable {P Q R : Plane E → Prop}
    (disj : ∀ G H I, P G → Q H → R I → (G.edges ++ H.edges ++ I.edges).Nodup)
    (rg : ∀ G, P G → G.FollowsRotation) (rh : ∀ H, Q H → H.FollowsRotation)
    (ri : ∀ I, R I → I.FollowsRotation)

include disj rg rh ri

theorem ordered_minimum (s : State u v) :
    compute (ux := ux) (vx := vx) (uy := uy) (vy := vy) (uz := uz) (vz := vz)
      (Item.table (Parallel.child P ux)) (Item.table (Parallel.child Q uy))
      (Item.table (Parallel.child R uz)) s = orderedCost P Q R ux vx uy vy uz vz s := by
  rw [compute_exact,exactCost,orderedCost]
  apply congrArg minimum
  funext n
  apply propext
  constructor
  · rintro ⟨⟨⟨⟨G,p⟩,⟨H,q⟩⟩,⟨I,r⟩⟩,⟨⟨x,y⟩,z,⟨⟨⟨pg,dx⟩,hx⟩,⟨⟨qh,dy⟩,hy⟩⟩,
      ⟨⟨ri',dz⟩,hz⟩,ok⟩,eq⟩
    exact ⟨G,H,I,pg,qh,ri',(le_26_ordered s n ux vx uy vy uz vz (disj G H I pg qh ri')
      (rg G pg) (rh H qh) (ri I ri')).mpr ⟨p,q,r,x,y,z,hx,hy,hz,ok,dx,dy,dz,eq⟩⟩
  · rintro ⟨G,H,I,pg,qh,ri',h⟩
    obtain ⟨p,q,r,x,y,z,hx,hy,hz,ok,dx,dy,dz,eq⟩ :=
      (le_26_ordered s n ux vx uy vy uz vz (disj G H I pg qh ri')
        (rg G pg) (rh H qh) (ri I ri')).mp h
    exact ⟨((⟨G,p⟩,⟨H,q⟩),⟨I,r⟩),⟨(x,y),z,⟨⟨⟨pg,dx⟩,hx⟩,⟨⟨qh,dy⟩,hy⟩⟩,
      ⟨⟨ri',dz⟩,hz⟩,ok⟩,eq⟩

omit [DecidableEq E] disj rg rh ri in
private theorem permutations (G H I : Plane E) (ux vx uy vy uz vz : PoleSpec (Dart E))
    (s : State u v) (n : Nat) :
    ParentAny ⟨G,ux,vx⟩ ⟨H,uy,vy⟩ ⟨I,uz,vz⟩ s n ↔
      ParentAt G H I ux vx uy vy uz vz s n ∨ ParentAt G I H ux vx uz vz uy vy s n ∨
      ParentAt H G I uy vy ux vx uz vz s n ∨ ParentAt H I G uy vy uz vz ux vx s n ∨
      ParentAt I G H uz vz ux vx uy vy s n ∨ ParentAt I H G uz vz uy vy ux vx s n := by
  unfold ParentAny
  constructor
  · rintro ⟨X,Y,Z,h,hp⟩
    simp [orders] at h
    rcases h with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ |
      ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (.inl hp))))
    · exact .inr (.inr (.inr (.inr (.inr hp))))
  · rintro (h|h|h|h|h|h)
    · exact ⟨⟨G,ux,vx⟩,⟨H,uy,vy⟩,⟨I,uz,vz⟩,by simp [orders],h⟩
    · exact ⟨⟨G,ux,vx⟩,⟨I,uz,vz⟩,⟨H,uy,vy⟩,by simp [orders],h⟩
    · exact ⟨⟨H,uy,vy⟩,⟨G,ux,vx⟩,⟨I,uz,vz⟩,by simp [orders],h⟩
    · exact ⟨⟨H,uy,vy⟩,⟨I,uz,vz⟩,⟨G,ux,vx⟩,by simp [orders],h⟩
    · exact ⟨⟨I,uz,vz⟩,⟨G,ux,vx⟩,⟨H,uy,vy⟩,by simp [orders],h⟩
    · exact ⟨⟨I,uz,vz⟩,⟨H,uy,vy⟩,⟨G,ux,vx⟩,by simp [orders],h⟩

/-- co:parallel, P3 case. The other five permutations of each child
triple require no additional assumptions on the families. -/
theorem triple_minimum (s : State u v) :
    sixOrders (ux := ux) (vx := vx) (uy := uy) (vy := vy) (uz := uz) (vz := vz)
      (Item.table (Parallel.child P ux)) (Item.table (Parallel.child Q uy))
      (Item.table (Parallel.child R uz)) s = parentCost P Q R ux vx uy vy uz vz s := by
  apply Table.ext
  intro b
  have d₂ (G I H) (pg : P G) (ri' : R I) (qh : Q H) : (G.edges ++ I.edges ++ H.edges).Nodup := by
    rw [List.append_assoc]
    exact (List.perm_append_comm.append_left _).nodup
      (by rw [← List.append_assoc]; exact disj G H I pg qh ri')
  have d₃ (H G I) (qh : Q H) (pg : P G) (ri' : R I) :=
    (List.perm_append_comm.append_right _).nodup (disj G H I pg qh ri')
  have d₄ (H I G) (qh : Q H) (ri' : R I) (pg : P G) : (H.edges ++ I.edges ++ G.edges).Nodup :=
    List.perm_append_comm.nodup (by rw [← List.append_assoc]; exact disj G H I pg qh ri')
  have d₅ (I G H) (ri' : R I) (pg : P G) (qh : Q H) :=
    (List.perm_append_comm.append_right _).nodup (d₂ G I H pg ri' qh)
  have d₆ (I H G) (ri' : R I) (qh : Q H) (pg : P G) :=
    (List.perm_append_comm.append_right _).nodup (d₄ H I G qh ri' pg)
  rw [sixOrders_below,ordered_minimum disj rg rh ri,ordered_minimum d₂ rg ri rh,
    ordered_minimum d₃ rh rg ri,ordered_minimum d₄ rh ri rg,ordered_minimum d₅ ri rg rh,
    ordered_minimum d₆ ri rh rg]
  simp only [orderedCost,parentCost,minimum_below,Attainable,permutations]
  constructor
  · rintro (⟨k,⟨G,H,I,pg,qh,ri',h⟩,le⟩ | ⟨k,⟨G,I,H,pg,ri',qh,h⟩,le⟩ |
      ⟨k,⟨H,G,I,qh,pg,ri',h⟩,le⟩ | ⟨k,⟨H,I,G,qh,ri',pg,h⟩,le⟩ |
      ⟨k,⟨I,G,H,ri',pg,qh,h⟩,le⟩ | ⟨k,⟨I,H,G,ri',qh,pg,h⟩,le⟩) <;>
      exact ⟨k,⟨G,H,I,pg,qh,ri',by simp [h]⟩,le⟩
  · rintro ⟨k,⟨G,H,I,pg,qh,ri',h|h|h|h|h|h⟩,le⟩
    · exact .inl ⟨k,⟨G,H,I,pg,qh,ri',h⟩,le⟩
    · exact .inr (.inl ⟨k,⟨G,I,H,pg,ri',qh,h⟩,le⟩)
    · exact .inr (.inr (.inl ⟨k,⟨H,G,I,qh,pg,ri',h⟩,le⟩))
    · exact .inr (.inr (.inr (.inl ⟨k,⟨H,I,G,qh,ri',pg,h⟩,le⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨k,⟨I,G,H,ri',pg,qh,h⟩,le⟩))))
    · exact .inr (.inr (.inr (.inr (.inr ⟨k,⟨I,H,G,ri',qh,pg,h⟩,le⟩))))

theorem infeasible_iff (s : State u v) :
    sixOrders (ux := ux) (vx := vx) (uy := uy) (vy := vy) (uz := uz) (vz := vz)
      (Item.table (Parallel.child P ux)) (Item.table (Parallel.child Q uy))
      (Item.table (Parallel.child R uz)) s = none ↔
      ¬∃ n, Attainable P Q R ux vx uy vy uz vz s n := by
  rw [triple_minimum disj rg rh ri,parentCost,minimum_none]

theorem optimum_iff (s : State u v) (n : Nat) :
    sixOrders (ux := ux) (vx := vx) (uy := uy) (vy := vy) (uz := uz) (vz := vz)
      (Item.table (Parallel.child P ux)) (Item.table (Parallel.child Q uy))
      (Item.table (Parallel.child R uz)) s = some n ↔
    (∃ G H I, P G ∧ Q H ∧ R I ∧ ChildrenAny ⟨G,ux,vx⟩ ⟨H,uy,vy⟩ ⟨I,uz,vz⟩ s n) ∧
      ∀ m, Attainable P Q R ux vx uy vy uz vz s m → n ≤ m := by
  rw [triple_minimum disj rg rh ri,parentCost,minimum_some]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨G,H,I,pg,qh,ri',h⟩
    exact ⟨G,H,I,pg,qh,ri',(le_26 (A := ⟨G,ux,vx⟩) (B := ⟨H,uy,vy⟩) (C := ⟨I,uz,vz⟩)
      s n (disj G H I pg qh ri') (rg G pg) (rh H qh) (ri I ri')).mp h⟩
  · rintro ⟨G,H,I,pg,qh,ri',h⟩
    exact ⟨G,H,I,pg,qh,ri',(le_26 (A := ⟨G,ux,vx⟩) (B := ⟨H,uy,vy⟩) (C := ⟨I,uz,vz⟩)
      s n (disj G H I pg qh ri') (rg G pg) (rh H qh) (ri I ri')).mpr h⟩

end ConvexOrthogonal.Triple

