import ConvexOrthogonal.GeneralBiconnected.FanNormalized

/-! §2 de:5. List all refined nodes and all new references
without searching for duplicates. -/
namespace ConvexOrthogonal.SPQR.Cycles
variable {N E V : Type} {D : Data N E V} (C : Cycles D) {ns : List N}

def points {X : Type} (ns : List N) (count : N → Nat)
    (f : ∀ i, Fin (count i) → X) :=
  ns.flatMap fun i => (List.finRange (count i)).map (f i)

theorem mem_points {X : Type} {count : N → Nat} {f : ∀ i, Fin (count i) → X} {x : X} :
    x ∈ points ns count f ↔ ∃ i ∈ ns, ∃ k, f i k = x := by
  simp [points]

theorem points_nd {X : Type} {count : N → Nat} {f : ∀ i, Fin (count i) → X}
    (proj : X → N) (right : ∀ i k, proj (f i k) = i) (inj : ∀ i, Function.Injective (f i))
    (nd : ns.Nodup) : (points ns count f).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun i _ => (List.nodup_finRange _).map (inj i),nd.imp ?_⟩
  intro i j ne
  apply List.disjoint_left.mpr
  intro x a b
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp a
  obtain ⟨v,_,eq⟩ := List.mem_map.mp b
  exact ne ((right i u).symm.trans ((congrArg proj eq.symm).trans (right j v)))

def nodes (ns : List N) : List C.Node :=
  points ns (fun i => C.extra i + 1) (fun i k => ⟨i,k⟩)

theorem nodes_full (full : ∀ i, i ∈ ns) (x : C.Node) : x ∈ C.nodes ns :=
  mem_points.mpr ⟨_,full x.1,x.2,rfl⟩

theorem nodes_nd (nd : ns.Nodup) : (C.nodes ns).Nodup := by
  apply points_nd Sigma.fst (fun _ _ => rfl) _ nd
  intro i x y h
  exact Fin.ext (congrArg (fun z : C.Node => z.2.val) h)

variable [DecidableEq N]

def diagonal (i : N) (k : Fin (C.extra i)) : Direction C.refineData.tree :=
  let a : Fin (C.fan.extra i+1) := ⟨k.val,Nat.lt_succ_of_lt k.isLt⟩
  let b : Fin (C.fan.extra i+1) := ⟨k.val+1,Nat.succ_lt_succ k.isLt⟩
  ⟨⟨i,a⟩,⟨i,b⟩,Fan.Adj.along _ _ _ (.inl rfl)⟩

def links (ns : List N) := points ns C.extra C.diagonal

theorem links_nd (nd : ns.Nodup) : (C.links ns).Nodup := by
  apply points_nd (fun d => d.src.1) (fun _ _ => rfl) _ nd
  intro i x y h
  exact Fin.ext (congrArg (fun d : Direction C.refineData.tree => d.src.2.val) h)

theorem is_link {d : Direction C.refineData.tree} (m : d ∈ C.links ns) :
    d.src.1 = d.dst.1 ∧ d.src.2.val + 1 = d.dst.2.val := by
  obtain ⟨_,_,_,rfl⟩ := mem_points.mp m
  exact ⟨rfl,rfl⟩

theorem link_mem (full : ∀ i, i ∈ ns) {i : N} (k l : Fin (C.fan.extra i + 1))
    (p : k.val+1 = l.val) (e : C.refineData.tree.adj ⟨i,k⟩ ⟨i,l⟩) :
    (⟨⟨i,k⟩,⟨i,l⟩,e⟩ : Direction C.refineData.tree) ∈ C.links ns := by
  have g : l.val < C.extra i + 1 := l.isLt
  refine mem_points.mpr ⟨i,full i,⟨k.val,by omega⟩,?_⟩
  unfold diagonal
  dsimp only
  exact Direction.mk.injEq .. |>.mpr ⟨rfl,congrArg (Sigma.mk i) (Fin.ext p)⟩

end ConvexOrthogonal.SPQR.Cycles
