import ConvexOrthogonal.SeriesParallel.ClosurePoles

/-! §§4.5, 5.6. Scanning actual state tables with the same dart labels in
every embedding. Both orientations of every real edge are tested. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table
variable {E : Type} {G H : Plane E} {P : Plane E → Prop}

/-- Only the incidences of H are used to identify the problem.
No side of any edge is required to remain internal in all embeddings. -/
structure Family (H : Plane E) (P : Plane E → Prop) : Prop where
  part : H.Partitions
  degree : ∀ l ∈ H.vertices, 2 ≤ l.length
  same : ∀ G, P G → SameVertices H G
  edges : ∀ G, P G → G.edges.Perm H.edges
  partitions : ∀ G, P G → G.Partitions
  rotation : ∀ G, P G → G.FollowsRotation
  loopless : ∀ G, P G → G.Loopless
  separate : ∀ G, P G → ∀ d ∈ G.outer, d.twin ∉ G.outer
  euler : ∀ G, P G → G.vertices.length + G.inner.length = G.edges.length + 1

theorem Family.root {s : Shape E} (h : Family H P) (pg : P G) (hc : G.Convex s) :
    ∃ d ∈ darts H.edges, ∃ r : Removal G d, caps (r.R.word s) ≤ 3 := by
  have hw : rot (s.boundary G.outer) = -4 ∧ CyclicNoPair .T (s.boundary G.outer) :=
    hc.2 (.O,G.outer) (by simp [faces])
  have ne : G.outer ≠ [] := by
    intro eq
    rw [eq] at hw
    exact absurd hw.1 (by change ¬ (0 : Int) = -4; decide)
  obtain ⟨u,v,eq,_,_,_,all⟩ := ThreeCaps.exists_three_cap_cut _ hw.2 hw.1
  obtain ⟨a,b,d,x,y,hd,_,hu,hv⟩ := ThreeCaps.locate_cut s _ ne u v eq.symm
  have mem : d ∈ G.outer := by rw [hd]; simp
  have hm := (h.partitions G pg).walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨G.outer,by simp,mem⟩)
  have he := (h.edges G pg).mem_iff.mp ((mem_darts d _).mp hm)
  obtain ⟨r,hr⟩ := removal_twin (h.partitions G pg) (h.rotation G pg) (h.loopless G pg)
    (h.separate G pg d mem) a b hd
  refine ⟨d,(mem_darts d _).mpr he,r,(all _ ?_).2⟩
  apply (Side.in_boundary (s := s) (u := r.R) (ds := b ++ a)
    (by rw [hr]; exact List.infix_refl _)).trans
  exact ⟨y,x,by simp [hu,hv,Shape.boundary,List.append_assoc]⟩

variable [DecidableEq E]

abbrev Tables (E : Type) := (o : Root E) → State o.u o.v → Cost

def close (os : List (Root E)) (three : Bool) (C : Tables E) : Cost :=
  best os fun o => sparse edgeLookup (project three (C o))

noncomputable def messages (P : Plane E → Prop) (three : Bool) : Tables E :=
  fun o => lookup three (Item.table (complements P o.dart))

private theorem filter_same {A B : Type} {xs : List A} {f g : A → Option B}
    (h : ∀ x ∈ xs, f x = g x) : xs.filterMap f = xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h x (by simp),
      ih (fun y hy => h y (by simp [hy]))]

/-- Only legal query entries are read. In dominance mode all other
entries may be omitted or assigned arbitrary values. -/
theorem close_congr {os : List (Root E)} {three : Bool} {C D : Tables E}
    (eq : ∀ o ∈ os, ∀ q : State o.u o.v, q.kind = .IO →
      (three = true → q.ThreeCapState) → C o q = D o q) :
    close os three C = close os three D := by
  unfold close best
  apply congrArg List.min?
  apply filter_same
  intro o ho
  have pe : project three (C o) = project three (D o) := by
    funext a k
    unfold project best
    apply congrArg List.min?
    apply filter_same
    intro q _
    split
    next ht =>
      obtain ⟨hk,_,_,_,hc⟩ := allowed_iff.mp ht
      exact eq o ho q hk hc
    next => rfl
  rw [pe]

theorem close_correct {os : List (Root E)} (h : Family H P)
    (cover : os.map Root.dart = darts H.edges) (atH : ∀ o ∈ os, o.At H) (three : Bool) :
    close os three (messages P three) = familyCost P := by
  have one (o : Root E) (ho : o ∈ os) (b : Nat) :
      Below (sparse edgeLookup (project three (messages P three o))) b ↔
        ∃ G, P G ∧ ∃ r : Removal G o.dart, Below (r.closing three) b := by
    have loc (G : Plane E) (pg : P G) (r : Removal G o.dart) :=
      (atH o ho).located h.part (h.same _ pg) r
    rw [messages,projection loc,edgeLookup_correct o.dart]
    exact interchange _ _ _ _
  apply Table.ext
  intro b
  rw [close,best_iff,familyCost,minimum_below]
  constructor
  · rintro ⟨o,ho,hb⟩
    obtain ⟨G,pg,r,hr⟩ := (one o ho _).mp hb
    obtain ⟨s,hc,le⟩ := r.closing_sound (h.partitions G pg) hr
    exact ⟨_,⟨G,pg,s,hc,rfl⟩,le⟩
  · rintro ⟨_,⟨G,pg,s,hc,rfl⟩,le⟩
    obtain ⟨d,hd,r,cap⟩ := h.root pg hc
    rw [← cover] at hd
    obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hd
    obtain ⟨k,eq,hk⟩ := r.closing_complete (h.partitions G pg) (h.euler G pg) hc three
      (fun _ => cap)
    exact ⟨o,ho,(one o ho b).mpr ⟨G,pg,r,k,eq,Nat.le_trans hk le⟩⟩

/-- Two table scans per edge suffice in either mode, even when the
optimal embedding has no prescribed outside edge. -/
theorem family_closure (h : Family H P) :
    ∃ os : List (Root E), os.map Root.dart = darts H.edges ∧ os.length = 2*H.edges.length ∧
      ∀ three, close os three (messages P three) = familyCost P := by
  obtain ⟨os,cover,atH,len⟩ := roots_exist h.part h.degree
  exact ⟨os,cover,len,close_correct h cover atH⟩

end ConvexOrthogonal.Plane.Removal
