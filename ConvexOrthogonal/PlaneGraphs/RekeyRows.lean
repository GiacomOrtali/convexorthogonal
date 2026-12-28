import ConvexOrthogonal.PlaneGraphs.Rekey

/-! §2. Vertex names and the triconnectivity test do not depend
on the names of oriented tree edges used as skeleton edge IDs. -/
namespace ConvexOrthogonal.Plane.Outer.Incidence
variable {E A V : Type} {G : Plane E} (f : E → A) (g : A → E)
    (inv : Function.LeftInverse g f) (B : Incidence V E)

def rekey (inv : Function.LeftInverse g f) (B : Incidence V E) : Incidence V A where
  edges := B.edges.map f
  base d := B.base (Dart.rekey g d)
  loopless := by
    rintro ⟨a,b⟩ h
    obtain ⟨i,m,e⟩ := List.mem_map.mp h
    change f i = a at e
    subst a
    change B.base (g (f i),b) ≠ B.base (g (f i),!b)
    rw [inv i]
    exact B.loopless (i,b) m

variable {B}

theorem Triconnected.rekey [Fintype V] (tri : B.Triconnected) :
    (B.rekey f g inv).Triconnected := by
  refine ⟨tri.size,?_⟩
  intro s small u hu v hv
  have path := tri.paths s small u hu v hv
  clear hv
  induction path with
  | refl => exact .refl
  | @tail i j _ h ih =>
    obtain ⟨⟨d,m,e,t⟩,a,b⟩ := h
    refine .tail ih ⟨⟨Dart.rekey f d,List.mem_map_of_mem m,?_,?_⟩,a,b⟩
    · change B.base (g (f d.1),d.2) = i
      rw [inv d.1]
      exact e
    · change B.base (g (f d.1),!d.2) = j
      rw [inv d.1]
      exact t

def Rows.rekey (R : B.Rows G) : (B.rekey f g inv).Rows (G.rekey f) where
  row v := (R.row v).map (Dart.rekey f)
  edges := R.edges.map f
  listed v := List.mem_map_of_mem (R.listed v)
  complete := by
    intro l m
    obtain ⟨l,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,e⟩ := R.complete _ h
    exact ⟨v,by rw [e]⟩
  occ := by
    intro v d
    constructor
    · intro m
      obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
      obtain ⟨p,q⟩ := (R.occ _ _).mp h
      refine ⟨List.mem_map_of_mem p,?_⟩
      change B.base (g (f x.1),x.2) = v
      rw [inv x.1]
      exact q
    · rintro ⟨h,q⟩
      obtain ⟨i,m,e⟩ := List.mem_map.mp h
      rcases d with ⟨a,b⟩
      change f i = a at e
      subst a
      change B.base (g (f i),b) = v at q
      rw [inv i] at q
      exact List.mem_map.mpr ⟨(i,b),(R.occ _ _).mpr ⟨m,q⟩,rfl⟩
  upper v := by rw [List.length_map]; exact R.upper v
  part := R.part.rekey f inv.injective
  rot := R.rot.rekey f g inv
  nonempty := Plane.rekey_faces f R.nonempty
  euler := by simpa [Plane.rekey] using R.euler

end ConvexOrthogonal.Plane.Outer.Incidence
