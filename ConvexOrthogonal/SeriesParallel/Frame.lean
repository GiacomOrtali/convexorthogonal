import ConvexOrthogonal.SeriesParallel.PlanBranch
import ConvexOrthogonal.SeriesParallel.Seal

/-! §2 le:spqr, §4.5. Pure vertex rotations of two-terminal graphs.
The choice of a rotation system is described without faces, remnant
paths, port records, sectors, types, or tests on the bend words. -/
namespace ConvexOrthogonal
variable {E : Type}

structure Frame (E : Type) where
  U : List (Dart E)
  V : List (Dart E)
  rest : List (List (Dart E))

namespace Frame
def edge (d : Dart E) : Frame E := ⟨[d],[d.twin],[]⟩

def series (x y : Frame E) : Frame E :=
  ⟨x.U,y.V,(x.V ++ y.U) :: (x.rest ++ y.rest)⟩

def parallel (x y : Frame E) : Frame E :=
  ⟨y.U ++ x.U,x.V ++ y.V,x.rest ++ y.rest⟩

def triple (x y z : Frame E) := (x.parallel y).parallel z

def close (x : Frame E) (d : Dart E) : List (List (Dart E)) :=
  (d.twin :: x.U) :: (d :: x.V) :: x.rest

variable {G : Plane E} {l r : Side E} {f : Frame E} {u v : PoleSpec (Dart E)}

/-- A realization of rotations by a marked plane. -/
structure Realized (f : Frame E) (G : Plane E) (l r : Side E) : Prop where
  part : G.Partitions
  euler : G.vertices.length + G.inner.length = G.edges.length + 1
  rot : G.FollowsRotation
  cut : G.outer = r.darts ++ l.darts
  vertices : G.vertices.Perm (f.U :: f.V :: f.rest)
  startU : f.U = r.start :: f.U.tail
  startV : f.V = l.start :: f.V.tail
  nonempty : ∀ w ∈ G.inner, w ≠ []

namespace Realized
variable (h : Realized f G l r)

def U : Series.Branch G where
  left := l
  right := r
  d := r.start
  tail := f.U.tail
  before := []
  after := f.U
  others := f.V :: f.rest
  block := (List.append_nil _).trans h.startU
  split := h.vertices
  position := .inr rfl
  cut := h.cut
  partition := h.part
  euler := h.euler

def V : Series.Branch G where
  left := l
  right := r
  d := l.start
  tail := f.V.tail
  before := []
  after := f.V
  others := f.U :: f.rest
  block := (List.append_nil _).trans h.startV
  split := h.vertices.trans (.swap _ _ _)
  position := .inl rfl
  cut := h.cut
  partition := h.part
  euler := h.euler

def branch : Parallel.Branch G :=
  ⟨l,r,h.U,h.V,rfl,rfl,rfl,rfl,rfl,rfl,f.rest,.refl _⟩

theorem dartsU : h.branch.U.darts = f.U := h.startU.symm
theorem dartsV : h.branch.V.darts = f.V := h.startV.symm

theorem close_eq (d : Dart E) : (h.branch.insertEdge d).vertices = f.close d := by
  change (d.twin :: r.start :: f.U.tail) :: (d :: l.start :: f.V.tail) :: f.rest = _
  rw [← h.startU,← h.startV]
  rfl

theorem edge (d : Dart E) :
    Realized (Frame.edge d) (Q.graph d) ⟨d.twin,[]⟩ ⟨d,[]⟩ :=
  ⟨Q.partitions d,rfl,Q.follows d,rfl,.refl _,rfl,rfl,by simp [Q.graph]⟩

theorem distinct : r.start ∉ h.V.darts := by
  intro hi
  exact h.branch.disjoint _ List.mem_cons_self _ hi rfl

end Realized

def Fits (f : Frame E) (u v : PoleSpec (Dart E)) :=
  f.U.Perm u.inside ∧ f.V.Perm v.inside

def Two (op : Frame E → Frame E → Frame E) (A B : Frame E → Prop) (f : Frame E) :=
  ∃ x y, A x ∧ B y ∧ f = op x y

def Three (A B C : Frame E → Prop) (f : Frame E) :=
  ∃ x y z, A x ∧ B y ∧ C z ∧ f = x.triple y z

def Union (A B : Frame E → Prop) := fun f => A f ∨ B f

def both (A B : Frame E → Prop) := Union (Two parallel A B) (Two parallel B A)

def six (A B C : Frame E → Prop) :=
  Union (Three A B C) (Union (Three A C B) (Union (Three B A C)
    (Union (Three B C A) (Union (Three C A B) (Three C B A)))))

def Builds (A : Frame E → Prop) (P : Region E) (u v : PoleSpec (Dart E)) :=
  ∀ f, A f → f.Fits u v ∧ ∃ G l r, P G l r ∧ f.Realized G l r

theorem Builds.union {A B : Frame E → Prop} {P Q : Region E}
    (a : Builds A P u v) (b : Builds B Q u v) :
    Builds (Union A B) (P.either Q) u v := by
  rintro f (ha|hb)
  · obtain ⟨h,G,l,r,p,q⟩ := a f ha
    exact ⟨h,G,l,r,.inl p,q⟩
  · obtain ⟨h,G,l,r,p,q⟩ := b f hb
    exact ⟨h,G,l,r,.inr p,q⟩

theorem Builds.edge {d : Dart E} (hu : u.inside = [d]) (hv : v.inside = [d.twin]) :
    Builds (fun x => x = Frame.edge d) (Q.region d) u v := by
  rintro _ rfl
  exact ⟨⟨by rw [hu]; exact .refl _,by rw [hv]; exact .refl _⟩,
    _,_,_,⟨rfl,rfl,rfl⟩,Realized.edge d⟩
end Frame

def Plan.orders : {u v : PoleSpec (Dart E)} → Plan E u v → Frame E → Prop
  | _,_,.edge d _ _ => fun x => x = Frame.edge d
  | _,_,.series a b _ => Frame.Two Frame.series a.orders b.orders
  | _,_,.both a b _ => Frame.both a.orders b.orders
  | _,_,.six a b c _ => Frame.six a.orders b.orders c.orders

end ConvexOrthogonal
