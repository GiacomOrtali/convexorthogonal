import ConvexOrthogonal.SeriesParallel.SeriesMinimum
import ConvexOrthogonal.SeriesParallel.TripleMinimum

/-! §4.4. Keep both visits that mark the outer walk of every expansion.
A family specifies only incidences and exposed sides. Angles, bends and
the two I/O types are chosen afterwards by a partial representation. -/
namespace ConvexOrthogonal
abbrev Region (E : Type) := Plane E → Side E → Side E → Prop

namespace Region
open Table
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)}
  {P Q : Region E} {a b : List E}

def items (P : Region E) (i : Item E) := P i.1 i.2.left i.2.right

def Tracks (P : Region E) (es : List E) :=
  ∀ G l r, P G l r → G.edges.Perm es ∧ G.FollowsRotation

def Separate (u v : PoleSpec (Dart E)) :=
  ∀ d ∈ u.inside, d ∉ v.inside

theorem starts {p : PartialShape G} {s : State u v} (h : p.HasState s) :
    p.right.start ∈ u.inside ∧ p.left.start ∈ v.inside := by
  obtain ⟨_,_,_,x,y⟩ := h
  obtain ⟨_,he⟩ := List.head?_eq_some_iff.mp x.spec.1.1
  obtain ⟨_,hf⟩ := List.head?_eq_some_iff.mp y.spec.1.1
  exact ⟨s.portU.block_perm.mem_iff.mp (by rw [he]; simp),
    s.portV.block_perm.mem_iff.mp (by rw [hf]; simp)⟩

theorem outside {p : PartialShape G} {s : State u v} (h : p.HasState s)
    (sep : Separate u v) :
    p.left.start ∉ s.portU.block ∧ p.right.start ∉ s.portV.block :=
  ⟨fun d => sep _ (s.portU.block_perm.mem_iff.mp d) (starts h).2,
    fun d => sep _ (starts h).1 (s.portV.block_perm.mem_iff.mp d)⟩

def either (P Q : Region E) : Region E := fun G l r => P G l r ∨ Q G l r

theorem either_below (P Q : Region E) (s : State u v) (n : Nat) :
    Below (Item.table (items (either P Q)) s) n ↔
      Below (Item.table (items P) s) n ∨ Below (Item.table (items Q) s) n := by
  simp only [Item.table,exact_below,Item.realizes,items,either,or_and_right,exists_or]

theorem Tracks.perm (p : Tracks P a) (eq : a.Perm b) : Tracks P b :=
  fun G l r h => ⟨((p G l r h).1.trans eq),(p G l r h).2⟩

theorem Tracks.merge (p : Tracks P a) (q : Tracks Q a) : Tracks (either P Q) a :=
  fun G l r h => Or.elim h (p G l r) (q G l r)

def series (P Q : Region E) (w w' : PoleSpec (Dart E)) : Region E := fun K l r =>
  ∃ G H, ∃ c : Series.Cut G H, P G c.A.left c.A.right ∧ Q H c.B.left c.B.right ∧
    c.Covers w w' ∧ K = c.graph ∧ K.FollowsRotation ∧
    l = c.B.left.linked c.A.left ∧ r = c.A.right.linked c.B.right

def parallel (P Q : Region E) (ua va ub vb u v : PoleSpec (Dart E)) : Region E := fun K l r =>
  ∃ G H, ∃ c : Parallel.Cut G H, P G c.A.left c.A.right ∧ Q H c.B.left c.B.right ∧
    c.Covers ua va ub vb u v ∧ K = c.graph ∧ K.FollowsRotation ∧
    l = c.A.left ∧ r = c.B.right

def triple (P Q R : Region E) (ua va ub vb uc vc u v : PoleSpec (Dart E)) : Region E :=
  fun K l r => ∃ G H I, ∃ c : Triple.Cut G H I, P G c.X.left c.X.right ∧
    Q H c.Y.left c.Y.right ∧ R I c.Z.left c.Z.right ∧
    c.Covers ua va ub vb uc vc u v ∧ K = c.graph ∧ K.FollowsRotation ∧
    l = c.X.left ∧ r = c.Z.right

variable {ua va ub vb uc vc w w' : PoleSpec (Dart E)}

theorem Tracks.series (p : Tracks P a) (q : Tracks Q b) :
    Tracks (Region.series P Q w w') (a ++ b) := by
  rintro _ _ _ ⟨G,H,c,h,k,_,rfl,hf,_⟩
  exact ⟨(p G _ _ h).1.append (q H _ _ k).1,hf⟩

theorem Tracks.parallel (p : Tracks P a) (q : Tracks Q b) :
    Tracks (Region.parallel P Q ua va ub vb u v) (a ++ b) := by
  rintro _ _ _ ⟨G,H,c,h,k,_,rfl,hf,_⟩
  exact ⟨(p G _ _ h).1.append (q H _ _ k).1,hf⟩

theorem Tracks.triple {R : Region E} {e : List E} (p : Tracks P a) (q : Tracks Q b)
    (r : Tracks R e) :
    Tracks (Region.triple P Q R ua va ub vb uc vc u v) (a ++ b ++ e) := by
  rintro _ _ _ ⟨G,H,I,c,h,k,z,_,rfl,hf,_⟩
  exact ⟨((p G _ _ h).1.append (q H _ _ k).1).append (r I _ _ z).1,hf⟩

end Region
end ConvexOrthogonal
