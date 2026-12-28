import ConvexOrthogonal.GeneralBiconnected.CutColumn
import ConvexOrthogonal.GeneralBiconnected.StarSize

/-! §5.3. Materialize the membership matrix for all real edges in
quadratic space. Count initialized cells and the indexed reads and
writes to the matrix and temporary columns. These are counts in
the indexed scan model, not machine instruction counts. -/
namespace ConvexOrthogonal.SPQR.Nearest
open Direction
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    (s : Addresses N) (t : Addresses E) [DecidableEq N]

abbrev Matrix (N _E : Type) := Array (Option (Array (Option N)))

def insertColumn (s : Addresses N) (t : Addresses E) (D : Data N E V)
    (ds : List (Direction D.tree)) (a : Matrix N E) (e : E) :=
  t.store a e (column s D ds e)

def fill (s : Addresses N) (t : Addresses E) (D : Data N E V)
    (ds : List (Direction D.tree)) (es : List E) :=
  es.foldl (insertColumn s t D ds) (t.empty (Array (Option N)))

def lookup (s : Addresses N) (t : Addresses E) (a : Matrix N E)
    (d : Direction D.tree) (e : E) :=
  (t.get a e).any (fun row => read s row d)

variable {ds : List (Direction D.tree)}

theorem rows (ds : List (Direction D.tree)) (es : List E) :
    let a := fill s t D ds es
    a.size = t.size ∧ ∀ e ∈ es, t.get a e = some (column s D ds e) := by
  induction es using List.reverseRecOn with
  | nil => exact ⟨Array.size_replicate,by simp⟩
  | append_singleton es x ih =>
    change (fill s t D ds es).size = _ ∧ _ at ih
    simp only [fill,List.foldl_append,List.foldl_cons,List.foldl_nil,insertColumn] at *
    refine ⟨(t.size_store _ _).trans ih.1,?_⟩
    intro e he
    by_cases eq : x = e
    · subst x
      exact t.same ih.1 _ _
    rw [t.other eq]
    exact ih.2 e (by simpa [Ne.symm eq] using he)

theorem correct (input : H.Input) (ok : ds.Pairwise Ready) (full : ∀ i, i ∈ ds)
    (d : Direction D.tree) (e : E) :
    lookup s t (fill s t D ds H.edges) d e = true ↔ D.expansion d.src d.dst e := by
  rw [lookup,(rows s t ds H.edges).2 e (input.allEdges e)]
  exact read_column s e ok full d

def touches (s : Addresses N) (t : Addresses E) (D : Data N E V)
    (ds : List (Direction D.tree)) (es : List E) :=
  t.size + (es.map fun e => (counted s D e (s.empty N) ds).2 + s.size + 1).sum

theorem limit (ds : List (Direction D.tree)) (es : List E) :
    touches s t D ds es ≤ t.size + es.length * (2 * ds.length + s.size + 1) := by
  unfold touches
  refine Nat.add_le_add (Nat.le_refl _) ?_
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (Nat.add_le_add (Nat.add_le_add
      (counted_spec s e (s.empty N) ds).2 (Nat.le_refl _)) (Nat.le_refl _))

variable [DecidableEq (Direction D.tree)] [DecidableEq E]

theorem quadratic {ns : List N} (input : H.Input) (normal : Normalized D ds)
    (nn : ns.Nodup) (all : ∀ i, i ∈ ns) (nd : ds.Nodup) (full : ∀ i, i ∈ ds)
    (ne : Nonempty (Direction D.tree)) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (hn : s.size = ns.length) (he : t.size = H.edges.length)
    {order : List (Direction D.tree)} (p : order.Perm ds) :
    touches s t D order H.edges ≤ 2*H.vertices.length * (20 * H.vertices.length + 2) ∧
    t.size * (s.size + 1) ≤ 2*H.vertices.length * (4*H.vertices.length + 1) := by
  have n := normal.nodes input nn all nd full ne
  have m := (normal.total input nn all nd full ne deg).1
  have b := input.part.max_edges deg
  constructor
  · apply (limit s t order H.edges).trans
    rw [he,Nat.add_comm,← Nat.mul_succ]
    exact Nat.mul_le_mul b (by have := p.length_eq; omega)
  · exact Nat.mul_le_mul (by omega) (by omega)

end ConvexOrthogonal.SPQR.Nearest
