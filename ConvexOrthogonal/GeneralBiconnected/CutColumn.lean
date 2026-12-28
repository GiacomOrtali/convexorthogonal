import ConvexOrthogonal.GeneralBiconnected.CutNearest

/-! §5.3. The column of cut answers for a fixed leaf is linear
in the number of nodes. Any numbering supporting constant-time
addresses may be used. -/
namespace ConvexOrthogonal.SPQR.Nearest
open Direction
variable {N E V : Type} {D : Data N E V} (s : Addresses N)
    {ds : List (Direction D.tree)} (e : E) [DecidableEq N]

def column (s : Addresses N) (D : Data N E V) (ds : List (Direction D.tree)) (e : E) :=
  ds.foldl (update s D e) (s.empty N)

def read (s : Addresses N) (a : Array (Option N)) (d : Direction D.tree) :=
  decide (s.get a d.dst = some d.src)

theorem final_good (ok : ds.Pairwise Ready) (full : ∀ i, i ∈ ds) :
    Good s D e [] (column s D ds e) := by
  have aux (xs : List (Direction D.tree)) (a : Array (Option N))
      (h : Good s D e xs a) (o : xs.Pairwise Ready) :
      Good s D e [] (xs.foldl (update s D e) a) := by
    induction xs generalizing a with
    | nil => exact h
    | cons x xs ih => exact ih _ (h.next o) (List.pairwise_cons.mp o).2
  exact aux ds _ ⟨Array.size_replicate,fun i j m => by rw [s.empty_get] at m; contradiction,
    fun z hz => (hz (full z)).elim⟩ ok

theorem read_column (ok : ds.Pairwise Ready) (full : ∀ i, i ∈ ds) (d : Direction D.tree) :
    read s (column s D ds e) d = true ↔ D.expansion d.src d.dst e := by
  have h := final_good s e ok full
  rw [read,decide_eq_true_eq]
  refine ⟨?_,fun a => h.arrived d (by simp) a⟩
  intro m
  obtain ⟨z,u,v,t⟩ := h.known _ _ m
  have eq : z = d := by cases z; cases d; congr
  exact eq ▸ t

def counted (s : Addresses N) (D : Data N E V) (e : E) (a : Array (Option N)) :
    List (Direction D.tree) → Array (Option N) × ℕ
  | [] => (a,0)
  | d :: ds =>
    let z := counted s D e (update s D e a d) ds
    (z.1,z.2 + if signal s D e a d then 2 else 1)

theorem counted_spec (a : Array (Option N)) (ds : List (Direction D.tree)) :
    (counted s D e a ds).1 = ds.foldl (update s D e) a ∧
    (counted s D e a ds).2 ≤ 2 * ds.length := by
  induction ds generalizing a with
  | nil => simp [counted]
  | cons d ds ih =>
    obtain ⟨eq,le⟩ := ih (update s D e a d)
    simp only [counted,List.foldl_cons,eq,List.length_cons,true_and]
    split <;> omega

end ConvexOrthogonal.SPQR.Nearest
