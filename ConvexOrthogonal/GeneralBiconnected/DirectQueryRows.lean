import ConvexOrthogonal.GeneralBiconnected.DirectQueryCorrect
import ConvexOrthogonal.GeneralBiconnected.OracleWiring

/-! §5.3.2–§5.3.3, co:query-network. Compare the finite implementation
to the paper's row equations, with one corner per frozen letter and
unit radial capacity on cycles. Memory and radial witnesses may change
in this comparison. The assignment and the paid turns stay fixed. -/
namespace ConvexOrthogonal.Oracle
open Common Common.Choice.Index Prescriptions Flow
variable {D K E J V C F : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E}
  {q : State u v} {s : Requests A.child} {n : K → ℕ}

namespace Layout

/-- All sectors, including flat sectors, but only actual letters of
the frozen words. Omitted inside sectors are absent from the rows. -/
def cornersOf (r : D → Option Letter) (w : Words K) (xs : List (Atom D K)) : Entries :=
  xs.flatMap (fun x => Sum.elim (fun d => [r d]) (fun y => (w y.1 y.2).map some) x)

private theorem readCorners (r : D → Option Letter) (w : Words K) (xs : List (Atom D K)) :
    strip (cornersOf r w xs) = (xs.map (fragment r w)).flatten := by
  have full (v : Word) : strip (v.map some) = v := by
    induction v with
    | nil => rfl
    | cons x v ih => exact congrArg (List.cons x) ih
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cornersOf,List.flatMap_cons,List.map_cons,List.flatten_cons]
    change strip (_ ++ cornersOf r w xs) = _
    rw [show ∀ a b : Entries, strip (a ++ b) = strip a ++ strip b from
      fun _ _ => List.filterMap_append,ih]
    rcases x with d | ⟨k,b⟩
    · cases h : r d <;> simp [fragment,h,strip]
    · exact congrArg (fun z => z ++ _) (full (w k b))

private theorem nonemptyCorners (r : D → Option Letter) (w : Words K)
    {xs : List (Atom D K)} (h : ∃ d, Sum.inl d ∈ xs) :
    cornersOf r w xs ≠ [] := by
  obtain ⟨d,hd⟩ := h
  have : r d ∈ cornersOf r w xs := List.mem_flatMap.mpr ⟨.inl d,hd,List.mem_cons_self⟩
  exact List.ne_nil_of_mem this

/-- A reference face with an internal skeleton vertex contains a
sector even if both adjacent frozen words are empty. -/
def HasJoins (A : Layout D K E) : Prop :=
  (∃ d, Sum.inl d ∈ A.left) ∧ (∃ d, Sum.inl d ∈ A.right)

private theorem pathJoin (P : Sites J D K) (x : J × Bank) {xs : List (J × Bank)}
    (h : xs ≠ []) : ∃ d, Sum.inl d ∈ P.path x xs := by
  obtain ⟨y,ys,rfl⟩ := List.exists_cons_of_ne_nil h
  exact ⟨P.before y,List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨y,List.mem_cons_self,List.mem_cons_self⟩)⟩

theorem hasJoins_of_paths {B : Bundle J D K E} (W : Wiring B A)
    (l : W.paths.ls ≠ []) (r : W.paths.rs ≠ []) : A.HasJoins := by
  rw [HasJoins,← W.left,← W.right]
  exact ⟨pathJoin _ _ l,pathJoin _ _ r⟩

/-- The angular, cycle and path equations of the paper. All flows
are integral. FaceArcs.Cycle uses a bit for each radial flow, and
PathArcs.Network uses an upper bound of two. -/
def PaperRows (A : Layout D K E) (q : State u v) (r : D → Option Letter) (w : Words K) :=
  (∀ l ∈ A.vertices, ∃ f, Prescriptions.Balanced l A.prescription f ∧
    Prescriptions.Realizes l A.prescription f r) ∧
  (∀ xs ∈ A.inner, FaceArcs.Cycle .I ((cornersOf r w xs).map entryRot)) ∧
  PathArcs.Network q.kind.left q.L (cornersOf r w A.left) ∧
  PathArcs.Network q.kind.right q.R (cornersOf r w A.right)

theorem paperRows_iff (h : A.Indexed q) (paths : A.HasJoins) (active : A.inactive = [])
    (r : D → Option Letter) (w : Words K) :
    A.PaperRows q r w ↔ A.Checks q r w := by
  have inner (xs) :
      FaceArcs.Cycle .I ((cornersOf r w xs).map entryRot) ↔
      (Rule.cycle .I).accepts (line r w (.cycle .I,xs)) := by
    rw [FaceArcs.cycle_iff,readCorners]
    rfl
  rw [PaperRows,PathArcs.network_iff (nonemptyCorners r w paths.1) q.realL,
    PathArcs.network_iff (nonemptyCorners r w paths.2) q.realR,readCorners,readCorners]
  constructor
  · rintro ⟨angles,cycles,l,r'⟩
    refine ⟨fun a ha => (angular_iff (h.degree a ha)).mp (angles a ha),?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact l
    rcases List.mem_cons.mp ha with rfl | ha
    · exact r'
    rw [active,List.map_nil,List.append_nil] at ha
    obtain ⟨xs,hx,rfl⟩ := List.mem_map.mp ha
    exact (inner xs).mp (cycles _ hx)
  · intro ok
    exact ⟨fun a ha => (angular_iff (h.degree a ha)).mpr (ok.1 a ha),
      fun xs hx => (inner xs).mpr (ok.inner hx),
      ok.2 _ List.mem_cons_self,ok.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩

/-- Equality of attainable assignments and their post-cancellation
costs for the unpadded row equations and the compiled network. -/
theorem co_query_network_rows [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]
    (h : A.Indexed q) (paths : A.HasJoins) (active : A.inactive = [])
    (I : (A.network q s n).Index V C F) (r : D → Option Letter) (b : ℕ) :
    (A.PaperRows q r (fixed A.child s) ∧ charge A.paid r = b) ↔
      ∃ g, I.RealizesTurns g r ∧ I.net.Feasible I.cap I.supply (cancel g) ∧
        I.net.value (lift (cancel g)) = (b : ℝ) := by
  obtain ⟨valid,_,cost⟩ := co_query_network h I
  rw [paperRows_iff h paths active,valid]
  constructor
  · rintro ⟨⟨g,ok⟩,rfl⟩
    exact ⟨g,ok,cost _ _ ok⟩
  · rintro ⟨g,ok,_,price⟩
    exact ⟨⟨g,ok⟩,by exact_mod_cast ((cost g r ok).2.symm.trans price)⟩

end Layout
end ConvexOrthogonal.Oracle
