import ConvexOrthogonal.GeneralBiconnected.OracleScan

/-! §5.3. An executable reference solver, independent of the
efficiency proof. Search sector assignments and use the exact
equivalence with the angular network. No enumeration of arbitrary
functions is needed, even for an infinite ambient cell type. -/
namespace ConvexOrthogonal.Common.Choice
open Prescriptions Table Plane.Removal Oracle
variable {D : Type}

private instance (c : Source) (x : Option Letter) : Decidable (c.Allows x) := by
  cases c <;> unfold Source.Allows <;> infer_instance

private instance (c : Rule) (w : Word) : Decidable (c.accepts w) := by
  cases c with
  | cycle t => simp only [Rule.accepts,Join.Closed,CyclicNoPair]; infer_instance
  | path t q => simp only [Rule.accepts,Admissible,NoPair,Dominates]; infer_instance
  | inactive => simp only [Rule.accepts]; infer_instance

private instance (G : Choice D) (r : D → Option Letter) : Decidable (G.Valid r) := by
  unfold Valid SectorSum
  infer_instance

variable {G : Choice D} {r t : D → Option Letter}

theorem agrees (h : G.Indexed) (valid : G.Valid r)
    (eq : ∀ d ∈ G.vertices.flatten, t d = r d) :
    G.Valid t ∧ G.bends t = G.bends r := by
  have atV (l) (hl : l ∈ G.vertices) d (hd : d ∈ l) := eq d (List.mem_flatten.mpr ⟨l,hl,hd⟩)
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro l hl
    have e : l.map (sectorSize ∘ t) = l.map (sectorSize ∘ r) :=
      List.map_congr_left (fun d hd => congrArg sectorSize (atV l hl d hd))
    exact ⟨by rw [SectorSum,e]; exact (valid.1 l hl).1,
      fun d hd => by rw [atV l hl d hd]; exact (valid.1 l hl).2 _ hd⟩
  · intro a ha
    have e : a.2.map (read t) = a.2.map (read r) := by
      apply List.map_congr_left
      rintro (d|x) hx
      · obtain ⟨_,l,hl,hd⟩ := h.corners a ha d hx
        exact atV l hl d hd
      · rfl
    rw [e]
    exact valid.2 a ha
  · unfold bends
    apply congrArg (fun x : Int => (G.offset : Int) + x)
    apply congrArg List.sum
    apply List.map_congr_left
    intro z hz
    have e := atV _ (h.charged z hz).1
    simp [virtualBends,e z.1 List.mem_cons_self,e z.2 (by simp)]

variable [DecidableEq D]

def settings : List D → List (D → Option Letter)
  | [] => [fun _ => none]
  | d :: ds => (settings ds).flatMap fun f =>
    [none,some Letter.T,some Letter.F].map fun x => fun i => if i = d then x else f i

theorem represented (ds : List D) (r : D → Option Letter) :
    ∃ t ∈ settings ds, ∀ i ∈ ds, t i = r i := by
  induction ds with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons d ds ih =>
    obtain ⟨t,m,h⟩ := ih
    have one : r d ∈ [none,some Letter.T,some Letter.F] := by
      match r d with | none | some .T | some .F => simp
    refine ⟨_,List.mem_flatMap.mpr ⟨t,m,List.mem_map.mpr ⟨r d,one,rfl⟩⟩,?_⟩
    intro i hi
    by_cases e : i = d
    · simp [e]
    · simp [e,h i ((List.mem_cons.mp hi).resolve_left e)]

def score (G : Choice D) (r : D → Option Letter) : Cost :=
  if G.Valid r then some (G.offset + Layout.charge G.paid r) else none

def search (G : Choice D) : Cost := best (settings G.vertices.flatten) G.score

omit [DecidableEq D] in
theorem value (G : Choice D) (r : D → Option Letter) :
    G.bends r = ((G.offset + Layout.charge G.paid r : Nat) : Int) := by
  rw [bends,Layout.charge_eq,Int.natCast_add]

theorem search_correct (h : G.Indexed) : G.search = flowMin G := by
  apply Table.ext
  intro b
  rw [search,best_iff,flowMin,minimum_below]
  constructor
  · rintro ⟨r,_,ok⟩
    unfold score at ok
    split at ok
    next valid =>
      obtain ⟨f,c⟩ := complete h valid
      rw [value] at c
      obtain ⟨n,e,hn⟩ := ok
      cases e
      exact ⟨_,⟨_,f,c⟩,hn⟩
    next => simp [Below] at ok
  · rintro ⟨n,⟨f,feas,price⟩,le⟩
    obtain ⟨valid,cost⟩ := sound h feas
    obtain ⟨t,m,eq⟩ := represented G.vertices.flatten (G.decode f)
    obtain ⟨good,same⟩ := agrees h valid eq
    rw [price,← same,value] at cost
    exact ⟨t,m,_,ite_eq_left good,Nat.le_trans (Int.ofNat_le.mp cost) le⟩

end ConvexOrthogonal.Common.Choice
