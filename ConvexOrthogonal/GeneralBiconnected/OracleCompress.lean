import ConvexOrthogonal.GeneralBiconnected.OracleStamp

/-! §5.3, the cut direction. From a seam of genuine children, read
all the frozen states. Write the non-frozen gadgets on disjoint lists
of cells, preserving the assignment on all other sectors. -/

namespace ConvexOrthogonal.Oracle
open PartialShape LensCells
variable {J D K E : Type} {A : Layout D K E} {r : D → Option Letter}
  {z : K → Item E} {u v : PoleSpec (Dart E)} {q : State u v}
  {B : Bundle J D K E} {S : Seam J E}

namespace Sites
variable {P : Sites J D K}

def Correspond (P : Sites J D K) (S : Seam J E) (r : D → Option Letter)
    (z : K → Item E) :=
  ∀ j b, SameInContext (side (S.item j) b) (text r z ((P.child j).slots b))

theorem Correspond.cycle (h : P.Correspond S r z) {xs : List (J × Bank)}
    (j : P.Joins S r xs) :
    SameInContext (S.cycleWord xs) (text r z (P.cycle xs)) := by
  induction xs with
  | nil => exact SameInContext.self []
  | cons x xs ih =>
    rw [Seam.cycleWord,List.flatMap_cons,Sites.cycle,List.flatMap_cons,text_append,Seam.piece,
      j _ List.mem_cons_self]
    exact ((SameInContext.self _).append (h x.1 x.2)).append
      (ih fun _ hx => j _ (List.mem_cons_of_mem _ hx))

theorem Correspond.path (h : P.Correspond S r z) (x : J × Bank) {xs : List (J × Bank)}
    (j : P.Joins S r xs) :
    SameInContext (S.openWord x xs) (text r z (P.path x xs)) := by
  rw [Seam.openWord,Sites.path,text_append]
  exact (h x.1 x.2).append (h.cycle j)

end Sites

namespace Bundle

def cells (B : Bundle J D K E) := B.keys.flatMap (fun j => (B.model j).cells)

structure Cut (B : Bundle J D K E) (A : Layout D K E) (S : Seam J E) : Prop where
  keys : S.keys = B.keys
  installed : ∀ j, (B.model j).Installed A (S.item j)
  chain : ∀ j x, B.model j = .chain x → Small (S.item j)
  lens : ∀ j x, B.model j = .lens x → Lens.CapFree (S.item j).2

def Written (B : Bundle J D K E) (S : Seam J E) (r : D → Option Letter)
    (z : K → Item E) := ∀ j, (B.model j).Written r z (S.item j)

theorem Written.correspond (h : B.Written S r z) : B.sites.Correspond S r z :=
  fun j => (h j).word

theorem Written.cost (h : B.Written S r z) (idx : B.Indexed A q) (keys : S.keys = B.keys) :
    A.realizedCost r z ≤ (S.keys.map (fun j => Item.cost (S.item j))).sum := by
  rw [← idx.cost r z,keys]
  induction B.keys with
  | nil => exact Nat.le_refl _
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h j).price_le ih

theorem unique_cell {f : J → List D} {ks : List J} {j k : J} {d : D}
    (nd : (ks.flatMap f).Nodup) (hj : j ∈ ks) (hk : k ∈ ks)
    (x : d ∈ f j) (y : d ∈ f k) : j = k := by
  induction ks with
  | nil => contradiction
  | cons l ls ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨_,nd',dis⟩ := List.nodup_append.mp nd
    rcases List.mem_cons.mp hj with rfl | hj' <;> rcases List.mem_cons.mp hk with rfl | hk
    · rfl
    · exact (dis d x d (List.mem_flatMap.mpr ⟨_,hk,y⟩) rfl).elim
    · exact (dis d y d (List.mem_flatMap.mpr ⟨_,hj',x⟩) rfl).elim
    · exact ih nd' hj' hk

theorem Cut.frozen (cut : B.Cut A S) (idx : B.Indexed A q) (rows : A.Indexed q) :
    ∃ (z : K → Item E) (s : Requests A.child), Positioned A.child s ∧ Supplies A.child s z ∧
      ∀ j, (B.model j).Eligible z (S.item j) := by
  have one (k : K) : ∃ j, B.model j = .frozen k := by
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp (idx.frozen.mem_iff.mpr (rows.all k))
    refine ⟨j,?_⟩
    cases e : B.model j <;> simp [e,Component.key] at hj ⊢
    exact hj.symm
  obtain ⟨a,ha⟩ := Classical.axiomOfChoice one
  let z k := S.item (a k)
  have pick (k) : ∃ t : (A.child k).Request, Item.realizes (A.child k).family (z k) t ∧
      t.portU = (A.child k).portU ∧ t.portV = (A.child k).portV ∧ t.kind = (A.child k).role := by
    have mem := (cut.installed (a k)).member
    have ports := (cut.installed (a k)).positioned
    rw [ha] at mem ports
    obtain ⟨t,ht,rest⟩ := ports
    exact ⟨t,⟨mem,ht⟩,rest⟩
  obtain ⟨s,hs⟩ := Classical.axiomOfChoice pick
  refine ⟨z,s,fun k => (hs k).2,fun k => (hs k).1,?_⟩
  intro j
  cases e : B.model j with
  | chain x => exact cut.chain _ _ e
  | lens x => exact cut.lens _ _ e
  | frozen k =>
    have nd := idx.frozen.symm.nodup rows.keys
    have eq : j = a k := unique_cell (d:=k) nd (idx.all j) (idx.all _)
      (by simp [e,Component.key]) (by simp [ha,Component.key])
    exact congrArg S.item eq

private theorem combine (idx : B.Indexed A q) (cut : B.Cut A S)
    (el : ∀ j, (B.model j).Eligible z (S.item j)) (r : D → Option Letter) (ks : List J)
    (nd : (ks.flatMap (fun j => (B.model j).cells)).Nodup) :
    ∃ f, (∀ j ∈ ks, (B.model j).Written f z (S.item j)) ∧
      ∀ d ∉ ks.flatMap (fun j => (B.model j).cells), f d = r d := by
  induction ks with
  | nil => exact ⟨r,by simp,fun _ _ => rfl⟩
  | cons j js ih =>
    rw [List.flatMap_cons] at nd
    obtain ⟨hd,nd',dis⟩ := List.nodup_append.mp nd
    obtain ⟨f,wf,rest⟩ := ih nd'
    obtain ⟨g,wg,keep⟩ := Component.compress (idx.ready j) (cut.installed j) (el j) hd f
    refine ⟨g,?_,?_⟩
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | hk
      · exact wg
      apply (wf k hk).transport
      intro d hd
      exact keep _ (fun h => dis _ h _ (List.mem_flatMap.mpr ⟨k,hk,hd⟩) rfl)
    · intro d hd
      rw [List.flatMap_cons,List.mem_append,not_or] at hd
      exact (keep _ hd.1).trans (rest _ hd.2)

theorem compress (idx : B.Indexed A q) (rows : A.Indexed q) (cut : B.Cut A S)
    (nd : B.cells.Nodup) (r : D → Option Letter) :
    ∃ (f : D → Option Letter) (z : K → Item E) (s : Requests A.child),
      Positioned A.child s ∧ Supplies A.child s z ∧ B.Written S f z ∧
      (∀ d ∉ B.cells, f d = r d) ∧
      A.realizedCost f z ≤ (S.keys.map (fun j => Item.cost (S.item j))).sum := by
  obtain ⟨z,s,pos,real,el⟩ := cut.frozen idx rows
  obtain ⟨f,w,keep⟩ := combine idx cut el r _ nd
  have wr : B.Written S f z := fun j => w j (idx.all j)
  exact ⟨f,z,s,pos,real,wr,keep,wr.cost idx cut.keys⟩

end Bundle
end ConvexOrthogonal.Oracle
