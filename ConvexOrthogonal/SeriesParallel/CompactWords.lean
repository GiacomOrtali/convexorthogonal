import ConvexOrthogonal.SeriesParallel.CompactWinner
import ConvexOrthogonal.SeriesParallel.CompactTrace

/-!
§4.5 le:23, co:closure. Selecting actual bend words at the leaves
and root, and the complementary state at the closing edge.
-/
namespace ConvexOrthogonal.SPQR.Meter
open Plane.Removal Table
variable {n : Nat}

def wordScan (p : Word → Prop) [DecidablePred p] :=
  Run.seek (fun w => (Run.pure (if p w then some 0 else none)).pay .test) 0 (Chain.words 7)

theorem wordScan_out (p : Word → Prop) [DecidablePred p]
    (h : ∃ w ∈ Chain.words 7, p w) :
    (wordScan p).out = some (Recover.pick (Chain.words 7) p h).val := by
  have aux (ws : List Word) (m : ∃ w ∈ ws, p w) :
      (Run.seek (fun w => (Run.pure (if p w then some 0 else none)).pay .test) 0 ws).out =
        some (Recover.pick ws p m).val := by
    induction ws with
    | nil => simp at m
    | cons w ws ih =>
      rw [Run.seek,Run.bind_out,Run.pay_out,Run.pay_out,Run.pure_out,Recover.pick]
      by_cases hw : p w
      · simp [hw]
      · simp only [hw,ite_false,dite_false,reduceCtorEq]
        apply ih
  exact aux _ h

theorem wordScan_bound (p : Word → Prop) [DecidablePred p] :
    (wordScan p).Limited (255*(1+1)) := by
  have sz : (Chain.words 7).length ≤ 255 := by have := Chain.words_count 7; omega
  exact Run.limited_seek (fun _ _ => (Run.free _).pay .test) sz

variable {E : Type} {u v : PoleSpec (Dart E)}

def edgeScan (d : Dart E) (x : Key) (n : Nat) :=
  (wordScan (fun w => Chain.Bounded 4 .O w ∧
    (summary w,summary (bar w)) = x ∧ w.length = n)).map
      (Option.map (fun w => if d.2 then bar w else w))

theorem edgeScan_out (d : Dart E) (x : Key) (h : edgeLookup x = some n) :
    (edgeScan d x n).out = some (edgeBack d x h).val := by
  have m : ∃ w ∈ Chain.words 7, Chain.Bounded 4 .O w ∧
      (summary w,summary (bar w)) = x ∧ w.length = n := by
    obtain ⟨w,hw,v⟩ := Recover.memBest h
    split at v
    next ok => exact ⟨w,hw,ok.1,ok.2,Option.some.inj v⟩
    next => contradiction
  rw [edgeScan,Run.map_out,wordScan_out _ m]
  rfl

theorem edgeScan_bound (d : Dart E) (x : Key) (n : Nat) :
    (edgeScan d x n).Limited (255*(1+1)) := (wordScan_bound _).map _

variable [DecidableEq E]

def projectScan (C : Rows u v) (a : Split) (x : Key) (n : Nat) :=
  (Run.seek (fun q => Run.attempt ((Run.pure (allowed false a x q)).pay .test)
    (fun _ => read C q)) n (Enumeration.all u v)).pay .enumerate

theorem projectScan_out (C : Rows u v) (a : Split) (x : Key)
    (h : project false (Rows.read C) a x = some n) :
    (projectScan C a x n).out = some (projectBack (Rows.read C) a x h).val := by
  rw [projectScan,Run.pay_out]
  exact Run.seek_argmin _ (fun q => if allowed false a x q then Rows.read C q else none)
    (fun q => by simp) _ h

def projectScanLimit := StateCode.bound * (1+readLimit+1) + 1

theorem projectScan_bound {C : Rows u v} (h : C.length ≤ StateCode.bound)
    (a : Split) (x : Key) (n : Nat) :
    (projectScan C a x n).Limited projectScanLimit := by
  unfold projectScan projectScanLimit
  apply Run.Limited.pay
  apply Run.limited_seek _ (Enumeration.length_bound ..)
  intro q _
  exact ((Run.free _).pay .test).attempt (read_bound h q)

end ConvexOrthogonal.SPQR.Meter
