import ConvexOrthogonal.GeneralBiconnected.Lens
import ConvexOrthogonal.SeriesParallel.ChainCost

/-! §5.2 `le:intrinsic-lens`, the local moves at a degree-one pole.
The path is a chain with separate bend words and vertex angles. Reading
from the pole towards the branch uses the first traversal of the chain.
The outside contexts on either side are arbitrary words. -/

namespace ConvexOrthogonal.Lens
open Letter Chain Chain.Assignment

/-- Delete the first turn seen from u. On reaching a turning vertex before
any bend, flatten both of its sectors instead. -/
def removeTurn : Assignment → Assignment
  | .last bends => .last bends.tail
  | .step [] none none rest => .step [] none none (removeTurn rest)
  | .step [] _ _ rest => .step [] none none rest
  | .step (_ :: bends) x y rest => .step bends x y rest

theorem removeTurn_spec (p : Assignment) (hp : p.Valid) :
    (removeTurn p).Valid ∧ (removeTurn p).vertices = p.vertices ∧
    (removeTurn p).cost ≤ p.cost ∧ (removeTurn p).left = p.left.tail := by
  induction p with
  | last bends => simp [removeTurn, Valid, vertices, cost, left]
  | step bends x y p ih =>
    obtain ⟨he, hv⟩ := hp
    obtain ⟨hi, hn, hc, hl⟩ := ih hv
    subst_vars
    cases bends with
    | cons b bends =>
      simp only [removeTurn, Valid, he, hv, vertices, cost, left, List.length_cons,
        List.cons_append, List.tail_cons, and_self, true_and, and_true]
      omega
    | nil =>
      rw [(sector_iff _ _).mp he]
      cases x <;> simp [removeTurn, Valid, sector_iff, hi, hv, hn, hc, hl, vertices, cost, left]

/-- At the branch, a and b are the two sectors adjacent to the path.
Other sectors are unchanged, so their total is represented by the residual. -/
structure Branch where
  path : Assignment
  a : Option Letter
  b : Option Letter
  valid : path.Valid
  room : sectorSize a + sectorSize b < 4

namespace Branch

def incoming (p : Branch) := p.a.toList ++ p.path.right
def outgoing (p : Branch) := p.path.left ++ p.b.toList

def SameLocalData (p q : Branch) : Prop :=
  q.path.vertices = p.path.vertices ∧
  sectorSize q.a + sectorSize q.b = sectorSize p.a + sectorSize p.b ∧
  q.path.cost ≤ p.path.cost

theorem stem (p : Branch) (i o : Word) :
    HasStem (i ++ p.incoming) (p.outgoing ++ o) := by
  refine ⟨i, o, p.path.left, p.a, p.b, p.room, ?_, rfl⟩
  simp [incoming, right_eq p.valid]

def Change (L R L' R' : Word) : Prop :=
  L = L' ++ [T] ∧ (R = F :: R' ∨ R' = T :: R)

/-- For either move, the two outside words change in exactly the stated way.
The first turn is a bend or a vertex turn. If neither exists, the branch
sectors are forced to be a right angle and a flat angle and can be exchanged. -/
theorem move (p : Branch) (i o : Word) (_hl : (i ++ p.incoming).getLast? = some T)
    (hr : (p.outgoing ++ o).head? = some F) :
    ∃ q : Branch, p.SameLocalData q ∧
      Change (i ++ p.incoming) (p.outgoing ++ o) (i ++ q.incoming) (q.outgoing ++ o) := by
  cases hpath : p.path.left with
  | cons x xs =>
    have hx : x = F := by simpa [outgoing, hpath] using hr
    subst x
    obtain ⟨hv, hn, hc, hw⟩ := removeTurn_spec p.path p.valid
    let q : Branch := ⟨removeTurn p.path, p.a, p.b, hv, p.room⟩
    refine ⟨q, ⟨hn, rfl, hc⟩, ?_, .inl ?_⟩
    · simp [incoming, q, right_eq p.valid, right_eq hv, hw, hpath, bar, Letter.flip]
    · simp [outgoing, q, hw, hpath]
  | nil =>
    have hb : p.b = none := by
      cases h : p.b with
      | none => rfl
      | some x =>
        have hx : x = F := by simpa [outgoing, hpath, h] using hr
        subst x
        have hroom := p.room
        rw [h] at hroom
        have hs : sectorSize (some F) = 3 := rfl
        have := sectorSize_bounds p.a
        omega
    have ha : p.a = some T := by
      have hroom := p.room
      rw [hb] at hroom
      have hflat : sectorSize none = 2 := rfl
      unfold sectorSize at hroom hflat
      have := rot_upper' p.a
      exact this (by omega)
    let q : Branch := ⟨p.path, p.b, p.a, p.valid, by rw [Int.add_comm]; exact p.room⟩
    refine ⟨q, ⟨rfl, Int.add_comm _ _, Nat.le_refl _⟩, ?_, .inr ?_⟩
    · simp [q, incoming, ha, hb, right_eq p.valid, hpath, bar]
    · simp [q, outgoing, ha, hb, hpath]
where
  rot_upper' (x : Option Letter) (h : 1 ≤ entryRot x) : x = some T := by
    revert h
    match x with | none | some .T | some .F => decide

theorem Change.spec {L R L' R' : Word} (h : Change L R L' R')
    (hl : NoPair F L) (hr : NoPair F R) :
    NoPair F L' ∧ NoPair F R' ∧ rot L' = rot L - 1 ∧ rot R' = rot R + 1 ∧
    rot L' + rot R' = rot L + rot R := by
  obtain ⟨rfl, hg⟩ := h
  have hn := ((noPair_append _ _ _).mp hl).1
  rcases hg with rfl | rfl
  · have hm := ((noPair_cons _ _ _).mp hr).1
    simp [hn, hm, Letter.val]
    omega
  · simp [hn, hr, noPair_cons, Letter.val]
    omega

end Branch
end ConvexOrthogonal.Lens

