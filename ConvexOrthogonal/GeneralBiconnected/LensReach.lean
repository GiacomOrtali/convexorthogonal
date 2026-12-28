import ConvexOrthogonal.GeneralBiconnected.LensMoves
import ConvexOrthogonal.GeneralBiconnected.Tables

/-!
§5.2 `le:intrinsic-lens`, row (1,1).

The model has two disjoint degree-two paths, one at each pole, their two
sectors at each branch, and arbitrary intervening words X,Y. The latter
are kept fixed up to reflection. The cost counted here is exactly the sum
of the bend costs of the two paths. A fixed extra cost on the rest of the
child therefore makes no difference to the comparisons.

The result below is a non-increasing-cost construction at *every* finite
threshold, not an assumption of closure under local moves. Its application
to whole graphs still requires the decomposition into these paths, an
embedding-level reflection and a proof that the unchanged remainder and
internal faces can be reattached using the angle sums. This module does
not assert the existence of geometric drawings for arbitrary core words.
-/
namespace ConvexOrthogonal.Lens
open Letter Chain Chain.Assignment

theorem reverse_test {w : Word} (h : NoPair F w) : NoPair F w.reverse := by
  induction w with
  | nil => exact h
  | cons x w ih =>
    obtain ⟨hw, hj⟩ := (noPair_cons _ _ _).mp h
    rw [List.reverse_cons, noPair_append]
    refine ⟨ih hw, by simp [NoPair, pairs, joinCount], ?_⟩
    simp only [List.getLast?_reverse, List.head?_cons, ne_eq, Option.some.injEq]
    exact fun hf hx => hj hx hf

def reflectPath : Assignment → Assignment
  | .last bends => .last (bends.map Letter.flip)
  | .step bends x y rest => .step (bends.map Letter.flip) y x (reflectPath rest)

theorem reflectPath_spec {p : Assignment} (h : p.Valid) :
    (reflectPath p).Valid ∧ (reflectPath p).vertices = p.vertices ∧
    (reflectPath p).cost = p.cost ∧ (reflectPath p).left = p.right.reverse ∧
    (reflectPath p).right = p.left.reverse := by
  induction p with
  | last bends =>
    simp [reflectPath, Valid, vertices, cost, right, left, bar, Function.comp_def,
      ← List.map_reverse]
  | step bends x y rest ih =>
    obtain ⟨hxy, hr⟩ := h
    obtain ⟨hv, hn, hc, hl, hr'⟩ := ih hr
    have hxy' : sectorSize y + sectorSize x = 4 := (Int.add_comm _ _).trans hxy
    simp [reflectPath, Valid, hxy', hv, vertices, hn, cost, hc, left, right, hl, hr',
      bar, Function.comp_def, List.append_assoc, ← List.map_reverse]
    cases x <;> cases y <;> exact ⟨rfl, rfl⟩

def Branch.reflect (p : Branch) : Branch :=
  ⟨reflectPath p.path, p.b, p.a, (reflectPath_spec p.valid).1, by rw [Int.add_comm]; exact p.room⟩

private theorem option_reverse (x : Option Letter) : x.toList.reverse = x.toList := by
  cases x <;> rfl

theorem Branch.reflect_words (p : Branch) :
    p.reflect.incoming = p.outgoing.reverse ∧ p.reflect.outgoing = p.incoming.reverse := by
  obtain ⟨_, _, _, hl, hr⟩ := reflectPath_spec p.valid
  simp [reflect, incoming, outgoing, hl, hr, option_reverse]

/-- At each pole, the path and the two adjacent sectors form a branch. -/
structure Assembly where
  U : Branch
  V : Branch
  X : Word
  Y : Word

namespace Assembly

def L (a : Assembly) := a.V.outgoing ++ a.X ++ a.U.incoming
def R (a : Assembly) := a.U.outgoing ++ (a.Y ++ a.V.incoming)
def labels (a : Assembly) := (summary a.L, summary a.R)
def cost (a : Assembly) := a.U.path.cost + a.V.path.cost

/-- Two degree-one poles each subtract two units from the outer walk. -/
def Valid (a : Assembly) : Prop := NoPair F a.L ∧ NoPair F a.R ∧ rot a.L + rot a.R = 0

def SameBranch (p q : Branch) : Prop := q.path.vertices = p.path.vertices ∧
  sectorSize q.a + sectorSize q.b = sectorSize p.a + sectorSize p.b

def SameShape (base a : Assembly) : Prop :=
  SameBranch base.U a.U ∧ SameBranch base.V a.V ∧
  ((a.X = base.X ∧ a.Y = base.Y) ∨ (a.X = base.Y.reverse ∧ a.Y = base.X.reverse))

def reflect (a : Assembly) : Assembly :=
  ⟨a.U.reflect, a.V.reflect, a.Y.reverse, a.X.reverse⟩

theorem reflect_words (a : Assembly) :
    a.reflect.L = a.R.reverse ∧ a.reflect.R = a.L.reverse := by
  simp [reflect, L, R, a.U.reflect_words.1, a.U.reflect_words.2, a.V.reflect_words.1,
    a.V.reflect_words.2, List.append_assoc]

theorem reflect_valid {a : Assembly} (h : a.Valid) : a.reflect.Valid := by
  obtain ⟨hl, hr, rot⟩ := h
  rw [Valid, a.reflect_words.1, a.reflect_words.2, rot_reverse, rot_reverse]
  exact ⟨reverse_test hr, reverse_test hl, (Int.add_comm _ _).trans rot⟩

theorem reflect_cost (a : Assembly) : a.reflect.cost = a.cost := by
  simp [cost, reflect, Branch.reflect, (reflectPath_spec a.U.valid).2.2.1,
    (reflectPath_spec a.V.valid).2.2.1]

theorem SameBranch.reflect {p q : Branch} (h : SameBranch p q) : SameBranch p q.reflect :=
  ⟨(reflectPath_spec q.valid).2.1.trans h.1, (Int.add_comm _ _).trans h.2⟩

theorem SameShape.reflect {base a : Assembly} (h : base.SameShape a) :
    base.SameShape a.reflect := by
  obtain ⟨hu, hv, hc⟩ := h
  refine ⟨hu.reflect, hv.reflect, ?_⟩
  rcases hc with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact .inr ⟨congrArg List.reverse hy, congrArg List.reverse hx⟩
  · left; simp [Assembly.reflect, hx, hy]

abbrev Labels := Summary × Summary

def rev (s : Summary) : Summary := ⟨s.r, s.last, s.first⟩
def mirror (s : Labels) : Labels := (rev s.2, rev s.1)

theorem reflect_labels (a : Assembly) : a.reflect.labels = mirror a.labels := by
  simp [labels, mirror, rev, summary, a.reflect_words.1, a.reflect_words.2]

/-- Fixed outside data and an arbitrary bound on the number of bends in the arms. -/
def Attains (base : Assembly) (budget : Nat) (s : Labels) : Prop :=
  ∃ a : Assembly, base.SameShape a ∧ a.Valid ∧ a.cost ≤ budget ∧ a.labels = s

variable {base : Assembly} {budget : Nat} {s : Labels}

theorem Attains.mirrored (h : base.Attains budget s) : base.Attains budget (mirror s) := by
  obtain ⟨a, ha, hv, hc, rfl⟩ := h
  exact ⟨a.reflect, ha.reflect, reflect_valid hv, by rw [reflect_cost]; exact hc, a.reflect_labels⟩

/-- The non-increasing move from (T,F) or (FT,FT) increases R's rotation by
one and prevents F from being its new first letter, even when R becomes empty. -/
theorem Attains.shift (h : base.Attains budget s) (hl : s.1.last = some T)
    (hr : s.2.first = some F) :
    ∃ t, base.Attains budget t ∧ t.1.r = s.1.r - 1 ∧ t.2.first ≠ some F := by
  obtain ⟨a, ⟨hu, hv, hxy⟩, ⟨hnl, hnr, he⟩, hc, rfl⟩ := h
  obtain ⟨p, ⟨hnum, hsec, hcost⟩, hm⟩ := a.U.move (a.V.outgoing ++ a.X)
    (a.Y ++ a.V.incoming) hl hr
  let b := {a with U := p}
  change Branch.Change a.L a.R b.L b.R at hm
  obtain ⟨hnl', hnr', hrot, _, hsum⟩ := hm.spec hnl hnr
  have hs : SameBranch base.U b.U := ⟨hnum.trans hu.1, hsec.trans hu.2⟩
  have hb : b.cost ≤ budget := Nat.le_trans (Nat.add_le_add_right hcost _) hc
  refine ⟨b.labels, ⟨b, ⟨hs, hv, hxy⟩, ⟨hnl', hnr', hsum.trans he⟩, hb, rfl⟩, hrot, ?_⟩
  change b.R.head? ≠ some F
  rcases hm.2 with hm | hm
  · rw [hm] at hnr
    exact ((noPair_cons _ _ _).mp hnr).2 rfl
  · rw [hm]; simp

/-- The interface conditions at the two particular poles. -/
structure Ports {D : Type} (u v : PoleSpec D) where
  left : PortRecord u
  right : PortRecord v
  du : u.inside.length = 1
  dv : v.inside.length = 1
  outU : 2 ≤ u.outside.length
  outV : 2 ≤ v.outside.length

variable {D : Type} {u v : PoleSpec D} (f : Ports u v)
include f

theorem Attains.mem (h : base.Attains budget s) : s ∈ listed 1 1 := by
  obtain ⟨a, _, ⟨hl, hr, he⟩, _, rfl⟩ := h
  let q : State u v := {
    portU := f.left
    portV := f.right
    kind := .II
    L := summary a.L
    R := summary a.R
    realL := ⟨a.L, ⟨hl, by intro h; contradiction⟩, rfl⟩
    realR := ⟨a.R, ⟨hr, by intro h; contradiction⟩, rfl⟩
    balance := by
      rw [f.left.alpha_of_single f.du, f.right.alpha_of_single f.dv]
      simp only [summary]
      omega }
  have hu : HasStem a.L a.R := a.U.stem (a.V.outgoing ++ a.X) (a.Y ++ a.V.incoming)
  have hv : HasStem a.R a.L := by
    simpa only [L, R, List.append_assoc] using
      a.V.stem (a.U.outgoing ++ a.Y) (a.X ++ a.U.incoming)
  have h := (necessary q a.L a.R f.outU f.outV (fun _ => hu) (fun _ => hv)
      hl hr rfl rfl).2.2.2.2.2.2
  rw [f.du, f.dv] at h
  exact h

private abbrev A : Labels := (summary [T], summary [F])
private abbrev B : Labels := (summary [F], summary [T])
private abbrev C : Labels := (summary [T,F], summary [T,F])
private abbrev E : Labels := (summary [F,T], summary [F,T])

private theorem from_A (h : base.Attains budget A) : base.Attains budget C := by
  obtain ⟨t, ht, hr, hf⟩ := h.shift rfl rfl
  have hm := Attains.mem f ht
  have he : t = C := by
    simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> revert hr hf <;> decide
  exact he ▸ ht

private theorem from_E (h : base.Attains budget E) : base.Attains budget B := by
  obtain ⟨t, ht, hr, hf⟩ := h.shift rfl rfl
  have hm := Attains.mem f ht
  have he : t = B := by
    simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> revert hr hf <;> decide
  exact he ▸ ht

/-- Construct the requested pair at the same or lower cost, for each of the
four possible pairs, on the same core up to a reflection. -/
theorem reach (h : base.Attains budget s) {t : Labels} (ht : t ∈ listed 1 1) :
    base.Attains budget t := by
  have hm := Attains.mem f h
  simp only [listed, List.mem_cons, List.not_mem_nil, or_false] at hm ht
  have ha : base.Attains budget A := by
    rcases hm with rfl | rfl | rfl | rfl
    · exact h
    · exact h.mirrored
    · exact (from_E f h.mirrored).mirrored
    · exact (from_E f h).mirrored
  rcases ht with rfl | rfl | rfl | rfl
  · exact ha
  · exact ha.mirrored
  · exact from_A f ha
  · exact (from_A f ha).mirrored

/-- Minimum over exact costs, allowing an infeasible label pair. -/
noncomputable def best (base : Assembly) (s : Labels) : Table.Cost :=
  Table.minimum (fun n => ∃ a : Assembly,
    base.SameShape a ∧ a.Valid ∧ a.cost = n ∧ a.labels = s)

omit f in
theorem best_iff : Table.Below (base.best s) budget ↔ base.Attains budget s := by
  rw [best, Table.minimum_below]
  constructor
  · rintro ⟨_, ⟨a, ha, hv, rfl, hs⟩, hc⟩
    exact ⟨a, ha, hv, hc, hs⟩
  · rintro ⟨a, ha, hv, hc, hs⟩
    exact ⟨a.cost, ⟨a, ha, hv, rfl, hs⟩, hc⟩

/-- Equality of the local minimum costs, including infinity. -/
theorem equal_min {t : Labels} (hs : s ∈ listed 1 1) (ht : t ∈ listed 1 1) :
    base.best s = base.best t := by
  apply Table.ext
  intro n
  rw [best_iff, best_iff]
  exact ⟨fun h => reach f h ht, fun h => reach f h hs⟩

end Assembly
end ConvexOrthogonal.Lens

