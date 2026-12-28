import ConvexOrthogonal.Preliminaries.Counts

/-! §4.1 le:21(a). Evaluate a concatenation using summaries alone.
Compute both linear counts even if a join would fail the test. -/
namespace ConvexOrthogonal
open Letter

structure Counts where
  info : Summary
  tt : Nat
  ff : Nat
  deriving DecidableEq, Repr

namespace Counts
def read (w : Word) : Counts := ⟨summary w, pairs T T w, caps w⟩

def cyclicTT (a : Counts) : Nat := a.tt + joinCount T T a.info.last a.info.first
def cyclicFF (a : Counts) : Nat := a.ff + joinCount F F a.info.last a.info.first

def merge (a b : Counts) : Counts :=
  ⟨⟨a.info.r + b.info.r, a.info.first <|> b.info.first, b.info.last <|> a.info.last⟩,
    a.tt + b.tt + joinCount T T a.info.last b.info.first,
    a.ff + b.ff + joinCount F F a.info.last b.info.first⟩

theorem merge_read (u v : Word) : merge (read u) (read v) = read (u ++ v) := by
  simp [read, merge, summary, caps, pairs_append, List.head?_append, List.getLast?_append]

def recover (t : PathType) (s : Summary) : Counts :=
  let e := (if s.first = some T then (1 : Int) else 0) +
    (if s.last = some T then (1 : Int) else 0)
  if s.first = none then ⟨s,0,0⟩ else
    match t with
    | .I => ⟨s,(s.r - e + 1).toNat,0⟩
    | .O => ⟨s,0,(e - 1 - s.r).toNat⟩

theorem recover_summary (t : PathType) (w : Word) (h : Admissible t w) :
    recover t (summary w) = read w := by
  by_cases hw : w = []
  · subst w; cases t <;> rfl
  have eq := linear_identity w hw
  have hn := h.1
  cases t with
  | I =>
    change caps w = 0 at hn
    simp [recover, read, summary, hw]
    simp [hn]
    apply Eq.trans _ (Int.toNat_natCast _)
    apply congrArg Int.toNat
    rw [eq, hn]
    simp only [Int.ofNat_zero]
    by_cases h₁ : w.head? = some T <;> by_cases h₂ : w.getLast? = some T <;>
      simp [h₁, h₂] <;> omega
  | O =>
    change pairs T T w = 0 at hn
    simp [recover, read, summary, hw]
    simp [hn]
    apply Eq.trans _ (Int.toNat_natCast _)
    apply congrArg Int.toNat
    rw [eq, hn]
    simp only [Int.ofNat_zero]
    by_cases h₁ : w.head? = some T <;> by_cases h₂ : w.getLast? = some T <;>
      simp [h₁, h₂] <;> omega

def evaluate (t : PathType) (xs : List Summary) : Counts :=
  xs.foldr (fun s a => merge (recover t s) a) (read [])

/-- le:21(a). Every component, including the empty ones, is used exactly once. -/
theorem le_21a (t : PathType) (ws : List Word) (h : ∀ w ∈ ws, Admissible t w) :
    evaluate t (ws.map summary) = read ws.flatten := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    change merge (recover t (summary w)) (evaluate t (ws.map summary)) = _
    rw [recover_summary t w (h w (by simp)), ih (fun x hx => h x (by simp [hx])), merge_read]
    rfl

theorem tests (t : PathType) (ws : List Word) (h : ∀ w ∈ ws, Admissible t w) :
    let a := evaluate t (ws.map summary)
    a.info = summary ws.flatten ∧
    (a.ff = 0 ↔ NoPair F ws.flatten) ∧ (a.tt = 0 ↔ NoPair T ws.flatten) ∧
    (a.cyclicFF = 0 ↔ CyclicNoPair F ws.flatten) ∧
    (a.cyclicTT = 0 ↔ CyclicNoPair T ws.flatten) ∧
    a.ff = caps ws.flatten ∧ a.cyclicFF = cyclicCaps ws.flatten := by
  rw [le_21a t ws h]
  exact ⟨rfl,Iff.rfl,Iff.rfl,Iff.rfl,Iff.rfl,rfl,rfl⟩

end Counts
end ConvexOrthogonal
