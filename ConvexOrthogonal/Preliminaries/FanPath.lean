import ConvexOrthogonal.Preliminaries.Expansions

/-! §2 de:5. Replace each node by a nonempty path. Each original
edge joins two prescribed attachment points. The path lengths
and attachment points need not yet come from skeleton cycles. -/
namespace ConvexOrthogonal.SPQR
variable {N : Type}

structure Fan (N : Type) where
  extra : N → Nat
  place : ∀ i : N, N → Fin (extra i + 1)

namespace Fan
variable (F : Fan N) (T : Tree N)

abbrev Node (F : Fan N) := Σ i : N, Fin (F.extra i + 1)

def first (i : N) : F.Node := ⟨i,0⟩
def atEdge (i j : N) : F.Node := ⟨i,F.place i j⟩
def atPos (i : N) (k : Nat) (h : k ≤ F.extra i) : F.Node := ⟨i,⟨k,Nat.lt_succ_of_le h⟩⟩

inductive Adj (F : Fan N) (T : Tree N) : F.Node → F.Node → Prop where
  | along (i : N) (k l : Fin (F.extra i + 1)) (h : k.val+1 = l.val ∨ l.val+1 = k.val) :
      Adj F T ⟨i,k⟩ ⟨i,l⟩
  | across (i j : N) (h : T.adj i j) : Adj F T (F.atEdge i j) (F.atEdge j i)

variable {F T}

theorem Adj.reverse {a b : F.Node} (h : F.Adj T a b) : F.Adj T b a := by
  cases h with
  | along i k l e => exact .along i l k e.symm
  | across i j e => exact .across j i (T.symm e)

theorem join {x y z : F.Node} (h : Reach (F.Adj T) x y) (k : Reach (F.Adj T) y z) :
    Reach (F.Adj T) x z := by
  induction k with
  | start => exact h
  | step _ e ih => exact .step ih e

variable (F T)

theorem run (i : N) (k l : Fin (F.extra i + 1)) :
    Reach (F.Adj T) ⟨i,k⟩ ⟨i,l⟩ := by
  by_cases le : k.val ≤ l.val
  · obtain ⟨l,h⟩ := l
    induction l with
    | zero =>
      change k.val ≤ 0 at le
      have : k = ⟨0,h⟩ := Fin.ext (Nat.eq_zero_of_le_zero le)
      rw [this]
      exact .start
    | succ l ih =>
      change k.val ≤ l+1 at le
      by_cases endpt : k.val = l+1
      · have : k = ⟨l+1,h⟩ := Fin.ext endpt
        rw [this]
        exact .start
      have g : l < F.extra i + 1 := by omega
      exact .step (ih g (by change k.val ≤ l; omega)) (.along i ⟨l,g⟩ _ (.inl rfl))
  · obtain ⟨k,h⟩ := k
    induction k with
    | zero => change ¬0 ≤ l.val at le; omega
    | succ k ih =>
      change ¬ k+1 ≤ l.val at le
      have g : k < F.extra i + 1 := by omega
      have step : F.Adj T ⟨i,⟨k+1,h⟩⟩ ⟨i,⟨k,g⟩⟩ := .along i _ _ (.inr rfl)
      by_cases eq : k = l.val
      · have : l = ⟨k,g⟩ := Fin.ext eq.symm
        rw [this]
        exact .step .start step
      have path := ih g (by change ¬k ≤ l.val; omega)
      exact join (.step .start step) path

theorem connected (x y : F.Node) : Reach (F.Adj T) x y := by
  obtain ⟨i,k⟩ := x
  obtain ⟨j,l⟩ := y
  induction T.connected i j with
  | start => exact F.run T i k l
  | @step u v _ e ih =>
    have prev := Reach.step (ih (F.place u v)) (Adj.across u v e)
    have path := F.run T v (F.place v u) l
    exact join prev path

end Fan
end ConvexOrthogonal.SPQR
