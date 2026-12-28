import ConvexOrthogonal.GeneralBiconnected.OracleChainShape
import ConvexOrthogonal.GeneralBiconnected.OracleSeam

/-! §5.3, le:compatible-R-oracle. Match an ordered row of genuine child
boundaries with its expansion into layout positions. Frozen children use
their two actual restored words. A chain or a lens uses precisely the
named cells on the chosen bank. The first open-path piece has no entering
sector. Every other piece has one, including the first cyclic piece. -/

namespace ConvexOrthogonal
namespace PartialShape.SameInContext
variable {x y u v : Word}

theorem self (x : Word) : SameInContext x x := fun _ _ => rfl

theorem flip (h : SameInContext x y) : SameInContext y x := fun _ _ => (h _ _).symm

theorem append (h : SameInContext x y) (k : SameInContext u v) :
    SameInContext (x ++ u) (y ++ v) := by
  intro i j
  simpa only [List.append_assoc] using (h i (u ++ j)).trans
    (by simpa only [List.append_assoc] using k (i ++ y) j :
      Counts.read (i ++ y ++ (u ++ j)) = Counts.read (i ++ y ++ (v ++ j)))

end PartialShape.SameInContext

namespace Oracle
open PartialShape LensCells
variable {D F E K : Type}

inductive Material (D F : Type) where
  | frozen (key : F)
  | chain (c : ChainCells D)
  | lens (c : LensCells D)

namespace Material

def slots : Material D F → Bank → List (Atom D F)
  | .frozen f,b => [.inr (f,b)]
  | .chain c,.left => c.left.map Sum.inl
  | .chain c,.right => c.right.map Sum.inl
  | .lens c,.left => c.left.map Sum.inl
  | .lens c,.right => c.right.map Sum.inl

/-- Witnesses used for each kind of restoration. For lenses, the transfer
relation is supplied by the offset theorem. Chains keep the exact words. -/
inductive Restored (r : D → Option Letter) (z : F → Item E) :
    Material D F → Item E → Prop where
  | frozen (f) : Restored r z (.frozen f) (z f)
  | chain {i : Item E} {c : ChainCells D}
      (hl : i.2.L = read r c.left) (hr : i.2.R = read r c.right) :
      Restored r z (.chain c) i
  | lens {G : Plane E} {p : PartialShape G} {c : LensCells D}
      {u v u' v' : PoleSpec (Dart E)} {s : State u v}
      {a : PortRecord u'} {b : PortRecord v'}
      (transfer : Lens.Embedding.Transfer p s (read r c.left) (read r c.right) a b) :
      Restored r z (.lens c) ⟨G,p⟩

end Material

def text (r : D → Option Letter) (z : F → Item E) (ds : List (Atom D F)) :=
  (ds.map (fragment r (actual z))).flatten

theorem text_append (r : D → Option Letter) (z : F → Item E) (a b : List (Atom D F)) :
    text r z (a ++ b) = text r z a ++ text r z b := by simp [text]

theorem text_slots (r : D → Option Letter) (z : F → Item E) (ds : List D) :
    text r z (ds.map Sum.inl) = read r ds := by simp [text,LensCells.read,fragment,Function.comp_def]

theorem Material.Restored.word {r : D → Option Letter} {z : F → Item E}
    {m : Material D F} {i : Item E} (h : m.Restored r z i) (b : Bank) :
    SameInContext (side i b) (text r z (m.slots b)) := by
  cases h with
  | frozen f => simp [Material.slots,text,fragment,actual,SameInContext.self]
  | chain hl hr =>
    cases b
    · rw [Material.slots,text_slots,side,hl]; exact SameInContext.self _
    · rw [Material.slots,text_slots,side,hr]; exact SameInContext.self _
  | lens tr =>
    cases b
    · rw [Material.slots,text_slots]; exact tr.2.2.1
    · rw [Material.slots,text_slots]; exact tr.2.2.2

structure Sites (K D F : Type) where
  child : K → Material D F
  before : K × Bank → D

namespace Sites
variable {S : Seam K E} {P : Sites K D F} {r : D → Option Letter} {z : F → Item E}

def block (P : Sites K D F) (x : K × Bank) := (P.child x.1).slots x.2
def entry (P : Sites K D F) (x : K × Bank) := Sum.inl (P.before x) :: P.block x
def cycle (P : Sites K D F) (xs : List (K × Bank)) := xs.flatMap P.entry
def path (P : Sites K D F) (x : K × Bank) (xs : List (K × Bank)) := P.block x ++ P.cycle xs

def Real (P : Sites K D F) (S : Seam K E) (r : D → Option Letter) (z : F → Item E) :=
  ∀ k, (P.child k).Restored r z (S.item k)

def Joins (P : Sites K D F) (S : Seam K E) (r : D → Option Letter) (xs : List (K × Bank)) :=
  ∀ x ∈ xs, S.join x = r (P.before x)

theorem Real.piece (h : P.Real S r z) {x : K × Bank}
    (j : S.join x = r (P.before x)) :
    SameInContext (S.piece x) (text r z (P.entry x)) := by
  rw [Seam.piece,j,entry]
  exact (SameInContext.self _).append ((h x.1).word x.2)

theorem Real.cycle (h : P.Real S r z) {xs : List (K × Bank)}
    (j : P.Joins S r xs) :
    SameInContext (S.cycleWord xs) (text r z (P.cycle xs)) := by
  induction xs with
  | nil => exact SameInContext.self []
  | cons x xs ih =>
    rw [Seam.cycleWord,List.flatMap_cons,Sites.cycle,List.flatMap_cons,text_append]
    exact (h.piece (j x List.mem_cons_self)).append
      (ih fun _ hx => j _ (List.mem_cons_of_mem _ hx))

theorem Real.path (h : P.Real S r z) (x : K × Bank) {xs : List (K × Bank)}
    (j : P.Joins S r xs) :
    SameInContext (S.openWord x xs) (text r z (P.path x xs)) := by
  rw [Seam.openWord,Sites.path,text_append]
  exact ((h x.1).word x.2).append (h.cycle j)

end Sites
end Oracle
end ConvexOrthogonal
