import ConvexOrthogonal.GeneralBiconnected.OracleBudget
import ConvexOrthogonal.GeneralBiconnected.ChainGadget
import ConvexOrthogonal.GeneralBiconnected.OracleLens

/-! §5.3, le:compatible-R-oracle. The six degree-two slots of a
non-frozen chain in a layout, ordered as traversed on L. From sector
sums on the actual named slot pairs, derive the opposite boundary word
and the exact number of charged turns of the restored chain. -/

namespace ConvexOrthogonal.Oracle
open Chain Chain.Assignment LensCells
variable {D K E : Type}

structure ChainCells (D : Type) where
  pairs : List (D × D)
  six : pairs.length = 6

namespace ChainCells

def left (c : ChainCells D) := c.pairs.map Prod.fst
def right (c : ChainCells D) := (c.pairs.map Prod.snd).reverse
def paid (c : ChainCells D) (n : Nat) := c.pairs.drop n

/-- A chain contributes a consecutive linear factor on either open
boundary, or a cyclic factor of an internal row. -/
def OnRow (A : Layout D K E) {u v : PoleSpec (Dart E)} (q : State u v)
    (ds : List D) (t : PathType) : Prop :=
  (t = q.kind.left ∧ List.IsInfix (ds.map Sum.inl) A.left) ∨
  (t = q.kind.right ∧ List.IsInfix (ds.map Sum.inl) A.right) ∨
  (t = .I ∧ ∃ zs ∈ A.inner, CyclicFactor (ds.map Sum.inl) zs)

def Located (c : ChainCells D) (A : Layout D K E) : Prop :=
  ∀ p ∈ c.pairs, [p.1,p.2] ∈ A.vertices

def Balanced (c : ChainCells D) (r : D → Option Letter) : Prop :=
  ∀ p ∈ c.pairs, SectorSum [p.1,p.2] r

variable {c : ChainCells D} {A : Layout D K E} {r : D → Option Letter} {W : Words K}
  {u v : PoleSpec (Dart E)} {q : State u v} {t : PathType} {ds : List D}

theorem OnRow.bounded (h : OnRow A q ds t) (ok : A.Checks q r W) (idx : A.Indexed q) :
    Bounded 3 t (read r ds) := by
  have sub {zs : List (Atom D K)} (f : List.IsInfix (ds.map Sum.inl) zs) :
      List.IsInfix (read r ds) ((zs.map (fragment r W)).flatten) := by
    obtain ⟨i,j,e⟩ := f
    refine ⟨(i.map (fragment r W)).flatten,(j.map (fragment r W)).flatten,?_⟩
    rw [← e]
    simp [LensCells.read,fragment,Function.comp_def]
  have keep {z : Word} {k} (hz : Bounded 3 k z) (hi : List.IsInfix (read r ds) z) :
      Bounded 3 k (read r ds) :=
    ⟨hz.1.infix_of hi,fun e => Nat.le_trans (caps_infix_le hi) (hz.2 e)⟩
  rcases h with ⟨rfl,hl⟩ | ⟨rfl,hr⟩ | ⟨rfl,zs,hz,i,j,rfl,hin⟩
  · exact keep (ok.sides idx).1 (sub hl)
  · exact keep (ok.sides idx).2.1 (sub hr)
  · have hf : CyclicNoPair .F (((i ++ j).map (fragment r W)).flatten) := (ok.inner hz).2
    rw [List.map_append,List.flatten_append,cyclicNoPair_rotate] at hf
    have hh := sub hin
    rw [List.map_append,List.flatten_append] at hh
    exact ⟨⟨noPair_infix hh ((cyclicNoPair_iff _ _).mp hf).1,by simp⟩,by simp⟩

theorem Located.balanced (h : c.Located A) (ok : A.Checks q r W) : c.Balanced r :=
  fun p hp => (ok.1 _ (h p hp)).1

theorem Balanced.pair (h : c.Balanced r) {p : D × D} (hp : p ∈ c.pairs) :
    r p.2 = (r p.1).map Letter.flip := by
  apply (sector_iff _ _).mp
  simpa [SectorSum] using h _ hp

theorem Balanced.opposite (h : c.Balanced r) :
    c.right.map r = Gadget.opposite (c.left.map r) := by
  simp only [right,left,Gadget.opposite,List.map_reverse,List.map_map]
  exact congrArg List.reverse (List.map_congr_left fun _ hp => h.pair hp)

theorem read_entries (r : D → Option Letter) (ds : List D) : read r ds = strip (ds.map r) := by
  induction ds with
  | nil => rfl
  | cons d ds ih => cases e : r d <;> simp [LensCells.read,strip,e] at ih ⊢ <;> exact ih

private theorem charge_aux {xs : List (D × D)}
    (h : ∀ p ∈ xs, r p.2 = (r p.1).map Letter.flip) :
    Layout.charge xs r = (strip ((xs.map Prod.fst).map r)).length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have eq := h p List.mem_cons_self
    specialize ih fun _ h' => h _ (List.mem_cons_of_mem _ h')
    cases he : r p.1 <;> simp [Layout.charge,strip,eq,he] at ih ⊢ <;> omega

theorem Balanced.charge (h : c.Balanced r) (n : Nat) :
    Layout.charge (c.paid n) r = Gadget.charge n (c.left.map r) := by
  rw [paid,charge_aux (fun _ hp => h.pair (List.mem_of_mem_drop hp))]
  simp [Gadget.charge,left]

theorem Balanced.restore (h : c.Balanced r) (n : Nat) :
    ∃ a : Assignment, a.vertices = n ∧ a.Valid ∧ a.left = read r c.left ∧
      a.right = read r c.right ∧ a.cost = Layout.charge (c.paid n) r := by
  rw [read_entries,read_entries,h.opposite,h.charge]
  exact Gadget.restore_exact n _

theorem Located.restore (h : c.Located A) (ok : A.Checks q r W) (idx : A.Indexed q)
    {uK vK : PoleSpec (Dart E)} (du : uK.inside.length = 1) (dv : vK.inside.length = 1)
    (a : PortRecord uK) (b : PortRecord vK) (k : PairType)
    (hl : OnRow A q c.left k.left) (hr : OnRow A q c.right k.right) (n : Nat) :
    ∃ (x : Assignment) (s : State uK vK), Realizes 3 n s x ∧ s.ThreeCapState ∧
      s.portU = a ∧ s.portV = b ∧ s.kind = k ∧ x.left = read r c.left ∧
      x.right = read r c.right ∧ x.cost = Layout.charge (c.paid n) r := by
  obtain ⟨x,hn,hv,el,er,ec⟩ := (h.balanced ok).restore n
  have bl := hl.bounded ok idx
  have br := hr.bounded ok idx
  rw [← el] at bl
  rw [← er] at br
  let s : State uK vK := {
    portU := a, portV := b, kind := k, L := summary x.left, R := summary x.right
    realL := ⟨_,bl.1,rfl⟩, realR := ⟨_,br.1,rfl⟩
    balance := by
      rw [a.alpha_of_single du,b.alpha_of_single dv]
      simp only [summary]
      have := Assignment.outer_rotation hv
      omega }
  refine ⟨x,s,⟨hn,hv,port_match _ du,port_match _ dv,bl,br,rfl,rfl⟩,?_,rfl,rfl,rfl,el,er,ec⟩
  exact ⟨fun (e : k.left = .O) => ⟨x.left,e ▸ bl.1,rfl,bl.2 e⟩,
    fun (e : k.right = .O) => ⟨x.right,e ▸ br.1,rfl,br.2 e⟩⟩

end ChainCells
end ConvexOrthogonal.Oracle
