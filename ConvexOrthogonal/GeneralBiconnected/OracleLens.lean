import ConvexOrthogonal.GeneralBiconnected.LensOffset
import ConvexOrthogonal.GeneralBiconnected.OracleLayout

/-! §5.3, le:compatible-R-oracle. Read a non-frozen lens directly from
the indexed rows and vertex lists of a fixed oracle layout. The internal
face and artificial vertices force the local choices of flat sectors.
Their exact words, not just their rotations, can be restored using the
incoming child table. -/

namespace ConvexOrthogonal.Oracle
open Letter Lens
variable {D K E : Type}

/-- The right walk goes from U to V through a, the left one goes
from V to U through b. Consequently the oriented internal face goes
from w to z through b and returns through a. An optional pair is
present at each pole joined by an extra edge. Its order is incoming,
outgoing at the attachment. -/
structure LensCells (D : Type) where
  w : D
  a : D
  z : D
  b : D
  x : D
  y : D
  U : Option (D × D)
  V : Option (D × D)

namespace LensCells

def degree (e : Option (D × D)) : Nat := if e.isSome then 1 else 2

def incoming (e : Option (D × D)) : List D := (e.map Prod.fst).toList
def outgoing (e : Option (D × D)) : List D := (e.map Prod.snd).toList

def inner (c : LensCells D) : List D := [c.w,c.b,c.z,c.a]
def left (c : LensCells D) : List D := outgoing c.V ++ [c.y] ++ incoming c.U
def right (c : LensCells D) : List D := outgoing c.U ++ [c.x] ++ incoming c.V

def read (r : D → Option Letter) (ds : List D) : Word :=
  (ds.map (fun d => (r d).toList)).flatten

theorem read_row (r : D → Option Letter) (W : Words K) (rule : Common.Rule)
    (ds : List D) : line r W (rule,ds.map Sum.inl) = read r ds := by
  simp [line,read,fragment,Function.comp_def]

/-- At degree two the pole is an original vertex, requiring no extra
triple of artificial sectors. -/
def Attached (A : Layout D K E) (w : D) (e : Option (D × D)) : Prop :=
  ∀ p, e = some p → ∃ l ∈ A.vertices, l.Perm [w,p.1,p.2]

structure Located (c : LensCells D) (A : Layout D K E) : Prop where
  face : c.inner.map Sum.inl ∈ A.inner
  atA : ∃ l ∈ A.vertices, l.Perm [c.a,c.x]
  atB : ∃ l ∈ A.vertices, l.Perm [c.b,c.y]
  atW : Attached A c.w c.U
  atZ : Attached A c.z c.V

variable {c : LensCells D} {A : Layout D K E} {r : D → Option Letter} {W : Words K}
  {u v : PoleSpec (Dart E)} {q : State u v}

private theorem rot_one (x : Option Letter) : rot x.toList = entryRot x := by
  match x with | none | some T | some F => decide

def Interior (A : Layout D K E) (r : D → Option Letter) (W : Words K) :=
  (∀ l ∈ A.vertices, SectorSum l r) ∧
  ∀ l ∈ A.inner, Join.Closed .I (line r W (.cycle .I,l))

private theorem to_interior (ok : A.Checks q r W) : Interior A r W :=
  ⟨fun _ h => (ok.1 _ h).1,fun _ h => ok.inner h⟩

theorem Located.corner_angles (loc : c.Located A) (ok : Interior A r W) :
    r c.w = some T ∧ r c.a = some T ∧ r c.z = some T ∧ r c.b = some T := by
  have hr : rot (line r W (.cycle .I,c.inner.map Sum.inl)) = 4 := (ok.2 _ loc.face).1
  rw [read_row] at hr
  apply four_right
  simp only [read,inner,List.map_cons,List.map_nil,List.flatten_cons,
    List.flatten_nil,List.append_nil,rot_append,rot_one] at hr
  omega

theorem Located.corners (loc : c.Located A) (ok : A.Checks q r W) :
    r c.w = some T ∧ r c.a = some T ∧ r c.z = some T ∧ r c.b = some T :=
  loc.corner_angles (to_interior ok)

private theorem sector (ok : Interior A r W) {ds : List D}
    (loc : ∃ l ∈ A.vertices, l.Perm ds) : SectorSum ds r := by
  obtain ⟨l,hl,h⟩ := loc
  exact ((h.map (sectorSize ∘ r)).sum_eq).symm.trans (ok.1 _ hl)

private theorem opposite (ok : Interior A r W) {a x : D}
    (atA : ∃ l ∈ A.vertices, l.Perm [a,x]) (ha : r a = some T) : r x = some F := by
  have e := sector ok atA
  simp only [SectorSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Function.comp_apply,ha] at e
  generalize r x = t at *
  revert e
  match t with | none | some T | some F => decide

private def pick (r : D → Option Letter) : Option (D × D) → Sectors
  | none => (none,none)
  | some (i,j) => (r i,r j)

private theorem flat (ok : Interior A r W) {w : D} {e : Option (D × D)}
    (attach : Attached A w e) (hw : r w = some T) :
    pick r e ∈ choices (degree e) := by
  cases e with
  | none => simp [pick,choices,degree]
  | some p =>
    have h := sector ok (attach p rfl)
    simp only [SectorSum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      Function.comp_apply,hw] at h
    change (r p.1,r p.2) ∈ [(some T,none),(none,some T)]
    generalize r p.1 = x at *
    generalize r p.2 = y at *
    revert h
    match x,y with
    | none,none | none,some T | none,some F
    | some T,none | some T,some T | some T,some F
    | some F,none | some F,some T | some F,some F => decide

private theorem word {U V : Option (D × D)} {x : D} (h : r x = some F) :
    read r (outgoing U ++ [x] ++ incoming V) =
      strip [(pick r U).2,some F,(pick r V).1] := by
  have aux (a b : Option Letter) :
      a.toList ++ [F] ++ b.toList = strip [a,some F,b] := by
    cases a <;> cases b <;> rfl
  rw [← aux]
  cases U <;> cases V <;> simp [read,pick,outgoing,incoming,h]

theorem Located.reads_of_interior (loc : c.Located A) (ok : Interior A r W) :
    Reads (degree c.U) (degree c.V) (read r c.left) (read r c.right) := by
  obtain ⟨hw,ha,hz,hb⟩ := loc.corner_angles ok
  exact ⟨_,flat ok loc.atW hw,_,flat ok loc.atZ hz,
    word (opposite ok loc.atB hb),word (opposite ok loc.atA ha)⟩

theorem Located.reads (loc : c.Located A) (ok : A.Checks q r W) :
    Reads (degree c.U) (degree c.V) (read r c.left) (read r c.right) :=
  loc.reads_of_interior (to_interior ok)

section
open Lens.Embedding
variable [DecidableEq E] {B : Plane E} {uK vK u' v' : PoleSpec (Dart E)}
  {k : PairType} {C : State uK vK → Table.Cost} {n : Nat}

/-- A lens in a valid network inherits both words from the same
decoded angle assignment. The real minimizer has the two prescribed
exterior orders and sector subdivisions and costs exactly the offset. -/
theorem Located.restore (loc : c.Located A) (ok : A.Checks q r W)
    (hu : 2 ≤ uK.outside.length) (hv : 2 ≤ vK.outside.length)
    (iu : Interface uK u') (iv : Interface vK v')
    (du : u'.inside.length = degree c.U) (dv : v'.inside.length = degree c.V)
    (a : PortRecord u') (b : PortRecord v')
    (incoming : ∀ s : State uK vK, s.ThreeCapState →
      C s = State.dominanceTable (Item.table (family B)) s)
    (price : compute C k = some n) :
    ∃ (G : Plane E) (p : PartialShape G) (s : State uK vK),
      Witness B p s k ∧ G.cost p.shape = n ∧
      Transfer p s (read r c.left) (read r c.right) a b := by
  apply restore_from_table hu hv incoming iu iv a b _ price
  rw [du,dv]
  exact loc.reads ok

omit [DecidableEq E] in
theorem Located.from_flow (loc : c.Located A) (idx : A.Indexed q)
    {s : Requests A.child} {fees : K → Nat} {f : D → Angular}
    (flow : (A.network q s fees).Feasible f) :
    let a := (A.network q s fees).decode f
    Reads (degree c.U) (degree c.V) (read a c.left) (read a c.right) :=
  loc.reads (Layout.network_valid.mp
    (Common.Choice.sound (idx.network s fees) flow).1)

end

end LensCells
end ConvexOrthogonal.Oracle
