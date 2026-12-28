import ConvexOrthogonal.GeneralBiconnected.OracleCoverage
import ConvexOrthogonal.GeneralBiconnected.OracleSignals

/-! §5.3, the cut direction. Test coverage of the angular rows by
incidences alone. Initialise each retained skeleton sector from its
actual corner and each omitted sector from its prescription, then
compress every child without overwriting those sectors. -/

namespace ConvexOrthogonal.Oracle
open Seam PartialShape LensCells Prescriptions
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {T : S.Skeleton} {u v : PoleSpec (Dart E)} {q : State u v}
  {r : D → Option Letter} {z : K → Item E} {i : Item E} {pin : D → Option Int}

namespace Component

def Artificial (m : Component D K E) (ds : List D) : Prop :=
  match m with
  | .frozen _ => False
  | .chain x => ∃ p ∈ x.cells.pairs, ds.Perm [p.1,p.2]
  | .lens x => ∃ l ∈ x.cells.artificial, ds.Perm l

variable {m : Component D K E}

theorem Written.artificial (h : m.Written r z i) {ds : List D} (aux : m.Artificial ds) :
    SectorSum ds r := by
  cases m with
  | frozen => exact False.elim aux
  | chain =>
    obtain ⟨p,hp,e⟩ := aux
    exact (e.map _).sum_eq.trans (h.1 p hp)
  | lens =>
    obtain ⟨l,hl,e⟩ := aux
    exact (e.map _).sum_eq.trans (h.1.vertices l hl)

theorem Written.face (h : m.Written r z i) {l} (mem : l ∈ m.extra) :
    Join.Closed .I (line r (actual z) (.cycle .I,l)) := by
  cases m with
  | frozen | chain => simp [extra] at mem
  | lens =>
    obtain rfl := List.mem_singleton.mp mem
    rw [read_row]
    exact h.1.face

end Component

namespace Wiring

/-- A physical pole row can list several fixed exterior sectors
where a compact row has one fixed angle. Only the sum of those
fixed values enters the reverse sector test. -/
def freeSignals (ys : List (Signal D)) := ys.filterMap (Sum.elim some fun _ => none)
def fixedSignals (ys : List (Signal D)) := (ys.map (Sum.elim (fun _ => 0) id)).sum

def Balances (xs ys : List (Signal D)) : Prop :=
  (freeSignals xs).Perm (freeSignals ys) ∧ fixedSignals xs = fixedSignals ys

instance [DecidableEq D] (xs ys : List (Signal D)) : Decidable (Balances xs ys) := by
  unfold Balances
  infer_instance

theorem balance_of_perm {xs ys : List (Signal D)} (p : xs.Perm ys) : Balances xs ys :=
  ⟨p.filterMap _,(p.map _).sum_eq⟩

namespace Balances
variable {xs ys zs : List (Signal D)}

theorem trans (p : Balances xs ys) (q : Balances ys zs) : Balances xs zs :=
  ⟨p.1.trans q.1,p.2.trans q.2⟩

private theorem split_signals (r : D → Option Letter) (ys : List (Signal D)) :
    (ys.map (readSignal r)).sum =
      ((freeSignals ys).map (sectorSize ∘ r)).sum + fixedSignals ys := by
  induction ys with
  | nil => simp [freeSignals,fixedSignals]
  | cons x ys ih =>
    cases x with
    | inl d =>
      change sectorSize (r d) + (ys.map (readSignal r)).sum =
        sectorSize (r d) + ((freeSignals ys).map (sectorSize ∘ r)).sum + (0 + fixedSignals ys)
      omega
    | inr n =>
      change n + (ys.map (readSignal r)).sum =
        ((freeSignals ys).map (sectorSize ∘ r)).sum + (n + fixedSignals ys)
      omega

theorem read (p : Balances xs ys) (r : D → Option Letter) :
    (xs.map (readSignal r)).sum = (ys.map (readSignal r)).sum := by
  rw [split_signals,split_signals,p.2,(p.1.map _).sum_eq]

end Balances

/-- All artificial angles are free except for possibly fixed right
angles of a quadrilateral. Inactive rows are allowed only as padding
by prescribed flat positions. The ordinary rows use the same signals
as in the gluing direction. -/
structure Complete [DecidableEq J] (W : Wiring B A) (q : State u v)
    (pin : D → Option Int) : Prop where
  faces : W.CoversFaces
  marks : Marked A pin
  rows : ∀ ds ∈ A.vertices, (∃ j, (B.model j).Artificial ds) ∨
    ∃ xs ∈ W.vertices, Balances (xs.flatMap (W.block q pin)) (ds.map (name pin))
  gadgets : ∀ d ∈ B.cells, A.prescription d = .free ∨
    ∃ c : LensCells D, c.Located A ∧ d ∈ c.inner ∧ A.prescription d = .prescribed (some .T)
  inactive : ∀ l ∈ A.inactive, ∀ a ∈ l, ∃ d, a = .inl d ∧ A.prescription d = .prescribed none

theorem mem_joins (W : Wiring B A) (idx : B.Indexed A q) {x : J × Bank}
    (nr : x ≠ W.paths.r) (nl : x ≠ W.paths.l) : x ∈ W.joins := by
  have hx : x ∈ incidences B.keys := by
    refine List.mem_flatMap.mpr ⟨x.1,idx.all _,?_⟩
    rcases x with ⟨j,_|_⟩ <;> simp
  have m := W.onWalks.mem_iff.mpr hx
  simp only [joins,List.flatten_cons,Routes.outer,List.mem_append,List.mem_cons,nr,nl,
    false_or] at m ⊢
  exact m

private theorem seed (W : Wiring B A) (S : Seam J E)
    (nd : (W.joins.map B.before).Nodup)
    (compatible : ∀ x ∈ W.joins, (A.prescription (B.before x)).Allows (S.join x)) :
    ∃ g, B.sites.Joins S g W.joins ∧ ∀ d, (A.prescription d).Allows (g d) := by
  classical
  let value := fun d => match A.prescription d with
    | .free => none
    | .prescribed x | .omitted x => x
  let atCell := fun d => ∃ x ∈ W.joins, B.before x = d
  let g := fun d => if h : atCell d then S.join h.choose else value d
  have one : B.sites.Joins S g W.joins := by
    intro x hx
    have e : atCell (B.before x) := ⟨x,hx,rfl⟩
    have inj := (List.nodup_map_iff_inj_on (List.Nodup.of_map _ nd)).mp nd
    have eq := inj _ e.choose_spec.1 _ hx e.choose_spec.2
    change S.join x = g (B.before x)
    simp only [g,dite_eq_left e,eq]
  refine ⟨g,one,?_⟩
  intro d
  by_cases e : atCell d
  · obtain ⟨x,hx,rfl⟩ := e
    change (A.prescription (B.before x)).Allows (g (B.sites.before x))
    rw [← one _ hx]
    exact compatible _ hx
  · simp only [g,dite_eq_right e,value]
    cases A.prescription d <;> simp [Source.Allows]

theorem CoversFaces.write (h : W.CoversFaces) (idx : B.Indexed A q) (rows : A.Indexed q)
    (cut : B.Cut A S)
    (compatible : ∀ x ∈ W.joins, (A.prescription (B.before x)).Allows (S.join x)) :
    ∃ (r : D → Option Letter) (z : K → Item E) (s : Requests A.child),
      Positioned A.child s ∧ Supplies A.child s z ∧ B.Written S r z ∧
      B.sites.Joins S r W.joins ∧ ∀ d ∉ B.cells, (A.prescription d).Allows (r d) := by
  obtain ⟨nd,sep,dis⟩ := List.nodup_append.mp (h.distinct rows)
  obtain ⟨g,j,valid⟩ := W.seed S sep compatible
  obtain ⟨f,z,s,pos,real,wr,keep,_⟩ := Bundle.compress idx rows cut nd g
  refine ⟨f,z,s,pos,real,wr,?_,fun d hd => by rw [keep _ hd]; exact valid d⟩
  intro x hx
  have out : B.before x ∉ B.cells :=
    fun m => dis _ m _ (List.mem_map.mpr ⟨x,hx,rfl⟩) rfl
  exact (j x hx).trans (keep _ out).symm

def ClosedRows (A : Layout D K E) (r : D → Option Letter) (z : K → Item E) :=
  ∀ l ∈ A.inner, Join.Closed .I (line r (actual z) (.cycle .I,l))

private theorem rot_one (x : Option Letter) : rot x.toList = entryRot x := by
  match x with | none | some .T | some .F => decide

theorem ClosedRows.right (h : ClosedRows A r z) {c : LensCells D}
    (loc : c.Located A) {d} (mem : d ∈ c.inner) : r d = some .T := by
  have e : rot (line r (actual z) (.cycle .I,c.inner.map Sum.inl)) = 4 := (h _ loc.face).1
  rw [read_row] at e
  have a : entryRot (r c.w) + entryRot (r c.b) + entryRot (r c.z) + entryRot (r c.a) = 4 := by
    simpa only [LensCells.read,LensCells.inner,List.map_cons,List.map_nil,List.flatten_cons,
      List.flatten_nil,List.append_nil,rot_append,rot_one,Int.add_assoc] using e
  obtain ⟨w,b,v,u⟩ := Lens.four_right a
  simp only [LensCells.inner,List.mem_cons,List.mem_nil_iff,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl <;> assumption

theorem ClosedRows.read (h : ClosedRows A r z) (marks : Marked A pin)
    (valid : ∀ d, (A.prescription d).Allows (r d)) (d : D) :
    readSignal r (name pin d) = sectorSize (r d) := by
  rw [name]
  cases e : pin d with
  | none => rfl
  | some a =>
    change a = sectorSize (r d)
    have ok := valid d
    cases marks _ _ e with
    | prescribed _ src | omitted _ src =>
      rw [src] at ok
      exact congrArg sectorSize (Eq.symm ok)
    | lens loc mem => rw [h.right loc mem]; rfl

variable [DecidableEq J]

theorem Complete.valid (full : W.Complete q pin) (closed : ClosedRows A r z)
    (rest : ∀ d ∉ B.cells, (A.prescription d).Allows (r d)) :
    ∀ d, (A.prescription d).Allows (r d) := by
  intro d
  by_cases hd : d ∈ B.cells
  · rcases full.gadgets _ hd with src | ⟨c,loc,mem,src⟩
    · rw [src]; trivial
    · rw [src]; exact closed.right loc mem
  · exact rest _ hd

theorem Complete.flat (full : W.Complete q pin) (valid : ∀ d, (A.prescription d).Allows (r d))
    (z : K → Item E) {l} (m : l ∈ A.inactive) : line r (actual z) (.inactive,l) = [] := by
  have h := full.inactive _ m
  clear m
  change (l.map (fragment r (actual z))).flatten = []
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨d,rfl,src⟩ := h a List.mem_cons_self
    have ok := valid d
    rw [src] at ok
    change r d = none at ok
    simp [fragment,ok,ih (fun _ hx => h _ (List.mem_cons_of_mem _ hx))]

end Wiring
end ConvexOrthogonal.Oracle
