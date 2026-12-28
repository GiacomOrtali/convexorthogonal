import ConvexOrthogonal.GeneralBiconnected.OracleWiring

/-! §5.3, sec:oracle-angular. Static compatibility tests on sector
lists. The label of a free sector is a dart identifier, and prescribed
angles and interior lens corners can be labelled by their sizes. The
tests do not quantify over flows or actual angle assignments. -/
namespace ConvexOrthogonal.Oracle
open PartialShape Seam
variable {J D K E : Type} {S : Seam J E} {B : Bundle J D K E} {A : Layout D K E}
  {u v : PoleSpec (Dart E)} {q : State u v} {r : D → Option Letter}
  {z : K → Item E} {s : Requests A.child} {pin : D → Option Int}

inductive Pinned (A : Layout D K E) (d : D) : Int → Prop where
  | prescribed {x} : d ∈ A.vertices.flatten → A.prescription d = .prescribed x →
      Pinned A d (sectorSize x)
  | omitted {x} : d ∈ A.vertices.flatten → A.prescription d = .omitted x →
      Pinned A d (sectorSize x)
  | lens {c : LensCells D} : c.Located A → d ∈ c.inner → Pinned A d 1

def Marked (A : Layout D K E) (pin : D → Option Int) :=
  ∀ d a, pin d = some a → Pinned A d a

abbrev Signal (D : Type) := D ⊕ Int

def name (pin : D → Option Int) (d : D) : Signal D :=
  match pin d with | some n => .inr n | none => .inl d

def readSignal (r : D → Option Letter) : Signal D → Int :=
  Sum.elim (sectorSize ∘ r) id

theorem Pinned.eq {d : D} {a : Int} (h : Pinned A d a) (ok : A.Local q r z s) :
    a = sectorSize (r d) := by
  cases h with
  | prescribed mem src | omitted mem src =>
    obtain ⟨ds,hds,hd⟩ := List.mem_flatten.mp mem
    have e := (ok.records.2.2.1 _ hds).2 d hd
    rw [src] at e
    exact congrArg sectorSize (Eq.symm e)
  | @lens c loc hm =>
    obtain ⟨hw,ha,hz,hb⟩ := loc.corner_angles ok.interior
    simp only [LensCells.inner,List.mem_cons,List.mem_nil_iff,or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · rw [hw]; rfl
    · rw [hb]; rfl
    · rw [hz]; rfl
    · rw [ha]; rfl

theorem Marked.read (marks : Marked A pin) (ok : A.Local q r z s) (d) :
    readSignal r (name pin d) = sectorSize (r d) := by
  rw [name]
  cases e : pin d with
  | none => rfl
  | some a => exact (marks _ _ e).eq ok

namespace Wiring
variable [DecidableEq J] (W : Wiring B A) (q : State u v) (pin : D → Option Int)

def start (x : J × Bank) : Signal D :=
  if x = W.paths.r then .inr q.portU.alpha
  else if x = W.paths.l then .inr q.portV.alpha
  else name pin (B.before x)

def block (x : J × Bank) : List (Signal D) :=
  W.start q pin x :: ((B.model x.1).inner A x.2).map (fun n : Nat => .inr n)

def frozen (B : Bundle J D K E) (xs : List (J × Bank)) :=
  ∀ x ∈ xs, ∃ k, B.model x.1 = Component.frozen k

def blocks (B : Bundle J D K E) (A : Layout D K E) (xs : List (J × Bank)) :=
  xs.flatMap (fun x => (B.model x.1).fixedBlock A x.2)

def Ordered {p : PoleSpec (Dart E)} (a : PortRecord p) (x : J × Bank) :=
  ∃ ls rs, ls ++ rs ∈ W.vertices ∧ (rs ++ ls).head? = some x ∧
    frozen B (rs ++ ls) ∧ blocks B A (rs ++ ls) = a.block ∧
    ((rs ++ ls).flatMap (W.block q pin)).drop 1 =
      a.insideSectors.map (fun n : Nat => .inr n)

def Row (xs : List (J × Bank)) :=
  (frozen B xs ∧ ((blocks B A xs).Perm q.portU.block ∨
    (blocks B A xs).Perm q.portV.block)) ∨
  ∃ ds ∈ A.vertices, (xs.flatMap (W.block q pin)).Perm (ds.map (name pin))

structure Matched : Prop where
  marks : Marked A pin
  u : W.Ordered q pin q.portU W.paths.r
  v : W.Ordered q pin q.portV W.paths.l
  row : ∀ xs ∈ W.vertices, W.Row q pin xs

variable {W q pin} {T : S.Skeleton}

omit [DecidableEq J] in
theorem Expands.blocks (h : W.Expands T) {xs} (hs : frozen B xs) :
    xs.flatMap T.block = Wiring.blocks B A xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨k,hk⟩ := hs x List.mem_cons_self
    specialize ih fun _ m => hs _ (List.mem_cons_of_mem _ m)
    have one : T.block x = (B.model x.1).fixedBlock A x.2 :=
      (h.children x.1).blocks k hk x.2
    rw [Wiring.blocks,List.flatMap_cons,List.flatMap_cons,one,ih]
    rfl

theorem Expands.values (h : W.Expands T) (real : B.Real S A r z)
    (marks : Marked A pin) (ok : A.Local q r z s) (x : J × Bank) :
    T.values q x = (W.block q pin x).map (readSignal r) := by
  have one : T.entry q x = readSignal r (W.start q pin x) := by
    rw [Skeleton.entry,start,h.paths,real.join]
    split
    · rfl
    · split
      · rfl
      · exact (marks.read ok _).symm
  have tail : (T.branchAt x).tail.map (S.item x.1).2.angle =
      ((B.model x.1).inner A x.2).map Nat.cast := (h.children x.1).tail x.2
  rw [Skeleton.values,one,tail,block,List.map_cons,List.map_map]
  rfl

theorem Expands.all_values (h : W.Expands T) (real : B.Real S A r z)
    (marks : Marked A pin) (ok : A.Local q r z s) (xs : List (J × Bank)) :
    xs.flatMap (T.values q) = (xs.flatMap (W.block q pin)).map (readSignal r) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons,List.flatMap_cons,List.map_append,ih,h.values real marks ok]

theorem Expands.ordered (h : W.Expands T) (real : B.Real S A r z)
    (marks : Marked A pin) (ok : A.Local q r z s)
    {p : PoleSpec (Dart E)} {a : PortRecord p} {x} (atPole : W.Ordered q pin a x) :
    T.At q a x := by
  obtain ⟨ls,rs,mem,head,fr,eb,tail⟩ := atPole
  refine ⟨ls,rs,by rw [h.vertices]; exact mem,head,(h.blocks fr).trans eb,?_⟩
  rw [h.all_values real marks ok,← List.map_drop,tail,List.map_map,List.map_map]
  simp [Function.comp_def,readSignal]

theorem Expands.angular (h : W.Expands T) (real : B.Real S A r z)
    (matchRows : W.Matched q pin) (ok : A.Local q r z s) :
    T.AngularRows q A r := by
  intro xs m
  rw [h.vertices] at m
  rcases matchRows.row xs m with ⟨fr,hu|hv⟩ | ⟨ds,md,eq⟩
  · exact .inl (by rw [h.blocks fr]; exact hu)
  · exact .inr (.inl (by rw [h.blocks fr]; exact hv))
  · refine .inr (.inr ⟨ds,md,?_⟩)
    rw [h.all_values real matchRows.marks ok]
    apply (eq.map _).trans
    rw [List.map_map]
    exact List.Perm.of_eq (List.map_congr_left (fun d _ => matchRows.marks.read ok d))

end Wiring
end ConvexOrthogonal.Oracle
