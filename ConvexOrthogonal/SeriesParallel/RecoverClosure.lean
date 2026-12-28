import ConvexOrthogonal.SeriesParallel.Select
import ConvexOrthogonal.SeriesParallel.Projection
import ConvexOrthogonal.SeriesParallel.Sparse

/-! §4.5 co:closure. Decode the two active entries, four angles and
orientation-dependent bend word of the selected real edge. -/
namespace ConvexOrthogonal.Plane.Removal
open Join Table Recover
variable {n : Nat}

structure Winner (A : Key → Cost) (B : Split → Key → Cost) (n : Nat) where
  a : Split
  x : Key
  y : Key
  i : Nat
  j : Nat
  left : A x = some i
  right : B a y = some j
  ok : test a x y = true
  cost : i + j = n

def winner (A : Key → Cost) (B : Split → Key → Cost) (h : sparse A B = some n) :
    Winner A B n := by
  let f (a : Split) (x y : Key × Nat) :=
    if test a x.1 y.1 then some (x.2+y.2) else none
  let a := argmin splits (fun a => best (active A) fun x => best (active (B a)) (f a x)) h
  let x := argmin (active A) (fun x => best (active (B a.val)) (f a.val x)) a.property.2
  let y := argmin (active (B a.val)) (f a.val x.val) x.property.2
  have v := y.property.2
  unfold f at v
  have ok : test a.val x.val.1 y.val.1 = true := by split at v <;> first | assumption | contradiction
  rw [ite_eq_left ok] at v
  exact ⟨a.val,x.val.1,y.val.1,x.val.2,y.val.2,(mem_active.mp x.property.1).2,
    (mem_active.mp y.property.1).2,ok,Option.some.inj v⟩

variable {E : Type} {u v : PoleSpec (Dart E)} {k : Key}

def edgeBack (d : Dart E) (k : Key) (h : edgeLookup k = some n) :
    {w : Word // (types .OI).Valid (edgeWords d w) ∧ key (edgeWords d w) = k ∧
                  w.length = n ∧ w.length ≤ 7} := by
  let x := pick (Chain.words 7)
    (fun w => Chain.Bounded 4 .O w ∧ (summary w,summary (bar w)) = k ∧ w.length = n)
    (by
      unfold edgeLookup at h
      obtain ⟨w,hw,v⟩ := memBest h
      split at v
      next ok => exact ⟨w,hw,ok.1,ok.2,Option.some.inj v⟩
      next => contradiction)
  let w := if d.2 then bar x.val else x.val
  have hL : (edgeWords d w).L = x.val := by
    rcases d with ⟨_,b⟩
    cases b <;> simp [w,edgeWords,edgeSides,Shape.turns,Dart.twin]
  have hR : (edgeWords d w).R = bar x.val := by
    rcases d with ⟨_,b⟩
    cases b <;> simp [w,edgeWords,edgeSides,Shape.turns,Dart.twin]
  have len : w.length = x.val.length := by unfold w; split <;> simp [bar_length]
  have ho := (Chain.bounded_four _ _).mp x.property.2.1
  have hi : Admissible .I (bar x.val) := ⟨(noPair_bar .F _).mpr ho.1,fun e => by contradiction⟩
  exact ⟨w,⟨hL.symm ▸ ho,hR.symm ▸ hi⟩,by rw [key,hL,hR]; exact x.property.2.2.1,
    len.trans x.property.2.2.2,len.symm ▸ (Chain.mem_words ..).mp x.property.1⟩

def projectBack [DecidableEq E] (C : State u v → Cost) (a : Split) (k : Key)
    (h : project false C a k = some n) :
    {q // allowed false a k q = true ∧ C q = some n} :=
  let q := argmin (Enumeration.all u v) (fun q => if allowed false a k q then C q else none) h
  ⟨q.val,by
    have hh := q.property.2
    split at hh
    · exact ⟨by assumption,hh⟩
    · contradiction⟩

theorem winning_test {G : Plane E} {d : Dart E} {r : Removal G d}
    {a : Split} {w : Word} {p : PartialShape r.graph} {q : State u v}
    (hw : (types .OI).Valid (edgeWords d w)) (hp : p.HasState q)
    (left : p.left = r.L) (right : p.right = r.R)
    (ha : allowed false a k q = true)
    (ok : test a (key (edgeWords d w)) k = true) : r.Accepted a w p := by
  obtain ⟨hk,hu,hv,eq,_⟩ := allowed_iff.mp ha
  have comp : r.Compatible a p := by
    refine ⟨left,right,hp.1.trans hk,?_,?_⟩
    · rw [← right,← hp.2.2.2.1.spec.2.2,hu]
    · rw [← left,← hp.2.2.2.2.spec.2.2,hv]
  have keys : key (r.otherSides p.shape) = k := by
    rw [← eq,← hp.2.1,← hp.2.2.1,PartialShape.L,PartialShape.R,left,right]
    rfl
  exact ⟨comp,(test_iff a hw (r.complement_valid comp)).mp (by rwa [keys])⟩

end ConvexOrthogonal.Plane.Removal
