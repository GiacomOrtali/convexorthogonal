import ConvexOrthogonal.SeriesParallel.Plan
import ConvexOrthogonal.SeriesParallel.JoinConnectivity
import ConvexOrthogonal.SeriesParallel.BothOrders

/-! §§4.4, 5.1. Every finite entry on a rooted computation
admits a connected plane witness of exactly the value returned.
An empty lookup characterizes infeasibility for the same query. -/
namespace ConvexOrthogonal
open Plane.Removal Table
variable {E : Type} {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}

namespace Region
variable {P Q R : Region E}
def Connected (P : Region E) := ∀ G l r, P G l r → G.DartConnected

theorem Connected.either (p : Connected P) (q : Connected Q) : Connected (Region.either P Q) :=
  fun G l r h => Or.elim h (p G l r) (q G l r)

theorem Connected.series (p : Connected P) (q : Connected Q) :
    Connected (Region.series P Q w w') := by
  rintro _ _ _ ⟨G,H,c,h,k,_,rfl,_⟩
  exact c.connected (p _ _ _ h) (q _ _ _ k)

theorem Connected.parallel (p : Connected P) (q : Connected Q) :
    Connected (Region.parallel P Q ua va ub vb u v) := by
  rintro _ _ _ ⟨G,H,c,h,k,_,rfl,_⟩
  exact c.connected (p _ _ _ h) (q _ _ _ k)

theorem Connected.triple (p : Connected P) (q : Connected Q) (r : Connected R) :
    Connected (Region.triple P Q R ua va ub vb uc vc u v) := by
  rintro _ _ _ ⟨G,H,I,c,h,k,z,_,rfl,_⟩
  exact c.connected (p _ _ _ h) (q _ _ _ k) (r _ _ _ z)

theorem Connected.both (p : Connected P) (q : Connected Q) :
    Connected (Region.both P Q ua va ub vb u v) :=
  (p.parallel q).either (q.parallel p)

theorem Connected.six (p : Connected P) (q : Connected Q) (r : Connected R) :
    Connected (Region.six P Q R ua va ub vb uc vc u v) :=
  (p.triple q r).either ((p.triple r q).either ((q.triple p r).either
    ((q.triple r p).either ((r.triple p q).either (r.triple q p)))))
end Region

namespace Plan
theorem connected (t : Plan E u v) : t.region.Connected := by
  induction t with
  | edge d h k =>
    rintro _ _ _ ⟨rfl,_⟩
    exact Q.connected d
  | series _ _ _ a b => exact a.series b
  | both _ _ _ a b => exact a.both b
  | six _ _ _ _ a b c => exact a.six b c

def attains (t : Plan E u v) (three : Bool) (s : State u v) (n : Nat) :=
  ∃ (G : Plane E) (p : PartialShape G) (x : State u v),
    t.region G p.left p.right ∧ p.HasState x ∧ Relates three x s ∧ G.cost p.shape = n

variable [DecidableEq E] {t : Plan E u v} {three : Bool} {s : State u v}

theorem correct (nd : t.edges.Nodup) (hs : three = true → s.ThreeCapState) :
    Rows.read (t.evaluate three) s = lookup three t.optimum s := by
  cases three
  · rw [t.exact nd]; rfl
  · rw [closed_iff.mp (t.closed nd) s (hs rfl)]
    exact (Enumeration.relax_correct _ _).symm

theorem minimum_cost (nd : t.edges.Nodup) (hs : three = true → s.ThreeCapState) :
    Rows.read (t.evaluate three) s = minimum (t.attains three s) := by
  rw [correct nd hs]
  apply Table.ext
  intro b
  unfold optimum
  rw [lookup_below,minimum_below]
  constructor
  · rintro ⟨⟨G,p⟩,x,h,k,r,le⟩
    exact ⟨_,⟨G,p,x,h,k,r,rfl⟩,le⟩
  · rintro ⟨_,⟨G,p,x,h,k,r,rfl⟩,le⟩
    exact ⟨⟨G,p⟩,x,h,k,r,le⟩

theorem infeasible (nd : t.edges.Nodup) (hs : three = true → s.ThreeCapState) :
    Rows.read (t.evaluate three) s = none ↔ ¬∃ n, t.attains three s n := by
  rw [minimum_cost nd hs,minimum_none]

theorem witness (nd : t.edges.Nodup) (hs : three = true → s.ThreeCapState) (n : Nat) :
    Rows.read (t.evaluate three) s = some n ↔
      (∃ (G : Plane E) (p : PartialShape G) (x : State u v),
        t.region G p.left p.right ∧ G.DartConnected ∧ G.FollowsRotation ∧
        G.edges.Perm t.edges ∧ p.HasState x ∧ Relates three x s ∧ G.cost p.shape = n) ∧
      ∀ m, t.attains three s m → n ≤ m := by
  rw [minimum_cost nd hs,minimum_some]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨G,p,x,h,k,r,c⟩
    obtain ⟨e,rot⟩ := t.tracks G _ _ h
    exact ⟨G,p,x,h,t.connected G _ _ h,rot,e,k,r,c⟩
  · rintro ⟨G,p,x,h,_,_,_,k,r,c⟩
    exact ⟨G,p,x,h,k,r,c⟩
end Plan
end ConvexOrthogonal
