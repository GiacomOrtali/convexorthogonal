import ConvexOrthogonal.GeneralBiconnected.DirectQueryData
import ConvexOrthogonal.GeneralBiconnected.CutFlags

/-! §5.4. The size estimate survives the port selection, the price
lookups and the conversion from templates to the actual query menus. -/
namespace ConvexOrthogonal.SPQR
open Mixed Oracle Direction
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree}
    {L : Ports D} {u v : PoleSpec (Dart E)} {q : State u v}
    {n : ℕ}

def LocalOrder.Compact (p : LocalOrder J L d u v) (a : p.Kits) (n : ℕ) : Prop :=
  match p with
  | .basic _ => True
  | .rigid _ => ∀ q h b C K, a q h b C = some K → K.shape.layout.Compact n

variable [DecidableEq E] [DecidableEq J]

def Mixed.Scripts.Compact (S : Scripts J L d u v) (n : ℕ) : Prop :=
  ∀ (sub : Inputs L d) q h,
    let M := (Scripts.rigid S q h).book sub
    ∀ j ∈ M.choices, (M.atChoice j).layout.Compact n

theorem Mixed.Schemes.compact {S : Schemes J L d q}
    (size : ∀ b C p, S.create b C = some p → p.shape.layout.Compact n)
    (sub : Inputs L d) : let M := S.batch.catalog.book sub
                        ∀ j ∈ M.choices, (M.atChoice j).layout.Compact n := by
  intro M j hj
  obtain ⟨k,hk,out⟩ := List.mem_filterMap.mp hj
  obtain ⟨fees,_,rfl⟩ := Option.map_eq_some_iff.mp out
  obtain ⟨i,s⟩ := k
  have mem := ((S.batch.mem i s).mp hk).1
  obtain ⟨b,C,_,made⟩ := (S.present (S.batch.pattern i)).mp ⟨i,mem,rfl⟩
  exact size b C _ made

theorem LocalOrder.Compact.scripts {p : LocalOrder J L d u v} {a : p.Kits}
    (h : p.Compact a n) (test : Wire D → Bool) (r : D.kind d.src = .R) :
    Scripts.Compact ((p.compile (p.byFlags a test)).scripts r) n := by
  cases p with
  | basic g => exact (Generator.impossible g r).elim
  | rigid m =>
    intro sub q small
    apply Mixed.Schemes.compact _ sub
    intro b C pat hp
    obtain ⟨K,e,rfl⟩ := Option.map_eq_some_iff.mp hp
    exact h q small b C K e

variable [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    {B : Skeletons D ds}

private theorem moveCompact {i j : N} (eq : i = j)
    (g : Generator (B.Children i) L d u v) (r : D.kind d.src = .R)
    (ok : Scripts.Compact (g.scripts r) (B.size i)) :
    Scripts.Compact (Generator.rekey (K:=B.Children) eq g r) (B.size j) := by
  subst j
  exact ok

theorem Rotations.compact_cache {R : Rotations B.Children D L} {a : R.Kits}
    (h : ∀ i, (R i).Compact (a i) (B.size i.1.src))
    (s : Slots D.tree) (f : WireCache.DataAt Bool) (i : N) (hi : D.kind i = .R)
    (d) (hd : d ∈ (B.graph i).edges) (b : Bool) :
    Scripts.Compact (((R.machine (R.useCache a s f)).outgoing B i hi).scripts d hd b)
      (B.size i) :=
  moveCompact (B:=B) (Machine.source B i hi hd) ((R.machine (R.useCache a s f)) (d,b))
    (Machine.local_kind B i hi hd)
    ((h (d,b)).scripts (fun j => (WireCache.read s f j).getD false) _)

end ConvexOrthogonal.SPQR
