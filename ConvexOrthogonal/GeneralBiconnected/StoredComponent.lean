import ConvexOrthogonal.GeneralBiconnected.StoredLens
import ConvexOrthogonal.GeneralBiconnected.OracleChainPlacement
import ConvexOrthogonal.GeneralBiconnected.OracleWiring
import ConvexOrthogonal.SeriesParallel.ChainEmit

/-! §5.6. Construct the actual child, state and original rotation
representative, given the read operation on incoming rows. -/
namespace ConvexOrthogonal.Oracle
open LensCells Table Recover
variable {D K E : Type} {A : Layout D K E} {r : D → Option Letter}
  {z : K → Item E} {s : Requests A.child} {u v : PoleSpec (Dart E)} {q : State u v}
  {P : Region E} {m : Component D K E}

structure LensData.Incoming (x : LensData D E) (P : Region E) where
  table : State x.u x.v → Cost
  back : Dominance.Read P table
  rep : ∀ i, P.items i → Lens.Embedding.family x.graph i
  incoming : ∀ t : State x.u x.v, t.ThreeCapState →
    table t = State.dominanceTable (Item.table (Lens.Embedding.family x.graph)) t

namespace Component

inductive Supply (A : Layout D K E) (P : Region E) : Component D K E → Type where
  | frozen (k : K) (eq : (A.child k).family = P.items) : Supply A P (.frozen k)
  | chain (x : ChainData D E) (G : Plane E) (e : SameCut x.path.graph G)
      (g : P G x.path.left x.path.right) : Supply A P (.chain x)
  | lens (x : LensData D E) (a : x.Incoming P) : Supply A P (.lens x)

structure Output (m : Component D K E) (A : Layout D K E) (P : Region E)
    (r : D → Option Letter) (z : K → Item E) where
  item : Item E
  installed : m.Installed A item
  restored : m.material.Restored r z item
  cost : Item.cost item = m.price r z
  G : Plane E
  same : SameCut item.1 G
  member : P G item.2.left item.2.right
  u : PoleSpec (Dart E)
  v : PoleSpec (Dart E)
  state : State u v
  has : item.2.HasState state

variable [DecidableEq E]

def emit (a : Supply A P m) (ready : m.Ready A q) (ok : A.Local q r z s) :
    m.Output A P r z := by
  cases a with
  | frozen k eq =>
    obtain ⟨hf,hs⟩ := ok.records.2.1 k
    obtain ⟨reg,rot,conn⟩ := ready (z k) hf
    exact ⟨z k,⟨hf,⟨s k,hs,ok.records.1 k⟩,reg,rot,conn⟩,.frozen k,rfl,
      _,SameCut.refl (z k).2.partition,by change P.items (z k); rw [← eq]; exact hf,_,_,s k,hs⟩
  | lens x a =>
    obtain ⟨loc,hc⟩ := ready
    have readout := loc.reads_of_interior ok.interior
    rw [← x.du,← x.dv] at readout
    let ans := Lens.Embedding.retrieve (k:=x.role) x.hu x.hv x.iu x.iv x.portU x.portV
      readout a.rep a.incoming a.back hc
    have w := ans.valid
    have tr := ans.read
    exact ⟨ans.item,⟨w.family_mem,⟨ans.state,w.state,tr.1,tr.2.1,w.state.1.symm.trans w.kind⟩,
      w.regular.boundary w.state.2.2.2.1 w.state.2.2.2.2,w.follows,w.conn⟩,.lens tr,ans.cost,
      _,SameCut.refl ans.item.2.partition,ans.member,_,_,ans.state,w.state⟩
  | chain x G e g =>
    obtain ⟨loc,hl,hr⟩ := ready
    have bal : x.cells.Balanced r := fun j hj => ok.interior.1 _ (loc _ hj)
    let a := x.cells.restored x.path.left.rest.length r
    obtain ⟨hn,hv,el,er,ec⟩ := bal.restored x.path.left.rest.length
    change a.Valid at hv
    have bl := ok.bounded hl
    have br := ok.bounded hr
    rw [← el] at bl
    rw [← er] at br
    have du : x.u.inside.length = 1 := by simp [x.ports.1]
    have dv : x.v.inside.length = 1 := by simp [x.ports.2]
    let t : State x.u x.v := {
      portU := x.portU, portV := x.portV, kind := x.role
      L := summary a.left, R := summary a.right
      realL := ⟨_,bl.1,rfl⟩, realR := ⟨_,br.1,rfl⟩
      balance := by
        rw [x.portU.alpha_of_single du,x.portV.alpha_of_single dv]
        simp only [summary]
        have := Chain.Assignment.outer_rotation hv
        omega }
    have ha : Chain.Realizes 3 x.path.left.rest.length t a :=
      ⟨hn,hv,Chain.port_match _ du,Chain.port_match _ dv,bl,br,rfl,rfl⟩
    let y := x.path.lists.render x.ports ha
    let p := y.val
    obtain ⟨pl,pr,hs,_,l,t',cost⟩ := y.property
    have reg : x.path.graph.RegularBoundary p.left p.right := by
      rw [pl,pr]; exact x.path.lists.regular
    exact ⟨⟨_,p⟩,⟨⟨rfl,pl,pr⟩,⟨t,hs,rfl,rfl,rfl⟩,reg,x.path.lists.follows,
      x.path.lists.connected⟩,.chain (l.trans el) (t'.trans er),cost.trans ec,
      G,e,by rw [show p.left = x.path.left from pl,show p.right = x.path.right from pr]; exact g,
      _,_,t,hs⟩

end Component
end ConvexOrthogonal.Oracle
