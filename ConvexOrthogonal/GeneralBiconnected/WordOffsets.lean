import ConvexOrthogonal.GeneralBiconnected.ShortBends
import ConvexOrthogonal.GeneralBiconnected.OracleCatalog
import ConvexOrthogonal.SeriesParallel.EmbeddingInput
import ConvexOrthogonal.PlaneGraphs.Size

/-! §5.4. The offsets concern real edges, not the number of sites of a
particular skeleton. For a finite fee, bound the minimum using the
shortened shape on the same graph. Disjoint ownership then bounds the
sum of all frozen and lens fees, even before feasibility of the network
is known. Missing frozen entries contribute zero to this upper bound. -/
namespace ConvexOrthogonal
open Table
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)} {q : State u v} {b : Nat}

theorem Region.price {P : Region E}
    (h : State.dominanceTable (Item.table P.items) q = some b) :
    ∃ i, P.items i ∧ b ≤ 7 * i.1.edges.length := by
  obtain ⟨⟨⟨G,p⟩,s,d,⟨ok,hs⟩,_⟩,least⟩ := Table.witness.mp h
  obtain ⟨z,hz,l,r,_,_,bd⟩ := PartialShape.HasState.shorten hs
  have item : P.items ⟨G,z⟩ := by
    change P G z.left z.right
    rw [l,r]
    exact ok
  exact ⟨⟨G,z⟩,item,Nat.le_trans (least ⟨G,z⟩ s d ⟨item,hz⟩) bd⟩

theorem Region.message_bound {P : Region E} {C : State u v → Cost}
    (h : Closed (Item.table P.items) C) (small : q.ThreeCapState)
    (e : C q = some b) (inp : H.Input) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) :
    b ≤ 14 * H.vertices.length := by
  rw [closed_iff.mp h q small] at e
  obtain ⟨i,_,le⟩ := Region.price e
  have := i.2.partition.unique.length_le_of_subset (show i.1.edges ⊆ H.edges from
    fun _ _ => inp.allEdges _)
  have := inp.part.max_edges deg
  omega

namespace Lens.Embedding

theorem offset_edges (h : offset G u v = some b) :
    ∃ i, family G i ∧ b ≤ 7 * i.1.edges.length := by
  obtain ⟨⟨_,K,p,s,w,_,_⟩,best⟩ := Table.minimum_some.mp h
  obtain ⟨z,hz,l,r,_,_,bd⟩ := w.state.shorten
  have hk := hz.1.trans (w.state.1.symm.trans w.kind)
  have w' : Witness G z s .II := by
    refine ⟨w.fixed,w.follows,w.conn,w.nonchain,?_,hz,hk,?_⟩
    · exact ⟨w.regular.inner,by rw [l]; exact w.regular.left,
        by rw [r]; exact w.regular.right,by rw [l]; exact w.regular.left_end,
        by rw [r]; exact w.regular.right_end⟩
    · simp [CapFree,hk,PairType.left,PairType.right]
  exact ⟨⟨K,z⟩,w'.family_mem,Nat.le_trans (best _ ⟨_,K,z,s,w',rfl,rfl⟩) bd⟩

end Lens.Embedding

namespace Oracle.Bundle
variable {J D K : Type} {B : Bundle J D K E} {A : Layout D K E}

def amount (B : Bundle J D K E) (n : K → Nat) (j : J) :=
  (B.model j).fees.sum + ((B.model j).key.map n).sum + (B.model j).paid.length

theorem Indexed.offset_and_paid (idx : B.Indexed A q) (n : K → Nat) :
    A.offset n + A.paid.length = (B.keys.map (B.amount n)).sum := by
  rw [Layout.offset,← idx.fees.sum_eq,← (idx.frozen.map n).sum_eq,← idx.paid.length_eq]
  induction B.keys with
  | nil => rfl
  | cons j js ih =>
    simp only [List.flatMap_cons,List.map_append,List.map_cons,List.sum_append,
      List.sum_cons,amount,List.length_append] at *
    omega

private theorem flat_chain (A : Layout D K E) (x : ChainData D E) :
    ∃ i, (Component.chain x).belongs A i ∧ 0 < i.1.edges.length := by
  have du : x.u.inside.length = 1 := by simp [x.ports.1]
  have dv : x.v.inside.length = 1 := by simp [x.ports.2]
  let s : State x.u x.v := {
    portU := x.portU, portV := x.portV, kind := .II
    L := summary [], R := summary []
    realL := ⟨[],⟨rfl,by intro bad; contradiction⟩,rfl⟩, realR := ⟨[],⟨rfl,by intro bad; contradiction⟩,rfl⟩
    balance := by rw [x.portU.alpha_of_single du,x.portV.alpha_of_single dv]; decide }
  have bd : Chain.Bounded 3 .I [] := by decide
  have acc : Chain.Accepts 3 s [] := ⟨bd,bd,rfl,rfl⟩
  obtain ⟨a,ok,_⟩ := acc.realize du dv x.path.left.rest.length
  obtain ⟨p,l,r,_⟩ := x.path.lists.realize x.ports ok
  exact ⟨⟨_,p⟩,⟨rfl,l,r⟩,by simp [Chain.Path.graph,Side.darts]⟩

private theorem component_edges (idx : B.Indexed A q) (geo : A.Geometric)
    (s : Requests A.child) (j : J) :
    let n := fun k => ((A.child k).fee (s k)).getD 0
    ∃ es : List E, es.Nodup ∧ (∀ e ∈ es, B.owner e = j) ∧ B.amount n j ≤ 7 * es.length := by
  intro n
  have zero (h : B.amount n j = 0) : ∃ es : List E, es.Nodup ∧
      (∀ e ∈ es, B.owner e = j) ∧ B.amount n j ≤ 7 * es.length :=
    ⟨[],by simp,by simp,by simp [h]⟩
  have home (i : Item E) (mem : (B.model j).belongs A i) (le : B.amount n j ≤ 7 * i.1.edges.length) :
      ∃ es : List E, es.Nodup ∧ (∀ e ∈ es, B.owner e = j) ∧ B.amount n j ≤ 7 * es.length :=
    ⟨i.1.edges,i.2.partition.unique,idx.home j i mem,le⟩
  cases eq : B.model j with
  | chain x =>
    obtain ⟨i,h,le⟩ := flat_chain A x
    refine home i (by rw [eq]; exact h) ?_
    simp only [amount,eq,Component.fees,Component.key,Component.paid,ChainCells.paid,
      List.sum_nil,List.map_nil,List.length_drop,x.cells.six]
    omega
  | lens x =>
    have ready := idx.ready j
    rw [eq] at ready
    obtain ⟨i,h,le⟩ := Lens.Embedding.offset_edges (show
      Lens.Embedding.offset x.graph x.u x.v = some x.fee from ready.2)
    exact home i (by rw [eq]; exact h)
      (by simpa [amount,eq,Component.fees,Component.key,Component.paid] using le)
  | frozen k =>
    obtain ⟨P,hP⟩ := geo k
    cases fee : (A.child k).fee (s k) with
    | none => exact zero (by simp [amount,eq,Component.fees,Component.key,Component.paid,n,fee])
    | some b =>
      have pay := fee
      rw [Child.fee,hP] at fee
      obtain ⟨i,h,le⟩ := Region.price fee
      refine home i ?_ ?_
      · rw [eq,Component.belongs,hP]
        exact h
      · simpa [amount,eq,Component.fees,Component.key,Component.paid,n,pay] using le

private theorem total {n : K → Nat} (edges : J → List E)
    (ok : ∀ j, (edges j).Nodup ∧ (∀ e ∈ edges j, B.owner e = j) ∧
      B.amount n j ≤ 7 * (edges j).length) (xs : List J) (unique : xs.Nodup) :
    (xs.flatMap edges).Nodup ∧ (xs.map (B.amount n)).sum ≤ 7 * (xs.flatMap edges).length := by
  induction xs with
  | nil => simp
  | cons j js ih =>
    obtain ⟨miss,tail⟩ := List.nodup_cons.mp unique
    obtain ⟨nd,bd⟩ := ih tail
    rw [List.flatMap_cons,List.nodup_append,List.map_cons,List.sum_cons,List.length_append,
      Nat.mul_add]
    refine ⟨⟨(ok j).1,nd,?_⟩,Nat.add_le_add (ok j).2.2 bd⟩
    intro x hx y hy eq
    obtain ⟨i,hi,mem⟩ := List.mem_flatMap.mp hy
    have e : j = i := ((ok j).2.1 x hx).symm.trans
      ((congrArg B.owner eq).trans ((ok i).2.1 y mem))
    exact miss (e ▸ hi)

theorem Indexed.price_bound (idx : B.Indexed A q) (geo : A.Geometric)
    (s : Requests A.child) (inp : H.Input) :
    A.offset (fun k => ((A.child k).fee (s k)).getD 0) + A.paid.length ≤ 7 * H.edges.length := by
  obtain ⟨edges,ok⟩ := Classical.axiomOfChoice (component_edges idx geo s)
  obtain ⟨nd,bd⟩ := total edges ok B.keys idx.unique
  rw [idx.offset_and_paid]
  exact Nat.le_trans bd (Nat.mul_le_mul_left _ (nd.length_le_of_subset
    (show B.keys.flatMap edges ⊆ H.edges from fun _ _ => inp.allEdges _)))

end Oracle.Bundle
end ConvexOrthogonal
