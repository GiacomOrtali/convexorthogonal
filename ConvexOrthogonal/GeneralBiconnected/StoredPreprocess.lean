import ConvexOrthogonal.GeneralBiconnected.StoredSolution
import ConvexOrthogonal.GeneralBiconnected.RigidNormalized
import ConvexOrthogonal.GeneralBiconnected.RigidLens

/-! §5.6. Discharge the static geometry obligations of executable
backtracking from the existing normalized-program invariant. This
is an existence result about preprocessing only. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle Lens
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : SPQR.Ports D}
  {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {q : State u v}
  {H : Plane E} {A : Wire D → Frame E → Prop} {R : RStep D d J}
  {S : RFamily D d J} {M : Schemes J L d q} {a : Placement L d q}

theorem Placement.Source.seed {j : J} {m : Component a.cells a.keys E}
    (source : a.Source R F j m) (link : a.Linked F) (ns : List Nat) (input : H.Input)
    (ih : Situated H L F A (R.wire j)) :
    Nonempty (Seed L (a.withPrices ns) (R.wire j) (F (R.wire j)) m) := by
  cases m with
  | frozen k =>
    exact ⟨.frozen k (source.represents link ns)⟩
  | chain x =>
    obtain ⟨G,cut,h⟩ := source
    exact ⟨.chain x G cut h⟩
  | lens x =>
    obtain ⟨r,m,e,g,l,t⟩ := source
    have same := (link.2 r m).1
    rw [g,l,t,e] at same
    rw [e] at l t
    refine ⟨.lens x l t same ?_⟩
    rintro ⟨G,p⟩ member
    have mem : F (R.wire j) G p.left p.right := member
    obtain ⟨a,b⟩ := ih.marked _ _ _ mem
    rw [l] at a
    rw [t] at b
    obtain ⟨K,s,eq,_,_,nc,_⟩ := same.2 _ _ _ mem
      ⟨p.partition,p.euler,p.cut,a,b,by
        intro f hf e
        have := ih.lengths _ _ _ mem f hf
        rw [e] at this
        contradiction⟩
    obtain ⟨_,_,tracks⟩ := ih.side.edges
    exact ⟨s.fixed (ih.nonempty input mem) eq,(tracks _ _ _ mem).2,ih.connected _ _ _ mem,
      (same_nonChain s).mpr nc,ih.regular _ _ _ mem⟩

variable [DecidableEq J]

theorem Placement.Wired.diagram (wired : a.Wired S F) (link : a.Linked F)
    (input : H.Input) (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i)
    (ns : List Nat) (fee : a.prices = some ns) :
    Nonempty (Diagram L d (a.withPrices ns) q F (S.region F)) := by
  obtain ⟨R,hr,B,W,pin,idx,marks,keys,paths,vertices,inner,source⟩ := wired ns fee
  have matched : R.Matches W F := ⟨keys,paths,vertices,inner,
    fun j => (source j).represents link ns⟩
  exact ⟨J,inferInstance,R,B,W,idx,matched,pin,marks,
    fun j => Classical.choice ((source j).seed link ns input (ih _ (R.child j))),
    fun _ _ _ g => ⟨R,hr,g⟩⟩

variable [DecidableEq E]

theorem Schemes.Standard.diagrams (h : M.Standard S F) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    Nonempty (M.batch.catalog.Diagrams F (S.region F)) := by
  have sound (i) (hi : i ∈ M.batch.list) : (M.batch.pattern i).Wired S F := by
    obtain ⟨b,C,hc,e⟩ := (M.present _).mp ⟨i,hi,rfl⟩
    exact h.wire b C hc _ e
  constructor
  rintro ⟨i,s⟩ m
  obtain ⟨hi,hk⟩ := (M.batch.mem i s).mp m
  exact fun fees e => Classical.choice
    ((sound _ hi s hk).2.diagram (sound _ hi s hk).1 input ih fees e)

theorem Op.Normalized.geometry {op : Op L d u v} {P : Region E} {B : Frame E → Prop}
    (h : op.Normalized H F A P B) (input : H.Input)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    Nonempty (op.Geometry F P) := by
  cases op with
  | basic => exact ⟨PUnit.unit⟩
  | rigid _ R =>
    obtain ⟨_,J,dec,S,_,rfl,_,cover⟩ := h
    have aux (q : State u v) (small : q.ThreeCapState) :
        Nonempty ((R q small).Diagrams F (S.region F)) := by
      obtain ⟨M,ok,eq⟩ := cover q small
      rw [eq]
      exact ok.diagrams input ih
    exact ⟨fun q h => Classical.choice (aux q h)⟩

theorem Program.Normalized.geometry {I : Program D L} {ts : List (Trial D)}
    (h : I.Normalized H F A ts) (input : H.Input) (ns : List N) (all : ∀ n, n ∈ ns) :
    Nonempty (∀ i, (I i).Geometry F (F i)) :=
  ⟨fun i => Classical.choice ((h.localData i).geometry input
    (fun j _ => (h.invariant input ns all j).2))⟩

end ConvexOrthogonal.SPQR.Mixed
