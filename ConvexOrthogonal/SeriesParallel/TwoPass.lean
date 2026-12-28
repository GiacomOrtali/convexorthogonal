import ConvexOrthogonal.SeriesParallel.PlanEdges

/-! §4.5 le:all-tables. Store both orders of the poles for each
directed message. Each update uses only the incoming lists, with no
recursive call to construct a plan or to generate embeddings. -/
namespace ConvexOrthogonal.SPQR
open Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D}

abbrev Packet {D : Data N E V} (L : Ports D) (d : Direction D.tree) :=
  Entry L (d,false) × Entry L (d,true)

abbrev Message {D : Data N E V} (L : Ports D) := (d : Direction D.tree) × Packet L d

namespace Instructions
variable [DecidableEq (Direction D.tree)] [DecidableEq E]

def fetch (m : Message L) (i : Wire D) : Entry L i := by
  obtain ⟨d,b⟩ := i
  obtain ⟨c,x,y⟩ := m
  exact if h : c = d then by
    subst c
    cases b
    · exact x
    · exact y
  else []

omit [DecidableEq E] in
theorem fetch_packet (f : ∀ i : Wire D, Entry L i) (i : Wire D) :
    fetch (L := L) ⟨i.1,f (i.1,false),f (i.1,true)⟩ i = f i := by
  rcases i with ⟨i,_|_⟩ <;> simp [fetch]

def rule (I : Instructions D L) (three : Bool) : Rule D.tree (Message L) :=
  fun d incoming =>
    let read : (j : Wire D) → d.Child j.1 → Entry L j :=
      fun j h => fetch (incoming j.1 h) j
    ⟨d,(I (d,false)).step three read,(I (d,true)).step three read⟩

def run (I : Instructions D L) (three : Bool) (order : List (Direction D.tree)) :=
  order.foldl (write (I.rule three)) (fun d => ⟨d,[],[]⟩)

def result (I : Instructions D L) (three : Bool) (order : List (Direction D.tree))
    (i : Wire D) : Entry L i :=
  fetch (I.run three order i.1) i

variable (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns) (three : Bool)

/-- Used only in the proof. Constructing whole plans is unnecessary
when running the algorithm. -/
noncomputable def target (d : Direction D.tree) : Message L :=
  ⟨d,(I.expand ns all (d,false)).evaluate three,(I.expand ns all (d,true)).evaluate three⟩

theorem target_read (i : Wire D) :
    fetch (I.target ns all three i.1) i = (I.expand ns all i).evaluate three :=
  fetch_packet (fun j => (I.expand ns all j).evaluate three) i

theorem target_fixed (d : Direction D.tree) :
    I.target ns all three d = I.rule three d (fun c _ => I.target ns all three c) := by
  have one (i : Wire D) :
      (I.expand ns all i).evaluate three = (I i).step three
        (fun j _ => fetch (I.target ns all three j.1) j) := by
    rw [expand]
    simp only [target_read]
    exact ((I i).step_tree three _).symm
  unfold rule target
  exact congrArg (Sigma.mk d) (Prod.ext (one (d,false)) (one (d,true)))

variable {order : List (Direction D.tree)}

theorem computed (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (i : Wire D) : I.result three order i = (I.expand ns all i).evaluate three := by
  have eq : I.run three order = I.target ns all three :=
    Direction.unique ns all _ (all_messages (I.rule three) (fun d => ⟨d,[],[]⟩)
      order ok nd full) (I.target_fixed ns all three)
  rw [result,eq,target_read]

theorem le_all_tables (ok : order.Pairwise Ready) (nd : order.Nodup) (full : ∀ d, d ∈ order)
    (i : Wire D) (s : State (L i).1 (L i).2) (hs : three = true → s.ThreeCapState) :
    Rows.read (I.result three order i) s =
      Table.minimum ((I.expand ns all i).attains three s) := by
  rw [I.computed ns all three ok nd full]
  exact Plan.minimum_cost (I.owns ns all i).1 hs

theorem two_pass_costs (root : N) (ds : List (Direction D.tree))
    (nd : ds.Nodup) (full : ∀ d, d ∈ ds) :
    ∃ up down, (up ++ down).Perm ds ∧ (∀ d ∈ up, ¬d.contains root) ∧
      (∀ d ∈ down, d.contains root) ∧ (up ++ down).length + 2 ≤ 2 * ns.length ∧
      ∀ (i : Wire D) (s : State (L i).1 (L i).2), (three = true → s.ThreeCapState) →
        Rows.read (I.result three (up ++ down) i) s =
          Table.minimum ((I.expand ns all i).attains three s) := by
  obtain ⟨up,down,perm,a,b,h⟩ := Direction.two_passes root ns all ds
  exact ⟨up,down,perm,a,b,perm.length_eq ▸ Direction.number_of_writes root ns all ds nd,
    I.le_all_tables ns all three h (perm.symm.nodup nd) (fun d => perm.mem_iff.mpr (full d))⟩
end Instructions
end ConvexOrthogonal.SPQR
