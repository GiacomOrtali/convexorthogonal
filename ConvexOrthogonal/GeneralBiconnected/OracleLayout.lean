import ConvexOrthogonal.GeneralBiconnected.OracleChildren
import ConvexOrthogonal.GeneralBiconnected.StateCompatibility

/-! §5.3, sec:oracle-network. A list of vertex incidences, the two open
routes, the internal face walks, and any inactive quadrilaterals determine
a Common.Choice. Masked routes can have fixed and free entries. For a
type-O request the resulting side has at most three caps. -/
namespace ConvexOrthogonal.Oracle
open Prescriptions Common
variable {D K E : Type} {u v : PoleSpec (Dart E)}

structure Layout (D K E : Type) where
  child : K → Child E
  keys : List K
  vertices : List (List D)
  paid : List (D × D)
  prescription : D → Source
  left : List (Atom D K)
  right : List (Atom D K)
  inner : List (List (Atom D K))
  inactive : List (List (Atom D K))
  lensFees : List Nat

namespace Layout
variable (A : Layout D K E) (q : State u v)

def leftRow : Row D K := (.path q.kind.left q.L,A.left)
def rightRow : Row D K := (.path q.kind.right q.R,A.right)
def rows : List (Row D K) :=
  A.leftRow q :: A.rightRow q ::
    (A.inner.map (fun x => (.cycle .I,x)) ++ A.inactive.map (fun x => (.inactive,x)))

/-- The free and prescribed retained sectors, and both sides of each
fixed child. An omitted sector is confined to its vertex equation. -/
def inventory : List (Atom D K) :=
  (A.vertices.flatten.filter (fun d => (A.prescription d).corner.isSome)).map Sum.inl ++
    A.keys.flatMap (fun k => [.inr (k,.left),.inr (k,.right)])

structure Indexed : Prop where
  keys : A.keys.Nodup
  all : ∀ k, k ∈ A.keys
  vertices : A.vertices.flatten.Nodup
  degree : ∀ l ∈ A.vertices, 2 ≤ l.length
  paid : A.paid.Nodup
  charged : ∀ z ∈ A.paid, [z.1,z.2] ∈ A.vertices ∧
    (A.prescription z.1).offset = 0 ∧ (A.prescription z.2).offset = 0
  corners : ((A.rows q).flatMap Prod.snd).Perm A.inventory
  left : A.left ≠ []
  right : A.right ≠ []
  types : ∀ a ∈ A.rows q, Aligned (roles A.child) a
  query : q.ThreeCapState

def offset (n : K → Nat) := A.lensFees.sum + (A.keys.map n).sum

def network (s : Requests A.child) (n : K → Nat) : Choice D where
  vertices := A.vertices
  paid := A.paid
  p := A.prescription
  rows := (A.rows q).map (compile (fixed A.child s))
  offset := A.offset n

def Checks (r : D → Option Letter) (W : Words K) :=
  (∀ l ∈ A.vertices, SectorSum l r ∧ ∀ d ∈ l, (A.prescription d).Allows (r d)) ∧
  ∀ a ∈ A.rows q, a.1.accepts (line r W a)

variable {A q} {a : Row D K} {s : Requests A.child} {n : K → Nat}
  {W V : Words K} {r : D → Option Letter}

theorem Indexed.corner (h : A.Indexed q) (ha : a ∈ A.rows q) {d : D}
    (hd : Sum.inl d ∈ a.2) : (A.prescription d).corner ≠ none ∧ ∃ l ∈ A.vertices, d ∈ l := by
  have hm := h.corners.mem_iff.mp (List.mem_flatMap.mpr ⟨a,ha,hd⟩)
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨x,hx,eq⟩ := List.mem_map.mp hm
    obtain rfl := Sum.inl.inj eq
    obtain ⟨mem,ok⟩ := List.mem_filter.mp hx
    exact ⟨by intro eq; rw [eq] at ok; contradiction,List.mem_flatten.mp mem⟩
  · obtain ⟨k,_,bad⟩ := List.mem_flatMap.mp hm
    simp at bad

theorem Indexed.valid (h : A.Indexed q) (ha : a ∈ A.rows q) : a.1.Valid a.2.length := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨List.length_pos_iff.mpr h.left,q.realL⟩
  rcases List.mem_cons.mp ha with rfl | ha
  · exact ⟨List.length_pos_iff.mpr h.right,q.realR⟩
  rcases List.mem_append.mp ha with hm | hm <;>
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hm <;> trivial

theorem Indexed.network (h : A.Indexed q) (s : Requests A.child) (n : K → Nat) :
    (A.network q s n).Indexed := by
  refine ⟨h.degree,h.charged,?_,?_⟩
  · intro a ha d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact h.corner hx ((mem_compile _ _ _).mp hd)
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact compile_valid _ (h.valid hx)

theorem network_valid :
    (A.network q s n).Valid r ↔ A.Checks q r (fixed A.child s) := by
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h a ha
    rw [← read_compile]
    exact h _ (List.mem_map_of_mem ha)
  · intro h a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    rw [read_compile]
    exact h _ hx

theorem Checks.restore (ok : A.Checks q r W) (h : A.Indexed q)
    (im : ImprovesAll (roles A.child) V W) : A.Checks q r V :=
  ⟨ok.1,fun a ha => preserve r (h.types a ha) im (ok.2 a ha)⟩

theorem Checks.sides (ok : A.Checks q r W) (h : A.Indexed q) :
    Chain.Bounded 3 q.kind.left (line r W (A.leftRow q)) ∧
    Chain.Bounded 3 q.kind.right (line r W (A.rightRow q)) ∧
    ∃ t : State u v, t.DominatesState q ∧ t.ThreeCapState ∧
      t.L = summary (line r W (A.leftRow q)) ∧ t.R = summary (line r W (A.rightRow q)) := by
  obtain ⟨hl,dl⟩ := bounded_request (t:=q.kind.left) (q:=q.L)
    (ok.2 _ List.mem_cons_self) h.query.1
  obtain ⟨hr,dr⟩ := bounded_request (t:=q.kind.right) (q:=q.R)
    (ok.2 _ (List.mem_cons_of_mem _ List.mem_cons_self)) h.query.2
  obtain ⟨t,dom,a,b⟩ := q.replace_summaries ⟨_,hl.1,rfl⟩ ⟨_,hr.1,rfl⟩ dl dr
  exact ⟨hl,hr,t,dom,State.three_cap_of_dominates dom h.query,a,b⟩

theorem Checks.inner (ok : A.Checks q r W) {xs} (hx : xs ∈ A.inner) :
    Join.Closed .I (line r W (.cycle .I,xs)) :=
  ok.2 (.cycle .I,xs) (by simp [rows,hx])

theorem Checks.mask (ok : A.Checks q r W) (ha : a ∈ A.rows q) (hm : a.1.mask) :
    line r W a = [] := by
  have hh := ok.2 _ ha
  cases hc : a.1 with
  | inactive => rw [hc] at hh; exact hh
  | cycle => rw [hc] at hm; contradiction
  | path t k =>
    rw [hc] at hh hm
    exact List.head?_eq_none_iff.mp
      (hh.2.2.elim id fun z => (z.1 hm).elim)

end Layout
end ConvexOrthogonal.Oracle
