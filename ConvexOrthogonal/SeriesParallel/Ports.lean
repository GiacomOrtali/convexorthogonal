import ConvexOrthogonal.SeriesParallel.Partial
import ConvexOrthogonal.SeriesParallel.Summaries

/-!
§4.1 `de:state`, `le:21(b)`. Local data at the two cuts of a partial
representation. The angle indexed by a dart in Plane precedes that dart
in counterclockwise order. In PortRecord a sector follows its dart, so
the first angle is the outer sector and the other angles are recorded
starting with the sector immediately following the first dart.

The replacement theorems below concern the pole blocks, all surrounding
linear and cyclic word tests, and cost for a partition of the edge list.
They do not postulate or prove a global planar gluing theorem.
-/

namespace ConvexOrthogonal
namespace PartialShape
variable {E : Type} {G H : Plane E} {u v : PoleSpec (Dart E)}
  {p : PartialShape G} {q : PartialShape H} {d e : Dart E}

/-- Counterclockwise traversal of a vertex beginning with its designated dart. -/
def PoleOrder (G : Plane E) (d : Dart E) (block : List (Dart E)) : Prop :=
  block.head? = some d ∧ ∃ a b, a ++ b ∈ G.vertices ∧ b ++ a = block

def AtPole (G : Plane E) (d : Dart E) (u : PoleSpec (Dart E)) : Prop :=
  ∃ block, PoleOrder G d block ∧ block.Perm u.inside

def angles (p : PartialShape G) (block : List (Dart E)) :=
  block.map (fun x => (p.angle x).toNat)

def MatchesAt (p : PartialShape G) (d : Dart E) (r : PortRecord u) : Prop :=
  ∃ block, PoleOrder G d block ∧
    r.Matches block (p.angles (block.drop 1)) (p.angle d).toNat

/-- State of the two boundary words, including both port records. -/
def HasState (p : PartialShape G) (s : State u v) : Prop :=
  p.kind = s.kind ∧ summary p.L = s.L ∧ summary p.R = s.R ∧
  p.MatchesAt p.right.start s.portU ∧ p.MatchesAt p.left.start s.portV

variable {block : List (Dart E)} {r : PortRecord u}

theorem PoleOrder.positive (h : PoleOrder G d block) (p : PartialShape G) :
    ∀ x ∈ block, 1 ≤ p.angle x := by
  obtain ⟨_, a, b, hab, rfl⟩ := h
  intro x hx
  apply (p.sizes _ _).1
  apply p.partition.vertices.mem_iff.mp
  exact List.mem_flatten.mpr ⟨_, hab, List.perm_append_comm.mem_iff.mp hx⟩

private theorem sum_nat {xs : List (Dart E)} (p : PartialShape G)
    (h : ∀ x ∈ xs, 1 ≤ p.angle x) : ((p.angles xs).sum : Int) = (xs.map p.angle).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    specialize ih (fun y hy => h y (by simp [hy]))
    simp only [angles, List.map_cons, List.sum_cons, Int.natCast_add] at *
    omega

theorem PoleOrder.sum (h : PoleOrder G d block) (p : PartialShape G) :
    (p.angles block).sum = 4 := by
  have he := sum_nat p (h.positive p)
  obtain ⟨_, a, b, hab, rfl⟩ := h
  have hs := p.sectors (a ++ b) hab
  rw [List.map_append, List.sum_append] at hs he
  omega

theorem MatchesAt.spec (h : p.MatchesAt d r) :
    PoleOrder G d r.block ∧ r.insideSectors = p.angles (r.block.drop 1) ∧
    (r.alpha : Int) = p.angle d := by
  obtain ⟨b, hb, he, hi, ho⟩ := h
  have hd := hb.positive p d (by obtain ⟨t, ht⟩ := List.head?_eq_some_iff.mp hb.1; simp [ht])
  rw [he]
  exact ⟨hb, hi, by omega⟩

/-- Each outside dart requires one sector, and the final wrap back to the
first dart requires one more. Conversely, put all slack in that last sector. -/
theorem exists_match (p : PartialShape G) (d : Dart E) (u : PoleSpec (Dart E)) :
    (∃ r : PortRecord u, p.MatchesAt d r) ↔
      AtPole G d u ∧ u.outside.length + 1 ≤ p.angle d := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨⟨r.block, hr.spec.1, r.block_perm⟩, ?_⟩
    have := r.degree_lower
    have := hr.spec.2.2
    omega
  · rintro ⟨⟨b, hb, hp⟩, hsize⟩
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hb.1
    let a := (p.angle d).toNat
    let m := u.outside.length
    let inside := p.angles t
    let outside := List.replicate m 1 ++ [a - m]
    have hm : m < a := by unfold a m; omega
    have hs : outside.sum = a := by simp [outside]; omega
    have ht : inside.sum + a = 4 := by
      have hh := hb.sum p
      change a + inside.sum = 4 at hh
      omega
    have hi : ∀ z ∈ inside, 0 < z := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
      have := hb.positive p x (by simp [hx])
      omega
    have ho : ∀ z ∈ outside, 0 < z := by
      intro z hz
      simp only [outside, List.mem_append, List.mem_replicate, List.mem_singleton] at hz
      rcases hz with h | h <;> omega
    have hiLen : inside.length = t.length := by simp [inside, angles]
    let r : PortRecord u := {
      block := d :: t, rest := u.outside, sectors := inside ++ outside
      block_perm := hp, rest_perm := .refl _
      sizes := by simp [outside, hiLen, m]; omega
      positive := by
        intro z hz
        exact (List.mem_append.mp hz).elim (hi z) (ho z)
      total := by rw [List.sum_append, hs, ht] }
    refine ⟨r, d :: t, hb, rfl, ?_, ?_⟩
    · change (inside ++ outside).take ((d :: t).length - 1) = inside
      exact List.take_left' (by simp [hiLen])
    · change ((inside ++ outside).drop ((d :: t).length - 1)).sum = a
      rw [List.drop_left' (by simp [hiLen])]
      exact hs

/-- Feasibility of assigning a state, without assuming that outside sector
subdivisions exist. A representation may have several such states. -/
theorem exists_state (p : PartialShape G) (u v : PoleSpec (Dart E)) :
    (∃ s : State u v, p.HasState s) ↔
      (AtPole G p.right.start u ∧ u.outside.length + 1 ≤ p.alphaU) ∧
      (AtPole G p.left.start v ∧ v.outside.length + 1 ≤ p.alphaV) := by
  unfold alphaU alphaV
  rw [← exists_match, ← exists_match]
  constructor
  · rintro ⟨s, _, _, _, hu, hv⟩
    exact ⟨⟨s.portU,hu⟩, ⟨s.portV,hv⟩⟩
  · rintro ⟨⟨ru, hu⟩, ⟨rv, hv⟩⟩
    let s : State u v := {
      portU := ru, portV := rv, kind := p.kind
      L := summary p.L, R := summary p.R
      realL := ⟨p.L,p.left_ok,rfl⟩, realR := ⟨p.R,p.right_ok,rfl⟩
      balance := by rw [hu.spec.2.2, hv.spec.2.2]; exact p.balance }
    exact ⟨s, rfl, rfl, rfl, hu, hv⟩

/-- Identical pole data can be used without choosing new subdivisions. -/
theorem MatchesAt.replace (hp : p.MatchesAt d r) (hq : q.MatchesAt e r) :
    d = e ∧ p.angle d = q.angle e ∧
    p.angles (r.block.drop 1) = q.angles (r.block.drop 1) ∧
    PoleOrder G d r.block ∧ PoleOrder H e r.block := by
  obtain ⟨hb, hi, ho⟩ := hp.spec
  obtain ⟨hb', hi', ho'⟩ := hq.spec
  exact ⟨Option.some.inj (hb.1.symm.trans hb'.1), ho.symm.trans ho',
    hi.symm.trans hi', hb, hb'⟩

/-- Comparing full counts is stronger than comparing pass/fail for the
two tests. Cyclic tests use Counts.cyclicTT and Counts.cyclicFF. -/
def SameInContext (w z : Word) : Prop :=
  ∀ a b : Word, Counts.read (a ++ w ++ b) = Counts.read (a ++ z ++ b)

theorem same_context {t : PathType} {w z : Word} (hw : Admissible t w)
    (hz : Admissible t z) (he : summary w = summary z) : SameInContext w z := by
  have h : Counts.read w = Counts.read z := by
    rw [← Counts.recover_summary t w hw, ← Counts.recover_summary t z hz, he]
  intro a b
  simp only [← Counts.merge_read, h]

/-- The linear word visible to the parent has unchanged summary and
admissibility. Empty intervening words need no special treatment. -/
theorem SameInContext.linear {w z : Word} (h : SameInContext w z) (a b : Word) (t : PathType) :
    summary (a ++ w ++ b) = summary (a ++ z ++ b) ∧
    (Admissible t (a ++ w ++ b) ↔ Admissible t (a ++ z ++ b)) ∧
    caps (a ++ w ++ b) = caps (a ++ z ++ b) := by
  have he := h a b
  have hs : summary (a ++ w ++ b) = summary (a ++ z ++ b) := congrArg Counts.info he
  have ht : pairs .T .T (a ++ w ++ b) = pairs .T .T (a ++ z ++ b) := congrArg Counts.tt he
  have hf : caps (a ++ w ++ b) = caps (a ++ z ++ b) := congrArg Counts.ff he
  refine ⟨hs, ?_, hf⟩
  have hn : NoPair t.critical (a ++ w ++ b) ↔ NoPair t.critical (a ++ z ++ b) := by
    cases t with
    | I => exact congrArg (· = 0) hf |> Iff.of_eq
    | O => exact congrArg (· = 0) ht |> Iff.of_eq
  rw [Admissible, Admissible, hn, hf]

/-- At a complete face, neither the rotation equation nor the cyclic
forbidden-pair test changes. The closing pair participates in both counts. -/
theorem SameInContext.cyclic {w z : Word} (h : SameInContext w z) (a b : Word) (t : PathType) :
    rot (a ++ w ++ b) = rot (a ++ z ++ b) ∧
    (CyclicNoPair t.critical (a ++ w ++ b) ↔ CyclicNoPair t.critical (a ++ z ++ b)) ∧
    cyclicCaps (a ++ w ++ b) = cyclicCaps (a ++ z ++ b) := by
  have he := h a b
  have ht : cyclicPairs .T .T (a ++ w ++ b) = cyclicPairs .T .T (a ++ z ++ b) :=
    congrArg Counts.cyclicTT he
  have hf : cyclicCaps (a ++ w ++ b) = cyclicCaps (a ++ z ++ b) := congrArg Counts.cyclicFF he
  refine ⟨congrArg Summary.r (congrArg Counts.info he), ?_, hf⟩
  cases t with
  | I => exact congrArg (· = 0) hf |> Iff.of_eq
  | O => exact congrArg (· = 0) ht |> Iff.of_eq

variable {s : State u v}

/-- `le:21(b)`, equality of all data used in the two surrounding faces. -/
theorem HasState.replace (hp : p.HasState s) (hq : q.HasState s) :
    p.kind = q.kind ∧ SameInContext p.L q.L ∧ SameInContext p.R q.R ∧
    p.right.start = q.right.start ∧ p.left.start = q.left.start ∧
    p.alphaU = q.alphaU ∧ p.alphaV = q.alphaV ∧
    p.angles (s.portU.block.drop 1) = q.angles (s.portU.block.drop 1) ∧
    p.angles (s.portV.block.drop 1) = q.angles (s.portV.block.drop 1) := by
  obtain ⟨kp, lp, rp, up, vp⟩ := hp
  obtain ⟨kq, lq, rq, uq, vq⟩ := hq
  have hk := kp.trans kq.symm
  have hl : Admissible p.kind.left q.L := by rw [hk]; exact q.left_ok
  have hr : Admissible p.kind.right q.R := by rw [hk]; exact q.right_ok
  obtain ⟨hu, au, iu, _⟩ := up.replace uq
  obtain ⟨hv, av, iv, _⟩ := vp.replace vq
  exact ⟨hk, same_context p.left_ok hl (lp.trans lq.symm),
    same_context p.right_ok hr (rp.trans rq.symm), hu, hv, au, av, iu, iv⟩

/-- Cost change on the edge list of the surrounding graph. The partition
and the unchanged bend counts outside H are the only premises. -/
theorem replace_cost (parent : Plane E) (before after : Shape E)
    (h : G.edges.Perm H.edges) (outside : List E)
    (partition : parent.edges.Perm (outside ++ G.edges))
    (ho : ∀ e ∈ outside, (before.bends e).length = (after.bends e).length)
    (hp : ∀ e ∈ G.edges, (before.bends e).length = (p.shape.bends e).length)
    (hq : ∀ e ∈ H.edges, (after.bends e).length = (q.shape.bends e).length) :
    parent.cost after = parent.cost before + H.cost q.shape - G.cost p.shape := by
  have perm (xs ys : List Nat) (he : xs.Perm ys) : xs.sum = ys.sum := by
    induction he with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp; omega
    | trans _ _ hi hj => exact hi.trans hj
  unfold Plane.cost
  have partition' := partition.trans ((List.Perm.refl outside).append h)
  rw [perm _ _ (partition'.map (fun e => (after.bends e).length)),
    perm _ _ (partition.map (fun e => (before.bends e).length)),
    List.map_append, List.map_append, List.sum_append, List.sum_append]
  rw [List.map_congr_left ho, List.map_congr_left hp, List.map_congr_left hq]
  omega

end PartialShape
end ConvexOrthogonal

