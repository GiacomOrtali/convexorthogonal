import ConvexOrthogonal.GeneralBiconnected.OracleRestriction

/-! §5.3, reading complete port records. Each sector in a record
follows its dart, while a shape indexes the angle by the next dart.
At a parent pole the exterior sectors of the parent record are kept
individually. They replace the single exterior sector of the partial
representation before rotating the list to a child's first dart. -/

namespace ConvexOrthogonal.Oracle
open PartialShape
variable {E : Type} {G : Plane E} {i : Item E} {u v p : PoleSpec (Dart E)}
  {a : PortRecord p} {q : State u v} {b : Series.Branch G}

namespace Angles

def next (ds : List (Dart E)) := ds.drop 1 ++ ds.take 1

theorem next_perm (ds : List (Dart E)) : (next ds).Perm ds := by
  rw [next]
  exact List.perm_append_comm.trans (List.Perm.of_eq (List.take_append_drop _ _))

/-- The lookup is by entering dart, so that the last record sector
is the one before the first dart. -/
def Before (a : PortRecord p) (d : Dart E) (n : Nat) :=
  ∃ g : Dart E → Nat, a.sectors = (next a.order).map g ∧ d ∈ a.order ∧ g d = n

def Agrees (i : Item E) (g : Dart E → Nat) :=
  ∀ d ∈ Plane.darts i.1.edges, d ≠ i.2.right.start → d ≠ i.2.left.start →
    g d = (i.2.angle d).toNat

/-- Only the two omitted exterior sectors need subdivision. -/
def Trace (i : Item E) (a : PortRecord p) :=
  ∃ g, a.sectors = (next a.order).map g ∧ Agrees i g

theorem Trace.read (h : Trace i a) {d n} (seen : Before a d n)
    (mem : d ∈ Plane.darts i.1.edges) (nr : d ≠ i.2.right.start)
    (nl : d ≠ i.2.left.start) : n = (i.2.angle d).toNat := by
  obtain ⟨g,hg,ok⟩ := h
  obtain ⟨f,hf,hd,rfl⟩ := seen
  exact (List.map_inj_left.mp (hf.symm.trans hg) d ((next_perm _).mem_iff.mpr hd)).trans
    (ok d mem nr nl)

private theorem fill (base : Dart E → Nat) {ds : List (Dart E)} (nd : ds.Nodup)
    (xs : List Nat) (len : ds.length = xs.length) :
    ∃ f, ds.map f = xs ∧ ∀ d ∉ ds, f d = base d := by
  classical
  induction ds generalizing xs with
  | nil => exact ⟨base,(List.length_eq_zero_iff.mp len.symm).symm,fun _ _ => rfl⟩
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
      obtain ⟨f,eq,rest⟩ := ih nd xs (Nat.succ.inj len)
      let g := fun i => if i = d then x else f i
      have eg : ds.map g = ds.map f := List.map_congr_left (fun i hi =>
        ite_eq_right (fun e : i = d => out (e ▸ hi)))
      refine ⟨g,?_,?_⟩
      · rw [List.map_cons,eg,eq]
        simp [g]
      · intro i hi
        simp only [List.mem_cons,not_or] at hi
        simp [g,hi.1,rest i hi.2]

theorem inside {g : Dart E → Nat} {d : Dart E} {ds}
    (read : a.sectors = (next a.order).map g) (eq : a.block = d :: ds) :
    a.insideSectors = ds.map g := by
  rw [PortRecord.insideSectors,read,PortRecord.order,eq]
  simp only [next,List.cons_append,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.append_assoc,List.map_append,List.length_cons,Nat.add_sub_cancel]
  exact List.take_left' (by simp)

def Fresh (i : Item E) (p : PoleSpec (Dart E)) :=
  ∀ d ∈ p.outside, d ∉ Plane.darts i.1.edges

theorem trace {d : Dart E} (h : i.2.MatchesAt d a)
    (start : d = i.2.right.start ∨ d = i.2.left.start) (fresh : Fresh i p) :
    Trace i a := by
  obtain ⟨g,hg,out⟩ := fill (fun x => (i.2.angle x).toNat)
    ((next_perm a.order).symm.nodup a.nodup) a.sectors
    ((next_perm a.order).length_eq.trans a.sizes.symm)
  obtain ⟨ds,eq⟩ := List.head?_eq_some_iff.mp h.spec.1.1
  have he := (inside hg.symm eq).symm.trans h.spec.2.1
  rw [eq,List.drop_succ_cons,List.drop_zero] at he
  refine ⟨g,hg.symm,?_⟩
  intro x mem nr nl
  by_cases hx : x ∈ a.order
  · rcases List.mem_append.mp hx with hm | hm
    · rw [eq] at hm
      rcases List.mem_cons.mp hm with rfl | m
      · exact (start.elim nr nl).elim
      · exact List.map_inj_left.mp he _ m
    · exact (fresh x (a.rest_perm.mem_iff.mp hm) mem).elim
  · exact out _ (fun h => hx ((next_perm _).mem_iff.mp h))

/-- Information recovered from the parent for a single child block.
The two tests of equality are exactly the local data used by the
restriction theorem. -/
structure Read (i : Item E) (b : Series.Branch G) (a : PortRecord p) : Prop where
  block : a.block = b.darts
  inside : a.insideSectors = i.2.angles b.tail
  trace : Trace i a

/-- Incidences only. The block starts either at an ordinary vertex,
or on the parent block at one of its two poles. -/
def AtBoundary {s : PoleSpec (Dart E)} (c : PortRecord s) (b : Series.Branch G)
    (p : PoleSpec (Dart E)) :=
  ∃ l r, c.block = l ++ b.darts ++ r ∧ (r ++ c.rest ++ l).Perm p.outside

def Frame (i : Item E) (q : State u v) (b : Series.Branch G) (p : PoleSpec (Dart E)) :=
  b.darts.Perm p.inside ∧
  ((∃ xs, PoleOrder i.1 b.d (b.darts ++ xs) ∧ xs.Perm p.outside) ∨
    AtBoundary q.portU b p ∨ AtBoundary q.portV b p)

private theorem make {xs : List (Dart E)} {g : Dart E → Nat} (ok : Agrees i g)
    (bp : b.darts.Perm p.inside) (rp : xs.Perm p.outside)
    (inner : b.tail.map g = i.2.angles b.tail)
    (pos : ∀ n ∈ (b.darts ++ xs).map g, 0 < n)
    (sum : ((b.darts ++ xs).map g).sum = 4) :
    ∃ a : PortRecord p, Read i b a := by
  have h := next_perm (b.darts ++ xs)
  let a : PortRecord p := {
    block := b.darts, rest := xs, sectors := (next (b.darts ++ xs)).map g
    block_perm := bp, rest_perm := rp
    sizes := by rw [List.length_map,h.length_eq]
    positive := fun n hn => pos n ((h.map g).mem_iff.mp hn)
    total := (h.map g).sum_eq.trans sum }
  exact ⟨a,rfl,(inside (a:=a) (g:=g) rfl rfl).trans inner,⟨g,rfl,ok⟩⟩

private theorem pole {s : PoleSpec (Dart E)} {c : PortRecord s} {d}
    (bp : b.darts.Perm p.inside) (h : i.2.MatchesAt d c)
    (start : d = i.2.right.start ∨ d = i.2.left.start)
    (fresh : Fresh i s) (atPole : AtBoundary c b p) :
    ∃ a : PortRecord p, Read i b a := by
  obtain ⟨g,hg,ok⟩ := trace h start fresh
  obtain ⟨l,r,eq,ext⟩ := atPole
  have perm : (b.darts ++ (r ++ c.rest ++ l)).Perm c.order := by
    rw [PortRecord.order,eq]
    simpa only [List.append_assoc] using
      (List.perm_append_comm (l₁:=b.darts ++ r ++ c.rest) (l₂:=l))
  have mapPerm : ((b.darts ++ (r ++ c.rest ++ l)).map g).Perm c.sectors := by
    rw [hg]
    exact (perm.trans (next_perm _).symm).map _
  apply make ok bp ext _ (fun n hn => c.positive n (mapPerm.mem_iff.mp hn))
    (mapPerm.sum_eq.trans c.total)
  obtain ⟨ds,hd⟩ := List.head?_eq_some_iff.mp h.spec.1.1
  have he := (inside hg hd).symm.trans h.spec.2.1
  rw [hd,List.drop_succ_cons,List.drop_zero] at he
  apply List.map_congr_left
  intro x hx
  have sub : x ∈ c.block.drop 1 := by
    rw [eq,Series.Branch.darts]
    cases l <;> simp [hx]
  rw [hd,List.drop_succ_cons,List.drop_zero] at sub
  exact List.map_inj_left.mp he _ sub

theorem Frame.read (h : Frame i q b p) (ports : Ports q i)
    (fu : Fresh i u) (fv : Fresh i v) : ∃ a : PortRecord p, Read i b a := by
  obtain ⟨bp,⟨xs,ord,rp⟩ | hu | hv⟩ := h
  · let g := fun x => (i.2.angle x).toNat
    apply make (g:=g) (i:=i) (fun _ _ _ _ => rfl) bp rp rfl _ (ord.sum i.2)
    intro n hn
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hn
    have := ord.positive i.2 x hx
    unfold g
    omega
  · exact pole bp ports.2.1 (.inl rfl) fu hu
  · exact pole bp ports.2.2 (.inr rfl) fv hv

end Angles
end ConvexOrthogonal.Oracle
