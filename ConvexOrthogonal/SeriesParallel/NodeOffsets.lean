import ConvexOrthogonal.SeriesParallel.NodeAnchors

/-!
§2 de:5 and §4.5 le:all-tables. Direct addresses for a tree in
which each node i is replaced by a block of count i new nodes.
Suffix sums assign disjoint intervals to the blocks. No search
through earlier nodes is needed to evaluate a refined number.
-/
namespace ConvexOrthogonal.SPQR.BlockNumbers
open Meter
variable {N : Type}

structure Buffer where
  data : Array (Option Nat)
  next : Nat

variable (j : Addresses N) (count : N → Nat)

def initial : Buffer := ⟨j.empty _,0⟩
def extend (i : N) (b : Buffer) : Buffer :=
  ⟨j.store b.data i b.next,b.next + count i⟩
def build (ns : List N) := ns.foldr (extend j count) (initial j)
def base (b : Buffer) (i : N) := (j.get b.data i).getD 0

def Good (b : Buffer) (ns : List N) :=
  b.data.size = j.size ∧
  (∀ i ∈ ns, base j b i + count i ≤ b.next) ∧
  ∀ i ∈ ns, ∀ k ∈ ns, i ≠ k →
    base j b i + count i ≤ base j b k ∨ base j b k + count k ≤ base j b i

theorem good {ns : List N} (nd : ns.Nodup) : Good j count (build j count ns) ns := by
  induction ns with
  | nil => exact ⟨Array.size_replicate,by simp,by simp⟩
  | cons i l ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨size,bound,dis⟩ := ih nd
    let b := build j count l
    have e : base j (extend j count i b) i = b.next := by
      rw [base,extend,j.same size]
      rfl
    have same (x) (hx : x ∈ l) : base j (extend j count i b) x = base j b x := by
      have ne : i ≠ x := fun a => fresh (a ▸ hx)
      rw [base,extend,j.other ne]
      rfl
    change Good j count (extend j count i b) (i :: l)
    refine ⟨(j.size_store _ _).trans size,?_,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · rw [e]; exact Nat.le_refl _
      · rw [same _ hx]
        exact Nat.le_trans (bound x hx) (Nat.le_add_right _ _)
    · intro x mx y my ne
      rcases List.mem_cons.mp mx with rfl|hx
      · have hy' := (List.mem_cons.mp my).resolve_left (Ne.symm ne)
        rw [e,same _ hy']
        exact .inr (bound _ hy')
      rcases List.mem_cons.mp my with rfl|hy
      · rw [e,same _ hx]
        exact .inl (bound _ hx)
      · rw [same _ hx,same _ hy]
        exact dis x hx y hy ne

theorem next_eq (ns : List N) : (build j count ns).next = (ns.map count).sum := by
  induction ns with
  | nil => rfl
  | cons i ns ih =>
    change (build j count ns).next + count i = _
    rw [ih,List.map_cons,List.sum_cons,Nat.add_comm]

def measured : List N → Run Buffer
  | [] => (Run.pure (initial j)).pay .allocate j.size
  | i :: l => (((measured l).map (extend j count i)).pay .store).pay .add

theorem measured_eq (ns : List N) :
    (measured j count ns).out = build j count ns ∧
    (measured j count ns).count .allocate = j.size ∧
    (measured j count ns).count .store = ns.length ∧
    (measured j count ns).count .add = ns.length := by
  induction ns with
  | nil => simp [measured,build,Run.pure,Run.pay]
  | cons i ns ih =>
    obtain ⟨e,x,y,z⟩ := ih
    change (measured j count (i::ns)).out = extend j count i (build j count ns) ∧ _
    simp [measured,Run.map,Run.pay,e,x,y,z]

def charge (ns : List N) :=
  let work := measured j count ns
  work.count .allocate + work.count .store + work.count .add

theorem charge_eq (ns : List N) : charge j count ns = j.size + 2*ns.length := by
  obtain ⟨_,x,y,z⟩ := measured_eq j count ns
  simp only [charge,x,y,z]
  omega

end ConvexOrthogonal.SPQR.BlockNumbers
