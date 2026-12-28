import ConvexOrthogonal.Preliminaries.Expansions

/-! §4.4 le:all-tables, §5.6. A two-pass schedule for an arbitrary finite
tree. Sorting by component size is only a witness of existence. The evaluation
theorem applies to any dependency-respecting listing, including DFS order.
No running-time bound for finding an order is claimed here. -/
namespace ConvexOrthogonal.SPQR
variable {N : Type}

structure Direction (T : Tree N) where
  src : N
  dst : N
  edge : T.adj src dst

namespace Direction
variable {T : Tree N}
def Child (d c : Direction T) := c.dst = d.src ∧ c.src ≠ d.dst
def contains (d : Direction T) (x : N) := T.side d.src d.dst x

theorem Child.subset {d c : Direction T} (h : d.Child c) {x : N} (hc : c.contains x) :
    d.contains x := by
  have he := c.edge
  unfold contains at hc
  rw [h.1] at he hc
  exact Tree.nested he h.2 hc

theorem Child.strict {d c : Direction T} (h : d.Child c) : ¬ c.contains d.src := by
  rw [← h.1]
  exact T.bridge c.edge

open Classical in
noncomputable def weight (nodes : List N) (d : Direction T) : Nat :=
  nodes.countP fun x => decide (d.contains x)

theorem Child.smaller {d c : Direction T} (h : d.Child c) (nodes : List N) (hs : d.src ∈ nodes) :
    weight nodes c < weight nodes d := by
  classical
  have bound (ns : List N) : weight ns c ≤ weight ns d ∧
      (d.src ∈ ns → weight ns c < weight ns d) := by
    induction ns with
    | nil => simp [weight]
    | cons x xs ih =>
      have lt : x = d.src → d.contains x ∧ ¬ c.contains x := by
        rintro rfl
        exact ⟨Tree.side_start,h.strict⟩
      have inc : c.contains x → d.contains x := fun hx => h.subset hx
      simp only [weight, List.countP_cons, decide_eq_true_eq, List.mem_cons] at ih ⊢
      by_cases eq : d.src = x
      · obtain ⟨hd,hc⟩ := lt eq.symm
        simp [eq,hc,hd]
        omega
      · simp only [eq, false_or]
        by_cases hc : c.contains x
        · simp only [hc, inc hc, ite_true]
          exact ⟨Nat.succ_le_succ ih.1,fun hm => Nat.succ_lt_succ (ih.2 hm)⟩
        · simp only [ite_eq_right hc]
          split <;> omega
  exact (bound nodes).2 hs

/-- An edge pointing towards the root never needs a message pointing away. -/
def Ready (d c : Direction T) := ¬ d.Child c

open Classical in
theorem two_passes (root : N) (nodes : List N) (all : ∀ x, x ∈ nodes)
    (edges : List (Direction T)) :
    ∃ up down : List (Direction T), (up ++ down).Perm edges ∧
      (∀ e ∈ up, ¬ e.contains root) ∧ (∀ e ∈ down, e.contains root) ∧
      (up ++ down).Pairwise Ready := by
  let le (d c : Direction T) := decide (weight nodes d ≤ weight nodes c)
  let es := edges.mergeSort le
  have sorted : es.Pairwise (fun a b => le a b = true) := by
    apply List.pairwise_mergeSort
    · simp [le]; intros; omega
    · simp [le]; intros; omega
  have ok : es.Pairwise Ready := by
    apply sorted.imp
    intro d c hd hc
    exact Nat.not_lt_of_ge (of_decide_eq_true hd) (hc.smaller nodes (all _))
  let p (d : Direction T) := decide (¬ d.contains root)
  refine ⟨es.filter p, es.filter (fun x => !p x),
    (List.filter_append_perm p es).trans (List.mergeSort_perm edges le), ?_,?_,?_⟩
  · intro e he
    exact of_decide_eq_true (List.mem_filter.mp he).2
  · intro e he
    simpa [p] using (List.mem_filter.mp he).2
  · refine List.pairwise_append.mpr ⟨ok.filter _,ok.filter _,?_⟩
    intro d hd c hc h
    have hu : ¬ d.contains root := of_decide_eq_true (List.mem_filter.mp hd).2
    have hv : c.contains root := by simpa [p] using (List.mem_filter.mp hc).2
    exact hu (h.subset hv)

section Evaluation
variable {M : Type} [DecidableEq (Direction T)]

/-- A message update can read only the incoming messages from children. -/
abbrev Rule (T : Tree N) (M : Type) :=
  (d : Direction T) → ((c : Direction T) → d.Child c → M) → M

def write (f : Rule T M) (tab : Direction T → M) (d : Direction T) : Direction T → M :=
  fun i => if i = d then f d (fun c _ => tab c) else tab i

theorem pass_correct (f : Rule T M) (tab : Direction T → M) (es : List (Direction T))
    (ok : es.Pairwise Ready) (nd : es.Nodup)
    (fixed : ∀ d, d ∉ es → tab d = f d (fun c _ => tab c))
    (closed : ∀ d, d ∉ es → ∀ c, d.Child c → c ∉ es) :
    let out := es.foldl (write f) tab
    ∀ d, out d = f d (fun c _ => out c) := by
  induction es generalizing tab with
  | nil => exact fun d => fixed d (by simp)
  | cons d ds ih =>
    obtain ⟨hne,hn⟩ := List.nodup_cons.mp nd
    obtain ⟨hd,hs⟩ := List.pairwise_cons.mp ok
    have self : ¬ d.Child d := by
      intro h
      exact h.2 h.1.symm
    have nochild (i) (hi : i ∉ ds) (c) (hc : i.Child c) : c ∉ d :: ds := by
      by_cases h : i = d
      · subst i
        simp only [List.mem_cons]
        rintro (rfl | hm)
        · exact self hc
        · exact hd c hm hc
      · exact closed i (by simp [h,hi]) c hc
    apply ih (write f tab d) hs hn
    · intro i hi
      have eq : (fun c (_ : i.Child c) => write f tab d c) = (fun c _ => tab c) := by
        funext c hc
        have h : c ≠ d := fun he => nochild i hi c hc (by simp [he])
        simp [write,h]
      rw [eq]
      by_cases h : i = d
      · subst i; simp [write]
      · simp only [write,ite_eq_right h]; exact fixed i (by simp [h,hi])
    · exact fun i hi c hc hm => nochild i hi c hc (List.mem_cons_of_mem _ hm)

/-- One write per oriented edge, independent of the initial table. -/
theorem all_messages (f : Rule T M) (tab : Direction T → M) (es : List (Direction T))
    (ok : es.Pairwise Ready) (nd : es.Nodup) (all : ∀ d, d ∈ es) :
    let out := es.foldl (write f) tab
    ∀ d, out d = f d (fun c _ => out c) :=
  pass_correct f tab es ok nd (fun d h => (h (all d)).elim) (fun d h => (h (all d)).elim)

end Evaluation
end Direction
end ConvexOrthogonal.SPQR
