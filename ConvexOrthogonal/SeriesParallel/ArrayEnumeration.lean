import ConvexOrthogonal.SeriesParallel.ArrayDistinct

/-!
§4.1 le:20. Construction work before duplicate elimination.
A product generates one batch per input. The tests counted below
are makePort, toSummary and makeState. The summary and record
enumerations may run again in every enclosing iteration.
-/
namespace ConvexOrthogonal.SPQR.Meter.EnumerationCost
variable {A B D : Type} {a b k n : Nat} {xs : Run (List A)} {f : A → Run (List B)}

structure Small (xs : Run (List A)) (n k : Nat) : Prop where
  size : xs.out.length ≤ n
  cost : xs.Limited k

def batches (xs : Run (List A)) (f : A → Run (List B)) :=
  xs.bind fun l => ((Run.each l f).map List.flatten).pay .product l.length

@[simp] theorem batches_out (xs : Run (List A)) (f : A → Run (List B)) :
    (batches xs f).out = xs.out.flatMap (fun x => (f x).out) := by
  simp only [batches,Run.bind_out,Run.pay_out,Run.map_out,Run.each_out,List.flatMap_def]

private theorem flat_bound (xs : List A) {f : A → List B} (h : ∀ x, (f x).length ≤ b) :
    (xs.flatMap f).length ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (h _)

theorem Small.batches (s : Small xs a k) (t : ∀ x, Small (f x) b n) :
    Small (batches xs f) (a*b) (k+(a*n+a)) := by
  constructor
  · rw [batches_out]
    exact Nat.le_trans (flat_bound xs.out (f:=fun x => (f x).out) (fun x => (t x).size))
      (Nat.mul_le_mul_right _ s.size)
  · apply Run.Limited.bind s.cost
    exact (((Run.limited_each (xs:=xs.out) (fun x _ => (t x).cost)).map List.flatten).pay
      .product _).weaken (Nat.add_le_add (Nat.mul_le_mul_right _ s.size) s.size)

def filtered (l : List A) (f : A → Option B) :=
  (Run.pure (l.filterMap f)).pay .test l.length

theorem filtered_bound (f : A → Option B) {l : List A} (len : l.length ≤ a) :
    Small (filtered l f) a a :=
  ⟨Nat.le_trans (List.length_filterMap_le _ _) len,
    ((Run.free _).pay .test l.length).weaken (by omega)⟩

def unique [BEq A] (l : Run (List A)) := l.bind distinct

@[simp] theorem unique_out [BEq A] (l : Run (List A)) :
    (unique l).out = l.out.eraseDups := distinct_out _

theorem Small.unique [BEq A] (h : Small xs n k) : Small (unique xs) n (k+n*n) := by
  obtain ⟨cost,size⟩ := distinct_bound xs.out
  constructor
  · rw [unique_out]
    exact Nat.le_trans size h.size
  · exact h.cost.bind (cost.weaken (Nat.mul_le_mul h.size h.size))

variable [DecidableEq D]

def port (p : PoleSpec D) : Run (List (PortRecord p)) :=
  let n := p.inside.length + p.outside.length
  if n ≤ 4 then
    batches (Run.pure (Enumeration.strings p.inside p.inside.length)) fun a =>
      batches (Run.pure (Enumeration.strings p.outside p.outside.length)) fun b =>
        filtered (Enumeration.strings [1,2,3,4] n) (Enumeration.makePort p a b)
  else Run.pure []

@[simp] theorem port_out (p : PoleSpec D) : (port p).out = Enumeration.ports p := by
  unfold port Enumeration.ports
  simp only
  split <;> simp only [batches_out,Run.pure_out,filtered,Run.pay_out]

def portSize := 256 * (256 * 256)
def portTime := 0 + (256*(0 + (256*256+256)) + 256)

omit [DecidableEq D] in
private theorem lists (ys : List D) (h : ys.length ≤ 4) :
    Small (Run.pure (Enumeration.strings ys ys.length)) 256 0 := by
  refine ⟨?_,Run.free _⟩
  rw [Run.pure_out,Enumeration.strings_count]
  exact Nat.le_trans (Nat.pow_le_pow_left h _)
    (Nat.pow_le_pow_right (by decide : 0 < 4) h)

theorem port_bound (p : PoleSpec D) : Small (port p) portSize portTime := by
  unfold port
  simp only
  split
  next h =>
    have sec : (Enumeration.strings [1,2,3,4] (p.inside.length+p.outside.length)).length ≤ 256 := by
      rw [Enumeration.strings_count]
      exact Nat.pow_le_pow_right (by decide : 0 < 4) h
    exact (lists p.inside (by omega)).batches (fun _ =>
      (lists p.outside (by omega)).batches (fun _ => filtered_bound _ sec))
  next => exact ⟨Nat.zero_le _,(Run.free _).weaken (Nat.zero_le _)⟩

def summaries (t : PathType) := unique (filtered (Chain.words 9) (Enumeration.toSummary t))

@[simp] theorem summaries_out (t : PathType) : (summaries t).out = Enumeration.summaries t :=
  unique_out _

def summaryTime := 1023 + 1023*1023

theorem summaries_bound (t : PathType) : Small (summaries t) 1023 summaryTime := by
  have n : (Chain.words 9).length ≤ 1023 := by
    have := Chain.words_count 9
    omega
  exact (filtered_bound _ n).unique

def tested (xs : Run (List A)) (f : A → Option B) := xs.bind fun l => filtered l f

@[simp] theorem tested_out (xs : Run (List A)) (f : A → Option B) :
    (tested xs f).out = xs.out.filterMap f := rfl

theorem Small.tested (h : Small xs a k) (f : A → Option B) :
    Small (tested xs f) a (k+a) :=
  ⟨(filtered_bound f h.size).size,h.cost.bind (filtered_bound f h.size).cost⟩

def states (u v : PoleSpec D) :=
  batches (port u) fun a => batches (port v) fun b =>
    batches (Run.pure [PairType.II,.IO,.OI]) fun k =>
      batches (summaries k.left) fun x =>
        tested (summaries k.right) (Enumeration.makeState a b k x)

def candidates := portSize * (portSize * (3*(1023*1023)))
def perKind := summaryTime + (1023*(summaryTime + 1023) + 1023)
def perPair := 0 + (3*perKind + 3)
def stateTime := portTime + (portSize*(portTime + (portSize*perPair + portSize)) + portSize)

theorem states_bound (u v : PoleSpec D) : Small (states u v) candidates stateTime := by
  have kinds : Small (Run.pure [PairType.II,.IO,.OI]) 3 0 := ⟨Nat.le_refl _,Run.free _⟩
  exact (port_bound u).batches fun _ => (port_bound v).batches fun _ =>
    kinds.batches fun k => (summaries_bound k.left).batches fun _ =>
      (summaries_bound k.right).tested _

def generate (u v : PoleSpec D) := unique (states u v)

theorem generate_out (u v : PoleSpec D) :
    (generate u v).out = Enumeration.all u v := by
  simp only [generate,unique_out,states,batches_out,port_out,Run.pure_out,summaries_out,
    tested_out,Enumeration.all,Enumeration.states]

def limit := stateTime + candidates*candidates

theorem generate_bound (u v : PoleSpec D) : (generate u v).Limited limit :=
  (states_bound u v).unique.cost

end ConvexOrthogonal.SPQR.Meter.EnumerationCost
