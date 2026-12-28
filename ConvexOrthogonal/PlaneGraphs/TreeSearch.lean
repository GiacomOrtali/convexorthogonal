import ConvexOrthogonal.PlaneGraphs.TreeInvariant

/-!
# §§3.4 and 6. Compute the parent table in linear visits

Only the endpoints of arcs are needed. Each incidence contributes
once to the initial reserve and is scanned at most once. The result
is a spanning tree of the actual support, including in the presence
of parallel edges.
-/
namespace ConvexOrthogonal.Flow.Network.TreeScan
open Finset
variable {V A : Type} {n : ℕ} (ix : V ↪ Fin n) (a : Rows V n)

def search (pairs : List (V × V)) (r : V) :=
  walk ix (gather ix pairs) (2*pairs.length + 1) (start r)

def cost (pairs : List (V × V)) (r : V) :=
  2*n + 5*pairs.length + (search ix pairs r).fee

def cell (s : State V n) (r x : V) := (get ix s x).getD (r,0)

variable [Fintype V] (pairs : List (V × V)) (r : V)

theorem finish :
    (search ix pairs r).todo = [] ∧ cost ix pairs r ≤ 2*n + 19*pairs.length + 4 := by
  let a := gather ix pairs
  have bal : left ix a (start r) = 2*pairs.length := by
    have e : left ix a (start r) = count ix a := by
      simp [left,reserve,count]
    exact e.trans (entries ix pairs)
  have enough : remaining ix a (start r) ≤ 2*pairs.length + 1 := by
    rw [remaining,bal]
    simp [start,Nat.add_comm]
  obtain ⟨le,stop⟩ := walk_cost ix a (k:=2*pairs.length + 1) (s:=start r)
  refine ⟨stop enough,?_⟩
  have init : credit ix a (start r) = 4+14*pairs.length := by
    rw [credit,bal]
    simp [start]
    omega
  rw [init] at le
  change credit ix a (search ix pairs r) ≤ _ at le
  unfold cost
  unfold credit at le
  omega

variable {pairs r ix} {N : Network V A}

omit [Fintype V] in
theorem complete {s : State V n} {a : Rows V n}
    (valid : Valid ix a r s) (stop : s.todo = [])
    (rows : ∀ x y, y ∈ row ix a x ↔ N.Adjacent x y)
    (connected : ∀ x y, N.Joined x y) (x : V) : marked ix s x := by
  have done (x) (h : ready ix s x) : marked ix s x := by
    rcases h with p | ⟨_,m⟩
    · exact p
    rw [stop] at m
    contradiction
  have edge {x y} (e : N.Adjacent x y) (seen : marked ix s x) : marked ix s y :=
    done _ (valid.closed _ seen _ ((rows x y).mpr e))
  have link (x y) (h : N.Joined x y) : marked ix s x ↔ marked ix s y := by
    induction h with
    | rel x y e =>
      obtain ⟨d,rfl,rfl⟩ := e
      exact ⟨edge ⟨d,.inl ⟨rfl,rfl⟩⟩,edge ⟨d,.inr ⟨rfl,rfl⟩⟩⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ h g => exact h.trans g
  exact (link r x (connected r x)).mp (done _ valid.seed)

def Support (N : Network V A) (pairs : List (V × V)) :=
  ∀ x y, (x,y) ∈ pairs ∨ (y,x) ∈ pairs ↔ N.Adjacent x y

omit [Fintype V] in
theorem Support.of_all (N : Network V A) {es : List A} (all : ∀ e, e ∈ es) :
    Support N (es.map (fun e => (N.src e,N.dst e))) := by
  intro x y
  simp only [List.mem_map,Prod.mk.injEq,all,true_and,Adjacent]
  exact exists_or.symm

def tree (ix : V ↪ Fin n) (pairs : List (V × V)) (r : V)
    (support : Support N pairs) (connected : ∀ x y, N.Joined x y) : N.Spanning r := by
  let s := search ix pairs r
  let a := gather ix pairs
  have rows : ∀ x y, y ∈ row ix a x ↔ N.Adjacent x y :=
    fun x y => (mem ix pairs x y).trans (support x y)
  have valid : Valid ix a r s := (begin_valid ix a r).after _
  have all := complete valid (finish ix pairs r).1 rows connected
  let p := cell ix s r
  have data (x : {x : V // x ≠ r}) :
      N.Adjacent x.val (p x.val).1 ∧ (p (p x.val).1).2 < (p x.val).2 := by
    obtain ⟨u,i,e⟩ := all x.val
    obtain ⟨adj,v,j,g,h⟩ := (valid.stamp _ _ _ e).2 x.property
    have seen : p x.val = (u,i) := by simp [p,cell,e]
    have prev : p u = (v,j) := by simp [p,cell,g]
    rw [seen]
    change N.Adjacent x.val u ∧ (p u).2 < i
    rw [prev]
    exact ⟨(rows x.val u).mp ((mem ix pairs u x.val).mp adj |>.symm |>
      (mem ix pairs x.val u).mpr),h⟩
  exact ⟨fun x => (p x.val).1,fun x => (p x).2,fun x => (data x).1,fun x => (data x).2⟩

end ConvexOrthogonal.Flow.Network.TreeScan
