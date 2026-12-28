import ConvexOrthogonal.SeriesParallel.Minimum
import ConvexOrthogonal.SeriesParallel.ParallelChild

/-! §4.5. Constructive inverses of the finite minimisation steps.
The proofs of existence are erased. All choices of minimizers and of
the cyclic shifts used for gluing use finite searches with a fixed order. -/
namespace ConvexOrthogonal.Recover
open Table Plane.Removal
variable {X Y : Type} {n : Nat}

def pick (xs : List X) (p : X → Prop) [DecidablePred p]
    (ex : ∃ x ∈ xs, p x) : {x // x ∈ xs ∧ p x} :=
  match xs with
  | [] => False.elim (by simp at ex)
  | a :: as =>
    if h : p a then ⟨a,List.mem_cons_self,h⟩
    else
      let z := pick as p (by
        obtain ⟨x,hx,hp⟩ := ex
        rcases List.mem_cons.mp hx with rfl | hx
        · exact False.elim (h hp)
        exact ⟨x,hx,hp⟩)
      ⟨z.val,List.mem_cons_of_mem _ z.property.1,z.property.2⟩

theorem memBest {xs : List X} {f : X → Cost} (h : best xs f = some n) :
    ∃ x ∈ xs, f x = some n :=
  List.mem_filterMap.mp (List.min?_eq_some_iff.mp h).1

def argmin (xs : List X) (f : X → Cost) (h : best xs f = some n) :=
  pick xs (fun x => f x = some n) (memBest h)

structure Split (a b : Cost) (n : Nat) where
  i : Nat
  j : Nat
  left : a = some i
  right : b = some j
  cost : i + j = n

def splitCost (a b : Cost) (h : sumCost a b = some n) : Split a b n := by
  cases a with
  | none => contradiction
  | some i =>
    cases b with
    | none => contradiction
    | some j => exact ⟨i,j,rfl,rfl,Option.some.inj h⟩

structure Pair (A : X → Cost) (B : Y → Cost) (test : X → Y → Bool) (n : Nat) where
  x : X
  y : Y
  ok : test x y = true
  costs : Split (A x) (B y) n

def pair (xs : List X) (ys : List Y) (test : X → Y → Bool)
    (A : X → Cost) (B : Y → Cost) (h : join xs ys test A B = some n) : Pair A B test n :=
  let f := fun x y => if test x y then sumCost (A x) (B y) else none
  let x := argmin xs (fun x => best ys (f x)) h
  let y := argmin ys (f x.val) x.property.2
  have hh : (if test x.val y.val then sumCost (A x.val) (B y.val) else none) = some n :=
    y.property.2
  have ok : test x.val y.val = true := by split at hh <;> first | assumption | contradiction
  ⟨x.val,y.val,ok,splitCost _ _ (by rwa [ite_eq_left ok] at hh)⟩

variable {E : Type} [DecidableEq E] {G : Plane E} {u v : PoleSpec (Dart E)}
  {a : PortRecord u} {b : PortRecord v}

def piece (p : PartialShape G) (d : Dart E) (a : PortRecord u) (hm : p.MatchesAt d a)
    (hp : d = p.left.start ∨ d = p.right.start) : Series.Piece p d a :=
  let n := pick (List.range (a.block.length+1))
    (fun i => a.block.drop i ++ a.block.take i ∈ G.vertices) (by
      obtain ⟨_,x,y,h,e⟩ := hm.spec.1
      refine ⟨y.length,?_,?_⟩
      · simp [← e]; omega
      · simpa [← e] using h)
  let k := a.block.drop n.val ++ a.block.take n.val
  ⟨a.block.drop n.val,a.block.take n.val,G.vertices.erase k,
    List.perm_cons_erase n.property.2,List.take_append_drop _ _,hm,hp⟩

def child (p : PartialShape G) (a : PortRecord u) (b : PortRecord v)
    (hu : p.MatchesAt p.right.start a) (hv : p.MatchesAt p.left.start b)
    (sep : p.left.start ∉ a.block) : Parallel.Child p a b :=
  let U := piece p _ a hu (.inr rfl)
  let V := piece p _ b hv (.inl rfl)
  have old : V.before ++ V.after ∈ U.others := by
    rcases List.mem_cons.mp (U.split.mem_iff.mp (V.split.mem_iff.mpr List.mem_cons_self)) with e|h
    · have h := V.mem
      rw [← V.block] at h
      have hh := List.perm_append_comm.mem_iff.mp h
      rw [e] at hh
      exact False.elim (sep (by rw [← U.block]; exact List.perm_append_comm.mem_iff.mp hh))
    · exact h
  ⟨U,V,U.others.erase (V.before ++ V.after),List.perm_cons_erase old⟩

end ConvexOrthogonal.Recover
