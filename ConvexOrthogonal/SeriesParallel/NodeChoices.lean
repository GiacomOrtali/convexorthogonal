import ConvexOrthogonal.SeriesParallel.NodeStars
import ConvexOrthogonal.SeriesParallel.Select

/-!
§4.5 le:all-tables, th:28. Search locally for the child order and
the two pole directions on each wire. The test only reads the node
tag, child identifiers and endpoints, including for the S triangle.
-/
namespace ConvexOrthogonal.SPQR.Cuts
variable {N E V : Type} {D : Data N E V}

inductive Candidate (D : Data N E V) where
  | leaf
  | series (x y : Wire D)
  | pair (x y : Wire D)
  | triple (x y z : Wire D)

namespace Candidate
variable (t : Traversal D.tree) (i : Wire D)

def choices (D : Data N E V) (ds : List (Direction D.tree)) : List (Wire D) :=
  ds.flatMap fun d => [(d,false),(d,true)]

theorem member {ds : List (Direction D.tree)} {w : Wire D} (h : w.1 ∈ ds) :
    w ∈ choices D ds := by
  apply List.mem_flatMap.mpr
  refine ⟨w.1,h,?_⟩
  rcases w with ⟨d,_|_⟩ <;> simp

theorem size (ds : List (Direction D.tree)) :
    (choices D ds).length = 2*ds.length := by
  induction ds with
  | nil => rfl
  | cons d l ih =>
    change ((d,false) :: (d,true) :: choices D l).length = _
    rw [List.length_cons,List.length_cons,ih,List.length_cons]
    omega

def candidates (D : Data N E V) (ds : List (Direction D.tree)) : List (Candidate D) :=
  let ws := choices D ds
  let ps := ws.product ws
  .leaf ::
    (ps.map (fun p => .series p.1 p.2) ++
     ps.map (fun p => .pair p.1 p.2) ++
     (ws.product ps).map (fun p => .triple p.1 p.2.1 p.2.2))

theorem bound (h : Basic D i) :
    (candidates D (t.children i.1)).length ≤ 289 := by
  have n : (choices D (t.children i.1)).length ≤ 6 := by
    rw [size]
    exact Nat.mul_le_mul_left 2 (h.bound t)
  have p := Nat.mul_le_mul n n
  have q := Nat.mul_le_mul n p
  have len {X Y : Type} (x : List X) (y : List Y) :
      (x.product y).length = x.length * y.length := List.length_product x y
  simp only [candidates,List.length_cons,List.length_append,List.length_map,len]
  omega

def Two (x y : Wire D) : Prop :=
  x.1 ∈ t.children i.1 ∧ y.1 ∈ t.children i.1 ∧ x.1 ≠ y.1 ∧
  ∀ c ∈ t.children i.1, c = x.1 ∨ c = y.1

def Three (x y z : Wire D) : Prop :=
  x.1 ∈ t.children i.1 ∧ y.1 ∈ t.children i.1 ∧ z.1 ∈ t.children i.1 ∧
  x.1 ≠ y.1 ∧ x.1 ≠ z.1 ∧ y.1 ≠ z.1 ∧
  ∀ c ∈ t.children i.1, c = x.1 ∨ c = y.1 ∨ c = z.1

def Pass : Candidate D → Prop
  | .leaf => D.kind i.1.src = .Q
  | .series x y =>
    D.kind i.1.src = .S ∧ Two t i x y ∧
    D.endAt i.1 i.2 = D.endAt x.1 x.2 ∧
    D.endAt i.1 (!i.2) = D.endAt y.1 (!y.2) ∧
    D.endAt x.1 (!x.2) = D.endAt y.1 y.2
  | .pair x y =>
    D.kind i.1.src = .P ∧ Two t i x y ∧ Aligned D i x ∧ Aligned D i y
  | .triple x y z =>
    D.kind i.1.src = .P ∧ Three t i x y z ∧ Aligned D i x ∧ Aligned D i y ∧ Aligned D i z

instance check [DecidableEq (Direction D.tree)] [DecidableEq V] :
    DecidablePred (Pass t i) := by
  intro g
  cases g <;> simp only [Pass,Two,Three,Aligned] <;> infer_instance

private theorem two (p : PairIn D i.1) :
    (p.x,p.y) ∈ (choices D (t.children i.1)).product (choices D (t.children i.1)) ∧
    Two t i p.x p.y := by
  have x := (t.exact_children _ _).mpr p.cx
  have y := (t.exact_children _ _).mpr p.cy
  exact ⟨List.mem_product.mpr ⟨member x, member y⟩,
    x,y,p.ne,fun c h => p.all c ((t.exact_children _ _).mp h)⟩

theorem possible (h : Basic D i) :
    ∃ g ∈ candidates D (t.children i.1), Pass t i g := by
  cases h with
  | leaf k => exact ⟨.leaf,List.mem_cons_self,k⟩
  | series p k a =>
    obtain ⟨mem,ok⟩ := two t i p
    refine ⟨.series p.x p.y,?_,k,ok,a.left,a.right,a.middle⟩
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨_,mem,rfl⟩))))))
  | pair p k a b =>
    obtain ⟨mem,ok⟩ := two t i p
    refine ⟨.pair p.x p.y,?_,k,ok,a,b⟩
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,mem,rfl⟩))))))
  | triple p k a b c =>
    have x := (t.exact_children _ _).mpr p.cx
    have y := (t.exact_children _ _).mpr p.cy
    have z := (t.exact_children _ _).mpr p.cz
    have ok : Three t i p.x p.y p.z :=
      ⟨x,y,z,p.xy,p.xz,p.yz,fun d h => p.all d ((t.exact_children _ _).mp h)⟩
    refine ⟨.triple p.x p.y p.z,?_,k,ok,a,b,c⟩
    exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr (List.mem_map.mpr
      ⟨(p.x,p.y,p.z),List.mem_product.mpr ⟨member x,List.mem_product.mpr ⟨member y,member z⟩⟩,rfl⟩))))

def pick [DecidableEq (Direction D.tree)] [DecidableEq V] (h : Basic D i) :=
  Recover.pick _ _ (possible t i h)

end Candidate
end ConvexOrthogonal.SPQR.Cuts
