import ConvexOrthogonal.SeriesParallel.RecoverJoins

/-!
§4.5 th:28. A compact representation with the ordered choices
at each node. A leaf stores its actual bend word. A binary or
ternary node stores the selected child states and their costs.
Incidence data and correctness proofs do not retain the child
planes. The decoder materializes those planes only on request.
-/
namespace ConvexOrthogonal.Recover.Compact
open Table Region
variable {E : Type} {u v w w' ua va ub vb uc vc : PoleSpec (Dart E)}
    {P Q R F : Region E} {i j k n : Nat} {s : State u v}

def Incl (P F : Region E) := ∀ G l r, P G l r → F G l r

inductive Choice (E : Type) :
    {u v : PoleSpec (Dart E)} → Region E → State u v → Nat → Type where
  | edge {u v : PoleSpec (Dart E)} {s : State u v} {n : Nat} (d : Dart E) (word : Word)
      (hu : u.inside = [d]) (hv : v.inside = [d.twin])
      (ok : Chain.Accepts 4 s word) (cost : word.length = n) (short : word.length ≤ 7) :
      Choice E (ConvexOrthogonal.Q.region d) s n
  | series {u w w' v : PoleSpec (Dart E)} {P Q : Region E} {s : State u v} {n i j : Nat}
      {x : State u w} {y : State w' v}
      (dis : Two P Q) (dx : Separate u w) (dy : Separate w' v)
      (a : Choice E P x i) (b : Choice E Q y j)
      (ok : Series.Accepted x y s) (cost : i+j=n) :
      Choice E (Region.series P Q w w') s n
  | parallel {ua va ub vb u v : PoleSpec (Dart E)} {P Q F : Region E} {s : State u v} {n i j : Nat}
      {x : State ua va} {y : State ub vb}
      (inc : Incl (Region.parallel P Q ua va ub vb u v) F)
      (dis : Two P Q) (dx : Separate ua va) (dy : Separate ub vb)
      (a : Choice E P x i) (b : Choice E Q y j)
      (ok : Parallel.Accepted x y s) (cost : i+j=n) :
      Choice E F s n
  | triple {ua va ub vb uc vc u v : PoleSpec (Dart E)} {P Q R F : Region E} {s : State u v} {n i j k : Nat}
      {x : State ua va} {y : State ub vb} {z : State uc vc}
      (inc : Incl (Region.triple P Q R ua va ub vb uc vc u v) F)
      (dis : Three P Q R) (dx : Separate ua va) (dy : Separate ub vb) (dz : Separate uc vc)
      (a : Choice E P x i) (b : Choice E Q y j) (c : Choice E R z k)
      (ok : Triple.Accepted x y z s) (cost : i+j+k=n) :
      Choice E F s n

abbrev Back (P : Region E) (A : State u v → Cost) :=
  ∀ s n, A s = some n → Choice E P s n

def real (d : Dart E) (hu : u.inside = [d]) (hv : v.inside = [d.twin]) :
    Back (ConvexOrthogonal.Q.region d) (Chain.entry (u:=u) (v:=v) 4 0) := by
  intro s n h
  let w := pick (Chain.words 7) (fun w => Chain.Accepts 4 s w ∧ w.length = n) (by
    obtain ⟨w,ok,l,e⟩ := Chain.mem_costs.mp (List.min?_eq_some_iff.mp h).1
    exact ⟨w,(Chain.mem_words ..).mpr l,ok,e⟩)
  exact .edge d w.val hu hv w.property.2.1 w.property.2.2
    ((Chain.mem_words ..).mp w.property.1)

def unitEdge (d : Dart E) (w : Word) (hu : u.inside = [d]) (hv : v.inside = [d.twin])
    (ok : Chain.Accepts 4 s w) (cost : w.length = n) : Built (ConvexOrthogonal.Q.region d) s n := by
  let p := ConvexOrthogonal.Q.build d w ok
  refine ⟨_,p,⟨rfl,rfl,rfl⟩,ConvexOrthogonal.Q.state hu hv ok,?_⟩
  have eq : p.L = w := by
    rcases d with ⟨_,b⟩
    cases b
    · exact (List.append_nil _).trans (bar_bar _)
    · exact List.append_nil _
  rw [(ConvexOrthogonal.Q.expose (d:=d) (p:=p) ⟨rfl,rfl,rfl⟩).2,eq,cost]

def promote (inc : Incl P F) (a : Built P s n) : Built F s n :=
  ⟨a.G,a.p,inc _ _ _ a.member,a.state,a.cost⟩

namespace Choice

def decode [DecidableEq E] {u v : PoleSpec (Dart E)} {P : Region E} {s : State u v} {n : Nat}
    (t : Choice E P s n) : Built P s n :=
  match t with
  | .edge d word hu hv ok cost _ => unitEdge d word hu hv ok cost
  | .series dis dx dy a b ok cost => glueS dis dx dy (decode a) (decode b) ok cost
  | .parallel inc dis dx dy a b ok cost =>
    promote inc (glueP dis dx dy (decode a) (decode b) ok cost)
  | .triple inc dis dx dy dz a b c ok cost =>
    promote inc (glue3 dis dx dy dz (decode a) (decode b) (decode c) ok cost)

end Choice
end ConvexOrthogonal.Recover.Compact
