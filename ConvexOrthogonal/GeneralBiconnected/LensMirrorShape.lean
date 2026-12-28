import ConvexOrthogonal.GeneralBiconnected.LensMirror
import ConvexOrthogonal.GeneralBiconnected.LensReach

/-! §5.2. Reflection of partial representations of type II. The new
sector preceding a dart is the old sector *following* that dart. This is
why the construction uses the vertex successor permutation. -/

namespace ConvexOrthogonal.Lens.Mirror
open Plane Plane.Outer
variable {E : Type} [DecidableEq E] {G : Plane E} {p : PartialShape G}
  {a : Side E} {y : Dart E}

def shape (G : Plane E) (s : Shape E) : Shape E where
  sector := s.sector ∘ rotation G
  bends e := (s.bends e).map Letter.flip

theorem cost (G : Plane E) (s : Shape E) : (graph G).cost (shape G s) = G.cost s := by
  simp [Plane.cost,graph,shape]

theorem turns (G : Plane E) (s : Shape E) (d : Dart E) :
    (shape G s).turns d.twin = (s.turns d).reverse := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [Dart.twin,Shape.turns,shape,bar,List.map_reverse,Function.comp_def]

def side (a : Side E) : Side E :=
  ⟨(walk a.darts).head (by simp [walk,Side.darts]),(walk a.darts).tail⟩

omit [DecidableEq E] in
theorem side_darts (a : Side E) : (side a).darts = walk a.darts := by
  exact List.cons_head_tail _

def Path (G : Plane E) (a : Side E) (y : Dart E) : Prop :=
  a.darts.map (rotation G ∘ Dart.twin) = a.rest ++ [y]

theorem paths (p : PartialShape G) (hf : G.FollowsRotation) :
    Path G p.right p.left.start ∧ Path G p.left p.right.start := by
  have he := face_cycle p.partition hf (List.mem_cons_self (a := G.outer))
  have ee : p.right.darts.map (rotation G ∘ Dart.twin) ++
      p.left.darts.map (rotation G ∘ Dart.twin) =
      (p.right.rest ++ [p.left.start]) ++ (p.left.rest ++ [p.right.start]) := by
    simpa [Cycle,p.cut,Side.darts,List.append_assoc] using he
  have len : (p.right.darts.map (rotation G ∘ Dart.twin)).length =
      (p.right.rest ++ [p.left.start]).length := by simp [Side.darts]
  exact ⟨List.append_inj_left ee len,List.append_inj_right ee len⟩

theorem Path.image (h : Path G a y) :
    rotation G (side a).start = y ∧ (side a).rest.map (rotation G) = a.rest.reverse := by
  have e : (side a).darts.map (rotation G) = y :: a.rest.reverse := by
    rw [side_darts,walk,List.map_reverse,List.map_map,h]; simp
  exact List.cons.inj e

private theorem option_rev (x : Option Letter) : x.toList.reverse = x.toList := by
  cases x <;> rfl

theorem Path.boundary (h : Path G a y) (s : Shape E) :
    (shape G s).boundary (walk a.darts) =
      (s.sector y).toList ++ (a.word s).reverse := by
  obtain ⟨x,l⟩ := a
  induction l generalizing x with
  | nil =>
    have e : rotation G x.twin = y := (List.cons.inj h).1
    simp [Side.darts,walk,Side.word,Shape.boundary,Shape.chunk,turns]
    simp [shape,e]
  | cons d l ih =>
    obtain ⟨e,he⟩ := List.cons.inj h
    change rotation G x.twin = d at e
    specialize ih d he
    have eq : walk (Side.darts ⟨x,d :: l⟩) = walk (Side.darts ⟨d,l⟩) ++ [x.twin] := by
      simp [walk,Side.darts]
    rw [eq,Shape.boundary_append,ih]
    simp only [Side.word,Shape.boundary,Shape.chunk,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,turns,List.reverse_append,option_rev,List.append_assoc]
    simp [shape,e]

theorem Path.word (h : Path G a y) (s : Shape E) :
    (side a).word (shape G s) = (a.word s).reverse := by
  have eq := h.boundary s
  rw [← side_darts,Side.darts,Shape.boundary,List.flatMap_cons,Shape.chunk,
    List.append_assoc,show (shape G s).sector (side a).start = s.sector y from
      congrArg s.sector h.image.1] at eq
  exact List.append_cancel_left eq

theorem Path.measured (h : Path G a y) (hm : a.measured p.shape p.angle) :
    (side a).measured (shape G p.shape) (p.angle ∘ rotation G) := by
  intro d hd
  have he : rotation G d ∈ (side a).rest.map (rotation G) := List.mem_map_of_mem hd
  rw [h.image.2,List.mem_reverse] at he
  exact hm _ he

theorem internal (p : PartialShape G) (hf : G.FollowsRotation)
    (l : List (Dart E)) (hl : l ∈ G.inner) :
    (∀ d ∈ walk l, p.angle (rotation G d) = sectorSize ((shape G p.shape).sector d)) ∧
    rot ((shape G p.shape).boundary (walk l)) = 4 ∧
    CyclicNoPair .F ((shape G p.shape).boundary (walk l)) := by
  obtain ⟨hm,hr,hf'⟩ := p.internal _ hl
  have hi : l ∈ G.outer :: G.inner := List.mem_cons_of_mem _ hl
  refine ⟨fun d hd => hm _ (mem_face p.partition hf hi hd),?_⟩
  cases l with
  | nil => simp [Shape.boundary] at hr
  | cons d l =>
    let a : Side E := ⟨d,l⟩
    have h : Path G a d := by
      simpa [Path,Cycle,a,Side.darts] using face_cycle p.partition hf hi
    have e : p.shape.boundary (d :: l) =
        (p.shape.sector d).toList ++ a.word p.shape := by
      simp [Shape.boundary,Shape.chunk,Side.word,a,List.append_assoc]
    rw [e] at hr hf'
    change rot ((shape G p.shape).boundary (walk a.darts)) = 4 ∧
      CyclicNoPair .F ((shape G p.shape).boundary (walk a.darts))
    rw [h.boundary,rot_append,rot_reverse,cyclicNoPair_rotate,
      ← option_rev (p.shape.sector d),← List.reverse_append,reverse_cyclic]
    exact ⟨by simpa using hr,hf'⟩

theorem size (p : PartialShape G) (x : Dart E) (hx : x ∈ darts G.edges) :
    1 ≤ p.angle (rotation G x) ∧ p.angle (rotation G x) ≤ 4 := by
  obtain ⟨l,hl,hm⟩ := List.mem_flatten.mp (p.partition.vertices.mem_iff.mpr hx)
  exact p.sizes _ (p.partition.vertices.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,hl,(mem_vertex p.partition hl).mpr hm⟩))

theorem sum (p : PartialShape G) (l : List (Dart E)) (hl : l ∈ (graph G).vertices) :
    (l.map (p.angle ∘ rotation G)).sum = 4 := by
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hl
  have he : (w.map (rotation G)).Perm w := by
    rw [vertex_cycle p.partition hw]
    exact List.rotate_perm _ _
  rw [← List.map_map,List.map_reverse]
  exact (((List.reverse_perm _).trans he).map p.angle).sum_eq.trans (p.sectors w hw)

def reflected (p : PartialShape G) (hf : G.FollowsRotation) (ht : p.kind = .II) :
    PartialShape (graph G) where
  shape := shape G p.shape
  angle := p.angle ∘ rotation G
  left := side p.right
  right := side p.left
  kind := .II
  partition := partitions p.partition
  euler := by simpa [graph] using p.euler
  sectors := sum p
  sizes := size p
  internal := by
    intro l hl
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hl
    exact internal p hf a ha
  cut := by simp [graph,p.cut,side_darts,walk]
  left_measured := (paths p hf).1.measured p.right_measured
  right_measured := (paths p hf).2.measured p.left_measured
  left_ok := by
    have hr := p.right_ok
    rw [ht] at hr
    rw [(paths p hf).1.word]
    exact ⟨reverse_test hr.1,by intro he; contradiction⟩
  right_ok := by
    have hl := p.left_ok
    rw [ht] at hl
    rw [(paths p hf).2.word]
    exact ⟨reverse_test hl.1,by intro he; contradiction⟩

end ConvexOrthogonal.Lens.Mirror
