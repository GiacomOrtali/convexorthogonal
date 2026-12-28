import ConvexOrthogonal.GeneralBiconnected.OracleSeamSector

/-! §5.3, le:compatible-R-oracle, the gluing direction. We build
the parent partial representation explicitly. The hypotheses on an
assembly specify the incidence lists, identification of the ports,
and agreement between the gadget pieces and restored children. -/
namespace ConvexOrthogonal.Oracle
open PartialShape Common
variable {E D K J : Type} {u v : PoleSpec (Dart E)} {G : Plane E}
  {F : Region E} {A : Layout D K E} {q : State u v} {r : D → Option Letter}
  {z : K → Item E} {s : Requests A.child} [DecidableEq E]

namespace Seam

/-- The order inside the pole block is recorded separately. For any
other skeleton vertex only the permutation of its assigned entries is
needed to transfer the angle equation. -/
def Vertex (S : Seam J E) (P : Routes J) (A : Layout D K E) (q : State u v)
    (r : D → Option Letter) (ds : List (Dart E)) : Prop :=
  (∃ j, ds ∈ (S.item j).1.vertices ∧ (S.item j).2.right.start ∉ ds ∧
    (S.item j).2.left.start ∉ ds) ∨
  ds.Perm q.portU.block ∨ ds.Perm q.portV.block ∨
  ∃ l ∈ A.vertices, (ds.map (S.angle P q)).Perm (l.map (sectorSize ∘ r))

def Face (S : Seam J E) (A : Layout D K E) (r : D → Option Letter)
    (z : K → Item E) (ds : List (Dart E)) : Prop :=
  (∃ j, ds ∈ (S.item j).1.inner) ∨
  ∃ xs l, l ∈ A.inner ∧ ds = S.walk xs ∧
    SameInContext (S.cycleWord xs) (line r (actual z) (.cycle .I,l))

structure Assembly (S : Seam J E) (P : Routes J) (G : Plane E)
    (A : Layout D K E) (q : State u v) (r : D → Option Letter) (z : K → Item E) : Prop where
  edges : G.edges.Perm S.edges
  partition : G.Partitions
  euler : G.vertices.length + G.inner.length = G.edges.length + 1
  cut : G.outer = (S.right P).darts ++ (S.left P).darts
  orderU : PoleOrder G (S.right P).start q.portU.block
  orderV : PoleOrder G (S.left P).start q.portV.block
  insideU : S.Inside P q q.portU
  insideV : S.Inside P q q.portV
  vertices : ∀ ds ∈ G.vertices, S.Vertex P A q r ds
  faces : ∀ ds ∈ G.inner, S.Face A r z ds
  left : SameInContext (S.openWord P.l P.ls) (A.leftWord r z)
  right : SameInContext (S.openWord P.r P.rs) (A.rightWord r z)

variable {S : Seam J E} {P : Routes J}

private theorem perm_sum {x y : List Int} (h : x.Perm y) : x.sum = y.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h k => exact h.trans k

namespace Assembly
variable (h : S.Assembly P G A q r z) (rec : A.Records r z s)
  (hl : Chain.Bounded 3 q.kind.left (A.leftWord r z))
  (hr : Chain.Bounded 3 q.kind.right (A.rightWord r z))

include h rec in
theorem sector {ds} (hd : ds ∈ G.vertices) : (ds.map (S.angle P q)).sum = 4 := by
  rcases h.vertices ds hd with ⟨j,mem,nr,nl⟩ | hu | hv | ⟨l,mem,perm⟩
  · exact S.old_vertex P q j mem nr nl
  · exact (perm_sum (hu.map _)).trans (S.pole_sum P q _ h.orderU.1 h.insideU (S.angle_u P q))
  · exact (perm_sum (hv.map _)).trans
      (S.pole_sum P q _ h.orderV.1 h.insideV (S.angle_v P q h.partition h.cut))
  · exact (perm_sum perm).trans (rec.2.2.1 _ mem).1

include h rec in
theorem closed {ds} (hd : ds ∈ G.inner) : Join.Closed .I (S.shape.boundary ds) := by
  rcases h.faces ds hd with ⟨j,mem⟩ | ⟨xs,l,mem,rfl,same⟩
  · exact S.unchanged j mem
  rw [S.cycle]
  have e := same.cyclic [] [] .I
  simp only [List.nil_append,List.append_nil] at e
  have ok := rec.2.2.2.1 _ mem
  exact ⟨e.1.trans ok.1,e.2.1.mpr ok.2⟩

omit [DecidableEq E] in
private theorem valid {x y : Word} {k} (same : SameInContext x y) (ok : Chain.Bounded 3 k y) :
    Admissible k x := by
  have e := (same.linear [] [] k).2.1
  simp only [List.nil_append,List.append_nil] at e
  exact e.mpr ok.1

def build (h : S.Assembly P G A q r z) (rec : A.Records r z s)
    (hl : Chain.Bounded 3 q.kind.left (A.leftWord r z))
    (hr : Chain.Bounded 3 q.kind.right (A.rightWord r z)) : PartialShape G where
  shape := S.shape
  angle := S.angle P q
  left := S.left P
  right := S.right P
  kind := q.kind
  partition := h.partition
  euler := h.euler
  sectors := fun _ hd => h.sector rec hd
  sizes := fun d _ => S.sizes P q d
  internal := fun l hd => ⟨fun _ m => S.measured P q h.partition h.cut
    (List.mem_append_right _ (List.mem_flatten.mpr ⟨l,hd,m⟩)),h.closed rec hd⟩
  cut := h.cut
  left_measured := fun _ m => S.measured P q h.partition h.cut
    (List.mem_append_left _ (List.mem_append_right _ m))
  right_measured := fun _ m => S.measured P q h.partition h.cut
    (List.mem_append_left _ (List.mem_append_left _ m))
  left_ok := by rw [Seam.left,S.open_path]; exact valid h.left hl
  right_ok := by rw [Seam.right,S.open_path]; exact valid h.right hr

theorem ports : Ports q ⟨G,h.build rec hl hr⟩ := by
  refine ⟨rfl,⟨_,h.orderU,rfl,h.insideU,?_⟩,⟨_,h.orderV,rfl,h.insideV,?_⟩⟩
  · change q.portU.alpha = (S.angle P q (S.right P).start).toNat
    rw [S.angle_u,Int.toNat_natCast]
  · change q.portV.alpha = (S.angle P q (S.left P).start).toNat
    rw [S.angle_v P q h.partition h.cut,Int.toNat_natCast]

theorem corresponds : A.Corresponds r z ⟨G,h.build rec hl hr⟩ := by
  constructor
  · change SameInContext _ ((S.path P.l P.ls).word S.shape)
    rw [S.open_path]
    exact fun a b => (h.left a b).symm
  · change SameInContext _ ((S.path P.r P.rs).word S.shape)
    rw [S.open_path]
    exact fun a b => (h.right a b).symm

end Assembly
end Seam

namespace Layout

/-- The child costs on the right are those of the actual witnesses.
The partition of the paid slots for chains and the offset list for
lenses are the only cost data required to verify this condition. -/
def Assembles (J : Type) (A : Layout D K E) (q : State u v) (F : Region E) :=
  ∀ r z s, A.Records r z s →
    Chain.Bounded 3 q.kind.left (A.leftWord r z) →
    Chain.Bounded 3 q.kind.right (A.rightWord r z) →
    ∃ (S : Seam J E) (P : Seam.Routes J) (G : Plane E),
      S.Assembly P G A q r z ∧ F G (S.left P) (S.right P) ∧
      (S.keys.map (fun j => Item.cost (S.item j))).sum = A.realizedCost r z

theorem Assembles.glues (h : A.Assembles J q F) : A.Glues q F := by
  intro r z s rec hl hr
  obtain ⟨S,P,G,g,mem,eq⟩ := h r z s rec hl hr
  exact ⟨⟨G,g.build rec hl hr⟩,mem,g.ports rec hl hr,g.corresponds rec hl hr,(S.cost g.edges).trans eq⟩

end Layout
end ConvexOrthogonal.Oracle
