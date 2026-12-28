import ConvexOrthogonal.GeneralBiconnected.OracleBudget
import ConvexOrthogonal.PlaneGraphs.IncidenceNet

/-!
# §5.3. Identifiers for the network of a fixed choice

Each constant sector has its own occurrence, even if its value is
repeated within a row. Vertex sectors carry unique names. An omitted
sector occurs at its vertex but has no corresponding node in a row.
-/
namespace ConvexOrthogonal.Common.Choice

structure Index {D : Type} (G : Choice D) (V C F : Type) where
  slot : C → Slot D
  unique : ∀ c c' d, slot c = Sum.inl d → slot c' = Sum.inl d → c = c'
  owner : C → Option V
  fixed : ∀ c, owner c = none ↔ ∃ z, slot c = Sum.inr z
  face : C → F
  rule : F → Rule
  vertex : V → List D
  corners : V → List C
  boundary : F → List C
  next : Equiv.Perm C
  paid : List C
  v_unique : ∀ v, (corners v).Nodup
  f_unique : ∀ q, (boundary q).Nodup
  paid_unique : paid.Nodup
  at_vertex : ∀ c v, c ∈ corners v ↔ owner c = some v
  on_face : ∀ c q, c ∈ boundary q ↔ face c = q
  vertex_lists : ∀ l, l ∈ G.vertices ↔ ∃ v, vertex v = l
  face_lists : ∀ l, l ∈ G.rows ↔ ∃ q, (rule q, (boundary q).map slot) = l
  vertex_slots : ∀ v, (corners v).map slot =
    ((vertex v).filter (fun d => (G.p d).corner.isSome)).map Sum.inl
  paid_list : paid.map slot = (G.paid.flatMap (fun p => [p.1, p.2])).map Sum.inl
  same_face : ∀ c, face (next c) = face c
  order : ∀ q i (hi : i < (boundary q).length),
    next (boundary q)[i] =
      if h : i+1 < (boundary q).length then (boundary q)[i+1] else (boundary q)[0]'(by omega)

variable {D : Type} (G : Choice D)

abbrev VertexIx := Fin G.vertices.length
abbrev CornerIx := Fin (G.rows.flatMap Prod.snd).length
abbrev FaceIx := Fin G.rows.length
abbrev Indices := G.Index G.VertexIx G.CornerIx G.FaceIx

def included (d : D) : Bool := (G.p d).corner.isSome
def labelled : List D := (G.rows.flatMap Prod.snd).filterMap Sum.getLeft?
def charges : List D := G.paid.flatMap (fun p => [p.1,p.2])

structure Partitions : Prop where
  vertices : G.vertices.flatten.Nodup
  rows : G.labelled.Perm (G.vertices.flatten.filter G.included)
  paid : G.charges.Nodup
  charged : ∀ d ∈ G.charges, d ∈ G.labelled

end ConvexOrthogonal.Common.Choice
