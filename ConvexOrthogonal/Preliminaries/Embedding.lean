import ConvexOrthogonal.PlaneGraphs.Angular
import ConvexOrthogonal.Preliminaries.Reversal

/-! §2 de:2, de:3. Incidence data read from a fixed plane embedding.
No genus or realizability assumption is needed for the combinatorial reductions.
Orient each edge with an internal face on the right (false = forward).
A dart names the sector immediately before traversing it around that face. -/
namespace ConvexOrthogonal
abbrev Dart (E : Type) := E × Bool

structure Plane (E : Type) where
  edges : List E
  vertices : List (List (Dart E))
  inner : List (List (Dart E))
  outer : List (Dart E)

structure Shape (E : Type) where
  sector : Dart E → Option Letter
  bends : E → Word

variable {E : Type}
def Shape.turns (s : Shape E) (d : Dart E) : Word :=
  if d.2 then bar (s.bends d.1) else s.bends d.1

def Shape.chunk (s : Shape E) (d : Dart E) : Word := (s.sector d).toList ++ s.turns d

def Shape.boundary (s : Shape E) (l : List (Dart E)) : Word := l.flatMap s.chunk

/-- §6 drops just the outer pair test. All faces retain their rotation. -/
def PathType.tested (t : PathType) (outerTest : Bool) : Bool :=
  outerTest || t == .I

def PathType.faceWord (t : PathType) (w : Word) (outerTest : Bool) : Prop :=
  rot w = t.signed 4 ∧ (if t.tested outerTest then CyclicNoPair t.critical w else True)

theorem PathType.inner_word (w : Word) (outerTest : Bool) :
    PathType.I.faceWord w outerTest ↔ rot w = 4 ∧ CyclicNoPair .F w := by
  cases outerTest <;> rfl

namespace Plane
variable (G : Plane E)
def faces : List (PathType × List (Dart E)) :=
  (.O, G.outer) :: G.inner.map (fun l => (.I,l))

/-- The incidence facts used below. These are deliberately weaker than a
complete validation of a biconnected rotation system. -/
structure Incidences : Prop where
  degree : ∀ l ∈ G.vertices, 2 ≤ l.length
  covered : ∀ q ∈ G.faces, ∀ d ∈ q.2, ∃ l ∈ G.vertices, d ∈ l
  listed : ∀ q ∈ G.faces, ∀ d ∈ q.2, d.1 ∈ G.edges
  forward : ∀ e ∈ G.edges, ∃ l ∈ G.inner, (e,false) ∈ l
  backward : ∀ e ∈ G.edges, (e,true) ∉ G.outer → ∃ l ∈ G.inner, (e,true) ∈ l

/-- Combinatorial conditions of le:tamassia and le:convex, independent
of both bend bounds and flow feasibility. -/
def Convex (s : Shape E) (outerTest : Bool := true) : Prop :=
  (∀ l ∈ G.vertices, SectorSum l s.sector) ∧
  (∀ q ∈ G.faces, q.1.faceWord (s.boundary q.2) outerTest)

def cost (s : Shape E) : Nat := (G.edges.map (fun e => (s.bends e).length)).sum

variable [DecidableEq E]
def slots (e : E) : Nat := if (e,true) ∈ G.outer then 5 else 1
def Fits (s : Shape E) : Prop := ∀ e ∈ G.edges, (s.bends e).length ≤ G.slots e

end Plane
end ConvexOrthogonal
