import ConvexOrthogonal.PlaneGraphs.SolverArrayOutput
import ConvexOrthogonal.PlaneGraphs.IndexFiles

/-! §§3.4 and 6. Pure executable interfaces for preparing the integer
files and decoding the rounded vectors. The network with real costs
is only used in the specifications. -/
namespace ConvexOrthogonal.Plane.Report
open Flow Network
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1500000
variable {E : Type} [DecidableEq E] {G : Plane E}
    (a : G.Numbers) (I : G.subdivision.Indices)

def file :=
  let ix := G.subdivision.numbering
  let st := TreeScan.search ix I.pairs G.treeRoot
  let parent := fun x : {x // x ≠ G.treeRoot} => (TreeScan.cell ix st G.treeRoot x.val).1
  (arrayBase I).tree G.treeRoot parent ((supplyList G).budget I.supply) (penalty G)

def innerFile :=
  let ix := I.innerNumbering
  let st := TreeScan.search ix I.innerPairs (innerRoot I)
  let parent := fun x : {x // x ≠ innerRoot I} => (TreeScan.cell ix st (innerRoot I) x.val).1
  (arrayInner I).tree (innerRoot I) parent ((supplyList G).budget I.supply) (penalty G)

def decodeVector (ok : Bool) (u : G.subdivision.CornerIx → Angular) : Option (Output E) :=
  if ok then some (printArray a I u).2 else none

theorem decoded (part : G.Partitions) (p : ℕ × Bool) (u : G.subdivision.CornerIx → Angular) :
    decodeVector a I p.2 u = (finish I p u).2 := by
  simp only [decodeVector,finish,write,printed part]
  split <;> rfl

structure Interface (E V A : Type) where
  input : Tape V A
  rounder : Tape (V ⊕ Unit) (A ⊕ V)
  transfer : (A → ℝ) → List ((A ⊕ V) × ℝ)
  decode : ((A ⊕ V) → ℤ) → Option (Output E)

def prepare {V A : Type} (f : File V A) (back : (A → ℤ) → Option (Output E)) :
    Interface E (V ⊕ A) (A ⊕ A) :=
  let p := f.split
  ⟨p.pack,p.circle.pack,p.send,fun w => back (fun a => w (.inl (.inl a)))⟩

def launch := prepare (file I) (fun w =>
  decodeVector a I (test G.treeRoot (w ∘ Sum.inr) id (nodes G)).2
    (Layout.Index.angles (w ∘ Sum.inl)))

def launchInner := prepare (innerFile I) (fun w =>
  decodeVector a I (test (innerRoot I) (w ∘ Sum.inr) I.identify (nodes G)).2
    (I.innerAngles (w ∘ Sum.inl)))

/-- Initialization of the two direct-address vectors, making the
scatter list, and building the filtered list of forward outer darts.
Charge these even on unsuccessful instances. -/
def vectorWork (G : Plane E) :=
  13*G.edges.length + 2*G.subdivision.corners + 3*G.outer.length

theorem vector_bound (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4) :
    vectorWork G ≤ 86 * G.vertices.length := by
  have wh := part.walks.length_eq
  rw [darts_length,List.flatten_cons,List.length_append] at wh
  have he := part.max_edges deg
  have v := G.virtual_count
  rw [vectorWork,corner_count part]
  omega

end ConvexOrthogonal.Plane.Report
