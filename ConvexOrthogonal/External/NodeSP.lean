import ConvexOrthogonal.External.SPGeometry
import ConvexOrthogonal.SeriesParallel.NodeMachine
import ConvexOrthogonal.SeriesParallel.CompactFaces

/-!
§4.5 th:28. Execute the program obtained from the skeletons and
produce a combinatorial drawing. The order theorem is the external
SPQR embedding property, applied to this computed program. The
geometric statements additionally use Tamassia and the polygon
criterion. No conversion to geometric coordinates is charged.
-/
namespace ConvexOrthogonal
open SPQR SPQR.Direction Plane Plane.Removal Table
variable {N E V X : Type} {D : Data N E V} {H : Plane E}
    [DecidableEq (Direction D.tree)] [DecidableEq E]
    {ns : List N} {c : Cuts D H} (m : Cuts.Machine c ns.length) (all : ∀ i, i ∈ ns)

namespace SPQR.Cuts.Machine

def run (ext : m.I.Orders ns all H m.ts) :=
  m.I.compact ns all m.b m.ts c.input m.layout ext

/-- Analysis only. The cost of the proof-carrying decoder is a semantic measure. -/
noncomputable def work (out : Instructions.CompactResult H) :=
  m.I.dfsWork m.b false m.ts + m.I.second m.b m.ts out.value + out.debit + out.emission

end SPQR.Cuts.Machine

namespace External
variable {M : Plane E → Geometry E X}
    (ht : ∀ G, Embeds H G → Tamassia G (M G))
    (hc : ∀ G, Embeds H G → PolygonCriterion G (M G))

def Geometric (x : Recover.Compact.Drawing E) (H : Plane E) (M : Plane E → Geometry E X) :=
  ∃ G, Embeds H G ∧ ∃ z, Representation G (M G) z ∧ x.data.Represents x.root G z ∧
    ∀ K, Embeds H K → ∀ y, Representation K (M K) y → G.cost z ≤ K.cost y

include ht hc

omit [DecidableEq (Direction D.tree)] [DecidableEq E] in
theorem geometric_output {x : Recover.Compact.Drawing E} (h : x.Optimal H) : Geometric x H M := by
  obtain ⟨G,hG,z,hz,data,least⟩ := h
  exact ⟨G,hG,z,(criteria (ht _ hG) (hc _ hG) _ true).mpr hz,data,
    fun K e y hy => least K e y ((criteria (ht _ e) (hc _ e) _ true).mp hy)⟩

omit [DecidableEq (Direction D.tree)] [DecidableEq E] in
theorem geometric_minimum : familyCost (Embeds H) = minimum (DrawCost H M) := by
  apply congrArg minimum
  funext k
  apply propext
  constructor
  · rintro ⟨G,pg,z,hz,w⟩
    exact ⟨G,pg,z,(criteria (ht _ pg) (hc _ pg) _ true).mpr hz,w⟩
  · rintro ⟨G,pg,z,hz,w⟩
    exact ⟨G,pg,z,(criteria (ht _ pg) (hc _ pg) _ true).mp hz,w⟩

theorem node_program (nn : ns.Nodup) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (ext : m.I.Orders ns all H m.ts) :
    let n := H.vertices.length
    let out := m.run all ext
    out.value = minimum (DrawCost H M) ∧
    (out.drawing = none ↔ ¬∃ k, DrawCost H M k) ∧
    (∀ x, out.drawing = some x → x.Optimal H ∧ Geometric x H M ∧
      x.size ≤ 2+26*n ∧ (∀ a ∈ x.data.words, a.2.length ≤ 7) ∧
      x.data.words.length = H.edges.length) ∧
    m.work out ≤ Instructions.drawFactor*n := by
  intro n out
  obtain ⟨empty,sol,steps⟩ :=
    Instructions.compact_drawing all m.b c.input m.layout ext nn deg
  refine ⟨out.optimum.trans (geometric_minimum ht hc),?_,?_,steps⟩
  · apply empty.trans
    constructor
    · rintro bad ⟨_,G,p,z,hz,_⟩
      exact bad ⟨G,p,z,(criteria (ht _ p) (hc _ p) _ true).mp hz⟩
    · rintro bad ⟨G,p,z,hz⟩
      exact bad ⟨_,G,p,z,(criteria (ht _ p) (hc _ p) _ true).mpr hz,rfl⟩
  · intro x hx
    obtain ⟨opt,h⟩ := sol x hx
    exact ⟨opt,geometric_output ht hc opt,h⟩

end External
end ConvexOrthogonal
