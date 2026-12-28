import ConvexOrthogonal.PlaneGraphs.TreeSearch
import ConvexOrthogonal.Conclusions.InnerNetwork

/-!
# §§3.4 and 6. Enumerating nodes and pairs for both support graphs

The vertex, corner and collector addressing ranges are disjoint.
After contraction the surviving corners keep their original numbers.
Use one list of four potential arcs per corner, retaining exactly
the required arcs for each support.
-/
namespace ConvexOrthogonal.Layout
open Flow Network.TreeScan

variable {D : Type} (G : Layout D)

def arcRow (c : G.CornerIx) : List (Index.Arc G.CornerIx) :=
  [.inl c,.inr (.inl c),.inr (.inr (.inl c)),.inr (.inr (.inr c))]

def arcList := (List.finRange G.corners).flatMap (arcRow G)

theorem arcs_all (e : Index.Arc G.CornerIx) : e ∈ G.arcList := by
  rcases e with c | c | c | c <;>
    exact List.mem_flatMap.mpr ⟨c,List.mem_finRange _,by simp [arcRow]⟩

theorem arc_length : G.arcList.length = 4 * G.corners := by
  have eq (xs : List G.CornerIx) : (xs.flatMap (arcRow G)).length = 4*xs.length := by
    induction xs with
    | nil => rfl
    | cons c cs ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
      change 4 + _ = _
      omega
  exact (eq (List.finRange G.corners)).trans (congrArg (4 * ·) (List.length_finRange (n:=G.corners)))

def slot : Index.Nodes G → Fin G.nodes
  | .inl v => ⟨v.val,by unfold nodes; omega⟩
  | .inr (.inl c) => ⟨G.vertices.length+c.val,by unfold nodes corners; omega⟩
  | .inr (.inr f) => ⟨G.vertices.length+G.corners+f.val,by unfold nodes; omega⟩

def numbering : Index.Nodes G ↪ Fin G.nodes where
  toFun := G.slot
  inj' x y e := by
    have k := congrArg Fin.val e
    rcases x with v | c | f <;> rcases y with v' | c' | f' <;>
      simp only [slot,corners,Sum.inl.injEq,Sum.inr.injEq,Fin.ext_iff] at k ⊢ <;> omega

namespace Index
variable {G} (I : G.Indices)

def putBack : I.InnerNode → Nodes G
  | .inl v => vertex v
  | .inr (.inl c) => corner c.val
  | .inr (.inr f) => collector f

def innerNumbering : I.InnerNode ↪ Fin G.nodes where
  toFun := G.slot ∘ I.putBack
  inj' x y e := by
    have k := G.numbering.injective (a₁:=I.putBack x) (a₂:=I.putBack y) e
    rcases x with v | c | f <;> rcases y with v' | c' | f' <;>
      simp_all [putBack,corner,vertex,collector,Subtype.ext_iff]

def endpoints : Arc G.CornerIx → Nodes G × Nodes G
  | .inl c => (vertex (I.owner c),corner c)
  | .inr (.inl c) => (corner c,vertex (I.owner c))
  | .inr (.inr (.inl c)) =>
    if I.ty c = .I then (corner (I.next.symm c),corner c)
    else (corner c,corner (I.next.symm c))
  | .inr (.inr (.inr c)) =>
    if I.ty c = .I then (corner c,collector (I.face c))
    else (collector (I.face c),corner c)

theorem endpoints_eq (e) : I.endpoints e = (I.net.src e,I.net.dst e) := by
  rcases e with c | c | c | c <;> first | rfl |
    by_cases h : I.ty c = .I <;> simp [endpoints,net,Network.combine,oriented,link,h]

def pairs := G.arcList.map I.endpoints

theorem supported : Support I.net I.pairs := by
  have e : I.endpoints = fun d => (I.net.src d,I.net.dst d) := funext I.endpoints_eq
  rw [pairs,e]
  exact Support.of_all I.net G.arcs_all

def liveArcs : List I.InnerArc :=
  G.arcList.filterMap fun e => if h : I.keep e then some ⟨e,h⟩ else none

def innerPairs := I.liveArcs.map (fun d => ((I.endpoints d.val).map I.identify I.identify))

theorem innerSupported : Support I.innerNet I.innerPairs := by
  have mem (e : I.InnerArc) : e ∈ I.liveArcs := by
    refine List.mem_filterMap.mpr ⟨e.val,G.arcs_all _,?_⟩
    rw [dite_eq_left e.property]
  have e (d : I.InnerArc) : (I.endpoints d.val).map I.identify I.identify =
      (I.innerNet.src d,I.innerNet.dst d) := by rw [endpoints_eq]; rfl
  rw [innerPairs,funext e]
  exact Support.of_all _ mem

theorem pairs_size : I.pairs.length = 4*G.corners := by rw [pairs,List.length_map,arc_length]

theorem inner_size : I.innerPairs.length ≤ 4*G.corners := by
  rw [innerPairs,List.length_map,← G.arc_length]
  exact List.length_filterMap_le _ _

end Index
end ConvexOrthogonal.Layout
