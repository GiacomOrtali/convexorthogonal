import ConvexOrthogonal.PlaneGraphs.IndexPrepared
import ConvexOrthogonal.PlaneGraphs.SolverDelivered

/-!
§§3.4 and 6. Write the solver files with direct flag lookups.
The array contains one boolean for every corner of G*. Its setup
includes initializing the array and creating and scattering all
flag records. The file bound still charges the earlier flag pass.
-/
namespace ConvexOrthogonal.Plane.Report
open Flow Network Layout.Index
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {E : Type} [DecidableEq E] {G : Plane E}

theorem array_flags {n : ℕ} (xs : List (Fin n)) :
    (fun c : Fin n => (Indexing.flags xs)[c]) = flags xs := by
  funext c
  apply Bool.eq_iff_iff.mpr
  rw [Indexing.flagged,flag_iff]

variable (I : G.subdivision.Indices)

def arrayBase : File (Nodes G.subdivision) G.ArcIx :=
  let p := Indexing.flags I.paid
  ⟨supplyList G,arcList G,(fun a =>
    let e := I.endpoints a
    ⟨e.1,e.2,I.cap a,price (G := G) (fun c => p[c]) a⟩),I.supply⟩

theorem arrayBase_eq : arrayBase I = base I := by
  unfold arrayBase base
  dsimp only
  rw [array_flags]

def arrayInner : File I.InnerNode I.InnerArc :=
  let f := arrayBase I
  ⟨contractNodes I,f.arcs.select I.keep,fun a =>
    let e := f.info a.val
    ⟨I.identify e.src,I.identify e.dst,e.cap,e.cost⟩,I.innerSupply⟩

theorem arrayInner_eq : arrayInner I = contracted I := by
  rw [arrayInner,arrayBase_eq]
  rfl

def arrayTree (T : I.net.Spanning G.treeRoot) :=
  (arrayBase I).tree G.treeRoot T.parent ((supplyList G).budget I.supply) (penalty G)

def arrayContract (T : I.innerNet.Spanning (innerRoot I)) :=
  (arrayInner I).tree (innerRoot I) T.parent ((supplyList G).budget I.supply) (penalty G)

theorem arrayTree_eq (T : I.net.Spanning G.treeRoot) :
    arrayTree I T = treeFile I T := by rw [arrayTree,arrayBase_eq]; rfl

theorem arrayContract_eq (T : I.innerNet.Spanning (innerRoot I)) :
    arrayContract I T = contractFile I T := by rw [arrayContract,arrayInner_eq]; rfl

def flagWork := G.subdivision.corners + 4*I.paid.length

theorem flag_bound (part : G.Partitions) (deg : ∀ l ∈ G.vertices, l.length ≤ 4) :
    flagWork I ≤ 120*G.vertices.length := by
  have em := part.max_edges deg
  have vm := G.virtual_count
  have cf := corner_count part
  have le := Finset.card_le_univ I.paid.toFinset
  rw [List.toFinset_card_of_nodup I.paid_unique,Fintype.card_fin] at le
  have len : I.paid.length ≤ G.subdivision.corners := le
  unfold flagWork
  omega

theorem indexLinear (part : G.Partitions) (hne : G.outer ≠ []) (a : G.Numbers)
    (I : G.subdivision.Indices) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    scanWork part hne a + flagWork I ≤ 2700*G.vertices.length :=
  (Nat.add_le_add (scan_work a part hne deg euler) (flag_bound I part deg)).trans (by omega)

def arrayWork (part : G.Partitions) (hne : G.outer ≠ []) (a : G.Numbers)
    (I : G.subdivision.Indices) (T : I.net.Spanning G.treeRoot) :=
  scanWork part hne a + dfsCost I + flagWork I + fileCost I T

def arrayInnerWork (part : G.Partitions) (hne : G.outer ≠ []) (a : G.Numbers)
    (I : G.subdivision.Indices) (T : I.innerNet.Spanning (innerRoot I)) :=
  scanWork part hne a + dfsInnerCost I + flagWork I + innerFileCost I T

theorem array_linear (part : G.Partitions) (hne : G.outer ≠ []) (a : G.Numbers)
    (I : G.subdivision.Indices) (deg : ∀ l ∈ G.vertices, l.length ≤ 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    (∀ T, arrayWork part hne a I T ≤ 33000*G.vertices.length) ∧
    (∀ T, arrayInnerWork part hne a I T ≤ 33000*G.vertices.length) := by
  have ps := scan_work a part hne deg euler
  have fs := flag_bound I part deg
  have n := vertices_positive part hne
  have nodes := (network_size part deg euler).1
  have corners := corner_count part
  have ends := part.max_edges deg
  have count := G.virtual_count
  have normal := (Network.TreeScan.finish G.subdivision.numbering I.pairs G.treeRoot).2
  have inner := (Network.TreeScan.finish I.innerNumbering I.innerPairs (innerRoot I)).2
  have len := I.inner_size
  rw [I.pairs_size] at normal
  have s := files_linear I part deg euler hne
  constructor
  · intro T
    have := s.1 T
    rw [arrayWork,dfsCost,Layout.arc_length]
    omega
  · intro T
    have := s.2 T
    rw [arrayInnerWork,dfsInnerCost,Layout.arc_length]
    omega

end ConvexOrthogonal.Plane.Report
