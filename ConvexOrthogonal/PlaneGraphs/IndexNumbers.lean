import ConvexOrthogonal.PlaneGraphs.IndexFlags
import ConvexOrthogonal.PlaneGraphs.IndexTables

/-!
§§3.2 and 6. A constant block of twelve consecutive numbers suffices
for an edge, its two old corners and at most five virtual pairs.
The numbering of the original edge records is part of the RAM input.
-/
namespace ConvexOrthogonal.Plane
open Indexing
variable {E : Type} {G : Plane E}

theorem Partitions.edges_positive (part : G.Partitions) (hne : G.outer ≠ []) :
    0 < G.edges.length := by
  obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ hne
  exact List.length_pos_of_mem ((mem_darts d _).mp (part.walks.mem_iff.mp
    (List.mem_flatten.mpr ⟨_,List.mem_cons_self,hd⟩)))

/-- For canonical input IDs there is no numbering pass. -/
def givenNumbers {m : ℕ} (H : Plane (Fin m)) (h : H.edges.length = m) : H.Numbers :=
  ⟨Fin.cast h.symm,fun _ _ _ _ e => Fin.ext (congrArg (@Fin.val H.edges.length) e)⟩

namespace BlockID

def base : SubDart E → E
  | .inl (e,_) => e
  | .inr (e,_,_) => e

def localID : SubDart E → ℕ
  | .inl (_,b) => b.toNat
  | .inr (_,i,b) => 2 * (min i 4 + 1) + b.toNat

def Valid : SubDart E → Prop
  | .inl _ => True
  | .inr (_,i,_) => i < 5

theorem lt (d : SubDart E) : localID d < 12 := by
  rcases d with ⟨_,b⟩ | ⟨_,i,b⟩ <;> cases b <;> simp [localID] <;> omega

theorem injective {d d' : SubDart E} (h : Valid d) (k : Valid d')
    (be : base d = base d') (l : localID d = localID d') : d = d' := by
  rcases d with ⟨e,b⟩ | ⟨e,i,b⟩ <;> rcases d' with ⟨f,c⟩ | ⟨f,j,c⟩ <;>
    cases b <;> cases c <;> simp [Valid,base,localID] at * <;> grind

def addr (a : G.Numbers) (d : SubDart E) : Fin (12 * G.edges.length) :=
  ⟨12 * (a.tag (base d)).val + localID d, by have := lt d; omega⟩

variable [DecidableEq E]

theorem occurs (part : G.Partitions) {d : SubDart E}
    (hd : d ∈ G.subdivision.vertices.flatten) : base d ∈ G.edges ∧ Valid d := by
  obtain ⟨l,hl,hd⟩ := List.mem_flatten.mp hd
  rcases List.mem_append.mp hl with h | h
  · obtain ⟨v,hv,rfl⟩ := List.mem_map.mp h
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    exact ⟨(mem_darts x _).mp (part.vertices.mem_iff.mp (List.mem_flatten.mpr ⟨_,hv,hx⟩)),
      trivial⟩
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨e,he,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have le : G.slots e ≤ 5 := by unfold slots; split <;> decide
    have lt : i < 5 := lt_of_lt_of_le (List.mem_range.mp hi) le
    simp [virtualPair] at hd
    rcases hd with rfl | rfl <;> exact ⟨he,lt⟩

def numbering (part : G.Partitions) (a : G.Numbers) :
    Address G.subdivision.vertices.flatten (12 * G.edges.length) where
  tag := addr a
  unique x hx y hy e := by
    obtain ⟨mx,vx⟩ := occurs part hx
    obtain ⟨my,vy⟩ := occurs part hy
    have lx := lt x
    have ly := lt y
    have eq := congrArg Fin.val e
    simp only [addr] at eq
    exact injective vx vy (a.unique _ mx _ my (Fin.ext (by omega))) (by omega)

end BlockID

variable [DecidableEq E]

/-- Every embedding admits such input IDs. Searching the list by
`idxOf` here is only used to prove existence, never in the scan. -/
theorem hasNumbers (part : G.Partitions) (hne : G.outer ≠ []) : Nonempty G.Numbers := by
  let tag (x : E) : Fin G.edges.length :=
    if h : x ∈ G.edges then ⟨_,List.idxOf_lt_length_iff.mpr h⟩
    else ⟨0,part.edges_positive hne⟩
  refine ⟨⟨tag,fun x hx y hy e => ?_⟩⟩
  have eq := congrArg Fin.val e
  simp only [tag,dite_eq_left hx,dite_eq_left hy] at eq
  have h := congrArg (fun i : ℕ => G.edges[i]?) eq
  simpa only [List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hx),
    List.getElem?_eq_getElem (List.idxOf_lt_length_iff.mpr hy),
    List.getElem_idxOf,Option.some.injEq] using h

theorem corners_positive (part : G.Partitions) (hne : G.outer ≠ []) :
    0 < G.subdivision.corners := by
  rw [corner_count part]
  have := part.edges_positive hne
  omega

def scanIndex (part : G.Partitions) (hne : G.outer ≠ []) (a : G.Numbers) :
    G.subdivision.Indices := by
  let H := cached a
  have eq : H = G.subdivision := cached_eq part a
  let b : Address H.vertices.flatten (12 * G.edges.length) :=
    eq.symm ▸ BlockID.numbering part a
  let I := H.indexTables b (by rw [eq]; exact corners_positive part hne)
    (by rw [eq]; exact part.subvertex_nodup) (by rw [eq]; exact part.subwalk_perm)
  exact eq ▸ I

end ConvexOrthogonal.Plane
