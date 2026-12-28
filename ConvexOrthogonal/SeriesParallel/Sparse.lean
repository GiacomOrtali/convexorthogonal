import ConvexOrthogonal.SeriesParallel.ClosureScan

/-! co:closure. Only pairs of finite entries need the two cyclic tests.
The filter is applied before taking products. In particular this avoids
forming a list of the full product of two 99²-element key sets. -/
namespace ConvexOrthogonal.Plane.Removal
open Table

def active (A : Key → Cost) : List (Key × Nat) :=
  keys.filterMap fun x => (A x).map fun i => (x,i)

theorem mem_active {A : Key → Cost} {x : Key} {i : Nat} :
    (x,i) ∈ active A ↔ x ∈ keys ∧ A x = some i := by
  rw [active,List.mem_filterMap]
  constructor
  · rintro ⟨y,hy,eq⟩
    obtain ⟨j,hj,h⟩ := Option.map_eq_some_iff.mp eq
    cases h
    exact ⟨hy,hj⟩
  · rintro ⟨hx,he⟩
    exact ⟨x,hx,by simp [he]⟩

def sparse (A : Key → Cost) (B : Split → Key → Cost) : Cost :=
  let xs := active A
  best splits fun a =>
    let ys := active (B a)
    best xs fun x => best ys fun y =>
      if test a x.1 y.1 then some (x.2+y.2) else none

theorem sparse_correct (A : Key → Cost) (B : Split → Key → Cost) :
    sparse A B = scan A B := by
  apply Table.ext
  intro b
  rw [scan_iff]
  simp only [sparse,best_iff]
  constructor
  · rintro ⟨a,_,⟨x,i⟩,hx,⟨y,j⟩,hy,h⟩
    obtain ⟨mx,ex⟩ := mem_active.mp hx
    obtain ⟨my,ey⟩ := mem_active.mp hy
    split at h
    · refine ⟨a,x,y,i,j,mx,my,by assumption,⟨_,ex,Nat.le_refl _⟩,⟨_,ey,Nat.le_refl _⟩,?_⟩
      simpa [Below] using h
    · simp [Below] at h
  · rintro ⟨a,x,y,i,j,hx,hy,ht,⟨k,hk,lk⟩,⟨l,hl,ll⟩,le⟩
    exact ⟨a,mem_splits _,(x,k),mem_active.mpr ⟨hx,hk⟩,(y,l),mem_active.mpr ⟨hy,hl⟩,
      k+l,by simp [ht],by omega⟩

end ConvexOrthogonal.Plane.Removal
