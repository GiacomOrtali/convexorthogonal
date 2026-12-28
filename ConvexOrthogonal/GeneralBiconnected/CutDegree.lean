import ConvexOrthogonal.GeneralBiconnected.StarSize
import ConvexOrthogonal.GeneralBiconnected.CutTriangle

/-! §4.3. A parallel bundle has at most four skeleton edges
because every proper branch supplies a distinct dart at either
pole. Use this to build the ordered pair or triple of children.
The input asserts only the unordered common pair of ends. -/
namespace ConvexOrthogonal.SPQR.Cuts
open Finset
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {d x y : Direction D.tree} {e : E} {i : Wire D}

def BundleAt (D : Data N E V) (n : N) :=
  ∀ (x y : Direction D.tree), x.dst = n → y.dst = n → ∀ v,
    Boundary.Pole (D.poles x.src x.dst) v ↔ Boundary.Pole (D.poles y.src y.dst) v

theorem orient (c : Cuts D H) (h : BundleAt D i.1.src) (hx : i.1.Child x) :
    ∃ b, Aligned D i (x,b) := by
  have polar (a : Bool) : D.endAt i.1 a = D.endAt x false ∨ D.endAt i.1 a = D.endAt x true :=
    (h i.1.flip x rfl hx.1 _).mp ((c.common i.1.flip _).mp
      ((c.common i.1 _).mpr (member i.1 a)).symm)
  have ne := c.endpoints i.1 i.2
  rcases polar i.2 with a|a <;> rcases polar (!i.2) with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact ⟨false,a,b⟩
  · exact ⟨true,a,b⟩
  · exact (ne (a.trans b.symm)).elim

theorem capacity (c : Cuts D H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (j : Wire D) :
    (c.ports j).1.inside.length ≤ 3 := by
  obtain ⟨l,hl,p⟩ := (c.all_named j).1
  have le := p.length_eq.le.trans (deg _ hl)
  have positive := List.length_pos_iff.mpr (c.ports j).1.outside_ne
  rw [List.length_append] at le
  omega

variable [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}

omit [DecidableEq N] [DecidableEq (Direction D.tree)] in
theorem small (c : Cuts D H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4)
    (h : BundleAt D i.1.src) (s : Finset (Direction D.tree))
    (sub : ∀ x ∈ s, i.1.Child x) : s.card ≤ 3 := by
  classical
  have chooseDart (x) (hx : x ∈ s) :
      ∃ z ∈ (c.ports i).1.inside, SideOf D x z.1 := by
    obtain ⟨b,eq,_⟩ := c.orient h (sub x hx)
    obtain ⟨z,hz⟩ := List.exists_mem_of_ne_nil _ (c.spec x b).inside_ne
    obtain ⟨inX,atX⟩ := (c.inside x b z).mp hz
    exact ⟨z,(c.inside _ _ z).mpr ⟨side_le (sub x hx) inX,atX.trans eq.symm⟩,inX⟩
  choose z mem insideX using chooseDart
  let f : s → ↥((c.ports i).1.inside.toFinset) := fun x =>
    ⟨z _ x.property,List.mem_toFinset.mpr (mem _ x.property)⟩
  have inj : Function.Injective f := by
    intro x y he
    have eq : z _ x.property = z _ y.property := congrArg Subtype.val he
    have left := insideX _ x.property
    rw [eq] at left
    exact Subtype.ext (side_unique (sub _ x.property) (sub _ y.property) left (insideX _ y.property))
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_coe,Fintype.card_coe] at le
  exact le.trans ((List.toFinset_card_le _).trans (c.capacity deg i))

def incoming (ds : List (Direction D.tree)) (d : Direction D.tree) :=
  ((SPQR.star ds d.src).erase d).image Direction.flip

theorem incoming_iff {d : Direction D.tree} (full : ∀ y, y ∈ ds) (x) : x ∈ incoming ds d ↔ d.Child x := by
  rw [incoming,mem_image]
  constructor
  · rintro ⟨y,h,rfl⟩
    obtain ⟨ne,s⟩ := mem_erase.mp h
    have src := (mem_filter.mp s).2
    refine ⟨src,fun eq => ne ?_⟩
    change y.dst = d.dst at eq
    cases y; cases d; congr
  · intro hx
    refine ⟨x.flip,mem_erase.mpr ⟨?_,mem_filter.mpr ⟨List.mem_toFinset.mpr (full _),hx.1⟩⟩,rfl⟩
    intro eq
    exact hx.2 (congrArg Direction.dst eq)

theorem incoming_size (full : ∀ y, y ∈ ds) (d : Direction D.tree) :
    (incoming ds d).card + 1 = (SPQR.star ds d.src).card := by
  have inj : Function.Injective (@Direction.flip N D.tree) := by
    intro x y e
    exact congrArg Direction.flip e
  rw [incoming,card_image_of_injective _ inj]
  exact card_erase_add_one (mem_filter.mpr ⟨List.mem_toFinset.mpr (full _),rfl⟩)

end ConvexOrthogonal.SPQR.Cuts
