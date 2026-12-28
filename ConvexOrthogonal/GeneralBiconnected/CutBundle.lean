import ConvexOrthogonal.GeneralBiconnected.CutDegree

/-! §§4.3 and 5.6. Classify the messages at a parallel node.
The list of all children is read from the incidence star. -/
namespace ConvexOrthogonal.SPQR.Cuts
variable {N E V : Type} {D : Data N E V} {H : Plane E}
    {d x y : Direction D.tree} {i : Wire D}

private theorem from_list (c : Cuts D H) (h : BundleAt D i.1.src) (k : D.kind i.1.src = .P)
    (xs : List (Direction D.tree)) (lo : 2 ≤ xs.length) (hi : xs.length ≤ 3) (nd : xs.Nodup)
    (members : ∀ t, t ∈ xs ↔ i.1.Child t) : Basic D i := by
  match xs with
  | [] | [_] => simp at lo
  | [x,y] =>
    have cx := (members x).mp (by simp)
    have cy := (members y).mp (by simp)
    obtain ⟨a,ha⟩ := c.orient h cx
    obtain ⟨b,hb⟩ := c.orient h cy
    have ne : x ≠ y := by simpa using nd
    have cover (t) (ht : i.1.Child t) : t = x ∨ t = y := by simpa using (members t).mpr ht
    exact .pair ⟨(x,a),(y,b),cx,cy,ne,cover⟩ k ha hb
  | [x,y,z] =>
    have cx := (members x).mp (by simp)
    have cy := (members y).mp (by simp)
    have cz := (members z).mp (by simp)
    obtain ⟨a,ha⟩ := c.orient h cx
    obtain ⟨b,hb⟩ := c.orient h cy
    obtain ⟨f,hf⟩ := c.orient h cz
    have distinct : (x ≠ y ∧ x ≠ z) ∧ y ≠ z := by simpa [not_or] using nd
    have cover (t) (ht : i.1.Child t) : t = x ∨ t = y ∨ t = z := by
      simpa using (members t).mpr ht
    exact .triple ⟨(x,a),(y,b),(z,f),cx,cy,cz,distinct.1.1,distinct.1.2,distinct.2,cover⟩
      k ha hb hf
  | _::_::_::_::_ => simp at hi

theorem parallel [DecidableEq N] [DecidableEq (Direction D.tree)] {ds : List (Direction D.tree)}
    (c : Cuts D H) (deg : ∀ l ∈ H.vertices, l.length ≤ 4) (norm : Normalized D ds)
    (full : ∀ t, t ∈ ds) (h : BundleAt D i.1.src) (k : D.kind i.1.src = .P) : Basic D i := by
  have min := norm i.1.src (by simp [k])
  rw [← incoming_size full] at min
  have max := c.small deg h (incoming ds i.1) (fun _ hx => (incoming_iff full _).mp hx)
  apply from_list c h k (incoming ds i.1).toList
  · rw [Finset.length_toList]; omega
  · simpa using max
  · exact Finset.nodup_toList _
  intro t
  rw [Finset.mem_toList,incoming_iff full]

end ConvexOrthogonal.SPQR.Cuts
