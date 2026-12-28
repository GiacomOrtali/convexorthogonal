import ConvexOrthogonal.GeneralBiconnected.MixedFaces

/-! §5.6. A common rotation invariant for a mixed expansion.
No condition here mentions a shape or a query. -/
namespace ConvexOrthogonal.SPQR
variable {N E V : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {F : Wire D → Region E} {H : Plane E}
    {A : Wire D → Frame E → Prop}

structure Surface (H : Plane E) (D : Data N E V) (d : Direction D.tree)
    (u v : PoleSpec (Dart E)) (P : Region E) (B : Frame E → Prop) : Prop where
  side : SideData D d u v P
  regular : P.Regular
  connected : P.Connected
  interior : Region.Interior H P
  marked : P.Marked u v
  lengths : ∀ G l r, P G l r → ∀ f ∈ G.inner, 2 ≤ f.length
  parts : ∀ G l r, P G l r → G.Partitions
  outer : ∀ G l r, P G l r → G.outer = r.darts ++ l.darts
  euler : ∀ G l r, P G l r → G.vertices.length + G.inner.length = G.edges.length + 1
  builds : Frame.Builds B P u v

def Gate.frames (g : Gate D L d u v) (A : Wire D → Frame E → Prop) : Frame E → Prop := by
  cases g with
  | edge a _ _ _ => exact fun x => x = Frame.edge a
  | series _ p _ => exact Frame.Two Frame.series (A p.x) (A p.y)
  | both _ p _ => exact Frame.both (A p.x) (A p.y)
  | six _ p _ => exact Frame.six (A p.x) (A p.y) (A p.z)

abbrev Situated (H : Plane E) (L : Ports D) (F : Wire D → Region E)
    (A : Wire D → Frame E → Prop) (i : Wire D) :=
  Surface H D i.1 (L i).1 (L i).2 (F i) (A i)

theorem Gate.surface (g : Gate D L d u v) (w : g.Wired) (hp : H.Partitions)
    (poles : ∀ i, Named H (L i).1 (L i).2) (uv : Named H u v)
    (ih : ∀ i : Wire D, d.Child i.1 → Situated H L F A i) :
    Surface H D d u v (g.region F) (g.frames A) := by
  have side : SideData D d u v (g.region F) := g.side (fun i h => (ih i h).side)
  refine ⟨side,?_,?_,?_,?_,fun _ _ _ h => g.lengths (fun i e => (ih i e).lengths) h,
    ?_,fun _ _ _ h => g.outer h,fun _ _ _ h => g.euler h,?_⟩
  · cases g with
    | edge a => exact .edge a
    | series k p _ | both k p _ =>
      obtain ⟨_,ha,ta⟩ := (ih _ p.cx).side.edges
      obtain ⟨_,hb,tb⟩ := (ih _ p.cy).side.edges
      have nd := (Owns.of_pair p (by rw [k]; decide) ha hb).1
      first
      | exact (ih _ p.cx).regular.series (ih _ p.cy).regular ta tb nd
      | exact (ih _ p.cx).regular.both (ih _ p.cy).regular ta tb nd
    | six _ p _ =>
      exact (ih _ p.cx).regular.six (ih _ p.cy).regular (ih _ p.cz).regular
  · cases g with
    | edge a =>
      rintro _ _ _ ⟨rfl,_⟩
      exact Q.connected a
    | series _ p _ => exact (ih _ p.cx).connected.series (ih _ p.cy).connected
    | both _ p _ => exact (ih _ p.cx).connected.both (ih _ p.cy).connected
    | six _ p _ => exact (ih _ p.cx).connected.six (ih _ p.cy).connected (ih _ p.cz).connected
  · cases g with
    | edge a => exact .edge a
    | series _ p _ => exact (ih _ p.cx).interior.series (ih _ p.cy).interior (poles _).2
    | both _ p _ => exact (ih _ p.cx).interior.both (ih _ p.cy).interior
    | six _ p _ => exact (ih _ p.cx).interior.six (ih _ p.cy).interior (ih _ p.cz).interior
  · cases g with
    | edge a _ x y => exact .edge x y
    | series _ p _ => exact (ih _ p.cx).marked.series (ih _ p.cy).marked
    | both _ p _ => exact .both hp (poles p.x) (poles p.y) uv
    | six _ p _ => exact .six hp (poles p.x) (poles p.y) (poles p.z) uv
  · intro G l r h
    obtain ⟨_,own,t⟩ := side.edges
    exact g.partitions ((t _ _ _ h).1.symm.nodup own.1) h
  · cases g with
    | edge a _ x y => exact .edge x y
    | series k p _ =>
      obtain ⟨_,ha,ta⟩ := (ih _ p.cx).side.edges
      obtain ⟨_,hb,tb⟩ := (ih _ p.cy).side.edges
      have nd := (Owns.of_pair p (by rw [k]; decide) ha hb).1
      exact (ih _ p.cx).builds.series (ih _ p.cy).builds w ta tb nd
    | both k p _ =>
      obtain ⟨_,ha,ta⟩ := (ih _ p.cx).side.edges
      obtain ⟨_,hb,tb⟩ := (ih _ p.cy).side.edges
      have nd := (Owns.of_pair p (by rw [k]; decide) ha hb).1
      simp only [Wired] at w
      exact (ih _ p.cx).builds.both (ih _ p.cy).builds w.1 w.2 ta tb nd
    | six k p _ =>
      obtain ⟨_,ha,ta⟩ := (ih _ p.cx).side.edges
      obtain ⟨_,hb,tb⟩ := (ih _ p.cy).side.edges
      obtain ⟨_,hc,tc⟩ := (ih _ p.cz).side.edges
      have nd := (Owns.of_triple p (by rw [k]; decide) ha hb hc).1
      simp only [Wired] at w
      exact (ih _ p.cx).builds.six (ih _ p.cy).builds (ih _ p.cz).builds w.1 w.2 ta tb tc nd

end ConvexOrthogonal.SPQR
