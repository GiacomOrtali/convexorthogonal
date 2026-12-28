import ConvexOrthogonal.GeneralBiconnected.RFromStar
import ConvexOrthogonal.GeneralBiconnected.LensForced

/-! §§2, 5.3. Replace each incident skeleton dart by the real darts
of its child at this vertex. Disjointness uses the tree cut. For
completeness use that a vertex common to the two sides of an SPQR
tree edge is a pole. The test only needs the original vertex lists. -/
namespace ConvexOrthogonal
open SPQR
variable {N E V J : Type} {D : Data N E V} {H : Plane E}

theorem Lens.AtPort.full {c i : N} {v : V} {p : PoleSpec (Dart E)}
    (z : Lens.AtPort D c i v p) (a : Dart E) :
    a ∈ p.inside ++ p.outside ↔ Lens.atVertex D v a := by
  rw [List.mem_append,z.inside,z.outside]
  exact ⟨fun h => h.elim And.right And.right,fun h => (Tree.split (D.q a.1)).imp
    (fun s => ⟨s,h⟩) (fun s => ⟨s,h⟩)⟩

namespace SPQR
abbrev TokenAt (D : Data N E V) := Dart (Direction D.tree)

structure RBlocks (D : Data N E V) (G : Plane (Direction D.tree)) (i : N) where
  base : TokenAt D → V
  spec : TokenAt D → PoleSpec (Dart E)
  rigid : D.kind i = .R
  labels : ∀ e, e ∈ G.edges ↔ e.src = i
  rows : ∀ l ∈ G.vertices, ∃ v, ∀ x : TokenAt D, x ∈ l ↔ x.1 ∈ G.edges ∧ base x = v
  port : ∀ x : TokenAt D, x.1 ∈ G.edges → Lens.AtPort D x.1.dst i (base x) (spec x)
  common : ∀ e ∈ G.edges, ∀ v, Boundary.Vertex D.endpoints (D.expansion e.dst i) v →
      Boundary.Vertex D.endpoints (D.expansion i e.dst) v →
      v = base (e,false) ∨ v = base (e,true)

namespace RBlocks
variable {G : Plane (Direction D.tree)} {i : N} (B : RBlocks D G i)
    {l : List (TokenAt D)} {x y : TokenAt D} {a : Dart E}

def block (x : TokenAt D) := (B.spec x).inside

theorem adj (B : RBlocks D G i) {e} (he : e ∈ G.edges) : D.tree.adj e.dst i :=
  (B.labels _ |>.mp he) ▸ D.tree.symm e.edge

theorem incident {v : V} {keep : E → Prop} (h : keep a.1)
    (u : Lens.atVertex D v a) : Boundary.Vertex D.endpoints keep v := by
  obtain ⟨e,b⟩ := a
  cases b
  · exact ⟨_,e,h,.inl ⟨u.symm,rfl⟩⟩
  · exact ⟨_,e,h,.inr ⟨u.symm,rfl⟩⟩

theorem disjoint (B : RBlocks D G i) (p : G.CutSurface) (hl : l ∈ G.vertices)
    (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) : List.Disjoint (B.block x) (B.block y) := by
  obtain ⟨_,s⟩ := B.rows l hl
  have mx := ((s x).mp hx).1
  have my := ((s y).mp hy).1
  apply List.disjoint_left.mpr
  intro d ha hb
  have eq := Tree.unique_child (B.adj mx) (B.adj my)
    (((B.port x mx).inside d).mp ha).1 (((B.port y my).inside d).mp hb).1
  have src := ((B.labels _).mp mx).trans ((B.labels _).mp my).symm
  have same (u v : Direction D.tree) (h : u.src = v.src) (g : u.dst = v.dst) :
      u = v := by cases u; cases v; congr
  have e := same _ _ src eq
  have bad := p.loopless l hl x hx
  obtain ⟨c,b⟩ := x
  obtain ⟨d,f⟩ := y
  change c = d at e
  subst d
  cases b <;> cases f <;> first | exact ne rfl | exact bad hy

theorem packed (B : RBlocks D G i) (p : G.CutSurface) (hl : l ∈ G.vertices) :
    (l.flatMap B.block).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun x _ => (List.nodup_append.mp (B.spec x).distinct).1,?_⟩
  exact (Lens.Boundary.nodup p.part hl).imp_of_mem
    (fun ha hb ne => B.disjoint p hl ha hb ne)

theorem locate (B : RBlocks D G i) (hl : l ∈ G.vertices)
    (hx : x ∈ l) (here : Lens.atVertex D (B.base x) a) : a ∈ l.flatMap B.block := by
  obtain ⟨v,s⟩ := B.rows l hl
  obtain ⟨mx,vx⟩ := (s x).mp hx
  rcases Tree.branches (T := D.tree) (a := i) (D.q a.1) with eq|⟨j,hj,h⟩
  · have bad := D.q_kind a.1
    rw [eq,B.rigid] at bad
    contradiction
  by_cases same : x.1.dst = j
  · subst j
    exact List.mem_flatMap.mpr ⟨_,hx,((B.port x mx).inside a).mpr ⟨h,here⟩⟩
  let e : Direction D.tree := ⟨i,j,D.tree.symm hj⟩
  have edge : e ∈ G.edges := (B.labels _).mpr rfl
  obtain ⟨b,hb⟩ := List.exists_mem_of_ne_nil _ (B.spec x).inside_ne
  obtain ⟨m,uv⟩ := ((B.port x mx).inside b).mp hb
  have other : D.expansion i j b.1 := Tree.nested (B.adj mx) same m
  have common := B.common e edge _ (incident (a:=a) h here) (incident other uv)
  obtain ⟨y,hy,base⟩ : ∃ y : TokenAt D, y.1 = e ∧ B.base y = B.base x := by
    rcases common with t|t
    · exact ⟨(e,false),rfl,t.symm⟩
    · exact ⟨(e,true),rfl,t.symm⟩
  have me : y.1 ∈ G.edges := by rw [hy]; exact edge
  apply List.mem_flatMap.mpr
  refine ⟨y,(s y).mpr ⟨me,base.trans vx⟩,((B.port y me).inside a).mpr ?_⟩
  rw [base,hy]
  exact ⟨h,here⟩

theorem total (B : RBlocks D G i) (p : G.CutSurface) (hl : l ∈ G.vertices) (hx : x ∈ l) :
    (l.flatMap B.block).Perm ((B.spec x).inside ++ (B.spec x).outside) := by
  obtain ⟨v,s⟩ := B.rows l hl
  obtain ⟨mx,vx⟩ := (s x).mp hx
  apply (List.perm_ext_iff_of_nodup (B.packed p hl) (B.spec x).distinct).mpr
  intro a
  rw [(B.port x mx).full]
  refine ⟨?_,fun h => B.locate hl hx h⟩
  intro h
  obtain ⟨y,hy,ha⟩ := List.mem_flatMap.mp h
  obtain ⟨my,vy⟩ := (s y).mp hy
  rw [vx,← vy]
  exact (((B.port y my).inside a).mp ha).2

end RBlocks
end SPQR
end ConvexOrthogonal
