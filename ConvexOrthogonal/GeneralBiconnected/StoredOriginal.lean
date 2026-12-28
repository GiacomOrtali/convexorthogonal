import ConvexOrthogonal.GeneralBiconnected.StoredAssembly

/-! §5.6. Construct an expansion in the original child families, then
read the chosen state and price on that expansion. -/
namespace ConvexOrthogonal.SPQR.RStep
open Oracle Recover
variable {N E V J C K : Type} {D : Data N E V} {d : Direction D.tree}
    {B : Bundle J C K E} {A : Oracle.Layout C K E} {W : Wiring B A}
    {R : RStep D d J} {F : Wire D → Region E} {u v : PoleSpec (Dart E)} {q : State u v}
    {r : C → Option Letter} {z : K → Item E} {pin : C → Option Int}
    {s : Requests A.child} {b : Nat} [DecidableEq E]

variable (out : B.Outputs A (fun j => F (R.wire j)) r z) (idx : B.Indexed A q)

def originals : Parts J E where
  item j := ⟨(out j).G,(out j).original⟩
  owner := B.owner
  home j e he := idx.home j _ (out j).installed.member e ((out j).same.edges.mem_iff.mpr he)

theorem origin (h : R.Matches W F) :
    let S := Bundle.seam out idx
    let T := Bundle.skeleton out idx W
    let G := (R.expand (originals out idx)).graph
    SameCut T.graph G ∧ R.region F G (S.left T.paths) (S.right T.paths) := by
  intro S T G
  have same : Same (parts T) (originals out idx) :=
    ⟨fun j => (out j).same,fun _ => rfl,fun _ => rfl⟩
  obtain ⟨g,l,r'⟩ := h.identify (Bundle.expands out idx W) rfl
  obtain ⟨a,m,n⟩ := R.substitute same
  exact ⟨g.symm ▸ a,originals out idx,fun j => (out j).member,rfl,l.trans m,r'.trans n⟩

private def record (i : Item E) (p : Oracle.Ports q i) : State u v where
  portU := q.portU
  portV := q.portV
  kind := i.2.kind
  L := summary i.2.L
  R := summary i.2.R
  realL := ⟨_,i.2.left_ok,rfl⟩
  realR := ⟨_,i.2.right_ok,rfl⟩
  balance := by rw [p.2.1.spec.2.2,p.2.2.spec.2.2]; exact i.2.balance

omit [DecidableEq E] in
private theorem dom {i : Item E} (p : Oracle.Ports q i) (corr : A.Corresponds r z i)
    (ok : A.Checks q r (actual z)) (h : A.Indexed q) : (record i p).DominatesState q := by
  obtain ⟨_,_,t,hd,_,l,r'⟩ := ok.sides h
  have left : summary (A.leftWord r z) = summary i.2.L := by
    simpa only [List.nil_append,List.append_nil] using (corr.1.linear [] [] q.kind.left).1
  have right : summary (A.rightWord r z) = summary i.2.R := by
    simpa only [List.nil_append,List.append_nil] using (corr.2.linear [] [] q.kind.right).1
  refine ⟨rfl,rfl,p.1,?_,?_⟩
  · have eq : t.L = summary i.2.L := l.trans left
    change Dominates i.2.kind.left (summary i.2.L) q.L
    rw [← eq,p.1,← hd.2.2.1]
    exact hd.2.2.2.1
  · have eq : t.R = summary i.2.R := r'.trans right
    change Dominates i.2.kind.right (summary i.2.R) q.R
    rw [← eq,p.1,← hd.2.2.1]
    exact hd.2.2.2.2

variable [DecidableEq J]

def assemble (matchR : R.Matches W F) (marks : W.Matched q pin)
    (h : A.Indexed q) (ok : A.Checks q r (actual z)) (pos : Positioned A.child s)
    (real : Supplies A.child s z) (price : A.realizedCost r z = b) :
    Dominance.Answer (R.region F) q b := by
  have loc : A.Local q r z s :=
    ⟨ok.records pos real,(ok.sides h).1,(ok.sides h).2.1⟩
  let S := Bundle.seam out idx
  let T := Bundle.skeleton out idx W
  let G := (R.expand (originals out idx)).graph
  have build := (Bundle.expands out idx W).assembly (Bundle.real out idx) marks loc
  have same := (origin out idx matchR).1
  let p := build.build loc.records loc.left loc.right
  let i : Item E := ⟨G,same.copy p⟩
  have m : Oracle.Ports q ⟨T.graph,p⟩ := build.ports loc.records loc.left loc.right
  have ports : Oracle.Ports q i := by
    refine ⟨m.1,?_,?_⟩
    · obtain ⟨xs,o,hx⟩ := m.2.1
      exact ⟨xs,same.order o,hx⟩
    · obtain ⟨xs,o,hx⟩ := m.2.2
      exact ⟨xs,same.order o,hx⟩
  have corr : A.Corresponds r z i := build.corresponds loc.records loc.left loc.right
  refine ⟨record i ports,dom ports corr ok h,G,i.2,(origin out idx matchR).2,
    ⟨rfl,rfl,rfl,ports.2⟩,?_⟩
  change G.cost S.shape = _
  rw [← same.cost]
  exact (S.cost build.edges).trans ((Bundle.cost out idx).trans price)

end ConvexOrthogonal.SPQR.RStep
