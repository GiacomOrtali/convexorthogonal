import ConvexOrthogonal.GeneralBiconnected.CutOrigin
import ConvexOrthogonal.GeneralBiconnected.RotationSolution

/-! §5.4. Locate the scans in the two faces of the deleted edge.
The counted scripts are precisely the scripts produced by the two passes. -/
namespace ConvexOrthogonal.SPQR
open Mixed Oracle
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 1300000
variable {N E V J : Type} {D : Data N E V} {L : SPQR.Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {W : Plane (Direction D.tree)}
    {H : Plane E} {F : Wire D → Region E}
    [DecidableEq (Direction D.tree)] [DecidableEq E] [DecidableEq J]

omit [DecidableEq (Direction D.tree)] in
theorem Mixed.Kit.Valid.selects {K : Kit J L d q} {R : RStep D d J} {X C}
    (h : K.Valid R F X C) : R.Selects K.shape C := by
  intro j k e
  apply (h.frozen j).mp
  rw [e]
  rfl

omit [DecidableEq (Direction D.tree)] in
theorem Templates.Checked.direct {Z : Templates J L d u v} {m : Mirrors D d J}
    (ok : Z.Checked m H F) (sides : ∀ b, (Templates.mirror m b).Borders W) :
    Scripts.Scanned (Z.scripts m) W H (Templates.mirror m) Z.flags := by
  refine ⟨?_,sides,fun _ _ _ => rfl,?_⟩
  · intro b
    apply ok.wired
    cases b <;> simp [Templates.mirror,Mirrors.family]
  · intro q h b C hc p hp
    obtain ⟨K,e,rfl⟩ := Option.map_eq_some_iff.mp hp
    exact ⟨⟨K.data⟩,((ok.placed q h).valid b C hc K e).selects⟩

variable [DecidableEq N] {ds : List (Direction D.tree)} {B : Skeletons D ds}

theorem LocalOrder.Checked.direct {i : Wire D}
    {p : LocalOrder (B.Children i.1.src) L i.1 (L i).1 (L i).2} {z : p.Builder}
    (ok : p.Checked z H F) (r : D.kind i.1.src = .R)
    (orig : LocalOrder.Origin (L:=L) B i p) :
    Scripts.Located ((p.compile z).scripts r) (B.graph i.1.src) := by
  cases p with
  | basic g => exact (Generator.impossible g r).elim
  | rigid m =>
    obtain ⟨a,o,rfl,_⟩ := orig
    change Templates.Checked z _ H F at ok
    exact (ok.direct (fun b => (o.faces (fun _ => false) b).borders)).located

omit [DecidableEq E] in
private theorem transfer {i j : N} (eq : i = j)
    (g : Generator (B.Children i) L d u v) (r : D.kind d.src = .R)
    (ok : Scripts.Located (g.scripts r) (B.graph i)) :
    Scripts.Located (Generator.rekey (K:=B.Children) eq g r) (B.graph j) := by
  subst j
  exact ok

theorem Rotations.Setup.direct_located {R : Rotations B.Children D L}
    {ns : List N} {all : ∀ n, n ∈ ns} {ts : List (Trial D)} {Z : R.Builders}
    (z : R.Setup ns all Z H ts) (origin : ∀ i, LocalOrder.Origin (L:=L) B i (R i))
    (i : N) (hi : D.kind i = .R) :
    ((R.machine Z).outgoing B i hi).Located := by
  intro d hd b
  exact transfer (B:=B) (Machine.source B i hi hd) ((R.machine Z) (d,b))
    (Machine.local_kind B i hi hd)
    ((z.localData (d,b)).direct _ (origin (d,b)))

end ConvexOrthogonal.SPQR
