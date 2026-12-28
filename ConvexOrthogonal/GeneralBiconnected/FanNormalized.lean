import ConvexOrthogonal.GeneralBiconnected.FanTriangle
import ConvexOrthogonal.GeneralBiconnected.FanCuts
import ConvexOrthogonal.GeneralBiconnected.CutDegree
import ConvexOrthogonal.GeneralBiconnected.StarSize

/-! §2. Preserve incidence in non-series skeletons. In particular
all parallel bundles keep the same poles and all old nonsingleton
skeletons retain at least three edges. -/
namespace ConvexOrthogonal.SPQR.Cycles
open Direction Cuts
variable {N E V : Type} {D : Data N E V} (C : Cycles D) [DecidableEq N]

def lift (d : Direction D.tree) : Direction C.refineData.tree :=
  ⟨C.fan.atEdge d.src d.dst,C.fan.atEdge d.dst d.src,Fan.Adj.across _ _ d.edge⟩

theorem lift_inj : Function.Injective C.lift := by
  intro d e h
  have a : d.src = e.src := congrArg (fun z : Direction C.refineData.tree => z.src.1) h
  have b : d.dst = e.dst := congrArg (fun z : Direction C.refineData.tree => z.dst.1) h
  cases d; cases e; congr

theorem collapse (d : Direction C.refineData.tree) (ne : C.refineData.kind d.dst ≠ .S) :
    ∃ a : Direction D.tree, d = C.lift a ∧ a.dst = d.dst.1 := by
  obtain ⟨e,s,t⟩ := C.old_node (Fan.Adj.reverse d.edge) ne
  exact ⟨⟨d.src.1,d.dst.1,D.tree.symm e⟩,by
    rcases d with ⟨x,y,h⟩
    exact Direction.mk.injEq .. |>.mpr ⟨t,s⟩,rfl⟩

theorem bundles (h : ∀ i, D.kind i = .P → BundleAt D i) (x : C.Node)
    (k : C.refineData.kind x = .P) : BundleAt C.refineData x := by
  intro u v a b w
  have ne : C.refineData.kind x ≠ .S := by rw [k]; decide
  obtain ⟨y,e,hy⟩ := C.collapse u (by rw [a]; exact ne)
  obtain ⟨z,f,hz⟩ := C.collapse v (by rw [b]; exact ne)
  rw [a] at hy
  rw [b] at hz
  rw [e,f]
  change Boundary.Pole (C.refineData.poles (C.fan.atEdge y.src y.dst)
      (C.fan.atEdge y.dst y.src)) w ↔
    Boundary.Pole (C.refineData.poles (C.fan.atEdge z.src z.dst)
      (C.fan.atEdge z.dst z.src)) w
  rw [C.old_poles y.edge,C.old_poles z.edge]
  exact h x.1 k y z hy hz w

omit [DecidableEq N] in
private theorem flip_ne {T : Tree N} {u v : Direction T} (ne : u ≠ v) : u.flip ≠ v.flip :=
  fun eq => ne (by simpa using congrArg Direction.flip eq)

variable [DecidableEq (Direction D.tree)] [DecidableEq (Direction C.refineData.tree)]
    {ds : List (Direction D.tree)} {out : List (Direction C.refineData.tree)}

theorem normalized (h : Normalized D ds) (full : ∀ i, i ∈ out) :
    Normalized C.refineData out := by
  intro x ne
  have hit (u : Direction C.refineData.tree) (e : u.src = x) : u ∈ star out x :=
    Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (full _),e⟩
  by_cases k : C.refineData.kind x = .S
  · obtain ⟨p⟩ := C.triangle x k
    let a := p.x.1.flip
    let b := p.y.1.flip
    let c := p.z.1.flip
    have sub : ({a,b,c} : Finset _ ) ⊆ star out x := by
      intro u hu
      simp only [Finset.mem_insert,Finset.mem_singleton] at hu
      rcases hu with rfl|rfl|rfl
      · exact hit _ p.atX
      · exact hit _ p.atY
      · exact hit _ p.atZ
    have size : ({a,b,c} : Finset _).card = 3 := by
      have n : a ≠ b := flip_ne p.xy
      have m : b ≠ c := flip_ne p.yz
      have t : a ≠ c := flip_ne p.zx.symm
      simp [n,m,t]
    exact size ▸ Finset.card_le_card sub
  · apply (h x.1 ne).trans
    apply Finset.card_le_card_of_injOn C.lift _ C.lift_inj.injOn
    intro d hd
    apply hit
    have u := (Finset.mem_filter.mp hd).2
    have src : (C.lift d).src.1 = x.1 := u
    have sn : D.kind (C.lift d).src.1 ≠ .S := by rw [src]; exact k
    exact (C.single_node _ sn).symm.trans
      ((congrArg C.fan.first src).trans (C.single_node x k))

end ConvexOrthogonal.SPQR.Cycles
