import ConvexOrthogonal.GeneralBiconnected.Frozen
import ConvexOrthogonal.GeneralBiconnected.PathArcs
import ConvexOrthogonal.SeriesParallel.Ports
import ConvexOrthogonal.SeriesParallel.Joins

/-! §5.3, le:compatible-R-oracle. Restoration on paths and cyclic boundaries.
Each factor may independently shrink to the empty word. In particular no
positive lower bound on the number of non-flat corners is needed. -/
namespace ConvexOrthogonal.Restoration
open Compatibility Join
variable {t : PathType} {vs ws : List Word}

/-- Ordered pointwise replacement, also allowing unchanged intervening sectors. -/
inductive Replaces (t : PathType) : List Word → List Word → Prop where
  | nil : Replaces t [] []
  | cons {v w vs ws} : Improves t v w → Replaces t vs ws →
      Replaces t (v :: vs) (w :: ws)

theorem Replaces.corner (x : Turn) (h : Replaces t vs ws) :
    Replaces t (x.toList :: vs) (x.toList :: ws) :=
  .cons ⟨turn_ok ..,turn_ok ..,Dominates.refl ..⟩ h

theorem Replaces.linear (h : Replaces t vs ws) (hw : NoPair t.critical ws.flatten) :
    NoPair t.critical vs.flatten ∧ Dominates t (summary vs.flatten) (summary ws.flatten) := by
  induction h with
  | nil => exact ⟨hw,Dominates.refl ..⟩
  | @cons v w vs ws h _ ih =>
    rw [List.flatten_cons] at hw ⊢
    obtain ⟨ht,dt⟩ := ih ((noPair_append _ _ _).mp hw).2.1
    obtain ⟨hm,dm⟩ := append_right ws.flatten h.2.2 h.1.1 hw
    obtain ⟨hf,df⟩ := append_left v dt ht hm
    exact ⟨hf,df.trans dm⟩

theorem Replaces.path (h : Replaces t vs ws) (hw : Admissible t ws.flatten) :
    Improves t vs.flatten ws.flatten ∧ (t = .O → caps vs.flatten ≤ caps ws.flatten) := by
  obtain ⟨hv,hd⟩ := h.linear hw.1
  have hc : t = .O → caps vs.flatten ≤ caps ws.flatten := by
    rintro rfl
    exact caps_mono hv hw.1 hd
  exact ⟨⟨⟨hv,fun e => Nat.le_trans (hc e) (hw.2 e)⟩,hw,hd⟩,hc⟩

theorem Replaces.face (h : Replaces t vs ws) (hw : Closed t ws.flatten) :
    Closed t vs.flatten ∧ (t = .O → cyclicCaps vs.flatten = cyclicCaps ws.flatten) := by
  obtain ⟨hv,hd⟩ := h.linear ((cyclicNoPair_iff _ _).mp hw.2).1
  have hc := close_context hd hv hw.2
  refine ⟨⟨hd.rotation.trans hw.1,hc⟩,?_⟩
  rintro rfl
  exact cyclic_caps_eq hc hw.2 hd.rotation

/-- After restoring all the child drawings the **original** requested
summary still passes, including the empty mask and the three-cap test. -/
theorem Replaces.request {q : Summary} {xs : Entries} (h : Replaces t vs ws)
    (hx : xs ≠ []) (hs : strip xs = ws.flatten) (hr : Realizable t q)
    (hq : t = .O → ∃ w, Admissible .O w ∧ summary w = q ∧ caps w ≤ 3)
    (flow : PathArcs.Network t q xs) :
    Chain.Bounded 3 t vs.flatten ∧ Dominates t (summary vs.flatten) q := by
  have ok := (PathArcs.three_cap_test hx hr hq).mp flow
  rw [hs] at ok
  obtain ⟨imp,le⟩ := h.path ok.1.1
  exact ⟨⟨imp.1,fun e => Nat.le_trans (le e) (ok.1.2 e)⟩,imp.2.2.trans ok.2⟩

variable {E : Type} {G : Plane E} {u v : PoleSpec (Dart E)} {q : State u v}

/-- Extract both sides from one and the same minimizer. The short words
are only representatives of the request and may be unrelated to one
another. The port records of the minimizer are exactly the requested ones. -/
theorem restore_frozen {a b : Word} {n : Nat}
    (sa : Frozen.Shortest q.kind.left q.L a) (sb : Frozen.Shortest q.kind.right q.R b)
    (fee : PartialShape G → Nat)
    (hn : State.dominanceTable (Table.exactCost PartialShape.HasState fee) q = some n) :
    ∃ p : PartialShape G, fee p = n ∧ p.kind = q.kind ∧
      p.MatchesAt p.right.start q.portU ∧ p.MatchesAt p.left.start q.portV ∧
      Improves q.kind.left p.L a ∧ Improves q.kind.right p.R b := by
  obtain ⟨⟨p,s,⟨pu,pv,ks,dl,dr⟩,⟨kp,sl,sr,mu,mv⟩,cost⟩,_⟩ := Table.witness.mp hn
  have k := kp.trans ks
  have l : Admissible q.kind.left p.L := k ▸ p.left_ok
  have r : Admissible q.kind.right p.R := k ▸ p.right_ok
  rw [ks, ← sl, ← sa.2.1] at dl
  rw [ks, ← sr, ← sb.2.1] at dr
  exact ⟨p,cost,k,pu ▸ mu,pv ▸ mv,⟨l,sa.1,dl⟩,⟨r,sb.1,dr⟩⟩

end ConvexOrthogonal.Restoration
