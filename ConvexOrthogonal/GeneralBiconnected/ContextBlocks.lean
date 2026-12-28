import ConvexOrthogonal.GeneralBiconnected.ContextFill
import ConvexOrthogonal.GeneralBiconnected.OracleSkeletonSlots

/-! §4 le:21(b). The ordered blocks at the endpoints of the
distinguished component are unchanged, including the angle
following every dart except the last. -/
namespace ConvexOrthogonal.Oracle.Seam.Replacement
open PartialShape
variable {J E : Type} {S Y : Seam J E} {k : J} {x : Item E}
    {u v : PoleSpec (Dart E)} {s : State u v}

private theorem from_port {G : Plane E} (p : PartialShape G)
    (A : Series.Branch G) {r : PortRecord u} (m : p.MatchesAt A.d r) :
    A.darts = r.block ∧ A.tail.map p.angle = r.insideSectors.map (fun n : Nat => (n : Int)) := by
  obtain ⟨⟨hd,a,b,hv,e⟩,inside,_⟩ := m.spec
  have mem : A.d ∈ a ++ b :=
    List.perm_append_comm.mem_iff.mp (by rw [e]; exact List.mem_of_mem_head? hd)
  have present : A.d ∈ A.before ++ A.after :=
    List.perm_append_comm.mem_iff.mp (by rw [A.block]; exact List.mem_cons_self)
  have eq := Lens.Boundary.unique A.partition hv
    (A.split.mem_iff.mpr List.mem_cons_self) mem present
  have rot : A.darts.IsRotated r.block := by
    rw [← e,Series.Branch.darts,← A.block]
    exact List.isRotated_append.trans (by rw [← eq]; exact List.isRotated_append)
  have block := SameCut.same_start (List.nodup_append.mp A.nodup).1 rot
    (show A.darts.head? = r.block.head? from hd.symm)
  refine ⟨block,?_⟩
  rw [inside,← block,Series.Branch.darts,List.drop_succ_cons,List.drop_zero,angles,List.map_map]
  apply List.map_congr_left
  intro i hi
  have pos := (p.sizes _ ((Plane.mem_darts _ _).mpr (A.tail_fact hi).1)).1
  exact (Int.toNat_of_nonneg (by omega)).symm

private theorem from_state (B : Skeleton S) (j : J) (b : Bank)
    (m : (S.item j).2.HasState s) :
    B.block (j,b) = (match b with | .left => s.portV.block | .right => s.portU.block) ∧
    (B.branchAt (j,b)).tail.map (S.item j).2.angle =
      (match b with | .left => s.portV.insideSectors | .right => s.portU.insideSectors).map
        (fun n : Nat => (n : Int)) := by
  cases b
  · exact from_port _ (B.branchAt (j,.left)) (by rw [B.first]; exact m.2.2.2.2)
  · exact from_port _ (B.branchAt (j,.right)) (by rw [B.first]; exact m.2.2.2.1)

private theorem equal_item {i y : Item E} (A : Series.Branch i.1) (B : Series.Branch y.1)
    (b : Bank) (e : i = y)
    (f : A.d = (match b with | .left => i.2.left | .right => i.2.right).start)
    (g : B.d = (match b with | .left => y.2.left | .right => y.2.right).start) :
    A.darts = B.darts ∧ A.tail.map i.2.angle = B.tail.map y.2.angle := by
  subst y
  have eq := (SameCut.refl i.2.partition).branch (a:=A) (b:=B) (f.trans g.symm)
  exact ⟨eq,congrArg (fun l => l.map i.2.angle) (List.cons.inj eq).2⟩

variable (h : Replacement S k x s) [DecidableEq J] (T : Skeleton S)

theorem rows (y : J × Bank) :
    (h.fill T).block y = T.block y ∧
    ((h.fill T).branchAt y).tail.map (h.put.item y.1).2.angle =
      (T.branchAt y).tail.map (S.item y.1).2.angle := by
  rcases y with ⟨j,b⟩
  by_cases e : j = k
  · subst j
    have old := from_state T k b h.old
    have fresh := from_state (h.fill T) k b (s:=s) (by rw [h.hit]; exact h.fresh)
    exact ⟨fresh.1.trans old.1.symm,fresh.2.trans old.2.symm⟩
  exact equal_item ((h.fill T).branchAt (j,b)) (T.branchAt (j,b)) b (h.keep e)
    ((h.fill T).first _) (T.first _)

theorem blocks : (h.fill T).block = T.block := funext fun y => (h.rows T y).1

theorem starts (y : J × Bank) : (h.put.route y).start = (S.route y).start := by
  rcases y with ⟨j,b⟩
  by_cases e : j = k
  · subst j
    have t := h.old.replace h.fresh
    cases b
    · change (h.put.item k).2.left.start = _
      rw [h.hit]; exact t.2.2.2.2.1.symm
    · change (h.put.item k).2.right.start = _
      rw [h.hit]; exact t.2.2.2.1.symm
  cases b
  · exact congrArg (fun z : Item E => z.2.left.start) (h.keep e)
  · exact congrArg (fun z : Item E => z.2.right.start) (h.keep e)

theorem values {a b : PoleSpec (Dart E)} (q : State a b) :
    (h.fill T).values q = T.values q := by
  funext y
  rw [Skeleton.values,Skeleton.values,(h.rows T y).2]
  rfl

end ConvexOrthogonal.Oracle.Seam.Replacement
