import ConvexOrthogonal.GeneralBiconnected.OracleBlockOrders
import ConvexOrthogonal.SeriesParallel.SameCutRotation

/-! §5.3. The two special rows are cut at the first darts of the
two exposed walks. All other rows are cyclic. Test them using the
skeleton lists and the record tuple alone. A realization of any
choice of child rotations must pass this same test. -/
namespace ConvexOrthogonal.Oracle
open Angles PartialShape
variable {J D K E : Type} {B : Bundle J D K E} {A : Layout D K E}
  {W : Wiring B A} {u v : PoleSpec (Dart E)} {q : State u v} {G M : Plane E}
  {l r : Side E} {P : Wiring.Pieces B A} {s : A.Setting}
  {a : PortRecord u} {b : Series.Branch M} {w : List (Dart E)}

theorem Angles.AtCut.contains (h : AtCut a b w) : b.d ∈ a.block := by
  obtain ⟨x,y,h,_⟩ := h
  rw [h]
  exact List.mem_append_left _ (List.mem_append_right _ List.mem_cons_self)

theorem Angles.AtCut.rotation (h : AtCut a b w) : (b.darts ++ w).IsRotated a.order := by
  obtain ⟨x,y,h,rfl⟩ := h
  rw [PortRecord.order,h]
  simpa only [List.append_assoc] using
    (List.isRotated_append (l:=b.darts ++ y ++ a.rest) (l':=x))

namespace Wiring

structure Front (W : Wiring B A) where
  U : List (J × Bank)
  V : List (J × Bank)
  rest : List (List (J × Bank))
  atU : frozen B (W.paths.r :: U)
  atV : frozen B (W.paths.l :: V)
  eq : W.vertices = (W.paths.r :: U) :: (W.paths.l :: V) :: rest

namespace Front
variable (F : W.Front) (I : W.Incidence P G l r q)

def first := W.paths.r :: F.U
def second := W.paths.l :: F.V

def check [DecidableEq E] (F : W.Front) (q : State u v) (s : A.Setting) : Bool :=
  decide (A.Filled q s ∧ acceptsPole B A s F.first q.portU ∧
    acceptsPole B A s F.second q.portV ∧ ∀ xs ∈ F.rest, accepts B A s xs)

private theorem row {x y : Dart E} {ds} (hp : G.Partitions) (m : ds ∈ G.vertices)
    (ord : PoleOrder G y w) (i : x ∈ ds) (j : x ∈ w) : ds.IsRotated w := by
  obtain ⟨_,p,t,h,rfl⟩ := ord
  have eq := Lens.Boundary.unique hp m h i (List.perm_append_comm.mem_iff.mp j)
  rw [eq]
  exact List.isRotated_append

private theorem agrees {x : Dart E} {ds} (hp : G.Partitions) (m : ds ∈ G.vertices)
    (ord : PoleOrder G x w) (hd : ds.head? = some x) : ds = w :=
  SameCut.same_start (Lens.Boundary.nodup hp m)
    (row hp m ord (List.mem_of_mem_head? hd) (List.mem_of_mem_head? ord.1)) (hd.trans ord.1.symm)

private theorem start (P : Pieces B A) (x : J × Bank) :
    (Component.pole (P x.1).branch x.2).d = (Pieces.route P x).start := by
  rcases x with ⟨j,_|_⟩
  · exact (P j).branch.startV
  · exact (P j).branch.startU

include F I in
theorem rows (hp : G.Partitions)
    (u : PoleOrder G r.start q.portU.block) (v : PoleOrder G l.start q.portV.block) :
    F.first.flatMap (Pieces.block P) = q.portU.block ∧
    F.second.flatMap (Pieces.block P) = q.portV.block ∧
    ∀ xs ∈ F.rest, Ordinary l r (xs.flatMap (Pieces.block P)) := by
  have pm := I.vertices
  rw [F.eq,List.map_cons,List.map_cons] at pm
  have right : (Pieces.route P W.paths.r).start = r.start :=
    (List.cons.inj I.right).1
  have left : (Pieces.route P W.paths.l).start = l.start :=
    (List.cons.inj I.left).1
  have a : F.first.flatMap (Pieces.block P) = q.portU.block := agrees hp
    (pm.mem_iff.mp List.mem_cons_self) u (congrArg some ((start P W.paths.r).trans right))
  have b : F.second.flatMap (Pieces.block P) = q.portV.block := agrees hp
    (pm.mem_iff.mp (List.mem_cons_of_mem _ List.mem_cons_self)) v
    (congrArg some ((start P W.paths.l).trans left))
  refine ⟨a,b,?_⟩
  have nd := pm.flatten.symm.nodup (hp.vertices.symm.nodup (Plane.darts_nodup _ hp.unique))
  simp only [List.cons_append,List.flatten_cons,List.flatten_append,List.nodup_append] at nd
  intro xs hx
  have inc : xs.flatMap (Pieces.block P) ∈ F.rest.map (List.flatMap (Pieces.block P)) :=
    List.mem_map_of_mem hx
  have hu : r.start ∈ F.first.flatMap (Pieces.block P) := a.symm ▸ List.mem_of_mem_head? u.1
  have hv : l.start ∈ F.second.flatMap (Pieces.block P) := b.symm ▸ List.mem_of_mem_head? v.1
  exact ⟨fun h => nd.2.2 _ hu _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,inc,h⟩))) rfl,
    fun h => nd.2.1.2.2 _ hv _ (List.mem_append_left _ (List.mem_flatten.mpr ⟨_,inc,h⟩)) rfl⟩

include I in
private theorem ordinary (hp : G.Partitions) (ok : I.Consistent s)
    (u : PoleOrder G r.start q.portU.block) (v : PoleOrder G l.start q.portV.block)
    {xs} (m : xs ∈ W.vertices) (ord : Ordinary l r (xs.flatMap (Pieces.block P))) :
    accepts B A s xs := by
  have mem := I.vertices.mem_iff.mp
    (List.mem_append_left _ (List.mem_map_of_mem (f:=List.flatMap (Pieces.block P)) m))
  refine ⟨_,I.order_of ok xs,?_⟩
  intro ds hd
  obtain ⟨_,_,_,a,h,rfl⟩ := I.reading ok hd
  rcases a.position with ⟨o,_⟩ | cut | cut
  · exact (row hp mem o h (List.mem_append_left _ List.mem_cons_self)).symm
  · exact (ord.1 ((row hp mem u h cut.contains).mem_iff.mpr (List.mem_of_mem_head? u.1))).elim
  · exact (ord.2 ((row hp mem v h cut.contains).mem_iff.mpr (List.mem_of_mem_head? v.1))).elim

variable [DecidableEq E]

theorem check_ok (hp : G.Partitions) (ok : I.Consistent s)
    (u : PoleOrder G r.start q.portU.block) (v : PoleOrder G l.start q.portV.block)
    (diff : ∀ t ∈ q.portU.block, t ∉ q.portV.block) :
    F.check q s = true := by
  obtain ⟨a,b,others⟩ := F.rows I hp u v
  unfold check
  apply decide_eq_true
  refine ⟨?_,⟨locked_iff.mpr F.atU,by rw [← a]; exact I.order_of ok _,?_⟩,
    ⟨locked_iff.mpr F.atV,by rw [← b]; exact I.order_of ok _,?_⟩,?_⟩
  · obtain ⟨_,_,e⟩ := ok
    exact I.filled e
  · intro ds hd
    obtain ⟨_,_,_,w,h,rfl⟩ := I.reading ok hd
    rw [a] at h
    rcases w.position with ⟨o,other⟩ | cut | cut
    · obtain ⟨_,x,y,hm,e⟩ := o
      have m := List.perm_append_comm.mem_iff.mp
        (show _ ∈ y ++ x from by rw [e]; exact List.mem_append_left _ List.mem_cons_self)
      have yes := (row hp hm u m h).mem_iff.mpr (List.mem_of_mem_head? u.1)
      exact (other.1 (e ▸ List.perm_append_comm.mem_iff.mp yes)).elim
    · exact cut.rotation
    exact (diff _ h cut.contains).elim
  · intro ds hd
    obtain ⟨_,_,_,w,h,rfl⟩ := I.reading ok hd
    rw [b] at h
    rcases w.position with ⟨o,other⟩ | cut | cut
    · obtain ⟨_,x,y,hm,e⟩ := o
      have m := List.perm_append_comm.mem_iff.mp
        (show _ ∈ y ++ x from by rw [e]; exact List.mem_append_left _ List.mem_cons_self)
      have yes := (row hp hm v m h).mem_iff.mpr (List.mem_of_mem_head? v.1)
      exact (other.2 (e ▸ List.perm_append_comm.mem_iff.mp yes)).elim
    · exact (diff _ cut.contains h).elim
    exact cut.rotation
  · intro xs hx
    have m : xs ∈ W.vertices := by
      rw [F.eq]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
    exact ordinary I hp ok u v m (others _ hx)

end Front
end Wiring
end ConvexOrthogonal.Oracle
