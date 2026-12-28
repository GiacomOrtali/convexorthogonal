import ConvexOrthogonal.SeriesParallel.RegionMinimum

/-! §4.4. At a parallel node all permutations select from the same
child regions. The parent is the union of the marked plane families. -/
namespace ConvexOrthogonal.Region
open Table
variable {E : Type} {u v ua va ub vb uc vc : PoleSpec (Dart E)}
  {P Q R : Region E} {a b e : List E}

def both (P Q : Region E) (ua va ub vb u v : PoleSpec (Dart E)) :=
  either (parallel P Q ua va ub vb u v) (parallel Q P ub vb ua va u v)

def six (P Q R : Region E) (ua va ub vb uc vc u v : PoleSpec (Dart E)) :=
  either (triple P Q R ua va ub vb uc vc u v)
  (either (triple P R Q ua va uc vc ub vb u v)
  (either (triple Q P R ub vb ua va uc vc u v)
  (either (triple Q R P ub vb uc vc ua va u v)
  (either (triple R P Q uc vc ua va ub vb u v)
    (triple R Q P uc vc ub vb ua va u v)))))

private theorem lastSwap : (a ++ b ++ e).Perm (a ++ e ++ b) := by
  rw [List.append_assoc,List.append_assoc]
  exact List.perm_append_comm.append_left _

private theorem firstSwap : (a ++ b ++ e).Perm (b ++ a ++ e) :=
  List.perm_append_comm.append_right _

private theorem cycle : (a ++ b ++ e).Perm (b ++ e ++ a) := by
  rw [List.append_assoc]
  exact List.perm_append_comm

theorem Tracks.both (p : Tracks P a) (q : Tracks Q b) :
    Tracks (Region.both P Q ua va ub vb u v) (a ++ b) :=
  (p.parallel q).merge ((q.parallel p).perm List.perm_append_comm)

theorem Tracks.six (p : Tracks P a) (q : Tracks Q b) (r : Tracks R e) :
    Tracks (Region.six P Q R ua va ub vb uc vc u v) (a ++ b ++ e) :=
  (p.triple q r).merge (((p.triple r q).perm lastSwap).merge
    (((q.triple p r).perm firstSwap).merge
    (((q.triple r p).perm cycle.symm).merge
    (((r.triple p q).perm cycle).merge ((r.triple q p).perm (firstSwap.trans cycle.symm))))))

variable [DecidableEq E]

theorem both_min (hp : Tracks P a) (hq : Tracks Q b) (nd : (a ++ b).Nodup)
    (dx : Separate ua va) (dy : Separate ub vb) (s : State u v) :
    Parallel.bothOrders (ua := ua) (va := va) (ub := ub) (vb := vb)
      (Item.table (items P)) (Item.table (items Q)) s =
      Item.table (items (both P Q ua va ub vb u v)) s := by
  apply Table.ext
  intro n
  rw [Parallel.bothOrders_below,parallel_min hp hq nd dx dy,
    parallel_min hq hp (List.perm_append_comm.nodup nd) dy dx,both,either_below]

theorem six_min (hp : Tracks P a) (hq : Tracks Q b) (hr : Tracks R e)
    (nd : (a ++ b ++ e).Nodup) (dx : Separate ua va) (dy : Separate ub vb)
    (dz : Separate uc vc) (s : State u v) :
    Triple.sixOrders (ux := ua) (vx := va) (uy := ub) (vy := vb) (uz := uc) (vz := vc)
      (Item.table (items P)) (Item.table (items Q)) (Item.table (items R)) s =
      Item.table (items (six P Q R ua va ub vb uc vc u v)) s := by
  apply Table.ext
  intro n
  rw [Triple.sixOrders_below,triple_min hp hq hr nd dx dy dz,
    triple_min hp hr hq (lastSwap.nodup nd) dx dz dy,
    triple_min hq hp hr (firstSwap.nodup nd) dy dx dz,
    triple_min hq hr hp (cycle.nodup nd) dy dz dx,
    triple_min hr hp hq (cycle.symm.nodup nd) dz dx dy,
    triple_min hr hq hp (firstSwap.nodup (cycle.nodup nd)) dz dy dx]
  simp only [six,either_below]

end ConvexOrthogonal.Region
