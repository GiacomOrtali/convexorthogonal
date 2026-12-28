import ConvexOrthogonal.SeriesParallel.RecoverOrders
import ConvexOrthogonal.SeriesParallel.TwoPass

/-! §4.5. Follow the minimizing states by recursion on the side of
a directed tree edge. The cache and the instructions are reused at
every step. The expanded plans enter only in the specification. -/
namespace ConvexOrthogonal.SPQR
open Recover Direction
variable {N E V : Type} {D : Data N E V} {L : Ports D} [DecidableEq E]
  {d : Direction D.tree} {u v : PoleSpec (Dart E)}

def Gate.back (g : Gate D L d u v)
    (F : Wire D → Region E) (P : Region E)
    (valid : ∃ sub, P = (g.tree sub).region ∧ (g.tree sub).edges.Nodup ∧
      ∀ j h, F j = (sub j h).region)
    (cache : (j : Wire D) → Entry L j)
    (resume : ∀ j, d.Child j.1 → ReadBack (F j) (Rows.read (cache j))) :
    ReadBack P (Rows.read (g.step false (fun j _ => cache j))) := by
  cases g with
  | edge a _ hu hv =>
    have eq : P = Q.region a := by
      obtain ⟨sub,he,_⟩ := valid
      exact he
    simp only [eq,step,Plan.finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows]
    exact Recover.edge a hu hv
  | series _ p _ =>
    have facts : P = Region.series (F p.x) (F p.y) (L p.x).2 (L p.y).1 ∧
        Two (F p.x) (F p.y) ∧
        Region.Separate (L p.x).1 (L p.x).2 ∧ Region.Separate (L p.y).1 (L p.y).2 := by
      obtain ⟨sub,he,nd,hs⟩ := valid
      rw [hs _ p.cx,hs _ p.cy]
      exact ⟨he,⟨_,_,(sub _ p.cx).tracks,(sub _ p.cy).tracks,nd⟩,
        (sub _ p.cx).separate,(sub _ p.cy).separate⟩
    obtain ⟨eq,h,dx,dy⟩ := facts
    simp only [eq,step,Plan.finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows]
    exact Recover.series h dx dy _ _ (resume _ p.cx) (resume _ p.cy)
  | @both u v _ p _ =>
    have facts : P = Region.both (F p.x) (F p.y) (L p.x).1 (L p.x).2 (L p.y).1 (L p.y).2 u v ∧
        Two (F p.x) (F p.y) ∧
        Region.Separate (L p.x).1 (L p.x).2 ∧ Region.Separate (L p.y).1 (L p.y).2 := by
      obtain ⟨sub,he,nd,hs⟩ := valid
      rw [hs _ p.cx,hs _ p.cy]
      exact ⟨he,⟨_,_,(sub _ p.cx).tracks,(sub _ p.cy).tracks,nd⟩,
        (sub _ p.cx).separate,(sub _ p.cy).separate⟩
    obtain ⟨eq,h,dx,dy⟩ := facts
    simp only [eq,step,Plan.finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows]
    exact Recover.both h dx dy _ _ (resume _ p.cx) (resume _ p.cy)
  | @six u v _ p _ =>
    have facts : P = Region.six (F p.x) (F p.y) (F p.z) (L p.x).1 (L p.x).2 (L p.y).1 (L p.y).2
        (L p.z).1 (L p.z).2 u v ∧
        Three (F p.x) (F p.y) (F p.z) ∧
        Region.Separate (L p.x).1 (L p.x).2 ∧ Region.Separate (L p.y).1 (L p.y).2 ∧ Region.Separate (L p.z).1 (L p.z).2 := by
      obtain ⟨sub,he,nd,hs⟩ := valid
      rw [hs _ p.cx,hs _ p.cy,hs _ p.cz]
      exact ⟨he,⟨_,_,_,(sub _ p.cx).tracks,(sub _ p.cy).tracks,(sub _ p.cz).tracks,nd⟩,
        (sub _ p.cx).separate,(sub _ p.cy).separate,(sub _ p.cz).separate⟩
    obtain ⟨eq,h,dx,dy,dz⟩ := facts
    simp only [eq,step,Plan.finish,Bool.false_eq_true,↓reduceIte,Rows.exact_rows]
    exact Recover.six h dx dy dz _ _ _ (resume _ p.cx) (resume _ p.cy) (resume _ p.cz)

namespace Instructions
variable (I : Instructions D L) (ns : List N) (all : ∀ n, n ∈ ns)
    (cache : (j : Wire D) → Entry L j)

def ExactCache : Prop := ∀ i, cache i = (I.expand ns all i).evaluate false

theorem step_eq (ok : I.ExactCache ns all cache) (i : Wire D) :
    cache i = (I i).step false (fun j _ => cache j) := by
  rw [ok i,expand]
  simp only [show ∀ j, cache j = (I.expand ns all j).evaluate false from ok]
  exact ((I i).step_tree false _).symm

def recover (ok : I.ExactCache ns all cache) (i : Wire D) :
    ReadBack (I.expand ns all i).region (Rows.read (cache i)) := by
  have nd := (I.owns ns all i).1
  rw [I.step_eq ns all cache ok i]
  exact (I i).back (fun j => (I.expand ns all j).region) _
    ⟨fun j _ => I.expand ns all j, by rw [expand], by rw [expand] at nd; exact nd,
     fun _ _ => rfl⟩ cache (fun j _hj => recover ok j)
termination_by weight ns i.1
decreasing_by exact _hj.smaller ns (all _)

end Instructions
end ConvexOrthogonal.SPQR
