import ConvexOrthogonal.GeneralBiconnected.RPlacement
import ConvexOrthogonal.GeneralBiconnected.RigidCandidates
import ConvexOrthogonal.GeneralBiconnected.OracleTemplateEntry

/-!
# §5.5. Locate the frozen keys in prepared skeleton orders

A frozen key must actually occur in a block of the wiring. Neither
an inactive row nor an inner quadrilateral can supply that occurrence.
At each pole we pick one inside dart of each relevant block. The
disjointness follows from the pole specification and the permutation
of the block concatenation onto its inside darts.
-/
namespace ConvexOrthogonal.SPQR
open Oracle
variable {N E V J : Type} {D : Data N E V} {L : Ports D} {d : Direction D.tree}
    {u v : PoleSpec (Dart E)} {q : State u v} {T : Mixed.Template J E}
    {R : RStep D d J} {H : Plane E}

theorem Mixed.Template.Prepared.key (h : T.Prepared L d q) (k : T.keys) :
    ∃ j, T.bundle.model j = .frozen k := by
  let a : Atom T.cells T.keys := .inr (k,.left)
  have old : a ∈ T.layout.inventory :=
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨k,h.rows.all k,List.mem_cons_self⟩)
  have block (x) (hx : a ∈ T.bundle.sites.block x) :
      ∃ j, T.bundle.model j = .frozen k := by
    refine ⟨x.1,?_⟩
    change a ∈ (T.bundle.model x.1).material.slots x.2 at hx
    cases e : T.bundle.model x.1 with
    | frozen i =>
      simp [e,Component.material,Material.slots,a] at hx
      rw [hx.1]
    | chain _ | lens _ =>
      cases b : x.2 <;> simp [e,b,a,Component.material,Material.slots] at hx
  have cycle (xs) (hx : a ∈ T.bundle.sites.cycle xs) :
      ∃ j, T.bundle.model j = .frozen k := by
    obtain ⟨x,_,m⟩ := List.mem_flatMap.mp hx
    exact block x ((List.mem_cons.mp m).resolve_left (by simp [a]))
  have path (x xs) (hx : a ∈ T.bundle.sites.path x xs) :
      ∃ j, T.bundle.model j = .frozen k :=
    (List.mem_append.mp hx).elim (block x) (cycle xs)
  have mem := h.rows.corners.mem_iff.mpr old
  have decomp : (T.layout.rows q).flatMap Prod.snd =
      T.layout.left ++ T.layout.right ++ T.layout.inner.flatten ++ T.layout.inactive.flatten := by
    simp [Oracle.Layout.rows,Oracle.Layout.leftRow,Oracle.Layout.rightRow,List.flatMap_map]
  rw [decomp,← T.wiring.left,← T.wiring.right] at mem
  rcases List.mem_append.mp mem with rows | outside
  · rcases List.mem_append.mp rows with openRows | inner
    · exact (List.mem_append.mp openRows).elim (path _ _) (path _ _)
    obtain ⟨xs,hx,ha⟩ := List.mem_flatten.mp inner
    rcases List.mem_append.mp (h.faces.mem_iff.mp hx) with named | more
    · obtain ⟨ys,_,rfl⟩ := List.mem_map.mp named
      exact cycle ys ha
    obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp more
    cases e : T.bundle.model j <;> simp [e,Component.extra] at hj
    subst xs
    simp [a] at ha
  obtain ⟨xs,hx,ha⟩ := List.mem_flatten.mp outside
  obtain ⟨_,eq,_⟩ := h.inactive _ hx _ ha
  contradiction

namespace RStep

def Selects (R : RStep D d J) (T : Mixed.Template J E) (C : Finset J) : Prop :=
  ∀ j k, T.bundle.model j = .frozen k → j ∈ R.atPole ∨ j ∈ C

private theorem pole {K : Type} {xs : List (J × Bank)} {p : PoleSpec (Dart E)}
    (w : (R.darts L xs).Perm p.inside) (name : K → J) (inj : Function.Injective name)
    {ks : List K} (nd : ks.Nodup) (all : ∀ k ∈ ks, name k ∈ xs.map Prod.fst) :
    ∃ pick : K → Dart E, (ks.map pick).Nodup ∧ ks.map pick ⊆ p.inside := by
  classical
  have one (k) (m : k ∈ ks) :
      ∃ e, ∃ x ∈ xs, x.1 = name k ∧ e ∈ (R.spec L x).inside := by
    obtain ⟨x,hx,eq⟩ := List.mem_map.mp (all k m)
    obtain ⟨e,he⟩ := List.exists_mem_of_ne_nil _ (R.spec L x).inside_ne
    exact ⟨e,x,hx,eq,he⟩
  obtain ⟨fallback,_⟩ := List.exists_mem_of_ne_nil _ p.inside_ne
  let pick (k) := if h : k ∈ ks then (one k h).choose else fallback
  have label (k) (m : k ∈ ks) :
      ∃ x ∈ xs, x.1 = name k ∧ pick k ∈ (R.spec L x).inside := by
    simp only [pick,dite_eq_left m]
    exact (one k m).choose_spec
  refine ⟨pick,List.Nodup.map_on ?_ nd,?_⟩
  · intro i hi j hj eq
    obtain ⟨x,hx,ex,dx⟩ := label i hi
    obtain ⟨y,hy,ey,dy⟩ := label j hj
    rw [eq] at dx
    have unique : (R.darts L xs).Nodup := w.symm.nodup (List.nodup_append.mp p.distinct).1
    have same := Bundle.unique_cell (f:=fun a => (R.spec L a).inside) unique hx hy dx dy
    exact inj (ex.symm.trans ((congrArg Prod.fst same).trans ey))
  · intro e he
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp he
    obtain ⟨x,hx,_,dx⟩ := label k hk
    exact w.mem_iff.mp (List.mem_flatMap.mpr ⟨x,hx,dx⟩)

theorem Wired.frozen {C : Finset J} (w : R.Wired H L u v)
    {p : Mixed.Pattern J L d q} (h : p.shape.Prepared L d q)
    (sel : R.Selects p.shape C) : p.Frozen C := by
  classical
  obtain ⟨name,model⟩ := Classical.axiomOfChoice h.key
  have inj : Function.Injective name := by
    intro i j eq
    have e := model i
    rw [eq,model] at e
    exact (Component.frozen.inj e).symm
  let ks := p.shape.layout.keys
  let U := ks.filter (fun k => decide (name k ∈ R.order.first.map Prod.fst))
  let V := ks.filter (fun k => decide (name k ∈ R.order.second.map Prod.fst))
  let X := ks.filter (fun k => decide (name k ∈ C))
  have nd : ks.Nodup := h.rows.keys
  obtain ⟨a,da,ia⟩ := pole w.first name inj (ks:=U) (nd.filter _)
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  obtain ⟨b,db,ib⟩ := pole w.second name inj (ks:=V) (nd.filter _)
    (fun _ m => of_decide_eq_true (List.mem_filter.mp m).2)
  refine ⟨U,V,X,a,b,name,nd,?_,da,ia,db,ib,(nd.filter _).map inj,?_⟩
  · intro k hk
    have e := sel _ _ (model k)
    rw [atPole,List.map_append,List.mem_append] at e
    simp only [U,V,X,ks,List.mem_append,List.mem_filter,hk,true_and,decide_eq_true_eq]
    exact e
  · intro j hj
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hj
    exact of_decide_eq_true (List.mem_filter.mp hk).2

end RStep
end ConvexOrthogonal.SPQR
