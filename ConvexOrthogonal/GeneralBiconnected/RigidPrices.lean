import ConvexOrthogonal.GeneralBiconnected.RigidUnpriced

/-! §5.3. Check one unpriced list of requests against the inventory
of components. A successful load of the list gives exactly the sum
of the lens charges, with multiplicity, and the separate certificate
of availability for each individual lens. -/
namespace ConvexOrthogonal.SPQR.Mixed
open Oracle
variable {N E V J : Type} {D : Data N E V} {d : Direction D.tree} {L : Ports D}
  {u v : PoleSpec (Dart E)} {q : State u v} {T : Template J E}

def LensRef.query (L : Ports D) (r : LensRef D d) : LensQuery E :=
  ⟨r.base,(L r.wire).1,(L r.wire).2⟩

private theorem load {rs : List (LensRef D d)} {ns : List Nat}
    (h : rs.mapM (fun r => r.ideal L) (m:=Option) = some ns) :
    ((rs.map (LensRef.query L)).map LensQuery.witness = ns) ∧
      ∀ x ∈ rs.map (LensRef.query L), x.price ≠ none := by
  induction rs generalizing ns with
  | nil =>
    have : some ([] : List Nat) = some ns := h
    exact ⟨Option.some.inj this,by simp⟩
  | cons r rs ih =>
    rw [List.mapM_cons] at h
    cases e : r.ideal L with
    | none => rw [e] at h; contradiction
    | some n =>
      cases f : rs.mapM (fun r => r.ideal L) (m:=Option) with
      | none => rw [e,f] at h; contradiction
      | some zs =>
        rw [e,f] at h
        change some (n :: zs) = some ns at h
        obtain ⟨eq,ok⟩ := ih f
        have first : (r.query L).price = some n := e
        refine ⟨?_,?_⟩
        · rw [List.map_cons,List.map_cons,eq,LensQuery.witness,first]
          exact Option.some.inj h
        intro x hx
        rcases List.mem_cons.mp hx with rfl | m
        · rw [first]; simp
        exact ok x m

namespace Template.Prepared
variable {h : T.Prepared L d q}

structure Quotes (h : T.Prepared L d q) : Prop where
  requests : (T.bundle.keys.flatMap (fun j => (T.bundle.model j).requests)).Perm
    (h.lenses.map (LensRef.query L))
  completed : ∀ j, (T.bundle.model j).Completed

theorem Quotes.available (p : h.Quotes) {ns : List Nat}
    (ok : h.lenses.mapM (fun r => r.ideal L) (m:=Option) = some ns) :
    (T.bundle.keys.flatMap (fun j => (T.bundle.model j).fees)).Perm ns ∧
    ∀ j ∈ T.bundle.keys, ∀ x, T.bundle.model j = .lens x →
      Lens.Embedding.offset x.graph x.u x.v = some x.fee := by
  obtain ⟨eq,all⟩ := load ok
  constructor
  · have m := p.requests.map LensQuery.witness
    rw [eq,List.map_flatMap] at m
    have e : (fun j => (T.bundle.model j).fees) =
        fun j => (T.bundle.model j).requests.map LensQuery.witness :=
      funext fun j => (p.completed j).fees_eq
    rw [e]
    exact m
  intro j hj x he
  have known := all x.query (p.requests.mem_iff.mp
    (List.mem_flatMap.mpr ⟨_,hj,by rw [he]; exact List.mem_cons_self⟩))
  rw [p.completed j x he]
  exact LensQuery.available known

end Template.Prepared
end ConvexOrthogonal.SPQR.Mixed

