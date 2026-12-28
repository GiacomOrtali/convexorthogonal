import ConvexOrthogonal.GeneralBiconnected.RigidPrices
import ConvexOrthogonal.GeneralBiconnected.RigidRows

/-! §5.3. The artificial vertex lists are the slot pairs in the
unfrozen chains and the two pairs and possible triples of the lenses.
Checking occurrence of these lists suffices for all their vertex and
face incidences. -/
namespace ConvexOrthogonal.Oracle
variable {J D K E : Type} {A : Layout D K E} {B : Bundle J D K E} {W : Wiring B A}
  {u v : PoleSpec (Dart E)} {q : State u v}

def Component.auxiliary : Component D K E → List (List D)
  | .frozen _ => []
  | .chain x => x.cells.pairs.map (fun p => [p.1,p.2])
  | .lens x => x.cells.artificial

def Bundle.Auxiliary (B : Bundle J D K E) (A : Layout D K E) :=
  B.keys.flatMap (fun j => (B.model j).auxiliary) ⊆ A.vertices

theorem Bundle.Auxiliary.contains (a : B.Auxiliary A) {j : J} (mem : j ∈ B.keys) :
    (B.model j).auxiliary ⊆ A.vertices :=
  fun _ m => a (List.mem_flatMap.mpr ⟨_,mem,m⟩)

theorem Bundle.Auxiliary.chain (a : B.Auxiliary A) {j : J} (mem : j ∈ B.keys)
    {x : ChainData D E} (e : B.model j = .chain x) : x.cells.Located A := by
  have sub := a.contains mem
  rw [e] at sub
  exact fun p m => sub (List.mem_map.mpr ⟨p,m,rfl⟩)

theorem Bundle.Auxiliary.lens (a : B.Auxiliary A) (f : W.CoversFaces) {j : J}
    (mem : j ∈ B.keys) {x : LensData D E} (e : B.model j = .lens x) : x.cells.Located A := by
  have sub := a.contains mem
  rw [e,Component.auxiliary,LensCells.artificial] at sub
  refine ⟨f.mem_iff.mpr (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨j,mem,by rw [e]; exact List.mem_cons_self⟩)),
    ⟨_,sub List.mem_cons_self,.refl _⟩,⟨_,sub (List.mem_cons_of_mem _ List.mem_cons_self),
    .refl _⟩,?_,?_⟩
  · intro p eq
    refine ⟨_,sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ ?_))),.refl _⟩
    rw [eq]
    exact List.mem_cons_self
  intro p eq
  refine ⟨_,sub (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ ?_))),.refl _⟩
  rw [eq]
  exact List.mem_cons_self

theorem Component.ready_prices {m : Component D K E} (ok : m.Ready A q) (ns : List Nat) :
    m.Ready { A with lensFees := ns } q := by
  cases m with
  | frozen _ => exact ok
  | chain _ => exact ⟨ok.1,ok.2.1,ok.2.2⟩
  | lens _ => exact ⟨⟨ok.1.face,ok.1.atA,ok.1.atB,ok.1.atW,ok.1.atZ⟩,ok.2⟩

theorem Component.member_prices {m : Component D K E} {i : Item E} (ns : List Nat)
    (ok : m.belongs { A with lensFees := ns } i) : m.belongs A i := by
  cases m <;> exact ok

end ConvexOrthogonal.Oracle

