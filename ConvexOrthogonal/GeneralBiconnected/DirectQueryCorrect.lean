import ConvexOrthogonal.GeneralBiconnected.OracleSize

/-! §5, le:frozen-word-length and co:query-network. Each integral
solution specifies rotations at the actual incidences. Cancellation
keeps both the memory and the collector flows unchanged. -/
namespace ConvexOrthogonal
namespace Frozen
variable {D : Type} {u v : PoleSpec D}

def Least (t : PathType) (s : Summary) (w : Word) : Prop :=
  Admissible t w ∧ summary w = s ∧
  ∀ x, Admissible t x → summary x = s → w.length ≤ x.length

private theorem least_bound {t s w} (h : Shortest t s w) :
    Least t s w ∧ ∀ x, Least t s x → x.length ≤ if t = .I then 9 else 6 := by
  refine ⟨⟨h.1,h.2.1,h.2.2.2⟩,fun x e => ?_⟩
  have b := (e.2.2 w h.1 h.2.1).trans h.2.2.1
  cases t <;> exact b

/-- le:frozen-word-length. The bound applies to every minimizer,
including words outside the search used by the implementation. -/
theorem le_frozen_word_length (q : State u v) (hq : q.ThreeCapState) :
    ∃ a b, pick q.kind.left q.L = some a ∧ pick q.kind.right q.R = some b ∧
    (Least q.kind.left q.L a ∧ ∀ w, Least q.kind.left q.L w →
      w.length ≤ if q.kind.left = .I then 9 else 6) ∧
    (Least q.kind.right q.R b ∧ ∀ w, Least q.kind.right q.R w →
      w.length ≤ if q.kind.right = .I then 9 else 6) := by
  obtain ⟨a,b,ha,hb,sa,sb⟩ := frozen_words q hq
  exact ⟨a,b,ha,hb,least_bound sa,least_bound sb⟩

end Frozen

namespace Common.Choice.Index
open Flow Prescriptions
variable {D V C F : Type} {G : Choice D} [DecidableEq V] [DecidableEq C] [DecidableEq F]
  [Fintype C] (I : G.Index V C F)

/-- Subtract exactly the smaller flow on each pair of opposing arcs. -/
def removePair (a : Angular) : Angular :=
  ⟨a.forward - min a.forward a.reverse, a.reverse - min a.forward a.reverse⟩

def cancel (g : Arc C → ℤ) : Arc C → ℤ :=
  assign (fun c => removePair ⟨g (.inl c),g (.inr (.inl c))⟩)
    (fun c => g (.inr (.inr (.inl c)))) (fun c => g (.inr (.inr (.inr c))))

omit [DecidableEq C] [Fintype C] in
theorem cancel_assign (a : C → Angular) (p z : C → ℤ) :
    cancel (assign a p z) = assign (removePair ∘ a) p z := rfl

theorem cancel_feasible {a : C → Angular} {p z : C → ℤ}
    (h : I.net.Feasible I.cap I.supply (assign a p z)) :
    I.net.Feasible I.cap I.supply (cancel (assign a p z)) := by
  rw [cancel_assign,I.network_iff]
  obtain ⟨allowed,bal,loc⟩ := (I.network_iff _ _ _).mp h
  have eq : Angular.net ∘ (removePair ∘ a) = Angular.net ∘ a := by
    funext c
    simp [Angular.net,removePair]
  have rot : I.rotation (removePair ∘ a) = I.rotation a := by
    funext c
    exact congrArg (fun x => base G.p (I.slot c) + x) (congrFun eq c)
  rw [rot]
  refine ⟨⟨fun c => ?_,fun c m => ?_⟩,?_,loc⟩
  · obtain ⟨⟨x,y,b⟩,e⟩ := allowed.1 c
    refine ⟨?_,fun ne => ?_⟩
    · simp only [Bit] at x y
      simp only [Angular.Valid,Bit,Function.comp_apply,removePair]
      refine ⟨⟨by omega,by omega⟩,⟨by omega,by omega⟩,fun n => ?_⟩
      have := b n
      omega
    · rw [Function.comp_apply,e ne]
      rfl
  · rw [Function.comp_apply,allowed.2 c m]
    rfl
  · intro v
    rw [eq]
    exact bal v

/-- A network solution and its induced corner assignment. The initial
consistency test concerns prescribed corners of masked paths. -/
def RealizesTurns (g : Arc C → ℤ) (r : D → Option Letter) : Prop :=
  G.Clean ∧ I.net.Feasible I.cap I.supply g ∧
  ∃ f p z, g = assign (angle f ∘ I.slot) p z ∧
    (∀ d ∈ G.vertices.flatten, (G.p d).corner = none → f d = ⟨0,0⟩) ∧
    ∀ d ∈ G.vertices.flatten, G.decode f d = r d

variable {I} {g : Arc C → ℤ} {r : D → Option Letter}

theorem projected_turns (clean : G.Clean)
    (h : I.net.Feasible I.cap I.supply g) : ∃ r, I.RealizesTurns g r := by
  let a := fun c => Angular.mk (g (.inl c)) (g (.inr (.inl c)))
  let p := fun c => g (.inr (.inr (.inl c)))
  let z := fun c => g (.inr (.inr (.inr c)))
  have eq : g = assign a p z := by
    funext e
    rcases e with c | c | c | c <;> rfl
  obtain ⟨f,off,ea⟩ := I.project a (I.fixed_zero
    ((I.network_iff a p z).mp (eq ▸ h)).1)
  exact ⟨G.decode f,clean,h,f,p,z,by rw [eq,ea],off,fun _ _ => rfl⟩

theorem RealizesTurns.valid (h : I.RealizesTurns g r) (hg : G.Indexed) : G.Valid r := by
  obtain ⟨clean,net,f,p,z,rfl,off,same⟩ := h
  have hf := (I.feasible_iff hg f).mpr ⟨clean,off,p,z,net⟩
  have ok := (Choice.sound hg hf).1
  constructor
  · intro l hl
    have eq (d) (hd : d ∈ l) := same d (List.mem_flatten.mpr ⟨l,hl,hd⟩)
    refine ⟨?_,fun d hd => eq d hd ▸ (ok.1 l hl).2 d hd⟩
    unfold SectorSum
    rw [List.map_congr_left (f:=sectorSize ∘ r) (g:=sectorSize ∘ G.decode f)
      (fun d hd => congrArg sectorSize (eq d hd).symm)]
    exact (ok.1 l hl).1
  · intro a ha
    have e : a.2.map (read r) = a.2.map (read (G.decode f)) := by
      apply List.map_congr_left
      rintro (d|x) m
      · obtain ⟨_,l,hl,hd⟩ := hg.corners a ha d m
        exact (same _ (List.mem_flatten.mpr ⟨l,hl,hd⟩)).symm
      · rfl
    rw [e]
    exact ok.2 a ha

theorem valid_iff_turns (I : G.Index V C F) (hg : G.Indexed) :
    G.Valid r ↔ ∃ g, I.RealizesTurns g r := by
  refine ⟨fun h => ?_,fun ⟨_,e⟩ => e.valid hg⟩
  obtain ⟨clean,off,p,z,flow⟩ := (I.feasible_iff hg _).mp (Choice.complete hg h).1
  refine ⟨_,clean,flow,G.encode r,p,z,rfl,off,?_⟩
  intro d hd
  obtain ⟨l,hl,hld⟩ := List.mem_flatten.mp hd
  have ok := (h.1 l hl).2 d hld
  unfold Choice.decode Choice.encode
  cases e : G.p d with
  | free => match r d with | none | some .T | some .F => rfl
  | prescribed x | omitted x => rw [e] at ok; exact Eq.symm ok

private theorem removePair_send {a : Angular} {n : ℕ} (h : a.Valid n) :
    removePair a = Angular.encode a.decode := by
  obtain ⟨x,y⟩ := a
  simp only [Angular.Valid,Bit] at h
  have hx : x = 0 ∨ x = 1 := by omega
  have hy : y = 0 ∨ y = 1 := by omega
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rfl

theorem RealizesTurns.cancelled (h : I.RealizesTurns g r) (hg : G.Indexed) :
    I.net.Feasible I.cap I.supply (cancel g) ∧
    I.net.value (lift (cancel g)) = ((G.bends r : ℝ) - G.offset) := by
  have work := Choice.complete hg (h.valid hg)
  obtain ⟨clean,net,f,p,z,rfl,off,same⟩ := h
  have hf := (I.feasible_iff hg f).mpr ⟨clean,off,p,z,net⟩
  refine ⟨I.cancel_feasible net,?_⟩
  have eq : removePair ∘ (angle f ∘ I.slot) = angle (G.encode r) ∘ I.slot := by
    funext c
    simp only [Function.comp_apply]
    have m := (I.face_lists _).mpr ⟨I.face c,rfl⟩
    have mem : I.slot c ∈ (I.boundary (I.face c)).map I.slot :=
      List.mem_map_of_mem ((I.on_face _ _).mpr rfl)
    cases e : I.slot c with
    | inr x => rfl
    | inl d =>
      rw [e] at mem
      obtain ⟨_,l,hl,hd⟩ := hg.corners _ m d mem
      obtain ⟨hv,zero⟩ := (hf.1 _ hl).1 d hd
      change removePair (f d) = (G.p d).send (r d)
      rw [← same _ (List.mem_flatten.mpr ⟨l,hl,hd⟩)]
      unfold Choice.decode
      cases he : G.p d with
      | free => exact removePair_send hv
      | prescribed x | omitted x => rw [zero (by simp [he])]; rfl
  rw [cancel_assign,eq,I.value,work.2]

end Common.Choice.Index

namespace Oracle.Layout
open Common Common.Choice.Index Flow
variable {D K E V C F : Type} {u v : PoleSpec (Dart E)} {A : Layout D K E}
  {q : State u v} {s : Requests A.child} {n : K → ℕ}
  [DecidableEq V] [DecidableEq C] [DecidableEq F] [Fintype C]

/-- co:query-network. The objective here excludes the fixed lens and
frozen-child fees. Each paid degree-two vertex contributes one bend
exactly when its two sectors are nonflat. -/
theorem co_query_network (h : A.Indexed q) (I : (A.network q s n).Index V C F) :
    (∀ r, A.Checks q r (fixed A.child s) ↔ ∃ g, I.RealizesTurns g r) ∧
    (∀ g, (A.network q s n).Clean → I.net.Feasible I.cap I.supply g →
      ∃ r, I.RealizesTurns g r) ∧
    (∀ g r, I.RealizesTurns g r → I.net.Feasible I.cap I.supply (cancel g) ∧
      I.net.value (lift (cancel g)) = (charge A.paid r : ℝ)) := by
  refine ⟨fun _ => (network_valid (n:=n)).symm.trans (I.valid_iff_turns (h.network s n)),
    fun _ clean flow => projected_turns clean flow,fun g r ok => ?_⟩
  obtain ⟨feas,cost⟩ := ok.cancelled (h.network s n)
  refine ⟨feas,?_⟩
  rw [cost,A.bends_eq q,Int.cast_natCast,Nat.cast_add]
  exact add_sub_cancel_left _ _

end Oracle.Layout
end ConvexOrthogonal
