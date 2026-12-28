import ConvexOrthogonal.PlaneGraphs.RecoveryCorrect

/-! §§3.4 and 6. The readout cost is constant on the set of correct
solver answers. This permits an expected-time bound even for a
randomized solver that returns different optimal flows. -/
namespace ConvexOrthogonal.Plane.Report
variable {E : Type} [DecidableEq E] {G : Plane E}

def fixed (G : Plane E) (es : List E) := (es.map fun e => 7 + G.slots e).sum

theorem emit_cost (G : Plane E) (a : SubDart E → Angular) (es : List E) :
    (emit a (mark G.outer).2 es).1 =
      fixed G es + (emit a (mark G.outer).2 es).2.price := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have eq : (if (mark G.outer).2 (e,true) then 5 else 1) = G.slots e := by
      simp only [marked,slots]
    change (emit a (mark G.outer).2 (e :: es)).1 =
      (7 + G.slots e + fixed G es) + _
    simp only [emit,eq]
    omega

def bill (G : Plane E) (o : Option (Output E)) :=
  8*G.subdivision.nodes + match o with
    | none => 0
    | some t => 4*G.subdivision.corners + 2*G.outer.length + fixed G G.edges + t.price

theorem finish_cost (I : G.subdivision.Indices) (p : ℕ × Bool)
    (a : G.subdivision.CornerIx → Angular) (hp : p.1 = 8*G.subdivision.nodes) :
    (finish I p a).1 = bill G (finish I p a).2 := by
  unfold finish
  split
  · simp only [bill,write,Layout.Index.load_count,List.length_finRange,mark_count,
      emit_cost,Layout.corners,hp]
    omega
  · simp [bill,hp]

theorem read_cost (I : G.subdivision.Indices) (w : G.ArcIx ⊕ G.TreeIx → ℤ) :
    (read I w).1 = bill G (read I w).2 :=
  finish_cost I _ _ (by rw [test_cost,nodes_length])

theorem inner_cost (I : G.subdivision.Indices) (w : I.InnerArc ⊕ InnerTreeIx I → ℤ) :
    (readInner I w).1 = bill G (readInner I w).2 :=
  finish_cost I _ _ (by rw [test_cost,nodes_length])

theorem Correct.same_bill {outer : Bool} {v u : ℝ} {a b : Option (Output E)}
    (x : Correct G outer v a) (y : Correct G outer u b) :
    bill G a = bill G b := by
  rcases x with ⟨rfl,no⟩ | ⟨f,_,yes,rfl,_,hf⟩ <;>
    rcases y with ⟨rfl,no'⟩ | ⟨g,_,yes',rfl,_,hg⟩
  · rfl
  · exact (no ⟨_,yes'⟩).elim
  · exact (no' ⟨_,yes⟩).elim
  · have c := le_antisymm (hf _ yes') (hg _ yes)
    simp only [bill,describe,c]

end ConvexOrthogonal.Plane.Report
