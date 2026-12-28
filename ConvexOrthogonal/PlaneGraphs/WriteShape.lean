import ConvexOrthogonal.PlaneGraphs.Invocation

/-! §§3.4 and 6. Materialize a finite, labelled output. Mark the outer
dart list just once. Per edge charge four fixed record accesses
(edge identifier, mark, two endpoint angles), the virtual angles, and
the writes of the two sectors, the row header and the surviving bends. -/
namespace ConvexOrthogonal.Plane
namespace Report
variable {E : Type}

structure Row (E : Type) where
  edge : E
  first : Option Letter
  last : Option Letter
  bends : Word

def rows (es : List E) (s : Shape E) : List (Row E) :=
  es.map fun e => ⟨e,s.sector (e,false),s.sector (e,true),s.bends e⟩

structure Output (E : Type) where
  tape : List (Row E)
  price : ℕ

def describe (G : Plane E) (s : Shape E) : Output E := ⟨rows G.edges s, G.cost s⟩

def emit (a : SubDart E → Angular) (out : Dart E → Bool) : List E → ℕ × Output E
  | [] => (0,⟨[],0⟩)
  | e :: es =>
    let p := emit a out es
    let k := if out (e,true) then 5 else 1
    let r := Angular.decode ∘ a
    let w := (List.range k).filterMap fun i => r (.inr (e,i,false))
    let l : Row E := ⟨e,r (.inl (e,false)),r (.inl (e,true)),w⟩
    (p.1 + (7 + k + w.length),⟨l :: p.2.tape,w.length + p.2.price⟩)

theorem emit_bound (a : SubDart E → Angular) (out : Dart E → Bool) (es : List E) :
    (emit a out es).1 ≤ 17 * es.length := by
  induction es with
  | nil => simp [emit]
  | cons e es ih =>
    let k := if out (e,true) then 5 else 1
    have le : k ≤ 5 := by unfold k; split <;> decide
    have len : ((List.range k).filterMap fun i =>
        Angular.decode (a (.inr (e,i,false)))).length ≤ k :=
      le_trans (List.length_filterMap_le _ _) (List.length_range.le)
    simp only [emit,Function.comp_apply,List.length_cons,Nat.mul_succ]
    unfold k at len le
    omega

variable [DecidableEq E]

def mark : List (Dart E) → ℕ × (Dart E → Bool)
  | [] => (0,fun _ => false)
  | d :: ds =>
    let p := mark ds
    (p.1 + 2, Function.update p.2 d true)

theorem mark_count (ds : List (Dart E)) : (mark ds).1 = 2*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih => simp only [mark,ih,List.length_cons,Nat.mul_succ]

theorem marked (ds : List (Dart E)) (d : Dart E) :
    (mark ds).2 d = true ↔ d ∈ ds := by
  induction ds with
  | nil => simp [mark]
  | cons e ds ih =>
    by_cases h : d = e
    · subst e; simp [mark]
    · simp [mark,ih,h]

theorem emit_eq (G : Plane E) (a : SubDart E → Angular) (es : List E) :
    (emit a (mark G.outer).2 es).2 =
      ⟨rows es (G.decode a),(es.map fun e => ((G.decode a).bends e).length).sum⟩ := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [emit,ih,marked,List.map_cons,List.sum_cons,rows]
    rfl

def write (G : Plane E) (a : SubDart E → Angular) : ℕ × Output E :=
  let m := mark G.outer
  let p := emit a m.2 G.edges
  (m.1 + p.1,p.2)

theorem written (G : Plane E) (a : SubDart E → Angular) :
    (write G a).2 = describe G (G.decode a) := emit_eq G a G.edges

theorem write_bound {G : Plane E} (part : G.Partitions) (a : SubDart E → Angular) :
    (write G a).1 ≤ 21 * G.edges.length := by
  have wh := part.walks.length_eq
  rw [darts_length,List.flatten_cons,List.length_append] at wh
  have := emit_bound a (mark G.outer).2 G.edges
  simp only [write,mark_count]
  omega

end Report
end ConvexOrthogonal.Plane
