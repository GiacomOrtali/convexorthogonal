import ConvexOrthogonal.Preliminaries.Embedding

/-! §2. Dart partitions, rotations of facial walks, bridges, Euler's count.
In the rotation identity the angles are integers, independent of Shape.sector,
so the argument includes size-four sectors and both visits to every bridge. -/
namespace ConvexOrthogonal
variable {E : Type}

def Dart.twin (d : Dart E) : Dart E := (d.1,!d.2)

def CyclicNext {D : Type} (l : List D) (x y : D) : Prop :=
  ∃ a b, l = a ++ x :: b ∧ (b ++ a ++ [x]).head? = some y

def Block {D : Type} (w l : List D) : Prop :=
  ∃ a b c, l = a ++ b ∧ b ++ a = w ++ c

namespace Plane
def darts (es : List E) : List (Dart E) := es.flatMap (fun e => [(e,false),(e,true)])

/-- Each edge contributes two distinct incidences to both partitions. -/
structure Partitions (G : Plane E) : Prop where
  unique : G.edges.Nodup
  vertices : G.vertices.flatten.Perm (darts G.edges)
  walks : (G.outer :: G.inner).flatten.Perm (darts G.edges)

/-- Successor rule with the face on the right. -/
def FollowsRotation (G : Plane E) : Prop :=
  ∀ l ∈ G.outer :: G.inner, ∀ x y, CyclicNext l x y →
    ∃ v ∈ G.vertices, CyclicNext v (Dart.twin x) y

variable {G : Plane E}

theorem mem_darts (d : Dart E) (es : List E) : d ∈ darts es ↔ d.1 ∈ es := by
  rcases d with ⟨e,b⟩
  cases b <;> simp [darts]

theorem Partitions.incidences (h : G.Partitions) (deg : ∀ l ∈ G.vertices, 2 ≤ l.length)
    (orient : ∀ e ∈ G.edges, (e,false) ∉ G.outer) : G.Incidences := by
  have all (q) (hq : q ∈ G.faces) (d) (hd : d ∈ q.2) : d ∈ darts G.edges := by
    apply h.walks.mem_iff.mp
    refine List.mem_flatten.mpr ⟨q.2,?_,hd⟩
    simp [faces] at hq
    rcases hq with rfl | ⟨l,hl,rfl⟩ <;> simp_all
  have inner (d : Dart E) (hd : d.1 ∈ G.edges) (ho : d ∉ G.outer) :
      ∃ l ∈ G.inner, d ∈ l := by
    have := h.walks.mem_iff.mpr ((mem_darts d _).mpr hd)
    simpa [List.mem_flatten, ho] using this
  exact ⟨deg, fun q hq d hd => List.mem_flatten.mp (h.vertices.mem_iff.mpr (all q hq d hd)),
    fun q hq d hd => (mem_darts _ _).mp (all q hq d hd),
    fun e he => inner (e,false) he (orient e he), fun e he => inner (e,true) he⟩

private theorem perm_sum {u v : List Int} (p : u.Perm v) : u.sum = v.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp; omega
  | trans _ _ h k => exact h.trans k

def walkRot (s : Shape E) (angle : Dart E → Int) (l : List (Dart E)) :=
  (l.map (fun d => 2 - angle d + rot (s.turns d))).sum

theorem walkRot_eq (s : Shape E) (l : List (Dart E)) :
    walkRot s (sectorSize ∘ s.sector) l = rot (s.boundary l) := by
  induction l with
  | nil => rfl
  | cons d l ih =>
    change 2 - sectorSize (s.sector d) + rot (s.turns d) + walkRot s _ l =
      rot (s.chunk d ++ s.boundary l)
    rw [ih, Shape.chunk, rot_append, rot_append]
    cases s.sector d <;> simp [sectorSize, entryRot] <;> omega

private theorem sum_blocks (ls : List (List (Dart E))) (f : Dart E → Int) (k : Int)
    (h : ∀ l ∈ ls, (l.map f).sum = k) : (ls.flatten.map f).sum = k * ls.length := by
  induction ls with
  | nil => simp
  | cons l ls ih =>
    rw [List.flatten_cons, List.map_append, List.sum_append, h l (by simp),
        ih (fun x hx => h x (by simp [hx]))]
    simp [Int.mul_add, Int.add_comm]

private theorem paired (es : List E) (s : Shape E) (angle : Dart E → Int) :
    walkRot s angle (darts es) + ((darts es).map angle).sum = 4 * (es.length : Int) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change 2 - angle (e,false) + rot (s.bends e) +
      (2 - angle (e,true) + rot (bar (s.bends e)) + walkRot s angle (darts es)) +
      (angle (e,false) + (angle (e,true) + ((darts es).map angle).sum)) = _
    rw [rot_bar, List.length_cons]
    omega

theorem total_rotation (h : G.Partitions) (s : Shape E) (angle : Dart E → Int)
    (hv : ∀ l ∈ G.vertices, (l.map angle).sum = 4) :
    walkRot s angle (G.outer :: G.inner).flatten =
      4 * (G.edges.length : Int) - 4 * (G.vertices.length : Int) := by
  have hw : walkRot s angle (G.outer :: G.inner).flatten = walkRot s angle (darts G.edges) :=
    perm_sum (h.walks.map _)
  have he := paired G.edges s angle
  rw [← perm_sum (h.vertices.map angle), sum_blocks _ _ _ hv] at he
  omega

/-- Euler in the form V + number of bounded faces = E + 1. -/
theorem outer_rotation (h : G.Partitions) (s : Shape E) (angle : Dart E → Int)
    (hv : ∀ l ∈ G.vertices, (l.map angle).sum = 4)
    (hf : ∀ l ∈ G.inner, walkRot s angle l = 4)
    (euler : G.vertices.length + G.inner.length = G.edges.length + 1) :
    walkRot s angle G.outer = -4 := by
  have hh := total_rotation h s angle hv
  unfold walkRot at *
  rw [List.flatten_cons, List.map_append, List.sum_append, sum_blocks _ _ 4 hf] at hh
  omega

end Plane
end ConvexOrthogonal
