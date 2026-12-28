import ConvexOrthogonal.SeriesParallel.Summaries
import ConvexOrthogonal.SeriesParallel.States
import ConvexOrthogonal.GeneralBiconnected.Compatibility
import ConvexOrthogonal.PlaneGraphs.Trace

/-! §§4.2, 4.3, 4.4. Boundary tests at a join once the pole sectors and
child order have been selected. A sector is represented by its optional turn.
This module checks the words, not the topological gluing of the embeddings. -/
namespace ConvexOrthogonal.Join
open Letter
abbrev Turn := Option Letter
def path (a : Word) (x : Turn) (b : Word) := a ++ x.toList ++ b
def face (a : Word) (x : Turn) (b : Word) (y : Turn) := path a x b ++ y.toList

def readPath (t : PathType) (a : Summary) (x : Turn) (b : Summary) :=
  Counts.evaluate t [a, summary x.toList, b]
def readFace (t : PathType) (a : Summary) (x : Turn) (b : Summary) (y : Turn) :=
  Counts.merge (readPath t a x b) (Counts.read y.toList)

theorem turn_ok (t : PathType) (x : Turn) : Admissible t x.toList := by
  cases x <;> simp [Admissible,NoPair,caps,pairs,joinCount]

variable {t : PathType} {a b a' b' : Word}
theorem path_exact (x : Turn) (ha : Admissible t a) (hb : Admissible t b) :
    readPath t (summary a) x (summary b) = Counts.read (path a x b) := by
  have hall : ∀ w ∈ [a,x.toList,b], Admissible t w := by
    simp [ha,hb,turn_ok]
  simpa [path,readPath] using Counts.le_21a t _ hall

theorem face_exact (x y : Turn) (ha : Admissible t a) (hb : Admissible t b) :
    readFace t (summary a) x (summary b) y = Counts.read (face a x b y) := by
  rw [readFace, path_exact x ha hb, Counts.merge_read]
  rfl

def acceptPath (t : PathType) (c : Counts) : Bool :=
  match t with | .I => c.ff == 0 | .O => c.tt == 0 && c.ff ≤ 4

def acceptFace (t : PathType) (c : Counts) : Bool :=
  match t with
  | .I => c.info.r == 4 && c.cyclicFF == 0
  | .O => c.info.r == -4 && c.cyclicTT == 0

def Closed (t : PathType) (w : Word) :=
  rot w = t.signed 4 ∧ CyclicNoPair t.critical w

theorem accept_path_iff (x : Turn) (ha : Admissible t a) (hb : Admissible t b) :
    acceptPath t (readPath t (summary a) x (summary b)) = true ↔ Admissible t (path a x b) := by
  rw [path_exact x ha hb]
  cases t <;> simp [acceptPath, Counts.read, Admissible, PathType.critical, NoPair, caps]
  intro _
  exact ⟨of_decide_eq_true, decide_eq_true⟩

theorem accept_face_iff (x y : Turn) (ha : Admissible t a) (hb : Admissible t b) :
    acceptFace t (readFace t (summary a) x (summary b) y) = true ↔ Closed t (face a x b y) := by
  rw [face_exact x y ha hb]
  cases t <;> simp [acceptFace, Closed, PathType.signed, Counts.read, Counts.cyclicFF,
    Counts.cyclicTT, summary, CyclicNoPair, PathType.critical, cyclicPairs, caps]

/-- Word-level replacement, used simultaneously at both ends of a join. -/
def Improves (t : PathType) (v w : Word) := Admissible t v ∧ Admissible t w ∧
  Dominates t (summary v) (summary w)

theorem series_path (x : Turn) (ha : Improves t a' a) (hb : Improves t b' b)
    (h : Admissible t (path a x b)) : Improves t (path a' x b') (path a x b) ∧
    (t = .O → caps (path a' x b') ≤ caps (path a x b)) := by
  have hh : Admissible t ([] ++ a ++ (x.toList ++ b)) := by simpa [path] using h
  obtain ⟨mid,hma⟩ :=
    (Compatibility.compat_substitution_linear [] (x.toList ++ b) ha.2.1 ha.1 ha.2.2 hh.1).2.2.2 hh
  have hm : Admissible t (a' ++ x.toList ++ b ++ []) := by simpa using mid
  obtain ⟨last,hmb⟩ :=
    (Compatibility.compat_substitution_linear (a' ++ x.toList) [] hb.2.1 hb.1 hb.2.2 hm.1).2.2.2 hm
  have hv : Admissible t (path a' x b') := by simpa [path] using last
  have hd : Dominates t (summary (path a' x b')) (summary (path a x b)) := by
    simp only [List.append_assoc, List.nil_append, List.append_nil, path] at hma hmb ⊢
    exact hmb.trans hma
  refine ⟨⟨hv,h,hd⟩,?_⟩
  rintro rfl
  exact Compatibility.caps_mono hv.1 h.1 hd

/-- The same cyclic argument covers W12 and W23 and both faces at closure. -/
theorem parallel_face (x y : Turn) (ha : Improves t a' a) (hb : Improves t b' b)
    (h : Closed t (face a x b y)) : Closed t (face a' x b' y) := by
  have hx : CyclicNoPair t.critical ([] ++ a ++ (x.toList ++ b ++ y.toList)) := by
    simpa [face,path] using h.2
  obtain ⟨hn,hr,_⟩ := Compatibility.compat_substitution_cyclic [] _ ha.2.1 ha.1 ha.2.2 hx
  have hm : CyclicNoPair t.critical (a' ++ x.toList ++ b ++ y.toList) := by simpa using hn
  obtain ⟨hn',hr',_⟩ := Compatibility.compat_substitution_cyclic _ _ hb.2.1 hb.1 hb.2.2 hm
  refine ⟨hr'.trans ?_, hn'⟩
  apply Eq.trans _ h.1
  simpa [face,path] using hr

structure Sides where
  L : Word
  R : Word

def series (A B : Sides) (l r : Turn) : Sides := ⟨path B.L l A.L, path A.R r B.R⟩
def parallel (A B : Sides) : Sides := ⟨A.L,B.R⟩
def between (A B : Sides) (u v : Turn) := face A.R v B.L u
def p2 (A B : Sides) (u v : Turn) := Closed .I (between A B u v)
def p3 (X Y Z : Sides) := p2 X Y (some T) (some T) ∧ p2 Y Z (some T) (some T)
def closure (A B : Sides) (ui vi uo vo : Turn) :=
  p2 A B ui vi ∧ Closed .O (between B A uo vo)

theorem closure_improves {A B A' B' : Sides} {ui vi uo vo : Turn}
    (la : Improves .O A'.L A.L) (ra : Improves .I A'.R A.R)
    (lb : Improves .I B'.L B.L) (rb : Improves .O B'.R B.R)
    (h : closure A B ui vi uo vo) : closure A' B' ui vi uo vo :=
  ⟨parallel_face vi ui ra lb h.1, parallel_face vo uo rb la h.2⟩

/-- A P3 parent already uses three darts at both poles.
The balance and the lower bounds for type I exclude II. -/
theorem p3_mixed {D : Type} {u v : PoleSpec D} (s : State u v)
    (hu : 3 ≤ u.inside.length) (hv : 3 ≤ v.inside.length) : s.kind ≠ .II := by
  intro he
  have := s.portU.alpha_upper
  have := s.portV.alpha_upper
  have := s.balance
  have := s.rotation_bounds_II he
  omega
theorem series_improves {A B A' B' : Sides} (k : PairType) (l r : Turn)
    (la : Improves k.left A'.L A.L) (ra : Improves k.right A'.R A.R)
    (lb : Improves k.left B'.L B.L) (rb : Improves k.right B'.R B.R)
    (hl : Admissible k.left (series A B l r).L)
    (hr : Admissible k.right (series A B l r).R) :
    Improves k.left (series A' B' l r).L (series A B l r).L ∧
    Improves k.right (series A' B' l r).R (series A B l r).R :=
  ⟨(series_path l lb la hl).1, (series_path r ra rb hr).1⟩

theorem p2_improves {A B A' B' : Sides} {u v : Turn}
    (ra : Improves .I A'.R A.R) (lb : Improves .I B'.L B.L)
    (h : p2 A B u v) : p2 A' B' u v := parallel_face v u ra lb h

theorem p3_improves {X Y Z X' Y' Z' : Sides}
    (rx : Improves .I X'.R X.R) (ly : Improves .I Y'.L Y.L)
    (ry : Improves .I Y'.R Y.R) (lz : Improves .I Z'.L Z.L)
    (h : p3 X Y Z) : p3 X' Y' Z' :=
  ⟨p2_improves rx ly h.1, p2_improves ry lz h.2⟩

end ConvexOrthogonal.Join
