import ConvexOrthogonal.SeriesParallel.CompactTrace

/-!
§4.5 th:28. Output records for a representation. A vertex carries
its cyclic list of darts and, for each dart, the angle immediately
preceding it. A completed series junction is emitted once. A
parallel identification leaves both poles open. Real edges carry
their bend words in the storage orientation.
-/
namespace ConvexOrthogonal.Recover.Compact
open PortRecord
variable {E : Type} {u v w w' : PoleSpec (Dart E)} {P : Region E}
    {s : State u v} {n : Nat}

abbrev Rotation (E : Type) := List (Dart E) × List Nat

structure Tape (E : Type) where
  words : List (E × Word)
  rows : List (Rotation E)

namespace Tape

def empty : Tape E := ⟨[],[]⟩
def append (a b : Tape E) : Tape E := ⟨a.words ++ b.words,a.rows ++ b.rows⟩
def push (r : Rotation E) (a : Tape E) : Tape E := ⟨a.words,r :: a.rows⟩
def put (d : Dart E) (w : Word) (a : Tape E) : Tape E :=
  ⟨(d.1,if d.2 then w else bar w) :: a.words,a.rows⟩

def join (a : PortRecord w) (b : PortRecord w') : Rotation E :=
  (a.block ++ b.block,
    ((a.sectors.getLast?.getD 0) :: a.insideSectors) ++
      ((b.sectors.getLast?.getD 0) :: b.insideSectors))

theorem join_angles (a : PortRecord w) (b : PortRecord w') {l r : Option Letter}
    (h : a.Junction b l r) :
    (join a b).2 = (ticks l :: a.insideSectors) ++ (ticks r :: b.insideSectors) := by
  simp only [join,h.2.2.1,h.2.2.2,List.getLast?_append]
  rfl

@[simp] theorem assoc (a b c : Tape E) :
    append (append a b) c = append a (append b c) := by simp [append,List.append_assoc]
@[simp] theorem push_append (r : Rotation E) (a b : Tape E) :
    append (push r a) b = push r (append a b) := rfl
@[simp] theorem put_append (d : Dart E) (w : Word) (a b : Tape E) :
    append (put d w a) b = put d w (append a b) := rfl
@[simp] theorem empty_append (a : Tape E) : append empty a = a := rfl
@[simp] theorem append_empty (a : Tape E) : append a empty = a := by simp [append,empty]

end Tape

namespace Choice
open Tape

def start (_t : Choice E P s n) := s.portU
def stop (_t : Choice E P s n) := s.portV

/-- Executable output with a tail argument. No concatenation
of unbounded lists occurs in this procedure. -/
def emit {u v : PoleSpec (Dart E)} {P : Region E} {s : State u v} {n : Nat}
    (t : Choice E P s n) (tail : Tape E) : Tape E :=
  match t with
  | .edge d w _ _ _ _ _ => put d w tail
  | .series _ _ _ a b _ _ => push (join a.stop b.start) (emit a (emit b tail))
  | .parallel _ _ _ _ a b _ _ => emit a (emit b tail)
  | .triple _ _ _ _ _ a b c _ _ => emit a (emit b (emit c tail))

/-- The append-based specification is used only in proofs. -/
def records {u v : PoleSpec (Dart E)} {P : Region E} {s : State u v} {n : Nat}
    (t : Choice E P s n) : Tape E :=
  match t with
  | .edge d w _ _ _ _ _ => put d w empty
  | .series _ _ _ a b _ _ => push (join a.stop b.start) (append (records a) (records b))
  | .parallel _ _ _ _ a b _ _ => append (records a) (records b)
  | .triple _ _ _ _ _ a b c _ _ => append (append (records a) (records b)) (records c)

theorem emit_eq (t : Choice E P s n) (tail : Tape E) :
    t.emit tail = append t.records tail := by
  induction t generalizing tail <;> simp [emit,records, *]

end Choice
end ConvexOrthogonal.Recover.Compact
