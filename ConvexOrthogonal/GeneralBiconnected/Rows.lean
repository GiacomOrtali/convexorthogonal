import ConvexOrthogonal.GeneralBiconnected.AllOrders

/-! §§4.4, 5.1. Materialize a finite message once before its parent
reads the entries. In dominance mode drop all inadmissible queries. -/
namespace ConvexOrthogonal
open Table
variable {D : Type} {u v : PoleSpec D}

namespace State
def retain (s : State u v) : Bool :=
  decide ((s.kind.left = .O → (Counts.recover .O s.L).ff ≤ 3) ∧
          (s.kind.right = .O → (Counts.recover .O s.R).ff ≤ 3))

private theorem side_ok {t : PathType} {z : Summary} (h : Realizable t z) :
    (t = .O → (Counts.recover .O z).ff ≤ 3) ↔
      (t = .O → ∃ w, Admissible .O w ∧ summary w = z ∧ caps w ≤ 3) := by
  constructor
  · rintro k rfl
    obtain ⟨w,hw,rfl⟩ := h
    specialize k rfl
    rw [Counts.recover_summary .O w hw] at k
    exact ⟨w,hw,rfl,k⟩
  · intro k eq
    obtain ⟨w,hw,rfl,le⟩ := k eq
    rw [Counts.recover_summary .O w hw]
    exact le

theorem retain_iff (s : State u v) : s.retain = true ↔ s.ThreeCapState := by
  rw [retain,decide_eq_true_eq,side_ok s.realL,side_ok s.realR]
  rfl
end State

abbrev Rows (u v : PoleSpec D) := List (State u v × Cost)
namespace Rows
variable [DecidableEq D]

def read (r : Rows u v) (s : State u v) : Cost :=
  match r with
  | [] => none
  | (x,c) :: xs => if s = x then c else read xs s

def keep (three : Bool) (x : State u v) := !three || x.retain

def write (three : Bool) (C : State u v → Cost) : Rows u v :=
  ((Enumeration.all u v).filter (keep three)).map (fun x => (x,C x))

private theorem read_map (xs : List (State u v)) (C : State u v → Cost) (s : State u v)
    (h : s ∈ xs) : read (xs.map (fun x => (x,C x))) s = C s := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,read]
    split
    · rename_i e; rw [e]
    · exact ih ((List.mem_cons.mp h).resolve_left (by assumption))

theorem read_write (three : Bool) (C : State u v → Cost) (s : State u v)
    (h : three = true → s.ThreeCapState) :
    read (write three C) s = C s := by
  apply read_map
  refine List.mem_filter.mpr ⟨Enumeration.mem_all _,?_⟩
  cases three
  · rfl
  · exact s.retain_iff.mpr (h rfl)

theorem exact_rows (C : State u v → Cost) : read (write false C) = C :=
  funext fun s => read_write false C s (by simp)

theorem closed {C M : State u v → Cost} (h : Closed C M) :
    Closed C (read (write true M)) := by
  intro s hs n
  rw [read_write true _ _ (fun _ => hs)]
  exact h s hs n

theorem size (three : Bool) (C : State u v → Cost) :
    (write three C).length ≤ StateCode.bound := by
  rw [write,List.length_map]
  exact Nat.le_trans (List.length_filter_le _ _) (Enumeration.length_bound _ _)

theorem keys (C : State u v → Cost) (s : State u v) (three : Bool) :
    s ∈ (write three C).map Prod.fst ↔ (three = true → s.ThreeCapState) := by
  cases three <;> simp [write,Function.comp_def,Enumeration.mem_all,keep,State.retain_iff]

end Rows
end ConvexOrthogonal
