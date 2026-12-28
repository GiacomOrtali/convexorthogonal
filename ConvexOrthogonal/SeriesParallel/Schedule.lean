import ConvexOrthogonal.SeriesParallel.Passes

/-! §§4.5, 5.6. A finite two-pass computation needs at most twice as many
message writes as there are non-root nodes. Equations on incoming messages
have a unique solution, even if the buffer is initially arbitrary. -/
namespace ConvexOrthogonal.SPQR.Direction
variable {N : Type} {T : Tree N} {d c : Direction T}

def flip (d : Direction T) : Direction T := ⟨d.dst,d.src,T.symm d.edge⟩

@[simp] theorem flip_flip (d : Direction T) : d.flip.flip = d := rfl
@[simp] theorem flip_src (d : Direction T) : d.flip.src = d.dst := rfl

theorem flip_side {x : N} : d.flip.contains x ↔ ¬d.contains x :=
  ⟨fun h k => Tree.disjoint d.edge k h,
    fun k => (Tree.split x).resolve_left k⟩

theorem eq_of_src {root : N} (h : ¬d.contains root) (g : ¬c.contains root)
    (hs : d.src = c.src) : d = c := by
  have hd := flip_side.mpr h
  have hc := flip_side.mpr g
  obtain ⟨a,b,e⟩ := d
  obtain ⟨x,y,f⟩ := c
  change a = x at hs
  subst x
  have he : b = y := Tree.unique_child (T.symm e) (T.symm f) hd hc
  subst y
  rfl

theorem up_size (root : N) (nodes : List N) (all : ∀ x, x ∈ nodes)
    (es : List (Direction T)) (nd : es.Nodup) (h : ∀ d ∈ es, ¬d.contains root) :
    es.length + 1 ≤ nodes.length := by
  have hnd : (es.map Direction.src).Nodup := by
    refine List.pairwise_map.mpr (nd.imp_of_mem ?_)
    intro x y hx hy ne he
    exact ne (eq_of_src (h x hx) (h y hy) he)
  have hn : root ∉ es.map Direction.src := by
    intro hr
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
    exact h d hd Tree.side_start
  have hl := (List.nodup_cons.mpr ⟨hn,hnd⟩).length_le_of_subset
    (show root :: es.map Direction.src ⊆ nodes from fun {_} _ => all _)
  simpa using hl

theorem number_of_writes (root : N) (nodes : List N) (all : ∀ x, x ∈ nodes)
    (es : List (Direction T)) (nd : es.Nodup) :
    es.length + 2 ≤ 2 * nodes.length := by
  obtain ⟨up,down,perm,hu,hd,_⟩ := two_passes root nodes all es
  have nd' := perm.nodup_iff.mpr nd
  obtain ⟨nu,nv,_⟩ := List.nodup_append.mp nd'
  have hu' := up_size root nodes all up nu hu
  have hflip : Function.Injective (flip (T := T)) := by
    intro x y he
    simpa using congrArg flip he
  have hv := up_size root nodes all (down.map flip) (nv.map flip (fun _ _ ne eq => ne (hflip eq))) (by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    exact fun hn => flip_side.mp hn (hd y hy))
  rw [List.length_map] at hv
  have he := perm.length_eq
  rw [List.length_append] at he
  omega

variable {M : Type}

theorem unique (nodes : List N) (all : ∀ x, x ∈ nodes) (f : Rule T M)
    {a b : Direction T → M}
    (ha : ∀ d, a d = f d (fun c _ => a c))
    (hb : ∀ d, b d = f d (fun c _ => b c)) : a = b := by
  have aux (n : Nat) (d : Direction T) (h : weight nodes d < n) : a d = b d := by
    induction n generalizing d with
    | zero => omega
    | succ n ih =>
      rw [ha d,hb d]
      apply congrArg (f d)
      funext c hc
      have := hc.smaller nodes (all d.src)
      exact ih c (by omega)
  funext d
  exact aux _ d (Nat.lt_succ_self _)

theorem independent [DecidableEq (Direction T)] (nodes : List N) (all : ∀ x, x ∈ nodes)
    (f : Rule T M) (a b : Direction T → M) {xs ys : List (Direction T)}
    (rx : xs.Pairwise Ready) (nx : xs.Nodup) (ax : ∀ d, d ∈ xs)
    (ry : ys.Pairwise Ready) (ny : ys.Nodup) (ay : ∀ d, d ∈ ys) :
    xs.foldl (write f) a = ys.foldl (write f) b :=
  unique nodes all f (all_messages f a xs rx nx ax) (all_messages f b ys ry ny ay)

end ConvexOrthogonal.SPQR.Direction
