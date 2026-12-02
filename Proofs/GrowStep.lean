import GrowCore

namespace UnavoidableFour

structure Move where
  row : ℕ
  target : List ℕ
  perm : List ℕ

structure RowsState where
  rows : List ℕ
  moves : List Move

def permutationOK (n : ℕ) (g h perm : List ℕ) : Bool :=
  let v := List.range n
  let f := fun i => perm.getD i n
  (v.all fun i => decide (f i < n)) &&
  (v.all fun i => v.all fun j => decide (f i = f j → i = j)) &&
  (v.all fun i => v.all fun j => edge g i j == edge h (f i) (f j))

theorem permutationOK_sound {n : ℕ} {g h perm : List ℕ} (ok : permutationOK n g h perm = true) :
    ∃ p : Fin n ↪ Fin n, ∀ u v : Fin n, edge g u v = edge h (p u) (p v) := by
  simp only [permutationOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq, beq_iff_eq] at ok
  obtain ⟨⟨bounded, inj⟩, equal⟩ := ok
  let f : Fin n → Fin n := fun i => ⟨perm.getD i n, bounded i i.isLt⟩
  have hf : Function.Injective f := by
    intro i j e
    exact Fin.ext (inj i i.isLt j j.isLt (congrArg Fin.val e))
  exact ⟨⟨f,hf⟩, fun i j => equal i i.isLt j j.isLt⟩

def rowOK (n : ℕ) (patterns : List ℕ) (prev : RowsState) (next : List RowsState) : Bool :=
  (prev.rows.length == n) &&
  (List.range (2^n)).all fun r =>
    !newOK patterns prev.rows r ||
    prev.moves.any fun w => (w.row == r) && next.any (fun s => s.rows == w.target) &&
      permutationOK (n+1) w.target (prev.rows ++ [r]) w.perm

def CoversStates (n : ℕ) (P : List ℕ) (states : List RowsState) : Prop :=
  ∀ (G : Graph n) [DecidableRel G.Adj], Avoids P G →
    ∃ s ∈ states, Nonempty (Chart n G s.rows)

theorem base {patterns : List ℕ} {states : List RowsState} (s : RowsState) (member : s ∈ states) :
    CoversStates 0 patterns states := by
  intro G _ _
  exact ⟨s,member,⟨⟨Function.Embedding.refl _,fun u => Fin.elim0 u⟩⟩⟩

theorem step {n : ℕ} {P : List ℕ} {prev next : List RowsState} (hprev : CoversStates n P prev)
    (checks : prev.all (fun s => rowOK n P s next) = true) : CoversStates (n+1) P next := by
  intro G _ hG
  let f : Fin n ↪ Fin (n+1) := Fin.castSuccEmb
  let dec : DecidableRel (G.comap f).Adj := fun u v =>
    ‹DecidableRel G.Adj› (f u) (f v)
  have hG' : @Avoids n P (G.comap f) dec := by
    intro q
    have he := @graphWord_eq n (n+1) (G.comap f) G dec inferInstance q (q.trans f)
      (by intro i j; rfl)
    rw [he]
    exact hG (q.trans f)
  obtain ⟨s,hs,⟨chart⟩⟩ := @hprev (G.comap f) dec hG'
  have check := List.all_eq_true.mp checks s hs
  simp only [rowOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at check
  obtain ⟨r,hr,⟨ch⟩⟩ := chart_extend G check.1 chart
  have hnew := newOK_of_avoids check.1 hG ch
  have move := check.2 r hr
  rw [hnew] at move
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at move
  obtain ⟨w,_,⟨_,dst,hdst,heq⟩, hmap⟩ := move
  obtain ⟨p, hp⟩ := permutationOK_sound hmap
  refine ⟨dst,hdst,⟨⟨p.trans ch.embedding,?_⟩⟩⟩
  intro u v
  change G.Adj (ch.embedding (p u)) (ch.embedding (p v)) ↔ _
  rw [ch.correct, ← hp, heq]

theorem unavoidable_of_no_states {n : ℕ} {P : List ℕ} (empty : CoversStates n P []) (G : Graph n)
    [DecidableRel G.Adj] : ∃ e : Fin 4 ↪ Fin n, canon (graphWord G e) ∈ P := by
  by_contra! h
  obtain ⟨q,hq,_⟩ := empty G h
  exact List.not_mem_nil hq

end UnavoidableFour
