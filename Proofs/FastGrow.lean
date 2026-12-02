import GrowStep

namespace UnavoidableFour

def blocks (n : ℕ) (P rows : List ℕ) (r : ℕ) (abc : ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c) := abc
  decide (a < b ∧ b < c ∧ c < n) && P.contains (canon (word (rows++[r]) a b c n))

theorem blocks_sound {n : ℕ} {P rows : List ℕ} {r : ℕ} {abc : ℕ × ℕ × ℕ}
    (hlen : rows.length = n) (h : blocks n P rows r abc = true) :
    newOK P rows r = false := by
  by_contra! hn
  obtain ⟨a,b,c⟩ := abc
  simp only [blocks, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  simp only [Bool.not_eq_false] at hn
  simp only [newOK, hlen, List.all_eq_true, List.mem_range] at hn
  have hv := hn a (by omega) b (by omega) c (by omega)
  simp [h.1.1, h.1.2.1, h.2] at hv

def rowOKFast (n : ℕ) (P : List ℕ) (prev : RowsState) (next : List RowsState)
    (blockers : Array (ℕ × ℕ × ℕ)) : Bool :=
  (prev.rows.length == n) && (List.range (2^n)).all fun r =>
    blocks n P prev.rows r (blockers[r]?.getD (n,n,n)) ||
    prev.moves.any fun w => (w.row == r) && next.any (fun s => s.rows == w.target) &&
      permutationOK (n+1) w.target (prev.rows ++ [r]) w.perm

theorem rowOK_of_fast {n : ℕ} {P : List ℕ} {prev : RowsState} {next : List RowsState}
    (bs : Array (ℕ × ℕ × ℕ)) (h : rowOKFast n P prev next bs = true) :
    rowOK n P prev next = true := by
  simp only [rowOKFast, rowOK, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq] at h ⊢
  refine ⟨h.1, fun r hr => ?_⟩
  rcases h.2 r hr with hb | hgood
  · exact .inl (by simp [blocks_sound h.1 hb])
  · exact .inr hgood

theorem step_separate {n : ℕ} {P : List ℕ} {prev next : List RowsState}
    (hprev : CoversStates n P prev) (h : ∀ s ∈ prev, rowOK n P s next = true) :
    CoversStates (n+1) P next :=
  step hprev (List.all_eq_true.mpr h)

end UnavoidableFour
