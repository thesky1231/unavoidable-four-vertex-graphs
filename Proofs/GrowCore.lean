import Mathlib

namespace UnavoidableFour

abbrev Graph (n : ℕ) := SimpleGraph (Fin n)

/-- The lower-triangular bit at row `max u v` and column `min u v`. -/
def edge (rows : List ℕ) (u v : ℕ) : Bool :=
  if u = v then false else (rows.getD (max u v) 0).testBit (min u v)

@[simp] theorem edge_refl (rows : List ℕ) (v : ℕ) : edge rows v v = false := by simp [edge]

theorem edge_comm (rows : List ℕ) (u v : ℕ) : edge rows u v = edge rows v u := by
  by_cases h : u = v
  · subst v; simp
  · simp [edge, h, Ne.symm h, max_comm, min_comm]

def graph (n : ℕ) (rows : List ℕ) : Graph n where
  Adj u v := edge rows u v = true
  symm := ⟨fun u v h => (edge_comm rows u v).symm.trans h⟩
  loopless := ⟨fun u h => by simp at h⟩

def decideFlag (x : Bool) : Decidable (x = true) :=
  match x with
  | false => .isFalse Bool.false_ne_true
  | true => .isTrue rfl

@[simp] theorem flag_decide (x : Bool) : @decide (x = true) (decideFlag x) = x := by
  cases x <;> rfl

instance rowAdjDecidable (n : ℕ) (rows : List ℕ) : DecidableRel (graph n rows).Adj :=
  fun u v => decideFlag (edge rows u v)

def bits (a b c d e f : Bool) : ℕ := (BitVec.ofBoolListLE [a,b,c,d,e,f]).toNat

@[simp] theorem bits_lt (a b c d e f : Bool) : bits a b c d e f < 64 :=
  (BitVec.ofBoolListLE [a,b,c,d,e,f]).isLt

def word (rows : List ℕ) (u v w x : ℕ) : ℕ :=
  bits (edge rows u v) (edge rows u w) (edge rows u x)
    (edge rows v w) (edge rows v x) (edge rows w x)

/-- Lookup table of least adjacency masks under relabeling the four vertices. -/
def canon (m : ℕ) : ℕ :=
  (#[0, 1, 1, 3, 1, 3, 3, 7, 1, 3, 3, 11, 12, 13, 13, 15, 1, 3, 12, 13, 3, 11, 13, 15, 3, 7, 13, 15, 13, 15, 30, 31, 1, 12, 3, 13, 3, 13, 11, 15, 3, 13, 7, 15, 13, 30, 15, 31, 3, 13, 13, 30, 7, 15, 15, 31, 11, 15, 15, 31, 15, 31, 31, 63] : Array ℕ)[m]!

def graphWord {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (i : Fin 4 → Fin n) : ℕ :=
  bits (decide (G.Adj (i 0) (i 1))) (decide (G.Adj (i 0) (i 2))) (decide (G.Adj (i 0) (i 3)))
    (decide (G.Adj (i 1) (i 2))) (decide (G.Adj (i 1) (i 3))) (decide (G.Adj (i 2) (i 3)))

theorem graphWord_eq {n m : ℕ} (G : Graph n) (H : Graph m)
    [DecidableRel G.Adj] [DecidableRel H.Adj] (i : Fin 4 → Fin n) (j : Fin 4 → Fin m)
    (h : ∀ u v, G.Adj (i u) (i v) ↔ H.Adj (j u) (j v)) :
    graphWord G i = graphWord H j := by
  unfold graphWord
  have dc (P Q : Prop) [Decidable P] [Decidable Q] (e : P ↔ Q) : decide P = decide Q := by
    by_cases hp : P
    · simp [hp, e.mp hp]
    · simp [hp, mt e.mpr hp]
  congr 1 <;> exact dc _ _ (h _ _)

theorem word_of_graph {n : ℕ} (rows : List ℕ) (i : Fin 4 → Fin n) :
    graphWord (graph n rows) i = word rows (i 0) (i 1) (i 2) (i 3) := by
  unfold graphWord word
  congr 1 <;> apply flag_decide

def Avoids {n : ℕ} (P : List ℕ) (G : Graph n) [DecidableRel G.Adj] : Prop :=
  ∀ i : Fin 4 ↪ Fin n, canon (graphWord G i) ∉ P

structure Chart (n : ℕ) (G : Graph n) (rows : List ℕ) where
  embedding : Fin n ↪ Fin n
  correct : ∀ u v : Fin n, G.Adj (embedding u) (embedding v) ↔ edge rows u v = true

private theorem sortedQuad_injective {n : ℕ} (a b c d : Fin n)
    (hab : a < b) (hbc : b < c) (hcd : c < d) : Function.Injective (![a,b,c,d] : Fin 4 → Fin n) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all <;> omega

/-- Only inspect quadruples that include the newly appended vertex. -/
def newOK (P : List ℕ) (rows : List ℕ) (r : ℕ) : Bool :=
  let n := rows.length
  (List.range n).all fun a => (List.range n).all fun b => (List.range n).all fun c =>
    if a < b ∧ b < c then !(P.contains (canon (word (rows ++ [r]) a b c n))) else true

theorem newOK_of_avoids {n : ℕ} {P rows : List ℕ} {r : ℕ} {G : Graph (n+1)} [DecidableRel G.Adj]
    (hlen : rows.length = n) (hG : Avoids P G) (ch : Chart (n+1) G (rows ++ [r])) :
    newOK P rows r = true := by
  unfold newOK
  simp only [List.all_eq_true, List.mem_range, hlen]
  intro a ha b hb c hc
  split
  · rename_i habc
    let u : Fin (n+1) := ⟨a, by omega⟩
    let v : Fin (n+1) := ⟨b, by omega⟩
    let w : Fin (n+1) := ⟨c, by omega⟩
    let x : Fin (n+1) := Fin.last n
    let q : Fin 4 ↪ Fin (n+1) := ⟨![u,v,w,x], sortedQuad_injective u v w x habc.1 habc.2 (by exact hc)⟩
    have h := hG (q.trans ch.embedding)
    have he := graphWord_eq G (graph (n+1) (rows ++ [r])) (q.trans ch.embedding) q (by
      intro i j
      exact ch.correct _ _)
    rw [he, word_of_graph] at h
    simpa [q, u, v, w, x] using h
  · rfl

private def extendFun {n : ℕ} (p : Fin n ↪ Fin n) : Fin (n+1) → Fin (n+1) :=
  Fin.lastCases (Fin.last n) (fun i => (p i).castSucc)

private def extend {n : ℕ} (p : Fin n ↪ Fin n) : Fin (n+1) ↪ Fin (n+1) :=
  ⟨extendFun p, by
    intro x y h
    induction x using Fin.lastCases <;> induction y using Fin.lastCases
    · rfl
    · have he := congrArg Fin.val h
      simp [extendFun] at he
      omega
    · have he := congrArg Fin.val h
      simp [extendFun] at he
      omega
    · rename_i u v
      have he : (p u).castSucc = (p v).castSucc := by simpa [extendFun] using h
      simpa using p.injective (Fin.castSucc_injective _ he)⟩

@[simp] private theorem extend_last {n} (p : Fin n ↪ Fin n) : extend p (Fin.last n) = Fin.last n := by
  change extendFun p (Fin.last n) = _
  simp [extendFun]

@[simp] private theorem extend_castSucc {n} (p : Fin n ↪ Fin n) (j : Fin n) :
    extend p j.castSucc = (p j).castSucc := by
  change extendFun p j.castSucc = _
  simp [extendFun]

theorem chart_extend {n : ℕ} (G : Graph (n+1)) [DecidableRel G.Adj] {rows : List ℕ}
    (hlen : rows.length = n) (ch : Chart n (G.comap Fin.castSucc) rows) :
    ∃ r < 2^n, Nonempty (Chart (n+1) G (rows ++ [r])) := by
  let bs := (List.finRange n).map fun i => decide (G.Adj (ch.embedding i).castSucc (Fin.last n))
  let r := (BitVec.ofBoolListLE bs).toNat
  have hbs : bs.length = n := by simp [bs]
  have hr : r < 2^n := by rw [← hbs]; exact (BitVec.ofBoolListLE bs).isLt
  have hb (i : Fin n) : r.testBit i = decide (G.Adj (ch.embedding i).castSucc (Fin.last n)) := by
    change (BitVec.ofBoolListLE bs).getLsbD i = _
    rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem _ _ (by rw [hbs]; exact i.isLt)]
    simp [bs]
  refine ⟨r, hr, ⟨⟨extend ch.embedding, ?_⟩⟩⟩
  have mixed (u : Fin n) :
      G.Adj (extend ch.embedding u.castSucc) (extend ch.embedding (Fin.last n)) ↔
        edge (rows ++ [r]) u.castSucc (Fin.last n) = true := by
    rw [extend_castSucc, extend_last]
    have hu : (u : ℕ) < n := u.isLt
    simp [edge, Fin.val_castSucc, Fin.val_last, hu.ne, hlen, hb]
  intro u v
  induction u using Fin.lastCases with
  | last =>
    induction v using Fin.lastCases with
    | last => simp
    | cast j =>
      rw [G.adj_comm, edge_comm]
      exact mixed j
  | cast i =>
    induction v using Fin.lastCases with
    | last => exact mixed i
    | cast j =>
      simp only [extend_castSucc, Fin.val_castSucc]
      have hi : (i : ℕ) < n := i.isLt
      have hj : (j : ℕ) < n := j.isLt
      have hmax : max (i : ℕ) (j : ℕ) < rows.length := by omega
      unfold edge
      rw [List.getD_append _ _ _ _ hmax]
      exact ch.correct i j

end UnavoidableFour
