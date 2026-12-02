import GrowCore

namespace UnavoidableFour

/-- Bit order: 01, 02, 03, 12, 13, 23. -/
def slot (i j : Fin 4) : ℕ :=
  let u := min i.val j.val
  let v := max i.val j.val
  if u = 0 then v-1 else if u = 1 then v+1 else 5

theorem slot_comm (i j : Fin 4) : slot i j = slot j i := by
  simp [slot, min_comm, max_comm]

def pattern (m : ℕ) : Graph 4 where
  Adj i j := i ≠ j ∧ m.testBit (slot i j) = true
  symm := ⟨fun i j h => ⟨h.1.symm, by rw [slot_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance patternAdj (m : ℕ) : DecidableRel (pattern m).Adj :=
  fun i j => inferInstanceAs (Decidable (i ≠ j ∧ m.testBit (slot i j) = true))

private theorem test_bits (a b c d e f : Bool) (i : ℕ) :
    (bits a b c d e f).testBit i = ([a,b,c,d,e,f] : List Bool).getD i false := by
  rw [bits, BitVec.testBit_toNat, BitVec.getLsbD_ofBoolListLE]

theorem pattern_word {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (f : Fin 4 → Fin n)
    (i j : Fin 4) : (pattern (graphWord G f)).Adj i j ↔ G.Adj (f i) (f j) := by
  fin_cases i <;> fin_cases j <;>
    simp [pattern, graphWord, test_bits, slot, G.adj_comm] <;> exact G.adj_comm _ _

private theorem canonical_table_certificate :
    ∀ m : Fin 64, ∃ p : Equiv.Perm (Fin 4), ∀ i j : Fin 4,
      (pattern (canon m.val)).Adj i j ↔ (pattern m.val).Adj (p i) (p j) := by
  decide +kernel

private theorem word_lt {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (f : Fin 4 → Fin n) :
    graphWord G f < 64 := by apply bits_lt

/-- A canonical label found in a host gives a copy of its representative. -/
theorem canonical_embedding {n : ℕ} (G : Graph n) [DecidableRel G.Adj] (f : Fin 4 ↪ Fin n) :
    Nonempty (pattern (canon (graphWord G f)) ↪g G) := by
  obtain ⟨p,hp⟩ := canonical_table_certificate ⟨graphWord G f,word_lt G f⟩
  refine ⟨⟨p.toEmbedding.trans f, ?_⟩⟩
  intro u v
  exact ((hp u v).trans (pattern_word G f (p u) (p v))).symm

/-- Relabeling the vertices of a four-vertex graph leaves its label unchanged. -/
private theorem code_table_invariant :
    ∀ (m : Fin 64) (p : Equiv.Perm (Fin 4)),
      canon (graphWord (pattern m.val) p) = canon m.val := by
  decide +kernel

theorem canon_invariant (G : Graph 4) [DecidableRel G.Adj] (p : Equiv.Perm (Fin 4)) :
    canon (graphWord G p) = canon (graphWord G id) := by
  let m : Fin 64 := ⟨graphWord G id, word_lt G id⟩
  have h := graphWord_eq G (pattern m.val) p p (by
    intro u v
    exact (pattern_word G id (p u) (p v)).symm)
  exact (congrArg canon h).trans (code_table_invariant m p)

def labels : List ℕ := [0,1,3,7,11,12,13,15,30,31,63]

def typeIndex (c : ℕ) : Fin 11 := Fin.ofNat 11 (labels.idxOf c)

/-- A family of exactly `t` labeled representatives hits every `n`-vertex host.
Repeated isomorphism types contribute no extra coverage. -/
def Unavoidable (n t : ℕ) (F : Fin t → Graph 4) : Prop :=
  ∀ G : Graph n, ∃ i, Nonempty (F i ↪g G)

def IsCoverSize (n t : ℕ) : Prop := ∃ F, Unavoidable n t F

theorem upper_from_labels {n : ℕ} (P : List ℕ)
    (h : ∀ (G : Graph n) [DecidableRel G.Adj], ∃ e : Fin 4 ↪ Fin n, canon (graphWord G e) ∈ P) :
    IsCoverSize n P.length := by
  classical
  refine ⟨fun i => pattern P[i.val], ?_⟩
  intro G
  obtain ⟨e,he⟩ := h G
  obtain ⟨i,hi,hi'⟩ := List.mem_iff_getElem.mp he
  refine ⟨⟨i,hi⟩, ?_⟩
  change Nonempty (pattern P[i] ↪g G)
  rw [hi']
  exact canonical_embedding G e

theorem cover_mono {n n' t : ℕ} (hle : n ≤ n') (h : IsCoverSize n t) : IsCoverSize n' t := by
  obtain ⟨F,hF⟩ := h
  refine ⟨F,fun G => ?_⟩
  let f : Fin n ↪ Fin n' := Fin.castLEEmb hle
  obtain ⟨i,⟨e⟩⟩ := hF (G.comap f)
  exact ⟨i,⟨e.trans (SimpleGraph.Embedding.comap f G)⟩⟩

end UnavoidableFour
