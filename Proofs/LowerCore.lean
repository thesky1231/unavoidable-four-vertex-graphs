import Shapes

open Finset
namespace UnavoidableFour

structure LowerHost where
  rows : List ℕ
  patterns : List ℕ

def correctHost (n : ℕ) (H : LowerHost) : Bool :=
  let vs := List.range n
  vs.all fun a => vs.all fun b => vs.all fun c => vs.all fun d =>
    if a≠b ∧ a≠c ∧ a≠d ∧ b≠c ∧ b≠d ∧ c≠d
    then H.patterns.contains (canon (word H.rows a b c d))
    else true

def meets (hosts : List LowerHost) (F : Finset (Fin 11)) : Bool :=
  hosts.all fun H => H.patterns.any fun code => decide (typeIndex code ∈ F)

theorem correctHost_sound {n : ℕ} {H : LowerHost} (h : correctHost n H = true)
    (e : Fin 4 ↪ Fin n) : canon (word H.rows (e 0) (e 1) (e 2) (e 3)) ∈ H.patterns := by
  simp only [correctHost, List.all_eq_true, List.mem_range] at h
  have inj (i j : Fin 4) (hn : i ≠ j) : (e i).val ≠ (e j).val :=
    fun he => hn (e.injective (Fin.ext he))
  have h' := h (e 0) (e 0).isLt (e 1) (e 1).isLt (e 2) (e 2).isLt (e 3) (e 3).isLt
  have hs := And.intro (inj 0 1 (by decide)) (And.intro (inj 0 2 (by decide))
    (And.intro (inj 0 3 (by decide)) (And.intro (inj 1 2 (by decide))
      (And.intro (inj 1 3 (by decide)) (inj 2 3 (by decide))))))
  simpa only [if_pos hs, List.contains_iff_mem] using h'

theorem lower_from_witnesses {n t s : ℕ} (hosts : List LowerHost)
    (checked : hosts.all (correctHost n) = true)
    (minimum : ∀ F : Finset (Fin 11), meets hosts F = true → s ≤ F.card)
    (h : IsCoverSize n t) : s ≤ t := by
  classical
  obtain ⟨F, hF⟩ := h
  let A : Finset (Fin 11) := univ.image fun i => typeIndex (canon (graphWord (F i) id))
  have hc : A.card ≤ t := Finset.card_image_le.trans_eq (by simp : (univ : Finset (Fin t)).card = t)
  have hA : meets hosts A = true := by
    apply List.all_eq_true.mpr
    intro H hH
    have hv := List.all_eq_true.mp checked H hH
    obtain ⟨i,⟨e⟩⟩ := hF (graph n H.rows)
    have he := graphWord_eq (F i) (graph n H.rows) id e (by
      intro u v
      exact e.map_rel_iff.symm)
    rw [word_of_graph] at he
    apply List.any_eq_true.mpr
    refine ⟨_,correctHost_sound hv e.toEmbedding,?_⟩
    apply decide_eq_true
    exact Finset.mem_image.mpr ⟨i,mem_univ i,congrArg (typeIndex ∘ canon) he⟩
  exact (minimum A hA).trans hc

end UnavoidableFour
