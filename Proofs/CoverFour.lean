import Shapes
import Upper4
import Upper5
import Upper6
import Upper8
import Upper10
import Lower4
import Lower5
import Lower7
import Lower9
import Ramsey44

/-! Exact four-vertex induced-type cover numbers for Bill Martin's MathOverflow question.
The last transition uses Greenwood and Gleason's classical Ramsey number R(4,4)=18. -/

open SimpleGraph RamseyNumbers
namespace UnavoidableFour

private theorem bot_of_embedding {n : ℕ} {H : Graph 4} (e : H ↪g (⊥ : Graph n)) :
    H = ⊥ := by
  ext a b
  exact e.map_rel_iff.symm

private theorem top_of_embedding {n : ℕ} {H : Graph 4} (e : H ↪g (⊤ : Graph n)) :
    H = ⊤ := by
  ext a b
  exact e.map_rel_iff.symm.trans (by simp)

private theorem two_indices {n t : ℕ} {F : Fin t → Graph 4} (hF : Unavoidable n t F) :
    ∃ i j, i ≠ j ∧ F i = ⊥ ∧ F j = ⊤ := by
  obtain ⟨i,⟨ei⟩⟩ := hF ⊥
  obtain ⟨j,⟨ej⟩⟩ := hF ⊤
  have hi := bot_of_embedding ei
  have hj := top_of_embedding ej
  refine ⟨i,j,?_,hi,hj⟩
  rintro rfl
  have e : (⊥ : Graph 4) = ⊤ := hi.symm.trans hj
  have hb : (⊥ : Graph 4).Adj 0 1 := e ▸ (by simp : (⊤ : Graph 4).Adj 0 1)
  simp at hb

private theorem two_needed {n t : ℕ} (h : IsCoverSize n t) : 2 ≤ t := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨i,j,hij,_,_⟩ := two_indices hF
  have hc := Finset.card_le_card (Finset.subset_univ ({i,j} : Finset (Fin t)))
  simpa [hij] using hc

private theorem lower17 {t : ℕ} (h : IsCoverSize 17 t) : 3 ≤ t := by
  classical
  obtain ⟨F,hF⟩ := h
  obtain ⟨i,j,hij,hi,hj⟩ := two_indices hF
  by_contra! ht
  have subset : ({i,j} : Finset (Fin t)) ⊆ Finset.univ := Finset.subset_univ _
  have hc : (Finset.univ : Finset (Fin t)).card ≤ ({i,j} : Finset (Fin t)).card := by
    simp [hij]; omega
  have hfull := Finset.eq_of_subset_of_card_le subset hc
  obtain ⟨G,hG⟩ := not_forall.mp OMA.Ramsey44.lower
  have failure : G.CliqueFree 4 ∧ Gᶜ.CliqueFree 4 := not_not.mp hG
  obtain ⟨k,⟨e⟩⟩ := hF G
  have hk : k ∈ ({i,j} : Finset (Fin t)) := hfull ▸ Finset.mem_univ k
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl
  · rw [hi] at e
    let es : (⊤ : Graph 4) ↪g Gᶜ := by simpa using SimpleGraph.Embedding.complEquiv e
    exact es.isContained.not_cliqueFree failure.2
  · rw [hj] at e
    exact e.isContained.not_cliqueFree failure.1

private theorem upper18 : IsCoverSize 18 2 := by
  classical
  refine ⟨![⊥,⊤],fun G => ?_⟩
  by_cases hG : G.CliqueFree 4
  · have hc : ¬ Gᶜ.CliqueFree 4 := fun hn => OMA.Ramsey44.upper G ⟨hG,hn⟩
    refine ⟨0,⟨?_⟩⟩
    simpa using SimpleGraph.Embedding.complEquiv (topEmbeddingOfNotCliqueFree hc)
  · exact ⟨1,⟨topEmbeddingOfNotCliqueFree hG⟩⟩

/-- The minimum number of induced four-vertex types needed to hit every graph of order `n`. -/
def minimum (n : ℕ) : ℕ :=
  if n = 4 then 11 else if n = 5 then 7 else if n < 8 then 5
  else if n < 10 then 4 else if n < 18 then 3 else 2

/-- Exact four-vertex classification for every host order at least four. -/
theorem classification (n : ℕ) (hn : 4 ≤ n) : IsLeast {t | IsCoverSize n t} (minimum n) := by
  have u4 : IsCoverSize 4 11 := upper_from_labels _ upper4
  have u5 : IsCoverSize 5 7 := upper_from_labels _ upper5
  have u6 : IsCoverSize 6 5 := upper_from_labels _ upper6
  have u8 : IsCoverSize 8 4 := upper_from_labels _ upper8
  have u10 : IsCoverSize 10 3 := upper_from_labels _ upper10
  by_cases eq4 : n = 4
  · subst n
    exact ⟨u4, fun _ ht => lower4 ht⟩
  by_cases eq5 : n = 5
  · subst n
    exact ⟨u5, fun _ ht => lower5 ht⟩
  by_cases lt8 : n < 8
  · simpa only [minimum, if_neg eq4, if_neg eq5, if_pos lt8] using
      (show IsLeast {t | IsCoverSize n t} 5 from
        ⟨cover_mono (by omega) u6, fun _ ht => lower7 (cover_mono (by omega) ht)⟩)
  by_cases lt10 : n < 10
  · simpa only [minimum, if_neg eq4, if_neg eq5, if_neg lt8, if_pos lt10] using
      (show IsLeast {t | IsCoverSize n t} 4 from
        ⟨cover_mono (by omega) u8, fun _ ht => lower9 (cover_mono (by omega) ht)⟩)
  by_cases lt18 : n < 18
  · simpa only [minimum, if_neg eq4, if_neg eq5, if_neg lt8, if_neg lt10, if_pos lt18] using
      (show IsLeast {t | IsCoverSize n t} 3 from
        ⟨cover_mono (by omega) u10, fun _ ht => lower17 (cover_mono (by omega) ht)⟩)
  · simpa only [minimum, if_neg eq4, if_neg eq5, if_neg lt8, if_neg lt10, if_neg lt18] using
      (show IsLeast {t | IsCoverSize n t} 2 from ⟨cover_mono (by omega) upper18, fun _ ht => two_needed ht⟩)

theorem no_cover_below_four {n t : ℕ} (hn : n < 4) : ¬ IsCoverSize n t := by
  rintro ⟨F,hF⟩
  obtain ⟨i,⟨e⟩⟩ := hF ⊥
  have hc := Fintype.card_le_of_injective _ e.injective
  simp at hc
  omega

end UnavoidableFour
