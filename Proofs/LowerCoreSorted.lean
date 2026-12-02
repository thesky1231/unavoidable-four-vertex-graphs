import Shapes

open Finset
open UnavoidableFour
namespace UnavoidableFour.SortedLower

structure LowerHost where
  rows : List ℕ
  patterns : List ℕ

def correctHost (n : ℕ) (H : LowerHost) : Bool :=
  let vs := List.range n
  vs.all fun a => vs.all fun b => vs.all fun c => vs.all fun d =>
    if a < b ∧ b < c ∧ c < d
    then H.patterns.contains (canon (word H.rows a b c d))
    else true

def meets (hosts : List LowerHost) (F : Finset (Fin 11)) : Bool :=
  hosts.all fun H => H.patterns.any fun code => decide (typeIndex code ∈ F)

theorem correctHost_sound {n : ℕ} {H : LowerHost} (h : correctHost n H = true)
    (e : Fin 4 ↪ Fin n) : canon (word H.rows (e 0) (e 1) (e 2) (e 3)) ∈ H.patterns := by
  simp only [correctHost, List.all_eq_true, List.mem_range] at h
  let p := Tuple.sort (fun i : Fin 4 => (e i).val)
  have hmono : StrictMono (fun i : Fin 4 => (e (p i)).val) :=
    (Tuple.monotone_sort (fun i : Fin 4 => (e i).val)).strictMono_of_injective
      (Fin.val_injective.comp (e.injective.comp p.injective))
  let ep : Fin 4 → Fin n := fun i => e (p i)
  have h' := h (ep 0) (ep 0).isLt (ep 1) (ep 1).isLt (ep 2) (ep 2).isLt (ep 3) (ep 3).isLt
  have hs : (ep 0).val < (ep 1).val ∧ (ep 1).val < (ep 2).val ∧ (ep 2).val < (ep 3).val :=
    ⟨hmono (by decide), hmono (by decide), hmono (by decide)⟩
  simp only [if_pos hs, List.contains_iff_mem] at h'
  let g := graph n H.rows
  let dec : DecidableRel (g.comap e).Adj := fun u v => rowAdjDecidable n H.rows (e u) (e v)
  have eq1 := @graphWord_eq 4 n (g.comap e) g dec _ p ep (by intro u v; rfl)
  have eq2 := @graphWord_eq 4 n (g.comap e) g dec _ id e (by intro u v; rfl)
  have inv := @canon_invariant (g.comap e) dec p
  rw [eq1, eq2] at inv
  change canon (graphWord (graph n H.rows) ep) = _ at inv
  rw [word_of_graph, word_of_graph] at inv
  exact inv ▸ h'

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

end UnavoidableFour.SortedLower
