import LowerCoreSorted

namespace UnavoidableFour
open SortedLower

private def hosts : List LowerHost := [
  ⟨[0, 1, 3, 3, 3, 29, 29, 126, 126],[7, 30, 31]⟩,
  ⟨[0, 0, 0, 1, 9, 2, 34, 4, 132],[1, 11, 12]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0, 0, 0],[0]⟩,
  ⟨[0, 1, 3, 7, 15, 31, 63, 127, 255],[63]⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked : hosts.all (correctHost 9) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem minimum : ∀ F : Finset (Fin 11), meets hosts F = true → 4 ≤ F.card := by
  decide +kernel

theorem lower9 {t : ℕ} (h : IsCoverSize 9 t) : 4 ≤ t :=
  lower_from_witnesses hosts checked minimum h

end UnavoidableFour
