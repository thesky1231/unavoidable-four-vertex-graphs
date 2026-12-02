import LowerCore

namespace UnavoidableFour

private def hosts : List LowerHost := [
  ⟨[0, 1, 3, 0, 9, 25, 14],[11, 12, 13, 15, 31]⟩,
  ⟨[0, 1, 3, 5, 5, 30, 30],[7, 30, 31]⟩,
  ⟨[0, 0, 0, 3, 3, 22, 14],[3, 12, 13, 15, 30]⟩,
  ⟨[0, 0, 0, 1, 9, 4, 36],[1, 11, 12]⟩,
  ⟨[0, 0, 0, 1, 12, 5, 63],[1, 3, 7, 13, 15, 31]⟩,
  ⟨[0, 0, 0, 1, 10, 11, 19],[1, 3, 11, 13, 15, 30]⟩,
  ⟨[0, 0, 0, 0, 0, 0, 0],[0]⟩,
  ⟨[0, 1, 3, 7, 15, 31, 63],[63]⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked : hosts.all (correctHost 7) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem minimum : ∀ F : Finset (Fin 11), meets hosts F = true → 5 ≤ F.card := by
  decide +kernel

theorem lower7 {t : ℕ} (h : IsCoverSize 7 t) : 5 ≤ t :=
  lower_from_witnesses hosts checked minimum h

end UnavoidableFour
