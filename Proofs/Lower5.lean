import LowerCore

namespace UnavoidableFour

private def hosts : List LowerHost := [
  ⟨[0, 1, 2, 4, 9],[13]⟩,
  ⟨[0, 1, 1, 3, 5],[12, 15]⟩,
  ⟨[0, 0, 3, 7, 12],[7, 31]⟩,
  ⟨[0, 0, 2, 0, 6],[1, 11]⟩,
  ⟨[0, 1, 0, 2, 9],[3, 30]⟩,
  ⟨[0, 0, 0, 0, 0],[0]⟩,
  ⟨[0, 1, 3, 7, 15],[63]⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked : hosts.all (correctHost 5) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem minimum : ∀ F : Finset (Fin 11), meets hosts F = true → 7 ≤ F.card := by
  decide +kernel

theorem lower5 {t : ℕ} (h : IsCoverSize 5 t) : 7 ≤ t :=
  lower_from_witnesses hosts checked minimum h

end UnavoidableFour
