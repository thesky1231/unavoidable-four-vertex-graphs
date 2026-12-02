import LowerCore

namespace UnavoidableFour

private def hosts : List LowerHost := [
  ⟨[0, 1, 3, 3],[31]⟩,
  ⟨[0, 0, 0, 2],[1]⟩,
  ⟨[0, 0, 1, 2],[12]⟩,
  ⟨[0, 1, 1, 2],[13]⟩,
  ⟨[0, 1, 0, 3],[11]⟩,
  ⟨[0, 1, 1, 3],[15]⟩,
  ⟨[0, 0, 3, 3],[30]⟩,
  ⟨[0, 1, 2, 2],[7]⟩,
  ⟨[0, 0, 2, 2],[3]⟩,
  ⟨[0, 0, 0, 0],[0]⟩,
  ⟨[0, 1, 3, 7],[63]⟩
]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem checked : hosts.all (correctHost 4) = true := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 3000000 in
private theorem minimum : ∀ F : Finset (Fin 11), meets hosts F = true → 11 ≤ F.card := by
  decide +kernel

theorem lower4 {t : ℕ} (h : IsCoverSize 4 t) : 11 ≤ t :=
  lower_from_witnesses hosts checked minimum h

end UnavoidableFour
