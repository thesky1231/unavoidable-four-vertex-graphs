import GrowStep

namespace UnavoidableFour

private def patterns := [0,1,3,7,11,12,13,15,30,31,63]
private def level0 : List RowsState := [
  ⟨[], [⟨0,[0],[0]⟩]⟩
]
private def level1 : List RowsState := [
  ⟨[0], [⟨0,[0,0],[0,1]⟩,
    ⟨1,[0,1],[0,1]⟩]⟩
]
private def level2 : List RowsState := [
  ⟨[0,0], [⟨0,[0,0,0],[0,1,2]⟩,
    ⟨1,[0,0,1],[0,1,2]⟩,
    ⟨2,[0,0,1],[1,0,2]⟩,
    ⟨3,[0,0,3],[0,1,2]⟩]⟩,
  ⟨[0,1], [⟨0,[0,0,1],[0,2,1]⟩,
    ⟨1,[0,0,3],[1,2,0]⟩,
    ⟨2,[0,0,3],[0,2,1]⟩,
    ⟨3,[0,1,3],[0,1,2]⟩]⟩
]
private def level3 : List RowsState := [
  ⟨[0,0,0], []⟩,
  ⟨[0,0,1], []⟩,
  ⟨[0,0,3], []⟩,
  ⟨[0,1,3], []⟩
]
private def level4 : List RowsState := [
]
private theorem zeroCapt : CoversStates 0 patterns level0 := base ⟨[],[⟨0,[0],[0]⟩]⟩ (by simp [level0])
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem cap1 : CoversStates 1 patterns level1 :=
  step zeroCapt (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem cap2 : CoversStates 2 patterns level2 :=
  step cap1 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem cap3 : CoversStates 3 patterns level3 :=
  step cap2 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem cap4 : CoversStates 4 patterns level4 :=
  step cap3 (by decide +kernel)

theorem upper4 (G : Graph 4) [DecidableRel G.Adj] :
    ∃ e : Fin 4 ↪ Fin 4, canon (graphWord G e) ∈ [0,1,3,7,11,12,13,15,30,31,63] :=
  unavoidable_of_no_states cap4 G

end UnavoidableFour
