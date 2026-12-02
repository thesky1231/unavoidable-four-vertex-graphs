import GrowStep

namespace UnavoidableFour

private def patterns := [0,12,13,30,63]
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
  ⟨[0,0,0], [⟨1,[0,0,0,1],[0,1,2,3]⟩,
    ⟨2,[0,0,0,1],[1,0,2,3]⟩,
    ⟨3,[0,0,0,3],[0,1,2,3]⟩,
    ⟨4,[0,0,0,1],[2,0,1,3]⟩,
    ⟨5,[0,0,0,3],[0,2,1,3]⟩,
    ⟨6,[0,0,0,3],[1,2,0,3]⟩,
    ⟨7,[0,0,0,7],[0,1,2,3]⟩]⟩,
  ⟨[0,0,1], [⟨0,[0,0,0,1],[0,1,3,2]⟩,
    ⟨1,[0,0,0,3],[2,3,1,0]⟩,
    ⟨4,[0,0,0,3],[0,3,1,2]⟩,
    ⟨5,[0,0,1,5],[0,1,2,3]⟩,
    ⟨7,[0,0,1,7],[0,1,2,3]⟩]⟩,
  ⟨[0,0,3], [⟨0,[0,0,0,3],[0,1,3,2]⟩,
    ⟨4,[0,0,0,7],[0,1,3,2]⟩,
    ⟨5,[0,0,1,7],[0,1,3,2]⟩,
    ⟨6,[0,0,1,7],[1,0,3,2]⟩,
    ⟨7,[0,0,3,7],[0,1,2,3]⟩]⟩,
  ⟨[0,1,3], [⟨0,[0,0,1,5],[0,3,1,2]⟩,
    ⟨1,[0,0,1,7],[1,3,2,0]⟩,
    ⟨2,[0,0,1,7],[0,3,2,1]⟩,
    ⟨3,[0,0,3,7],[2,3,0,1]⟩,
    ⟨4,[0,0,1,7],[0,3,1,2]⟩,
    ⟨5,[0,0,3,7],[1,3,0,2]⟩,
    ⟨6,[0,0,3,7],[0,3,1,2]⟩]⟩
]
private def level4 : List RowsState := [
  ⟨[0,0,0,1], [⟨9,[0,0,0,1,9],[0,1,2,3,4]⟩,
    ⟨11,[0,0,0,1,11],[0,1,2,3,4]⟩,
    ⟨13,[0,0,0,1,11],[0,2,1,3,4]⟩,
    ⟨15,[0,0,0,1,15],[0,1,2,3,4]⟩]⟩,
  ⟨[0,0,0,3], [⟨9,[0,0,0,1,11],[0,1,2,4,3]⟩,
    ⟨10,[0,0,0,1,11],[1,0,2,4,3]⟩,
    ⟨11,[0,0,0,3,11],[0,1,2,3,4]⟩,
    ⟨15,[0,0,0,3,15],[0,1,2,3,4]⟩]⟩,
  ⟨[0,0,0,7], [⟨9,[0,0,0,1,15],[0,1,2,4,3]⟩,
    ⟨10,[0,0,0,1,15],[1,0,2,4,3]⟩,
    ⟨11,[0,0,0,3,15],[0,1,2,4,3]⟩,
    ⟨12,[0,0,0,1,15],[2,0,1,4,3]⟩,
    ⟨13,[0,0,0,3,15],[0,2,1,4,3]⟩,
    ⟨14,[0,0,0,3,15],[1,2,0,4,3]⟩,
    ⟨15,[0,0,0,7,15],[0,1,2,3,4]⟩]⟩,
  ⟨[0,0,1,5], [⟨0,[0,0,0,1,9],[0,1,4,2,3]⟩,
    ⟨1,[0,0,0,1,11],[2,4,1,3,0]⟩,
    ⟨4,[0,0,0,1,11],[0,4,1,3,2]⟩,
    ⟨5,[0,0,0,3,11],[3,4,1,0,2]⟩,
    ⟨8,[0,0,0,1,11],[0,4,1,2,3]⟩,
    ⟨9,[0,0,0,3,11],[2,4,1,0,3]⟩,
    ⟨12,[0,0,0,3,11],[0,4,1,2,3]⟩]⟩,
  ⟨[0,0,1,7], [⟨0,[0,0,0,1,11],[0,1,4,2,3]⟩,
    ⟨8,[0,0,0,1,15],[0,1,4,2,3]⟩,
    ⟨9,[0,0,0,3,15],[2,4,1,0,3]⟩,
    ⟨12,[0,0,0,3,15],[0,4,1,2,3]⟩]⟩,
  ⟨[0,0,3,7], [⟨0,[0,0,0,3,11],[0,1,4,2,3]⟩,
    ⟨4,[0,0,0,3,15],[0,1,4,3,2]⟩,
    ⟨8,[0,0,0,3,15],[0,1,4,2,3]⟩,
    ⟨12,[0,0,0,7,15],[0,1,4,2,3]⟩]⟩
]
private def level5 : List RowsState := [
  ⟨[0,0,0,1,9], []⟩,
  ⟨[0,0,0,1,11], []⟩,
  ⟨[0,0,0,1,15], []⟩,
  ⟨[0,0,0,3,11], []⟩,
  ⟨[0,0,0,3,15], []⟩,
  ⟨[0,0,0,7,15], []⟩
]
private def level6 : List RowsState := [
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
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem cap5 : CoversStates 5 patterns level5 :=
  step cap4 (by decide +kernel)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem cap6 : CoversStates 6 patterns level6 :=
  step cap5 (by decide +kernel)

theorem upper6 (G : Graph 6) [DecidableRel G.Adj] :
    ∃ e : Fin 4 ↪ Fin 6, canon (graphWord G e) ∈ [0,12,13,30,63] :=
  unavoidable_of_no_states cap6 G

end UnavoidableFour
