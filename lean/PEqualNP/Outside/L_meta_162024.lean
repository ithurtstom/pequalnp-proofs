import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162024_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [4]⟩,
    ⟨GateOp.and, [6, 0]⟩,
    ⟨GateOp.and, [7, 2]⟩,
    ⟨GateOp.and, [2, 5]⟩,
    ⟨GateOp.or, [9, 1]⟩,
    ⟨GateOp.or, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_162024_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_162024 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18229723554386865388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8) := by
  exact ⟨PEqualNP.Outside.L_meta_162024_aux.witness, PEqualNP.Outside.L_meta_162024_aux.h_fan, by decide, by decide +kernel⟩
