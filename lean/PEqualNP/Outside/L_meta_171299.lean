import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_171299_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [1, 4]⟩,
    ⟨GateOp.or, [6, 2]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.or, [0, 1]⟩,
    ⟨GateOp.or, [9, 5]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_171299_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_171299 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217033764176530958 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  exact ⟨PEqualNP.Outside.L_meta_171299_aux.witness, PEqualNP.Outside.L_meta_171299_aux.h_fan, by decide, by decide +kernel⟩
