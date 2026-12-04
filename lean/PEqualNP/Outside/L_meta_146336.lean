import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146336_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.or, [7, 4]⟩,
    ⟨GateOp.or, [1, 2]⟩,
    ⟨GateOp.not, [9]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_146336_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_146336 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217019414707634947 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9) := by
  exact ⟨PEqualNP.Outside.L_meta_146336_aux.witness, PEqualNP.Outside.L_meta_146336_aux.h_fan, by decide, by decide +kernel⟩
