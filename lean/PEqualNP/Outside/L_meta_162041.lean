import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_162041_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨GateOp.and, [4, 5]⟩,
    ⟨GateOp.or, [6, 0]⟩,
    ⟨GateOp.not, [7]⟩,
    ⟨GateOp.not, [5]⟩,
    ⟨GateOp.or, [9, 3]⟩,
    ⟨GateOp.and, [8, 10]⟩
  ], 11⟩

theorem h_fan : PEqualNP.MetaComplexity.FanInTwo witness := by
  simp [PEqualNP.MetaComplexity.FanInTwo, witness]

end PEqualNP.Outside.L_meta_162041_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_meta_162041 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (93459920016725 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  exact ⟨PEqualNP.Outside.L_meta_162041_aux.witness, PEqualNP.Outside.L_meta_162041_aux.h_fan, by decide, by decide +kernel⟩
