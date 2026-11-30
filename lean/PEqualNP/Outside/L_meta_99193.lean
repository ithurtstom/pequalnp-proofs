import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_99193_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def t1 : ℕ := 0x3f7f03033f7f
def t2 : ℕ := 0xffffc080a8000000
def witness : Circuit := ⟨[⟨.or, [2, 5]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [0, 3]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.and, [7, 11]⟩, ⟨.not, [12]⟩, ⟨.or, [1, 2]⟩, ⟨.and, [4, 14]⟩, ⟨.and, [3, 15]⟩, ⟨.and, [0, 16]⟩, ⟨.or, [5, 17]⟩, ⟨.and, [11, 18]⟩], 13⟩

def bits6 (n : Fin 64) : Fin 6 → Bool := fun i => n.val.testBit i.val

lemma tableIndex_lt (x : Fin 6 → Bool) : tableIndex x < 64 := by
  simp only [tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero]
  split_ifs <;> norm_num

lemma bits6_tableIndex (x : Fin 6 → Bool) : bits6 ⟨tableIndex x, tableIndex_lt x⟩ = x := by
  have h : ∀ (b0 b1 b2 b3 b4 b5 : Bool) (j : Fin 6),
      Nat.testBit ((if b0 then 2 ^ 0 else 0) + ((if b1 then 2 ^ (0 + 1) else 0) +
      ((if b2 then 2 ^ (0 + 1 + 1) else 0) + ((if b3 then 2 ^ (0 + 1 + 1 + 1) else 0) +
      ((if b4 then 2 ^ (0 + 1 + 1 + 1 + 1) else 0) + ((if b5 then 2 ^ (0 + 1 + 1 + 1 + 1 + 1) else 0) + 0)))))) j.val =
      (match j.val with | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | _ => b5) := by decide
  funext i
  have hi := h (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) i
  fin_cases i <;> simpa [bits6, tableIndex, Fin.sum_univ_succ, Fin.sum_univ_zero] using hi

lemma witness_fanInTwo : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

lemma witness_topo : ∀ (k : ℕ) (g : Gate), witness.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k := by
  intro k g hg
  have hk : k < 14 := by
    by_contra hge
    have : witness.gates[k]? = none := List.getElem?_eq_none (by simp [witness]; omega)
    rw [this] at hg; cases hg
  interval_cases k <;> simp [witness] at hg <;> subst hg <;> simp

lemma w1_fin : ∀ n : Fin 64, (witness.wires (List.ofFn (bits6 n))).getD 13 false = t1.testBit (tableIndex (bits6 n)) := by decide +kernel
lemma w2_fin : ∀ n : Fin 64, (witness.wires (List.ofFn (bits6 n))).getD 19 false = t2.testBit (tableIndex (bits6 n)) := by decide +kernel

lemma w1 (x : Fin 6 → Bool) : (witness.wires (List.ofFn x)).getD 13 false = t1.testBit (tableIndex x) := by
  have h := w1_fin ⟨tableIndex x, tableIndex_lt x⟩
  rwa [bits6_tableIndex] at h

lemma w2 (x : Fin 6 → Bool) : (witness.wires (List.ofFn x)).getD 19 false = t2.testBit (tableIndex x) := by
  have h := w2_fin ⟨tableIndex x, tableIndex_lt x⟩
  rwa [bits6_tableIndex] at h

theorem main_eq {N1 N2 : ℕ} (h1 : N1 = t1) (h2 : N2 = t2) :
    (∃ C : Circuit, FanInTwo C ∧ C.size ≤ 17 ∧ (∀ (k : ℕ) (g : Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧
      ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧
        (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = N1.testBit (tableIndex x)) ∧
        (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = N2.testBit (tableIndex x))) := by
  subst h1; subst h2
  exact ⟨witness, witness_fanInTwo, by simp [Circuit.size, witness], witness_topo, 13, 19, by simp [Circuit.size, witness], by simp [Circuit.size, witness], w1, w2⟩

end PEqualNP.Outside.L_meta_99193_aux

theorem PEqualNP.Outside.L_meta_99193 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 17 ∧ (∀ (k : ℕ) (g : PEqualNP.CircuitLowerBounds.Gate), C.gates[k]? = some g → ∀ a ∈ g.inputs, a < 6 + k) ∧ ∃ i j : ℕ, i < 6 + C.size ∧ j < 6 + C.size ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD i false = (69814743940991 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) ∧ (∀ x : Fin 6 → Bool, (C.wires (List.ofFn x)).getD j false = (18446674257539760128 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x))) :=
  PEqualNP.Outside.L_meta_99193_aux.main_eq (by decide) (by decide)
