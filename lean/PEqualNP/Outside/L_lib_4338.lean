import PEqualNP.Defs

theorem PEqualNP.Outside.L_lib_4338 :
¬ (
let rel : Finset (Fin 7 → Bool) :=
  Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
let bit : (k : Nat) → Bool → ZMod k := fun k v => if v then 1 else 0
let InHull : (k : Nat) → Finset (Fin 7 → Bool) → (Fin 7 → Bool) → Prop := fun k R x =>
  ∃ c : (Fin 7 → Bool) → ZMod k,
    (∑ p ∈ R, c p) = 1 ∧ ∀ i, (∑ p ∈ R, c p * bit k (p i)) = bit k (x i)
let hull : (k : Nat) → Finset (Fin 7 → Bool) → Finset (Fin 7 → Bool) := fun k R =>
  @Finset.filter (Fin 7 → Bool) (fun x => InHull k R x) (fun x => Classical.propDecidable (InHull k R x))
    Finset.univ
hull 4 rel = rel
) := by
  intro heq
  dsimp only at heq
  let rel : Finset (Fin 7 → Bool) := Finset.univ.filter (fun p => ((∑ i : Fin 7, if p i = true then 2 ^ (i : Nat) else 0 : Nat) ∈ ({3, 5, 10, 12, 19, 21, 26, 28, 35, 37, 42, 44, 51, 53, 58, 60, 67, 69, 74, 76, 83, 85, 90, 92, 99, 101, 106, 108, 115, 117, 122, 124} : Finset Nat) ↔ (0 : Nat) = 1))
  let x0 : Fin 7 → Bool := (fun i : Fin 7 => match i with | ⟨0, _⟩ => true | ⟨1, _⟩ => true | ⟨2, _⟩ => false | ⟨3, _⟩ => false | ⟨4, _⟩ => false | ⟨5, _⟩ => false | ⟨6, _⟩ => false)
  let p0 : Fin 7 → Bool := (fun i : Fin 7 => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => false | ⟨2, _⟩ => false | ⟨3, _⟩ => false | ⟨4, _⟩ => false | ⟨5, _⟩ => false | ⟨6, _⟩ => false)
  let p1 : Fin 7 → Bool := (fun i : Fin 7 => match i with | ⟨0, _⟩ => true | ⟨1, _⟩ => false | ⟨2, _⟩ => false | ⟨3, _⟩ => false | ⟨4, _⟩ => false | ⟨5, _⟩ => false | ⟨6, _⟩ => false)
  let p2 : Fin 7 → Bool := (fun i : Fin 7 => match i with | ⟨0, _⟩ => false | ⟨1, _⟩ => true | ⟨2, _⟩ => false | ⟨3, _⟩ => false | ⟨4, _⟩ => false | ⟨5, _⟩ => false | ⟨6, _⟩ => false)
  let supp : Finset (Fin 7 → Bool) := {p0, p1, p2}
  let c0 : (Fin 7 → Bool) → ZMod 4 := fun p : Fin 7 → Bool => if p = p0 then (3 : ZMod 4) else if p = p1 then (1 : ZMod 4) else if p = p2 then (1 : ZMod 4) else (0 : ZMod 4)
  have hsub : supp ⊆ rel := by
    intro p hp
    simp only [supp, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl <;> decide
  have hzero : ∀ p ∈ rel, p ∉ supp → c0 p = 0 := by
    intro p _ hp
    simp only [supp, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
    simp [c0, hp]
  have hc1 : (∑ p ∈ rel, c0 p) = (1 : ZMod 4) := by
    rw [← Finset.sum_subset hsub hzero]
    decide
  have hci : ∀ i : Fin 7, (∑ p ∈ rel, c0 p * (if p i then (1 : ZMod 4) else 0)) = (if x0 i then (1 : ZMod 4) else 0) := by
    intro i
    rw [← Finset.sum_subset hsub (fun p hp hns => by rw [hzero p hp hns, zero_mul])]
    fin_cases i <;> decide
  have hx_not : x0 ∉ rel := by decide
  have hmem := congrArg (fun s => x0 ∈ s) heq
  simp only [rel, Finset.mem_filter, Finset.mem_univ, true_and] at hmem hx_not
  exact hx_not (hmem.mp ⟨c0, hc1, hci⟩)
