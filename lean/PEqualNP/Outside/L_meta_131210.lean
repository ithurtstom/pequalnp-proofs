import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_131210_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.NotBracket

private def run (gs : List Gate) (w : List Bool) :=
  gs.foldl (fun a g => a ++ [g.op.eval (g.inputs.map fun i => a.getD i false)]) w

private def tick (w : List Bool) (g : Gate) :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

private def code : List Gate → List Bool → List Bool
  | [], _ => []
  | g :: gs, w =>
    let a := tick w g
    match g.op with
    | .not => (g.op.eval (g.inputs.map fun i => w.getD i false)) :: code gs a
    | _ => code gs a

private def mark (g : Gate) : Bool := match g.op with | .not => true | _ => false

private theorem code_len (gs : List Gate) (w : List Bool) :
    (code gs w).length = (gs.filter mark).length := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    cases h : g.op <;> simp [code, h, mark, List.filter_cons, ih]

private def ordered (x y : List Bool) :=
  x.length = y.length ∧ ∀ i, x.getD i false = true → y.getD i false = true

private theorem extend_order {x y : List Bool} (w : ordered x y) {a b : Bool}
    (ab : a = true → b = true) : ordered (x ++ [a]) (y ++ [b]) := by
  refine ⟨by simp [w.1], ?_⟩
  intro i
  by_cases before : i < x.length
  · rw [List.getD_append _ _ _ _ before, List.getD_append _ _ _ _ (w.1 ▸ before)]
    exact w.2 i
  · rw [List.getD_append_right _ _ _ _ (by omega),
        List.getD_append_right _ _ _ _ (by rw [← w.1]; omega), ← w.1]
    cases i - x.length <;> simpa using ab <;> simp

private theorem output_order {gs : List Gate}
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {x y : List Bool} (w : ordered x y) (same : code gs x = code gs y) :
    ordered (run gs x) (run gs y) := by
  induction gs generalizing x y with
  | nil => exact w
  | cons g gs ih =>
    have rest (a) (ha : a ∈ gs) := ops a (List.mem_cons_of_mem _ ha)
    change ordered (run gs (tick x g)) (run gs (tick y g))
    rcases ops g (List.mem_cons_self ..) with h | h | h
    · apply ih rest (extend_order w ?_) (by simpa only [code, tick, h] using same)
      simp only [h, GateOp.eval, List.all_eq_true, List.mem_map, forall_exists_index, and_imp]
      intro all z i hi ei
      subst z
      exact w.2 i (all _ _ hi rfl)
    · apply ih rest (extend_order w ?_) (by simpa only [code, tick, h] using same)
      simp only [h, GateOp.eval, List.any_eq_true, List.mem_map]
      rintro ⟨z, ⟨i, hi, rfl⟩, yes⟩
      exact ⟨_, ⟨i, hi, rfl⟩, w.2 i yes⟩
    · simp only [code, h, List.cons.injEq] at same
      apply ih rest (extend_order w ?_) same.2
      rw [h]
      exact fun e => same.1.symm.trans e

private theorem input_order {n : Nat} {x y : Fin n → Bool} (xy : ∀ i, x i = true → y i = true) :
    ordered (List.ofFn x) (List.ofFn y) := by
  refine ⟨by simp, ?_⟩
  intro i
  by_cases h : i < n
  · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem, h] using xy ⟨i, h⟩
  · simp [Nat.le_of_not_gt h]

private def driverNumber : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 0 else 2 ^ bs.length) + driverNumber bs

private theorem driver_bound (l : List Bool) : driverNumber l < 2 ^ l.length := by
  induction l with
  | nil => decide
  | cons b bs ih => cases b <;> simp [driverNumber, Nat.pow_succ] <;> omega

private theorem driver_injective {a b : List Bool} (len : a.length = b.length)
    (num : driverNumber a = driverNumber b) : a = b := by
  induction a generalizing b with
  | nil => simpa using len.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at len
    | cons y ys =>
      have sz : xs.length = ys.length := by simpa using len
      have h₁ := driver_bound xs
      have h₂ := driver_bound ys
      rw [sz] at h₁
      cases x <;> cases y <;> simp [driverNumber, sz] at num ⊢ <;> first | exact ih sz num | omega

private theorem driver_mono (gs : List Gate)
    (ops : ∀ g ∈ gs, g.op = .and ∨ g.op = .or ∨ g.op = .not)
    {a b : List Bool} (ab : ordered a b) :
    driverNumber (code gs a) ≤ driverNumber (code gs b) := by
  induction gs generalizing a b with
  | nil => rfl
  | cons g gs ih =>
    have tailops := fun h (hh : h ∈ gs) => ops h (by simp [hh])
    have oneops : ∀ u ∈ [g], u.op = .and ∨ u.op = .or ∨ u.op = .not := by
      simpa using ops g (by simp)
    have growth (same : code [g] a = code [g] b) : ordered (tick a g) (tick b g) :=
      output_order oneops ab same
    rcases ops g (by simp) with eq | eq | eq
    · simp only [code, eq]
      exact ih tailops (growth (by simp [code, eq]))
    · simp only [code, eq]
      exact ih tailops (growth (by simp [code, eq]))
    · let out (w : List Bool) := g.op.eval (g.inputs.map fun i => w.getD i false)
      have anti : out b = true → out a = true := by
        cases inp : g.inputs with
        | nil => simp [out, eq, inp, GateOp.eval]
        | cons i more =>
          simp only [out, eq, inp, GateOp.eval, List.map_cons, List.headD_cons, Bool.not_eq_true']
          intro bz
          cases az : a.getD i false
          · rfl
          · have := ab.2 i az
            simp_all
      have len : (code gs (tick a g)).length = (code gs (tick b g)).length := by simp [code_len]
      change driverNumber (code (g :: gs) a) ≤ driverNumber (code (g :: gs) b)
      simp only [code, eq]
      rw [← eq]
      change driverNumber (out a :: code gs (tick a g)) ≤ driverNumber (out b :: code gs (tick b g))
      by_cases same : out a = out b
      · have next : ordered (tick a g) (tick b g) :=
          extend_order ab (by change out a = true → out b = true; rw [same]; exact id)
        simpa only [driverNumber, same, len, Nat.add_le_add_iff_left] using
          Nat.add_le_add_left (ih tailops next) (if out b then 0 else 2 ^ (code gs (tick b g)).length)
      · have zero : out b = false := by cases hb : out b <;> simp_all
        have one : out a = true := by cases ha : out a <;> simp_all
        have bound := driver_bound (code gs (tick a g))
        rw [len] at bound
        simp only [driverNumber, one, zero, Bool.false_eq_true, ite_false, ite_true, Nat.zero_add]
        omega

def vecOf (m : Nat) : Fin 6 → Bool := fun i => m.testBit i.val

theorem two_not_of_chain (T p0 p1 p2 p3 : Nat)
    (h01 : ∀ i : Fin 6, vecOf p0 i = true → vecOf p1 i = true)
    (h12 : ∀ i : Fin 6, vecOf p1 i = true → vecOf p2 i = true)
    (h23 : ∀ i : Fin 6, vecOf p2 i = true → vecOf p3 i = true)
    (hb0 : T.testBit (tableIndex (vecOf p0)) = true)
    (hb1 : T.testBit (tableIndex (vecOf p1)) = false)
    (hb2 : T.testBit (tableIndex (vecOf p2)) = true)
    (hb3 : T.testBit (tableIndex (vecOf p3)) = false)
    (C : Circuit) (hFan : FanInTwo C)
    (hEval : ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = T.testBit (tableIndex x)) :
    2 ≤ notCount C := by
  have ops : ∀ g ∈ C.gates, g.op = .and ∨ g.op = .or ∨ g.op = .not := fun g hg => (hFan g hg).1
  have size : (C.gates.filter mark).length = notCount C := by
    unfold notCount
    congr 1
    apply List.filter_congr
    intro g _
    cases eq : g.op <;> simp [mark, eq]
  let h (x : Fin 6 → Bool) := driverNumber (code C.gates (List.ofFn x))
  have hMono : ∀ x y : Fin 6 → Bool, (∀ i, x i = true → y i = true) → h x ≤ h y :=
    fun x y hxy => driver_mono C.gates ops (input_order hxy)
  have hStep : ∀ x y : Fin 6 → Bool, (∀ i, x i = true → y i = true) →
      C.eval (List.ofFn x) = true → C.eval (List.ofFn y) = false → h x < h y := by
    intro x y hxy hx hy
    have hle := hMono x y hxy
    have hne : h x ≠ h y := by
      intro heq
      have same : code C.gates (List.ofFn x) = code C.gates (List.ofFn y) :=
        driver_injective (by simp [code_len]) heq
      have hord := output_order ops (input_order hxy) same
      have hy' : C.eval (List.ofFn y) = true := hord.2 C.output hx
      rw [hy] at hy'
      cases hy'
    omega
  have h01' : h (vecOf p0) < h (vecOf p1) := hStep _ _ h01 (by rw [hEval, hb0]) (by rw [hEval, hb1])
  have h12' : h (vecOf p1) ≤ h (vecOf p2) := hMono _ _ h12
  have h23' : h (vecOf p2) < h (vecOf p3) := hStep _ _ h23 (by rw [hEval, hb2]) (by rw [hEval, hb3])
  have hBnd : h (vecOf p3) < 2 ^ notCount C := by
    simpa only [h, code_len, size] using driver_bound (code C.gates (List.ofFn (vecOf p3)))
  by_contra hlt
  have hle1 : notCount C ≤ 1 := by omega
  have hpow : 2 ^ notCount C ≤ 2 := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
    · simp [h0]
    · simp [h1]
  omega

end PEqualNP.Outside.L_meta_131210_aux

theorem PEqualNP.Outside.L_meta_131210 : (∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  (∀ x : Fin 6 → Bool, C.eval (List.ofFn x) =
    (3386477118345964224 : Nat).testBit (PEqualNP.MetaComplexity.tableIndex x)) →
  2 ≤ PEqualNP.NotBracket.notCount C) :=
  PEqualNP.Outside.L_meta_131210_aux.two_not_of_chain 3386477118345964224 20 28 29 31
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
