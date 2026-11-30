import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_94146__k9_aux

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def f7 (x : Fin 7 → Bool) : Bool :=
  !((x 0 && (x 1 || x 2 || (x 4 && x 6))) || (x 1 && (x 3 || (x 4 && x 5))))

def g7 (x : Fin 7 → Bool) : Bool :=
  (x 0 && (x 1 || x 2 || (x 4 && x 6))) || (x 1 && (x 3 || (x 4 && x 5)))

def g4 (x : Fin 4 → Bool) : Bool :=
  (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 3)

def embed4 (b5 b6 : Bool) (x : Fin 4 → Bool) : Fin 7 → Bool :=
  fun i =>
    if h : i.val < 4 then x ⟨i.val, h⟩
    else if i.val = 4 then false
    else if i.val = 5 then b5
    else b6

lemma f7_eq_not_g7 (x : Fin 7 → Bool) : f7 x = !(g7 x) := rfl

lemma g7_embed4 (b5 b6 : Bool) (x : Fin 4 → Bool) : g7 (embed4 b5 b6 x) = g4 x := by
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;> cases h3 : x 3 <;>
    cases b5 <;> cases b6 <;>
    simp [g7, g4, embed4, h0, h1, h2, h3]

lemma f7_embed4 (b5 b6 : Bool) (x : Fin 4 → Bool) : f7 (embed4 b5 b6 x) = !(g4 x) := by
  rw [f7_eq_not_g7, g7_embed4]

def T_hex : ℕ :=
  Nat.lor (Nat.shiftLeft 0x1111135711551357 64) 0x1313135713571357

def bits7 (n : Fin 128) : Fin 7 → Bool :=
  fun i => Nat.testBit n.val i.val

lemma tableIndex_lt_128 (x : Fin 7 → Bool) : tableIndex x < 128 := by
  have : tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
      (if x 6 then 64 else 0) := by
    simp [tableIndex, Fin.sum_univ_succ]
    omega
  rw [this]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> cases x 5 <;> cases x 6 <;> decide

lemma bits7_tableIndex_aux :
    ∀ (b0 b1 b2 b3 b4 b5 b6 : Bool) (i : Fin 7),
      Nat.testBit
        ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
         (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
         (if b6 then 64 else 0)) i.val =
        match i.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
  decide

lemma bits7_tableIndex (x : Fin 7 → Bool) :
    bits7 ⟨tableIndex x, tableIndex_lt_128 x⟩ = x := by
  have hti : tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
      (if x 6 then 64 else 0) := by
    simp [tableIndex, Fin.sum_univ_succ]
    omega
  funext i
  simp only [bits7, hti]
  rw [bits7_tableIndex_aux (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6) i]
  fin_cases i <;> rfl

lemma table_eq_f7_fin : ∀ n : Fin 128, T_hex.testBit n.val = f7 (bits7 n) := by
  decide

lemma table_eq_f7 (x : Fin 7 → Bool) : T_hex.testBit (tableIndex x) = f7 x := by
  have h := table_eq_f7_fin ⟨tableIndex x, tableIndex_lt_128 x⟩
  rw [bits7_tableIndex] at h
  exact h

def C9 : Circuit :=
  { gates :=
      [ ⟨GateOp.and, [4, 5]⟩,
        ⟨GateOp.or, [3, 7]⟩,
        ⟨GateOp.and, [1, 8]⟩,
        ⟨GateOp.and, [4, 6]⟩,
        ⟨GateOp.or, [2, 10]⟩,
        ⟨GateOp.or, [1, 11]⟩,
        ⟨GateOp.and, [0, 12]⟩,
        ⟨GateOp.or, [9, 13]⟩,
        ⟨GateOp.not, [14]⟩ ],
    output := 15 }

lemma C9_fanInTwo : FanInTwo C9 := by
  intro g hg
  simp only [C9, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by simp, by decide⟩

lemma C9_eval_fin : ∀ n : Fin 128, C9.eval (List.ofFn (bits7 n)) = f7 (bits7 n) := by
  decide

lemma C9_eval (x : Fin 7 → Bool) : C9.eval (List.ofFn x) = f7 x := by
  have h := C9_eval_fin ⟨tableIndex x, tableIndex_lt_128 x⟩
  rw [bits7_tableIndex] at h
  exact h

lemma upper_9 : HasCircuitSize 7 f7 9 :=
  ⟨C9, C9_fanInTwo, by decide, C9_eval⟩

lemma f7_zeros : f7 (fun _ => false) = true := by decide
lemma f7_ones : f7 (fun _ => true) = false := by decide

lemma f7_strict_antimono :
    ∀ i : Fin 7, ∃ x : Fin 7 → Bool, x i = false ∧ f7 x = true ∧ f7 (Function.update x i true) = false := by
  intro i
  fin_cases i
  · exact ⟨bits7 ⟨2, by decide⟩, by decide, by decide, by decide⟩
  · exact ⟨bits7 ⟨8, by decide⟩, by decide, by decide, by decide⟩
  · exact ⟨bits7 ⟨1, by decide⟩, by decide, by decide, by decide⟩
  · exact ⟨bits7 ⟨2, by decide⟩, by decide, by decide, by decide⟩
  · exact ⟨bits7 ⟨34, by decide⟩, by decide, by decide, by decide⟩
  · exact ⟨bits7 ⟨18, by decide⟩, by decide, by decide, by decide⟩
  · exact ⟨bits7 ⟨17, by decide⟩, by decide, by decide, by decide⟩

lemma g7_asym_45 : ∃ x : Fin 7 → Bool,
    g7 x ≠ g7 (Function.update (Function.update x 4 (x 5)) 5 (x 4)) :=
  ⟨bits7 ⟨81, by decide⟩, by decide⟩

lemma g7_asym_46 : ∃ x : Fin 7 → Bool,
    g7 x ≠ g7 (Function.update (Function.update x 4 (x 6)) 6 (x 4)) :=
  ⟨bits7 ⟨50, by decide⟩, by decide⟩

lemma g7_asym_56 : ∃ x : Fin 7 → Bool,
    g7 x ≠ g7 (Function.update (Function.update x 5 (x 6)) 6 (x 5)) :=
  ⟨bits7 ⟨81, by decide⟩, by decide⟩

def bits4 (n : Fin 16) : Fin 4 → Bool :=
  fun i => Nat.testBit n.val i.val

lemma g4_nonconst : ∃ x y : Fin 4 → Bool, g4 x ≠ g4 y :=
  ⟨bits4 ⟨0, by decide⟩, bits4 ⟨3, by decide⟩, by decide⟩

lemma g4_essential : ∀ i : Fin 4, ∃ x : Fin 4 → Bool, g4 x ≠ g4 (Function.update x i (!(x i))) := by
  intro i
  fin_cases i
  · exact ⟨bits4 ⟨2, by decide⟩, by decide⟩
  · exact ⟨bits4 ⟨1, by decide⟩, by decide⟩
  · exact ⟨bits4 ⟨1, by decide⟩, by decide⟩
  · exact ⟨bits4 ⟨2, by decide⟩, by decide⟩

lemma g4_no_decomp_fin :
    ∀ (neg : Bool) (m : Fin 16), m.val ≠ 0 → m.val ≠ 15 →
      (∃ u v : Fin 16,
        (g4 (bits4 u) ^^ neg) = true ∧ (g4 (bits4 v) ^^ neg) = true ∧
        (g4 (fun i => if Nat.testBit m.val i.val then bits4 u i else bits4 v i) ^^ neg) = false) ∧
      (∃ u v : Fin 16,
        (g4 (bits4 u) ^^ neg) = false ∧ (g4 (bits4 v) ^^ neg) = false ∧
        (g4 (fun i => if Nat.testBit m.val i.val then bits4 u i else bits4 v i) ^^ neg) = true) := by
  decide

def mask4 (p : Fin 4 → Bool) : Fin 16 :=
  ⟨(if p 0 then 1 else 0) + (if p 1 then 2 else 0) + (if p 2 then 4 else 0) + (if p 3 then 8 else 0), by
    cases p 0 <;> cases p 1 <;> cases p 2 <;> cases p 3 <;> decide⟩

lemma mask4_testBit_aux :
    ∀ (b0 b1 b2 b3 : Bool) (i : Fin 4),
      Nat.testBit ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) + (if b3 then 8 else 0)) i.val =
        match i.val with | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3 := by
  decide

lemma mask4_testBit (p : Fin 4 → Bool) (i : Fin 4) : Nat.testBit (mask4 p).val i.val = p i := by
  simp only [mask4]
  rw [mask4_testBit_aux (p 0) (p 1) (p 2) (p 3) i]
  fin_cases i <;> rfl

lemma mask4_ne_zero (p : Fin 4 → Bool) (h : ∃ i : Fin 4, p i = true) : (mask4 p).val ≠ 0 := by
  rcases h with ⟨i, hi⟩
  intro h0
  have := mask4_testBit p i
  rw [h0, hi] at this
  simp at this

lemma mask4_ne_15 (p : Fin 4 → Bool) (h : ∃ i : Fin 4, p i = false) : (mask4 p).val ≠ 15 := by
  rcases h with ⟨i, hi⟩
  intro h15
  have := mask4_testBit p i
  have hb : Nat.testBit 15 i.val = true := by fin_cases i <;> decide
  rw [h15, hb, hi] at this
  simp at this

lemma g4_no_decomp (neg : Bool) (p : Fin 4 → Bool)
    (hT : ∃ i : Fin 4, p i = true) (hF : ∃ i : Fin 4, p i = false) :
    (∃ u v : Fin 4 → Bool,
      (g4 u ^^ neg) = true ∧ (g4 v ^^ neg) = true ∧
      (g4 (fun i => if p i then u i else v i) ^^ neg) = false) ∧
    (∃ u v : Fin 4 → Bool,
      (g4 u ^^ neg) = false ∧ (g4 v ^^ neg) = false ∧
      (g4 (fun i => if p i then u i else v i) ^^ neg) = true) := by
  have h := g4_no_decomp_fin neg (mask4 p) (mask4_ne_zero p hT) (mask4_ne_15 p hF)
  constructor
  · rcases h.1 with ⟨u, v, hu, hv, huv⟩
    refine ⟨bits4 u, bits4 v, hu, hv, ?_⟩
    convert huv using 2
    congr 1; funext i; rw [mask4_testBit]
  · rcases h.2 with ⟨u, v, hu, hv, huv⟩
    refine ⟨bits4 u, bits4 v, hu, hv, ?_⟩
    convert huv using 2
    congr 1; funext i; rw [mask4_testBit]

def wiresPrefix (gs : List Gate) (x : List Bool) (k : ℕ) : List Bool :=
  (gs.take k).foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) x

lemma wiresPrefix_succ (gs : List Gate) (x : List Bool) (k : ℕ) (hk : k < gs.length) :
    wiresPrefix gs x (k + 1) =
      wiresPrefix gs x k ++
        [(gs[k]).op.eval ((gs[k]).inputs.map fun i => (wiresPrefix gs x k).getD i false)] := by
  have htake : gs.take (k + 1) = gs.take k ++ [gs[k]] := List.take_succ_eq_append_getElem hk
  unfold wiresPrefix
  rw [htake, List.foldl_append]
  rfl

lemma wiresPrefix_length (gs : List Gate) (x : List Bool) (k : ℕ) (hk : k ≤ gs.length) :
    (wiresPrefix gs x k).length = x.length + k := by
  induction k with
  | zero => simp [wiresPrefix]
  | succ k ih =>
    have hk' : k < gs.length := hk
    rw [wiresPrefix_succ gs x k hk', List.length_append, List.length_singleton, ih (Nat.le_of_lt hk')]
    omega

lemma wiresPrefix_getD_le (gs : List Gate) (x : List Bool) (k1 k2 j : ℕ)
    (hk1 : k1 ≤ k2) (hk2 : k2 ≤ gs.length) (hj : j < x.length + k1) :
    (wiresPrefix gs x k2).getD j false = (wiresPrefix gs x k1).getD j false := by
  induction k2 with
  | zero =>
    have : k1 = 0 := by omega
    subst this; rfl
  | succ k2 ih =>
    by_cases h : k1 = k2 + 1
    · subst h; rfl
    · have hk1' : k1 ≤ k2 := by omega
      have hlen : (wiresPrefix gs x k2).length = x.length + k2 :=
        wiresPrefix_length gs x k2 (Nat.le_of_lt hk2)
      rw [wiresPrefix_succ gs x k2 hk2]
      have hj2 : j < (wiresPrefix gs x k2).length := by omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hj2, ← List.getD_eq_getElem?_getD]
      exact ih hk1' (Nat.le_of_lt hk2)

lemma wires_eq_wiresPrefix (C : Circuit) (x : List Bool) :
    C.wires x = wiresPrefix C.gates x C.gates.length := by
  simp [Circuit.wires, wiresPrefix]

def wval (C : Circuit) (x : Fin 7 → Bool) (w : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD w false

lemma wval_input (C : Circuit) (x : Fin 7 → Bool) (i : Fin 7) :
    wval C x i.val = x i := by
  unfold wval
  rw [wires_eq_wiresPrefix, wiresPrefix_getD_le C.gates (List.ofFn x) 0 C.gates.length i.val
    (Nat.zero_le _) (le_refl _) (by simp)]
  simp only [wiresPrefix, List.take_zero, List.foldl_nil]
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

lemma wval_oob (C : Circuit) (x : Fin 7 → Bool) (w : ℕ) (hw : 7 + C.gates.length ≤ w) :
    wval C x w = false := by
  unfold wval
  rw [wires_eq_wiresPrefix]
  have hlen : (wiresPrefix C.gates (List.ofFn x) C.gates.length).length = 7 + C.gates.length := by
    have := wiresPrefix_length C.gates (List.ofFn x) C.gates.length (le_refl _)
    simpa using this
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
  rfl

lemma wval_gate (C : Circuit) (x : Fin 7 → Bool) (k : ℕ) (hk : k < C.gates.length) :
    wval C x (7 + k) =
      (C.gates[k]).op.eval ((C.gates[k]).inputs.map fun i =>
        if i < 7 + k then wval C x i else false) := by
  unfold wval
  rw [wires_eq_wiresPrefix]
  have h1 : (wiresPrefix C.gates (List.ofFn x) C.gates.length).getD (7 + k) false =
      (wiresPrefix C.gates (List.ofFn x) (k + 1)).getD (7 + k) false :=
    wiresPrefix_getD_le C.gates (List.ofFn x) (k + 1) C.gates.length (7 + k) hk (le_refl _) (by simp)
  rw [h1, wiresPrefix_succ C.gates (List.ofFn x) k hk]
  have hlen : (wiresPrefix C.gates (List.ofFn x) k).length = 7 + k := by
    have := wiresPrefix_length C.gates (List.ofFn x) k (Nat.le_of_lt hk)
    simpa using this
  have hlast : (wiresPrefix C.gates (List.ofFn x) k ++
      [(C.gates[k]).op.eval ((C.gates[k]).inputs.map fun i => (wiresPrefix C.gates (List.ofFn x) k).getD i false)]).getD (7 + k) false =
      (C.gates[k]).op.eval ((C.gates[k]).inputs.map fun i => (wiresPrefix C.gates (List.ofFn x) k).getD i false) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
    simp
  rw [hlast]
  congr 1
  apply List.map_congr_left
  intro i _
  by_cases hi : i < 7 + k
  · simp only [hi, ite_true]
    symm
    exact wiresPrefix_getD_le C.gates (List.ofFn x) k C.gates.length i (Nat.le_of_lt hk) (le_refl _) (by simp; omega)
  · simp only [hi, ite_false]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
    rfl

def effRefs (g : Gate) (lim : ℕ) : List ℕ :=
  match g.op, g.inputs with
  | GateOp.and, [a, b] => (if a < lim then [a] else []) ++ (if b < lim then [b] else [])
  | GateOp.and, [a] => if a < lim then [a] else []
  | GateOp.or, [a, b] => (if a < lim then [a] else []) ++ (if b < lim then [b] else [])
  | GateOp.or, [a] => if a < lim then [a] else []
  | GateOp.not, a :: _ => if a < lim then [a] else []
  | _, _ => []

def refs (C : Circuit) (k : ℕ) : List ℕ :=
  match C.gates[k]? with
  | some g => effRefs g (7 + k)
  | none => []

lemma refs_eq_effRefs (C : Circuit) (k : ℕ) (hk : k < C.gates.length) :
    refs C k = effRefs (C.gates[k]) (7 + k) := by
  simp [refs, hk]

lemma effRefs_lt (g : Gate) (lim j : ℕ) (hj : j ∈ effRefs g lim) : j < lim := by
  rcases g with ⟨op, ins⟩
  cases op with
  | and =>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp [effRefs] at hj
    · simp only [effRefs] at hj; split_ifs at hj with ha <;> simp at hj; omega
    · simp only [effRefs, List.mem_append] at hj
      rcases hj with hj | hj <;> (split_ifs at hj with h <;> simp at hj; omega)
    · simp [effRefs] at hj
  | or =>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp [effRefs] at hj
    · simp only [effRefs] at hj; split_ifs at hj with ha <;> simp at hj; omega
    · simp only [effRefs, List.mem_append] at hj
      rcases hj with hj | hj <;> (split_ifs at hj with h <;> simp at hj; omega)
    · simp [effRefs] at hj
  | not =>
    rcases ins with _ | ⟨a, tl⟩
    · simp [effRefs] at hj
    · simp only [effRefs] at hj; split_ifs at hj with ha <;> simp at hj; omega
  | mod m => simp [effRefs] at hj
  | maj => simp [effRefs] at hj

lemma refs_lt (C : Circuit) (k j : ℕ) (hj : j ∈ refs C k) : j < 7 + k := by
  unfold refs at hj
  cases h : C.gates[k]? with
  | none => simp [h] at hj
  | some g => simp [h] at hj; exact effRefs_lt g (7 + k) j hj

lemma effRefs_length_le_two (g : Gate) (lim : ℕ) : (effRefs g lim).length ≤ 2 := by
  rcases g with ⟨op, ins⟩
  cases op with
  | and =>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩ <;> simp only [effRefs]
    · simp
    · split_ifs <;> simp
    · rw [List.length_append]; split_ifs <;> simp
    · simp
  | or =>
    rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩ <;> simp only [effRefs]
    · simp
    · split_ifs <;> simp
    · rw [List.length_append]; split_ifs <;> simp
    · simp
  | not =>
    rcases ins with _ | ⟨a, tl⟩ <;> simp only [effRefs]
    · simp
    · split_ifs <;> simp
  | mod m => simp [effRefs]
  | maj => simp [effRefs]

lemma refs_length_le_two (C : Circuit) (k : ℕ) : (refs C k).length ≤ 2 := by
  unfold refs
  cases C.gates[k]? with
  | none => simp
  | some g => exact effRefs_length_le_two g (7 + k)

lemma gate_eval_congr_effRefs (g : Gate)
    (hF : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lim : ℕ) (v1 v2 : ℕ → Bool)
    (hagree : ∀ j ∈ effRefs g lim, v1 j = v2 j) :
    g.op.eval (g.inputs.map fun i => if i < lim then v1 i else false) =
      g.op.eval (g.inputs.map fun i => if i < lim then v2 i else false) := by
  rcases g with ⟨op, ins⟩
  rcases hF with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · rfl
    · simp only [List.map_cons, List.map_nil, GateOp.eval]
      by_cases ha : a < lim
      · simp [ha, hagree a (by simp [effRefs, ha])]
      · simp [ha]
    · simp only [List.map_cons, List.map_nil, GateOp.eval]
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · simp [ha, hb, hagree a (by simp [effRefs, ha]), hagree b (by simp [effRefs, hb])]
      · simp [ha, hb, hagree a (by simp [effRefs, ha])]
      · simp [ha, hb, hagree b (by simp [effRefs, hb])]
      · simp [ha, hb]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · rfl
    · simp only [List.map_cons, List.map_nil, GateOp.eval]
      by_cases ha : a < lim
      · simp [ha, hagree a (by simp [effRefs, ha])]
      · simp [ha]
    · simp only [List.map_cons, List.map_nil, GateOp.eval]
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · simp [ha, hb, hagree a (by simp [effRefs, ha]), hagree b (by simp [effRefs, hb])]
      · simp [ha, hb, hagree a (by simp [effRefs, ha])]
      · simp [ha, hb, hagree b (by simp [effRefs, hb])]
      · simp [ha, hb]
    · simp at hlen
  · rcases ins with _ | ⟨a, tl⟩
    · rfl
    · simp only [List.map_cons, GateOp.eval, List.headD_cons]
      by_cases ha : a < lim
      · simp [ha, hagree a (by simp [effRefs, ha])]
      · simp [ha]

def isNotGate (C : Circuit) (k : ℕ) : Bool :=
  match C.gates[k]? with
  | some g => match g.op with
    | GateOp.not => decide ((effRefs g (7 + k)).length = 1)
    | _ => false
  | none => false

lemma effRefs_len2_spec (g : Gate)
    (hF : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lim : ℕ) (hlen2 : (effRefs g lim).length = 2) :
    ∃ a b, a < lim ∧ b < lim ∧ g.inputs = [a, b] ∧ effRefs g lim = [a, b] ∧
      (g.op = GateOp.and ∨ g.op = GateOp.or) := by
  rcases g with ⟨op, ins⟩
  rcases hF with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp [effRefs] at hlen2
    · simp only [effRefs] at hlen2; split_ifs at hlen2 <;> simp at hlen2
    · simp only [effRefs] at hlen2
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · exact ⟨a, b, ha, hb, rfl, by simp [effRefs, ha, hb], Or.inl rfl⟩
      · simp [ha, hb] at hlen2
      · simp [ha, hb] at hlen2
      · simp [ha, hb] at hlen2
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp [effRefs] at hlen2
    · simp only [effRefs] at hlen2; split_ifs at hlen2 <;> simp at hlen2
    · simp only [effRefs] at hlen2
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · exact ⟨a, b, ha, hb, rfl, by simp [effRefs, ha, hb], Or.inr rfl⟩
      · simp [ha, hb] at hlen2
      · simp [ha, hb] at hlen2
      · simp [ha, hb] at hlen2
    · simp at hlen
  · rcases ins with _ | ⟨a, tl⟩
    · simp [effRefs] at hlen2
    · simp only [effRefs] at hlen2; split_ifs at hlen2 <;> simp at hlen2

lemma effRefs_len1_spec (g : Gate)
    (hF : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lim : ℕ) (hlen1 : (effRefs g lim).length = 1) :
    ∃ a, a < lim ∧ effRefs g lim = [a] ∧
      ((∀ v : ℕ → Bool, g.op.eval (g.inputs.map fun i => if i < lim then v i else false) = false) ∨
       (∀ v : ℕ → Bool, g.op.eval (g.inputs.map fun i => if i < lim then v i else false) = v a) ∨
       (g.op = GateOp.not ∧ ∀ v : ℕ → Bool, g.op.eval (g.inputs.map fun i => if i < lim then v i else false) = !(v a))) := by
  rcases g with ⟨op, ins⟩
  rcases hF with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp [effRefs] at hlen1
    · simp only [effRefs] at hlen1
      by_cases ha : a < lim
      · exact ⟨a, ha, by simp [effRefs, ha], Or.inr (Or.inl fun v => by simp [GateOp.eval, ha])⟩
      · simp [ha] at hlen1
    · simp only [effRefs] at hlen1
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · simp [ha, hb] at hlen1
      · exact ⟨a, ha, by simp [effRefs, ha, hb], Or.inl fun v => by simp [GateOp.eval, ha, hb]⟩
      · exact ⟨b, hb, by simp [effRefs, ha, hb], Or.inl fun v => by simp [GateOp.eval, ha, hb]⟩
      · simp [ha, hb] at hlen1
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · simp [effRefs] at hlen1
    · simp only [effRefs] at hlen1
      by_cases ha : a < lim
      · exact ⟨a, ha, by simp [effRefs, ha], Or.inr (Or.inl fun v => by simp [GateOp.eval, ha])⟩
      · simp [ha] at hlen1
    · simp only [effRefs] at hlen1
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · simp [ha, hb] at hlen1
      · exact ⟨a, ha, by simp [effRefs, ha, hb], Or.inr (Or.inl fun v => by simp [GateOp.eval, ha, hb])⟩
      · exact ⟨b, hb, by simp [effRefs, ha, hb], Or.inr (Or.inl fun v => by simp [GateOp.eval, ha, hb])⟩
      · simp [ha, hb] at hlen1
    · simp at hlen
  · rcases ins with _ | ⟨a, tl⟩
    · simp [effRefs] at hlen1
    · simp only [effRefs] at hlen1
      by_cases ha : a < lim
      · exact ⟨a, ha, by simp [effRefs, ha], Or.inr (Or.inr ⟨rfl, fun v => by simp [GateOp.eval, ha]⟩)⟩
      · simp [ha] at hlen1

lemma effRefs_len0_const (g : Gate)
    (hF : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lim : ℕ) (hlen0 : (effRefs g lim).length = 0) :
    ∃ b : Bool, ∀ v : ℕ → Bool, g.op.eval (g.inputs.map fun i => if i < lim then v i else false) = b := by
  have hempty : effRefs g lim = [] := List.eq_nil_of_length_eq_zero hlen0
  refine ⟨g.op.eval (g.inputs.map fun i => if i < lim then false else false), fun v => ?_⟩
  exact gate_eval_congr_effRefs g hF lim v (fun _ => false) (by intro j hj; rw [hempty] at hj; simp at hj)

def coneStep (C : Circuit) (k : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if 7 + k ∈ S then S ∪ (refs C k).toFinset else S

def coneAux (C : Circuit) : ℕ → Finset ℕ → Finset ℕ
  | 0, S => S
  | k + 1, S => coneAux C k (coneStep C k S)

def cone (C : Circuit) (target : ℕ) : Finset ℕ :=
  coneAux C C.gates.length {target}

lemma subset_coneStep (C : Circuit) (k : ℕ) (S : Finset ℕ) : S ⊆ coneStep C k S := by
  unfold coneStep; split_ifs <;> simp

lemma subset_coneAux (C : Circuit) (k : ℕ) (S : Finset ℕ) : S ⊆ coneAux C k S := by
  induction k generalizing S with
  | zero => exact Finset.Subset.refl S
  | succ k ih => exact Finset.Subset.trans (subset_coneStep C k S) (ih _)

lemma mem_cone_self (C : Circuit) (target : ℕ) : target ∈ cone C target :=
  subset_coneAux C C.gates.length {target} (Finset.mem_singleton_self target)

lemma coneStep_mono (C : Circuit) (k : ℕ) {S T : Finset ℕ} (h : S ⊆ T) :
    coneStep C k S ⊆ coneStep C k T := by
  intro u hu
  unfold coneStep at hu ⊢
  split_ifs at hu with h1
  · have h2 : 7 + k ∈ T := h h1
    simp only [h2, ite_true, Finset.mem_union] at hu ⊢
    exact hu.imp (fun hx => h hx) id
  · split_ifs
    · exact Finset.mem_union_left _ (h hu)
    · exact h hu

lemma coneAux_mono (C : Circuit) (n : ℕ) {S T : Finset ℕ} (h : S ⊆ T) :
    coneAux C n S ⊆ coneAux C n T := by
  induction n generalizing S T with
  | zero => exact h
  | succ n ih => exact ih (coneStep_mono C n h)

lemma coneAux_fixed (C : Circuit) (n : ℕ) (T : Finset ℕ)
    (hclosed : ∀ k < n, 7 + k ∈ T → (refs C k).toFinset ⊆ T) :
    coneAux C n T = T := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [coneAux]
    have hstep : coneStep C n T = T := by
      unfold coneStep
      split_ifs with h
      · exact Finset.union_eq_left.mpr (hclosed n (Nat.lt_succ_self n) h)
      · rfl
    rw [hstep]
    exact ih (fun k hk => hclosed k (Nat.lt_succ_of_lt hk))

lemma coneAux_no_new_ge (C : Circuit) (k : ℕ) (S : Finset ℕ) (w : ℕ) (hw : 7 + k ≤ w) :
    w ∈ coneAux C k S ↔ w ∈ S := by
  induction k generalizing S with
  | zero => rfl
  | succ k ih =>
    rw [coneAux, ih _ (by omega)]
    unfold coneStep
    split_ifs with h
    · simp only [Finset.mem_union, List.mem_toFinset]
      constructor
      · rintro (h1 | h2)
        · exact h1
        · exact absurd (refs_lt C k w h2) (by omega)
      · exact Or.inl
    · rfl

lemma cone_closed (C : Circuit) (target k j : ℕ) (hk : k < C.gates.length)
    (hmem : 7 + k ∈ cone C target) (hj : j ∈ refs C k) :
    j ∈ cone C target := by
  unfold cone at hmem ⊢
  suffices ∀ n (S : Finset ℕ), k < n → 7 + k ∈ coneAux C n S → j ∈ coneAux C n S from
    this C.gates.length {target} hk hmem
  intro n
  induction n with
  | zero => intro _ h; omega
  | succ n ih =>
    intro S hkn h7
    by_cases heq : k = n
    · subst heq
      rw [coneAux] at h7 ⊢
      have h7' : 7 + k ∈ coneStep C k S := (coneAux_no_new_ge C k (coneStep C k S) (7 + k) (le_refl _)).mp h7
      have h7S : 7 + k ∈ S := by
        unfold coneStep at h7'
        split_ifs at h7' with hS
        · exact hS
        · exact h7'
      apply subset_coneAux
      unfold coneStep
      simp [h7S, hj]
    · exact ih (coneStep C n S) (by omega) h7

lemma cone_sub (C : Circuit) (target w : ℕ) (hw : w ∈ cone C target) :
    cone C w ⊆ cone C target := by
  have h1 := coneAux_mono C C.gates.length (Finset.singleton_subset_iff.mpr hw)
  have h2 : coneAux C C.gates.length (cone C target) = cone C target :=
    coneAux_fixed C C.gates.length (cone C target) (fun k hk h7 j hj =>
      cone_closed C target k j hk h7 (List.mem_toFinset.mp hj))
  exact Finset.Subset.trans h1 (by rw [h2])

lemma coneAux_le (C : Circuit) (n : ℕ) (S : Finset ℕ) (m : ℕ)
    (hS : ∀ w ∈ S, w ≤ m) :
    ∀ w ∈ coneAux C n S, w ≤ m := by
  induction n generalizing S with
  | zero => exact hS
  | succ n ih =>
    apply ih
    intro w hw
    unfold coneStep at hw
    split_ifs at hw with h7
    · simp only [Finset.mem_union, List.mem_toFinset] at hw
      rcases hw with hw | hw
      · exact hS w hw
      · have := hS (7 + n) h7
        have := refs_lt C n w hw
        omega
    · exact hS w hw

lemma cone_le_target (C : Circuit) (target w : ℕ) (hw : w ∈ cone C target) : w ≤ target :=
  coneAux_le C C.gates.length {target} target (by intro u hu; simp at hu; omega) w hw

lemma coneAux_subset_union (C : Circuit) (n : ℕ) (S : Finset ℕ) :
    coneAux C n S ⊆ S ∪ ((Finset.range n).filter (fun k => 7 + k ∈ coneAux C n S)).biUnion (fun k => (refs C k).toFinset) := by
  induction n generalizing S with
  | zero => simp [coneAux]
  | succ n ih =>
    intro w hw
    have hw1 := ih (coneStep C n S) hw
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_range,
      List.mem_toFinset] at hw1 ⊢
    rcases hw1 with hS | ⟨k, ⟨hkn, hkmem⟩, hjk⟩
    · unfold coneStep at hS
      split_ifs at hS with hn
      · simp only [Finset.mem_union, List.mem_toFinset] at hS
        rcases hS with hwS | hjn
        · exact Or.inl hwS
        · right
          refine ⟨n, ⟨Nat.lt_succ_self n, ?_⟩, hjn⟩
          exact subset_coneAux C n (coneStep C n S) (subset_coneStep C n S hn)
      · exact Or.inl hS
    · right
      exact ⟨k, ⟨Nat.lt_succ_of_lt hkn, hkmem⟩, hjk⟩

lemma cone_erase_subset_biUnion (C : Circuit) (target : ℕ) :
    (cone C target).erase target ⊆
      ((Finset.range C.gates.length).filter (fun k => 7 + k ∈ cone C target)).biUnion (fun k => (refs C k).toFinset) := by
  intro w hw
  rw [Finset.mem_erase] at hw
  have h1 := coneAux_subset_union C C.gates.length {target} hw.2
  simp only [Finset.mem_union, Finset.mem_singleton] at h1
  rcases h1 with rfl | h2
  · exact absurd rfl hw.1
  · exact h2

lemma wval_congr_cone (C : Circuit) (hF : FanInTwo C) (target : ℕ) (x y : Fin 7 → Bool)
    (hagree : ∀ i : Fin 7, i.val ∈ cone C target → x i = y i) :
    wval C x target = wval C y target := by
  suffices ∀ w, w ∈ cone C target → wval C x w = wval C y w from this target (mem_cone_self C target)
  intro w
  induction w using Nat.strongRecOn with
  | ind w ih =>
    intro hw
    by_cases hlt : w < 7
    · have hi := hagree ⟨w, hlt⟩ hw
      rw [show w = (⟨w, hlt⟩ : Fin 7).val from rfl, wval_input, wval_input]
      exact hi
    · by_cases hge : 7 + C.gates.length ≤ w
      · rw [wval_oob C x w hge, wval_oob C y w hge]
      · set k := w - 7
        have hk : k < C.gates.length := by omega
        have hw_eq : w = 7 + k := by omega
        rw [hw_eq] at hw ⊢
        rw [wval_gate C x k hk, wval_gate C y k hk]
        apply gate_eval_congr_effRefs (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k)
        intro j hj
        have hj' : j ∈ refs C k := by rw [refs_eq_effRefs C k hk]; exact hj
        exact ih j (by have := refs_lt C k j hj'; omega) (cone_closed C target k j hk hw hj')

def coneIn (C : Circuit) (target : ℕ) : Finset ℕ :=
  (cone C target).filter (· < 7)

def coneGates (C : Circuit) (target : ℕ) : Finset ℕ :=
  (Finset.range C.gates.length).filter (fun k => 7 + k ∈ cone C target)

def coneBin (C : Circuit) (target : ℕ) : Finset ℕ :=
  (coneGates C target).filter (fun k => (refs C k).length = 2)

def coneConst (C : Circuit) (target : ℕ) : Finset ℕ :=
  (coneGates C target).filter (fun k => (refs C k).length = 0)

def coneNot (C : Circuit) (target : ℕ) : Finset ℕ :=
  (coneGates C target).filter (fun k => isNotGate C k = true)

def coneSlots (C : Circuit) (target : ℕ) : ℕ :=
  (coneGates C target).sum (fun k => (refs C k).length)

lemma cone_card_eq (C : Circuit) (target : ℕ) (ht : target < 7 + C.gates.length) :
    (cone C target).card = (coneIn C target).card + (coneGates C target).card := by
  have hdisj : Disjoint (coneIn C target) ((coneGates C target).image (7 + ·)) := by
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    simp only [coneIn, Finset.mem_filter, Finset.mem_image] at hw1 hw2
    rcases hw2 with ⟨k, _, rfl⟩
    omega
  have hunion : cone C target = coneIn C target ∪ (coneGates C target).image (7 + ·) := by
    ext w
    simp only [Finset.mem_union, coneIn, coneGates, Finset.mem_filter, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hw
      by_cases h7 : w < 7
      · exact Or.inl ⟨hw, h7⟩
      · right
        have hlt := cone_le_target C target w hw
        exact ⟨w - 7, ⟨by omega, by rwa [show 7 + (w - 7) = w by omega]⟩, by omega⟩
    · rintro (⟨hw, _⟩ | ⟨k, ⟨_, hw⟩, rfl⟩)
      · exact hw
      · exact hw
  rw [hunion, Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ (fun a b h => by omega)]

lemma coneSlots_eq (C : Circuit) (target : ℕ) :
    coneSlots C target + (coneConst C target).card = (coneGates C target).card + (coneBin C target).card := by
  unfold coneSlots coneConst coneBin
  have hsum : ∀ s : Finset ℕ, (∀ k ∈ s, (refs C k).length ≤ 2) →
      s.sum (fun k => (refs C k).length) + (s.filter (fun k => (refs C k).length = 0)).card =
        s.card + (s.filter (fun k => (refs C k).length = 2)).card := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      have ha2 := hs a (Finset.mem_insert_self a s)
      have ih' := ih (fun k hk => hs k (Finset.mem_insert_of_mem hk))
      rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha,
        Finset.filter_insert, Finset.filter_insert]
      by_cases h0 : (refs C a).length = 0
      · have h2 : (refs C a).length ≠ 2 := by omega
        have hna : a ∉ s.filter (fun k => (refs C k).length = 0) := fun h => ha (Finset.mem_filter.mp h).1
        rw [if_pos h0, if_neg h2, Finset.card_insert_of_notMem hna]
        omega
      · by_cases h2 : (refs C a).length = 2
        · have hna : a ∉ s.filter (fun k => (refs C k).length = 2) := fun h => ha (Finset.mem_filter.mp h).1
          rw [if_neg h0, if_pos h2, Finset.card_insert_of_notMem hna]
          omega
        · have h1 : (refs C a).length = 1 := by omega
          rw [if_neg h0, if_neg h2]
          omega
  exact hsum (coneGates C target) (fun k _ => refs_length_le_two C k)

lemma cone_erase_le_slots (C : Circuit) (target : ℕ) :
    ((cone C target).erase target).card ≤ coneSlots C target := by
  calc ((cone C target).erase target).card
      ≤ ((coneGates C target).biUnion (fun k => (refs C k).toFinset)).card :=
        Finset.card_le_card (cone_erase_subset_biUnion C target)
    _ ≤ (coneGates C target).sum (fun k => (refs C k).toFinset.card) := Finset.card_biUnion_le
    _ ≤ (coneGates C target).sum (fun k => (refs C k).length) :=
        Finset.sum_le_sum (fun k _ => List.toFinset_card_le _)

lemma cone_euler (C : Circuit) (target : ℕ) (ht : target < 7 + C.gates.length) :
    (coneIn C target).card + (coneConst C target).card ≤ (coneBin C target).card + 1 := by
  have h1 := cone_erase_le_slots C target
  have h2 := cone_card_eq C target ht
  have h3 := coneSlots_eq C target
  have hmem := mem_cone_self C target
  have herase : ((cone C target).erase target).card + 1 = (cone C target).card :=
    Finset.card_erase_add_one hmem
  omega

lemma tight_disjoint_refs (C : Circuit) (target : ℕ)
    (htight : ((cone C target).erase target).card = coneSlots C target) :
    (∀ k ∈ coneGates C target, (refs C k).toFinset.card = (refs C k).length) ∧
    (∀ k1 ∈ coneGates C target, ∀ k2 ∈ coneGates C target, k1 ≠ k2 →
      Disjoint (refs C k1).toFinset (refs C k2).toFinset) := by
  have hsub : (cone C target).erase target ⊆ (coneGates C target).biUnion (fun k => (refs C k).toFinset) :=
    cone_erase_subset_biUnion C target
  have hcard1 : ((cone C target).erase target).card ≤ ((coneGates C target).biUnion (fun k => (refs C k).toFinset)).card :=
    Finset.card_le_card hsub
  have hcard2 : ((coneGates C target).biUnion (fun k => (refs C k).toFinset)).card ≤
      (coneGates C target).sum (fun k => (refs C k).toFinset.card) := Finset.card_biUnion_le
  have hcard3 : (coneGates C target).sum (fun k => (refs C k).toFinset.card) ≤
      (coneGates C target).sum (fun k => (refs C k).length) :=
    Finset.sum_le_sum (fun k _ => List.toFinset_card_le _)
  have heq2 : ((coneGates C target).biUnion (fun k => (refs C k).toFinset)).card =
      (coneGates C target).sum (fun k => (refs C k).toFinset.card) := by
    unfold coneSlots at htight; omega
  have heq3 : (coneGates C target).sum (fun k => (refs C k).toFinset.card) =
      (coneGates C target).sum (fun k => (refs C k).length) := by
    unfold coneSlots at htight; omega
  constructor
  · intro k hk
    by_contra hne
    have hlt : (refs C k).toFinset.card < (refs C k).length :=
      lt_of_le_of_ne (List.toFinset_card_le _) hne
    have hsumlt : (coneGates C target).sum (fun j => (refs C j).toFinset.card) <
        (coneGates C target).sum (fun j => (refs C j).length) :=
      Finset.sum_lt_sum (fun j _ => List.toFinset_card_le _) ⟨k, hk, hlt⟩
    omega
  · intro k1 hk1 k2 hk2 hne
    rw [Finset.disjoint_left]
    intro w hw1 hw2
    have hlt : ((coneGates C target).biUnion (fun k => (refs C k).toFinset)).card <
        (coneGates C target).sum (fun k => (refs C k).toFinset.card) := by
      have hk2' : k2 ∈ (coneGates C target).erase k1 := Finset.mem_erase.mpr ⟨hne.symm, hk2⟩
      have hbi : (coneGates C target).biUnion (fun k => (refs C k).toFinset) =
          (refs C k1).toFinset ∪ ((coneGates C target).erase k1).biUnion (fun k => (refs C k).toFinset) := by
        conv_lhs => rw [← Finset.insert_erase hk1]
        rw [Finset.biUnion_insert]
      have hsum : (coneGates C target).sum (fun k => (refs C k).toFinset.card) =
          (refs C k1).toFinset.card + ((coneGates C target).erase k1).sum (fun k => (refs C k).toFinset.card) := by
        conv_lhs => rw [← Finset.insert_erase hk1]
        rw [Finset.sum_insert (Finset.notMem_erase k1 _)]
      rw [hbi, hsum]
      have hinter : w ∈ (refs C k1).toFinset ∩ ((coneGates C target).erase k1).biUnion (fun k => (refs C k).toFinset) :=
        Finset.mem_inter.mpr ⟨hw1, Finset.mem_biUnion.mpr ⟨k2, hk2', hw2⟩⟩
      have hpos : 0 < ((refs C k1).toFinset ∩ ((coneGates C target).erase k1).biUnion (fun k => (refs C k).toFinset)).card :=
        Finset.card_pos.mpr ⟨w, hinter⟩
      have hcu := Finset.card_union_add_card_inter (refs C k1).toFinset
        (((coneGates C target).erase k1).biUnion (fun k => (refs C k).toFinset))
      have hle := Finset.card_biUnion_le (s := (coneGates C target).erase k1) (t := fun k => (refs C k).toFinset)
      omega
    omega

lemma tight_sub_tight (C : Circuit) (target a : ℕ)
    (htight : ((cone C target).erase target).card = coneSlots C target)
    (ha : a ∈ cone C target) :
    ((cone C a).erase a).card = coneSlots C a := by
  have h1 := tight_disjoint_refs C target htight
  have hsubG : coneGates C a ⊆ coneGates C target := by
    intro k hk
    simp only [coneGates, Finset.mem_filter, Finset.mem_range] at hk ⊢
    exact ⟨hk.1, cone_sub C target a ha hk.2⟩
  have hdisj : Set.PairwiseDisjoint (coneGates C a : Set ℕ) (fun k => (refs C k).toFinset) := by
    intro k1 hk1 k2 hk2 hne
    exact h1.2 k1 (hsubG hk1) k2 (hsubG hk2) hne
  have hbi_eq : ((coneGates C a).biUnion (fun k => (refs C k).toFinset)).card = coneSlots C a := by
    rw [Finset.card_biUnion hdisj]
    unfold coneSlots
    apply Finset.sum_congr rfl
    intro k hk
    exact h1.1 k (hsubG hk)
  have hsub2 : ((coneGates C a).biUnion (fun k => (refs C k).toFinset)) ⊆ (cone C a).erase a := by
    intro w hw
    rw [Finset.mem_biUnion] at hw
    rcases hw with ⟨k, hk, hw⟩
    simp only [coneGates, Finset.mem_filter, Finset.mem_range] at hk
    rw [List.mem_toFinset] at hw
    rw [Finset.mem_erase]
    have hlt1 := refs_lt C k w hw
    have hle2 := cone_le_target C a (7 + k) hk.2
    exact ⟨by omega, cone_closed C a k w hk.1 hk.2 hw⟩
  have hge := Finset.card_le_card hsub2
  have hle := cone_erase_le_slots C a
  omega

lemma tight_children_disjoint (C : Circuit) (target k a b : ℕ)
    (htight : ((cone C target).erase target).card = coneSlots C target)
    (hk : k < C.gates.length) (h7k : 7 + k = target)
    (hrefs : refs C k = [a, b]) :
    Disjoint (cone C a) (cone C b) := by
  have h1 := tight_disjoint_refs C target htight
  have hk_in : k ∈ coneGates C target := by
    simp only [coneGates, Finset.mem_filter, Finset.mem_range]
    exact ⟨hk, h7k ▸ mem_cone_self C target⟩
  have hab : a ≠ b := by
    have hc := h1.1 k hk_in
    rw [hrefs] at hc
    intro heq; subst heq; simp at hc
  have ha_mem : a ∈ cone C target := cone_closed C target k a hk (h7k ▸ mem_cone_self C target) (by rw [hrefs]; simp)
  have hb_mem : b ∈ cone C target := cone_closed C target k b hk (h7k ▸ mem_cone_self C target) (by rw [hrefs]; simp)
  rw [Finset.disjoint_left]
  intro w hwa hwb
  have hne : (cone C a ∩ cone C b).Nonempty := ⟨w, Finset.mem_inter.mpr ⟨hwa, hwb⟩⟩
  let m := (cone C a ∩ cone C b).max' hne
  have hm_mem := Finset.max'_mem (cone C a ∩ cone C b) hne
  rw [Finset.mem_inter] at hm_mem
  have hm_a : m ∈ cone C a := hm_mem.1
  have hm_b : m ∈ cone C b := hm_mem.2
  by_cases hma : m = a
  · by_cases hmb : m = b
    · exact hab (hma.symm.trans hmb)
    · have hbi := cone_erase_subset_biUnion C b (Finset.mem_erase.mpr ⟨hmb, hm_b⟩)
      rw [Finset.mem_biUnion] at hbi
      rcases hbi with ⟨k2, hk2, hmk2⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hk2
      have hk2_in : k2 ∈ coneGates C target := by
        simp only [coneGates, Finset.mem_filter, Finset.mem_range]
        exact ⟨hk2.1, cone_sub C target b hb_mem hk2.2⟩
      have hne_k : k ≠ k2 := by
        have hltb := cone_le_target C b (7 + k2) hk2.2
        have hlt2 := refs_lt C k b (by rw [hrefs]; simp)
        omega
      have hdisj := h1.2 k hk_in k2 hk2_in hne_k
      exact Finset.disjoint_left.mp hdisj (by rw [hrefs, hma]; simp) hmk2
  · by_cases hmb : m = b
    · have hbi := cone_erase_subset_biUnion C a (Finset.mem_erase.mpr ⟨hma, hm_a⟩)
      rw [Finset.mem_biUnion] at hbi
      rcases hbi with ⟨k1, hk1, hmk1⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hk1
      have hk1_in : k1 ∈ coneGates C target := by
        simp only [coneGates, Finset.mem_filter, Finset.mem_range]
        exact ⟨hk1.1, cone_sub C target a ha_mem hk1.2⟩
      have hne_k : k ≠ k1 := by
        have hlta := cone_le_target C a (7 + k1) hk1.2
        have hlt1 := refs_lt C k a (by rw [hrefs]; simp)
        omega
      have hdisj := h1.2 k hk_in k1 hk1_in hne_k
      exact Finset.disjoint_left.mp hdisj (by rw [hrefs, hmb]; simp) hmk1
    · have hbi_a := cone_erase_subset_biUnion C a (Finset.mem_erase.mpr ⟨hma, hm_a⟩)
      have hbi_b := cone_erase_subset_biUnion C b (Finset.mem_erase.mpr ⟨hmb, hm_b⟩)
      rw [Finset.mem_biUnion] at hbi_a hbi_b
      rcases hbi_a with ⟨k1, hk1, hmk1⟩
      rcases hbi_b with ⟨k2, hk2, hmk2⟩
      simp only [Finset.mem_filter, Finset.mem_range] at hk1 hk2
      by_cases heqk : k1 = k2
      · subst heqk
        have h7_in : 7 + k1 ∈ cone C a ∩ cone C b := Finset.mem_inter.mpr ⟨hk1.2, hk2.2⟩
        have hle := Finset.le_max' (cone C a ∩ cone C b) (7 + k1) h7_in
        have hlt := refs_lt C k1 m (List.mem_toFinset.mp hmk1)
        omega
      · have hk1_in : k1 ∈ coneGates C target := by
          simp only [coneGates, Finset.mem_filter, Finset.mem_range]
          exact ⟨hk1.1, cone_sub C target a ha_mem hk1.2⟩
        have hk2_in : k2 ∈ coneGates C target := by
          simp only [coneGates, Finset.mem_filter, Finset.mem_range]
          exact ⟨hk2.1, cone_sub C target b hb_mem hk2.2⟩
        exact Finset.disjoint_left.mp (h1.2 k1 hk1_in k2 hk2_in heqk) hmk1 hmk2

lemma xor_inj_bool (a b neg : Bool) (h : (a ^^ neg) = (b ^^ neg)) : a = b := by
  cases a <;> cases b <;> cases neg <;> simp_all

lemma no_read_once_g4 (C : Circuit) (hF : FanInTwo C) (b5 b6 : Bool) :
    ∀ (target : ℕ) (neg : Bool),
      ((cone C target).erase target).card = coneSlots C target →
      (∀ x : Fin 4 → Bool, wval C (embed4 b5 b6 x) target = (g4 x ^^ neg)) →
      False := by
  intro target
  induction target using Nat.strongRecOn with
  | ind target ih =>
    intro neg htight heval
    by_cases hlt7 : target < 7
    · by_cases h0 : target = 0
      · obtain ⟨y, hy⟩ := g4_essential ⟨1, by omega⟩
        have h1 := heval y
        have h2 := heval (Function.update y ⟨1, by omega⟩ (!(y ⟨1, by omega⟩)))
        have hw1 : wval C (embed4 b5 b6 y) 0 = y ⟨0, by omega⟩ := by
          simpa [embed4] using wval_input C (embed4 b5 b6 y) ⟨0, by omega⟩
        have hw2 : wval C (embed4 b5 b6 (Function.update y ⟨1, by omega⟩ (!(y ⟨1, by omega⟩)))) 0 = y ⟨0, by omega⟩ := by
          simpa [embed4] using wval_input C (embed4 b5 b6 (Function.update y ⟨1, by omega⟩ (!(y ⟨1, by omega⟩)))) ⟨0, by omega⟩
        rw [h0, hw1] at h1; rw [h0, hw2] at h2
        exact hy (xor_inj_bool _ _ neg (h1.symm.trans h2))
      · obtain ⟨x, hx⟩ := g4_essential ⟨0, by omega⟩
        have h1 := heval x
        have h2 := heval (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)))
        have hw1 := wval_input C (embed4 b5 b6 x) ⟨target, hlt7⟩
        have hw2 := wval_input C (embed4 b5 b6 (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)))) ⟨target, hlt7⟩
        have hupd : embed4 b5 b6 (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩))) ⟨target, hlt7⟩ =
            embed4 b5 b6 x ⟨target, hlt7⟩ := by
          by_cases h4 : target < 4
          · simp only [embed4, h4, dite_true, Function.update]
            simp [h0]
          · simp [embed4, h4]
        change wval C (embed4 b5 b6 x) target = _ at hw1
        change wval C (embed4 b5 b6 (Function.update x ⟨0, by omega⟩ (!(x ⟨0, by omega⟩)))) target = _ at hw2
        rw [hw1] at h1; rw [hw2, hupd] at h2
        exact hx (xor_inj_bool _ _ neg (h1.symm.trans h2))
    · by_cases hge : 7 + C.gates.length ≤ target
      · obtain ⟨x, y, hxy⟩ := g4_nonconst
        have h1 := heval x; have h2 := heval y
        rw [wval_oob C _ target hge] at h1 h2
        exact hxy (xor_inj_bool _ _ neg (h1.symm.trans h2))
      · set k := target - 7
        have hk : k < C.gates.length := by omega
        have ht_eq : target = 7 + k := by omega
        have hFg := hF (C.gates[k]) (List.getElem_mem hk)
        have hlen := effRefs_length_le_two (C.gates[k]) (7 + k)
        have hlen_cases : (effRefs (C.gates[k]) (7 + k)).length = 0 ∨
            (effRefs (C.gates[k]) (7 + k)).length = 1 ∨
            (effRefs (C.gates[k]) (7 + k)).length = 2 := by omega
        rcases hlen_cases with h0 | h1 | h2
        · obtain ⟨c, hc⟩ := effRefs_len0_const (C.gates[k]) hFg (7 + k) h0
          obtain ⟨x, y, hxy⟩ := g4_nonconst
          have hx := heval x; have hy := heval y
          rw [ht_eq, wval_gate C _ k hk, hc] at hx hy
          exact hxy (xor_inj_bool _ _ neg (hx.symm.trans hy))
        · obtain ⟨a, halt, hrefs, hcase⟩ := effRefs_len1_spec (C.gates[k]) hFg (7 + k) h1
          have ha_mem : a ∈ cone C target :=
            cone_closed C target k a hk (ht_eq ▸ mem_cone_self C target) (by rw [refs_eq_effRefs C k hk, hrefs]; simp)
          have ha_tight := tight_sub_tight C target a htight ha_mem
          rcases hcase with hconst | hcopy | ⟨_, hnot⟩
          · obtain ⟨x, y, hxy⟩ := g4_nonconst
            have hx := heval x; have hy := heval y
            rw [ht_eq, wval_gate C _ k hk, hconst] at hx hy
            exact hxy (xor_inj_bool _ _ neg (hx.symm.trans hy))
          · exact ih a (by omega) neg ha_tight (fun x => by
              have hx := heval x
              rw [ht_eq, wval_gate C _ k hk, hcopy] at hx
              exact hx)
          · exact ih a (by omega) (!neg) ha_tight (fun x => by
              have hx := heval x
              rw [ht_eq, wval_gate C _ k hk, hnot] at hx
              have : ∀ b1 b2 b3 : Bool, (!b1) = (b2 ^^ b3) → b1 = (b2 ^^ (!b3)) := by decide
              exact this _ _ _ hx)
        · obtain ⟨a, b, halt, hblt, hgin, hrefs, hop⟩ := effRefs_len2_spec (C.gates[k]) hFg (7 + k) h2
          have hrefs' : refs C k = [a, b] := by rw [refs_eq_effRefs C k hk]; exact hrefs
          have ha_mem : a ∈ cone C target :=
            cone_closed C target k a hk (ht_eq ▸ mem_cone_self C target) (by rw [hrefs']; simp)
          have hb_mem : b ∈ cone C target :=
            cone_closed C target k b hk (ht_eq ▸ mem_cone_self C target) (by rw [hrefs']; simp)
          have hdisj := tight_children_disjoint C target k a b htight hk ht_eq.symm hrefs'
          let pA : Fin 4 → Bool := fun i => decide (i.val ∈ cone C a)
          have heval_and : (C.gates[k]).op = GateOp.and → ∀ x : Fin 4 → Bool,
              (g4 x ^^ neg) = (wval C (embed4 b5 b6 x) a && wval C (embed4 b5 b6 x) b) := by
            intro hand x
            have hx := heval x
            rw [ht_eq, wval_gate C _ k hk, hgin, hand] at hx
            simp only [List.map_cons, List.map_nil, halt, hblt, ite_true, GateOp.eval,
              List.all_cons, List.all_nil, id_eq, Bool.and_true] at hx
            exact hx.symm
          have heval_or : (C.gates[k]).op = GateOp.or → ∀ x : Fin 4 → Bool,
              (g4 x ^^ neg) = (wval C (embed4 b5 b6 x) a || wval C (embed4 b5 b6 x) b) := by
            intro hor x
            have hx := heval x
            rw [ht_eq, wval_gate C _ k hk, hgin, hor] at hx
            simp only [List.map_cons, List.map_nil, halt, hblt, ite_true, GateOp.eval,
              List.any_cons, List.any_nil, id_eq, Bool.or_false] at hx
            exact hx.symm
          by_cases hT : ∃ i : Fin 4, pA i = true
          · by_cases hF' : ∃ i : Fin 4, pA i = false
            · have hdec := g4_no_decomp neg pA hT hF'
              rcases hop with hand | hor
              · obtain ⟨u, v, hu, hv, huv⟩ := hdec.1
                let uv : Fin 4 → Bool := fun i => if pA i then u i else v i
                have ha_eq : wval C (embed4 b5 b6 uv) a = wval C (embed4 b5 b6 u) a := by
                  apply wval_congr_cone C hF a
                  intro j hj
                  by_cases hj4 : j.val < 4
                  · simp [embed4, hj4, uv, pA, hj]
                  · simp [embed4, hj4]
                have hb_eq : wval C (embed4 b5 b6 uv) b = wval C (embed4 b5 b6 v) b := by
                  apply wval_congr_cone C hF b
                  intro j hj
                  by_cases hj4 : j.val < 4
                  · have hna : j.val ∉ cone C a := fun hja => Finset.disjoint_left.mp hdisj hja hj
                    simp [embed4, hj4, uv, pA, hna]
                  · simp [embed4, hj4]
                have h1 := heval_and hand u
                have h2 := heval_and hand v
                have h3 := heval_and hand uv
                rw [hu] at h1; rw [hv] at h2; rw [huv, ha_eq, hb_eq] at h3
                cases ha : wval C (embed4 b5 b6 u) a <;> cases hb : wval C (embed4 b5 b6 v) b <;>
                  rw [ha] at h1 h3 <;> rw [hb] at h2 h3 <;> simp at h1 h2 h3
              · obtain ⟨u, v, hu, hv, huv⟩ := hdec.2
                let uv : Fin 4 → Bool := fun i => if pA i then u i else v i
                have ha_eq : wval C (embed4 b5 b6 uv) a = wval C (embed4 b5 b6 u) a := by
                  apply wval_congr_cone C hF a
                  intro j hj
                  by_cases hj4 : j.val < 4
                  · simp [embed4, hj4, uv, pA, hj]
                  · simp [embed4, hj4]
                have hb_eq : wval C (embed4 b5 b6 uv) b = wval C (embed4 b5 b6 v) b := by
                  apply wval_congr_cone C hF b
                  intro j hj
                  by_cases hj4 : j.val < 4
                  · have hna : j.val ∉ cone C a := fun hja => Finset.disjoint_left.mp hdisj hja hj
                    simp [embed4, hj4, uv, pA, hna]
                  · simp [embed4, hj4]
                have h1 := heval_or hor u
                have h2 := heval_or hor v
                have h3 := heval_or hor uv
                rw [hu] at h1; rw [hv] at h2; rw [huv, ha_eq, hb_eq] at h3
                cases ha : wval C (embed4 b5 b6 u) a <;> cases hb : wval C (embed4 b5 b6 v) b <;>
                  rw [ha] at h1 h3 <;> rw [hb] at h2 h3 <;> simp at h1 h2 h3
            · have hb_const : ∀ x : Fin 4 → Bool, wval C (embed4 b5 b6 x) b = wval C (embed4 b5 b6 (fun _ => false)) b := by
                intro x
                apply wval_congr_cone C hF b
                intro j hj
                by_cases hj4 : j.val < 4
                · have hp : pA ⟨j.val, hj4⟩ = true := by
                    cases hc : pA ⟨j.val, hj4⟩
                    · exact absurd ⟨⟨j.val, hj4⟩, hc⟩ hF'
                    · rfl
                  have hj_in_a : j.val ∈ cone C a := by simpa [pA] using hp
                  exact absurd hj (Finset.disjoint_left.mp hdisj hj_in_a)
                · simp [embed4, hj4]
              have ha_tight := tight_sub_tight C target a htight ha_mem
              rcases hop with hand | hor
              · cases hc : wval C (embed4 b5 b6 (fun _ => false)) b
                · obtain ⟨x, y, hxy⟩ := g4_nonconst
                  have hx := heval_and hand x; have hy := heval_and hand y
                  rw [hb_const x, hc, Bool.and_false] at hx
                  rw [hb_const y, hc, Bool.and_false] at hy
                  exact hxy (xor_inj_bool _ _ neg (hx.trans hy.symm))
                · exact ih a (by omega) neg ha_tight (fun x => by
                    have hx := heval_and hand x; rw [hb_const x, hc, Bool.and_true] at hx; exact hx.symm)
              · cases hc : wval C (embed4 b5 b6 (fun _ => false)) b
                · exact ih a (by omega) neg ha_tight (fun x => by
                    have hx := heval_or hor x; rw [hb_const x, hc, Bool.or_false] at hx; exact hx.symm)
                · obtain ⟨x, y, hxy⟩ := g4_nonconst
                  have hx := heval_or hor x; have hy := heval_or hor y
                  rw [hb_const x, hc, Bool.or_true] at hx
                  rw [hb_const y, hc, Bool.or_true] at hy
                  exact hxy (xor_inj_bool _ _ neg (hx.trans hy.symm))
          · have ha_const : ∀ x : Fin 4 → Bool, wval C (embed4 b5 b6 x) a = wval C (embed4 b5 b6 (fun _ => false)) a := by
              intro x
              apply wval_congr_cone C hF a
              intro j hj
              by_cases hj4 : j.val < 4
              · exact absurd ⟨⟨j.val, hj4⟩, by simp [pA, hj]⟩ hT
              · simp [embed4, hj4]
            have hb_tight := tight_sub_tight C target b htight hb_mem
            rcases hop with hand | hor
            · cases hc : wval C (embed4 b5 b6 (fun _ => false)) a
              · obtain ⟨x, y, hxy⟩ := g4_nonconst
                have hx := heval_and hand x; have hy := heval_and hand y
                rw [ha_const x, hc, Bool.false_and] at hx
                rw [ha_const y, hc, Bool.false_and] at hy
                exact hxy (xor_inj_bool _ _ neg (hx.trans hy.symm))
              · exact ih b (by omega) neg hb_tight (fun x => by
                  have hx := heval_and hand x; rw [ha_const x, hc, Bool.true_and] at hx; exact hx.symm)
            · cases hc : wval C (embed4 b5 b6 (fun _ => false)) a
              · exact ih b (by omega) neg hb_tight (fun x => by
                  have hx := heval_or hor x; rw [ha_const x, hc, Bool.false_or] at hx; exact hx.symm)
              · obtain ⟨x, y, hxy⟩ := g4_nonconst
                have hx := heval_or hor x; have hy := heval_or hor y
                rw [ha_const x, hc, Bool.true_or] at hx
                rw [ha_const y, hc, Bool.true_or] at hy
                exact hxy (xor_inj_bool _ _ neg (hx.trans hy.symm))

lemma gate_eval_mono (g : Gate)
    (hF : g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2)
    (lim : ℕ) (hnot : ¬ (g.op = GateOp.not ∧ (effRefs g lim).length = 1))
    (v1 v2 : ℕ → Bool)
    (hle : ∀ j ∈ effRefs g lim, v1 j = true → v2 j = true) :
    g.op.eval (g.inputs.map fun i => if i < lim then v1 i else false) = true →
      g.op.eval (g.inputs.map fun i => if i < lim then v2 i else false) = true := by
  rcases g with ⟨op, ins⟩
  rcases hF with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · intro h; exact h
    · simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true]
      by_cases ha : a < lim
      · simp only [ha, ite_true]; exact hle a (by simp [effRefs, ha])
      · simp [ha]
    · simp only [List.map_cons, List.map_nil, GateOp.eval, List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_eq_true]
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · simp only [ha, hb, ite_true]
        rintro ⟨h1, h2⟩
        exact ⟨hle a (by simp [effRefs, ha, hb]) h1, hle b (by simp [effRefs, ha, hb]) h2⟩
      · simp [ha, hb]
      · simp [ha, hb]
      · simp [ha, hb]
    · simp at hlen
  · rcases ins with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · intro h; exact h
    · simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false]
      by_cases ha : a < lim
      · simp only [ha, ite_true]; exact hle a (by simp [effRefs, ha])
      · simp [ha]
    · simp only [List.map_cons, List.map_nil, GateOp.eval, List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_eq_true]
      by_cases ha : a < lim <;> by_cases hb : b < lim
      · simp only [ha, hb, ite_true]
        rintro (h1 | h2)
        · exact Or.inl (hle a (by simp [effRefs, ha, hb]) h1)
        · exact Or.inr (hle b (by simp [effRefs, ha, hb]) h2)
      · simp only [ha, hb, ite_true, ite_false]
        rintro (h1 | h2)
        · exact Or.inl (hle a (by simp [effRefs, ha, hb]) h1)
        · simp at h2
      · simp only [ha, hb, ite_true, ite_false]
        rintro (h1 | h2)
        · simp at h1
        · exact Or.inr (hle b (by simp [effRefs, ha, hb]) h2)
      · simp [ha, hb]
    · simp at hlen
  · rcases ins with _ | ⟨a, tl⟩
    · intro h; exact h
    · by_cases ha : a < lim
      · exfalso; apply hnot; exact ⟨rfl, by simp [effRefs, ha]⟩
      · simp [GateOp.eval, ha]

lemma cone_monotone (C : Circuit) (hF : FanInTwo C) (target : ℕ)
    (hnoNot : coneNot C target = ∅) (x y : Fin 7 → Bool)
    (hle : ∀ i : Fin 7, x i = true → y i = true) :
    wval C x target = true → wval C y target = true := by
  suffices ∀ u, u ∈ cone C target → wval C x u = true → wval C y u = true from
    this target (mem_cone_self C target)
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu hux
    by_cases h7 : u < 7
    · rw [wval_input C x ⟨u, h7⟩] at hux
      rw [wval_input C y ⟨u, h7⟩]
      exact hle ⟨u, h7⟩ hux
    · by_cases hge : 7 + C.gates.length ≤ u
      · rw [wval_oob C x u hge] at hux; simp at hux
      · set k := u - 7
        have hk : k < C.gates.length := by omega
        have hu_eq : u = 7 + k := by omega
        rw [hu_eq] at hu hux ⊢
        rw [wval_gate C x k hk] at hux
        rw [wval_gate C y k hk]
        have hnotk : ¬ ((C.gates[k]).op = GateOp.not ∧ (effRefs (C.gates[k]) (7 + k)).length = 1) := by
          rintro ⟨hop, hlen1⟩
          have hkmem : k ∈ coneNot C target := by
            simp only [coneNot, coneGates, Finset.mem_filter, Finset.mem_range]
            refine ⟨⟨hk, hu⟩, ?_⟩
            unfold isNotGate
            rw [List.getElem?_eq_getElem hk]
            dsimp only
            rw [hop]
            simp [hlen1]
          rw [hnoNot] at hkmem; simp at hkmem
        exact gate_eval_mono (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k) hnotk
          (wval C x) (wval C y)
          (fun j hj => ih j (by have := effRefs_lt _ _ _ hj; omega)
            (cone_closed C target k j hk hu (by rw [refs_eq_effRefs C k hk]; exact hj))) hux

lemma cone_mono_outside_unique_not (C : Circuit) (hF : FanInTwo C) (target v w : ℕ)
    (hv : v < C.gates.length)
    (huniq : ∀ k ∈ coneNot C target, k = v)
    (hvrefs : refs C v = [w])
    (i : Fin 7) (hi_not : i.val ∉ cone C w)
    (x : Fin 7 → Bool) (hxi : x i = false) :
    wval C x target = true → wval C (Function.update x i true) target = true := by
  let y := Function.update x i true
  have hxy_le : ∀ j : Fin 7, x j = true → y j = true := by
    intro j hj
    by_cases hji : j = i
    · subst hji; rw [hxi] at hj; simp at hj
    · simp [y, Function.update, hji, hj]
  have hw_same : wval C x w = wval C y w := by
    apply wval_congr_cone C hF w
    intro j hj
    have hji : j ≠ i := by intro heq; subst heq; exact hi_not hj
    simp [y, Function.update, hji]
  suffices ∀ u, u ∈ cone C target → wval C x u = true → wval C y u = true from
    this target (mem_cone_self C target)
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu hux
    by_cases h7 : u < 7
    · rw [wval_input C x ⟨u, h7⟩] at hux
      rw [wval_input C y ⟨u, h7⟩]
      exact hxy_le ⟨u, h7⟩ hux
    · by_cases hge : 7 + C.gates.length ≤ u
      · rw [wval_oob C x u hge] at hux; simp at hux
      · set k := u - 7
        have hk : k < C.gates.length := by omega
        have hu_eq : u = 7 + k := by omega
        rw [hu_eq] at hu hux ⊢
        by_cases hkv : k = v
        · subst hkv
          rw [wval_gate C x k hk] at hux
          rw [wval_gate C y k hk]
          have hsame : (C.gates[k]).op.eval ((C.gates[k]).inputs.map fun j => if j < 7 + k then wval C x j else false) =
              (C.gates[k]).op.eval ((C.gates[k]).inputs.map fun j => if j < 7 + k then wval C y j else false) := by
            apply gate_eval_congr_effRefs (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k)
            intro j hj
            have hj' : j ∈ refs C k := by rw [refs_eq_effRefs C k hk]; exact hj
            rw [hvrefs] at hj'; simp at hj'; subst hj'
            exact hw_same
          rw [← hsame]; exact hux
        · rw [wval_gate C x k hk] at hux
          rw [wval_gate C y k hk]
          have hnotk : ¬ ((C.gates[k]).op = GateOp.not ∧ (effRefs (C.gates[k]) (7 + k)).length = 1) := by
            rintro ⟨hop, hlen1⟩
            have hkmem : k ∈ coneNot C target := by
              simp only [coneNot, coneGates, Finset.mem_filter, Finset.mem_range]
              refine ⟨⟨hk, hu⟩, ?_⟩
              unfold isNotGate
              rw [List.getElem?_eq_getElem hk]
              dsimp only
              rw [hop]
              simp [hlen1]
            exact hkv (huniq k hkmem)
          exact gate_eval_mono (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k) hnotk
            (wval C x) (wval C y)
            (fun j hj => ih j (by have := effRefs_lt _ _ _ hj; omega)
              (cone_closed C target k j hk hu (by rw [refs_eq_effRefs C k hk]; exact hj))) hux

lemma mono_pure_zeros_ones (C : Circuit) (hF : FanInTwo C) (target : ℕ)
    (ht : target < 7 + C.gates.length)
    (hpure : ∀ k ∈ coneGates C target, (refs C k).length = 2) :
    wval C (fun _ => false) target = false ∧ wval C (fun _ => true) target = true := by
  suffices ∀ u, u ∈ cone C target → wval C (fun _ => false) u = false ∧ wval C (fun _ => true) u = true from
    this target (mem_cone_self C target)
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu
    by_cases h7 : u < 7
    · exact ⟨by simpa using wval_input C (fun _ => false) ⟨u, h7⟩,
             by simpa using wval_input C (fun _ => true) ⟨u, h7⟩⟩
    · have hle := cone_le_target C target u hu
      set k := u - 7
      have hk : k < C.gates.length := by omega
      have hu_eq : u = 7 + k := by omega
      rw [hu_eq] at hu ⊢
      have hk_in : k ∈ coneGates C target := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hu⟩
      have hlen2 : (effRefs (C.gates[k]) (7 + k)).length = 2 := by
        rw [← refs_eq_effRefs C k hk]; exact hpure k hk_in
      obtain ⟨a, b, ha, hb, hgin, hrefs, hop⟩ := effRefs_len2_spec (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k) hlen2
      have hrefs' : refs C k = [a, b] := by rw [refs_eq_effRefs C k hk]; exact hrefs
      have iha := ih a (by omega) (cone_closed C target k a hk hu (by rw [hrefs']; simp))
      have ihb := ih b (by omega) (cone_closed C target k b hk hu (by rw [hrefs']; simp))
      rw [wval_gate C _ k hk, wval_gate C _ k hk, hgin]
      rcases hop with hand | hor
      · simp [hand, ha, hb, GateOp.eval, iha.1, ihb.1, iha.2, ihb.2]
      · simp [hor, ha, hb, GateOp.eval, iha.1, ihb.1, iha.2, ihb.2]

def cprop (C : Circuit) (b5 : Bool) : ℕ → Option Bool
  | 0 => none
  | 1 => none
  | 2 => none
  | 3 => none
  | 4 => some false
  | 5 => some b5
  | 6 => some false
  | u + 7 =>
    match C.gates[u]? with
    | some g =>
      match effRefs g (7 + u) with
      | [a, b] =>
        if ha : a < u + 7 then
          if hb : b < u + 7 then
            match g.op, cprop C b5 a, cprop C b5 b with
            | GateOp.and, some false, _ => some false
            | GateOp.and, _, some false => some false
            | GateOp.and, some true, vb => vb
            | GateOp.and, va, some true => va
            | GateOp.or, some true, _ => some true
            | GateOp.or, _, some true => some true
            | GateOp.or, some false, vb => vb
            | GateOp.or, va, some false => va
            | _, _, _ => none
          else none
        else none
      | _ => none
    | none => none
termination_by u => u

lemma cprop_sound (C : Circuit) (hF : FanInTwo C) (b5 : Bool) (u : ℕ) (val : Bool)
    (h : cprop C b5 u = some val) :
    ∀ x : Fin 4 → Bool, wval C (embed4 b5 false x) u = val := by
  induction u using Nat.strongRecOn generalizing val with
  | ind u ih =>
    intro x
    match u with
    | 0 => simp [cprop] at h
    | 1 => simp [cprop] at h
    | 2 => simp [cprop] at h
    | 3 => simp [cprop] at h
    | 4 =>
      simp [cprop] at h; subst h
      simpa [embed4] using wval_input C (embed4 b5 false x) ⟨4, by decide⟩
    | 5 =>
      simp [cprop] at h; subst h
      simpa [embed4] using wval_input C (embed4 b5 false x) ⟨5, by decide⟩
    | 6 =>
      simp [cprop] at h; subst h
      simpa [embed4] using wval_input C (embed4 b5 false x) ⟨6, by decide⟩
    | k + 7 =>
      rw [cprop] at h
      cases hgk : C.gates[k]? with
      | none => simp [hgk] at h
      | some g =>
        have hk : k < C.gates.length := by
          by_contra hge
          have := List.getElem?_eq_none (by omega : C.gates.length ≤ k)
          rw [this] at hgk; simp at hgk
        have hg_eq : C.gates[k] = g := by
          have := List.getElem?_eq_getElem hk
          rw [hgk] at this; exact Option.some.inj this.symm
        simp only [hgk] at h
        cases hrefs : effRefs g (7 + k) with
        | nil => simp [hrefs] at h
        | cons a tl =>
          cases tl with
          | nil => simp [hrefs] at h
          | cons b tl2 =>
            cases tl2 with
            | cons c tl3 => simp [hrefs] at h
            | nil =>
              have hlen2 : (effRefs g (7 + k)).length = 2 := by rw [hrefs]; rfl
              obtain ⟨a', b', ha', hb', hgin, hrefs', hop⟩ :=
                effRefs_len2_spec g (hg_eq ▸ hF _ (List.getElem_mem hk)) (7 + k) hlen2
              rw [hrefs] at hrefs'
              have ha_eq : a = a' := by injection hrefs'
              have hb_eq : b = b' := by injection hrefs' with _ htl; injection htl
              subst ha_eq; subst hb_eq
              have ha_lt : a < k + 7 := by omega
              have hb_lt : b < k + 7 := by omega
              simp only [hrefs, ha_lt, hb_lt, dite_true] at h
              have hwg := wval_gate C (embed4 b5 false x) k hk
              rw [show 7 + k = k + 7 by omega] at hwg
              rw [hwg, hg_eq, hgin]
              rcases hop with hand | hor
              · simp only [hand, List.map_cons, List.map_nil, ha_lt, hb_lt, ite_true, GateOp.eval,
                  List.all_cons, List.all_nil, id_eq, Bool.and_true]
                simp only [hand] at h
                cases ca : cprop C b5 a with
                | none =>
                  cases cb : cprop C b5 b with
                  | none => simp [ca, cb] at h
                  | some vb =>
                    cases vb
                    · simp [ca, cb] at h; subst h
                      rw [ih b hb_lt false cb x, Bool.and_false]
                    · simp [ca, cb] at h
                | some va =>
                  cases va
                  · simp [ca] at h; subst h
                    rw [ih a ha_lt false ca x, Bool.false_and]
                  · cases cb : cprop C b5 b with
                    | none => simp [ca, cb] at h
                    | some vb =>
                      cases vb
                      · simp [ca, cb] at h; subst h
                        rw [ih a ha_lt true ca x, ih b hb_lt false cb x, Bool.true_and]
                      · simp [ca, cb] at h; subst h
                        rw [ih a ha_lt true ca x, ih b hb_lt true cb x, Bool.true_and]
              · simp only [hor, List.map_cons, List.map_nil, ha_lt, hb_lt, ite_true, GateOp.eval,
                  List.any_cons, List.any_nil, id_eq, Bool.or_false]
                simp only [hor] at h
                cases ca : cprop C b5 a with
                | none =>
                  cases cb : cprop C b5 b with
                  | none => simp [ca, cb] at h
                  | some vb =>
                    cases vb
                    · simp [ca, cb] at h
                    · simp [ca, cb] at h; subst h
                      rw [ih b hb_lt true cb x, Bool.or_true]
                | some va =>
                  cases va
                  · cases cb : cprop C b5 b with
                    | none => simp [ca, cb] at h
                    | some vb =>
                      cases vb
                      · simp [ca, cb] at h; subst h
                        rw [ih a ha_lt false ca x, ih b hb_lt false cb x, Bool.false_or]
                      · simp [ca, cb] at h; subst h
                        rw [ih a ha_lt false ca x, ih b hb_lt true cb x, Bool.false_or]
                  · simp [ca] at h; subst h
                    rw [ih a ha_lt true ca x, Bool.true_or]

def simpGate (C : Circuit) (b5 : Bool) (k : ℕ) (g : Gate) : Gate :=
  match cprop C b5 (k + 7) with
  | some true => ⟨GateOp.and, []⟩
  | some false => ⟨GateOp.or, []⟩
  | none =>
    match effRefs g (7 + k) with
    | [a, b] =>
      match cprop C b5 a, cprop C b5 b with
      | some _, none => ⟨GateOp.or, [b]⟩
      | none, some _ => ⟨GateOp.or, [a]⟩
      | _, _ => g
    | _ => g

def simpCircuit (C : Circuit) (b5 : Bool) : Circuit :=
  { gates := C.gates.mapIdx (simpGate C b5), output := C.output }

lemma simpCircuit_len (C : Circuit) (b5 : Bool) :
    (simpCircuit C b5).gates.length = C.gates.length := by
  simp [simpCircuit]

lemma simpCircuit_fanInTwo (C : Circuit) (hF : FanInTwo C) (b5 : Bool) :
    FanInTwo (simpCircuit C b5) := by
  intro g hg
  simp only [simpCircuit, List.mem_iff_getElem] at hg
  rcases hg with ⟨k, hk, rfl⟩
  simp only [List.length_mapIdx] at hk
  simp only [List.getElem_mapIdx]
  unfold simpGate
  cases cprop C b5 (k + 7) with
  | some v => cases v <;> (dsimp only; exact ⟨by simp, by decide⟩)
  | none =>
    dsimp only
    cases effRefs (C.gates[k]) (7 + k) with
    | nil => exact hF _ (List.getElem_mem hk)
    | cons a tl =>
      cases tl with
      | nil => exact hF _ (List.getElem_mem hk)
      | cons b tl2 =>
        cases tl2 with
        | cons c tl3 => exact hF _ (List.getElem_mem hk)
        | nil =>
          dsimp only
          cases cprop C b5 a <;> cases cprop C b5 b <;> dsimp only
          · exact hF _ (List.getElem_mem hk)
          · exact ⟨by simp, by simp⟩
          · exact ⟨by simp, by simp⟩
          · exact hF _ (List.getElem_mem hk)

lemma simpCircuit_wval (C : Circuit) (hF : FanInTwo C) (b5 : Bool) (x : Fin 4 → Bool) (u : ℕ) :
    wval (simpCircuit C b5) (embed4 b5 false x) u = wval C (embed4 b5 false x) u := by
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases h7 : u < 7
    · rw [wval_input _ _ ⟨u, h7⟩, wval_input _ _ ⟨u, h7⟩]
    · by_cases hge : 7 + C.gates.length ≤ u
      · rw [wval_oob (simpCircuit C b5) _ u (by rw [simpCircuit_len]; exact hge), wval_oob C _ u hge]
      · set k := u - 7
        have hk : k < C.gates.length := by omega
        have hk' : k < (simpCircuit C b5).gates.length := by rw [simpCircuit_len]; exact hk
        have hu_eq : u = 7 + k := by omega
        rw [hu_eq]
        rw [wval_gate (simpCircuit C b5) _ k hk', wval_gate C _ k hk]
        have hg' : (simpCircuit C b5).gates[k] = simpGate C b5 k (C.gates[k]) := by
          simp [simpCircuit]
        rw [hg']
        unfold simpGate
        cases hc : cprop C b5 (k + 7) with
        | some v =>
          have hsound := cprop_sound C hF b5 (k + 7) v hc x
          rw [show k + 7 = 7 + k by omega] at hsound
          rw [wval_gate C _ k hk] at hsound
          rw [hsound]
          cases v <;> rfl
        | none =>
          dsimp only
          cases hrefs : effRefs (C.gates[k]) (7 + k) with
          | nil =>
            dsimp only
            apply gate_eval_congr_effRefs (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k)
            intro j hj; rw [hrefs] at hj; simp at hj
          | cons a tl =>
            cases tl with
            | nil =>
              dsimp only
              apply gate_eval_congr_effRefs (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k)
              intro j hj; exact ih j (by have := effRefs_lt _ _ _ hj; omega)
            | cons b tl2 =>
              cases tl2 with
              | cons c tl3 =>
                dsimp only
                apply gate_eval_congr_effRefs (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k)
                intro j hj; exact ih j (by have := effRefs_lt _ _ _ hj; omega)
              | nil =>
                dsimp only
                have hlen2 : (effRefs (C.gates[k]) (7 + k)).length = 2 := by rw [hrefs]; rfl
                obtain ⟨a', b', ha', hb', hgin, hrefs', hop⟩ :=
                  effRefs_len2_spec (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k) hlen2
                rw [hrefs] at hrefs'
                have ha_eq : a = a' := by injection hrefs'
                have hb_eq : b = b' := by injection hrefs' with _ htl; injection htl
                subst ha_eq; subst hb_eq
                cases ca : cprop C b5 a with
                | none =>
                  cases cb : cprop C b5 b with
                  | none =>
                    dsimp only
                    apply gate_eval_congr_effRefs (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k)
                    intro j hj; exact ih j (by have := effRefs_lt _ _ _ hj; omega)
                  | some vb =>
                    dsimp only
                    have hsound_b := cprop_sound C hF b5 b vb cb x
                    have hc_unfold : cprop C b5 (k + 7) = none := hc
                    rw [cprop] at hc_unfold
                    have hgk : C.gates[k]? = some (C.gates[k]) := List.getElem?_eq_getElem hk
                    have ha_lt : a < k + 7 := by omega
                    have hb_lt : b < k + 7 := by omega
                    simp only [hgk, hrefs, ha_lt, hb_lt, dite_true, ca, cb] at hc_unfold
                    simp only [List.map_cons, List.map_nil, ha', hb', ite_true, GateOp.eval,
                      List.any_cons, List.any_nil, id_eq, Bool.or_false, hgin]
                    rw [ih a (by omega)]
                    rcases hop with hand | hor
                    · rw [hand] at hc_unfold ⊢
                      cases vb
                      · simp at hc_unfold
                      · simp [GateOp.eval, hsound_b]
                    · rw [hor] at hc_unfold ⊢
                      cases vb
                      · simp [GateOp.eval, hsound_b]
                      · simp at hc_unfold
                | some va =>
                  cases cb : cprop C b5 b with
                  | none =>
                    dsimp only
                    have hsound_a := cprop_sound C hF b5 a va ca x
                    have hc_unfold : cprop C b5 (k + 7) = none := hc
                    rw [cprop] at hc_unfold
                    have hgk : C.gates[k]? = some (C.gates[k]) := List.getElem?_eq_getElem hk
                    have ha_lt : a < k + 7 := by omega
                    have hb_lt : b < k + 7 := by omega
                    simp only [hgk, hrefs, ha_lt, hb_lt, dite_true, ca, cb] at hc_unfold
                    simp only [List.map_cons, List.map_nil, ha', hb', ite_true, GateOp.eval,
                      List.any_cons, List.any_nil, id_eq, Bool.or_false, hgin]
                    rw [ih b (by omega)]
                    rcases hop with hand | hor
                    · rw [hand] at hc_unfold ⊢
                      cases va
                      · simp at hc_unfold
                      · simp [GateOp.eval, hsound_a]
                    · rw [hor] at hc_unfold ⊢
                      cases va
                      · simp [GateOp.eval, hsound_a]
                      · simp at hc_unfold
                  | some vb =>
                    exfalso
                    have hc_unfold : cprop C b5 (k + 7) = none := hc
                    rw [cprop] at hc_unfold
                    have hgk : C.gates[k]? = some (C.gates[k]) := List.getElem?_eq_getElem hk
                    have ha_lt : a < k + 7 := by omega
                    have hb_lt : b < k + 7 := by omega
                    simp only [hgk, hrefs, ha_lt, hb_lt, dite_true, ca, cb] at hc_unfold
                    rcases hop with hand | hor
                    · rw [hand] at hc_unfold; cases va <;> cases vb <;> simp at hc_unfold
                    · rw [hor] at hc_unfold; cases va <;> cases vb <;> simp at hc_unfold

lemma simpCircuit_refs_pure (C : Circuit) (hF : FanInTwo C) (b5 : Bool) (k : ℕ)
    (hk : k < C.gates.length) (hlen2 : (refs C k).length = 2) :
    (∀ j ∈ refs (simpCircuit C b5) k, j ∈ refs C k ∧ cprop C b5 j = none) ∧
    ((∃ j ∈ refs C k, (cprop C b5 j).isSome = true) → (refs (simpCircuit C b5) k).length ≤ 1) := by
  have hlen2' : (effRefs (C.gates[k]) (7 + k)).length = 2 := by
    rw [← refs_eq_effRefs C k hk]; exact hlen2
  obtain ⟨a, b, ha, hb, hgin, hrefs, hop⟩ := effRefs_len2_spec (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k) hlen2'
  have hrefs' : refs C k = [a, b] := by rw [refs_eq_effRefs C k hk]; exact hrefs
  have hk' : k < (simpCircuit C b5).gates.length := by rw [simpCircuit_len]; exact hk
  have hg' : (simpCircuit C b5).gates[k] = simpGate C b5 k (C.gates[k]) := by simp [simpCircuit]
  have hrefs_simp : refs (simpCircuit C b5) k = effRefs (simpGate C b5 k (C.gates[k])) (7 + k) := by
    rw [refs_eq_effRefs (simpCircuit C b5) k hk', hg']
  rw [hrefs_simp]
  unfold simpGate
  cases hc : cprop C b5 (k + 7) with
  | some v =>
    cases v <;> (dsimp only; exact ⟨fun j hj => by simp [effRefs] at hj, fun _ => by simp [effRefs]⟩)
  | none =>
    dsimp only
    rw [hrefs]
    dsimp only
    cases ca : cprop C b5 a with
    | none =>
      cases cb : cprop C b5 b with
      | none =>
        dsimp only
        refine ⟨?_, ?_⟩
        · intro j hj
          rw [hrefs] at hj; rw [hrefs']
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj ⊢
          rcases hj with rfl | rfl
          · exact ⟨Or.inl rfl, ca⟩
          · exact ⟨Or.inr rfl, cb⟩
        · rintro ⟨j, hj, hsome⟩
          rw [hrefs'] at hj
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
          rcases hj with rfl | rfl
          · rw [ca] at hsome; simp at hsome
          · rw [cb] at hsome; simp at hsome
      | some vb =>
        dsimp only
        refine ⟨fun j hj => ?_, fun _ => by simp [effRefs, ha]⟩
        simp only [effRefs, ha, ite_true, List.mem_singleton] at hj
        rw [hj]
        exact ⟨by rw [hrefs']; simp, ca⟩
    | some va =>
      cases cb : cprop C b5 b with
      | none =>
        dsimp only
        refine ⟨fun j hj => ?_, fun _ => by simp [effRefs, hb]⟩
        simp only [effRefs, hb, ite_true, List.mem_singleton] at hj
        rw [hj]
        exact ⟨by rw [hrefs']; simp, cb⟩
      | some vb =>
        exfalso
        have hc_unfold : cprop C b5 (k + 7) = none := hc
        rw [cprop] at hc_unfold
        have hgk : C.gates[k]? = some (C.gates[k]) := List.getElem?_eq_getElem hk
        have ha_lt : a < k + 7 := by omega
        have hb_lt : b < k + 7 := by omega
        simp only [hgk, hrefs, ha_lt, hb_lt, dite_true, ca, cb] at hc_unfold
        rcases hop with hand | hor
        · rw [hand] at hc_unfold; cases va <;> cases vb <;> simp at hc_unfold
        · rw [hor] at hc_unfold; cases va <;> cases vb <;> simp at hc_unfold

lemma simpCircuit_cone_sub (C : Circuit) (hF : FanInTwo C) (b5 : Bool) (target : ℕ)
    (hpure : ∀ k ∈ coneGates C target, (refs C k).length = 2) :
    cone (simpCircuit C b5) target ⊆ cone C target ∧
    (∀ w ∈ (cone (simpCircuit C b5) target).erase target, cprop C b5 w = none) := by
  have hclosed : ∀ k < (simpCircuit C b5).gates.length, 7 + k ∈ cone C target →
      (refs (simpCircuit C b5) k).toFinset ⊆ cone C target := by
    intro k hk h7 j hj
    rw [simpCircuit_len] at hk
    have hk_in : k ∈ coneGates C target := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, h7⟩
    have hsub := (simpCircuit_refs_pure C hF b5 k hk (hpure k hk_in)).1 j (List.mem_toFinset.mp hj)
    exact cone_closed C target k j hk h7 hsub.1
  have hcone_sub : cone (simpCircuit C b5) target ⊆ cone C target := by
    have h1 := coneAux_mono (simpCircuit C b5) (simpCircuit C b5).gates.length
      (Finset.singleton_subset_iff.mpr (mem_cone_self C target))
    have h2 : coneAux (simpCircuit C b5) (simpCircuit C b5).gates.length (cone C target) = cone C target :=
      coneAux_fixed (simpCircuit C b5) (simpCircuit C b5).gates.length (cone C target) hclosed
    exact Finset.Subset.trans h1 (by rw [h2])
  refine ⟨hcone_sub, ?_⟩
  intro w hw
  have hbi := cone_erase_subset_biUnion (simpCircuit C b5) target hw
  rw [Finset.mem_biUnion] at hbi
  rcases hbi with ⟨k, hk, hwk⟩
  simp only [Finset.mem_filter, Finset.mem_range] at hk
  rw [simpCircuit_len] at hk
  have hk_in : k ∈ coneGates C target := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1, hcone_sub hk.2⟩
  exact ((simpCircuit_refs_pure C hF b5 k hk.1 (hpure k hk_in)).1 w (List.mem_toFinset.mp hwk)).2

lemma wval_swap_sym (C : Circuit) (hF : FanInTwo C) (target k0 : ℕ) (a b : Fin 7)
    (ht7 : 7 ≤ target) (ht_lt : target < 7 + C.gates.length)
    (hk0 : k0 < C.gates.length) (hab : a ≠ b)
    (hpure : ∀ k ∈ coneGates C target, (refs C k).length = 2)
    (hrefs0 : refs C k0 = [a.val, b.val])
    (hother : ∀ k ∈ coneGates C target, k ≠ k0 → a.val ∉ refs C k ∧ b.val ∉ refs C k)
    (x : Fin 7 → Bool) :
    wval C (Function.update (Function.update x a (x b)) b (x a)) target = wval C x target := by
  let y := Function.update (Function.update x a (x b)) b (x a)
  have hya : y a = x b := by
    simp only [y, Function.update]
    simp [hab]
  have hyb : y b = x a := by
    simp only [y, Function.update]
    simp
  have hy_other : ∀ i : Fin 7, i ≠ a → i ≠ b → y i = x i := by
    intro i hia hib
    simp only [y, Function.update]
    simp [hia, hib]
  suffices ∀ u, u ∈ cone C target → u ≠ a.val → u ≠ b.val → wval C y u = wval C x u from
    this target (mem_cone_self C target) (by omega) (by omega)
  intro u
  induction u using Nat.strongRecOn with
  | ind u ih =>
    intro hu hua hub
    by_cases h7 : u < 7
    · rw [wval_input C y ⟨u, h7⟩, wval_input C x ⟨u, h7⟩]
      exact hy_other ⟨u, h7⟩ (fun h => hua (congrArg Fin.val h)) (fun h => hub (congrArg Fin.val h))
    · have hle := cone_le_target C target u hu
      set k := u - 7
      have hk : k < C.gates.length := by omega
      have hu_eq : u = 7 + k := by omega
      rw [hu_eq] at hu ⊢
      have hk_in : k ∈ coneGates C target := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hu⟩
      have hlen2 : (effRefs (C.gates[k]) (7 + k)).length = 2 := by
        rw [← refs_eq_effRefs C k hk]; exact hpure k hk_in
      obtain ⟨p, q, hp, hq, hgin, hrefs, hop⟩ := effRefs_len2_spec (C.gates[k]) (hF _ (List.getElem_mem hk)) (7 + k) hlen2
      have hrefs' : refs C k = [p, q] := by rw [refs_eq_effRefs C k hk]; exact hrefs
      rw [wval_gate C y k hk, wval_gate C x k hk, hgin]
      by_cases hkk0 : k = k0
      · subst hkk0
        rw [hrefs0] at hrefs'
        have hp_eq : p = a.val := by
          have : a.val = p := by injection hrefs'
          exact this.symm
        have hq_eq : q = b.val := by
          have : [b.val] = [q] := by injection hrefs'
          have : b.val = q := by injection this
          exact this.symm
        subst hp_eq; subst hq_eq
        rcases hop with hand | hor
        · simp only [hand, List.map_cons, List.map_nil, hp, hq, ite_true, GateOp.eval,
            List.all_cons, List.all_nil, id_eq, Bool.and_true]
          rw [wval_input C y a, wval_input C y b, wval_input C x a, wval_input C x b, hya, hyb]
          exact Bool.and_comm _ _
        · simp only [hor, List.map_cons, List.map_nil, hp, hq, ite_true, GateOp.eval,
            List.any_cons, List.any_nil, id_eq, Bool.or_false]
          rw [wval_input C y a, wval_input C y b, wval_input C x a, wval_input C x b, hya, hyb]
          exact Bool.or_comm _ _
      · have hnot := hother k hk_in hkk0
        have hp_ne_a : p ≠ a.val := fun heq => hnot.1 (by rw [hrefs', heq]; simp)
        have hp_ne_b : p ≠ b.val := fun heq => hnot.2 (by rw [hrefs', heq]; simp)
        have hq_ne_a : q ≠ a.val := fun heq => hnot.1 (by rw [hrefs', heq]; simp)
        have hq_ne_b : q ≠ b.val := fun heq => hnot.2 (by rw [hrefs', heq]; simp)
        have ihp := ih p (by omega) (cone_closed C target k p hk hu (by rw [hrefs']; simp)) hp_ne_a hp_ne_b
        have ihq := ih q (by omega) (cone_closed C target k q hk hu (by rw [hrefs']; simp)) hq_ne_a hq_ne_b
        rcases hop with hand | hor
        · simp [hand, hp, hq, GateOp.eval, ihp, ihq]
        · simp [hor, hp, hq, GateOp.eval, ihp, ihq]

lemma no_seven_gate_mono_g7 (C : Circuit) (hF : FanInTwo C) (w : ℕ)
    (hw_lt : w < 7 + C.gates.length)
    (hcard7 : (coneGates C w).card = 7)
    (hpure : ∀ k ∈ coneGates C w, (refs C k).length = 2)
    (heval : ∀ x : Fin 7 → Bool, wval C x w = g7 x) :
    False := by

  have hin_all : ∀ i : Fin 7, i.val ∈ cone C w := by
    intro i
    by_contra hnot
    obtain ⟨x, hxi, hfx, hfux⟩ := f7_strict_antimono i
    have hsame : wval C x w = wval C (Function.update x i true) w := by
      apply wval_congr_cone C hF w
      intro j hj
      have hji : j ≠ i := fun heq => hnot (heq ▸ hj)
      simp [Function.update, hji]
    rw [heval x, heval (Function.update x i true)] at hsame
    rw [f7_eq_not_g7] at hfx hfux
    cases hgx : g7 x <;> rw [hgx] at hfx hsame <;> rw [← hsame] at hfux <;> simp at hfx hfux
  have hw_ge7 : 7 ≤ w := by
    by_contra hlt7
    obtain ⟨x, _, hfx, hfux⟩ := f7_strict_antimono (if w = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    set i : Fin 7 := if w = 0 then ⟨1, by decide⟩ else ⟨0, by decide⟩
    have hne : (⟨w, by omega⟩ : Fin 7) ≠ i := by
      intro heq
      have hval := congrArg Fin.val heq
      by_cases h0 : w = 0 <;> simp [i, h0] at hval
    have h1 := heval x
    have h2 := heval (Function.update x i true)
    have hw1 : wval C x w = x ⟨w, by omega⟩ := wval_input C x ⟨w, by omega⟩
    have hw2 : wval C (Function.update x i true) w = x ⟨w, by omega⟩ := by
      have := wval_input C (Function.update x i true) ⟨w, by omega⟩
      simpa [Function.update, hne] using this
    rw [hw1] at h1; rw [hw2] at h2
    rw [f7_eq_not_g7] at hfx hfux
    cases hgx : g7 x <;> rw [hgx] at hfx h1 <;> rw [h1] at h2 <;> rw [← h2] at hfux <;> simp at hfx hfux

  have h5_er : 5 ∈ (cone C w).erase w := Finset.mem_erase.mpr ⟨by omega, hin_all ⟨5, by decide⟩⟩
  have h5_bi := cone_erase_subset_biUnion C w h5_er
  rw [Finset.mem_biUnion] at h5_bi
  rcases h5_bi with ⟨k5, hk5_mem, h5_in_k5⟩
  have hk5_in : k5 ∈ coneGates C w := hk5_mem
  have hk5_lt : k5 < C.gates.length := (Finset.mem_range.mp (Finset.mem_filter.mp hk5_in).1)
  rw [List.mem_toFinset] at h5_in_k5

  let b5 : Bool := match (C.gates[k5]).op with | GateOp.or => true | _ => false
  have hk5_const : (cprop C b5 (k5 + 7)).isSome = true := by
    have hlen2 : (effRefs (C.gates[k5]) (7 + k5)).length = 2 := by
      rw [← refs_eq_effRefs C k5 hk5_lt]; exact hpure k5 hk5_in
    obtain ⟨a, b, ha, hb, _, hrefs, hop⟩ := effRefs_len2_spec (C.gates[k5]) (hF _ (List.getElem_mem hk5_lt)) (7 + k5) hlen2
    rw [refs_eq_effRefs C k5 hk5_lt, hrefs] at h5_in_k5
    rw [cprop]
    have hgk5 : C.gates[k5]? = some (C.gates[k5]) := List.getElem?_eq_getElem hk5_lt
    have ha_lt : a < k5 + 7 := by omega
    have hb_lt : b < k5 + 7 := by omega
    simp only [hgk5, hrefs, ha_lt, hb_lt, dite_true]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h5_in_k5
    rcases hop with hand | hor
    · have hb5_eq : b5 = false := by simp [b5, hand]
      rw [hand]
      rcases h5_in_k5 with rfl | rfl
      · simp [cprop, hb5_eq]
      · cases ca : cprop C b5 a with
        | none => simp [cprop, hb5_eq, ca]
        | some va => cases va <;> simp [cprop, hb5_eq, ca]
    · have hb5_eq : b5 = true := by simp [b5, hor]
      rw [hor]
      rcases h5_in_k5 with rfl | rfl
      · simp [cprop, hb5_eq]
      · cases ca : cprop C b5 a with
        | none => simp [cprop, hb5_eq, ca]
        | some va => cases va <;> simp [cprop, hb5_eq, ca]

  let C_in : Finset ℕ := {4, 5, 6}
  let C_g : Finset ℕ := (coneGates C w).filter (fun k => (cprop C b5 (k + 7)).isSome = true)
  let C_wires : Finset ℕ := C_in ∪ C_g.image (7 + ·)
  let D : Finset ℕ := (coneGates C w).filter (fun k => ∃ j ∈ refs C k, j ∈ C_wires)

  have hCw_isSome : ∀ u ∈ C_wires, (cprop C b5 u).isSome = true := by
    intro u hu
    simp only [C_wires, C_in, C_g, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      Finset.mem_image, Finset.mem_filter] at hu
    rcases hu with (rfl | rfl | rfl) | ⟨k, ⟨_, hk_some⟩, rfl⟩
    · simp [cprop]
    · simp [cprop]
    · simp [cprop]
    · rwa [show 7 + k = k + 7 by omega]
  have hisSome_in_Cw : ∀ u ∈ cone C w, (cprop C b5 u).isSome = true → u ∈ C_wires := by
    intro u hu hsome
    by_cases h7 : u < 7
    · match u with
      | 0 => simp [cprop] at hsome
      | 1 => simp [cprop] at hsome
      | 2 => simp [cprop] at hsome
      | 3 => simp [cprop] at hsome
      | 4 => simp [C_wires, C_in]
      | 5 => simp [C_wires, C_in]
      | 6 => simp [C_wires, C_in]
    · have hle := cone_le_target C w u hu
      set k := u - 7
      have hk : k < C.gates.length := by omega
      have hu_eq : u = 7 + k := by omega
      simp only [C_wires, Finset.mem_union, Finset.mem_image, C_g, Finset.mem_filter, coneGates, Finset.mem_range]
      right
      refine ⟨k, ⟨⟨hk, hu_eq ▸ hu⟩, ?_⟩, hu_eq.symm⟩
      rwa [show k + 7 = u by omega]

  have hD_le_3 : D.card ≤ 3 := by
    let C' := simpCircuit C b5
    have hF' := simpCircuit_fanInTwo C hF b5
    have hsub_cone := simpCircuit_cone_sub C hF b5 w hpure
    have hw_lt' : w < 7 + C'.gates.length := by rw [simpCircuit_len]; exact hw_lt
    have heval' : ∀ x : Fin 4 → Bool, wval C' (embed4 b5 false x) w = g4 x := by
      intro x
      rw [simpCircuit_wval C hF b5 x w, heval, g7_embed4]

    have hconeIn_eq : coneIn C' w = Finset.range 4 := by
      ext u
      simp only [coneIn, Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hu, hu7⟩
        by_contra hge4
        have hu_ne : u ≠ w := by omega
        have hnone := hsub_cone.2 u (Finset.mem_erase.mpr ⟨hu_ne, hu⟩)
        have h456 : u = 4 ∨ u = 5 ∨ u = 6 := by omega
        rcases h456 with rfl | rfl | rfl <;> simp [cprop] at hnone
      · intro hu4
        refine ⟨?_, by omega⟩
        by_contra hnot
        obtain ⟨x, hx⟩ := g4_essential ⟨u, hu4⟩
        have hsame : wval C' (embed4 b5 false x) w = wval C' (embed4 b5 false (Function.update x ⟨u, hu4⟩ (!(x ⟨u, hu4⟩)))) w := by
          apply wval_congr_cone C' hF' w
          intro j hj
          by_cases hj4 : j.val < 4
          · simp only [embed4, hj4, dite_true, Function.update]
            have hne : (⟨j.val, hj4⟩ : Fin 4) ≠ ⟨u, hu4⟩ := by
              intro heq; apply hnot
              have hval : j.val = u := congrArg Fin.val heq
              rwa [← hval]
            simp [hne]
          · simp [embed4, hj4]
        rw [heval' x, heval' _] at hsame
        exact hx hsame
    have hin_card : (coneIn C' w).card = 4 := by rw [hconeIn_eq]; decide
    have heuler := cone_euler C' w hw_lt'

    have hbin_ge4 : 4 ≤ (coneBin C' w).card := by
      by_contra hlt4
      have hbin3 : (coneBin C' w).card = 3 := by omega
      have hconst0 : (coneConst C' w).card = 0 := by omega
      have hcard_eq := cone_card_eq C' w hw_lt'
      have hslots_eq := coneSlots_eq C' w
      have herase := Finset.card_erase_add_one (mem_cone_self C' w)
      have htight : ((cone C' w).erase w).card = coneSlots C' w := by omega
      exact no_read_once_g4 C' hF' b5 false w false htight (fun x => by simpa using heval' x)

    have hbin_sub : coneBin C' w ⊆ (coneGates C w) \ D := by
      intro k hk
      simp only [coneBin, coneGates, Finset.mem_filter, Finset.mem_range] at hk
      rw [simpCircuit_len] at hk
      have hk_in : k ∈ coneGates C w := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.1.1, hsub_cone.1 hk.1.2⟩
      rw [Finset.mem_sdiff]
      refine ⟨hk_in, ?_⟩
      intro hkD
      simp only [D, Finset.mem_filter] at hkD
      rcases hkD.2 with ⟨j, hj_ref, hj_Cw⟩
      have hle1 := (simpCircuit_refs_pure C hF b5 k hk.1.1 (hpure k hk_in)).2 ⟨j, hj_ref, hCw_isSome j hj_Cw⟩
      have hk2 : (refs (simpCircuit C b5) k).length = 2 := hk.2
      omega
    have hD_sub : D ⊆ coneGates C w := Finset.filter_subset _ _
    have hD_le7 : D.card ≤ (coneGates C w).card := Finset.card_le_card hD_sub
    have hcard_sdiff : ((coneGates C w) \ D).card = (coneGates C w).card - D.card :=
      Finset.card_sdiff_of_subset hD_sub
    have hle := Finset.card_le_card hbin_sub
    omega

  have hCg_sub_D : C_g ⊆ D := by
    intro k hk
    simp only [C_g, Finset.mem_filter] at hk
    simp only [D, Finset.mem_filter]
    refine ⟨hk.1, ?_⟩
    have hk_lt : k < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hk.1).1
    have hlen2 : (effRefs (C.gates[k]) (7 + k)).length = 2 := by
      rw [← refs_eq_effRefs C k hk_lt]; exact hpure k hk.1
    obtain ⟨a, b, ha, hb, _, hrefs, hop⟩ := effRefs_len2_spec (C.gates[k]) (hF _ (List.getElem_mem hk_lt)) (7 + k) hlen2
    have hrefs' : refs C k = [a, b] := by rw [refs_eq_effRefs C k hk_lt]; exact hrefs
    have hsome := hk.2
    rw [cprop] at hsome
    have hgk : C.gates[k]? = some (C.gates[k]) := List.getElem?_eq_getElem hk_lt
    have ha_lt : a < k + 7 := by omega
    have hb_lt : b < k + 7 := by omega
    simp only [hgk, hrefs, ha_lt, hb_lt, dite_true] at hsome
    cases ca : cprop C b5 a with
    | some va =>
      refine ⟨a, by rw [hrefs']; simp, hisSome_in_Cw a (cone_closed C w k a hk_lt (Finset.mem_filter.mp hk.1).2 (by rw [hrefs']; simp)) (by simp [ca])⟩
    | none =>
      cases cb : cprop C b5 b with
      | some vb =>
        refine ⟨b, by rw [hrefs']; simp, hisSome_in_Cw b (cone_closed C w k b hk_lt (Finset.mem_filter.mp hk.1).2 (by rw [hrefs']; simp)) (by simp [cb])⟩
      | none =>
        rcases hop with hand | hor
        · simp [hand, ca, cb] at hsome
        · simp [hor, ca, cb] at hsome

  have hCw_sub_er : C_wires ⊆ (cone C w).erase w := by
    intro u hu
    rw [Finset.mem_erase]
    have hu_in_cone : u ∈ cone C w := by
      simp only [C_wires, C_in, C_g, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_image, Finset.mem_filter, coneGates, Finset.mem_range] at hu
      rcases hu with (rfl | rfl | rfl) | ⟨k, ⟨⟨_, hk_cone⟩, _⟩, rfl⟩
      · exact hin_all ⟨4, by decide⟩
      · exact hin_all ⟨5, by decide⟩
      · exact hin_all ⟨6, by decide⟩
      · exact hk_cone
    refine ⟨?_, hu_in_cone⟩
    intro heq; subst heq
    have hsome := hCw_isSome u hu
    cases hc : cprop C b5 u with
    | none => rw [hc] at hsome; simp at hsome
    | some val =>
      obtain ⟨x, y, hxy⟩ := g4_nonconst
      have h1 := cprop_sound C hF b5 u val hc x
      have h2 := cprop_sound C hF b5 u val hc y
      rw [heval, g7_embed4] at h1 h2
      exact hxy (h1.trans h2.symm)

  have hCw_bi : C_wires ⊆ D.biUnion (fun k => (refs C k).toFinset.filter (· ∈ C_wires)) := by
    intro u hu
    have hbi := cone_erase_subset_biUnion C w (hCw_sub_er hu)
    rw [Finset.mem_biUnion] at hbi
    rcases hbi with ⟨k, hk, huk⟩
    rw [Finset.mem_biUnion]
    refine ⟨k, Finset.mem_filter.mpr ⟨hk, ⟨u, List.mem_toFinset.mp huk, hu⟩⟩, Finset.mem_filter.mpr ⟨huk, hu⟩⟩
  let slotsToC (k : ℕ) : ℕ := (refs C k).countP (fun j => decide (j ∈ C_wires))
  have hcard_le_slots : ∀ k, ((refs C k).toFinset.filter (· ∈ C_wires)).card ≤ slotsToC k := by
    intro k
    have hsub : (refs C k).toFinset.filter (· ∈ C_wires) ⊆ ((refs C k).filter (fun j => decide (j ∈ C_wires))).toFinset := by
      intro j hj
      simp only [Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hj ⊢
      exact hj
    calc ((refs C k).toFinset.filter (· ∈ C_wires)).card
        ≤ ((refs C k).filter (fun j => decide (j ∈ C_wires))).toFinset.card := Finset.card_le_card hsub
      _ ≤ ((refs C k).filter (fun j => decide (j ∈ C_wires))).length := List.toFinset_card_le _
      _ = slotsToC k := by simp [slotsToC, List.countP_eq_length_filter]
  have hCw_card : C_wires.card = 3 + C_g.card := by
    have hdisj : Disjoint C_in (C_g.image (7 + ·)) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [C_in, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image] at hu1 hu2
      rcases hu2 with ⟨k, _, rfl⟩
      omega
    rw [show C_wires = C_in ∪ C_g.image (7 + ·) from rfl, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun a b h => by omega)]
    have h3 : C_in.card = 3 := by decide
    omega
  have hE_ge : 3 + C_g.card ≤ D.sum slotsToC := by
    calc 3 + C_g.card = C_wires.card := hCw_card.symm
      _ ≤ (D.biUnion (fun k => (refs C k).toFinset.filter (· ∈ C_wires))).card := Finset.card_le_card hCw_bi
      _ ≤ D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) := Finset.card_biUnion_le
      _ ≤ D.sum slotsToC := Finset.sum_le_sum (fun k _ => hcard_le_slots k)

  have hslots_Cg : ∀ k ∈ C_g, slotsToC k ≤ 2 := by
    intro k hk
    have hk_in : k ∈ coneGates C w := (Finset.mem_filter.mp hk).1
    calc slotsToC k ≤ (refs C k).length := List.countP_le_length
      _ = 2 := hpure k hk_in
  have hslots_DnotCg : ∀ k ∈ D \ C_g, slotsToC k ≤ 1 := by
    intro k hk
    rw [Finset.mem_sdiff] at hk
    have hk_in : k ∈ coneGates C w := (Finset.mem_filter.mp hk.1).1
    have hk_lt : k < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hk_in).1
    have hlen2 : (effRefs (C.gates[k]) (7 + k)).length = 2 := by
      rw [← refs_eq_effRefs C k hk_lt]; exact hpure k hk_in
    obtain ⟨a, b, ha, hb, _, hrefs, hop⟩ := effRefs_len2_spec (C.gates[k]) (hF _ (List.getElem_mem hk_lt)) (7 + k) hlen2
    have hrefs' : refs C k = [a, b] := by rw [refs_eq_effRefs C k hk_lt]; exact hrefs
    by_contra hgt1
    have h2 : slotsToC k = 2 := by
      have hle2 : slotsToC k ≤ 2 := by calc slotsToC k ≤ (refs C k).length := List.countP_le_length
                                         _ = 2 := hpure k hk_in
      omega
    have ha_in : a ∈ C_wires := by
      unfold slotsToC at h2; rw [hrefs'] at h2
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at h2
      by_contra hna
      simp only [hna, ite_false] at h2
      split_ifs at h2 <;> omega
    have hb_in : b ∈ C_wires := by
      unfold slotsToC at h2; rw [hrefs'] at h2
      simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at h2
      by_contra hnb
      simp only [hnb, ite_false] at h2
      split_ifs at h2 <;> omega
    have hca := hCw_isSome a ha_in
    have hcb := hCw_isSome b hb_in
    have hk_some : (cprop C b5 (k + 7)).isSome = true := by
      rw [cprop]
      have hgk : C.gates[k]? = some (C.gates[k]) := List.getElem?_eq_getElem hk_lt
      have ha_lt : a < k + 7 := by omega
      have hb_lt : b < k + 7 := by omega
      simp only [hgk, hrefs, ha_lt, hb_lt, dite_true]
      cases ca : cprop C b5 a with
      | none => rw [ca] at hca; simp at hca
      | some va =>
        cases cb : cprop C b5 b with
        | none => rw [cb] at hcb; simp at hcb
        | some vb =>
          rcases hop with hand | hor
          · rw [hand]; cases va <;> cases vb <;> rfl
          · rw [hor]; cases va <;> cases vb <;> rfl
    exact hk.2 (Finset.mem_filter.mpr ⟨hk_in, hk_some⟩)
  have hE_le : D.sum slotsToC ≤ D.card + C_g.card := by
    have hsplit : D = C_g ∪ (D \ C_g) := (Finset.union_sdiff_of_subset hCg_sub_D).symm
    have hdisj : Disjoint C_g (D \ C_g) := Finset.disjoint_sdiff
    have hsum_eq : D.sum slotsToC = C_g.sum slotsToC + (D \ C_g).sum slotsToC := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdisj]
    have h1 : C_g.sum slotsToC ≤ C_g.sum (fun _ => 2) := Finset.sum_le_sum hslots_Cg
    have h2 : (D \ C_g).sum slotsToC ≤ (D \ C_g).sum (fun _ => 1) := Finset.sum_le_sum hslots_DnotCg
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2
    have hcard_sdiff : (D \ C_g).card = D.card - C_g.card := Finset.card_sdiff_of_subset hCg_sub_D
    have hle_D : C_g.card ≤ D.card := Finset.card_le_card hCg_sub_D
    omega

  have hE_eq : D.sum slotsToC = 3 + C_g.card := by omega
  have hbi_eq : (D.biUnion (fun k => (refs C k).toFinset.filter (· ∈ C_wires))).card =
      D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) := by
    have h1 : C_wires.card ≤ (D.biUnion (fun k => (refs C k).toFinset.filter (· ∈ C_wires))).card := Finset.card_le_card hCw_bi
    have h2 : (D.biUnion (fun k => (refs C k).toFinset.filter (· ∈ C_wires))).card ≤
        D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) := Finset.card_biUnion_le
    have h3 : D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) ≤ D.sum slotsToC :=
      Finset.sum_le_sum (fun k _ => hcard_le_slots k)
    omega
  have hslots_eq_card : D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) = D.sum slotsToC := by
    have h1 : C_wires.card ≤ (D.biUnion (fun k => (refs C k).toFinset.filter (· ∈ C_wires))).card := Finset.card_le_card hCw_bi
    have h2 : (D.biUnion (fun k => (refs C k).toFinset.filter (· ∈ C_wires))).card ≤
        D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) := Finset.card_biUnion_le
    have h3 : D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) ≤ D.sum slotsToC :=
      Finset.sum_le_sum (fun k _ => hcard_le_slots k)
    omega

  have hCg_ne : C_g.Nonempty := ⟨k5, Finset.mem_filter.mpr ⟨hk5_in, hk5_const⟩⟩
  let k0 := C_g.min' hCg_ne
  have hk0_Cg : k0 ∈ C_g := Finset.min'_mem C_g hCg_ne
  have hk0_D : k0 ∈ D := hCg_sub_D hk0_Cg
  have hk0_in : k0 ∈ coneGates C w := (Finset.mem_filter.mp hk0_Cg).1
  have hk0_lt : k0 < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hk0_in).1

  have hk0_slots2 : slotsToC k0 = 2 := by
    by_contra hne2
    have hlt2 : slotsToC k0 < 2 := lt_of_le_of_ne (hslots_Cg k0 hk0_Cg) hne2
    have hsplit : D = C_g ∪ (D \ C_g) := (Finset.union_sdiff_of_subset hCg_sub_D).symm
    have hdisj : Disjoint C_g (D \ C_g) := Finset.disjoint_sdiff
    have h1 : C_g.sum slotsToC < C_g.sum (fun _ => 2) :=
      Finset.sum_lt_sum hslots_Cg ⟨k0, hk0_Cg, hlt2⟩
    have h2 : (D \ C_g).sum slotsToC ≤ (D \ C_g).sum (fun _ => 1) := Finset.sum_le_sum hslots_DnotCg
    simp only [Finset.sum_const, smul_eq_mul] at h1 h2
    have hcard_sdiff : (D \ C_g).card = D.card - C_g.card := Finset.card_sdiff_of_subset hCg_sub_D
    have hle_D : C_g.card ≤ D.card := Finset.card_le_card hCg_sub_D
    have hsum_eq : D.sum slotsToC = C_g.sum slotsToC + (D \ C_g).sum slotsToC := by
      conv_lhs => rw [hsplit]
      rw [Finset.sum_union hdisj]
    omega

  have hk0_card2 : ((refs C k0).toFinset.filter (· ∈ C_wires)).card = 2 := by
    by_contra hne2
    have hlt : ((refs C k0).toFinset.filter (· ∈ C_wires)).card < slotsToC k0 :=
      lt_of_le_of_ne (hcard_le_slots k0) (by omega)
    have hsumlt : D.sum (fun k => ((refs C k).toFinset.filter (· ∈ C_wires)).card) < D.sum slotsToC :=
      Finset.sum_lt_sum (fun k _ => hcard_le_slots k) ⟨k0, hk0_D, hlt⟩
    omega

  have hlen2_0 : (effRefs (C.gates[k0]) (7 + k0)).length = 2 := by
    rw [← refs_eq_effRefs C k0 hk0_lt]; exact hpure k0 hk0_in
  obtain ⟨a, b, ha_lt, hb_lt, _, hrefs0, _⟩ := effRefs_len2_spec (C.gates[k0]) (hF _ (List.getElem_mem hk0_lt)) (7 + k0) hlen2_0
  have hrefs0' : refs C k0 = [a, b] := by rw [refs_eq_effRefs C k0 hk0_lt]; exact hrefs0
  have ha_Cw : a ∈ C_wires := by
    unfold slotsToC at hk0_slots2; rw [hrefs0'] at hk0_slots2
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hk0_slots2
    by_contra hna; simp only [hna, ite_false] at hk0_slots2
    split_ifs at hk0_slots2 <;> omega
  have hb_Cw : b ∈ C_wires := by
    unfold slotsToC at hk0_slots2; rw [hrefs0'] at hk0_slots2
    simp only [List.countP_cons, List.countP_nil, decide_eq_true_eq] at hk0_slots2
    by_contra hnb; simp only [hnb, ite_false] at hk0_slots2
    split_ifs at hk0_slots2 <;> omega
  have hab_ne : a ≠ b := by
    intro heq; subst heq
    rw [hrefs0'] at hk0_card2
    have hsub : ([a, a].toFinset.filter (· ∈ C_wires)) ⊆ {a} := by
      intro u hu; simp at hu ⊢; exact hu.1
    have hle1 : ([a, a].toFinset.filter (· ∈ C_wires)).card ≤ 1 := by
      calc ([a, a].toFinset.filter (· ∈ C_wires)).card ≤ ({a} : Finset ℕ).card := Finset.card_le_card hsub
        _ = 1 := by simp
    omega
  have ha_in : a ∈ C_in := by
    simp only [C_wires, Finset.mem_union, Finset.mem_image] at ha_Cw
    rcases ha_Cw with h1 | ⟨k1, hk1_Cg, rfl⟩
    · exact h1
    · have := Finset.min'_le C_g k1 hk1_Cg; omega
  have hb_in : b ∈ C_in := by
    simp only [C_wires, Finset.mem_union, Finset.mem_image] at hb_Cw
    rcases hb_Cw with h1 | ⟨k1, hk1_Cg, rfl⟩
    · exact h1
    · have := Finset.min'_le C_g k1 hk1_Cg; omega

  have hother : ∀ k ∈ coneGates C w, k ≠ k0 → a ∉ refs C k ∧ b ∉ refs C k := by
    intro k hk_in hne
    have hdisj_k : ∀ u ∈ C_wires, u ∈ refs C k0 → u ∉ refs C k := by
      intro u hu_Cw hu0 huk
      have hk_D : k ∈ D := Finset.mem_filter.mpr ⟨hk_in, ⟨u, huk, hu_Cw⟩⟩
      have hk_er : k ∈ D.erase k0 := Finset.mem_erase.mpr ⟨hne, hk_D⟩
      have hbi_split : D.biUnion (fun j => (refs C j).toFinset.filter (· ∈ C_wires)) =
          ((refs C k0).toFinset.filter (· ∈ C_wires)) ∪
          (D.erase k0).biUnion (fun j => (refs C j).toFinset.filter (· ∈ C_wires)) := by
        conv_lhs => rw [← Finset.insert_erase hk0_D]
        rw [Finset.biUnion_insert]
      have hsum_split : D.sum (fun j => ((refs C j).toFinset.filter (· ∈ C_wires)).card) =
          ((refs C k0).toFinset.filter (· ∈ C_wires)).card +
          (D.erase k0).sum (fun j => ((refs C j).toFinset.filter (· ∈ C_wires)).card) := by
        conv_lhs => rw [← Finset.insert_erase hk0_D]
        rw [Finset.sum_insert (Finset.notMem_erase k0 D)]
      have hinter : u ∈ ((refs C k0).toFinset.filter (· ∈ C_wires)) ∩
          (D.erase k0).biUnion (fun j => (refs C j).toFinset.filter (· ∈ C_wires)) :=
        Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu0, hu_Cw⟩,
          Finset.mem_biUnion.mpr ⟨k, hk_er, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr huk, hu_Cw⟩⟩⟩
      have hpos : 0 < (((refs C k0).toFinset.filter (· ∈ C_wires)) ∩
          (D.erase k0).biUnion (fun j => (refs C j).toFinset.filter (· ∈ C_wires))).card :=
        Finset.card_pos.mpr ⟨u, hinter⟩
      have hcu := Finset.card_union_add_card_inter ((refs C k0).toFinset.filter (· ∈ C_wires))
        ((D.erase k0).biUnion (fun j => (refs C j).toFinset.filter (· ∈ C_wires)))
      have hle := Finset.card_biUnion_le (s := D.erase k0) (t := fun j => (refs C j).toFinset.filter (· ∈ C_wires))
      rw [hbi_split, hsum_split] at hbi_eq
      omega
    exact ⟨hdisj_k a ha_Cw (by rw [hrefs0']; simp), hdisj_k b hb_Cw (by rw [hrefs0']; simp)⟩

  have ha7 : a < 7 := by simp only [C_in, Finset.mem_insert, Finset.mem_singleton] at ha_in; omega
  have hb7 : b < 7 := by simp only [C_in, Finset.mem_insert, Finset.mem_singleton] at hb_in; omega
  have hsym : ∀ x : Fin 7 → Bool,
      g7 (Function.update (Function.update x ⟨a, ha7⟩ (x ⟨b, hb7⟩)) ⟨b, hb7⟩ (x ⟨a, ha7⟩)) = g7 x := by
    intro x
    rw [← heval, ← heval]
    exact wval_swap_sym C hF w k0 ⟨a, ha7⟩ ⟨b, hb7⟩ hw_ge7 hw_lt hk0_lt (fun h => hab_ne (congrArg Fin.val h)) hpure hrefs0' hother x
  have hsym_rev : ∀ x : Fin 7 → Bool,
      g7 (Function.update (Function.update x ⟨b, hb7⟩ (x ⟨a, ha7⟩)) ⟨a, ha7⟩ (x ⟨b, hb7⟩)) = g7 x := by
    intro x
    have hfun : Function.update (Function.update x ⟨b, hb7⟩ (x ⟨a, ha7⟩)) ⟨a, ha7⟩ (x ⟨b, hb7⟩) =
        Function.update (Function.update x ⟨a, ha7⟩ (x ⟨b, hb7⟩)) ⟨b, hb7⟩ (x ⟨a, ha7⟩) := by
      funext i
      by_cases hia : i = ⟨a, ha7⟩
      · subst hia; simp [Function.update, show (⟨a, ha7⟩ : Fin 7) ≠ ⟨b, hb7⟩ from fun h => hab_ne (congrArg Fin.val h)]
      · by_cases hib : i = ⟨b, hb7⟩
        · subst hib; simp [Function.update, hia]
        · simp [Function.update, hia, hib]
    rw [hfun]; exact hsym x
  simp only [C_in, Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
  rcases ha_in with rfl | rfl | rfl <;> rcases hb_in with rfl | rfl | rfl
  · exact hab_ne rfl
  · obtain ⟨x, hx⟩ := g7_asym_45; exact hx (hsym x).symm
  · obtain ⟨x, hx⟩ := g7_asym_46; exact hx (hsym x).symm
  · obtain ⟨x, hx⟩ := g7_asym_45; exact hx (hsym_rev x).symm
  · exact hab_ne rfl
  · obtain ⟨x, hx⟩ := g7_asym_56; exact hx (hsym x).symm
  · obtain ⟨x, hx⟩ := g7_asym_46; exact hx (hsym_rev x).symm
  · obtain ⟨x, hx⟩ := g7_asym_56; exact hx (hsym_rev x).symm
  · exact hab_ne rfl

lemma lower_9 (t : ℕ) (h : HasCircuitSize 7 f7 t) : 9 ≤ t := by
  by_contra hlt9
  have ht8 : t ≤ 8 := by omega
  rcases h with ⟨C, hF, hsz, heval⟩
  have hm8 : C.gates.length ≤ 8 := le_trans hsz ht8
  have hwval_out : ∀ x : Fin 7 → Bool, wval C x C.output = f7 x := heval
  have hout_lt : C.output < 7 + C.gates.length := by
    by_contra hge
    have h0 := hwval_out (fun _ => false)
    rw [wval_oob C _ C.output (by omega), f7_zeros] at h0
    simp at h0

  have hin7 : ∀ i : Fin 7, i.val ∈ cone C C.output := by
    intro i
    by_contra hnot
    obtain ⟨x, _, hfx, hfux⟩ := f7_strict_antimono i
    have hsame : wval C x C.output = wval C (Function.update x i true) C.output := by
      apply wval_congr_cone C hF C.output
      intro j hj
      have hji : j ≠ i := fun heq => hnot (heq ▸ hj)
      simp [Function.update, hji]
    rw [hwval_out x, hwval_out _, hfx, hfux] at hsame
    simp at hsame
  have hin_eq : coneIn C C.output = Finset.range 7 := by
    ext u
    simp only [coneIn, Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => h.2, fun hu => ⟨hin7 ⟨u, hu⟩, hu⟩⟩
  have hin_card : (coneIn C C.output).card = 7 := by rw [hin_eq]; decide
  have heuler := cone_euler C C.output hout_lt

  have hbin_ge7 : 7 ≤ (coneBin C C.output).card := by
    by_contra hlt7
    have hbin6 : (coneBin C C.output).card = 6 := by omega
    have hconst0 : (coneConst C C.output).card = 0 := by omega
    have hcard_eq := cone_card_eq C C.output hout_lt
    have hslots_eq := coneSlots_eq C C.output
    have herase := Finset.card_erase_add_one (mem_cone_self C C.output)
    have htight : ((cone C C.output).erase C.output).card = coneSlots C C.output := by omega
    exact no_read_once_g4 C hF false false C.output true htight
      (fun x => by rw [hwval_out, f7_embed4]; cases g4 x <;> rfl)

  have hnot_ne : (coneNot C C.output).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hmono := cone_monotone C hF C.output hemp (fun _ => false) (fun _ => true) (fun _ h => by simp at h)
    rw [hwval_out, hwval_out, f7_zeros, f7_ones] at hmono
    exact absurd (hmono rfl) (by decide)
  have hnot_ge1 : 1 ≤ (coneNot C C.output).card := Finset.card_pos.mpr hnot_ne

  have hdisj_bn : Disjoint (coneBin C C.output) (coneNot C C.output) := by
    rw [Finset.disjoint_left]
    intro k hkb hkn
    simp only [coneBin, coneNot, Finset.mem_filter] at hkb hkn
    have hk_lt : k < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hkb.1).1
    have hnot_eq : isNotGate C k = true := hkn.2
    unfold isNotGate at hnot_eq
    rw [List.getElem?_eq_getElem hk_lt] at hnot_eq
    cases hop : (C.gates[k]).op with
    | not =>
      simp only [hop, decide_eq_true_eq] at hnot_eq
      rw [refs_eq_effRefs C k hk_lt] at hkb
      omega
    | and => simp [hop] at hnot_eq
    | or => simp [hop] at hnot_eq
    | mod m => simp [hop] at hnot_eq
    | maj => simp [hop] at hnot_eq
  have hunion_sub : coneBin C C.output ∪ coneNot C C.output ⊆ coneGates C C.output :=
    Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hgates_le : (coneGates C C.output).card ≤ 8 := by
    calc (coneGates C C.output).card ≤ (Finset.range C.gates.length).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = C.gates.length := Finset.card_range _
      _ ≤ 8 := hm8
  have hunion_card : (coneBin C C.output ∪ coneNot C C.output).card =
      (coneBin C C.output).card + (coneNot C C.output).card :=
    Finset.card_union_of_disjoint hdisj_bn
  have hbin7 : (coneBin C C.output).card = 7 := by
    have := Finset.card_le_card hunion_sub; omega
  have hnot1 : (coneNot C C.output).card = 1 := by
    have := Finset.card_le_card hunion_sub; omega
  have hgates_eq_union : coneGates C C.output = coneBin C C.output ∪ coneNot C C.output := by
    symm
    apply Finset.eq_of_subset_of_card_le hunion_sub
    have := Finset.card_le_card hunion_sub; omega

  obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp hnot1
  have hv_mem : v ∈ coneNot C C.output := by rw [hv_eq]; simp
  have hv_in : v ∈ coneGates C C.output := (Finset.mem_filter.mp hv_mem).1
  have hv_lt : v < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp hv_in).1
  have hv_uniq : ∀ k ∈ coneNot C C.output, k = v := by
    intro k hk; rw [hv_eq] at hk; exact Finset.mem_singleton.mp hk
  have hv_not : isNotGate C v = true := (Finset.mem_filter.mp hv_mem).2
  have hv_spec : (C.gates[v]).op = GateOp.not ∧ (effRefs (C.gates[v]) (7 + v)).length = 1 := by
    unfold isNotGate at hv_not
    rw [List.getElem?_eq_getElem hv_lt] at hv_not
    cases hop : (C.gates[v]).op with
    | not => simp only [hop, decide_eq_true_eq] at hv_not; exact ⟨rfl, hv_not⟩
    | and => simp [hop] at hv_not
    | or => simp [hop] at hv_not
    | mod m => simp [hop] at hv_not
    | maj => simp [hop] at hv_not
  obtain ⟨w, hw_lt_v, hw_eff, hw_cases⟩ := effRefs_len1_spec (C.gates[v]) (hF _ (List.getElem_mem hv_lt)) (7 + v) hv_spec.2
  have hv_refs : refs C v = [w] := by rw [refs_eq_effRefs C v hv_lt]; exact hw_eff
  have hv_eval : ∀ x : Fin 7 → Bool, wval C x (7 + v) = !(wval C x w) := by
    intro x
    rw [wval_gate C x v hv_lt]
    rcases hw_cases with hconst | hcopy | ⟨_, hnot⟩
    ·
      have hval := hconst (fun _ => false)
      have hnot_eval : (C.gates[v]).op.eval ((C.gates[v]).inputs.map fun i => if i < 7 + v then false else false) = true := by
        rw [hv_spec.1]; cases (C.gates[v]).inputs <;> simp [GateOp.eval]
      rw [hnot_eval] at hval; simp at hval
    · have hval := hcopy (fun _ => false)
      have hnot_eval : (C.gates[v]).op.eval ((C.gates[v]).inputs.map fun i => if i < 7 + v then false else false) = true := by
        rw [hv_spec.1]; cases (C.gates[v]).inputs <;> simp [GateOp.eval]
      rw [hnot_eval] at hval; simp at hval
    · exact hnot (wval C x)

  have hin_w : ∀ i : Fin 7, i.val ∈ cone C w := by
    intro i
    by_contra hnot
    obtain ⟨x, hxi, hfx, hfux⟩ := f7_strict_antimono i
    have hmono := cone_mono_outside_unique_not C hF C.output v w hv_lt hv_uniq hv_refs i hnot x hxi
    rw [hwval_out x, hwval_out _, hfx, hfux] at hmono
    exact absurd (hmono rfl) (by decide)
  have hw_mem_out : w ∈ cone C C.output :=
    cone_closed C C.output v w hv_lt (Finset.mem_filter.mp hv_in).2 (by rw [hv_refs]; simp)
  have hcone_w_sub : cone C w ⊆ cone C C.output := cone_sub C C.output w hw_mem_out

  have hgates_w_sub_bin : coneGates C w ⊆ coneBin C C.output := by
    intro k hk
    have hk_out : k ∈ coneGates C C.output := by
      simp only [coneGates, Finset.mem_filter, Finset.mem_range] at hk ⊢
      exact ⟨hk.1, hcone_w_sub hk.2⟩
    rw [hgates_eq_union, Finset.mem_union] at hk_out
    rcases hk_out with hkb | hkn
    · exact hkb
    · have hkv : k = v := hv_uniq k hkn
      subst hkv
      have hle := cone_le_target C w (7 + k) (Finset.mem_filter.mp hk).2
      omega
  have hpure_w : ∀ k ∈ coneGates C w, (refs C k).length = 2 := by
    intro k hk
    exact (Finset.mem_filter.mp (hgates_w_sub_bin hk)).2
  have hbin_w_eq : coneBin C w = coneGates C w := by
    ext k; simp only [coneBin, Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h, hpure_w k h⟩⟩
  have hin_w_card : (coneIn C w).card = 7 := by
    have : coneIn C w = Finset.range 7 := by
      ext u; simp only [coneIn, Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun hu => ⟨hin_w ⟨u, hu⟩, hu⟩⟩
    rw [this]; decide
  have heuler_w := cone_euler C w (by omega)
  rw [hbin_w_eq, hin_w_card] at heuler_w
  have hgates_w_le7 : (coneGates C w).card ≤ 7 := by
    calc (coneGates C w).card ≤ (coneBin C C.output).card := Finset.card_le_card hgates_w_sub_bin
      _ = 7 := hbin7
  by_cases hgw6 : (coneGates C w).card = 6
  ·
    have hdiff_card : (coneBin C C.output \ coneGates C w).card = 1 := by
      rw [Finset.card_sdiff_of_subset hgates_w_sub_bin]; omega
    obtain ⟨top, htop_eq⟩ := Finset.card_eq_one.mp hdiff_card
    have htop_mem : top ∈ coneBin C C.output \ coneGates C w := by rw [htop_eq]; simp
    rw [Finset.mem_sdiff] at htop_mem
    have htop_bin : top ∈ coneBin C C.output := htop_mem.1
    have htop_in : top ∈ coneGates C C.output := (Finset.mem_filter.mp htop_bin).1
    have htop_lt : top < C.gates.length := Finset.mem_range.mp (Finset.mem_filter.mp htop_in).1

    have hout_eq_top : C.output = 7 + top := by
      have hout_ge7 : 7 ≤ C.output := by
        by_contra hlt7
        have hle := cone_le_target C C.output (7 + top) (Finset.mem_filter.mp htop_in).2
        omega
      set kout := C.output - 7
      have hkout_lt : kout < C.gates.length := by omega
      have hout_eq : C.output = 7 + kout := by omega
      have hkout_in : kout ∈ coneGates C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkout_lt, hout_eq ▸ mem_cone_self C C.output⟩
      by_cases hkv : kout = v
      · exfalso
        have hsub_v : cone C (7 + v) ⊆ insert (7 + v) (cone C w) := by
          have hcl : ∀ k < C.gates.length, 7 + k ∈ insert (7 + v) (cone C w) →
              (refs C k).toFinset ⊆ insert (7 + v) (cone C w) := by
            intro k hk hmem j hj
            rw [Finset.mem_insert] at hmem
            rcases hmem with heq | hmw
            · have hk_eq : k = v := by omega
              subst hk_eq
              rw [List.mem_toFinset, hv_refs] at hj; simp at hj; rw [hj]
              exact Finset.mem_insert_of_mem (mem_cone_self C w)
            · exact Finset.mem_insert_of_mem (cone_closed C w k j hk hmw (List.mem_toFinset.mp hj))
          have h1 := coneAux_mono C C.gates.length (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self (7 + v) (cone C w)))
          rw [coneAux_fixed C C.gates.length _ hcl] at h1
          exact h1
        have htop_cone : 7 + top ∈ cone C (7 + v) := (hkv ▸ hout_eq) ▸ (Finset.mem_filter.mp htop_in).2
        have htop_ins := hsub_v htop_cone
        rw [Finset.mem_insert] at htop_ins
        rcases htop_ins with heq | hmw
        · have : top = v := by omega
          subst this
          exact Finset.disjoint_left.mp hdisj_bn htop_bin hv_mem
        · exact htop_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htop_lt, hmw⟩)
      · rw [hgates_eq_union, Finset.mem_union] at hkout_in
        rcases hkout_in with hkb | hkn
        · by_cases hkw : kout ∈ coneGates C w
          · exfalso
            have hsub_out : cone C C.output ⊆ cone C w := cone_sub C w C.output (hout_eq ▸ (Finset.mem_filter.mp hkw).2)
            exact htop_mem.2 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htop_lt, hsub_out (Finset.mem_filter.mp htop_in).2⟩)
          · have hmem_diff : kout ∈ coneBin C C.output \ coneGates C w := Finset.mem_sdiff.mpr ⟨hkb, hkw⟩
            rw [htop_eq, Finset.mem_singleton] at hmem_diff
            omega
        · exact absurd (hv_uniq kout hkn) hkv

    have htop_len2 : (effRefs (C.gates[top]) (7 + top)).length = 2 := by
      rw [← refs_eq_effRefs C top htop_lt]; exact (Finset.mem_filter.mp htop_bin).2
    obtain ⟨p, q, hp_lt, hq_lt, htop_in_eq, htop_refs, htop_op⟩ :=
      effRefs_len2_spec (C.gates[top]) (hF _ (List.getElem_mem htop_lt)) (7 + top) htop_len2
    have htop_refs' : refs C top = [p, q] := by rw [refs_eq_effRefs C top htop_lt]; exact htop_refs

    have hz_pure : ∀ z, z ∈ cone C C.output → z < 7 + top → z ≠ 7 + v →
        wval C (fun _ => false) z = false ∧ wval C (fun _ => true) z = true := by
      intro z hz hzl hzv
      apply mono_pure_zeros_ones C hF z (by omega)
      intro k hk
      have hk_out : k ∈ coneGates C C.output :=
        Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hk).1, cone_sub C C.output z hz (Finset.mem_filter.mp hk).2⟩
      rw [hgates_eq_union, Finset.mem_union] at hk_out
      rcases hk_out with hkb | hkn
      · exact (Finset.mem_filter.mp hkb).2
      · have hkv : k = v := hv_uniq k hkn
        subst hkv

        have hkz_ge7 : 7 ≤ z := by have := cone_le_target C z (7 + k) (Finset.mem_filter.mp hk).2; omega
        set kz := z - 7
        have hkz_lt : kz < C.gates.length := by omega
        have hz_eq : z = 7 + kz := by omega
        have hkz_in : kz ∈ coneGates C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkz_lt, hz_eq ▸ hz⟩
        have hkz_ne_top : kz ≠ top := by omega
        have hkz_ne_v : kz ≠ k := by omega
        rw [hgates_eq_union, Finset.mem_union] at hkz_in
        rcases hkz_in with hkzb | hkzn
        · have hkz_w : kz ∈ coneGates C w := by
            by_contra hnotw
            have hmd : kz ∈ coneBin C C.output \ coneGates C w := Finset.mem_sdiff.mpr ⟨hkzb, hnotw⟩
            rw [htop_eq, Finset.mem_singleton] at hmd
            exact hkz_ne_top hmd
          have hv_in_w : 7 + k ∈ cone C w :=
            cone_sub C w z (hz_eq ▸ (Finset.mem_filter.mp hkz_w).2) (Finset.mem_filter.mp hk).2
          have := cone_le_target C w (7 + k) hv_in_w
          omega
        · exact absurd (hv_uniq kz hkzn) hkz_ne_v
    have hp_mem : p ∈ cone C C.output := cone_closed C C.output top p htop_lt (hout_eq_top ▸ mem_cone_self C C.output) (by rw [htop_refs']; simp)
    have hq_mem : q ∈ cone C C.output := cone_closed C C.output top q htop_lt (hout_eq_top ▸ mem_cone_self C C.output) (by rw [htop_refs']; simp)
    by_cases hpv : p = 7 + v
    · by_cases hqv : q = 7 + v
      ·
        have hw_g7 : ∀ x : Fin 4 → Bool, wval C (embed4 false false x) w = (g4 x ^^ false) := by
          intro x
          have h1 := hwval_out (embed4 false false x)
          rw [hout_eq_top, wval_gate C _ top htop_lt, htop_in_eq, hpv, hqv, f7_embed4] at h1
          have hv_lt_top : 7 + v < 7 + top := by omega
          rcases htop_op with hand | hor
          · simp only [hand, List.map_cons, List.map_nil, hv_lt_top, ite_true, GateOp.eval,
              List.all_cons, List.all_nil, id_eq, Bool.and_true, Bool.and_self, hv_eval] at h1
            cases h : wval C (embed4 false false x) w <;> rw [h] at h1 <;> cases hg : g4 x <;> rw [hg] at h1 <;> simp at h1 ⊢
          · simp only [hor, List.map_cons, List.map_nil, hv_lt_top, ite_true, GateOp.eval,
              List.any_cons, List.any_nil, id_eq, Bool.or_false, Bool.or_self, hv_eval] at h1
            cases h : wval C (embed4 false false x) w <;> rw [h] at h1 <;> cases hg : g4 x <;> rw [hg] at h1 <;> simp at h1 ⊢
        have hconst_w0 : (coneConst C w).card = 0 := by
          rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro k hk; have := hpure_w k (Finset.mem_filter.mp hk).1; have := (Finset.mem_filter.mp hk).2; omega
        have hcard_w := cone_card_eq C w (by omega)
        have hslots_w := coneSlots_eq C w
        have herase_w := Finset.card_erase_add_one (mem_cone_self C w)
        have htight_w : ((cone C w).erase w).card = coneSlots C w := by rw [hbin_w_eq] at hslots_w; omega
        exact no_read_once_g4 C hF false false w false htight_w hw_g7
      · have hq01 := hz_pure q hq_mem hq_lt hqv
        rcases htop_op with hand | hor
        · have h0 := hwval_out (fun _ => false)
          rw [hout_eq_top, wval_gate C _ top htop_lt, htop_in_eq, hand, f7_zeros] at h0
          simp [hp_lt, hq_lt, GateOp.eval, hq01.1] at h0
        · have h1 := hwval_out (fun _ => true)
          rw [hout_eq_top, wval_gate C _ top htop_lt, htop_in_eq, hor, f7_ones] at h1
          simp [hp_lt, hq_lt, GateOp.eval, hq01.2] at h1
    · have hp01 := hz_pure p hp_mem hp_lt hpv
      rcases htop_op with hand | hor
      · have h0 := hwval_out (fun _ => false)
        rw [hout_eq_top, wval_gate C _ top htop_lt, htop_in_eq, hand, f7_zeros] at h0
        simp [hp_lt, hq_lt, GateOp.eval, hp01.1] at h0
      · have h1 := hwval_out (fun _ => true)
        rw [hout_eq_top, wval_gate C _ top htop_lt, htop_in_eq, hor, f7_ones] at h1
        simp [hp_lt, hq_lt, GateOp.eval, hp01.2] at h1
  ·
    have hgw7 : (coneGates C w).card = 7 := by omega
    have hgw_eq_bin : coneGates C w = coneBin C C.output :=
      Finset.eq_of_subset_of_card_le hgates_w_sub_bin (by omega)
    have hout_eq_v : C.output = 7 + v := by
      have hout_ge7 : 7 ≤ C.output := by
        by_contra hlt7
        have hle := cone_le_target C C.output (7 + v) (Finset.mem_filter.mp hv_in).2
        omega
      set kout := C.output - 7
      have hkout_lt : kout < C.gates.length := by omega
      have hout_eq : C.output = 7 + kout := by omega
      have hkout_in : kout ∈ coneGates C C.output := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkout_lt, hout_eq ▸ mem_cone_self C C.output⟩
      rw [hgates_eq_union, Finset.mem_union] at hkout_in
      rcases hkout_in with hkb | hkn
      · rw [← hgw_eq_bin] at hkb
        have hsub_out : cone C C.output ⊆ cone C w := cone_sub C w C.output (hout_eq ▸ (Finset.mem_filter.mp hkb).2)
        have hv_in_w := hsub_out (Finset.mem_filter.mp hv_in).2
        have := cone_le_target C w (7 + v) hv_in_w
        omega
      · have := hv_uniq kout hkn; omega
    have hw_g7 : ∀ x : Fin 7 → Bool, wval C x w = g7 x := by
      intro x
      have h1 := hwval_out x
      rw [hout_eq_v, hv_eval x, f7_eq_not_g7] at h1
      cases h : wval C x w <;> cases hg : g7 x <;> rw [h, hg] at h1 <;> simp at h1 ⊢
    exact no_seven_gate_mono_g7 C hF w (by omega) hgw7 hpure_w hw_g7

end PEqualNP.Outside.V_meta_94146__k9_aux

theorem PEqualNP.Outside.V_meta_94146__k9 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685537238935365224619646258607756119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 9 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (22685537238935365224619646258607756119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 9 ≤ t) := by
  have hfun : (fun x : Fin 7 → Bool => (22685537238935365224619646258607756119 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) =
      PEqualNP.Outside.V_meta_94146__k9_aux.f7 := by
    funext x
    have heq : (22685537238935365224619646258607756119 : ℕ) = PEqualNP.Outside.V_meta_94146__k9_aux.T_hex := by
      decide
    rw [heq]
    exact PEqualNP.Outside.V_meta_94146__k9_aux.table_eq_f7 x
  rw [hfun]
  exact ⟨PEqualNP.Outside.V_meta_94146__k9_aux.upper_9, PEqualNP.Outside.V_meta_94146__k9_aux.lower_9⟩

