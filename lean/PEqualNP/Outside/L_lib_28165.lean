import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_28165_aux

private def N : List (List ℕ) := [[1, 5], [2, 7], [3, 7], [4, 5], [0, 9], [6, 10], [1, 7], [8, 12], [3, 9], [5, 14], [11, 15], [6, 12], [13, 17], [8, 14], [10, 19], [16, 17], [11, 17], [18, 19], [13, 19], [1, 15]]
private def NV : ℕ := 20
private def S1 : ℕ := 0
private def S2 : ℕ := 2
private def DEPTH : ℕ := 8

private noncomputable def litSat (p q : ℕ → ℕ) (l : ℕ) : Bool :=
  by
    classical
    let v := l / 4
    let isQ := ((l / 2) % 2 == 1)
    let pos := (l % 2 == 0)
    let holds : Bool := if isQ then decide (∃ j, q j = v) else decide (∃ i, p i = v)
    exact holds == pos

private def negLit (l : ℕ) : ℕ :=
  if l % 2 == 0 then l + 1 else l - 1

private theorem litSat_negLit (p q : ℕ → ℕ) (l : ℕ) :
    litSat p q (negLit l) = !(litSat p q l) := by
  classical
  unfold litSat negLit
  have hpar : l % 2 = 0 ∨ l % 2 = 1 := by omega
  rcases hpar with h | h
  · have h1 : (l + 1) / 4 = l / 4 := by omega
    have h2 : (l + 1) / 2 = l / 2 := by omega
    have h3 : (l + 1) % 2 = 1 := by omega
    simp [h, h1, h2, h3]
  · have h1 : (l - 1) / 4 = l / 4 := by omega
    have h2 : (l - 1) / 2 = l / 2 := by omega
    have h3 : (l - 1) % 2 = 0 := by omega
    simp [h, h1, h2, h3]

private theorem litSat_posP (p q : ℕ → ℕ) (v : ℕ) (h : ∃ i, p i = v) :
    litSat p q (4 * v) = true := by
  classical
  unfold litSat
  have h1 : 4 * v / 4 = v := by omega
  have h2 : 4 * v / 2 % 2 = 0 := by omega
  have h3 : 4 * v % 2 = 0 := by omega
  dsimp only
  rw [h1, h2, h3]
  simp [h]

private theorem litSat_negP (p q : ℕ → ℕ) (v : ℕ) (h : ¬ ∃ i, p i = v) :
    litSat p q (4 * v + 1) = true := by
  classical
  unfold litSat
  have h1 : (4 * v + 1) / 4 = v := by omega
  have h2 : (4 * v + 1) / 2 % 2 = 0 := by omega
  have h3 : (4 * v + 1) % 2 = 1 := by omega
  dsimp only
  rw [h1, h2, h3]
  simp [h]

private theorem litSat_posQ (p q : ℕ → ℕ) (v : ℕ) (h : ∃ j, q j = v) :
    litSat p q (4 * v + 2) = true := by
  classical
  unfold litSat
  have h1 : (4 * v + 2) / 4 = v := by omega
  have h2 : (4 * v + 2) / 2 % 2 = 1 := by omega
  have h3 : (4 * v + 2) % 2 = 0 := by omega
  dsimp only
  rw [h1, h2, h3]
  simp [h]

private theorem litSat_negQ (p q : ℕ → ℕ) (v : ℕ) (h : ¬ ∃ j, q j = v) :
    litSat p q (4 * v + 3) = true := by
  classical
  unfold litSat
  have h1 : (4 * v + 3) / 4 = v := by omega
  have h2 : (4 * v + 3) / 2 % 2 = 1 := by omega
  have h3 : (4 * v + 3) % 2 = 1 := by omega
  dsimp only
  rw [h1, h2, h3]
  simp [h]

private def clauseSat (p q : ℕ → ℕ) (cl : List ℕ) : Prop :=
  ∃ l ∈ cl, litSat p q l = true

private inductive CTree where
  | leaf
  | node (val : Option (List ℕ)) (l r : CTree)

private def tGet : ℕ → ℕ → CTree → Option (List ℕ)
  | _, _, .leaf => none
  | 0, _, .node v _ _ => v
  | d + 1, k, .node _ l r => if k % 2 == 0 then tGet d (k / 2) l else tGet d (k / 2) r

private def tSet : ℕ → ℕ → List ℕ → CTree → CTree
  | 0, _, cl, .leaf => .node (some cl) .leaf .leaf
  | 0, _, cl, .node _ l r => .node (some cl) l r
  | d + 1, k, cl, .leaf =>
      if k % 2 == 0 then .node none (tSet d (k / 2) cl .leaf) .leaf
      else .node none .leaf (tSet d (k / 2) cl .leaf)
  | d + 1, k, cl, .node v l r =>
      if k % 2 == 0 then .node v (tSet d (k / 2) cl l) r
      else .node v l (tSet d (k / 2) cl r)

private theorem tGet_tSet (d : ℕ) :
    ∀ (k1 k2 : ℕ) (cl : List ℕ) (t : CTree) (c : List ℕ),
      tGet d k1 (tSet d k2 cl t) = some c → c = cl ∨ tGet d k1 t = some c := by
  induction d with
  | zero =>
    intro k1 k2 cl t c h
    cases t <;> simp only [tSet, tGet, Option.some.injEq] at h
    · exact Or.inl h.symm
    · exact Or.inl h.symm
  | succ d ih =>
    intro k1 k2 cl t c h
    cases t with
    | leaf =>
      simp only [tSet] at h
      split at h <;> simp only [tGet] at h
      · split at h
        · rcases ih (k1 / 2) (k2 / 2) cl .leaf c h with rfl | h0
          · exact Or.inl rfl
          · simp [tGet] at h0
        · simp at h
      · split at h
        · simp at h
        · rcases ih (k1 / 2) (k2 / 2) cl .leaf c h with rfl | h0
          · exact Or.inl rfl
          · simp [tGet] at h0
    | node v l r =>
      simp only [tSet] at h
      split at h <;> simp only [tGet] at h
      · split at h
        · rcases ih (k1 / 2) (k2 / 2) cl l c h with rfl | h0
          · exact Or.inl rfl
          · right; simp [tGet, *]
        · right; simp [tGet, *]
      · split at h
        · right; simp [tGet, *]
        · rcases ih (k1 / 2) (k2 / 2) cl r c h with rfl | h0
          · exact Or.inl rfl
          · right; simp [tGet, *]

private def treeSat (p q : ℕ → ℕ) (t : CTree) : Prop :=
  ∀ k c, tGet DEPTH k t = some c → clauseSat p q c

private theorem treeSat_tSet {p q : ℕ → ℕ} {t : CTree} {k : ℕ} {cl : List ℕ}
    (ht : treeSat p q t) (hcl : clauseSat p q cl) : treeSat p q (tSet DEPTH k cl t) := by
  intro k1 c h
  rcases tGet_tSet DEPTH k1 k cl t c h with rfl | h0
  · exact hcl
  · exact ht k1 c h0

private def insertAll (idx : ℕ) (t : CTree) : List (List ℕ) → CTree
  | [] => t
  | cl :: rest => insertAll (idx + 1) (tSet DEPTH idx cl t) rest

private theorem treeSat_insertAll {p q : ℕ → ℕ} (cls : List (List ℕ)) :
    ∀ (idx : ℕ) (t : CTree), treeSat p q t → (∀ cl ∈ cls, clauseSat p q cl) →
      treeSat p q (insertAll idx t cls) := by
  induction cls with
  | nil => intro _ t ht _; exact ht
  | cons cl rest ih =>
    intro idx t ht hcls
    apply ih (idx + 1) (tSet DEPTH idx cl t)
    · exact treeSat_tSet ht (hcls cl (by simp))
    · intro c hc; exact hcls c (by simp [hc])

private def initList : List (List ℕ) :=
  let starts := [[4 * S1], [4 * S2 + 2]]
  let disjs := (List.range NV).map (fun v => [4 * v + 1, 4 * v + 3])
  let stepP := (List.range NV).map (fun v => (4 * v + 1) :: (N.getD v []).map (fun w => 4 * w))
  let stepQ := (List.range NV).map (fun v => (4 * v + 3) :: (N.getD v []).map (fun w => 4 * w + 2))
  starts ++ disjs ++ stepP ++ stepQ

private def initTree : CTree := insertAll 0 .leaf initList

private theorem initList_sat (p q : ℕ → ℕ)
    (hp0 : p 0 = S1) (hq0 : q 0 = S2)
    (hstep : ∀ i : ℕ, p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])
    (hdisj : ∀ i j : ℕ, p i ≠ q j) :
    ∀ cl ∈ initList, clauseSat p q cl := by
  classical
  intro cl hmem
  simp only [initList, List.mem_append, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with (((rfl | rfl) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩) | ⟨v, _, rfl⟩
  · exact ⟨4 * S1, by simp, litSat_posP p q S1 ⟨0, hp0⟩⟩
  · exact ⟨4 * S2 + 2, by simp, litSat_posQ p q S2 ⟨0, hq0⟩⟩
  · by_cases hp : ∃ i, p i = v
    · rcases hp with ⟨i, hi⟩
      have hnq : ¬ ∃ j, q j = v := by
        rintro ⟨j, hj⟩
        exact hdisj i j (hi.trans hj.symm)
      exact ⟨4 * v + 3, by simp, litSat_negQ p q v hnq⟩
    · exact ⟨4 * v + 1, by simp, litSat_negP p q v hp⟩
  · by_cases hp : ∃ i, p i = v
    · rcases hp with ⟨i, hi⟩
      have hnxt : p (i + 1) ∈ N.getD v [] := by rw [← hi]; exact (hstep i).1
      refine ⟨4 * p (i + 1), ?_, litSat_posP p q (p (i + 1)) ⟨i + 1, rfl⟩⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨p (i + 1), hnxt, rfl⟩)
    · exact ⟨4 * v + 1, List.mem_cons_self, litSat_negP p q v hp⟩
  · by_cases hq : ∃ j, q j = v
    · rcases hq with ⟨j, hj⟩
      have hnxt : q (j + 1) ∈ N.getD v [] := by rw [← hj]; exact (hstep j).2
      refine ⟨4 * q (j + 1) + 2, ?_, litSat_posQ p q (q (j + 1)) ⟨j + 1, rfl⟩⟩
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨q (j + 1), hnxt, rfl⟩)
    · exact ⟨4 * v + 3, List.mem_cons_self, litSat_negQ p q v hq⟩

private def inList (x : ℕ) : List ℕ → Bool
  | [] => false
  | y :: ys => if x == y then true else inList x ys

private theorem mem_of_inList {x : ℕ} : ∀ {l : List ℕ}, inList x l = true → x ∈ l
  | [], h => by simp [inList] at h
  | y :: ys, h => by
    simp only [inList] at h
    split at h
    · rename_i heq
      rw [beq_iff_eq.mp heq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (mem_of_inList h)

private def allFals (p q : ℕ → ℕ) (fals : List ℕ) : Prop :=
  ∀ l ∈ fals, litSat p q l = false

private def findUnfals (fals : List ℕ) (cl : List ℕ) : List ℕ :=
  cl.filter (fun l => !(inList l fals))

private theorem clauseSat_of_findUnfals {p q : ℕ → ℕ} {fals cl : List ℕ}
    (hf : allFals p q fals) (hsat : clauseSat p q cl) :
    ∃ l ∈ findUnfals fals cl, litSat p q l = true := by
  rcases hsat with ⟨l, hl, hlt⟩
  refine ⟨l, ?_, hlt⟩
  simp only [findUnfals, List.mem_filter, Bool.not_eq_true']
  refine ⟨hl, ?_⟩
  cases hin : inList l fals with
  | false => rfl
  | true =>
    have := hf l (mem_of_inList hin)
    rw [hlt] at this
    cases this

private def checkHints (db : CTree) (fals : List ℕ) : List ℕ → Bool
  | [] => false
  | cid :: rest =>
    match tGet DEPTH cid db with
    | none => false
    | some c =>
      match findUnfals fals c with
      | [] => true
      | [u] => checkHints db (negLit u :: fals) rest
      | _ => false

private theorem checkHints_sound (p q : ℕ → ℕ) (db : CTree) (hdb : treeSat p q db) :
    ∀ (hints : List ℕ) (fals : List ℕ),
      allFals p q fals → checkHints db fals hints = true → False := by
  intro hints
  induction hints with
  | nil => intro _ _ h; simp [checkHints] at h
  | cons cid rest ih =>
    intro fals hf hok
    simp only [checkHints] at hok
    cases hget : tGet DEPTH cid db with
    | none => simp [hget] at hok
    | some c =>
      simp only [hget] at hok
      have hsat := hdb cid c hget
      have hunf := clauseSat_of_findUnfals hf hsat
      cases hfu : findUnfals fals c with
      | nil =>
        rw [hfu] at hunf
        rcases hunf with ⟨_, hmem, _⟩
        cases hmem
      | cons u tail =>
        cases tail with
        | nil =>
          simp only [hfu] at hok hunf
          rcases hunf with ⟨l, hl, hlt'⟩
          rw [List.mem_singleton.mp hl] at hlt'
          have hneg : litSat p q (negLit u) = false := by
            rw [litSat_negLit, hlt']; rfl
          refine ih (negLit u :: fals) ?_ hok
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hneg
          · exact hf x hx'
        | cons _ _ =>
          simp [hfu] at hok

private def checkProof (nextId : ℕ) (db : CTree) : List (List ℕ × List ℕ) → Bool
  | [] => false
  | (cl, hints) :: rest =>
    if checkHints db cl hints then
      if cl.isEmpty then true
      else checkProof (nextId + 1) (tSet DEPTH nextId cl db) rest
    else false

private theorem checkProof_sound (p q : ℕ → ℕ) :
    ∀ (steps : List (List ℕ × List ℕ)) (nextId : ℕ) (db : CTree),
      treeSat p q db → checkProof nextId db steps = true → False := by
  intro steps
  induction steps with
  | nil => intro _ _ _ h; simp [checkProof] at h
  | cons st rest ih =>
    rcases st with ⟨cl, hints⟩
    intro nextId db hdb hok
    simp only [checkProof] at hok
    split at hok
    · rename_i hch
      have hcl_sat : clauseSat p q cl := by
        by_contra hnot
        have hall : allFals p q cl := by
          intro l hl
          cases hval : litSat p q l with
          | false => rfl
          | true => exact absurd ⟨l, hl, hval⟩ hnot
        exact checkHints_sound p q db hdb hints cl hall hch
      split at hok
      · rename_i hemp
        have hnil : cl = [] := List.isEmpty_iff.mp hemp
        subst hnil
        rcases hcl_sat with ⟨_, hmem, _⟩
        cases hmem
      · exact ih (nextId + 1) (tSet DEPTH nextId cl db) (treeSat_tSet hdb hcl_sat) hok
    · cases hok

private def lratSteps : List (List ℕ × List ℕ) := [([33, 43, 26, 40, 20, 12], [10, 30, 31, 16, 36, 55, 21, 60, 59, 54, 53, 52, 58, 57]), ([70, 63, 46], [58, 57]), ([23, 26, 29, 12], [7, 47, 12, 62, 29, 14, 53, 52, 63, 19, 34, 15, 35, 36, 21, 59, 60]), ([5], [0, 1, 2, 4, 3, 23, 9, 44, 48, 5, 64, 45, 46, 11, 51, 30, 16, 29, 35, 14, 34, 53, 19, 63, 61, 52, 56]), ([25, 47], [0, 1, 2, 65, 22, 7, 8, 28, 53, 9, 14, 44, 29, 5, 45, 30, 46, 11]), ([68, 44, 61], [37, 38]), ([34, 31, 42, 70, 69], [49, 54, 15, 55, 56, 21, 39, 40]), ([14, 69, 42, 70], [0, 1, 65, 22, 7, 44, 68, 10, 50, 51, 16, 56, 35, 21, 39, 40]), ([47], [0, 2, 65, 22, 7, 13, 66, 27, 12, 32, 67, 19, 69, 5, 45, 46, 11, 51, 30, 16, 56, 35, 21, 39, 40]), ([78, 54, 71], [60, 59]), ([57, 76, 34, 68], [0, 1, 2, 65, 22, 7, 16, 36, 51, 46, 45, 44, 9, 49, 28, 14, 33, 67, 32]), ([15, 33], [0, 2, 65, 22, 7, 5, 45, 30, 46, 11]), ([33, 68], [0, 1, 65, 22, 10, 73, 44, 9, 49, 28, 14, 27, 33, 67, 32]), ([48, 68, 32], [0, 65, 22, 29, 28, 27, 33, 67, 32]), ([71], [0, 2, 65, 22, 7, 19, 74, 75, 34, 15, 35, 71, 16, 21, 51, 72, 46, 50, 45]), ([69], [0, 2, 65, 22, 7, 70, 76, 63, 52, 69, 45, 73, 46, 51, 16, 56, 35, 21, 40, 39]), ([], [0, 1, 2, 65, 22, 7, 77, 74, 75, 14, 34, 35, 16, 51, 46, 45, 44, 50, 49])]

set_option maxHeartbeats 2000000 in
private theorem proof_ok : checkProof initList.length initTree lratSteps = true := by decide +kernel

end PEqualNP.Outside.L_lib_28165_aux

set_option maxHeartbeats 2000000 in
theorem PEqualNP.Outside.L_lib_28165 : (
let N : List (List ℕ) := [[1, 5], [2, 7], [3, 7], [4, 5], [0, 9], [6, 10], [1, 7], [8, 12], [3, 9], [5, 14], [11, 15], [6, 12], [13, 17], [8, 14], [10, 19], [16, 17], [11, 17], [18, 19], [13, 19], [1, 15]]
¬ (∃ p q : ℕ → ℕ, p 0 = 0 ∧ q 0 = 2 ∧
      (∀ i : ℕ, (p (i + 1) ∈ N.getD (p i) [] ∧ q (i + 1) ∈ N.getD (q i) [])) ∧
      (∀ i j : ℕ, p i ≠ q j))
) := by
  open PEqualNP.Outside.L_lib_28165_aux in
  dsimp only
  rintro ⟨p, q, hp0, hq0, hstep, hdisj⟩
  have hdb : treeSat p q initTree :=
    treeSat_insertAll initList 0 .leaf (fun _ _ h => by cases h) (initList_sat p q hp0 hq0 hstep hdisj)
  exact checkProof_sound p q lratSteps initList.length initTree hdb proof_ok
