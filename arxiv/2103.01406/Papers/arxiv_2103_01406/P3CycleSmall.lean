module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Haythorpe, Alex Newcombe, "The
   Secure Domination Number of Cartesian Products of Small Graphs with Paths and Cycles",
   arXiv:2103.01406, https://arxiv.org/abs/2103.01406. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2103_01406.P3CycleStructural

/-!
# Exact Values of $\gamma_s(P_3 \mathbin{\square} C_n)$: Congruence Classes and $n \le 8$

Uniform exact formulas for $\gamma_s(P_3 \mathbin{\square} C_n)$ when $n \equiv 0 \pmod{3}$
(`3 ≤ n`), $n \equiv 2 \pmod{3}$ (`11 ≤ n`), and $n \in \{4, 5, 7, 8\}$, together with
allocation-free window checkers (`win5Bool`, `pairDomZero`, `fastCycleSecure2`) and local window
constraints around empty columns, formalized in Lean with standard Lean axioms.

## Main declarations

- **Congruence-class exact formulas**: `gamma_p3_cycle_mod_zero`, `gamma_p3_cycle_mod_two`.
- **Small sporadic values (`n ≤ 8`)**: `gamma_p3_cycle_four_five_seven_eight`.
- **Allocation-free checkers**: `maskWt`, `pairDomZero`, `win5Bool`,
  `win5Bool_of_fastWindowInterior`, `fastCycleSecure2`, `fastCycleSecure2_eq_fastCycleSecure`.
- **Window constraints around type-`0` columns**: `card_around_zero_ge_three`,
  `not_win6_t2_zero_t1_t1`.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): verification of `\label{thm-P3Cn}` for $n \equiv 0, 2 \pmod{3}$ and
  $n \in \{4, 5, 7, 8\}$ (`sdresultsels.tex`, lines 453–460 and 620–627).

## Formalization notes

None (the source invokes `\cite{burdett}` for $n \le 26$; here every case is proved directly).
-/

public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Exact Congruence-Class Formulas (`n % 3 = 0`, `n % 3 = 2`, and `n ∈ {4, 5, 7, 8}`) -/

section CongruenceAndVerySmall

/-- Exact secure domination number of $P_3 \mathbin{\square} C_n$ whenever `3 ≤ n` and
$n \equiv 0 \pmod{3}$: $\gamma_s(P_3 \mathbin{\square} C_n) = n$. -/
theorem gamma_p3_cycle_mod_zero {n : ℕ} (hn : 3 ≤ n) (hmod : n % 3 = 0) :
    secureDominationNumber (pathGraph 3 □ cycleGraph n) = n := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le hn
    rw [ceil_div_three] at hle
    omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph n) (m := n - 1)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    have hbal := balance_fin3 S
    have hm0 : 1 ≤ typeCount S 0 := by omega
    rw [typeCount_def] at hm0
    obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hm0
    have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀).2
    let S' := S.map (cylColRot n z₀.val).toEquiv.toEmbedding
    have hS' := isSecure_map_cylColRot (s := z₀.val) hS
    have hcard' : S'.card = n - 1 := (Finset.card_map _).trans hcard
    have h0' : colType S' ⟨0, by omega⟩ = 0 := by
      rw [colType_map_cylColRot (by omega)]
      exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
    obtain ⟨T, hTsec, hTcard, _⟩ :=
      cycle_trim_to_path (by omega) (l := 1) le_rfl (by omega) hS' h0' h0'
    rw [Fin.sum_univ_one] at hTcard
    change T.card + colType S' ⟨0, by omega⟩ = S'.card at hTcard
    rw [h0', add_zero, hcard'] at hTcard
    have hTge := succ_le_secureDominationNumber_pathGraph_three_boxProd_pathGraph
      (n := n - 1) (by omega)
    have hTle := secureDominationNumber_le_of_isSecureDominatingSet hTsec
    omega

/-- Exact secure domination number of $P_3 \mathbin{\square} C_n$ whenever `11 ≤ n` and
$n \equiv 2 \pmod{3}$: $\gamma_s(P_3 \mathbin{\square} C_n) = n + 1$. -/
theorem gamma_p3_cycle_mod_two {n : ℕ} (hn : 11 ≤ n) (hmod : n % 3 = 2) :
    secureDominationNumber (pathGraph 3 □ cycleGraph n) = n + 1 := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := n) (by omega)
    rw [ceil_div_three] at hle
    omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph n) (m := n)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    have hbal := balance_fin3 S
    by_cases hm0 : typeCount S 0 = 0
    · have hm2 : typeCount S 2 = 0 := by omega
      have hm3 : typeCount S 3 = 0 := by omega
      have hall : ∀ i : Fin n, colType S i = 1 := fun i ↦ by
        have hle3 : colType S i ≤ 3 := by simpa using colType_le_card S i
        have hne0 : colType S i ≠ 0 := fun h ↦ by have := le_typeCount_of_mem h; omega
        have hne2 : colType S i ≠ 2 := fun h ↦ by have := le_typeCount_of_mem h; omega
        have hne3 : colType S i ≠ 3 := fun h ↦ by have := le_typeCount_of_mem h; omega
        omega
      have hdiv := mod_three_eq_zero_of_forall_colType_one hS hall
      omega
    · have hm0_pos : 0 < typeCount S 0 := Nat.pos_of_ne_zero hm0
      rw [typeCount_def] at hm0_pos
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hm0_pos
      have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀).2
      let S' := S.map (cylColRot n z₀.val).toEquiv.toEmbedding
      have hS' := isSecure_map_cylColRot (s := z₀.val) hS
      have hcard' : S'.card = n := (Finset.card_map _).trans hcard
      have h0' : colType S' ⟨0, by omega⟩ = 0 := by
        rw [colType_map_cylColRot (by omega)]
        exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
      obtain ⟨T, hTsec, hTcard, _⟩ :=
        cycle_trim_to_path (by omega) (l := 1) le_rfl (by omega) hS' h0' h0'
      rw [Fin.sum_univ_one] at hTcard
      change T.card + colType S' ⟨0, by omega⟩ = S'.card at hTcard
      rw [h0', add_zero, hcard'] at hTcard
      have hpath := secureDominationNumber_pathGraph_three_boxProd_pathGraph (n := n - 1)
        (by omega)
      simp only [show ¬ (n - 1 ≤ 7 ∨ n - 1 = 9) by omega, ite_false] at hpath
      have hTle := secureDominationNumber_le_of_isSecureDominatingSet hTsec
      omega

private lemma zero_cons_validPathCols_not_cycle_bool :
    ([3, 4, 6, 7] : List ℕ).all (fun m ↦
      (validPathCols m).all fun l ↦ !(fastCycleSecure (0 :: l))) = true := by
  decide

/-- Exact secure domination number for `n ∈ {4, 5, 7, 8}`:
$\gamma_s(P_3 \mathbin{\square} C_n) = n + 1$. -/
theorem gamma_p3_cycle_four_five_seven_eight {n : ℕ}
    (hn : n = 4 ∨ n = 5 ∨ n = 7 ∨ n = 8) :
    secureDominationNumber (pathGraph 3 □ cycleGraph n) = n + 1 := by
  refine le_antisymm ?_ ?_
  · rcases hn with rfl | rfl | rfl | rfl
    · exact (secureDominationNumber_boxProd_cycleGraph_le_pathGraph (pathGraph 3) 4).trans
        (secureDominationNumber_p3_le_succ_of_small (by omega) (Or.inl (by omega)))
    · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 5) (by omega)
      rw [ceil_div_three] at hle; omega
    · exact (secureDominationNumber_boxProd_cycleGraph_le_pathGraph (pathGraph 3) 7).trans
        (secureDominationNumber_p3_le_succ_of_small (by omega) (Or.inl (by omega)))
    · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 8) (by omega)
      rw [ceil_div_three] at hle; omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph n) (m := n)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    have hbal := balance_fin3 S
    by_cases hm0 : typeCount S 0 = 0
    · have hm2 : typeCount S 2 = 0 := by omega
      have hm3 : typeCount S 3 = 0 := by omega
      have hall : ∀ i : Fin n, colType S i = 1 := fun i ↦ by
        have hle3 : colType S i ≤ 3 := by simpa using colType_le_card S i
        have hne0 : colType S i ≠ 0 := fun h ↦ by have := le_typeCount_of_mem h; omega
        have hne2 : colType S i ≠ 2 := fun h ↦ by have := le_typeCount_of_mem h; omega
        have hne3 : colType S i ≠ 3 := fun h ↦ by have := le_typeCount_of_mem h; omega
        omega
      have hdiv := mod_three_eq_zero_of_forall_colType_one hS hall
      omega
    · have hm0_pos : 0 < typeCount S 0 := Nat.pos_of_ne_zero hm0
      rw [typeCount_def] at hm0_pos
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp hm0_pos
      have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀).2
      let S' := S.map (cylColRot n z₀.val).toEquiv.toEmbedding
      have hS' := isSecure_map_cylColRot (s := z₀.val) hS
      have hcard' : S'.card = n := (Finset.card_map _).trans hcard
      have h0' : colType S' ⟨0, by omega⟩ = 0 := by
        rw [colType_map_cylColRot (by omega)]
        exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
      obtain ⟨T, hTsec, hTcard, hTmask⟩ :=
        cycle_trim_to_path (by omega) (l := 1) le_rfl (by omega) hS' h0' h0'
      rw [Fin.sum_univ_one] at hTcard
      change T.card + colType S' ⟨0, by omega⟩ = S'.card at hTcard
      rw [h0', add_zero, hcard'] at hTcard
      have hT_mem := mem_validPathCols_of_card_eq_succ (m := n - 1) (by omega) (by omega)
        hTsec (by omega)
      have hcons : List.ofFn (colMask S') = 0 :: List.ofFn (colMask T) := by
        obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        subst hm
        change colType S' 0 = 0 at h0'
        rw [List.ofFn_succ, colMask_eq_zero_iff.mpr h0']
        congr 1
        apply List.ext_getElem?
        intro j
        by_cases hj : j < m
        · have hj' : j < m + 1 - 1 := by omega
          simp only [List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true hj),
            dite_eq_left_of_eq_true (eq_true hj')]
          congr 1
          convert (hTmask ⟨j, hj'⟩).symm using 2
          ext; simp [add_comm]
        · have hj' : ¬ j < m + 1 - 1 := by omega
          simp only [List.getElem?_ofFn, dite_eq_right_of_eq_false (eq_false hj),
            dite_eq_right_of_eq_false (eq_false hj')]
      have hcyc := fastCycleSecure_ofFn (by omega) hS'
      rw [hcons] at hcyc
      have hm_mem : n - 1 ∈ ([3, 4, 6, 7] : List ℕ) := by
        rcases hn with rfl | rfl | rfl | rfl <;> simp
      have hf := List.all_eq_true.mp
        (List.all_eq_true.mp zero_cons_validPathCols_not_cycle_bool (n - 1) hm_mem)
        _ hT_mem
      rw [hcyc] at hf
      exact Bool.noConfusion hf

end CongruenceAndVerySmall

/-! ### 2. Allocation-Free Window and Cycle Checkers -/

section AllocationFreeCheckers

/-- Kernel-friendly popcount on `Fin 8` matching `fastMaskCard` without `Nat.land`. -/
@[expose] def maskWt : Fin 8 → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 1
  | 5 => 2
  | 6 => 2
  | 7 => 3

lemma maskWt_eq_fastMaskCard (x : Fin 8) : maskWt x = fastMaskCard x := by
  revert x; decide

lemma maskWt_eq_maskCard (x : Fin 8) : maskWt x = maskCard x := by
  revert x; decide

@[simp] lemma maskWt_zero : maskWt 0 = 0 := rfl
@[simp] lemma maskWt_one : maskWt 1 = 1 := rfl
@[simp] lemma maskWt_two : maskWt 2 = 1 := rfl
@[simp] lemma maskWt_three : maskWt 3 = 2 := rfl
@[simp] lemma maskWt_four : maskWt 4 = 1 := rfl
@[simp] lemma maskWt_five : maskWt 5 = 2 := rfl
@[simp] lemma maskWt_six : maskWt 6 = 2 := rfl
@[simp] lemma maskWt_seven : maskWt 7 = 3 := rfl

/-- Kernel-friendly row membership bit on `Fin 8` without `Nat.shiftRight` or `Nat.land`. -/
@[expose] def maskBit : Fin 8 → ℕ → Bool
  | 0, _ => false
  | 1, 0 => true | 1, _ => false
  | 2, 1 => true | 2, _ => false
  | 3, 0 => true | 3, 1 => true | 3, _ => false
  | 4, 2 => true | 4, _ => false
  | 5, 0 => true | 5, 2 => true | 5, _ => false
  | 6, 1 => true | 6, 2 => true | 6, _ => false
  | 7, 0 => true | 7, 1 => true | 7, 2 => true | 7, _ => false

private lemma maskBit_eq_listBit (l : List (Fin 8)) (r c : ℕ) (hr : r < 3) :
    listBit l (r, c) = maskBit (l.getD c 0) r := by
  rw [listBit_def, eq_comm]
  exact maskBit_eq_listBit' (l.getD c 0) r hr
where
  maskBit_eq_listBit' (x : Fin 8) (r : ℕ) (hr : r < 3) :
      maskBit x r = ((x.val >>> r &&& 1) == 1) := by
    rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;> revert x <;> decide

/-- Unpacks a `Fin 8` mask into its three row membership Booleans. -/
@[expose] def maskTriple : Fin 8 → Bool × Bool × Bool
  | 0 => (false, false, false)
  | 1 => (true, false, false)
  | 2 => (false, true, false)
  | 3 => (true, true, false)
  | 4 => (false, false, true)
  | 5 => (true, false, true)
  | 6 => (false, true, true)
  | 7 => (true, true, true)

private lemma maskBit_zero_eq (x : Fin 8) : maskBit x 0 = (maskTriple x).1 := by
  revert x; decide

private lemma maskBit_one_eq (x : Fin 8) : maskBit x 1 = (maskTriple x).2.1 := by
  revert x; decide

private lemma maskBit_two_eq (x : Fin 8) : maskBit x 2 = (maskTriple x).2.2 := by
  revert x; decide

/-- Kernel-friendly check that columns `x` and `y` cover all three rows of an intervening empty
column. -/
@[expose] def pairDomZero (x y : Fin 8) : Bool :=
  let (x0, x1, x2) := maskTriple x
  let (y0, y1, y2) := maskTriple y
  (x0 || y0) && (x1 || y1) && (x2 || y2)

lemma pairDomZero_iff (x y : Fin 8) :
    pairDomZero x y = true ↔ ∀ r : Fin 3, maskMem x r = true ∨ maskMem y r = true := by
  revert x y; decide

private def win5Col (a b c d e : Fin 8) : ℕ → Fin 8
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

private def win5Nb : ℕ → ℕ → List (ℕ × ℕ)
  | 0, 0 => [(1, 0), (0, 1)]
  | 0, 1 => [(1, 1), (0, 0), (0, 2)]
  | 0, 2 => [(1, 2), (0, 1), (0, 3)]
  | 0, 3 => [(1, 3), (0, 2), (0, 4)]
  | 0, _ => [(1, 4), (0, 3)]
  | 1, 0 => [(0, 0), (2, 0), (1, 1)]
  | 1, 1 => [(0, 1), (2, 1), (1, 0), (1, 2)]
  | 1, 2 => [(0, 2), (2, 2), (1, 1), (1, 3)]
  | 1, 3 => [(0, 3), (2, 3), (1, 2), (1, 4)]
  | 1, _ => [(0, 4), (2, 4), (1, 3)]
  | _, 0 => [(1, 0), (2, 1)]
  | _, 1 => [(1, 1), (2, 0), (2, 2)]
  | _, 2 => [(1, 2), (2, 1), (2, 3)]
  | _, 3 => [(1, 3), (2, 2), (2, 4)]
  | _, _ => [(1, 4), (2, 3)]

private lemma win5Nb_eq_natGridNb {r c : ℕ} (hr : r < 3) (hc : c < 5) :
    win5Nb r c = natGridNb 5 r c := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
    rcases (show c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 ∨ c = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> decide

private def fastWin5 (a b c d e : Fin 8) : Bool :=
  ([0, 1, 2] : List ℕ).all fun r ↦
    maskBit c r || (win5Nb r 2).any fun w ↦
      maskBit (win5Col a b c d e w.2) w.1 && (win5Nb w.1 w.2).all fun z ↦
        (z.2 == 0) || (z.2 == 4) ||
          maskBit (win5Col a b c d e z.2) z.1 || (z == (r, 2)) || natGridAdj z (r, 2) ||
          (win5Nb z.1 z.2).any fun u ↦
            maskBit (win5Col a b c d e u.2) u.1 && !(u == w)

private lemma fastWindowInterior_apply (l : List (Fin 8)) :
    fastWindowInterior l =
      let m := l.length
      ([0, 1, 2] : List ℕ).all fun r ↦ (List.range m).all fun c ↦
        decide (c < 2) || decide (m ≤ c + 2) || listBit l (r, c) ||
          (natGridNb m r c).any fun w ↦
            listBit l w && (natGridNb m w.1 w.2).all fun z ↦
              decide (z.2 = 0) || decide (m ≤ z.2 + 1) ||
                listBit l z || (z == (r, c)) || natGridAdj z (r, c) ||
                (natGridNb m z.1 z.2).any fun u ↦ listBit l u && !(u == w) := rfl

private lemma fastWin5_of_fastWindowInterior {a b c d e : Fin 8}
    (h : fastWindowInterior [a, b, c, d, e] = true) :
    fastWin5 a b c d e = true := by
  have hget : ∀ c' : ℕ, c' < 5 → ([a, b, c, d, e] : List (Fin 8)).getD c' 0 =
      win5Col a b c d e c' := by
    intro c' hc'
    rcases (show c' = 0 ∨ c' = 1 ∨ c' = 2 ∨ c' = 3 ∨ c' = 4 by omega) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [fastWindowInterior_apply] at h
  simp only [List.length_cons, List.length_nil] at h
  simp only [fastWin5, List.all_eq_true]
  intro r hr
  have hr_lt : r < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  have hc2 := List.all_eq_true.mp (List.all_eq_true.mp h r hr) 2 (by simp)
  simp only [Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    List.all_eq_true] at hc2 ⊢
  rcases hc2 with ((hlt | hge) | hc) | ⟨w, hw, hbw, hz⟩
  · omega
  · omega
  · left; rwa [maskBit_eq_listBit [a, b, c, d, e] r 2 hr_lt] at hc
  · right
    have hw_b := natGridNb_bounds hr_lt (by omega : 2 < 5) hw
    rw [← win5Nb_eq_natGridNb hr_lt (by omega : 2 < 5)] at hw
    refine ⟨w, hw, ?_, fun z hzw ↦ ?_⟩
    · rwa [← hget w.2 hw_b.2, ← maskBit_eq_listBit [a, b, c, d, e] w.1 w.2 hw_b.1]
    · rw [win5Nb_eq_natGridNb hw_b.1 hw_b.2] at hzw
      have hz_b := natGridNb_bounds hw_b.1 hw_b.2 hzw
      rcases hz z hzw with ((((hz0 | hzm) | hzb) | hzv) | hza) | ⟨u, hu, hub, huw⟩
      · left; left; left; left; left; exact beq_iff_eq.mpr hz0
      · left; left; left; left; right; exact beq_iff_eq.mpr (by omega)
      · left; left; left; right
        rwa [← hget z.2 hz_b.2, ← maskBit_eq_listBit _ z.1 z.2 hz_b.1]
      · left; left; right; exact hzv
      · left; right; exact hza
      · have hu_b := natGridNb_bounds hz_b.1 hz_b.2 hu
        rw [← win5Nb_eq_natGridNb hz_b.1 hz_b.2] at hu
        right
        exact ⟨u, hu, by rwa [← hget u.2 hu_b.2, ← maskBit_eq_listBit _ u.1 u.2 hu_b.1], huw⟩

/-- Allocation-free Boolean `5`-column window interior check on `[a, b, c, d, e]`. -/
@[expose] def win5Bool (a b c d e : Fin 8) : Bool :=
  let (a0, a1, a2) := maskTriple a
  let (b0, b1, b2) := maskTriple b
  let (c0, c1, c2) := maskTriple c
  let (d0, d1, d2) := maskTriple d
  let (e0, e1, e2) := maskTriple e
  let r0 := c0 ||
    (c1 && (c2 || b2 || d2) && (b1 || b0 || b2 || a1) && (d1 || d0 || d2 || e1)) ||
    (b0 && (b1 || b2 || c1 || a1)) ||
    (d0 && (d1 || d2 || c1 || e1))
  let r1 := c1 ||
    (c0 && (b0 || b1 || a0) && (d0 || d1 || e0)) ||
    (c2 && (b2 || b1 || a2) && (d2 || d1 || e2)) ||
    (b1 && (b0 || c0 || a0) && (b2 || c2 || a2)) ||
    (d1 && (d0 || c0 || e0) && (d2 || c2 || e2))
  let r2 := c2 ||
    (c1 && (c0 || b0 || d0) && (b1 || b0 || b2 || a1) && (d1 || d0 || d2 || e1)) ||
    (b2 && (b1 || b0 || c1 || a1)) ||
    (d2 && (d1 || d0 || c1 || e1))
  r0 && r1 && r2

private lemma prod_beq_eq {a b c d : ℕ} :
    (((a, b) : ℕ × ℕ) == (c, d)) = (a == c && b == d) := rfl

private lemma fastWin5_eq_win5Bool (a b c d e : Fin 8) :
    fastWin5 a b c d e = win5Bool a b c d e := by
  dsimp only [fastWin5, win5Bool]
  simp only [List.all_cons, List.all_nil, Bool.and_true, win5Nb, win5Col, List.any_cons,
    List.any_nil, Bool.or_false, natGridAdj_def, prod_beq_eq, Nat.reduceAdd, Nat.reduceBEq,
    Bool.true_and, Bool.and_false, Bool.and_true, Bool.not_true, Bool.not_false,
    Bool.true_or, Bool.or_true, Bool.false_or, maskBit_zero_eq, maskBit_one_eq, maskBit_two_eq,
    Bool.or_assoc, Bool.and_assoc]
  rw [Bool.or_comm (maskTriple a).2.1 (maskTriple c).2.1,
    Bool.or_comm (maskTriple a).1 (maskTriple c).1,
    Bool.or_comm (maskTriple a).2.2 (maskTriple c).2.2]

lemma win5Bool_of_fastWindowInterior {a b c d e : Fin 8}
    (h : fastWindowInterior [a, b, c, d, e] = true) :
    win5Bool a b c d e = true :=
  (fastWin5_eq_win5Bool a b c d e).symm.trans (fastWin5_of_fastWindowInterior h)

/-- Allocation-free variant of `fastCycleSecure` using `maskBit` instead of `Nat.shiftRight` and
`Nat.land`. -/
@[expose] def fastCycleSecure2 (l : List (Fin 8)) : Bool :=
  let n := l.length
  ([0, 1, 2] : List ℕ).all fun r ↦ (List.range n).all fun c ↦
    maskBit (l.getD c 0) r || (natCycleNb n r c).any fun w ↦
      maskBit (l.getD w.2 0) w.1 && (natCycleNb n w.1 w.2).all fun z ↦
        maskBit (l.getD z.2 0) z.1 || (z == (r, c)) || natCycleAdj n z (r, c) ||
          (natCycleNb n z.1 z.2).any fun u ↦ maskBit (l.getD u.2 0) u.1 && !(u == w)

private lemma natCycleNb_fst_lt_three {n r c : ℕ} (hr : r < 3) :
    ∀ {p : ℕ × ℕ}, p ∈ natCycleNb n r c → p.1 < 3
  | (p₁, p₂), hp => by
    simp only [natCycleNb, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at hp
    rcases hp with hp | (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl | rfl | rfl <;>
        simp at hp <;> omega
    · exact hr
    · exact hr

private lemma list_all_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.all f = l.all g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.all_cons, h a (by simp), ih (fun x hx ↦ h x (by simp [hx]))]

private lemma list_any_congr {α : Type*} {l : List α} {f g : α → Bool}
    (h : ∀ x ∈ l, f x = g x) : l.any f = l.any g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, h a (by simp), ih (fun x hx ↦ h x (by simp [hx]))]

private lemma fastCycleSecure_apply (l : List (Fin 8)) :
    fastCycleSecure l =
      let n := l.length
      ([0, 1, 2] : List ℕ).all fun r ↦ (List.range n).all fun c ↦
        listBit l (r, c) || (natCycleNb n r c).any fun w ↦
          listBit l w && (natCycleNb n w.1 w.2).all fun z ↦
            listBit l z || (z == (r, c)) || natCycleAdj n z (r, c) ||
              (natCycleNb n z.1 z.2).any fun u ↦ listBit l u && !(u == w) := rfl

lemma fastCycleSecure2_eq_fastCycleSecure (l : List (Fin 8)) :
    fastCycleSecure2 l = fastCycleSecure l := by
  dsimp only [fastCycleSecure2]
  rw [fastCycleSecure_apply]
  refine list_all_congr fun r hr ↦ list_all_congr fun c _ ↦ ?_
  have hr3 : r < 3 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> omega
  rw [maskBit_eq_listBit l r c hr3]
  congr 1
  refine list_any_congr fun w hw ↦ ?_
  have hw3 : w.1 < 3 := natCycleNb_fst_lt_three hr3 hw
  rw [maskBit_eq_listBit l w.1 w.2 hw3]
  congr 1
  refine list_all_congr fun z hz ↦ ?_
  have hz3 : z.1 < 3 := natCycleNb_fst_lt_three hw3 hz
  rw [maskBit_eq_listBit l z.1 z.2 hz3]
  congr 1
  refine list_any_congr fun u hu ↦ ?_
  have hu3 : u.1 < 3 := natCycleNb_fst_lt_three hz3 hu
  rw [maskBit_eq_listBit l u.1 u.2 hu3]

end AllocationFreeCheckers

/-! ### 3. Window Constraints Around Type-`0` Columns -/

section ZeroWindowConstraints

private lemma win5_type0_sum_bool :
    (List.finRange 8).all (fun u ↦ (List.finRange 8).all fun a ↦
      (List.finRange 8).all fun b ↦ (List.finRange 8).all fun v ↦
        !(win5Bool u a 0 b v) || decide (3 ≤ maskWt a + maskWt b)) = true := by
  decide

private lemma not_win6_t2_zero_t1_t1_bool :
    ([3, 5, 6] : List (Fin 8)).all (fun a ↦
      ([1, 2, 4] : List (Fin 8)).all fun b ↦
        ([1, 2, 4] : List (Fin 8)).all fun c ↦
          (List.finRange 8).all fun u ↦ (List.finRange 8).all fun v ↦
            !(fastWindowInterior [u, a, 0, b, c, v])) = true := by
  decide

/-- In any secure dominating set of $P_3 \mathbin{\square} C_k$ (`5 ≤ k`), the two columns
flanking any empty (`0`) column have total cardinality at least `3`. -/
lemma card_around_zero_ge_three {k : ℕ} (hk : 5 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (h0 : colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0) :
    3 ≤ colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ +
      colType S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩ := by
  have hwin := fastWindowInterior_of_isSecure (m := 5) (by omega) hk s hS
  have hlist : (List.ofFn fun i : Fin 5 ↦
      colMask S ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
      [colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩,
       0,
       colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [colMask_eq_zero_iff.mpr h0]
  rw [hlist] at hwin
  have hwin5 := win5Bool_of_fastWindowInterior hwin
  have hb := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp win5_type0_sum_bool
      (colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _))
      (colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _))
      (colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _))
      (colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _)
  simp only [hwin5, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hb
  rw [maskWt_eq_maskCard, maskWt_eq_maskCard,
    ← colType_eq_maskCard_colMask, ← colType_eq_maskCard_colMask] at hb
  exact hb

/-- No secure dominating set of $P_3 \mathbin{\square} C_k$ (`6 ≤ k`) contains the consecutive
column-type pattern `2011`. -/
lemma not_win6_t2_zero_t1_t1 {k : ℕ} (hk : 6 ≤ k) (s : ℕ)
    {S : Finset (Fin 3 × Fin k)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph k) (S : Set (Fin 3 × Fin k)))
    (ha : colType S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩ = 2)
    (h0 : colType S ⟨(s + 2) % k, Nat.mod_lt _ (by omega)⟩ = 0)
    (hb : colType S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩ = 1)
    (hc : colType S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩ = 1) : False := by
  have hwin := fastWindowInterior_of_isSecure (m := 6) (by omega) hk s hS
  have hlist : (List.ofFn fun i : Fin 6 ↦
      colMask S ⟨(s + i.val) % k, Nat.mod_lt _ (by omega)⟩) =
      [colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩,
       0,
       colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩,
       colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ]
    rw [colMask_eq_zero_iff.mpr h0]
  rw [hlist] at hwin
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp not_win6_t2_zero_t1_t1_bool
      (colMask S ⟨(s + 1) % k, Nat.mod_lt _ (by omega)⟩)
      (mem_t2_list (colMask_mem_type2_iff.mpr ha)))
      (colMask S ⟨(s + 3) % k, Nat.mod_lt _ (by omega)⟩)
      (mem_t1_list (colMask_mem_type1_iff.mpr hb)))
      (colMask S ⟨(s + 4) % k, Nat.mod_lt _ (by omega)⟩)
      (mem_t1_list (colMask_mem_type1_iff.mpr hc)))
      (colMask S ⟨(s + 0) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _))
      (colMask S ⟨(s + 5) % k, Nat.mod_lt _ (by omega)⟩) (List.mem_finRange _)
  rw [hwin] at hf; exact Bool.noConfusion hf

end ZeroWindowConstraints

end Papers.arxiv_2103_01406
