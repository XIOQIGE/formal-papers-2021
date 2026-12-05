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

public import Papers.arxiv_2103_01406.P3CycleGap

/-!
# Exact Value at $n = 10$ ($\gamma_s(P_3 \mathbin{\square} C_{10}) = 12$)

Direct elimination of hypothetical size-`11` secure dominating sets on
$P_3 \mathbin{\square} C_{10}$, proving $\gamma_s(P_3 \mathbin{\square} C_{10}) = 12$, formalized in
Lean with standard Lean axioms.

## Main declarations

- Certified `m₀ = 0`, `m₀ = 1`, and adjacent-`00` checks for `k = 10`.
- Gap DFS checks `runCheckGap_k10_*` across all `1 ≤ m ≤ 7`.
- `gamma_p3_cycle_ten`: $\gamma_s(P_3 \mathbin{\square} C_{10}) = 12$.

## Source correspondence

- Section 7 (`P_3 \Box C_n`): verification of `\label{thm-P3Cn}` at $n = 10$ (`sdresultsels.tex`,
  line 627).

## Formalization notes

None (the source invokes `\cite{burdett}` for $n \le 26$; here $n = 10$ is proved directly).
-/

public section

namespace Papers.arxiv_2103_01406

open SimpleGraph

/-! ### 1. Exact Value at $n = 10$ ($\gamma_s(P_3 \mathbin{\square} C_{10}) = 12$) -/

section CaseTen

private lemma k10_m0_zero_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun a ↦ ([1, 2, 4] : List (Fin 8)).all fun b ↦
      ([1, 2, 4] : List (Fin 8)).all fun c ↦ ([3, 5, 6] : List (Fin 8)).all fun d ↦
        !(fastCycleSecure2 [a, b, c, a, b, c, a, b, c, d])) = true := by
  decide

private lemma k10_m0_one_m3_one_bool :
    ([1, 2, 4] : List (Fin 8)).all (fun a ↦ ([1, 2, 4] : List (Fin 8)).all fun b ↦
      ([1, 2, 4] : List (Fin 8)).all fun c ↦ ([1, 2, 4] : List (Fin 8)).all fun d ↦
        ([1, 2, 4] : List (Fin 8)).all fun e ↦
          !(fastCycleSecure2 [0, 7, a, b, c, a, b, c, d, e])) = true := by
  decide

private lemma k10_m0_one_m2_two_ends_bool :
    ([3, 5, 6] : List (Fin 8)).all (fun d₁ ↦ ([3, 5, 6] : List (Fin 8)).all fun d₂ ↦
      ([1, 2, 4] : List (Fin 8)).all fun a ↦ ([1, 2, 4] : List (Fin 8)).all fun b ↦
        (a == b) || ([1, 2, 4] : List (Fin 8)).all fun c ↦ (b == c) || (a == c) ||
          ([1, 2, 4] : List (Fin 8)).all fun x₇ ↦ (b == x₇) ||
            ([1, 2, 4] : List (Fin 8)).all fun x₈ ↦ (x₇ == x₈) ||
              !(fastCycleSecure2 [0, d₁, a, b, c, a, b, x₇, x₈, d₂])) = true := by
  decide

private lemma k10_m0_one_m2_two_pen_bool :
    ([3, 5, 6] : List (Fin 8)).all (fun d₁ ↦ ([3, 5, 6] : List (Fin 8)).all fun d₂ ↦
      ([1, 2, 4] : List (Fin 8)).all fun a ↦ ([1, 2, 4] : List (Fin 8)).all fun b ↦
        (a == b) || ([1, 2, 4] : List (Fin 8)).all fun c ↦ (b == c) || (a == c) ||
          ([1, 2, 4] : List (Fin 8)).all fun x₆ ↦ (a == x₆) ||
            ([1, 2, 4] : List (Fin 8)).all fun x₇ ↦ (x₆ == x₇) ||
              ([1, 2, 4] : List (Fin 8)).all fun x₉ ↦
                !(fastCycleSecure2 [0, d₁, a, b, c, a, x₆, x₇, d₂, x₉])) = true := by
  decide

private def check00K10Aux : ℕ → ℕ → Fin 8 → Fin 8 → Fin 8 → Fin 8 → List (Fin 8) → Bool
  | 0, rem, w₃, w₂, w₁, w₀, revAcc =>
    if rem == 0 then
      if !win5Bool w₃ w₂ w₁ w₀ 7 then true
      else if !win5Bool w₂ w₁ w₀ 7 0 then true
      else if !win5Bool w₁ w₀ 7 0 0 then true
      else if !win5Bool w₀ 7 0 0 7 then true
      else !(fastCycleSecure2 ([0, 0, 7] ++ revAcc.reverse ++ [7]))
    else true
  | left + 1, rem, w₃, w₂, w₁, w₀, revAcc =>
    (List.finRange 8).all fun x ↦
      let w := maskWt x
      if rem < w ∨ w + 3 * left < rem then true
      else if !win5Bool w₃ w₂ w₁ w₀ x then true
      else check00K10Aux left (rem - w) w₂ w₁ w₀ x (x :: revAcc)

private lemma check00K10Aux_succ (left rem : ℕ) (w₃ w₂ w₁ w₀ : Fin 8)
    (revAcc : List (Fin 8)) :
    check00K10Aux (left + 1) rem w₃ w₂ w₁ w₀ revAcc =
      (List.finRange 8).all fun x ↦
        let w := maskWt x
        if rem < w ∨ w + 3 * left < rem then true
        else if !win5Bool w₃ w₂ w₁ w₀ x then true
        else check00K10Aux left (rem - w) w₂ w₁ w₀ x (x :: revAcc) := rfl

private def check00K10At (c₃ : Fin 8) : Bool :=
  let w := maskWt c₃
  if 5 < w then true
  else if !win5Bool 7 0 0 7 c₃ then true
  else check00K10Aux 5 (5 - w) 0 0 7 c₃ [c₃]

private def check00K10ZeroAt (c₄ : Fin 8) : Bool :=
  let w := maskWt c₄
  if 5 < w ∨ w + 12 < 5 then true
  else if !win5Bool 0 0 7 0 c₄ then true
  else check00K10Aux 4 (5 - w) 0 7 0 c₄ [c₄, 0]

private lemma check00K10_c3_0 : ([0, 1, 2, 3, 4, 5, 6, 7] : List (Fin 8)).all
    check00K10ZeroAt = true := by decide
private lemma check00K10_c3_1 : check00K10At 1 = true := by decide
private lemma check00K10_c3_2 : check00K10At 2 = true := by decide
private lemma check00K10_c3_3 : check00K10At 3 = true := by decide
private lemma check00K10_c3_4 : check00K10At 4 = true := by decide
private lemma check00K10_c3_5 : check00K10At 5 = true := by decide
private lemma check00K10_c3_6 : check00K10At 6 = true := by decide
private lemma check00K10_c3_7 : check00K10At 7 = true := by decide

private lemma check00K10At_sound (c : Fin 8) (hw : win5Bool 7 0 0 7 c = true)
    (hm : ¬ 5 < maskWt c) (hc : check00K10At c = true) :
    check00K10Aux 5 (5 - maskWt c) 0 0 7 c [c] = true := by
  dsimp only [check00K10At] at hc
  rwa [ite_eq_right hm, hw, Bool.not_true, ite_eq_right Bool.false_ne_true] at hc

private lemma check00K10_all_c3 : check00K10Aux 6 5 7 0 0 7 [] = true := by
  rw [check00K10Aux_succ, List.all_eq_true]
  intro c₃ _
  dsimp only
  by_cases h1 : 5 < maskWt c₃ ∨ maskWt c₃ + 3 * 5 < 5
  · simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : win5Bool 7 0 0 7 c₃ = false
    · simp [h2]
    · have hfw : win5Bool 7 0 0 7 c₃ = true := by
        cases hb : win5Bool 7 0 0 7 c₃ <;> simp_all
      simp only [hfw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      fin_cases c₃
      · rw [check00K10Aux_succ, List.all_eq_true]
        intro c₄ _
        have h0 := List.all_eq_true.mp check00K10_c3_0 c₄ (by fin_cases c₄ <;> simp)
        dsimp only [check00K10ZeroAt] at h0
        simpa using h0
      · exact check00K10At_sound 1 hfw (by decide) check00K10_c3_1
      · exact check00K10At_sound 2 hfw (by decide) check00K10_c3_2
      · exact check00K10At_sound 3 hfw (by decide) check00K10_c3_3
      · exact check00K10At_sound 4 hfw (by decide) check00K10_c3_4
      · exact check00K10At_sound 5 hfw (by decide) check00K10_c3_5
      · exact check00K10At_sound 6 hfw (by decide) check00K10_c3_6
      · exact check00K10At_sound 7 hfw (by decide) check00K10_c3_7

private lemma list_get4_of_take4 {L : List (Fin 8)} {a b c d : Fin 8}
    (ht : L.reverse.take 4 = [d, c, b, a]) :
    L.getD (L.length - 4) 0 = a ∧ L.getD (L.length - 3) 0 = b ∧
    L.getD (L.length - 2) 0 = c ∧ L.getD (L.length - 1) 0 = d := by
  have hlen : 4 ≤ L.length := by
    have := congrArg List.length ht; simp at this; omega
  have hdrop : L.drop (L.length - 4) = [a, b, c, d] := by
    have ht' := congrArg List.reverse ht
    rw [List.reverse_take, List.reverse_reverse, List.length_reverse] at ht'
    simpa [min_eq_left hlen] using ht'
  have hidx : ∀ k : ℕ, k < 4 → L.getD (L.length - 4 + k) 0 =
      ([a, b, c, d] : List (Fin 8)).getD k 0 := fun k _ ↦ by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, ← hdrop, List.getElem?_drop]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa using hidx 0 (by omega)
  · rw [show L.length - 3 = L.length - 4 + 1 by omega]; simpa using hidx 1 (by omega)
  · rw [show L.length - 2 = L.length - 4 + 2 by omega]; simpa using hidx 2 (by omega)
  · rw [show L.length - 1 = L.length - 4 + 3 by omega]; simpa using hidx 3 (by omega)

private lemma check00K10Aux_spec :
    ∀ (left rem : ℕ) (w₃ w₂ w₁ w₀ : Fin 8) (revAcc : List (Fin 8)) (f : Fin left → Fin 8),
      (∑ i : Fin left, maskWt (f i)) = rem →
      check00K10Aux left rem w₃ w₂ w₁ w₀ revAcc = true →
      ([7, 0, 0, 7] ++ revAcc.reverse).reverse.take 4 = [w₀, w₁, w₂, w₃] →
      (∀ (j : Fin left),
        let full := [7, 0, 0, 7] ++ revAcc.reverse ++ List.ofFn f
        let off := 4 + revAcc.length + j.val
        win5Bool (full.getD (off - 4) 0) (full.getD (off - 3) 0) (full.getD (off - 2) 0)
          (full.getD (off - 1) 0) (f j) = true) →
      (∀ (w₃' w₂' w₁' w₀' : Fin 8),
        let full := [7, 0, 0, 7] ++ revAcc.reverse ++ List.ofFn f
        full.reverse.take 4 = [w₀', w₁', w₂', w₃'] →
        win5Bool w₃' w₂' w₁' w₀' 7 = true ∧
        win5Bool w₂' w₁' w₀' 7 0 = true ∧
        win5Bool w₁' w₀' 7 0 0 = true ∧
        win5Bool w₀' 7 0 0 7 = true) →
      fastCycleSecure ([0, 0, 7] ++ revAcc.reverse ++ List.ofFn f ++ [7]) = false := by
  intro left
  induction left with
  | zero =>
    intro rem w₃ w₂ w₁ w₀ revAcc f hsum hchk htake _ hwrap
    have hr : rem = 0 := by simpa using hsum.symm
    subst hr
    simp only [List.ofFn_zero, List.append_nil] at hwrap
    obtain ⟨hw1, hw2, hw3, hw4⟩ := hwrap w₃ w₂ w₁ w₀ htake
    simp only [check00K10Aux, beq_self_eq_true, ↓reduceIte, hw1, hw2, hw3, hw4, Bool.not_true,
      Bool.false_eq_true] at hchk
    rw [← fastCycleSecure2_eq_fastCycleSecure]
    simpa [List.ofFn_zero] using hchk
  | succ left ih =>
    intro rem w₃ w₂ w₁ w₀ revAcc f hsum hchk htake hwin hwrap
    let x := f 0
    have hsplit : List.ofFn f = x :: List.ofFn (fun i : Fin left ↦ f i.succ) := by
      rw [List.ofFn_succ]
    have hsum' : maskWt x + ∑ i : Fin left, maskWt (f i.succ) = rem := by
      rwa [Fin.sum_univ_succ] at hsum
    have hrest_le : ∑ i : Fin left, maskWt (f i.succ) ≤ 3 * left := by
      have hcard : ∀ i : Fin left, maskWt (f i.succ) ≤ 3 := fun i ↦ by
        generalize f i.succ = y; revert y; decide
      calc ∑ i : Fin left, maskWt (f i.succ)
          ≤ ∑ _i : Fin left, 3 := Finset.sum_le_sum fun i _ ↦ hcard i
        _ = 3 * left := by simp [mul_comm]
    rw [check00K10Aux_succ] at hchk
    have hchk_x := List.all_eq_true.mp hchk x (List.mem_finRange _)
    have hcond1 : ¬ (rem < maskWt x ∨ maskWt x + 3 * left < rem) := by omega
    simp only [hcond1, ↓reduceIte] at hchk_x
    obtain ⟨h0, h1, h2, h3⟩ := list_get4_of_take4 htake
    have hlen_pre : ([7, 0, 0, 7] ++ revAcc.reverse).length = 4 + revAcc.length := by
      simp; omega
    have hwin0 := hwin 0
    simp only [Fin.val_zero, add_zero] at hwin0
    have hpre_eq : ∀ j < 4 + revAcc.length,
        (([7, 0, 0, 7] ++ revAcc.reverse ++ List.ofFn f).getD j 0) =
          ([7, 0, 0, 7] ++ revAcc.reverse).getD j 0 := fun j hj ↦ by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left
        (by rw [hlen_pre]; exact hj)]
    have hi4 : 4 + revAcc.length - 4 = ([7, 0, 0, 7] ++ revAcc.reverse).length - 4 := by omega
    have hi3 : 4 + revAcc.length - 3 = ([7, 0, 0, 7] ++ revAcc.reverse).length - 3 := by omega
    have hi2 : 4 + revAcc.length - 2 = ([7, 0, 0, 7] ++ revAcc.reverse).length - 2 := by omega
    have hi1 : 4 + revAcc.length - 1 = ([7, 0, 0, 7] ++ revAcc.reverse).length - 1 := by omega
    rw [hpre_eq _ (by omega), hpre_eq _ (by omega), hpre_eq _ (by omega), hpre_eq _ (by omega),
      hi4, hi3, hi2, hi1, h0, h1, h2, h3] at hwin0
    change win5Bool w₃ w₂ w₁ w₀ x = true at hwin0
    rw [hwin0, Bool.not_true, ite_eq_right Bool.false_ne_true] at hchk_x
    have htake' : ([7, 0, 0, 7] ++ (x :: revAcc).reverse).reverse.take 4 = [x, w₀, w₁, w₂] := by
      have ht3 := congrArg (List.take 3) htake
      rw [List.take_take, show min 3 4 = 3 by decide] at ht3
      change (([7, 0, 0, 7] ++ revAcc.reverse).reverse.take 3) = [w₀, w₁, w₂] at ht3
      rw [List.reverse_cons, ← List.append_assoc, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.take_succ_cons, ht3]
    have heq_list : [7, 0, 0, 7] ++ revAcc.reverse ++ List.ofFn f =
        [7, 0, 0, 7] ++ (x :: revAcc).reverse ++ List.ofFn (fun i : Fin left ↦ f i.succ) := by
      rw [hsplit]; simp [List.append_assoc, x]
    have hrec := ih (rem - maskWt x) w₂ w₁ w₀ x (x :: revAcc) (fun i ↦ f i.succ)
      (by omega) hchk_x htake' (fun j ↦ by
        have hj := hwin j.succ
        rw [heq_list] at hj
        simp only [Fin.val_succ, List.length_cons] at hj ⊢
        rw [show 4 + (revAcc.length + 1) + j.val = 4 + revAcc.length + (j.val + 1) by omega]
        exact hj)
      (fun w₃' w₂' w₁' w₀' hw ↦ hwrap w₃' w₂' w₁' w₀' (heq_list ▸ hw))
    have hfinal : [0, 0, 7] ++ revAcc.reverse ++ List.ofFn f ++ [7] =
        [0, 0, 7] ++ (x :: revAcc).reverse ++ List.ofFn (fun i : Fin left ↦ f i.succ) ++ [7] := by
      rw [hsplit]; simp [List.append_assoc, x]
    rwa [hfinal]

private lemma runCheckGap_k10_m1_3 : runCheckGap [3] 7 1 = true := by decide
private lemma runCheckGap_k10_m1_5 : runCheckGap [5] 7 1 = true := by decide
private lemma runCheckGap_k10_m1_6 : runCheckGap [6] 7 1 = true := by decide
private lemma runCheckGap_k10_m2a :
    ((validPathCols 2).take 5).all (fun T ↦
      if T.headD 0 == 0 || T.getLastD 0 == 0 then true else runCheckGap T 6 1) = true := by
  decide
private lemma runCheckGap_k10_m2b :
    (((validPathCols 2).drop 5).take 5).all (fun T ↦
      if T.headD 0 == 0 || T.getLastD 0 == 0 then true else runCheckGap T 6 1) = true := by
  decide
private lemma runCheckGap_k10_m2c :
    ((validPathCols 2).drop 10).all (fun T ↦
      if T.headD 0 == 0 || T.getLastD 0 == 0 then true else runCheckGap T 6 1) = true := by
  decide
private lemma runCheckGap_k10_m3a :
    ((validPathCols 3).take 10).all (fun T ↦
      if T.headD 0 == 0 || T.getLastD 0 == 0 then true else runCheckGap T 5 1) = true := by
  decide
private lemma runCheckGap_k10_m3b :
    ((validPathCols 3).drop 10).all (fun T ↦
      if T.headD 0 == 0 || T.getLastD 0 == 0 then true else runCheckGap T 5 1) = true := by
  decide
private lemma runCheckGap_k10_m4567 :
    ([4, 5, 6, 7] : List ℕ).all (fun m ↦
      (validPathCols m).all fun T ↦
        if T.headD 0 == 0 || T.getLastD 0 == 0 then true else runCheckGap T (8 - m) 1) = true := by
  decide

private lemma runCheckGap_k10_all {m : ℕ} (hm1 : 1 ≤ m) (hm7 : m ≤ 7) {T : List (Fin 8)}
    (hT : T ∈ validPathCols m) (hhead : T.headD 0 ≠ 0) (hlast : T.getLastD 0 ≠ 0) :
    runCheckGap T (8 - m) 1 = true := by
  have hnl : (T.headD 0 == 0 || T.getLastD 0 == 0) = false := by
    rw [Bool.or_eq_false_iff, beq_eq_false_iff_ne, beq_eq_false_iff_ne]
    exact ⟨hhead, hlast⟩
  rcases (show m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change T ∈ [[3], [5], [6]] at hT
    rcases List.mem_cons.mp hT with rfl | hT
    · exact runCheckGap_k10_m1_3
    · rcases List.mem_cons.mp hT with rfl | hT
      · exact runCheckGap_k10_m1_5
      · rcases List.mem_cons.mp hT with rfl | hT
        · exact runCheckGap_k10_m1_6
        · cases hT
  · have hsplit : T ∈ (validPathCols 2).take 5 ∨
        T ∈ ((validPathCols 2).drop 5).take 5 ∨
        T ∈ (validPathCols 2).drop 10 := by
      have hsub : validPathCols 2 = (validPathCols 2).take 5 ++
          ((validPathCols 2).drop 5).take 5 ++ (validPathCols 2).drop 10 := by decide
      rw [hsub, List.mem_append, List.mem_append] at hT
      tauto
    rcases hsplit with h | h | h
    · have ha := List.all_eq_true.mp runCheckGap_k10_m2a T h
      rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
    · have ha := List.all_eq_true.mp runCheckGap_k10_m2b T h
      rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
    · have ha := List.all_eq_true.mp runCheckGap_k10_m2c T h
      rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
  · have hsplit : T ∈ (validPathCols 3).take 10 ∨ T ∈ (validPathCols 3).drop 10 := by
      have hsub : validPathCols 3 = (validPathCols 3).take 10 ++ (validPathCols 3).drop 10 := by
        decide
      rwa [hsub, List.mem_append] at hT
    rcases hsplit with h | h
    · have ha := List.all_eq_true.mp runCheckGap_k10_m3a T h
      rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
    · have ha := List.all_eq_true.mp runCheckGap_k10_m3b T h
      rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp runCheckGap_k10_m4567 4 (by simp)) T hT
    rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp runCheckGap_k10_m4567 5 (by simp)) T hT
    rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp runCheckGap_k10_m4567 6 (by simp)) T hT
    rwa [hnl, ite_eq_right Bool.false_ne_true] at ha
  · have ha := List.all_eq_true.mp (List.all_eq_true.mp runCheckGap_k10_m4567 7 (by simp)) T hT
    rwa [hnl, ite_eq_right Bool.false_ne_true] at ha

private lemma colMask_add3_k10 {S : Finset (Fin 3 × Fin 10)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S : Set (Fin 3 × Fin 10)))
    (hcard : S.card = 11) (s : ℕ)
    (ht : ∀ j : Fin 6, colType S ⟨(s + j.val) % 10, Nat.mod_lt _ (by omega)⟩ = 1) :
    colMask S ⟨s % 10, Nat.mod_lt _ (by omega)⟩ =
      colMask S ⟨(s + 3) % 10, Nat.mod_lt _ (by omega)⟩ := by
  apply finsetOfMask_inj
  rw [← colFinset_eq_finsetOfMask, ← colFinset_eq_finsetOfMask]
  exact colFinset_add_three_eq_of_six_type_one_card_eq_succ (Or.inr le_rfl) s hS hcard ht

private lemma colMask_beq_succ_false_k10 {S : Finset (Fin 3 × Fin 10)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S : Set (Fin 3 × Fin 10)))
    (hcard : S.card = 11) (i j : Fin 10) (hj : j.val = (i.val + 1) % 10) :
    (colMask S i == colMask S j) = false := by
  rw [beq_eq_false_iff_ne]
  intro h
  apply colFinset_ne_succ_of_card_eq_succ_p3 (Or.inr le_rfl) hS hcard i
  rw [colFinset_eq_finsetOfMask, colFinset_eq_finsetOfMask]
  exact congrArg finsetOfMask (h.trans (congrArg (colMask S) (Fin.ext hj)))

private lemma list_ofFn_ten {α : Type*} (f : Fin 10 → α) :
    List.ofFn f = [f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7, f 8, f 9] := by
  simp only [List.ofFn_succ, List.ofFn_zero]; rfl

private lemma win5Bool_of_cycle10 (s : ℕ) {S : Finset (Fin 3 × Fin 10)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S : Set (Fin 3 × Fin 10)))
    {a b c d e : Fin 8}
    (ha : a = colMask S ⟨(s + 0) % 10, Nat.mod_lt _ (by omega)⟩)
    (hb : b = colMask S ⟨(s + 1) % 10, Nat.mod_lt _ (by omega)⟩)
    (hc : c = colMask S ⟨(s + 2) % 10, Nat.mod_lt _ (by omega)⟩)
    (hd : d = colMask S ⟨(s + 3) % 10, Nat.mod_lt _ (by omega)⟩)
    (he : e = colMask S ⟨(s + 4) % 10, Nat.mod_lt _ (by omega)⟩) :
    win5Bool a b c d e = true := by
  have hwin := fastWindowInterior_of_isSecure (m := 5) (by omega) (by omega) s hS
  have hlist : (List.ofFn fun i : Fin 5 ↦
      colMask S ⟨(s + i.val) % 10, Nat.mod_lt _ (by omega)⟩) = [a, b, c, d, e] := by
    simp only [List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Fin.val_succ, ha, hb, hc, hd, he]
  rw [hlist] at hwin
  exact win5Bool_of_fastWindowInterior hwin

private lemma k10_not_m0_zero {S : Finset (Fin 3 × Fin 10)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S : Set (Fin 3 × Fin 10)))
    (hcard : S.card = 11) (hm0 : typeCount S 0 = 0) : False := by
  have hbal := balance_fin3 S
  have hm2 : typeCount S 2 = 1 := by omega
  have hm3 : typeCount S 3 = 0 := by omega
  rw [typeCount_def] at hm2
  obtain ⟨c₂, hc₂⟩ := Finset.card_eq_one.mp hm2
  let S' := S.map (cylColRot 10 (c₂.val + 1)).toEquiv.toEmbedding
  have hS' := isSecure_map_cylColRot (s := c₂.val + 1) hS
  have hcard' : S'.card = 11 := (Finset.card_map _).trans hcard
  have hc2_mem : c₂ ∈ Finset.univ.filter (fun i : Fin 10 ↦ colType S i = 2) := by
    rw [hc₂]; exact Finset.mem_singleton_self c₂
  have hc2_2 : colType S c₂ = 2 := (Finset.mem_filter.mp hc2_mem).2
  have h9_t2 : colType S' ⟨9, by omega⟩ = 2 := by
    rw [colType_map_cylColRot (by omega)]
    exact (congrArg (colType S) (Fin.ext (by
      dsimp only; have := c₂.isLt
      rw [show c₂.val + 1 + 9 = c₂.val + 1 * 10 by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt this]))).trans hc2_2
  have hlt9_t1 : ∀ i : Fin 10, i.val < 9 → colType S' i = 1 := fun i hi9 ↦ by
    have hle3 : colType S' i ≤ 3 := by simpa only [Fintype.card_fin] using colType_le_card S' i
    have hne0 : colType S' i ≠ 0 := fun h0 ↦ by
      have := le_typeCount_of_mem h0; rw [typeCount_map_cylColRot (by omega)] at this; omega
    have hne3 : colType S' i ≠ 3 := fun h3 ↦ by
      have := le_typeCount_of_mem h3; rw [typeCount_map_cylColRot (by omega)] at this; omega
    have hne2 : colType S' i ≠ 2 := fun h2 ↦ by
      rw [colType_map_cylColRot (by omega)] at h2
      have hmem : (⟨(c₂.val + 1 + i.val) % 10, Nat.mod_lt _ (by omega)⟩ : Fin 10) ∈
          ({c₂} : Finset (Fin 10)) := by
        rw [← hc₂]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩
      have heq := congrArg Fin.val (Finset.mem_singleton.mp hmem)
      dsimp only at heq; have := c₂.isLt; omega
    omega
  have hper : ∀ (s : ℕ), (hs : s ≤ 3) →
      colMask S' ⟨s, by omega⟩ = colMask S' ⟨s + 3, by omega⟩ := fun s hs ↦ by
    have h := colMask_add3_k10 hS' hcard' s fun j ↦
      hlt9_t1 _ (by have := j.isLt; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    convert h using 2
    · exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
    · exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have hrev_t1 : ∀ i : Fin 10, 1 ≤ i.val →
      colType (S'.map (cylColRev 10).toEquiv.toEmbedding) i = 1 := fun i hi ↦ by
    rw [colType_map_cylColRev]; exact hlt9_t1 i.rev (by simp only [Fin.val_rev]; omega)
  have hper_rev : ∀ (s : ℕ), (hs1 : 1 ≤ s) → (hs4 : s ≤ 4) →
      colMask S' ⟨9 - s, by omega⟩ = colMask S' ⟨6 - s, by omega⟩ := fun s hs1 hs4 ↦ by
    have h := colMask_add3_k10 (isSecure_map_cylColRev hS')
      ((Finset.card_map _).trans hcard') s fun j ↦
      hrev_t1 _ (by have := j.isLt; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    rw [colMask_map_cylColRev, colMask_map_cylColRev] at h
    convert h using 2 <;> ext <;> simp only [Fin.val_rev] <;>
      rw [Nat.mod_eq_of_lt (by omega)] <;> omega
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp k10_m0_zero_bool _
      (mem_t1_list (colMask_mem_type1_iff.mpr (hlt9_t1 0 (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (hlt9_t1 1 (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (hlt9_t1 2 (by omega)))))
    _ (mem_t2_list (colMask_mem_type2_iff.mpr h9_t2))
  have hlist : List.ofFn (colMask S') =
      [colMask S' 0, colMask S' 1, colMask S' 2, colMask S' 0, colMask S' 1, colMask S' 2,
       colMask S' 0, colMask S' 1, colMask S' 2, colMask S' ⟨9, by omega⟩] := by
    rw [list_ofFn_ten]
    have h03 := hper 0 (by omega); have h14 := hper 1 (by omega); have h25 := hper 2 (by omega)
    have h36 := hper 3 (by omega)
    have h47 := (hper_rev 2 (by omega) (by omega)).symm
    have h58 := (hper_rev 1 (by omega) (by omega)).symm
    change [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
      colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩,
      colMask S' ⟨6, by omega⟩, colMask S' ⟨7, by omega⟩, colMask S' ⟨8, by omega⟩,
      colMask S' ⟨9, by omega⟩] =
      [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
       colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
       colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
       colMask S' ⟨9, by omega⟩]
    rw [← h03, ← h14, ← h25, h03.trans h36, h14.trans h47, h25.trans h58]
  have hcyc := fastCycleSecure_ofFn (by omega) hS'
  rw [hlist, ← fastCycleSecure2_eq_fastCycleSecure] at hcyc
  rw [hcyc] at hf; exact Bool.noConfusion hf

private lemma k10_m0_one_m3_one {S' : Finset (Fin 3 × Fin 10)}
    (hS' : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S' : Set (Fin 3 × Fin 10)))
    (hcard' : S'.card = 11)
    (hm0 : colType S' ⟨0, by omega⟩ = 0)
    (hm1 : colType S' ⟨1, by omega⟩ = 3)
    (ht1 : ∀ i : Fin 10, 2 ≤ i.val → colType S' i = 1) : False := by
  have hm7 : colMask S' ⟨1, by omega⟩ = 7 := colMask_eq_seven_iff.mpr hm1
  have hper : ∀ (s : ℕ), 2 ≤ s → (hs2 : s ≤ 4) →
      colMask S' ⟨s, by omega⟩ = colMask S' ⟨s + 3, by omega⟩ := fun s hs1 hs2 ↦ by
    have h := colMask_add3_k10 hS' hcard' s fun j ↦
      ht1 _ (by have := j.isLt; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    convert h using 2
    · exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
    · exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp k10_m0_one_m3_one_bool
      _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 2 (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 3 (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 4 (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 8 (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 9 (by omega))))
  have hlist : List.ofFn (colMask S') =
      [0, 7, colMask S' 2, colMask S' 3, colMask S' 4,
       colMask S' 2, colMask S' 3, colMask S' 4, colMask S' 8, colMask S' 9] := by
    rw [list_ofFn_ten]
    have h0m : colMask S' ⟨0, by omega⟩ = 0 := colMask_eq_zero_iff.mpr hm0
    have h25 := hper 2 (by omega) (by omega)
    have h36 := hper 3 (by omega) (by omega)
    have h47 := hper 4 (by omega) (by omega)
    change [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
      colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩,
      colMask S' ⟨6, by omega⟩, colMask S' ⟨7, by omega⟩, colMask S' ⟨8, by omega⟩,
      colMask S' ⟨9, by omega⟩] =
      [0, 7, colMask S' ⟨2, by omega⟩, colMask S' ⟨3, by omega⟩,
       colMask S' ⟨4, by omega⟩, colMask S' ⟨2, by omega⟩, colMask S' ⟨3, by omega⟩,
       colMask S' ⟨4, by omega⟩, colMask S' ⟨8, by omega⟩, colMask S' ⟨9, by omega⟩]
    rw [h0m, hm7, ← h25, ← h36, ← h47]
  have hcyc := fastCycleSecure_ofFn (by omega) hS'
  rw [hlist, ← fastCycleSecure2_eq_fastCycleSecure] at hcyc
  rw [hcyc] at hf; exact Bool.noConfusion hf

private lemma k10_m0_one_m2_two_ends {S' : Finset (Fin 3 × Fin 10)}
    (hS' : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S' : Set (Fin 3 × Fin 10)))
    (hcard' : S'.card = 11)
    (hm0 : colType S' ⟨0, by omega⟩ = 0)
    (hm1 : colType S' ⟨1, by omega⟩ = 2)
    (hm9 : colType S' ⟨9, by omega⟩ = 2)
    (ht1 : ∀ i : Fin 10, 2 ≤ i.val → i.val ≤ 8 → colType S' i = 1) : False := by
  have hper : ∀ (s : ℕ), 2 ≤ s → (hs2 : s ≤ 3) →
      colMask S' ⟨s, by omega⟩ = colMask S' ⟨s + 3, by omega⟩ := fun s hs1 hs2 ↦ by
    have h := colMask_add3_k10 hS' hcard' s fun j ↦
      ht1 _ (by have := j.isLt; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by have := j.isLt; dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
    convert h using 2
    · exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
    · exact Fin.ext (by dsimp only; exact (Nat.mod_eq_of_lt (by omega)).symm)
  have h25 := hper 2 (by omega) (by omega)
  have h36 := hper 3 (by omega) (by omega)
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp k10_m0_one_m2_two_ends_bool
      _ (mem_t2_list (colMask_mem_type2_iff.mpr hm1)))
    _ (mem_t2_list (colMask_mem_type2_iff.mpr hm9)))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 2 (by omega) (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 3 (by omega) (by omega))))
  rw [colMask_beq_succ_false_k10 hS' hcard' 2 3 rfl, Bool.false_or] at hf
  have hfc := List.all_eq_true.mp hf _
    (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 4 (by omega) (by omega))))
  have hac : (colMask S' 2 == colMask S' 4) = false := by
    rw [beq_eq_false_iff_ne]
    change colMask S' ⟨2, by omega⟩ ≠ colMask S' ⟨4, by omega⟩
    rw [h25]
    exact Ne.symm (beq_eq_false_iff_ne.mp (colMask_beq_succ_false_k10 hS' hcard' 4 5 rfl))
  rw [colMask_beq_succ_false_k10 hS' hcard' 3 4 rfl, hac, Bool.false_or, Bool.false_or] at hfc
  have hf7 := List.all_eq_true.mp hfc _
    (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 7 (by omega) (by omega))))
  have hb7 : (colMask S' 3 == colMask S' 7) = false := by
    change (colMask S' ⟨3, by omega⟩ == colMask S' ⟨7, by omega⟩) = false
    rw [h36]; exact colMask_beq_succ_false_k10 hS' hcard' 6 7 rfl
  rw [hb7, Bool.false_or] at hf7
  have hf8 := List.all_eq_true.mp hf7 _
    (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 8 (by omega) (by omega))))
  rw [colMask_beq_succ_false_k10 hS' hcard' 7 8 rfl, Bool.false_or] at hf8
  have hlist : List.ofFn (colMask S') =
      [0, colMask S' ⟨1, by omega⟩, colMask S' 2, colMask S' 3, colMask S' 4,
       colMask S' 2, colMask S' 3, colMask S' 7, colMask S' 8, colMask S' ⟨9, by omega⟩] := by
    rw [list_ofFn_ten]
    have h0m : colMask S' ⟨0, by omega⟩ = 0 := colMask_eq_zero_iff.mpr hm0
    change [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
      colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩,
      colMask S' ⟨6, by omega⟩, colMask S' ⟨7, by omega⟩, colMask S' ⟨8, by omega⟩,
      colMask S' ⟨9, by omega⟩] =
      [0, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩, colMask S' ⟨3, by omega⟩,
       colMask S' ⟨4, by omega⟩, colMask S' ⟨2, by omega⟩, colMask S' ⟨3, by omega⟩,
       colMask S' ⟨7, by omega⟩, colMask S' ⟨8, by omega⟩, colMask S' ⟨9, by omega⟩]
    rw [h0m, ← h25, ← h36]
  have hcyc := fastCycleSecure_ofFn (by omega) hS'
  rw [hlist, ← fastCycleSecure2_eq_fastCycleSecure] at hcyc
  rw [hcyc] at hf8; exact Bool.noConfusion hf8

private lemma k10_m0_one_m2_two_pen {S' : Finset (Fin 3 × Fin 10)}
    (hS' : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S' : Set (Fin 3 × Fin 10)))
    (hcard' : S'.card = 11)
    (hm0 : colType S' ⟨0, by omega⟩ = 0)
    (hm1 : colType S' ⟨1, by omega⟩ = 2)
    (hm8 : colType S' ⟨8, by omega⟩ = 2)
    (ht1 : ∀ i : Fin 10, i.val ≠ 0 → i.val ≠ 1 → i.val ≠ 8 → colType S' i = 1) : False := by
  have h25 : colMask S' ⟨2, by omega⟩ = colMask S' ⟨5, by omega⟩ := by
    have h := colMask_add3_k10 hS' hcard' 2 fun j ↦
      ht1 _ (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; omega)
        (by dsimp only; rw [Nat.mod_eq_of_lt (by omega)]; have := j.isLt; omega)
    convert h using 2
  have hf := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp k10_m0_one_m2_two_pen_bool
      _ (mem_t2_list (colMask_mem_type2_iff.mpr hm1)))
    _ (mem_t2_list (colMask_mem_type2_iff.mpr hm8)))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 2 (by omega) (by omega) (by omega)))))
    _ (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 3 (by omega) (by omega) (by omega))))
  rw [colMask_beq_succ_false_k10 hS' hcard' 2 3 rfl, Bool.false_or] at hf
  have hfc := List.all_eq_true.mp hf _
    (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 4 (by omega) (by omega) (by omega))))
  have hac : (colMask S' 2 == colMask S' 4) = false := by
    rw [beq_eq_false_iff_ne]
    change colMask S' ⟨2, by omega⟩ ≠ colMask S' ⟨4, by omega⟩
    rw [h25]
    exact Ne.symm (beq_eq_false_iff_ne.mp (colMask_beq_succ_false_k10 hS' hcard' 4 5 rfl))
  rw [colMask_beq_succ_false_k10 hS' hcard' 3 4 rfl, hac, Bool.false_or, Bool.false_or] at hfc
  have hf6 := List.all_eq_true.mp hfc _
    (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 6 (by omega) (by omega) (by omega))))
  have ha6 : (colMask S' 2 == colMask S' 6) = false := by
    change (colMask S' ⟨2, by omega⟩ == colMask S' ⟨6, by omega⟩) = false
    rw [h25]; exact colMask_beq_succ_false_k10 hS' hcard' 5 6 rfl
  rw [ha6, Bool.false_or] at hf6
  have hf7 := List.all_eq_true.mp hf6 _
    (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 7 (by omega) (by omega) (by omega))))
  rw [colMask_beq_succ_false_k10 hS' hcard' 6 7 rfl, Bool.false_or] at hf7
  have hf9 := List.all_eq_true.mp hf7 _
    (mem_t1_list (colMask_mem_type1_iff.mpr (ht1 9 (by omega) (by omega) (by omega))))
  have hlist : List.ofFn (colMask S') =
      [0, colMask S' ⟨1, by omega⟩, colMask S' 2, colMask S' 3, colMask S' 4,
       colMask S' 2, colMask S' 6, colMask S' 7, colMask S' ⟨8, by omega⟩, colMask S' 9] := by
    rw [list_ofFn_ten]
    have h0m : colMask S' ⟨0, by omega⟩ = 0 := colMask_eq_zero_iff.mpr hm0
    change [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
      colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩,
      colMask S' ⟨6, by omega⟩, colMask S' ⟨7, by omega⟩, colMask S' ⟨8, by omega⟩,
      colMask S' ⟨9, by omega⟩] =
      [0, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩, colMask S' ⟨3, by omega⟩,
       colMask S' ⟨4, by omega⟩, colMask S' ⟨2, by omega⟩, colMask S' ⟨6, by omega⟩,
       colMask S' ⟨7, by omega⟩, colMask S' ⟨8, by omega⟩, colMask S' ⟨9, by omega⟩]
    rw [h0m, ← h25]
  have hcyc := fastCycleSecure_ofFn (by omega) hS'
  rw [hlist, ← fastCycleSecure2_eq_fastCycleSecure] at hcyc
  rw [hcyc] at hf9; exact Bool.noConfusion hf9

private lemma eq_of_typeCount_eq_one {n t : ℕ} {S : Finset (Fin 3 × Fin n)}
    (hcnt : typeCount S t = 1) {a b : Fin n} (ha : colType S a = t) (hb : colType S b = t) :
    a = b := by
  rw [typeCount_def, Finset.card_eq_one] at hcnt
  obtain ⟨u, hu⟩ := hcnt
  have ha' : a ∈ ({u} : Finset (Fin n)) := by
    rw [← hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩
  have hb' : b ∈ ({u} : Finset (Fin n)) := by
    rw [← hu]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩
  exact (Finset.mem_singleton.mp ha').trans (Finset.mem_singleton.mp hb').symm

private lemma k10_not_m0_one {S : Finset (Fin 3 × Fin 10)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S : Set (Fin 3 × Fin 10)))
    (hcard : S.card = 11) (hm0 : typeCount S 0 = 1) : False := by
  rw [typeCount_def] at hm0
  obtain ⟨z₀, hz₀⟩ := Finset.card_eq_one.mp hm0
  have hz₀_mem : z₀ ∈ Finset.univ.filter (fun i : Fin 10 ↦ colType S i = 0) := by
    rw [hz₀]; exact Finset.mem_singleton_self z₀
  have hz₀_0 : colType S z₀ = 0 := (Finset.mem_filter.mp hz₀_mem).2
  let S₀ := S.map (cylColRot 10 z₀.val).toEquiv.toEmbedding
  have hS₀ := isSecure_map_cylColRot (s := z₀.val) hS
  have hcard₀ : S₀.card = 11 := (Finset.card_map _).trans hcard
  have hm0₀ : typeCount S₀ 0 = 1 := (typeCount_map_cylColRot (by omega) z₀.val S 0).trans
    (by rw [typeCount_def, hz₀, Finset.card_singleton])
  have h0_0 : colType S₀ ⟨0, by omega⟩ = 0 := by
    rw [colType_map_cylColRot (by omega)]
    exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z₀.isLt]))).trans hz₀_0
  have hnz₀ : ∀ i : Fin 10, i.val ≠ 0 → colType S₀ i ≠ 0 := fun i hi0 h0 ↦ by
    have := congrArg Fin.val (eq_of_typeCount_eq_one hm0₀ h0 h0_0); dsimp at this; exact hi0 this
  have hbal₀ := balance_fin3 S₀
  have hcard_around : 3 ≤ colType S₀ ⟨9, by omega⟩ + colType S₀ ⟨1, by omega⟩ := by
    have hca := card_around_zero_ge_three (k := 10) (by omega) 8 (S := S₀) hS₀ h0_0
    simpa only [Nat.reduceAdd, Nat.reduceMod] using hca
  have h1_le : colType S₀ ⟨1, by omega⟩ ≤ 3 := by
    simpa only [Fintype.card_fin] using colType_le_card S₀ ⟨1, by omega⟩
  have h9_le : colType S₀ ⟨9, by omega⟩ ≤ 3 := by
    simpa only [Fintype.card_fin] using colType_le_card S₀ ⟨9, by omega⟩
  have hm2_3 : typeCount S₀ 2 + 2 * typeCount S₀ 3 = 2 := by omega
  rcases (show (typeCount S₀ 3 = 1 ∧ typeCount S₀ 2 = 0) ∨
      (typeCount S₀ 3 = 0 ∧ typeCount S₀ 2 = 2) by omega) with ⟨hm3, hm2⟩ | ⟨hm3, hm2⟩
  · have hm_orient : ∃ S' : Finset (Fin 3 × Fin 10),
        IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S' : Set (Fin 3 × Fin 10)) ∧
        S'.card = 11 ∧ typeCount S' 0 = 1 ∧ typeCount S' 2 = 0 ∧ typeCount S' 3 = 1 ∧
        colType S' ⟨0, by omega⟩ = 0 ∧ colType S' ⟨1, by omega⟩ = 3 := by
      by_cases h13 : colType S₀ ⟨1, by omega⟩ = 3
      · exact ⟨S₀, hS₀, hcard₀, hm0₀, hm2, hm3, h0_0, h13⟩
      · have h1_eq1 : colType S₀ ⟨1, by omega⟩ = 1 := by
          have hne0 := hnz₀ ⟨1, by omega⟩ (by dsimp; omega)
          have hne2 : colType S₀ ⟨1, by omega⟩ ≠ 2 := fun h ↦ by
            have := le_typeCount_of_mem h; omega
          omega
        have h9_ne2 : colType S₀ ⟨9, by omega⟩ ≠ 2 := fun h ↦ by
          have := le_typeCount_of_mem h; omega
        have h9_eq3 : colType S₀ ⟨9, by omega⟩ = 3 := by omega
        let S₁ := (S₀.map (cylColRev 10).toEquiv.toEmbedding).map
          (cylColRot 10 (10 - 1 - 0)).toEquiv.toEmbedding
        refine ⟨S₁, isSecure_map_cylColRot (isSecure_map_cylColRev hS₀),
          (Finset.card_map _).trans ((Finset.card_map _).trans hcard₀), ?_, ?_, ?_, ?_, ?_⟩
        · rw [typeCount_map_cylColRot (by omega), typeCount_map_cylColRev]; exact hm0₀
        · rw [typeCount_map_cylColRot (by omega), typeCount_map_cylColRev]; exact hm2
        · rw [typeCount_map_cylColRot (by omega), typeCount_map_cylColRev]; exact hm3
        · rw [colType_cylColRevRot (by omega) 0 (by omega)]
          exact (congrArg (colType S₀) (Fin.ext (by simp))).trans h0_0
        · rw [colType_cylColRevRot (by omega) 0 (by omega)]
          exact (congrArg (colType S₀) (Fin.ext (by simp))).trans h9_eq3
    obtain ⟨S', hS', hcard', hm0', hm2', hm3', h0', h1'⟩ := hm_orient
    refine k10_m0_one_m3_one hS' hcard' h0' h1' fun i hi2 ↦ ?_
    have hle3 : colType S' i ≤ 3 := by simpa only [Fintype.card_fin] using colType_le_card S' i
    have hne0 : colType S' i ≠ 0 := fun h0 ↦ by
      have := congrArg Fin.val (eq_of_typeCount_eq_one hm0' h0' h0); dsimp at this; omega
    have hne2 : colType S' i ≠ 2 := fun h2 ↦ by have := le_typeCount_of_mem h2; omega
    have hne3 : colType S' i ≠ 3 := fun h3 ↦ by
      have := congrArg Fin.val (eq_of_typeCount_eq_one hm3' h1' h3); dsimp at this; omega
    omega
  · have hne3₀ : ∀ i : Fin 10, colType S₀ i ≠ 3 := fun i h3 ↦ by
      have := le_typeCount_of_mem h3; omega
    have hor19 : colType S₀ ⟨1, by omega⟩ = 2 ∨ colType S₀ ⟨9, by omega⟩ = 2 := by
      have h1_3 := hne3₀ ⟨1, by omega⟩; have h9_3 := hne3₀ ⟨9, by omega⟩
      have h1_0 := hnz₀ ⟨1, by omega⟩ (by dsimp; omega)
      have h9_0 := hnz₀ ⟨9, by omega⟩ (by dsimp; omega)
      omega
    have hm_orient : ∃ S' : Finset (Fin 3 × Fin 10),
        IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S' : Set (Fin 3 × Fin 10)) ∧
        S'.card = 11 ∧ typeCount S' 0 = 1 ∧ typeCount S' 2 = 2 ∧ typeCount S' 3 = 0 ∧
        colType S' ⟨0, by omega⟩ = 0 ∧ colType S' ⟨1, by omega⟩ = 2 := by
      rcases hor19 with h12 | h92
      · exact ⟨S₀, hS₀, hcard₀, hm0₀, hm2, hm3, h0_0, h12⟩
      · let S₁ := (S₀.map (cylColRev 10).toEquiv.toEmbedding).map
          (cylColRot 10 (10 - 1 - 0)).toEquiv.toEmbedding
        refine ⟨S₁, isSecure_map_cylColRot (isSecure_map_cylColRev hS₀),
          (Finset.card_map _).trans ((Finset.card_map _).trans hcard₀), ?_, ?_, ?_, ?_, ?_⟩
        · rw [typeCount_map_cylColRot (by omega), typeCount_map_cylColRev]; exact hm0₀
        · rw [typeCount_map_cylColRot (by omega), typeCount_map_cylColRev]; exact hm2
        · rw [typeCount_map_cylColRot (by omega), typeCount_map_cylColRev]; exact hm3
        · rw [colType_cylColRevRot (by omega) 0 (by omega)]
          exact (congrArg (colType S₀) (Fin.ext (by simp))).trans h0_0
        · rw [colType_cylColRevRot (by omega) 0 (by omega)]
          exact (congrArg (colType S₀) (Fin.ext (by simp))).trans h92
    obtain ⟨S', hS', hcard', hm0', hm2', hm3', h0', h1'⟩ := hm_orient
    have hnz' : ∀ i : Fin 10, i.val ≠ 0 → colType S' i ≠ 0 := fun i hi0 h0 ↦ by
      have := congrArg Fin.val (eq_of_typeCount_eq_one hm0' h0' h0)
      dsimp at this; exact hi0 this.symm
    have hne3' : ∀ i : Fin 10, colType S' i ≠ 3 := fun i h3 ↦ by
      have := le_typeCount_of_mem h3; omega
    have hall1_pair : ∀ (a b : Fin 10), a ≠ b → colType S' a = 2 → colType S' b = 2 →
        ∀ i : Fin 10, i.val ≠ 0 → i ≠ a → i ≠ b → colType S' i = 1 := by
      intro a b hab ha2 hb2 i hi0 hia hib
      have hle3 : colType S' i ≤ 3 := by simpa only [Fintype.card_fin] using colType_le_card S' i
      have hne0 := hnz' i hi0
      have hne3 := hne3' i
      have hne2 : colType S' i ≠ 2 := fun hi2 ↦ by
        have hsub : {i, a, b} ⊆ Finset.univ.filter (fun x : Fin 10 ↦ colType S' x = 2) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi2⟩
          · rcases Finset.mem_insert.mp hy with rfl | hy
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2⟩
            · rw [Finset.mem_singleton.mp hy]
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb2⟩
        have hcard3 : ({i, a, b} : Finset (Fin 10)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hia, hib]), Finset.card_pair hab]
        have := Finset.card_le_card hsub
        rw [hcard3, ← typeCount_def] at this; omega
      omega
    by_cases h92 : colType S' ⟨9, by omega⟩ = 2
    · exact k10_m0_one_m2_two_ends hS' hcard' h0' h1' h92 fun i hi2 hi8 ↦
        hall1_pair ⟨1, by omega⟩ ⟨9, by omega⟩
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          h1' h92 i (by omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
          (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
    · have h9_1 : colType S' ⟨9, by omega⟩ = 1 := by
        have hle3 : colType S' ⟨9, by omega⟩ ≤ 3 := by
          simpa only [Fintype.card_fin] using colType_le_card S' ⟨9, by omega⟩
        have := hnz' ⟨9, by omega⟩ (by dsimp; omega); have := hne3' ⟨9, by omega⟩; omega
      by_cases h81 : colType S' ⟨8, by omega⟩ = 1
      · let S'' := (S'.map (cylColRev 10).toEquiv.toEmbedding).map
          (cylColRot 10 (10 - 1 - 2)).toEquiv.toEmbedding
        have hS'' := isSecure_map_cylColRot (s := 10 - 1 - 2) (isSecure_map_cylColRev hS')
        refine not_win6_t2_zero_t1_t1 (by omega) 0 hS'' ?_ ?_ ?_ ?_
        · rw [colType_cylColRevRot (by omega) 2 (by omega)]
          exact (congrArg (colType S') (Fin.ext (by simp))).trans h1'
        · rw [colType_cylColRevRot (by omega) 2 (by omega)]
          exact (congrArg (colType S') (Fin.ext (by simp))).trans h0'
        · rw [colType_cylColRevRot (by omega) 2 (by omega)]
          exact (congrArg (colType S') (Fin.ext (by simp))).trans h9_1
        · rw [colType_cylColRevRot (by omega) 2 (by omega)]
          exact (congrArg (colType S') (Fin.ext (by simp))).trans h81
      · have h8_2 : colType S' ⟨8, by omega⟩ = 2 := by
          have hle3 : colType S' ⟨8, by omega⟩ ≤ 3 := by
            simpa only [Fintype.card_fin] using colType_le_card S' ⟨8, by omega⟩
          have := hnz' ⟨8, by omega⟩ (by dsimp; omega); have := hne3' ⟨8, by omega⟩; omega
        exact k10_m0_one_m2_two_pen hS' hcard' h0' h1' h8_2 fun i hi0 hi1 hi8 ↦
          hall1_pair ⟨1, by omega⟩ ⟨8, by omega⟩
            (fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega)
            h1' h8_2 i hi0
            (fun h ↦ hi1 (congrArg Fin.val h)) (fun h ↦ hi8 (congrArg Fin.val h))

private lemma colType_three_of_adj_zeros_k10 {S : Finset (Fin 3 × Fin 10)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S : Set (Fin 3 × Fin 10)))
    (a b c : Fin 10) (ha0 : colType S a = 0) (hb0 : colType S b = 0)
    (hforce : ∀ cw : Fin 10, (cycleGraph 10).Adj a cw → cw = b ∨ cw = c) :
    colType S c = 3 := by
  rw [colType_def, Finset.card_eq_three]
  refine ⟨0, 1, 2, by decide, by decide, by decide, ?_⟩
  ext r; simp only [mem_colFinset, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun _ ↦ by fin_cases r <;> simp, fun _ ↦ ?_⟩
  have hra : (r, a) ∉ S := (colType_eq_zero_iff S a).mp ha0 r
  obtain ⟨⟨rw_, cw⟩, hwS, hadj⟩ := hS.isDominatingSet (r, a) hra
  have hwS' : (rw_, cw) ∈ S := Finset.mem_coe.mp hwS
  rcases boxProd_adj.mp hadj with ⟨_, heq⟩ | ⟨hcw, hrw⟩
  · dsimp only at heq
    exact absurd (heq.symm ▸ hwS') ((colType_eq_zero_iff S a).mp ha0 rw_)
  · dsimp only at hcw hrw
    rcases hforce cw hcw with rfl | rfl
    · exact absurd hwS' ((colType_eq_zero_iff S cw).mp hb0 rw_)
    · exact hrw ▸ hwS'

private lemma k10_not_adj_zero_zero {S : Finset (Fin 3 × Fin 10)}
    (hS : IsSecureDominatingSet (pathGraph 3 □ cycleGraph 10) (S : Set (Fin 3 × Fin 10)))
    (hcard : S.card = 11) (z : Fin 10) (hz0 : colType S z = 0)
    (hz1 : colType S ⟨(z.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ = 0) : False := by
  let S' := S.map (cylColRot 10 z.val).toEquiv.toEmbedding
  have hS' := isSecure_map_cylColRot (s := z.val) hS
  have hcard' : S'.card = 11 := (Finset.card_map _).trans hcard
  have hs0 : colType S' ⟨0, by omega⟩ = 0 := by
    rw [colType_map_cylColRot (by omega)]
    exact (congrArg (colType S) (Fin.ext (by simp [Nat.mod_eq_of_lt z.isLt]))).trans hz0
  have hs1 : colType S' ⟨1, by omega⟩ = 0 := by
    rw [colType_map_cylColRot (by omega)]; exact hz1
  have hm9 : colType S' ⟨9, by omega⟩ = 3 := by
    refine colType_three_of_adj_zeros_k10 hS' ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨9, by omega⟩ hs0 hs1
      fun cw hcw ↦ ?_
    have := cw.isLt
    rw [cycleGraph_adj_val_iff (by omega)] at hcw; dsimp at hcw
    rcases hcw with h | h | ⟨h, _⟩ | ⟨h, _⟩
    · left; exact Fin.ext h.symm
    · omega
    · omega
    · right; exact Fin.ext h
  have hm2 : colType S' ⟨2, by omega⟩ = 3 := by
    refine colType_three_of_adj_zeros_k10 hS' ⟨1, by omega⟩ ⟨0, by omega⟩ ⟨2, by omega⟩ hs1 hs0
      fun cw hcw ↦ ?_
    have := cw.isLt
    rw [cycleGraph_adj_val_iff (by omega)] at hcw; dsimp at hcw
    rcases hcw with h | h | ⟨h, _⟩ | ⟨h, _⟩
    · right; exact Fin.ext h.symm
    · left; exact Fin.ext (by dsimp; omega)
    · omega
    · omega
  have hm0_mask : colMask S' ⟨0, by omega⟩ = 0 := colMask_eq_zero_iff.mpr hs0
  have hm1_mask : colMask S' ⟨1, by omega⟩ = 0 := colMask_eq_zero_iff.mpr hs1
  have hm2_mask : colMask S' ⟨2, by omega⟩ = 7 := colMask_eq_seven_iff.mpr hm2
  have hm9_mask : colMask S' ⟨9, by omega⟩ = 7 := colMask_eq_seven_iff.mpr hm9
  let f : Fin 6 → Fin 8 := fun i ↦ colMask S' ⟨3 + i.val, by omega⟩
  let full : List (Fin 8) := [7, 0, 0, 7] ++ List.ofFn f
  have hwt : ∀ i : Fin 6, maskWt (f i) = colType S' ⟨3 + i.val, by omega⟩ := fun i ↦
    (maskWt_eq_maskCard _).trans (colType_eq_maskCard_colMask _ _).symm
  have hsum : (∑ i : Fin 6, maskWt (f i)) = 5 := by
    have hall : (∑ i : Fin 10, colType S' i) = 11 := (sum_colType_eq_card S').trans hcard'
    have hsplit : (∑ i : Fin 10, colType S' i) =
        colType S' ⟨0, by omega⟩ + colType S' ⟨1, by omega⟩ + colType S' ⟨2, by omega⟩ +
        (∑ i : Fin 6, colType S' ⟨3 + i.val, by omega⟩) + colType S' ⟨9, by omega⟩ := by
      let g : ℕ → ℕ := fun i ↦ if hi : i < 10 then colType S' ⟨i, hi⟩ else 0
      have h10 : (∑ i : Fin 10, colType S' i) = ∑ i ∈ Finset.range 10, g i := by
        rw [← Fin.sum_univ_eq_sum_range g 10]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [g, i.isLt]
      have h6 : (∑ i : Fin 6, colType S' ⟨3 + i.val, by omega⟩) =
          ∑ i ∈ Finset.range 6, g (3 + i) := by
        rw [← Fin.sum_univ_eq_sum_range (fun i ↦ g (3 + i)) 6]
        exact Finset.sum_congr rfl fun i _ ↦ by simp [g, show 3 + i.val < 10 by omega]
      have hg0 : colType S' ⟨0, by omega⟩ = g 0 := by simp [g]
      have hg1 : colType S' ⟨1, by omega⟩ = g 1 := by simp [g]
      have hg2 : colType S' ⟨2, by omega⟩ = g 2 := by simp [g]
      have hg9 : colType S' ⟨9, by omega⟩ = g 9 := by simp [g]
      rw [h10, h6, hg0, hg1, hg2, hg9]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      ring
    have heq : (∑ i : Fin 6, maskWt (f i)) = ∑ i : Fin 6, colType S' ⟨3 + i.val, by omega⟩ :=
      Finset.sum_congr rfl fun i _ ↦ hwt i
    rw [heq]; rw [hs0, hs1, hm2, hm9] at hsplit; omega
  have hgetD : ∀ t < 10,
      full.getD t 0 = colMask S' ⟨(9 + t) % 10, Nat.mod_lt _ (by omega)⟩ := fun t ht ↦ by
    rcases (show t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ (4 ≤ t ∧ t < 10) by omega) with
      rfl | rfl | rfl | rfl | ⟨ht4, ht10⟩
    · exact hm9_mask.symm
    · exact hm0_mask.symm
    · exact hm1_mask.symm
    · exact hm2_mask.symm
    · have hget_r : full.getD t 0 = (List.ofFn f).getD (t - 4) 0 := by
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_append_right (by simp; omega)]
        rfl
      have hget_f : (List.ofFn f).getD (t - 4) 0 = f ⟨t - 4, by omega⟩ := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
          dite_eq_left_of_eq_true (eq_true (by omega : t - 4 < 6))]; rfl
      rw [hget_r, hget_f]
      dsimp only [f]
      congr 1; exact Fin.ext (by
        dsimp only; rw [show 9 + t = (3 + (t - 4)) + 1 * 10 by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])
  have hwin : ∀ j : Fin 6,
      win5Bool (full.getD j.val 0) (full.getD (j.val + 1) 0) (full.getD (j.val + 2) 0)
        (full.getD (j.val + 3) 0) (f j) = true := fun j ↦ by
    have hj := j.isLt
    refine win5Bool_of_cycle10 (9 + j.val) hS'
      (hgetD j.val (by omega))
      ((hgetD (j.val + 1) (by omega)).trans (congrArg (colMask S') (Fin.ext (by
        dsimp; congr 1))))
      ((hgetD (j.val + 2) (by omega)).trans (congrArg (colMask S') (Fin.ext (by
        dsimp; congr 1))))
      ((hgetD (j.val + 3) (by omega)).trans (congrArg (colMask S') (Fin.ext (by
        dsimp; congr 1))))
      (congrArg (colMask S') (Fin.ext (by
        dsimp only; rw [show 9 + j.val + 4 = (3 + j.val) + 1 * 10 by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)])))
  have hwrap : ∀ w₃' w₂' w₁' w₀' : Fin 8,
      full.reverse.take 4 = [w₀', w₁', w₂', w₃'] →
      win5Bool w₃' w₂' w₁' w₀' 7 = true ∧ win5Bool w₂' w₁' w₀' 7 0 = true ∧
      win5Bool w₁' w₀' 7 0 0 = true ∧ win5Bool w₀' 7 0 0 7 = true := by
    intro w₃' w₂' w₁' w₀' htake
    obtain ⟨hw3, hw2, hw1, hw0⟩ := list_get4_of_take4 htake
    have hlen : full.length = 10 := by simp [full]
    rw [hlen] at hw3 hw2 hw1 hw0
    have e3 : w₃' = colMask S' ⟨(5 + 0) % 10, Nat.mod_lt _ (by omega)⟩ :=
      hw3.symm.trans (hgetD 6 (by omega))
    have e2 : w₂' = colMask S' ⟨(5 + 1) % 10, Nat.mod_lt _ (by omega)⟩ :=
      hw2.symm.trans (hgetD 7 (by omega))
    have e1 : w₁' = colMask S' ⟨(5 + 2) % 10, Nat.mod_lt _ (by omega)⟩ :=
      hw1.symm.trans (hgetD 8 (by omega))
    have e0 : w₀' = colMask S' ⟨(5 + 3) % 10, Nat.mod_lt _ (by omega)⟩ :=
      hw0.symm.trans (hgetD 9 (by omega))
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact win5Bool_of_cycle10 5 hS' e3 e2 e1 e0 hm9_mask.symm
    · exact win5Bool_of_cycle10 6 hS' e2 e1 e0 hm9_mask.symm hm0_mask.symm
    · exact win5Bool_of_cycle10 7 hS' e1 e0 hm9_mask.symm hm0_mask.symm hm1_mask.symm
    · exact win5Bool_of_cycle10 8 hS' e0 hm9_mask.symm hm0_mask.symm hm1_mask.symm hm2_mask.symm
  have hfalse := check00K10Aux_spec 6 5 7 0 0 7 [] f hsum check00K10_all_c3 rfl
    (fun j ↦ by
      simp only [List.reverse_nil, List.append_nil, List.length_nil, add_zero,
        Nat.add_sub_cancel_left, show 4 + j.val - 3 = j.val + 1 by omega,
        show 4 + j.val - 2 = j.val + 2 by omega, show 4 + j.val - 1 = j.val + 3 by omega]
      exact hwin j)
    hwrap
  have hfull_eq : [0, 0, 7] ++ ([] : List (Fin 8)).reverse ++ List.ofFn f ++ [7] =
      List.ofFn (colMask S') := by
    rw [list_ofFn_ten]
    change [0, 0, 7] ++ ([] : List (Fin 8)).reverse ++ List.ofFn f ++ [7] =
      [colMask S' ⟨0, by omega⟩, colMask S' ⟨1, by omega⟩, colMask S' ⟨2, by omega⟩,
       colMask S' ⟨3, by omega⟩, colMask S' ⟨4, by omega⟩, colMask S' ⟨5, by omega⟩,
       colMask S' ⟨6, by omega⟩, colMask S' ⟨7, by omega⟩, colMask S' ⟨8, by omega⟩,
       colMask S' ⟨9, by omega⟩]
    rw [hm0_mask, hm1_mask, hm2_mask, hm9_mask]
    simp [List.ofFn_succ, f]
  have hcyc := fastCycleSecure_ofFn (by omega) hS'
  rw [← hfull_eq, hfalse] at hcyc
  exact Bool.noConfusion hcyc

/-- Exact secure domination number at $n = 10$: $\gamma_s(P_3 \mathbin{\square} C_{10}) = 12$. -/
theorem gamma_p3_cycle_ten :
    secureDominationNumber (pathGraph 3 □ cycleGraph 10) = 12 := by
  refine le_antisymm ?_ ?_
  · have hle := secureDominationNumber_pathGraph_three_boxProd_cycleGraph_le (n := 10) (by omega)
    rw [ceil_div_three] at hle; omega
  · by_contra hlt
    obtain ⟨S, hS, hcard⟩ :=
      exists_isSecureDominatingSet_card_eq_of_le (G := pathGraph 3 □ cycleGraph 10) (m := 11)
        (by omega) (by simp only [Fintype.card_prod, Fintype.card_fin]; omega)
    by_cases hm0_zero : typeCount S 0 = 0
    · exact k10_not_m0_zero hS hcard hm0_zero
    · by_cases hm0_one : typeCount S 0 = 1
      · exact k10_not_m0_one hS hcard hm0_one
      · have hm0_ge2 : 2 ≤ typeCount S 0 := by omega
        by_cases h00 : ∃ i : Fin 10,
            colType S i = 0 ∧ colType S ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ = 0
        · obtain ⟨z, hz0, hz1⟩ := h00
          exact k10_not_adj_zero_zero hS hcard z hz0 hz1
        · obtain ⟨s, d, hd1, hdk, h0', hd0', hnz', hex'⟩ :=
            exists_excess_two_gap (by omega) hS hcard hm0_ge2 fun i h ↦ h00 ⟨i, h⟩
          let S' := S.map (cylColRot 10 s).toEquiv.toEmbedding
          have hS' := isSecure_map_cylColRot (s := s) hS
          have hcard' : S'.card = 11 := (Finset.card_map _).trans hcard
          let l := d + 2
          let m := 10 - l
          have hm1 : 1 ≤ m := by omega
          have hm7 : m ≤ 7 := by omega
          obtain ⟨T, hTsec, hTcard, hTmask⟩ :=
            cycle_trim_to_path (by omega) (l := l) (by omega) (by omega) hS' h0' hd0'
          have hsum_l : (∑ j : Fin l, colType S' ⟨j.val, by omega⟩) = d + 2 := by
            change (∑ j : Fin (d + 2), colType S' ⟨j.val, by omega⟩) = d + 2
            rw [Fin.sum_univ_succ]
            have h0_eq : colType S' ⟨(0 : Fin (d + 2)).val, by omega⟩ = 0 := h0'
            rw [h0_eq, zero_add, Fin.sum_univ_castSucc]
            have hlast_eq : colType S' ⟨(Fin.last d).succ.val, by omega⟩ = 0 := by
              simpa [S', Fin.val_last] using hd0'
            rw [hlast_eq, add_zero]
            have hpos_sum : (∑ j : Fin d, colType S' ⟨j.val + 1, by omega⟩) = d + 2 := by
              have h1 : ∀ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1) + 1 =
                  colType S' ⟨j.val + 1, by omega⟩ := fun j ↦ by
                have := hnz' j; dsimp only [S']; omega
              calc (∑ j : Fin d, colType S' ⟨j.val + 1, by omega⟩)
                  = ∑ j : Fin d, ((colType S' ⟨j.val + 1, by omega⟩ - 1) + 1) :=
                    Finset.sum_congr rfl fun j _ ↦ (h1 j).symm
                _ = (∑ j : Fin d, (colType S' ⟨j.val + 1, by omega⟩ - 1)) + ∑ _j : Fin d, 1 :=
                    Finset.sum_add_distrib
                _ = d + 2 := by rw [hex']; simp [add_comm]
            simpa using hpos_sum
          dsimp only [S', l] at hTcard hsum_l hcard'
          have hTcard' : T.card = m + 1 := by omega
          have hT_mem := mem_validPathCols_of_card_eq_succ hm1 (by omega) hTsec hTcard'
          have hno00' : ∀ i : Fin 10,
              ¬ (colType S' i = 0 ∧
                colType S' ⟨(i.val + 1) % 10, Nat.mod_lt _ (by omega)⟩ = 0) := by
            rintro i ⟨hi0, hi1⟩
            rw [colType_map_cylColRot (by omega)] at hi0 hi1
            refine h00 ⟨⟨(s + i.val) % 10, Nat.mod_lt _ (by omega)⟩, hi0, ?_⟩
            convert hi1 using 2; ext; dsimp
            rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
          have hhead_ne : (List.ofFn (colMask T)).headD 0 ≠ 0 := by
            rw [List.headD_eq_head?, List.head?_eq_getElem?, List.getElem?_ofFn,
              dite_eq_left_of_eq_true (eq_true (by omega : 0 < m)), Option.getD_some,
              hTmask ⟨0, by omega⟩]
            intro hzero
            have hc0 := colMask_eq_zero_iff.mp hzero
            refine hno00' ⟨d + 1, by omega⟩ ⟨hd0', ?_⟩
            convert hc0 using 2; ext; dsimp; exact Nat.mod_eq_of_lt (by omega)
          have hlast_ne : (List.ofFn (colMask T)).getLastD 0 ≠ 0 := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.length_ofFn,
              List.getElem?_ofFn, dite_eq_left_of_eq_true (eq_true (by omega : m - 1 < m)),
              Option.getD_some, hTmask ⟨m - 1, by omega⟩]
            intro hzero
            have hc0 := colMask_eq_zero_iff.mp hzero
            refine hno00' ⟨l + (m - 1), by omega⟩ ⟨hc0, ?_⟩
            convert h0' using 2; ext; dsimp
            rw [show l + (m - 1) + 1 = 10 by omega, Nat.mod_self]
          have hrun := runCheckGap_k10_all hm1 hm7 hT_mem hhead_ne hlast_ne
          have hofFn_eq : List.ofFn (colMask T) =
              List.ofFn fun i : Fin m ↦ colMask S' ⟨d + 2 + i.val, by omega⟩ := by
            congr 1; funext i; exact hTmask i
          rw [hofFn_eq, show 8 - m = d by omega] at hrun
          exact checkGapDFS_spec (k := 10) (d := d) (m := m) (m3ok := 1) (Or.inr le_rfl)
            hd1 hm1 (by omega) (Or.inr rfl) hS' hcard' h0' hd0' hnz' hex'
            (fun h ↦ by omega) (fun h ↦ by omega) hrun

end CaseTen

end Papers.arxiv_2103_01406

