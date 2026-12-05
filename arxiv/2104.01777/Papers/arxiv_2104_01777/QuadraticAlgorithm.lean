module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thong Le, Dan Gusfield, "Matrix Chain
   Multiplication and Polygon Triangulation Revisited and Generalized", arXiv:2104.01777,
   https://arxiv.org/abs/2104.01777. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2104_01777.ConeMemoSolver

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Memoized $O(n^2)$ Branching Search-Tree Algorithm (Section 3)

End-to-end $O(n^2)$-time memoized branching search-tree algorithm (`main.tex:505-615`) in
`Cslib.Algorithms.Lean.TimeM ℕ` for any monotone triangle-weight function `f` and distinct vertex
weights `w`.

## Main definitions

- `memoizedBSTSolve`: end-to-end $O(n^2)$-time solver combining `findBridgesAndTables` with the
  root expansion and `solveKey`.

## Main results

- `memoizedBSTSolve_ret_eq_optWeight`: exact optimality `(memoizedBSTSolve f w hn).ret =
  optWeight f w hn` for any monotonic `f` on `Set.range w` and injective `w`.
- `memoizedBSTSolve_time_le`: explicit quadratic step bound `(memoizedBSTSolve f w hn).time ≤
  16 * n ^ 2`.
- `memoizedBSTSolve_time_isBigO`: asymptotic `O(n^2)` time complexity (`Asymptotics.IsBigO`).
-/

public section

namespace Papers.arxiv_2104_01777

open Cslib.Algorithms.Lean

/-! ### Section 4: End-to-End $O(n^2)$ Solver (`memoizedBSTSolve`) -/

/-- End-to-end $O(n^2)$-time memoized branching search-tree algorithm (`main.tex:505-615`) for
computing the optimal triangulation weight of `P(n, w)` (`n ≥ 3`) under any monotone
triangle-weight function `f`. -/
noncomputable def memoizedBSTSolve {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (hn : 3 ≤ n) : TimeM ℕ ℝ :=
  if hn3 : n = 3 then do
    TimeM.tick 1
    pure (f.val (w ⟨0, by omega⟩) (w ⟨1, by omega⟩) (w ⟨2, by omega⟩))
  else do
    let S ← findBridgesAndTables w
    TimeM.tick (4 * n)
    let v₁ := rankVert w ⟨0, by omega⟩
    let v₂ := rankVert w ⟨1, by omega⟩
    let v₃ := rankVert w ⟨2, by omega⟩
    let v₄ := rankVert w ⟨3, by omega⟩
    let _ : Decidable (IsBoundaryAdj v₁ v₂) := Classical.propDecidable _
    let _ : Decidable (IsBoundaryAdj v₁ v₃) := Classical.propDecidable _
    let _ : Decidable (InStrictArc v₁ v₃ v₂) := Classical.propDecidable _
    let D0 : MemoTable n := fun _ ↦ none
    let fuel := 2 * n
    if IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃ then
      if v₂ = cwNext v₁ then do
        let (w1, D1) ← solveKey f w S fuel (v₂, v₃, none) D0
        let b1 := f.val (w v₃) (w v₁) (w v₂) + w1
        let (w2a, D2) ← solveKey f w S fuel (v₂, v₄, some v₁) D1
        let (w2b, _) ← solveKey f w S fuel (v₄, v₃, some v₁) D2
        pure (min b1 (w2a + w2b))
      else do
        let (w1, D1) ← solveKey f w S fuel (v₃, v₂, none) D0
        let b1 := f.val (w v₂) (w v₁) (w v₃) + w1
        let (w2a, D2) ← solveKey f w S fuel (v₃, v₄, some v₁) D1
        let (w2b, _) ← solveKey f w S fuel (v₄, v₂, some v₁) D2
        pure (min b1 (w2a + w2b))
    else if IsBoundaryAdj v₁ v₂ then
      if v₂ = cwNext v₁ then do
        let (w1, D1) ← solveKey f w S fuel (v₂, v₃, some v₁) D0
        let (w2, _) ← solveKey f w S fuel (v₃, v₁, none) D1
        pure (w1 + w2)
      else do
        let (w1, D1) ← solveKey f w S fuel (v₁, v₃, none) D0
        let (w2, _) ← solveKey f w S fuel (v₃, v₂, some v₁) D1
        pure (w1 + w2)
    else if IsBoundaryAdj v₁ v₃ then
      if v₃ = cwNext v₁ then do
        let (w1, D1) ← solveKey f w S fuel (v₃, v₂, some v₁) D0
        let (w2, _) ← solveKey f w S fuel (v₂, v₁, none) D1
        pure (w1 + w2)
      else do
        let (w1, D1) ← solveKey f w S fuel (v₁, v₂, none) D0
        let (w2, _) ← solveKey f w S fuel (v₂, v₃, some v₁) D1
        pure (w1 + w2)
    else
      let p := if InStrictArc v₁ v₃ v₂ then v₂ else v₃
      let q := if InStrictArc v₁ v₃ v₂ then v₃ else v₂
      do
        let (w1, D1) ← solveKey f w S fuel (v₁, p, none) D0
        let (w2, D2) ← solveKey f w S fuel (p, q, some v₁) D1
        let (w3, _) ← solveKey f w S fuel (q, v₁, none) D2
        pure (w1 + w2 + w3)

/-- Helper connecting `subEmb Finset.univ` to the identity on `Fin n`. -/
private theorem subEmb_univ_eq_cast {n : ℕ} (i : Fin (Finset.univ : Finset (Fin n)).card) :
    (subEmb (Finset.univ : Finset (Fin n)) i).val = i.val := by
  have h1 : ∀ k : ℕ, (hk : k < (Finset.univ : Finset (Fin n)).card) →
      (subEmb (Finset.univ : Finset (Fin n)) ⟨k, hk⟩).val = k := by
    intro k
    induction k with
    | zero =>
      intro hk
      by_contra hne
      have hpos : 0 < (subEmb (Finset.univ : Finset (Fin n)) ⟨0, hk⟩).val := Nat.pos_of_ne_zero hne
      have h0lt : 0 < n := by have := Fintype.card_fin n; omega
      obtain ⟨j, hj⟩ := subEmb_surj (Finset.mem_univ (⟨0, h0lt⟩ : Fin n))
      have hlt : subEmb (Finset.univ : Finset (Fin n)) j <
          subEmb (Finset.univ : Finset (Fin n)) ⟨0, hk⟩ := by rw [hj]; exact hpos
      have := (subEmb (Finset.univ : Finset (Fin n))).lt_iff_lt.mp hlt
      exact Nat.not_lt_zero j.val this
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hlt : subEmb (Finset.univ : Finset (Fin n)) ⟨k, by omega⟩ <
          subEmb (Finset.univ : Finset (Fin n)) ⟨k + 1, hk⟩ :=
        (subEmb (Finset.univ : Finset (Fin n))).strictMono (Fin.lt_def.mpr (by dsimp; omega))
      have hge : k + 1 ≤ (subEmb (Finset.univ : Finset (Fin n)) ⟨k + 1, hk⟩).val := by
        have : (subEmb (Finset.univ : Finset (Fin n)) ⟨k, by omega⟩).val <
            (subEmb (Finset.univ : Finset (Fin n)) ⟨k + 1, hk⟩).val := hlt
        omega
      by_contra hne
      have hgt : k + 1 < (subEmb (Finset.univ : Finset (Fin n)) ⟨k + 1, hk⟩).val := by omega
      have hk1lt : k + 1 < n := by have := Fintype.card_fin n; omega
      obtain ⟨j, hj⟩ := subEmb_surj (Finset.mem_univ (⟨k + 1, hk1lt⟩ : Fin n))
      have hlt1 : subEmb (Finset.univ : Finset (Fin n)) ⟨k, by omega⟩ <
          subEmb (Finset.univ : Finset (Fin n)) j := by
        rw [hj]; change (subEmb _ ⟨k, _⟩).val < k + 1; omega
      have hlt2 : subEmb (Finset.univ : Finset (Fin n)) j <
          subEmb (Finset.univ : Finset (Fin n)) ⟨k + 1, hk⟩ := by
        rw [hj]; exact hgt
      have hj1 := (subEmb (Finset.univ : Finset (Fin n))).lt_iff_lt.mp hlt1
      have hj2 := (subEmb (Finset.univ : Finset (Fin n))).lt_iff_lt.mp hlt2
      have : k < j.val ∧ j.val < k + 1 := ⟨hj1, hj2⟩
      omega
  exact h1 i.val i.isLt

/-- On `Finset.univ`, `subOptWeight f w Finset.univ` equals `optWeight f w hn`. -/
private theorem subOptWeight_univ_eq {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ) (hn : 3 ≤ n) :
    subOptWeight f w Finset.univ (by rw [Finset.card_univ, Fintype.card_fin]; exact hn) =
      optWeight f w hn := by
  have hcard : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
  rw [subOptWeight_eq]
  have hsub : ∀ i : Fin (Finset.univ : Finset (Fin n)).card,
      subWeight w Finset.univ i = w (i.cast hcard) := fun i ↦ by
    rw [subWeight_apply]; congr 1; exact Fin.ext (subEmb_univ_eq_cast i)
  have hfun : subWeight w Finset.univ = fun i ↦ w (i.cast hcard) := funext hsub
  rw [hfun]
  have hcast : ∀ {m : ℕ} (hm : m = n) (h3 : 3 ≤ m),
      optWeight f (fun i : Fin m ↦ w (i.cast hm)) h3 = optWeight f w (hm ▸ h3) := by
    intro m hm h3; subst hm; rfl
  exact hcast hcard (by rw [Finset.card_univ, Fintype.card_fin]; exact hn)

/-- Combined exactness and $O(n^2)$ time complexity of `memoizedBSTSolve` (`main.tex:505-615`). -/
private theorem memoizedBSTSolve_spec {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (hn : 3 ≤ n) (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w) :
    (memoizedBSTSolve f w hn).ret = optWeight f w hn ∧
    (memoizedBSTSolve f w hn).time ≤ 2 * n ^ 2 + 4 * n + 6 + 12 * (n - 2) ^ 2 := by
  unfold memoizedBSTSolve
  split_ifs with hn3
  · subst hn3
    refine ⟨?_, ?_⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure]
      exact (optWeight_three f w).symm
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]; omega
  · have hn4 : 4 ≤ n := by omega
    have hcardU : (Finset.univ : Finset (Fin n)).card = n := Fintype.card_fin n
    have h4U : 4 ≤ (Finset.univ : Finset (Fin n)).card := by omega
    set S_res := findBridgesAndTables w
    set S := S_res.ret
    have hS_spec : BridgeTableSpec w S := findBridgesAndTables_spec hw
    have hS_time : S_res.time ≤ 2 * n ^ 2 := findBridgesAndTables_time_le hn hw
    let D0 : MemoTable n := fun _ ↦ none
    have hD0_sound : TableSound f w D0 := tableSound_empty f w
    have hΦ0 : unsolvedCount w D0 ≤ (n - 2) ^ 2 := unsolvedCount_empty_le hn hw
    let v₁ := rankVert w ⟨0, by omega⟩
    let v₂ := rankVert w ⟨1, by omega⟩
    let v₃ := rankVert w ⟨2, by omega⟩
    let v₄ := rankVert w ⟨3, by omega⟩
    have hr₁ := isMinVert_iff.mp (rankVert_isMinVert (by omega) hw)
    have hr₂ := isSecondMinVert_iff.mp (rankVert_isSecondMinVert (by omega) hw)
    have hr₃ := isThirdMinVert_iff.mp (rankVert_isThirdMinVert (by omega) hw)
    have hr₄ := isFourthMinVert_iff.mp (rankVert_isFourthMinVert hn4 hw)
    have hv1_lt : ∀ x : Fin n, x ≠ v₁ → w v₁ < w x := hr₁
    have hv2_ne1 : v₂ ≠ v₁ := hr₂.1
    have hv2_lt : ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → w v₂ < w x := hr₂.2
    have hv3_ne1 : v₃ ≠ v₁ := hr₃.1
    have hv3_ne2 : v₃ ≠ v₂ := hr₃.2.1
    have hv3_lt : ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → w v₃ < w x := hr₃.2.2
    have hv4_ne1 : v₄ ≠ v₁ := hr₄.1
    have hv4_ne2 : v₄ ≠ v₂ := hr₄.2.1
    have hv4_ne3 : v₄ ≠ v₃ := hr₄.2.2.1
    have hv4_lt : ∀ x : Fin n, x ≠ v₁ → x ≠ v₂ → x ≠ v₃ → x ≠ v₄ → w v₄ < w x := hr₄.2.2.2
    -- Identify `rankVert (subWeight w Finset.univ)` with `v₁, v₂, v₃, v₄`.
    have hwU : Function.Injective (subWeight w Finset.univ) := subWeight_injective hw Finset.univ
    obtain ⟨i1, hi1⟩ := subEmb_surj (Finset.mem_univ v₁)
    obtain ⟨i2, hi2⟩ := subEmb_surj (Finset.mem_univ v₂)
    obtain ⟨i3, hi3⟩ := subEmb_surj (Finset.mem_univ v₃)
    obtain ⟨i4, hi4⟩ := subEmb_surj (Finset.mem_univ v₄)
    have hrU0 : rankVert (subWeight w Finset.univ) ⟨0, by omega⟩ = i1 :=
      rankVert_zero_eq_of_isMin (by omega) hwU (isMinVert_iff.mpr fun x hx ↦ by
        simp only [subWeight_apply, hi1]
        exact hv1_lt _ fun h ↦ hx ((subEmb _).injective (h.trans hi1.symm)))
    have hrU1 : rankVert (subWeight w Finset.univ) ⟨1, by omega⟩ = i2 :=
      rankVert_one_eq_of_isSecond (by omega) hwU hrU0 (isSecondMinVert_iff.mpr
        ⟨fun h ↦ hv2_ne1 (by rw [← hi2, h, hi1]), fun x hx1 hx2 ↦ by
          simp only [subWeight_apply, hi2]
          exact hv2_lt _ (fun h ↦ hx1 ((subEmb _).injective (h.trans hi1.symm)))
            (fun h ↦ hx2 ((subEmb _).injective (h.trans hi2.symm)))⟩)
    have hrU2 : rankVert (subWeight w Finset.univ) ⟨2, by omega⟩ = i3 :=
      rankVert_two_eq_of_isThird (by omega) hwU hrU0 hrU1 (isThirdMinVert_iff.mpr
        ⟨fun h ↦ hv3_ne1 (by rw [← hi3, h, hi1]), fun h ↦ hv3_ne2 (by rw [← hi3, h, hi2]),
         fun x hx1 hx2 hx3 ↦ by
          simp only [subWeight_apply, hi3]
          exact hv3_lt _ (fun h ↦ hx1 ((subEmb _).injective (h.trans hi1.symm)))
            (fun h ↦ hx2 ((subEmb _).injective (h.trans hi2.symm)))
            (fun h ↦ hx3 ((subEmb _).injective (h.trans hi3.symm)))⟩)
    have hrU3 : rankVert (subWeight w Finset.univ) ⟨3, by omega⟩ = i4 :=
      rankVert_three_eq_of_isFourth h4U hwU hrU0 hrU1 hrU2 (isFourthMinVert_iff.mpr
        ⟨fun h ↦ hv4_ne1 (by rw [← hi4, h, hi1]), fun h ↦ hv4_ne2 (by rw [← hi4, h, hi2]),
         fun h ↦ hv4_ne3 (by rw [← hi4, h, hi3]), fun x hx1 hx2 hx3 hx4 ↦ by
          simp only [subWeight_apply, hi4]
          exact hv4_lt _ (fun h ↦ hx1 ((subEmb _).injective (h.trans hi1.symm)))
            (fun h ↦ hx2 ((subEmb _).injective (h.trans hi2.symm)))
            (fun h ↦ hx3 ((subEmb _).injective (h.trans hi3.symm)))
            (fun h ↦ hx4 ((subEmb _).injective (h.trans hi4.symm)))⟩)
    have hadj_U : ∀ a b : Fin (Finset.univ : Finset (Fin n)).card, a ≠ b →
        (IsBoundaryAdj a b ↔ IsBoundaryAdj (subEmb Finset.univ a) (subEmb Finset.univ b)) := by
      intro a b hab
      rw [isBoundaryAdj_subEmb_iff Finset.univ a b hab]
      have hst : ∀ x y : Fin n, x ≠ y → (Finset.univ ∩ strictArc x y = ∅ ↔ cwDist x y = 1) := by
        intro x y hxy; rw [Finset.univ_inter]
        have hpos : 0 < cwDist x y := Nat.pos_of_ne_zero fun h ↦ hxy (cwDist_eq_zero_iff.mp h)
        rw [← Finset.card_eq_zero, card_strictArc hxy]; omega
      rw [hst _ _ ((subEmb _).injective.ne hab), hst _ _ ((subEmb _).injective.ne hab.symm),
        isBoundaryAdj_iff]
    have hopt_U : subOptWeight f w Finset.univ (by omega) = optWeight f w hn :=
      subOptWeight_univ_eq f w hn
    -- Helper for 2-call root branches (Cases B1, B2) and 3-call root branches (Cases A, C).
    have hsolve2 : ∀ (k₁ k₂ : ConeKey n), IsValidKey w k₁ → IsValidKey w k₂ →
        let m : TimeM ℕ ℝ := do
          let (w1, D1) ← solveKey f w S (2 * n) k₁ D0
          let (w2, _) ← solveKey f w S (2 * n) k₂ D1
          pure (w1 + w2)
        m.ret = subOptWeight0 f w (subpolyOfKey k₁) + subOptWeight0 f w (subpolyOfKey k₂) ∧
        m.time ≤ 4 + 12 * (n - 2) ^ 2 := by
      intro k₁ k₂ hk₁ hk₂
      have h1 := solveKey_spec hf hw hS_spec (2 * n) k₁ D0 hk₁ (keyMeasure_lt k₁) hD0_sound
      set r1 := solveKey f w S (2 * n) k₁ D0
      have h2 := solveKey_spec hf hw hS_spec (2 * n) k₂ r1.ret.2 hk₂ (keyMeasure_lt k₂) h1.2.1
      set r2 := solveKey f w S (2 * n) k₂ r1.ret.2
      refine ⟨?_, ?_⟩
      · simp only [TimeM.ret_bind, TimeM.ret_pure,
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₁),
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₂)]
        exact congrArg₂ (· + ·) h1.1 h2.1
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have ht1 := h1.2.2.2.2; have ht2 := h2.2.2.2.2
        dsimp only [r1, r2] at ht1 ht2 ⊢; omega
    have hsolve3 : ∀ (k₁ k₂ k₃ : ConeKey n), IsValidKey w k₁ → IsValidKey w k₂ → IsValidKey w k₃ →
        let m : TimeM ℕ ℝ := do
          let (w1, D1) ← solveKey f w S (2 * n) k₁ D0
          let (w2, D2) ← solveKey f w S (2 * n) k₂ D1
          let (w3, _) ← solveKey f w S (2 * n) k₃ D2
          pure (w1 + w2 + w3)
        m.ret = subOptWeight0 f w (subpolyOfKey k₁) + subOptWeight0 f w (subpolyOfKey k₂) +
          subOptWeight0 f w (subpolyOfKey k₃) ∧
        m.time ≤ 6 + 12 * (n - 2) ^ 2 := by
      intro k₁ k₂ k₃ hk₁ hk₂ hk₃
      have h1 := solveKey_spec hf hw hS_spec (2 * n) k₁ D0 hk₁ (keyMeasure_lt k₁) hD0_sound
      set r1 := solveKey f w S (2 * n) k₁ D0
      have h2 := solveKey_spec hf hw hS_spec (2 * n) k₂ r1.ret.2 hk₂ (keyMeasure_lt k₂) h1.2.1
      set r2 := solveKey f w S (2 * n) k₂ r1.ret.2
      have h3 := solveKey_spec hf hw hS_spec (2 * n) k₃ r2.ret.2 hk₃ (keyMeasure_lt k₃) h2.2.1
      set r3 := solveKey f w S (2 * n) k₃ r2.ret.2
      refine ⟨?_, ?_⟩
      · simp only [TimeM.ret_bind, TimeM.ret_pure,
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₁),
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₂),
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₃)]
        rw [h1.1, h2.1, h3.1]
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have ht1 := h1.2.2.2.2; have ht2 := h2.2.2.2.2; have ht3 := h3.2.2.2.2
        dsimp only [r1, r2, r3] at ht1 ht2 ht3 ⊢; omega
    have hsolveA : ∀ (t1 t2 t3 : Fin n) (k₁ k₂ k₃ : ConeKey n),
        IsValidKey w k₁ → IsValidKey w k₂ → IsValidKey w k₃ →
        let m : TimeM ℕ ℝ := do
          let (w1, D1) ← solveKey f w S (2 * n) k₁ D0
          let b1 := f.val (w t1) (w t2) (w t3) + w1
          let (w2a, D2) ← solveKey f w S (2 * n) k₂ D1
          let (w2b, _) ← solveKey f w S (2 * n) k₃ D2
          pure (min b1 (w2a + w2b))
        m.ret = min (f.val (w t1) (w t2) (w t3) + subOptWeight0 f w (subpolyOfKey k₁))
          (subOptWeight0 f w (subpolyOfKey k₂) + subOptWeight0 f w (subpolyOfKey k₃)) ∧
        m.time ≤ 6 + 12 * (n - 2) ^ 2 := by
      intro t1 t2 t3 k₁ k₂ k₃ hk₁ hk₂ hk₃
      have h1 := solveKey_spec hf hw hS_spec (2 * n) k₁ D0 hk₁ (keyMeasure_lt k₁) hD0_sound
      set r1 := solveKey f w S (2 * n) k₁ D0
      have h2 := solveKey_spec hf hw hS_spec (2 * n) k₂ r1.ret.2 hk₂ (keyMeasure_lt k₂) h1.2.1
      set r2 := solveKey f w S (2 * n) k₂ r1.ret.2
      have h3 := solveKey_spec hf hw hS_spec (2 * n) k₃ r2.ret.2 hk₃ (keyMeasure_lt k₃) h2.2.1
      set r3 := solveKey f w S (2 * n) k₃ r2.ret.2
      refine ⟨?_, ?_⟩
      · simp only [TimeM.ret_bind, TimeM.ret_pure,
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₁),
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₂),
          subOptWeight0_eq f w (isValidKey_card_ge3 hk₃)]
        rw [h1.1, h2.1, h3.1]
      · simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
        have ht1 := h1.2.2.2.2; have ht2 := h2.2.2.2.2; have ht3 := h3.2.2.2.2
        dsimp only [r1, r2, r3] at ht1 ht2 ht3 ⊢; omega
    -- Now dispatch the 4 root cases using `bstBranches_case{A,B1,B2,C}`!
    dsimp only
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    split_ifs with hA hA_nxt hB1 hB1_nxt hB2 hB2_nxt h23
    · -- Case A1: `v₂ = cwNext v₁`, `v₃ = cwPrev v₁`.
      change IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃ at hA
      change v₂ = cwNext v₁ at hA_nxt
      have h3_prv : v₃ = cwPrev v₁ := by
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp hA.2 with h | h
        · exact absurd (h.trans hA_nxt.symm) hv3_ne2
        · exact h
      have d12 : cwDist v₁ v₂ = 1 := hA_nxt ▸ cwDist_cwNext (by omega) v₁
      have d31 : cwDist v₃ v₁ = 1 := h3_prv ▸ cwDist_cwPrev_self (by omega) v₁
      have d32 : cwDist v₃ v₂ = 2 := by
        rw [h3_prv, hA_nxt]; exact Triangulation.cwDist_prev_next (by omega) v₁
      have hsum23 := cwDist_add_symm hv3_ne2.symm
      have hk1 : IsValidKey w (v₂, v₃, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨by omega, fun x hx ↦
        have hx1 : x ≠ v₁ := fun h ↦ by
          subst h
          have h1_in : InStrictArc v₃ v₂ v₁ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          exact not_inStrictArc_of_mem_cwArc hv3_ne2 (mem_cwArc_of_inStrictArc h1_in) hx
        ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
         hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩⟩
      obtain ⟨heq24, hz24⟩ := cwArc_of_cwNext_left d12 hv4_ne2.symm hv4_ne1.symm
      obtain ⟨heq43, hz43⟩ := cwArc_of_cwPrev_right d31 hv4_ne3 hv4_ne1
      have hk2 : IsValidKey w (v₂, v₄, some v₁) := isValidKey_some_iff.mpr
        ⟨hv4_ne2.symm, hz24, hv1_lt v₂ hv2_ne1, hv1_lt v₄ hv4_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne2
            (mem_cwArc_of_inStrictArc hz24) (h ▸ hx)
          have hx3 : x ≠ v₃ := fun h ↦ by
            subst h
            have h3_in : InStrictArc v₄ v₁ v₃ := inStrictArc_of_mem_cwArc_ne
              (by rw [heq43]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc]))
                hv4_ne3.symm hv3_ne1
            exact not_inStrictArc_of_mem_cwArc hv4_ne2
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_left hz24 h3_in)) hx
          ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
           hv4_lt x hx1 (inStrictArc_ne_left hx) hx3 (inStrictArc_ne_right hx)⟩⟩
      have hk3 : IsValidKey w (v₄, v₃, some v₁) := isValidKey_some_iff.mpr
        ⟨hv4_ne3, hz43, hv1_lt v₄ hv4_ne1, hv1_lt v₃ hv3_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne3.symm
            (mem_cwArc_of_inStrictArc hz43) (h ▸ hx)
          have hx2 : x ≠ v₂ := fun h ↦ by
            subst h
            have h2_in : InStrictArc v₁ v₄ v₂ := inStrictArc_of_mem_cwArc_ne
              (by
                rw [heq24]
                exact Finset.mem_insert_of_mem
                  (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _)) hv2_ne1 hv4_ne2.symm
            exact not_inStrictArc_of_mem_cwArc hv4_ne3.symm
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_right hz43 h2_in)) hx
          ⟨hv4_lt x hx1 hx2 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
           hv3_lt x hx1 hx2 (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolveA v₃ v₁ v₂ (v₂, v₃, none) (v₂, v₄, some v₁) (v₄, v₃, some v₁) hk1 hk2 hk3
      have h12U : IsBoundaryAdj i1 i2 :=
        (hadj_U i1 i2 fun h ↦ hv2_ne1 (by rw [← hi2, ← h, hi1])).mpr (by rw [hi1, hi2]; exact hA.1)
      have h13U : IsBoundaryAdj i1 i3 :=
        (hadj_U i1 i3 fun h ↦ hv3_ne1 (by rw [← hi3, ← h, hi1])).mpr (by rw [hi1, hi3]; exact hA.2)
      have hbst :=
        bstBranches_caseA w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm hrU3.symm h12U h13U
      rw [hi1, hi2, hi3, hi4] at hbst
      simp only [Finset.univ_inter] at hbst
      have hmin_eq := min_eq_of_bstBranches_two hf hw Finset.univ h4U hbst
      have htri_eq : cwArc v₃ v₂ = {v₃, v₁, v₂} := by
        ext x; simp only [mem_cwArc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hle : cwDist v₃ x ≤ 2 := by omega
          have hcases : cwDist v₃ x = 0 ∨ cwDist v₃ x = 1 ∨ cwDist v₃ x = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact Or.inl (cwDist_eq_zero_iff.mp h0).symm
          · exact Or.inr (Or.inl (by rw [← cwShift_cwDist v₃ x, h1, ← d31, cwShift_cwDist]))
          · exact Or.inr (Or.inr (by rw [← cwShift_cwDist v₃ x, h2, ← d32, cwShift_cwDist]))
        · rintro (rfl | rfl | rfl)
          · rw [cwDist_self]; exact Nat.zero_le _
          · omega
          · exact le_rfl
      have htri3 : 3 ≤ (cwArc v₃ v₂).card := by rw [card_cwArc, d32]
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← hmin_eq]
      simp only [branchWeight_pair,
        subpolyOfKey_none, subpolyOfKey_some, ← heq24, ← heq43, subOptWeight0_eq f w htri3,
        subOptWeight_triple f w htri3 htri_eq]
      rw [add_comm (f.val (w v₃) (w v₁) (w v₂))]
    · -- Case A2: `v₂ = cwPrev v₁`, `v₃ = cwNext v₁`.
      change IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃ at hA
      change v₂ ≠ cwNext v₁ at hA_nxt
      have h2_prv : v₂ = cwPrev v₁ :=
        ((isBoundaryAdj_iff_next_or_prev (by omega)).mp hA.1).resolve_left hA_nxt
      have h3_nxt : v₃ = cwNext v₁ := by
        rcases (isBoundaryAdj_iff_next_or_prev (by omega)).mp hA.2 with h | h
        · exact h
        · exact absurd (h.trans h2_prv.symm) hv3_ne2
      have d13 : cwDist v₁ v₃ = 1 := h3_nxt ▸ cwDist_cwNext (by omega) v₁
      have d21 : cwDist v₂ v₁ = 1 := h2_prv ▸ cwDist_cwPrev_self (by omega) v₁
      have d23 : cwDist v₂ v₃ = 2 := by
        rw [h2_prv, h3_nxt]; exact Triangulation.cwDist_prev_next (by omega) v₁
      have hsum23 := cwDist_add_symm hv3_ne2.symm
      have hk1 : IsValidKey w (v₃, v₂, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨by omega, fun x hx ↦
        have hx1 : x ≠ v₁ := fun h ↦ by
          subst h
          have h1_in : InStrictArc v₂ v₃ v₁ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          exact not_inStrictArc_of_mem_cwArc hv3_ne2.symm (mem_cwArc_of_inStrictArc h1_in) hx
        ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
         hv2_lt x hx1 (inStrictArc_ne_right hx)⟩⟩
      obtain ⟨heq34, hz34⟩ := cwArc_of_cwNext_left d13 hv4_ne3.symm hv4_ne1.symm
      obtain ⟨heq42, hz42⟩ := cwArc_of_cwPrev_right d21 hv4_ne2 hv4_ne1
      have hk2 : IsValidKey w (v₃, v₄, some v₁) := isValidKey_some_iff.mpr
        ⟨hv4_ne3.symm, hz34, hv1_lt v₃ hv3_ne1, hv1_lt v₄ hv4_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne3
            (mem_cwArc_of_inStrictArc hz34) (h ▸ hx)
          have hx2 : x ≠ v₂ := fun h ↦ by
            subst h
            have h2_in : InStrictArc v₄ v₁ v₂ := inStrictArc_of_mem_cwArc_ne
              (by rw [heq42]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc]))
                hv4_ne2.symm hv2_ne1
            exact not_inStrictArc_of_mem_cwArc hv4_ne3
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_left hz34 h2_in)) hx
          ⟨hv3_lt x hx1 hx2 (inStrictArc_ne_left hx),
           hv4_lt x hx1 hx2 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩⟩
      have hk3 : IsValidKey w (v₄, v₂, some v₁) := isValidKey_some_iff.mpr
        ⟨hv4_ne2, hz42, hv1_lt v₄ hv4_ne1, hv1_lt v₂ hv2_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv4_ne2.symm
            (mem_cwArc_of_inStrictArc hz42) (h ▸ hx)
          have hx3 : x ≠ v₃ := fun h ↦ by
            subst h
            have h3_in : InStrictArc v₁ v₄ v₃ := inStrictArc_of_mem_cwArc_ne
              (by
                rw [heq34]
                exact Finset.mem_insert_of_mem
                  (by rw [mem_cwArc, cwDist_self]; exact Nat.zero_le _)) hv3_ne1 hv4_ne3.symm
            exact not_inStrictArc_of_mem_cwArc hv4_ne2.symm
              (mem_cwArc_of_inStrictArc (inStrictArc_trans_right hz42 h3_in)) hx
          ⟨hv4_lt x hx1 (inStrictArc_ne_right hx) hx3 (inStrictArc_ne_left hx),
           hv2_lt x hx1 (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolveA v₂ v₁ v₃ (v₃, v₂, none) (v₃, v₄, some v₁) (v₄, v₂, some v₁) hk1 hk2 hk3
      have h12U : IsBoundaryAdj i1 i2 :=
        (hadj_U i1 i2 fun h ↦ hv2_ne1 (by rw [← hi2, ← h, hi1])).mpr (by rw [hi1, hi2]; exact hA.1)
      have h13U : IsBoundaryAdj i1 i3 :=
        (hadj_U i1 i3 fun h ↦ hv3_ne1 (by rw [← hi3, ← h, hi1])).mpr (by rw [hi1, hi3]; exact hA.2)
      have hbst :=
        bstBranches_caseA w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm hrU3.symm h12U h13U
      rw [hi1, hi2, hi3, hi4] at hbst
      simp only [Finset.univ_inter] at hbst
      have hmin_eq := min_eq_of_bstBranches_two hf hw Finset.univ h4U hbst
      have htri_eq : cwArc v₂ v₃ = {v₂, v₁, v₃} := by
        ext x; simp only [mem_cwArc, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hx
          have hle : cwDist v₂ x ≤ 2 := by omega
          have hcases : cwDist v₂ x = 0 ∨ cwDist v₂ x = 1 ∨ cwDist v₂ x = 2 := by omega
          rcases hcases with h0 | h1 | h2
          · exact Or.inl (cwDist_eq_zero_iff.mp h0).symm
          · exact Or.inr (Or.inl (by rw [← cwShift_cwDist v₂ x, h1, ← d21, cwShift_cwDist]))
          · exact Or.inr (Or.inr (by rw [← cwShift_cwDist v₂ x, h2, ← d23, cwShift_cwDist]))
        · rintro (rfl | rfl | rfl)
          · rw [cwDist_self]; exact Nat.zero_le _
          · omega
          · exact le_rfl
      have htri3 : 3 ≤ (cwArc v₂ v₃).card := by rw [card_cwArc, d23]
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← hmin_eq]
      simp only [branchWeight_pair,
        subpolyOfKey_none, subpolyOfKey_some, ← heq34, ← heq42, subOptWeight0_eq f w htri3,
        subOptWeight_triple f w htri3 htri_eq]
    · -- Case B1a: `v₁` adj to `v₂ = cwNext v₁`, not to `v₃`.
      change ¬ (IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃) at hA
      change IsBoundaryAdj v₁ v₂ at hB1; change v₂ = cwNext v₁ at hB1_nxt
      have h13_not : ¬ IsBoundaryAdj v₁ v₃ := fun h ↦ hA ⟨hB1, h⟩
      have h13_dist : 2 ≤ cwDist v₁ v₃ ∧ 2 ≤ cwDist v₃ v₁ := by
        have h1 : 0 < cwDist v₁ v₃ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₃ v₁ := Nat.pos_of_ne_zero fun h ↦ hv3_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at h13_not; push Not at h13_not; omega
      have d12 : cwDist v₁ v₂ = 1 := hB1_nxt ▸ cwDist_cwNext (by omega) v₁
      obtain ⟨heq23, hz23⟩ := cwArc_of_cwNext_left d12 hv3_ne2.symm hv3_ne1.symm
      have hk1 : IsValidKey w (v₂, v₃, some v₁) := isValidKey_some_iff.mpr
        ⟨hv3_ne2.symm, hz23, hv1_lt v₂ hv2_ne1, hv1_lt v₃ hv3_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2
            (mem_cwArc_of_inStrictArc hz23) (h ▸ hx)
          ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
           hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩⟩
      have hk2 : IsValidKey w (v₃, v₁, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h13_dist.2, fun x hx ↦
        have hx2 : x ≠ v₂ := fun h ↦ by
          subst h
          have h2_in : InStrictArc v₁ v₃ v₂ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          exact not_inStrictArc_of_mem_cwArc hv3_ne1.symm (mem_cwArc_of_inStrictArc h2_in) hx
        ⟨hv3_lt x (inStrictArc_ne_right hx) hx2 (inStrictArc_ne_left hx),
         hv1_lt x (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolve2 (v₂, v₃, some v₁) (v₃, v₁, none) hk1 hk2
      have h12U : IsBoundaryAdj i1 i2 :=
        (hadj_U i1 i2 (by intro h; exact hv2_ne1 (by rw [← hi2, ← h, hi1]))).mpr (by rwa [hi1, hi2])
      have h13U : ¬ IsBoundaryAdj i1 i3 := fun h ↦ h13_not
        (by have := (hadj_U i1 i3 (by intro h0; exact hv3_ne1 (by rw [← hi3, ← h0, hi1]))).mp h
            rwa [hi1, hi3] at this)
      have hbst :=
                bstBranches_caseB1 w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm h12U h13U
      rw [hi1, hi3] at hbst; simp only [Finset.univ_inter] at hbst
      have heq_opt := eq_of_bstBranches_one hf hw Finset.univ h4U hbst
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← heq_opt]
      simp only [branchWeight_pair,
        subpolyOfKey_none, subpolyOfKey_some, ← heq23]
    · -- Case B1b: `v₁` adj to `v₂ = cwPrev v₁`, not to `v₃`.
      change ¬ (IsBoundaryAdj v₁ v₂ ∧ IsBoundaryAdj v₁ v₃) at hA
      change IsBoundaryAdj v₁ v₂ at hB1; change v₂ ≠ cwNext v₁ at hB1_nxt
      have h13_not : ¬ IsBoundaryAdj v₁ v₃ := fun h ↦ hA ⟨hB1, h⟩
      have h13_dist : 2 ≤ cwDist v₁ v₃ ∧ 2 ≤ cwDist v₃ v₁ := by
        have h1 : 0 < cwDist v₁ v₃ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₃ v₁ := Nat.pos_of_ne_zero fun h ↦ hv3_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at h13_not; push Not at h13_not; omega
      have h2_prv : v₂ = cwPrev v₁ :=
        ((isBoundaryAdj_iff_next_or_prev (by omega)).mp hB1).resolve_left hB1_nxt
      have d21 : cwDist v₂ v₁ = 1 := h2_prv ▸ cwDist_cwPrev_self (by omega) v₁
      obtain ⟨heq32, hz32⟩ := cwArc_of_cwPrev_right d21 hv3_ne2 hv3_ne1
      have hk1 : IsValidKey w (v₁, v₃, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h13_dist.1, fun x hx ↦
        have hx2 : x ≠ v₂ := fun h ↦ by
          subst h
          have h2_in : InStrictArc v₃ v₁ v₂ := inStrictArc_of_mem_cwArc_ne
            (by rw [heq32]; exact Finset.mem_insert_of_mem (by rw [mem_cwArc])) hv3_ne2.symm hv2_ne1
          exact not_inStrictArc_of_mem_cwArc hv3_ne1 (mem_cwArc_of_inStrictArc h2_in) hx
        ⟨hv1_lt x (inStrictArc_ne_left hx),
         hv3_lt x (inStrictArc_ne_left hx) hx2 (inStrictArc_ne_right hx)⟩⟩
      have hk2 : IsValidKey w (v₃, v₂, some v₁) := isValidKey_some_iff.mpr
        ⟨hv3_ne2, hz32, hv1_lt v₃ hv3_ne1, hv1_lt v₂ hv2_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2.symm
            (mem_cwArc_of_inStrictArc hz32) (h ▸ hx)
          ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
           hv2_lt x hx1 (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolve2 (v₁, v₃, none) (v₃, v₂, some v₁) hk1 hk2
      have h12U : IsBoundaryAdj i1 i2 :=
        (hadj_U i1 i2 (by intro h; exact hv2_ne1 (by rw [← hi2, ← h, hi1]))).mpr (by rwa [hi1, hi2])
      have h13U : ¬ IsBoundaryAdj i1 i3 := fun h ↦ h13_not
        (by have := (hadj_U i1 i3 (by intro h0; exact hv3_ne1 (by rw [← hi3, ← h0, hi1]))).mp h
            rwa [hi1, hi3] at this)
      have hbst :=
                bstBranches_caseB1 w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm h12U h13U
      rw [hi1, hi3] at hbst; simp only [Finset.univ_inter] at hbst
      have heq_opt := eq_of_bstBranches_one hf hw Finset.univ h4U hbst
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← heq_opt]
      simp only [branchWeight_pair,
        subpolyOfKey_none, subpolyOfKey_some, ← heq32]
    · -- Case B2a: `v₁` adj to `v₃ = cwNext v₁`, not to `v₂`.
      change ¬ IsBoundaryAdj v₁ v₂ at hB1
      change IsBoundaryAdj v₁ v₃ at hB2; change v₃ = cwNext v₁ at hB2_nxt
      have h12_dist : 2 ≤ cwDist v₁ v₂ ∧ 2 ≤ cwDist v₂ v₁ := by
        have h1 : 0 < cwDist v₁ v₂ :=
          Nat.pos_of_ne_zero fun h ↦ hv2_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₂ v₁ := Nat.pos_of_ne_zero fun h ↦ hv2_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at hB1; push Not at hB1; omega
      have d13 : cwDist v₁ v₃ = 1 := hB2_nxt ▸ cwDist_cwNext (by omega) v₁
      obtain ⟨heq32, hz32⟩ := cwArc_of_cwNext_left d13 hv3_ne2 hv2_ne1.symm
      have hk1 : IsValidKey w (v₃, v₂, some v₁) := isValidKey_some_iff.mpr
        ⟨hv3_ne2, hz32, hv1_lt v₃ hv3_ne1, hv1_lt v₂ hv2_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2.symm
            (mem_cwArc_of_inStrictArc hz32) (h ▸ hx)
          ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
           hv2_lt x hx1 (inStrictArc_ne_right hx)⟩⟩
      have hk2 : IsValidKey w (v₂, v₁, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h12_dist.2, fun x hx ↦
        have hx3 : x ≠ v₃ := fun h ↦ by
          subst h
          have h3_in : InStrictArc v₁ v₂ v₃ := inStrictArc_iff.mpr ⟨by omega, by omega⟩
          exact not_inStrictArc_of_mem_cwArc hv2_ne1.symm (mem_cwArc_of_inStrictArc h3_in) hx
        ⟨hv2_lt x (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
         hv1_lt x (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolve2 (v₃, v₂, some v₁) (v₂, v₁, none) hk1 hk2
      have h12U : ¬ IsBoundaryAdj i1 i2 := fun h ↦ hB1
        (by have := (hadj_U i1 i2 (by intro h0; exact hv2_ne1 (by rw [← hi2, ← h0, hi1]))).mp h
            rwa [hi1, hi2] at this)
      have h13U : IsBoundaryAdj i1 i3 :=
        (hadj_U i1 i3 (by intro h; exact hv3_ne1 (by rw [← hi3, ← h, hi1]))).mpr (by rwa [hi1, hi3])
      have hbst :=
                bstBranches_caseB2 w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm h12U h13U
      rw [hi1, hi2] at hbst; simp only [Finset.univ_inter] at hbst
      have heq_opt := eq_of_bstBranches_one hf hw Finset.univ h4U hbst
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← heq_opt]
      simp only [branchWeight_pair,
        subpolyOfKey_none, subpolyOfKey_some, ← heq32]
    · -- Case B2b: `v₁` adj to `v₃ = cwPrev v₁`, not to `v₂`.
      change ¬ IsBoundaryAdj v₁ v₂ at hB1
      change IsBoundaryAdj v₁ v₃ at hB2; change v₃ ≠ cwNext v₁ at hB2_nxt
      have h12_dist : 2 ≤ cwDist v₁ v₂ ∧ 2 ≤ cwDist v₂ v₁ := by
        have h1 : 0 < cwDist v₁ v₂ :=
          Nat.pos_of_ne_zero fun h ↦ hv2_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₂ v₁ := Nat.pos_of_ne_zero fun h ↦ hv2_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at hB1; push Not at hB1; omega
      have h3_prv : v₃ = cwPrev v₁ :=
        ((isBoundaryAdj_iff_next_or_prev (by omega)).mp hB2).resolve_left hB2_nxt
      have d31 : cwDist v₃ v₁ = 1 := h3_prv ▸ cwDist_cwPrev_self (by omega) v₁
      obtain ⟨heq23, hz23⟩ := cwArc_of_cwPrev_right d31 hv3_ne2.symm hv2_ne1
      have hk1 : IsValidKey w (v₁, v₂, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h12_dist.1, fun x hx ↦
        ⟨hv1_lt x (inStrictArc_ne_left hx),
         hv2_lt x (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩⟩
      have hk2 : IsValidKey w (v₂, v₃, some v₁) := isValidKey_some_iff.mpr
        ⟨hv3_ne2.symm, hz23, hv1_lt v₂ hv2_ne1, hv1_lt v₃ hv3_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2
            (mem_cwArc_of_inStrictArc hz23) (h ▸ hx)
          ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
           hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolve2 (v₁, v₂, none) (v₂, v₃, some v₁) hk1 hk2
      have h12U : ¬ IsBoundaryAdj i1 i2 := fun h ↦ hB1
        (by have := (hadj_U i1 i2 (by intro h0; exact hv2_ne1 (by rw [← hi2, ← h0, hi1]))).mp h
            rwa [hi1, hi2] at this)
      have h13U : IsBoundaryAdj i1 i3 :=
        (hadj_U i1 i3 (by intro h; exact hv3_ne1 (by rw [← hi3, ← h, hi1]))).mpr (by rwa [hi1, hi3])
      have hbst :=
                bstBranches_caseB2 w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm h12U h13U
      rw [hi1, hi2] at hbst; simp only [Finset.univ_inter] at hbst
      have heq_opt := eq_of_bstBranches_one hf hw Finset.univ h4U hbst
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← heq_opt]
      simp only [branchWeight_pair,
        subpolyOfKey_none, subpolyOfKey_some, ← heq23]
    · -- Case C1: `v₁` adjacent to neither `v₂` nor `v₃`, with `InStrictArc v₁ v₃ v₂`.
      change ¬ IsBoundaryAdj v₁ v₂ at hB1; change ¬ IsBoundaryAdj v₁ v₃ at hB2
      change InStrictArc v₁ v₃ v₂ at h23
      have h12_dist : 2 ≤ cwDist v₁ v₂ ∧ 2 ≤ cwDist v₂ v₁ := by
        have h1 : 0 < cwDist v₁ v₂ :=
          Nat.pos_of_ne_zero fun h ↦ hv2_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₂ v₁ :=
          Nat.pos_of_ne_zero fun h ↦ hv2_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at hB1; push Not at hB1; omega
      have h13_dist : 2 ≤ cwDist v₁ v₃ ∧ 2 ≤ cwDist v₃ v₁ := by
        have h1 : 0 < cwDist v₁ v₃ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₃ v₁ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at hB2; push Not at hB2; omega
      have h12U : ¬ IsBoundaryAdj i1 i2 := fun h ↦ hB1 (by
        have := (hadj_U i1 i2 fun h0 ↦ hv2_ne1 (by rw [← hi2, ← h0, hi1])).mp h
        rwa [hi1, hi2] at this)
      have h13U : ¬ IsBoundaryAdj i1 i3 := fun h ↦ hB2 (by
        have := (hadj_U i1 i3 fun h0 ↦ hv3_ne1 (by rw [← hi3, ← h0, hi1])).mp h
        rwa [hi1, hi3] at this)
      have hbstC := bstBranches_caseC w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm h12U h13U
      rw [hi1, hi2, hi3] at hbstC
      have h1_in_32 : InStrictArc v₃ v₂ v₁ := by
        have h1 := cwDist_add_of_inStrictArc h23
        have h2 := cwDist_add_symm hv3_ne2.symm
        have h3 := cwDist_add_symm hv3_ne1
        have h4 := cwDist_add_symm hv2_ne1
        have h23_pos : 0 < cwDist v₂ v₃ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne2.symm (cwDist_eq_zero_iff.mp h)
        exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
      have hk1 : IsValidKey w (v₁, v₂, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h12_dist.1, fun x hx ↦
          ⟨hv1_lt x (inStrictArc_ne_left hx),
           hv2_lt x (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩⟩
      have hk2 : IsValidKey w (v₂, v₃, some v₁) := isValidKey_some_iff.mpr
        ⟨hv3_ne2.symm, h1_in_32, hv1_lt v₂ hv2_ne1, hv1_lt v₃ hv3_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2
            (mem_cwArc_of_inStrictArc h1_in_32) (h ▸ hx)
          ⟨hv2_lt x hx1 (inStrictArc_ne_left hx),
           hv3_lt x hx1 (inStrictArc_ne_left hx) (inStrictArc_ne_right hx)⟩⟩
      have hk3 : IsValidKey w (v₃, v₁, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h13_dist.2, fun x hx ↦
          have hx2 : x ≠ v₂ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne1.symm
            (mem_cwArc_of_inStrictArc h23) (h ▸ hx)
          ⟨hv3_lt x (inStrictArc_ne_right hx) hx2 (inStrictArc_ne_left hx),
           hv1_lt x (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolve3 (v₁, v₂, none) (v₂, v₃, some v₁) (v₃, v₁, none) hk1 hk2 hk3
      have hbst := hbstC.1 h23; simp only [Finset.univ_inter] at hbst
      have heq_opt := eq_of_bstBranches_one hf hw Finset.univ h4U hbst
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← heq_opt]
      simp only [branchWeight_triple, subpolyOfKey_none, subpolyOfKey_some]
    · -- Case C2: `v₁` adjacent to neither `v₂` nor `v₃`, with `¬ InStrictArc v₁ v₃ v₂`.
      change ¬ IsBoundaryAdj v₁ v₂ at hB1; change ¬ IsBoundaryAdj v₁ v₃ at hB2
      change ¬ InStrictArc v₁ v₃ v₂ at h23
      have h12_dist : 2 ≤ cwDist v₁ v₂ ∧ 2 ≤ cwDist v₂ v₁ := by
        have h1 : 0 < cwDist v₁ v₂ :=
          Nat.pos_of_ne_zero fun h ↦ hv2_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₂ v₁ :=
          Nat.pos_of_ne_zero fun h ↦ hv2_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at hB1; push Not at hB1; omega
      have h13_dist : 2 ≤ cwDist v₁ v₃ ∧ 2 ≤ cwDist v₃ v₁ := by
        have h1 : 0 < cwDist v₁ v₃ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne1.symm (cwDist_eq_zero_iff.mp h)
        have h2 : 0 < cwDist v₃ v₁ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne1 (cwDist_eq_zero_iff.mp h)
        rw [isBoundaryAdj_iff] at hB2; push Not at hB2; omega
      have h12U : ¬ IsBoundaryAdj i1 i2 := fun h ↦ hB1 (by
        have := (hadj_U i1 i2 fun h0 ↦ hv2_ne1 (by rw [← hi2, ← h0, hi1])).mp h
        rwa [hi1, hi2] at this)
      have h13U : ¬ IsBoundaryAdj i1 i3 := fun h ↦ hB2 (by
        have := (hadj_U i1 i3 fun h0 ↦ hv3_ne1 (by rw [← hi3, ← h0, hi1])).mp h
        rwa [hi1, hi3] at this)
      have hbstC := bstBranches_caseC w Finset.univ h4U hrU0.symm hrU1.symm hrU2.symm h12U h13U
      rw [hi1, hi2, hi3] at hbstC
      have h32 : InStrictArc v₁ v₂ v₃ := by
        rcases mem_cwArc_or_inStrictArc hv2_ne1.symm v₃ with h | h
        · exact inStrictArc_of_mem_cwArc_ne h hv3_ne1 hv3_ne2
        · exfalso; apply h23
          have h1 := cwDist_add_of_inStrictArc h
          have h2 := cwDist_add_symm hv2_ne1.symm
          have h3 := cwDist_add_symm hv3_ne1.symm
          have h23_pos : 0 < cwDist v₂ v₃ :=
            Nat.pos_of_ne_zero fun h0 ↦ hv3_ne2.symm (cwDist_eq_zero_iff.mp h0)
          exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
      have h1_in_23 : InStrictArc v₂ v₃ v₁ := by
        have h1 := cwDist_add_of_inStrictArc h32
        have h2 := cwDist_add_symm hv3_ne2
        have h3 := cwDist_add_symm hv3_ne1
        have h4 := cwDist_add_symm hv2_ne1
        have h32_pos : 0 < cwDist v₃ v₂ :=
          Nat.pos_of_ne_zero fun h ↦ hv3_ne2 (cwDist_eq_zero_iff.mp h)
        exact inStrictArc_iff.mpr ⟨by omega, by omega⟩
      have hk1 : IsValidKey w (v₁, v₃, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h13_dist.1, fun x hx ↦
          have hx2 : x ≠ v₂ := fun h ↦ by
            subst h
            exact lt_irrefl _ (lt_trans (inStrictArc_iff.mp hx).2 (inStrictArc_iff.mp h32).2)
          ⟨hv1_lt x (inStrictArc_ne_left hx),
           hv3_lt x (inStrictArc_ne_left hx) hx2 (inStrictArc_ne_right hx)⟩⟩
      have hk2 : IsValidKey w (v₃, v₂, some v₁) := isValidKey_some_iff.mpr
        ⟨hv3_ne2, h1_in_23, hv1_lt v₃ hv3_ne1, hv1_lt v₂ hv2_ne1, fun x hx ↦
          have hx1 : x ≠ v₁ := fun h ↦ not_inStrictArc_of_mem_cwArc hv3_ne2.symm
            (mem_cwArc_of_inStrictArc h1_in_23) (h ▸ hx)
          ⟨hv3_lt x hx1 (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
           hv2_lt x hx1 (inStrictArc_ne_right hx)⟩⟩
      have hk3 : IsValidKey w (v₂, v₁, none) :=
        isValidKey_none_iff.mpr <| isBridge_iff.mpr ⟨h12_dist.2, fun x hx ↦
          have hx3 : x ≠ v₃ := fun h ↦ not_inStrictArc_of_mem_cwArc hv2_ne1.symm
            (mem_cwArc_of_inStrictArc h32) (h ▸ hx)
          ⟨hv2_lt x (inStrictArc_ne_right hx) (inStrictArc_ne_left hx),
           hv1_lt x (inStrictArc_ne_right hx)⟩⟩
      have hs := hsolve3 (v₁, v₃, none) (v₃, v₂, some v₁) (v₂, v₁, none) hk1 hk2 hk3
      have hbst := hbstC.2 h23; simp only [Finset.univ_inter] at hbst
      have heq_opt := eq_of_bstBranches_one hf hw Finset.univ h4U hbst
      refine ⟨?_, by have ht := hs.2; dsimp only [S, D0, v₁, v₂, v₃, v₄] at ht; omega⟩
      rw [hs.1, ← hopt_U, ← heq_opt]
      simp only [branchWeight_triple, subpolyOfKey_none, subpolyOfKey_some]

/-- **Exact Optimality of `memoizedBSTSolve` (`main.tex:505-615`)**: for any `n ≥ 3`, monotone
triangle-weight function `f` on `Set.range w`, and distinct weights `w`, the memoized search-tree
algorithm returns the exact optimal triangulation weight `optWeight f w hn`. -/
theorem memoizedBSTSolve_ret_eq_optWeight {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (hn : 3 ≤ n) (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w) :
    (memoizedBSTSolve f w hn).ret = optWeight f w hn :=
  (memoizedBSTSolve_spec f w hn hf hw).1

/-- **Explicit Quadratic Time Bound of `memoizedBSTSolve` (`main.tex:505-615`)**:
for any `n ≥ 3`, monotonic `f`, and distinct weights `w`, `memoizedBSTSolve` runs in at most
`16 * n ^ 2` elementary operations (including bridge discovery, `S` population, `D` initialization,
and memoized DFS). -/
theorem memoizedBSTSolve_time_le {n : ℕ} (f : TriangleWeightFn) (w : Fin n → ℝ)
    (hn : 3 ≤ n) (hf : f.IsMonotonicOn (Set.range w)) (hw : Function.Injective w) :
    (memoizedBSTSolve f w hn).time ≤ 16 * n ^ 2 := by
  have ht := (memoizedBSTSolve_spec f w hn hf hw).2
  have hsub : n - 2 ≤ n := Nat.sub_le n 2
  have hsq1 : (n - 2) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hsub 2
  have hlin : 4 * n + 6 ≤ 2 * n ^ 2 := by nlinarith
  omega

/-- **Asymptotic $O(n^2)$ Worst-Case Complexity (`main.tex:505-615`)**: for any family of
monotone triangle-weight functions and distinct-weight $n$-gons, the running time of
`memoizedBSTSolve` is `O(n^2)`. -/
theorem memoizedBSTSolve_time_isBigO (f : TriangleWeightFn)
    (f_w : ∀ n : ℕ, { w : Fin n → ℝ // f.IsMonotonicOn (Set.range w) ∧ Function.Injective w }) :
    (fun n : ℕ ↦ if h : 3 ≤ n then ((memoizedBSTSolve f (f_w n).1 h).time : ℝ) else 0)
      =O[Filter.atTop] (fun n : ℕ ↦ (n : ℝ) ^ 2) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨16, Filter.eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩⟩
  simp only [hn, ↓reduceDIte, Real.norm_natCast, Real.norm_of_nonneg (sq_nonneg (n : ℝ))]
  have h := memoizedBSTSolve_time_le f (f_w n).1 hn (f_w n).2.1 (f_w n).2.2
  exact_mod_cast h

end Papers.arxiv_2104_01777
