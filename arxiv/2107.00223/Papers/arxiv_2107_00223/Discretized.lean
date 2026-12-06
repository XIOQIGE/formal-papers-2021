module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kei Uchizawa, Haruki Abe, "Exponential
   Lower Bounds for Threshold Circuits of Sub-Linear Depth and Energy", arXiv:2107.00223,
   https://arxiv.org/abs/2107.00223. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2107_00223.Defs
public import Papers.arxiv_2107_00223.BinarySearch
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

import Papers.arxiv_2107_00223.DiscretizedSim
import Papers.arxiv_2107_00223.LowerBound
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank Lower Bounds for Discretized Circuits (Theorems 3 and 9)

This module formalizes **Theorem 9 (`thm:LB_discretizer`, `disj.tex:661-666`)** and
**Theorem 3 (`thm:Intro_Dscr`, `disj.tex:171-176`)** of `arXiv:2107.00223`, together with the
non-degenerate joint witness `exists_nondegenerate_witness_discretizedSigmoid`.
-/

public section

namespace Papers.arxiv_2107_00223

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Communication Finset

/-! ### Theorem 9 (`thm:LB_discretizer`) and Theorem 3 (`thm:Intro_Dscr`) -/

/-- **Theorem 9 (`thm:LB_discretizer`, `disj.tex:661-666`)**: for any discretized activation
function `act : ℝ → ℝ` with an interval silent range `I`, and any discretized circuit `c` of size
`≤ s`, depth `≤ d`, energy `≤ e`, and weight `≤ w` (with `1 ≤ n, 2 ≤ s, 1 ≤ d, 1 ≤ w`),
`log₂(rk(M_c)) ≤ 792 * e * d * (log₂ s + log₂ w + log₂ n) ^ 3`. -/
theorem thm_LB_discretizer {act : ℝ → ℝ} {I : Set ℝ} (hsil : HasSilentRange act I)
    {n s d e w : ℕ} (hn : 1 ≤ n) (hs : 2 ≤ s) (hd : 1 ≤ d) (hw : 1 ≤ w)
    (c : DiscretizedCircuit n) (hdisc : IsDiscretizedCircuit c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : discretizedEnergy act c ≤ e) (hweight : HasDiscretizedWeightBound act c w) :
    Real.logb 2 ((discretizedCommMatrix act c).rank : ℝ) ≤
      792 * (e : ℝ) * (d : ℝ) *
        (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) ^ 3 := by
  have hs_pos : (0 : ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hw_pos : (0 : ℝ) < w := by exact_mod_cast (show 0 < w by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h1s : (1 : ℝ) ≤ Real.logb 2 (s : ℝ) := by
    have h2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ Real.logb 2 (s : ℝ) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
  have h0w : 0 ≤ Real.logb 2 (w : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hw)
  have h0n : 0 ≤ Real.logb 2 (n : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast hn)
  set L : ℝ := Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)
  have hL1 : 1 ≤ L := by linarith
  by_cases he0 : e = 0
  · subst he0
    obtain ⟨gclf, hgclf_out, _, _⟩ := hdisc
    have hzero : ∀ a b : Fin n → Bool, discretizedEvalPair act c a b = false := by
      intro a b
      have hcard0 : (Finset.univ.filter fun g : Fin c.size =>
          c.program.eval (discretizedInterpretation act)
            (realInput n (WeightedThreshold.inputOfSplit (splitInputs n) a b)) g ≠ 0).card ≤ 0 :=
        (Finset.le_sup (f := fun y : Fin (2 * n) → Bool =>
          (Finset.univ.filter fun g : Fin c.size =>
            c.program.eval (discretizedInterpretation act) (realInput n y) g ≠ 0).card)
          (Finset.mem_univ _)).trans henergy
      have hg0 : c.program.eval (discretizedInterpretation act)
          (realInputOfSplit n a b) gclf = 0 := by
        by_contra hne
        have hpos : 0 < (Finset.univ.filter fun g : Fin c.size =>
            c.program.eval (discretizedInterpretation act)
              (realInput n (WeightedThreshold.inputOfSplit (splitInputs n) a b)) g ≠ 0).card :=
          Finset.card_pos.mpr ⟨gclf, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
        omega
      rw [discretizedEvalPair_eq_decide, Circuit.eval_of_output_eq_gate hgclf_out, hg0]
      simp
    have hM0 : discretizedCommMatrix act c = 0 := by
      ext a b
      simp [discretizedCommMatrix_entry, hzero a b]
    rw [hM0, Matrix.rank_zero, Nat.cast_zero, Real.logb_zero]
    simp
  · have he1 : 1 ≤ e := Nat.pos_of_ne_zero he0
    obtain ⟨c', hout', hs', hd', he', hw', hcomp'⟩ :=
      exists_thresholdCircuit_simulating_discretized hsil c hdisc
        hsize hdepth henergy hweight
    set M := 2 * (2 * n + s) * w + 1
    set H := Nat.clog 2 M + 1
    have hM_ge9 : 9 ≤ M := by
      have h1 : 4 ≤ 2 * n + s := by omega
      have h2 : 8 ≤ 2 * (2 * n + s) * w := by nlinarith
      omega
    have hclog_ge4 : 4 ≤ Nat.clog 2 M := by
      by_contra hlt
      have hle3 : Nat.clog 2 M ≤ 3 := by omega
      have hpow : M ≤ 2 ^ Nat.clog 2 M := Nat.le_pow_clog (by omega) M
      have h23 : 2 ^ Nat.clog 2 M ≤ 2 ^ 3 := Nat.pow_le_pow_right (by omega) hle3
      omega
    have hH_ge5 : 5 ≤ H := by omega
    have hM_le_8 : M ≤ 8 * (s * w * n) := by
      have h2n : 2 * n ≤ s * n := Nat.mul_le_mul_right n hs
      have hs_le : s ≤ s * n := Nat.le_mul_of_pos_right s hn
      have hsum : 2 * n + s ≤ 2 * (s * n) := by omega
      have hmul : 2 * (2 * n + s) * w ≤ 4 * (s * w * n) := by nlinarith
      have hswn : 2 ≤ s * w * n := by nlinarith
      omega
    have hlog_swn : Real.logb 2 ((s * w * n : ℕ) : ℝ) = L := by
      push_cast
      rw [Real.logb_mul (mul_pos hs_pos hw_pos).ne' hn_pos.ne',
        Real.logb_mul hs_pos.ne' hw_pos.ne']
    have hlogM_le : Real.logb 2 (M : ℝ) ≤ 3 + L := by
      have hM_real : (M : ℝ) ≤ (8 : ℝ) * ((s * w * n : ℕ) : ℝ) := by exact_mod_cast hM_le_8
      have hM_pos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have hswn_pos : (0 : ℝ) < ((s * w * n : ℕ) : ℝ) := by positivity
      calc
        Real.logb 2 (M : ℝ) ≤ Real.logb 2 ((8 : ℝ) * ((s * w * n : ℕ) : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hM_pos hM_real
        _ = Real.logb 2 (2 ^ 3 : ℝ) + Real.logb 2 ((s * w * n : ℕ) : ℝ) := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.logb_mul (by positivity) hswn_pos.ne']
        _ = 3 + L := by
          rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, hlog_swn]
          norm_num
    have hH_le : (H : ℝ) ≤ 6 * L := by
      have hlt_pow : 2 ^ (Nat.clog 2 M - 1) < M :=
        Nat.pow_pred_clog_lt_self (x := M) 2 (by omega)
      have hlt_real : ((2 : ℝ) ^ (Nat.clog 2 M - 1)) < (M : ℝ) := by exact_mod_cast hlt_pow
      have hlog_lt := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hlt_real
      rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog_lt
      have hcast_sub : ((Nat.clog 2 M - 1 : ℕ) : ℝ) = (Nat.clog 2 M : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast_sub] at hlog_lt
      have hH_cast : (H : ℝ) = (Nat.clog 2 M : ℝ) + 1 := by simp [H]
      linarith
    have hlogS'_le : Real.logb 2 ((2 * s * M : ℕ) : ℝ) ≤ 6 * L := by
      have hpos : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
      have h1 : Real.logb 2 ((2 * s * M : ℕ) : ℝ) =
          1 + Real.logb 2 (s : ℝ) + Real.logb 2 (M : ℝ) := by
        push_cast
        rw [Real.logb_mul (mul_pos (by norm_num) hs_pos).ne' hpos.ne',
          Real.logb_mul (by norm_num) hs_pos.ne', Real.logb_self_eq_one (by norm_num)]
      rw [h1]
      linarith
    have hrank_eq : discretizedCommMatrix act c = circuitCommMatrix c' :=
      (circuitCommMatrix_eq_of_computes hcomp').symm
    have hlb := log_rank_circuitCommMatrix_le (n := n) (s := 2 * s * M) (d := d * H)
      (e := 2 * e * H) (w := M) hn (by nlinarith) (by nlinarith) (by nlinarith) (by omega)
      c' hout' hs' hd' (by nlinarith) hw'.toHasIntWeightsLe
    rw [hrank_eq]
    have hterm1 : ((2 * e * H : ℕ) : ℝ) ≤ 12 * (e : ℝ) * L := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) e]
    have hterm2 : ((d * H : ℕ) : ℝ) ≤ 6 * (d : ℝ) * L := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) d]
    have hterm3 : Real.logb 2 ((2 * s * M : ℕ) : ℝ) + Real.logb 2 (M : ℝ) +
        Real.logb 2 (n : ℝ) ≤ 11 * L := by
      linarith
    have hprod_nonneg : 0 ≤ Real.logb 2 ((2 * s * M : ℕ) : ℝ) + Real.logb 2 (M : ℝ) +
        Real.logb 2 (n : ℝ) := by
      have h1 : 0 ≤ Real.logb 2 ((2 * s * M : ℕ) : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ 2 * s * M by nlinarith))
      have h2 : 0 ≤ Real.logb 2 (M : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ M by omega))
      linarith
    have hmul12 : ((2 * e * H : ℕ) : ℝ) * ((d * H : ℕ) : ℝ) ≤
        (12 * (e : ℝ) * L) * (6 * (d : ℝ) * L) :=
      mul_le_mul hterm1 hterm2 (by positivity) (by positivity)
    calc
      Real.logb 2 ((circuitCommMatrix c').rank : ℝ)
          ≤ ((2 * e * H : ℕ) : ℝ) * ((d * H : ℕ) : ℝ) *
              (Real.logb 2 ((2 * s * M : ℕ) : ℝ) + Real.logb 2 (M : ℝ) +
                Real.logb 2 (n : ℝ)) := hlb
      _ ≤ (12 * (e : ℝ) * L) * (6 * (d : ℝ) * L) * (11 * L) :=
          mul_le_mul hmul12 hterm3 hprod_nonneg (by positivity)
      _ = 792 * (e : ℝ) * (d : ℝ) * L ^ 3 := by ring

/-- **Theorem 3 (`thm:Intro_Dscr`, `disj.tex:171-176`)**: specialization of Theorem 9 to
linearly discretized sigmoid circuits (`linearDiscretizer b ∘ Real.sigmoid`, `1 ≤ b`):
`log₂(rk(M_c)) ≤ 792 * e * d * (log₂ s + log₂ w + log₂ n) ^ 3`. -/
theorem thm_Intro_Dscr {b n s d e w : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hs : 2 ≤ s)
    (hd : 1 ≤ d) (hw : 1 ≤ w)
    (c : DiscretizedCircuit n) (hdisc : IsDiscretizedCircuit c)
    (hsize : c.size ≤ s) (hdepth : c.depth ≤ d)
    (henergy : discretizedEnergy (fun x => linearDiscretizer b (Real.sigmoid x)) c ≤ e)
    (hweight : HasDiscretizedWeightBound (fun x => linearDiscretizer b (Real.sigmoid x)) c w) :
    Real.logb 2
      ((discretizedCommMatrix (fun x => linearDiscretizer b (Real.sigmoid x)) c).rank : ℝ) ≤
      792 * (e : ℝ) * (d : ℝ) *
        (Real.logb 2 (s : ℝ) + Real.logb 2 (w : ℝ) + Real.logb 2 (n : ℝ)) ^ 3 :=
  thm_LB_discretizer (hasSilentRange_discretizedSigmoid hb) hn hs hd hw c hdisc hsize hdepth
    henergy hweight

/-! ### Joint Non-Vacuity Witness for Discretized Sigmoid Circuits -/

/-- Non-degenerate joint witness for Theorem 3 (`thm:Intro_Dscr`) and Theorem 9
(`thm:LB_discretizer`): there exists a 2-gate, depth-2 discretized sigmoid circuit (`b = 2`,
`n = 1`, `s = 2`, `d = 2`, `e = 2`, `w = 4`) whose silent range is `(-∞, ln(1/3))` and whose
computed function is non-constant (`rank ≥ 1`). -/
theorem exists_nondegenerate_witness_discretizedSigmoid :
    let act := fun x => linearDiscretizer 2 (Real.sigmoid x)
    ∃ c : DiscretizedCircuit 1,
      IsDiscretizedCircuit c ∧
      c.size = 2 ∧
      c.depth = 2 ∧
      discretizedEnergy act c ≤ 2 ∧
      HasDiscretizedWeightBound act c 4 ∧
      1 ≤ (discretizedCommMatrix act c).rank := by
  intro act
  -- Gate 0 (`act`-gate): weight 2 on input 0, threshold 0.
  --   x_0 = 0 -> potential 0 -> σ(0) = 1/2 -> ⌊4 * 1/2⌋ / 4 = 2/4 = 1/2.
  --   x_0 = 1 -> potential 2 -> σ(2) ∈ (3/4, 1) -> ⌊4 * σ(2)⌋ / 4 = 3/4.
  -- Gate 1 (classifier): weight 4 on gate 0, threshold 3 -> fires iff gate 0 ≥ 3/4 iff x_0 = 1.
  let l0 : Line discretizedSignature 2 0 :=
    ⟨⟨1, fun _ => 2, 0, false⟩, fun _ => .input 0⟩
  let l1 : Line discretizedSignature 2 1 :=
    ⟨⟨1, fun _ => 4, 3, true⟩, fun _ => .gate 0⟩
  let prog : Program discretizedSignature 2 2 := (Program.empty.gate l0).gate l1
  let c : DiscretizedCircuit 1 := ⟨prog, fun _ => .gate 1⟩
  have hsig2 : (3 : ℝ) / 4 < Real.sigmoid 2 := by
    rw [Real.sigmoid_def]
    have hden : (0 : ℝ) < 1 + Real.exp (-2) := by positivity
    rw [← one_div, div_lt_div_iff₀ (by norm_num) hden]
    -- Need `3 * (1 + exp (-2)) < 4`, i.e., `exp (-2) < 1 / 3`, i.e., `3 < exp 2`.
    have hexp2 : (3 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
        linarith
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    have hexp_neg : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg 2
    rw [hexp_neg]
    have hinv : (Real.exp 2)⁻¹ < (1 : ℝ) / 3 := by
      rw [one_div, inv_lt_inv₀ (by positivity) (by norm_num)]
      exact hexp2
    linarith
  have hact0 : act 0 = 2 / 4 := by
    simp only [act, linearDiscretizer_eq_floor_div, Real.sigmoid_zero]
    have hfloor : ⌊(2 : ℝ) ^ 2 * 2⁻¹⌋ = 2 := by
      rw [show (2 : ℝ) ^ 2 * 2⁻¹ = (2 : ℤ) by norm_num, Int.floor_intCast]
    rw [hfloor]; norm_num
  have hact2 : act 2 = 3 / 4 := by
    simp only [act, linearDiscretizer_eq_floor_div]
    have hfloor : ⌊(2 : ℝ) ^ 2 * Real.sigmoid 2⌋ = 3 := by
      rw [Int.floor_eq_iff]
      have hlt1 := Real.sigmoid_lt_one 2
      constructor <;> norm_num <;> linarith
    rw [hfloor]; norm_num
  have hev0 : ∀ x : Fin 2 → Bool,
      c.program.eval (discretizedInterpretation act) (realInput 1 x) 0 =
        if x 0 then 3 / 4 else 2 / 4 := by
    intro x
    change (if false = true then
      if 0 ≤ (∑ _ : Fin 1, (2 : ℝ) * ((x 0).toNat : ℝ)) - 0 then (1 : ℝ) else 0
      else act ((∑ _ : Fin 1, (2 : ℝ) * ((x 0).toNat : ℝ)) - 0)) = _
    cases x 0 <;> simp [hact0, hact2]
  have hev1 : ∀ x : Fin 2 → Bool,
      c.program.eval (discretizedInterpretation act) (realInput 1 x) 1 =
        if x 0 then 1 else 0 := by
    intro x
    have h0 := hev0 x
    change (if true = true then
      if 0 ≤ (∑ _ : Fin 1, (4 : ℝ) *
        (Program.empty.gate l0 |>.eval (discretizedInterpretation act) (realInput 1 x) 0)) - 3
      then (1 : ℝ) else 0
      else act ((∑ _ : Fin 1, (4 : ℝ) *
        (Program.empty.gate l0 |>.eval (discretizedInterpretation act) (realInput 1 x) 0)) - 3)) = _
    have h0' : (Program.empty.gate l0).eval (discretizedInterpretation act) (realInput 1 x) 0 =
        if x 0 then 3 / 4 else 2 / 4 := h0
    rw [Fin.sum_univ_one, h0']
    cases x 0 <;> norm_num
  refine ⟨c, ?_, rfl, rfl, ?_, ?_, ?_⟩
  · refine ⟨1, rfl, rfl, fun g hg => ?_⟩
    fin_cases g
    · rfl
    · exact absurd rfl hg
  · refine Finset.sup_le fun x _ => ?_
    exact (Finset.card_le_univ _).trans (by simp [c])
  · -- Weight bound `w = 4` with `α = 1`!
    refine ⟨1, by norm_num, ?_, ?_⟩
    · intro g i
      have hline0 : c.program.lines 0 =
          (l0.mapWires Wire.Renaming.castSucc).mapWires Wire.Renaming.castSucc := by
        change ((Program.empty.gate l0).gate l1).lines ((0 : Fin 1).castSucc) = _
        rw [Program.lines_gate_castSucc]
        exact congrArg (fun l => l.mapWires Wire.Renaming.castSucc)
          (Program.lines_gate_last Program.empty l0)
      have hline1 : c.program.lines 1 = l1.mapWires Wire.Renaming.castSucc :=
        Program.lines_gate_last (Program.empty.gate l0) l1
      match g with
      | ⟨0, _⟩ =>
        change ∃ k : ℤ, 1 * discInputWeight c.program 0 i = (k : ℝ) ∧ |k| ≤ 4
        rw [one_mul, discInputWeight_eq_sum, hline0]
        change ∃ k : ℤ,
          (∑ _ : Fin 1, if Wire.input (0 : Fin 2) = Wire.input i then (2 : ℝ) else 0) =
            (k : ℝ) ∧ |k| ≤ 4
        rw [Fin.sum_univ_one]
        by_cases hi : (0 : Fin 2) = i
        · exact ⟨2, by simp [hi], by norm_num⟩
        · exact ⟨0, by simp [hi], by norm_num⟩
      | ⟨1, _⟩ =>
        change ∃ k : ℤ, 1 * discInputWeight c.program 1 i = (k : ℝ) ∧ |k| ≤ 4
        rw [one_mul, discInputWeight_eq_sum, hline1]
        change ∃ k : ℤ,
          (∑ _ : Fin 1, if Wire.gate (0 : Fin 2) = Wire.input i then (4 : ℝ) else 0) =
            (k : ℝ) ∧ |k| ≤ 4
        exact ⟨0, by simp, by norm_num⟩
    · intro g h a b
      have hline0 : c.program.lines 0 =
          (l0.mapWires Wire.Renaming.castSucc).mapWires Wire.Renaming.castSucc := by
        change ((Program.empty.gate l0).gate l1).lines ((0 : Fin 1).castSucc) = _
        rw [Program.lines_gate_castSucc]
        exact congrArg (fun l => l.mapWires Wire.Renaming.castSucc)
          (Program.lines_gate_last Program.empty l0)
      have hline1 : c.program.lines 1 = l1.mapWires Wire.Renaming.castSucc :=
        Program.lines_gate_last (Program.empty.gate l0) l1
      match g with
      | ⟨0, _⟩ =>
        change ∃ k : ℤ, 1 * (discGateWeight c.program 0 h * _) = (k : ℝ) ∧ |k| ≤ 4
        rw [one_mul, discGateWeight_eq_sum, hline0]
        refine ⟨0, ?_, by norm_num⟩
        change (∑ _ : Fin 1, if Wire.input (0 : Fin 2) = Wire.gate h then (2 : ℝ) else 0) * _ =
          ((0 : ℤ) : ℝ)
        simp
      | ⟨1, _⟩ =>
        change ∃ k : ℤ, 1 * (discGateWeight c.program 1 h * _) = (k : ℝ) ∧ |k| ≤ 4
        rw [one_mul, discGateWeight_eq_sum, hline1]
        match h with
        | ⟨0, _⟩ =>
          have hgw : (∑ a : Fin (l1.mapWires Wire.Renaming.castSucc).op.arity,
              if (l1.mapWires Wire.Renaming.castSucc).wires a = Wire.gate (0 : Fin 2)
              then (l1.mapWires Wire.Renaming.castSucc).op.weight a else 0) = 4 := by
            change (∑ _ : Fin 1,
              if Wire.gate (0 : Fin 2) = Wire.gate (0 : Fin 2) then (4 : ℝ) else 0) = 4
            simp
          change ∃ k : ℤ, (∑ a : Fin (l1.mapWires Wire.Renaming.castSucc).op.arity,
              if (l1.mapWires Wire.Renaming.castSucc).wires a = Wire.gate (0 : Fin 2)
              then (l1.mapWires Wire.Renaming.castSucc).op.weight a else 0) *
              c.program.eval (discretizedInterpretation act) (realInputOfSplit 1 a b) 0 = (k : ℝ) ∧
              |k| ≤ 4
          rw [hgw]
          have h0 := hev0 (WeightedThreshold.inputOfSplit (splitInputs 1) a b)
          change c.program.eval (discretizedInterpretation act) (realInputOfSplit 1 a b) 0 = _ at h0
          rw [h0]
          split_ifs
          · exact ⟨3, by norm_num, by norm_num⟩
          · exact ⟨2, by norm_num, by norm_num⟩
        | ⟨1, _⟩ =>
          have hgw : (∑ a : Fin (l1.mapWires Wire.Renaming.castSucc).op.arity,
              if (l1.mapWires Wire.Renaming.castSucc).wires a = Wire.gate (1 : Fin 2)
              then (l1.mapWires Wire.Renaming.castSucc).op.weight a else 0) = 0 := by
            change (∑ _ : Fin 1,
              if Wire.gate (0 : Fin 2) = Wire.gate (1 : Fin 2) then (4 : ℝ) else 0) = 0
            simp
          change ∃ k : ℤ, (∑ a : Fin (l1.mapWires Wire.Renaming.castSucc).op.arity,
              if (l1.mapWires Wire.Renaming.castSucc).wires a = Wire.gate (1 : Fin 2)
              then (l1.mapWires Wire.Renaming.castSucc).op.weight a else 0) * _ = (k : ℝ) ∧ |k| ≤ 4
          rw [hgw, zero_mul]
          exact ⟨0, by norm_num, by norm_num⟩
  · -- Nonzero entry at `(a1, b0)` implies `rank ≥ 1`.
    have heval : discretizedEvalPair act c (fun _ => true) (fun _ => false) = true := by
      rw [discretizedEvalPair_eq_decide,
        Circuit.eval_of_output_eq_gate (rfl : c.outputs 0 = .gate 1)]
      have h1 := hev1 (WeightedThreshold.inputOfSplit (splitInputs 1)
        (fun _ => true) (fun _ => false))
      change c.program.eval (discretizedInterpretation act)
        (realInputOfSplit 1 (fun _ => true) (fun _ => false)) 1 = _ at h1
      have h0x : WeightedThreshold.inputOfSplit (splitInputs 1)
          (fun _ => true) (fun _ => false) 0 = true := by
        change Sum.elim (fun _ => true) (fun _ => false) (splitInputs 1 (0 : Fin (2 * 1))) = true
        rw [splitInputs_one_zero]; rfl
      rw [h1, h0x]
      simp
    exact Module.finrank_pos_iff_exists_ne_zero.mpr
      ⟨⟨(discretizedCommMatrix act c).mulVecLin (Pi.single (fun _ => false) 1),
        ⟨Pi.single (fun _ => false) 1, rfl⟩⟩, fun h0 => by
          have hent := congrFun (congrArg Subtype.val h0) (fun _ => true)
          simp [Matrix.mulVec_single, discretizedCommMatrix_entry, heval] at hent⟩

end Papers.arxiv_2107_00223
