module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katrin Casel, Markus L. Schmid,
   "Fine-Grained Complexity of Regular Path Queries", arXiv:2101.01945,
   https://arxiv.org/abs/2101.01945, DOI: https://doi.org/10.46298/lmcs-19(4:15)2023. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_01945.WilliamsWilliamsBMM2

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4: Williams–Williams Subcubic Equivalence (`ComBMMHypothesis ↔ TriangleHypothesis`)

Combines `triangleOfBMM_spec` (`BMM → Triangle`) and `bmmOfTriangle_spec` (`Triangle → BMM`)
to prove the full Williams & Williams (2010) equivalence `ComBMMHypothesis 𝒞 ↔ TriangleHypothesis 𝒞`
for any algorithm class `𝒞 : Set WordRAM` closed under both combinatorial reductions.
-/

namespace Papers.arxiv_2101_01945

public section

private theorem rpow_le_rpow_of_ge_one {x a b : ℝ} (hx : 1 ≤ x) (hab : a ≤ b) :
    x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx hab

private theorem nat_fourth_root_bounds {n : ℕ} (hn : 1 ≤ n)
    (hEx : ∃ b, n ≤ b ^ 4) :
    let b := Nat.find hEx
    1 ≤ b ∧
    ((n : ℝ) ^ (1 / 4 : ℝ) ≤ (b : ℝ)) ∧
    ((b : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ)) ∧
    (((n + b - 1) / b : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
  intro b
  have hnb : n ≤ b ^ 4 := Nat.find_spec hEx
  have hb_pos : 1 ≤ b := by
    by_contra h0
    have hb0 : b = 0 := by omega
    rw [hb0] at hnb
    simp at hnb
    omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb_ge1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb_pos
  have hquarter_nonneg : (0 : ℝ) ≤ (1 / 4 : ℝ) := by norm_num
  have hlo : (n : ℝ) ^ (1 / 4 : ℝ) ≤ (b : ℝ) := by
    have h1 : (n : ℝ) ≤ ((b : ℝ) ^ (4 : ℕ)) := by exact_mod_cast hnb
    have h2 : (n : ℝ) ^ (1 / 4 : ℝ) ≤ ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow hn_pos.le h1 hquarter_nonneg
    have h3 : ((b : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = (b : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    linarith
  have hhi : (b : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ) := by
    have hmin : (b - 1) ^ 4 < n := by
      have hlt : b - 1 < b := by omega
      have hnot := Nat.find_min hEx hlt
      omega
    have h1 : ((b - 1 : ℕ) : ℝ) ^ (4 : ℕ) ≤ (n : ℝ) := by exact_mod_cast hmin.le
    have h2 : (((b - 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by positivity) h1 hquarter_nonneg
    have h3 : (((b - 1 : ℕ) : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = ((b - 1 : ℕ) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hbm1 : ((b - 1 : ℕ) : ℝ) = (b : ℝ) - 1 := by
      rw [Nat.cast_sub hb_pos, Nat.cast_one]
    have h4 : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := Real.one_le_rpow hn_ge1 hquarter_nonneg
    linarith
  have hs_hi : (((n + b - 1) / b : ℕ) : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    have hmul : ((n + b - 1) / b) * b ≤ n + b := by
      calc ((n + b - 1) / b) * b ≤ n + b - 1 := Nat.div_mul_le_self _ _
        _ ≤ n + b := Nat.sub_le _ _
    have hmulR : (((n + b - 1) / b : ℕ) : ℝ) * (b : ℝ) ≤ (n : ℝ) + (b : ℝ) := by
      exact_mod_cast hmul
    have hb_gt0 : (0 : ℝ) < (b : ℝ) := by linarith
    have hdiv : (((n + b - 1) / b : ℕ) : ℝ) ≤ (n : ℝ) / (b : ℝ) + 1 := by
      rw [le_iff_lt_or_eq]
      have hq : (((n + b - 1) / b : ℕ) : ℝ) ≤ ((n : ℝ) + (b : ℝ)) / (b : ℝ) :=
        (le_div_iff₀ hb_gt0).mpr hmulR
      rw [add_div, div_self hb_gt0.ne'] at hq
      exact le_iff_lt_or_eq.mp hq
    have hnr : (n : ℝ) / (b : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := by
      have hpos_r : (0 : ℝ) < (n : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn_pos _
      calc (n : ℝ) / (b : ℝ)
          ≤ (n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) :=
            div_le_div_of_nonneg_left hn_pos.le hpos_r hlo
        _ = (n : ℝ) ^ (1 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ ((1 : ℝ) - 1 / 4) := (Real.rpow_sub hn_pos _ _).symm
        _ = (n : ℝ) ^ (3 / 4 : ℝ) := by norm_num
    have h1le : (1 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.one_le_rpow hn_ge1 (by norm_num)
    linarith
  exact ⟨hb_pos, hlo, hhi, hs_hi⟩

private theorem combBMM_implies_triangle_real
    (n b s regB Tbound : ℕ) (C δ ε' : ℝ)
    (hn_ge1 : 1 ≤ n) (hb_pos : 1 ≤ b)
    (hb_hi : (b : ℝ) ≤ 2 * (n : ℝ) ^ (1 / 4 : ℝ))
    (hs_hi : (s : ℝ) ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ))
    (hC_pos : 0 < C) (hε'_pos : 0 < ε') (hε'_le1 : ε' ≤ 1) (hδ_eq : δ = ε' / 4)
    (hTb : (Tbound : ℝ) ≤ C * max 1 (((3 * b : ℕ) : ℝ) ^ (3 - ε')) + 1) :
    12 * (n : ℝ) + (s : ℝ) ^ 3 * (160 * (b : ℝ) ^ 2 + 4 * (regB : ℝ) +
        4 * (Tbound : ℝ) + 60) +
      (n : ℝ) ^ 2 * (40 * (b : ℝ) ^ 3 + 12) + 60 ≤
    (12 + 8 * (160 * 4 + 4 * (regB : ℝ) + 4 * (216 * C + 1) + 60) + (40 * 8 + 12) + 60) *
      (n : ℝ) ^ (3 - δ) := by
  have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hδ_pos : 0 < δ := by linarith
  have hδ_le : δ ≤ 1 / 4 := by linarith
  set R := (n : ℝ) ^ (3 - δ)
  have hR_ge1 : (1 : ℝ) ≤ R := Real.one_le_rpow hnR_ge1 (by clear * - hδ_le; linarith)
  have hn_le_R : (n : ℝ) ≤ R := by
    have h1 : (1 : ℝ) ≤ 3 - δ := by clear * - hδ_le; linarith
    simpa [Real.rpow_one] using rpow_le_rpow_of_ge_one hnR_ge1 h1
  have hn2_le_R : (n : ℝ) ^ 2 ≤ R := by
    have h2 : (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
    have h23 : (2 : ℝ) ≤ 3 - δ := by clear * - hδ_le; linarith
    rw [h2]; exact rpow_le_rpow_of_ge_one hnR_ge1 h23
  have hb_nonneg : (0 : ℝ) ≤ (b : ℝ) := Nat.cast_nonneg _
  have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hs3_le : (s : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ (9 / 4 : ℝ) := by
    calc (s : ℝ) ^ 3 ≤ (2 * (n : ℝ) ^ (3 / 4 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hs_nonneg hs_hi 3
      _ = 8 * ((n : ℝ) ^ (3 / 4 : ℝ)) ^ (3 : ℕ) := by ring
      _ = 8 * (n : ℝ) ^ (9 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; norm_num
  have hb2_le : (b : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    calc (b : ℝ) ^ 2 ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
          pow_le_pow_left₀ hb_nonneg hb_hi 2
      _ = 4 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (2 : ℕ) := by ring
      _ = 4 * (n : ℝ) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; norm_num
  have hb3_le : (b : ℝ) ^ 3 ≤ 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
    calc (b : ℝ) ^ 3 ≤ (2 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
          pow_le_pow_left₀ hb_nonneg hb_hi 3
      _ = 8 * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 : ℕ) := by ring
      _ = 8 * (n : ℝ) ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hnR_pos.le]; norm_num
  have hTbound_le : (Tbound : ℝ) ≤ 216 * C * (n : ℝ) ^ (3 / 4 - δ) + 1 := by
    have h3b_ge1 : (1 : ℝ) ≤ ((3 * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * b)
    have hpow_ge1 : (1 : ℝ) ≤ ((3 * b : ℕ) : ℝ) ^ (3 - ε') :=
      Real.one_le_rpow h3b_ge1 (by clear * - hε'_le1; linarith)
    rw [max_eq_right hpow_ge1] at hTb
    have h3b_le : ((3 * b : ℕ) : ℝ) ≤ 6 * (n : ℝ) ^ (1 / 4 : ℝ) := by
      have : ((3 * b : ℕ) : ℝ) = 3 * (b : ℝ) := by push_cast; ring
      clear * - this hb_hi; linarith
    have h3b_pow : ((3 * b : ℕ) : ℝ) ^ (3 - ε') ≤ 216 * (n : ℝ) ^ (3 / 4 - δ) := by
      calc ((3 * b : ℕ) : ℝ) ^ (3 - ε')
          ≤ (6 * (n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 - ε') :=
            Real.rpow_le_rpow (by positivity) h3b_le (by clear * - hε'_le1; linarith)
        _ = (6 : ℝ) ^ (3 - ε') * ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 - ε') :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ ≤ (6 : ℝ) ^ (3 : ℝ) * (n : ℝ) ^ (3 / 4 - δ) := by
            have h6 : (6 : ℝ) ^ (3 - ε') ≤ (6 : ℝ) ^ (3 : ℝ) :=
              rpow_le_rpow_of_ge_one (by norm_num) (by clear * - hε'_pos; linarith)
            have hn_eq : ((n : ℝ) ^ (1 / 4 : ℝ)) ^ (3 - ε') = (n : ℝ) ^ (3 / 4 - δ) := by
              rw [← Real.rpow_mul hnR_pos.le]
              congr 1; clear * - hδ_eq; linarith
            rw [hn_eq]
            exact mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = 216 * (n : ℝ) ^ (3 / 4 - δ) := by
            rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
    have hCmul := mul_le_mul_of_nonneg_left h3b_pow hC_pos.le
    clear * - hTb hCmul; linarith
  have h94_le_R : (n : ℝ) ^ (9 / 4 : ℝ) ≤ R :=
    rpow_le_rpow_of_ge_one hnR_ge1 (by clear * - hδ_le; linarith)
  have h114_le_R : (n : ℝ) ^ (11 / 4 : ℝ) ≤ R :=
    rpow_le_rpow_of_ge_one hnR_ge1 (by clear * - hδ_le; linarith)
  have hs3_le_R : (s : ℝ) ^ 3 ≤ 8 * R := by
    clear * - hs3_le h94_le_R; linarith
  have hs3b2_le_R : (s : ℝ) ^ 3 * (b : ℝ) ^ 2 ≤ 32 * R := by
    have h1 : (s : ℝ) ^ 3 * (b : ℝ) ^ 2 ≤
        (8 * (n : ℝ) ^ (9 / 4 : ℝ)) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) :=
      mul_le_mul hs3_le hb2_le (by positivity) (by positivity)
    have h2 : (n : ℝ) ^ (9 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ (11 / 4 : ℝ) := by
      rw [← Real.rpow_add hnR_pos]; norm_num
    rw [show (8 * (n : ℝ) ^ (9 / 4 : ℝ)) * (4 * (n : ℝ) ^ (1 / 2 : ℝ)) =
        32 * ((n : ℝ) ^ (9 / 4 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ)) by ring, h2] at h1
    clear * - h1 h114_le_R; linarith
  have hs3T_le_R : (s : ℝ) ^ 3 * (Tbound : ℝ) ≤ 8 * (216 * C + 1) * R := by
    have h1 : (s : ℝ) ^ 3 * (Tbound : ℝ) ≤
        (8 * (n : ℝ) ^ (9 / 4 : ℝ)) * (216 * C * (n : ℝ) ^ (3 / 4 - δ) + 1) :=
      mul_le_mul hs3_le hTbound_le (by positivity) (by positivity)
    have h2 : (n : ℝ) ^ (9 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 - δ) = R := by
      rw [← Real.rpow_add hnR_pos]; congr 1; ring
    have h1' : (s : ℝ) ^ 3 * (Tbound : ℝ) ≤
        (8 * 216 * C) * ((n : ℝ) ^ (9 / 4 : ℝ) * (n : ℝ) ^ (3 / 4 - δ)) +
          8 * (n : ℝ) ^ (9 / 4 : ℝ) := by
      clear * - h1; linarith
    rw [h2] at h1'
    clear * - h1' h94_le_R; linarith
  have hn2b3_le_R : (n : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ 8 * R := by
    have h1 : (n : ℝ) ^ 2 * (b : ℝ) ^ 3 ≤ (n : ℝ) ^ 2 * (8 * (n : ℝ) ^ (3 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hb3_le (by positivity)
    have h2 : (n : ℝ) ^ 2 * (n : ℝ) ^ (3 / 4 : ℝ) = (n : ℝ) ^ (11 / 4 : ℝ) := by
      rw [show (n : ℝ) ^ (2 : ℕ) = (n : ℝ) ^ (2 : ℝ) from (Real.rpow_natCast _ 2).symm,
        ← Real.rpow_add hnR_pos]
      norm_num
    rw [show (n : ℝ) ^ 2 * (8 * (n : ℝ) ^ (3 / 4 : ℝ)) =
        8 * ((n : ℝ) ^ 2 * (n : ℝ) ^ (3 / 4 : ℝ)) by ring, h2] at h1
    clear * - h1 h114_le_R; linarith
  have hreg_nonneg : (0 : ℝ) ≤ (regB : ℝ) := Nat.cast_nonneg _
  have hs3reg : (s : ℝ) ^ 3 * (regB : ℝ) ≤ 8 * R * (regB : ℝ) :=
    mul_le_mul_of_nonneg_right hs3_le_R hreg_nonneg
  calc 12 * (n : ℝ) + (s : ℝ) ^ 3 * (160 * (b : ℝ) ^ 2 + 4 * (regB : ℝ) +
        4 * (Tbound : ℝ) + 60) + (n : ℝ) ^ 2 * (40 * (b : ℝ) ^ 3 + 12) + 60
      = 12 * (n : ℝ) + 160 * ((s : ℝ) ^ 3 * (b : ℝ) ^ 2) +
          4 * ((s : ℝ) ^ 3 * (regB : ℝ)) + 4 * ((s : ℝ) ^ 3 * (Tbound : ℝ)) +
          60 * (s : ℝ) ^ 3 + 40 * ((n : ℝ) ^ 2 * (b : ℝ) ^ 3) +
          12 * (n : ℝ) ^ 2 + 60 := by ring
    _ ≤ 12 * R + 160 * (32 * R) + 4 * (8 * R * (regB : ℝ)) +
          4 * (8 * (216 * C + 1) * R) + 60 * (8 * R) + 40 * (8 * R) + 12 * R +
          60 * R := by
        clear * - hn_le_R hn2_le_R hR_ge1 hs3_le_R hs3b2_le_R hs3T_le_R hn2b3_le_R hs3reg
        linarith
    _ = (12 + 8 * (160 * 4 + 4 * (regB : ℝ) + 4 * (216 * C + 1) + 60) +
          (40 * 8 + 12) + 60) * R := by ring

private theorem combBMM_implies_triangle (𝒞 : Set WordRAM)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞)
    (hBMM : ComBMMHypothesis 𝒞) : TriangleHypothesis 𝒞 := by
  intro ε hε
  rintro ⟨T, hT_mem, hT_dec, C, hC_pos, hT_time⟩
  let ε' : ℝ := min 1 ε
  have hε'_pos : 0 < ε' := lt_min zero_lt_one hε
  have hε'_le1 : ε' ≤ 1 := min_le_left _ _
  have hε'_le : ε' ≤ ε := min_le_right _ _
  let δ : ℝ := ε' / 4
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hδ_le : δ ≤ 1 / 4 := by dsimp only [δ]; linarith
  apply hBMM δ hδ_pos
  refine ⟨bmmOfTriangle T, hClosedBMM T hT_mem, (bmmOfTriangle_spec T hT_dec).1, ?_⟩
  let Ctot : ℝ := 12 + 8 * (160 * 4 + 4 * (T.prog.regBound : ℝ) +
    4 * (216 * C + 1) + 60) + (40 * 8 + 12) + 60
  have hCtot_pos : 0 < Ctot := by positivity
  refine ⟨Ctot, hCtot_pos, fun I ↦ ?_⟩
  set n := I.n
  by_cases hn0 : n = 0
  · let Tbound0 : ℕ := ⌈C * max 1 ((0 : ℝ) ^ (3 - ε))⌉₊
    have hspec := (bmmOfTriangle_spec T hT_dec).2 I Tbound0 (fun G hGn ↦ by
      have hIn0 : I.n = 0 := hn0
      simp only [hIn0, ↓reduceIte, Nat.mul_zero] at hGn
      have hGt := hT_time G
      dsimp only at hGt
      rw [hGn, Nat.cast_zero] at hGt
      exact_mod_cast hGt.trans (Nat.le_ceil _))
    simp only [n, hn0, ↓reduceIte] at hspec
    have htime : ((bmmOfTriangle T).time (encodeBMM I) : ℝ) ≤ 60 := by
      have hnat : (bmmOfTriangle T).time (encodeBMM I) ≤ 60 := by simpa using hspec
      exact_mod_cast hnat
    have hmax_ge : (1 : ℝ) ≤ max 1 ((I.n : ℝ) ^ (3 - δ)) := le_max_left _ _
    have h60 : (60 : ℝ) ≤ Ctot := by
      dsimp only [Ctot]
      have : (0 : ℝ) ≤ (T.prog.regBound : ℝ) := Nat.cast_nonneg _
      linarith
    nlinarith
  · have hn_ge1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
    have hEx : ∃ b, n ≤ b ^ 4 := ⟨n, by
      have h2 : n ≤ n * n := Nat.le_mul_self n
      have h3 : n * n ≤ n ^ 4 := by
        have : n ^ 4 = (n * n) * (n * n) := by ring
        rw [this]; exact Nat.le_mul_self _
      omega⟩
    set b := Nat.find hEx
    have hb_bnds := nat_fourth_root_bounds hn_ge1 hEx
    rcases hb_bnds with ⟨hb_pos, _, hb_hi, hs_hi⟩
    have hb_ne0 : b ≠ 0 := by omega
    set s := (n + b - 1) / b
    let Tbound : ℕ := ⌈C * max 1 (((3 * b : ℕ) : ℝ) ^ (3 - ε'))⌉₊
    have hspec := (bmmOfTriangle_spec T hT_dec).2 I Tbound (fun G hGn ↦ by
      have hGn' : G.n = 3 * b := by simpa [n, hn0, b] using hGn
      have hGt := hT_time G
      dsimp only at hGt
      rw [hGn'] at hGt
      have h3b_ge1 : (1 : ℝ) ≤ ((3 * b : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 3 * b)
      have hpow_le : ((3 * b : ℕ) : ℝ) ^ (3 - ε) ≤ ((3 * b : ℕ) : ℝ) ^ (3 - ε') :=
        rpow_le_rpow_of_ge_one h3b_ge1 (by linarith)
      have hmax_le : max 1 (((3 * b : ℕ) : ℝ) ^ (3 - ε)) ≤
          max 1 (((3 * b : ℕ) : ℝ) ^ (3 - ε')) := max_le_max_left 1 hpow_le
      have hle : (T.time (encodeTriangle G) : ℝ) ≤
          C * max 1 (((3 * b : ℕ) : ℝ) ^ (3 - ε')) :=
        hGt.trans (mul_le_mul_of_nonneg_left hmax_le hC_pos.le)
      exact_mod_cast hle.trans (Nat.le_ceil _))
    have hnat : (bmmOfTriangle T).time (encodeBMM I) ≤
        12 * n + s ^ 3 * (160 * b ^ 2 + 4 * T.prog.regBound + 4 * Tbound + 60) +
        n ^ 2 * (40 * b ^ 3 + 12) + 60 := by
      simpa [n, hn0, b, hb_ne0, s] using hspec
    have hreal : ((bmmOfTriangle T).time (encodeBMM I) : ℝ) ≤
        12 * (n : ℝ) + (s : ℝ) ^ 3 * (160 * (b : ℝ) ^ 2 + 4 * (T.prog.regBound : ℝ) +
          4 * (Tbound : ℝ) + 60) + (n : ℝ) ^ 2 * (40 * (b : ℝ) ^ 3 + 12) + 60 := by
      exact_mod_cast hnat
    have hnR_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge1
    have hR_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ (3 - δ) :=
      Real.one_le_rpow hnR_ge1 (by clear * - hδ_le; linarith)
    have hmax_eq : max 1 ((I.n : ℝ) ^ (3 - δ)) = (n : ℝ) ^ (3 - δ) := max_eq_right hR_ge1
    have hceil : (Tbound : ℝ) ≤ C * max 1 (((3 * b : ℕ) : ℝ) ^ (3 - ε')) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hmain := combBMM_implies_triangle_real n b s T.prog.regBound Tbound C δ ε'
      hn_ge1 hb_pos hb_hi hs_hi hC_pos hε'_pos hε'_le1 rfl hceil
    rw [hmax_eq]
    exact hreal.trans hmain

private theorem triangle_implies_combBMM (𝒞 : Set WordRAM)
    (hClosedTri : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hTri : TriangleHypothesis 𝒞) : ComBMMHypothesis 𝒞 := by
  intro ε hε
  rintro ⟨M, hM_mem, hM_comp, C, hC_pos, hM_time⟩
  let δ : ℝ := min (1 / 2) ε
  have hδ_pos : 0 < δ := lt_min (by norm_num) hε
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_ε : δ ≤ ε := min_le_right _ _
  apply hTri δ hδ_pos
  have hspec := triangleOfBMM_spec M hM_comp
  refine ⟨triangleOfBMM M, hClosedTri M hM_mem, hspec.1,
    3 * C + 46, by linarith, fun G ↦ ?_⟩
  have ht : ((triangleOfBMM M).time (encodeTriangle G) : ℝ) ≤
      3 * (M.time (encodeBMM ⟨G.n, G.adj, G.adj⟩) : ℝ) + 16 * (G.n : ℝ) * (G.n : ℝ) + 30 := by
    exact_mod_cast hspec.2 G
  have hMt : (M.time (encodeBMM ⟨G.n, G.adj, G.adj⟩) : ℝ) ≤
      C * max 1 ((G.n : ℝ) ^ (3 - ε)) := hM_time ⟨G.n, G.adj, G.adj⟩
  by_cases hGn0 : G.n = 0
  · have hmax_ge : (1 : ℝ) ≤ max 1 ((G.n : ℝ) ^ (3 - δ)) := le_max_left _ _
    have hpow0 : (0 : ℝ) ^ (3 - ε) ≤ 1 := by
      by_cases h3 : (3 - ε : ℝ) = 0
      · simp [h3]
      · rw [Real.zero_rpow h3]; norm_num
    have hmax0 : max 1 ((G.n : ℝ) ^ (3 - ε)) ≤ 1 := by
      rw [hGn0, Nat.cast_zero]
      exact max_le le_rfl hpow0
    have h1 : (M.time (encodeBMM ⟨G.n, G.adj, G.adj⟩) : ℝ) ≤ C := by
      calc (M.time (encodeBMM ⟨G.n, G.adj, G.adj⟩) : ℝ)
          ≤ C * max 1 ((G.n : ℝ) ^ (3 - ε)) := hMt
        _ ≤ C * 1 := mul_le_mul_of_nonneg_left hmax0 hC_pos.le
        _ = C := mul_one C
    have hsq0 : 16 * (G.n : ℝ) * (G.n : ℝ) = 0 := by rw [hGn0]; norm_num
    nlinarith
  · have hGn_ge1 : (1 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hGn0
    have h3d_ge2 : (2 : ℝ) ≤ 3 - δ := by linarith
    have hpow_ge1 : (1 : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) :=
      Real.one_le_rpow hGn_ge1 (by linarith)
    have hmax_eq : max 1 ((G.n : ℝ) ^ (3 - δ)) = (G.n : ℝ) ^ (3 - δ) :=
      max_eq_right hpow_ge1
    have hsq : (G.n : ℝ) * (G.n : ℝ) ≤ (G.n : ℝ) ^ (3 - δ) := by
      calc (G.n : ℝ) * (G.n : ℝ) = (G.n : ℝ) ^ (2 : ℝ) := by
            rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; ring
        _ ≤ (G.n : ℝ) ^ (3 - δ) := rpow_le_rpow_of_ge_one hGn_ge1 h3d_ge2
    have hme : max 1 ((G.n : ℝ) ^ (3 - ε)) ≤ (G.n : ℝ) ^ (3 - δ) :=
      max_le hpow_ge1 (rpow_le_rpow_of_ge_one hGn_ge1 (by linarith))
    rw [hmax_eq]
    nlinarith

/-- **Williams–Williams (2010) Subcubic Equivalence**: For any algorithm class `𝒞 : Set WordRAM`
closed under `triangleOfBMM` and `bmmOfTriangle`, the Combinatorial BMM Hypothesis holds for `𝒞`
if and only if the Triangle Hypothesis holds for `𝒞`. -/
theorem combBMM_iff_triangle (𝒞 : Set WordRAM)
    (hClosedTri : ∀ M ∈ 𝒞, triangleOfBMM M ∈ 𝒞)
    (hClosedBMM : ∀ T ∈ 𝒞, bmmOfTriangle T ∈ 𝒞) :
    ComBMMHypothesis 𝒞 ↔ TriangleHypothesis 𝒞 :=
  ⟨combBMM_implies_triangle 𝒞 hClosedBMM, triangle_implies_combBMM 𝒞 hClosedTri⟩

end

end Papers.arxiv_2101_01945
