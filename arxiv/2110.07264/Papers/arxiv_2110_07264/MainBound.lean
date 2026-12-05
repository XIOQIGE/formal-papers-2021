module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Pollicott, Benedict Sewell, "An upper
   bound on the dimension of the Rauzy gasket", arXiv:2110.07264,
   https://arxiv.org/abs/2110.07264. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_07264.Basic
public import Papers.arxiv_2110_07264.TriangleEstimates
public import Papers.arxiv_2110_07264.CylinderEstimates
public import Papers.arxiv_2110_07264.CoverAndWords
public import Papers.arxiv_2110_07264.TailCert
public import Papers.arxiv_2110_07264.CertDefs
public import Papers.arxiv_2110_07264.NumericalCert

import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Certificate grid soundness and `Fin 9840 ≃ VSet 9` state bijection

This module establishes two bridges needed for the numerical verification of Theorem 1.1 at
$m = 9$ and $\delta = 1483 / 2000 = 0.7415$:

1. **Grid & chord soundness** (`maxInvRpow_le_wordWeightNat`): the integer upper-bound routine
   `wordWeightNat` in `CertDefs` bounds $\max_{x \in \Delta_{\underline{w}}} (2 - x_j)^{-p} \cdot
   2^{28}$ from above via interval arithmetic on the 10-step Rauzy simplex vertices and
   piecewise-linear chord interpolation of $t \mapsto t^{1165/473}$ on $[0, 1]$ with step $2^{-8}$.
2. **State enumeration bijection** (`equivVSet9 : Fin 9840 ≃ VSet 9` and `stepWord_decodeVSet9`):
   `decodeWord9` enumerates the 9,840 canonical representatives of $\mathcal{V}_9$, sending `3280`
   to $\ostar$, and `stepState9` agrees with `stepWord 9`.

## Source correspondence

* Section 2 (`Rauzypaper-rev-6-rerev.tex`, lines 195–235): $\mathcal{V} = \bigcup_{k=1}^{m-1}
  \mathcal{V}_k$ and adjacency $\underline{v} \mapsto_j \underline{v}'$.
* Section 7 (`Rauzypaper-rev-6-rerev.tex`, lines 1280–1394): finite-state certificate at $m = 9$
  and $\delta = 0.7415$.
-/

public section

namespace Papers.arxiv_2110_07264

open Set Finset Filter Topology

/-! ## Part 1: Soundness of `triStepNat` and `wordCoordMaxNat` -/

private lemma triStepNat_le_M {X : Fin 3 → ℕ} (hX : ∀ l : Fin 3, X l ≤ 1073741824)
    (i l : Fin 3) : triStepNat X i l ≤ 1073741824 := by
  rw [triStepNat_def]
  dsimp only
  have hXi : X i ≤ 1073741824 := hX i
  have hXl : X l ≤ 1073741824 := hX l
  have hden : 1073741824 ≤ 2 * 1073741824 - X i := by omega
  have hnum : (if l = i then 1073741824 * 1073741824 else 1073741824 * X l) ≤
      1073741824 * 1073741824 := by
    split_ifs
    · exact le_rfl
    · exact Nat.mul_le_mul_left _ hXl
  have hmul_le : 1073741824 * 1073741824 ≤ (2 * 1073741824 - X i) * 1073741824 :=
    Nat.mul_le_mul_right _ hden
  rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
  omega

private lemma rauzyMap_coord_mul_le_triStepNat {x : Vec3} (hx : x ∈ stdSimplex3)
    {X : Fin 3 → ℕ} (hX_le : ∀ l : Fin 3, X l ≤ 1073741824)
    (hX_bound : ∀ l : Fin 3, x l * (1073741824 : ℝ) ≤ (X l : ℝ))
    (i l : Fin 3) :
    rauzyMap i x l * (1073741824 : ℝ) ≤ (triStepNat X i l : ℝ) := by
  have hM_pos : (0 : ℝ) < 1073741824 := by norm_num
  have hden_x : 0 < 2 - x i := two_sub_coord_pos hx i
  have hXi : X i ≤ 1073741824 := hX_le i
  have hden_nat : 0 < 2 * 1073741824 - X i := by omega
  have hden_real : ((2 * 1073741824 - X i : ℕ) : ℝ) ≤ (2 - x i) * 1073741824 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have := hX_bound i
    linarith
  have hdiv_nat : ∀ a b : ℕ, 0 < b → (a : ℝ) / (b : ℝ) ≤ (((a + b - 1) / b : ℕ) : ℝ) := by
    intro a b hb
    have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
    rw [div_le_iff₀ hb_pos]
    have hnat : a ≤ ((a + b - 1) / b) * b := by
      have hmod := Nat.div_add_mod (a + b - 1) b
      have hlt := Nat.mod_lt (a + b - 1) hb
      have hcomm : b * ((a + b - 1) / b) = ((a + b - 1) / b) * b := Nat.mul_comm _ _
      omega
    exact_mod_cast hnat
  rw [triStepNat_def]
  dsimp only
  by_cases hli : l = i
  · subst hli
    simp only [rauzyMap_apply_self, ↓reduceIte]
    have hsq : ((1073741824 * 1073741824 : ℕ) : ℝ) = (1073741824 : ℝ) * (1073741824 : ℝ) := by
      norm_num
    have h1 : (2 - x l)⁻¹ * (1073741824 : ℝ) =
        ((1073741824 * 1073741824 : ℕ) : ℝ) / ((2 - x l) * 1073741824) := by
      rw [hsq]
      field_simp [hden_x.ne', hM_pos.ne']
    rw [h1]
    refine (div_le_div_of_nonneg_left (by positivity)
      (Nat.cast_pos.2 hden_nat) hden_real).trans ?_
    exact hdiv_nat _ _ hden_nat
  · simp only [rauzyMap_apply_of_ne hli, hli, ↓reduceIte]
    have h1 : x l * (2 - x i)⁻¹ * (1073741824 : ℝ) =
        ((1073741824 : ℝ) * (x l * 1073741824)) / ((2 - x i) * 1073741824) := by
      field_simp [hden_x.ne', hM_pos.ne']
    have hnum_le : (1073741824 : ℝ) * (x l * 1073741824) ≤ ((1073741824 * X l : ℕ) : ℝ) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (hX_bound l) hM_pos.le
    rw [h1]
    refine (div_le_div₀ (by positivity) hnum_le
      (Nat.cast_pos.2 hden_nat) hden_real).trans ?_
    exact hdiv_nat _ _ hden_nat

private lemma wordSimplex_coord_le_wordCoordMaxNat (w : Fin 10 → Fin 3) (j : Fin 3)
    {x : Vec3} (hx : x ∈ wordSimplex w) :
    x j ≤ (wordCoordMaxNat w j : ℝ) / (1073741824 : ℝ) := by
  have hM_pos : (0 : ℝ) < 1073741824 := by norm_num
  rw [div_eq_mul_inv]
  refine (le_mul_inv_iff₀ hM_pos).2 ?_
  have hver : ∀ r : Fin 3,
      wordMap w (simplexVertex r) j * (1073741824 : ℝ) ≤ (wordCoordMaxNat w j : ℝ) := by
    intro r
    let X0 : Fin 3 → ℕ := fun l ↦ if l = r then 1073741824 else 0
    let X1 := triStepNat X0 (w 9)
    let X2 := triStepNat X1 (w 8)
    let X3 := triStepNat X2 (w 7)
    let X4 := triStepNat X3 (w 6)
    let X5 := triStepNat X4 (w 5)
    let X6 := triStepNat X5 (w 4)
    let X7 := triStepNat X6 (w 3)
    let X8 := triStepNat X7 (w 2)
    let X9 := triStepNat X8 (w 1)
    let X10 := triStepNat X9 (w 0)
    have h0_le : ∀ l, X0 l ≤ 1073741824 := fun l ↦ by dsimp [X0]; split_ifs <;> omega
    have h1_le : ∀ l, X1 l ≤ 1073741824 := triStepNat_le_M h0_le (w 9)
    have h2_le : ∀ l, X2 l ≤ 1073741824 := triStepNat_le_M h1_le (w 8)
    have h3_le : ∀ l, X3 l ≤ 1073741824 := triStepNat_le_M h2_le (w 7)
    have h4_le : ∀ l, X4 l ≤ 1073741824 := triStepNat_le_M h3_le (w 6)
    have h5_le : ∀ l, X5 l ≤ 1073741824 := triStepNat_le_M h4_le (w 5)
    have h6_le : ∀ l, X6 l ≤ 1073741824 := triStepNat_le_M h5_le (w 4)
    have h7_le : ∀ l, X7 l ≤ 1073741824 := triStepNat_le_M h6_le (w 3)
    have h8_le : ∀ l, X8 l ≤ 1073741824 := triStepNat_le_M h7_le (w 2)
    have h9_le : ∀ l, X9 l ≤ 1073741824 := triStepNat_le_M h8_le (w 1)
    let y0 : Vec3 := simplexVertex r
    let y1 : Vec3 := rauzyMap (w 9) y0
    let y2 : Vec3 := rauzyMap (w 8) y1
    let y3 : Vec3 := rauzyMap (w 7) y2
    let y4 : Vec3 := rauzyMap (w 6) y3
    let y5 : Vec3 := rauzyMap (w 5) y4
    let y6 : Vec3 := rauzyMap (w 4) y5
    let y7 : Vec3 := rauzyMap (w 3) y6
    let y8 : Vec3 := rauzyMap (w 2) y7
    let y9 : Vec3 := rauzyMap (w 1) y8
    let y10 : Vec3 := rauzyMap (w 0) y9
    have hy0 : y0 ∈ stdSimplex3 := simplexVertex_mem_stdSimplex3 r
    have hy1 : y1 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 9) hy0
    have hy2 : y2 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 8) hy1
    have hy3 : y3 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 7) hy2
    have hy4 : y4 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 6) hy3
    have hy5 : y5 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 5) hy4
    have hy6 : y6 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 4) hy5
    have hy7 : y7 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 3) hy6
    have hy8 : y8 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 2) hy7
    have hy9 : y9 ∈ stdSimplex3 := rauzyMap_mem_stdSimplex3 (w 1) hy8
    have hb0 : ∀ l, y0 l * 1073741824 ≤ (X0 l : ℝ) := fun l ↦ by
      dsimp [y0, X0]
      by_cases hlr : l = r
      · subst hlr; simp
      · simp [hlr]
    have hb1 := rauzyMap_coord_mul_le_triStepNat hy0 h0_le hb0 (w 9)
    have hb2 := rauzyMap_coord_mul_le_triStepNat hy1 h1_le hb1 (w 8)
    have hb3 := rauzyMap_coord_mul_le_triStepNat hy2 h2_le hb2 (w 7)
    have hb4 := rauzyMap_coord_mul_le_triStepNat hy3 h3_le hb3 (w 6)
    have hb5 := rauzyMap_coord_mul_le_triStepNat hy4 h4_le hb4 (w 5)
    have hb6 := rauzyMap_coord_mul_le_triStepNat hy5 h5_le hb5 (w 4)
    have hb7 := rauzyMap_coord_mul_le_triStepNat hy6 h6_le hb6 (w 3)
    have hb8 := rauzyMap_coord_mul_le_triStepNat hy7 h7_le hb7 (w 2)
    have hb9 := rauzyMap_coord_mul_le_triStepNat hy8 h8_le hb8 (w 1)
    have hb10 := rauzyMap_coord_mul_le_triStepNat hy9 h9_le hb9 (w 0)
    have hw_eq : wordMap w (simplexVertex r) = y10 := rfl
    rw [hw_eq]
    refine (hb10 j).trans ?_
    exact_mod_cast (show X10 j ≤ wordCoordMaxNat w j by
      dsimp only [wordCoordMaxNat]
      fin_cases r
      · exact le_max_left _ _
      · exact (le_max_left _ _).trans (le_max_right _ _)
      · exact (le_max_right _ _).trans (le_max_right _ _))
  rw [wordSimplex_eq_convexHull, mem_convexHull_iff_exists_fintype] at hx
  obtain ⟨ι, _, t, q, ht0, ht1, hq, rfl⟩ := hx
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  calc ∑ k, t k * q k j * (1073741824 : ℝ)
      ≤ ∑ k, t k * (wordCoordMaxNat w j : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        obtain ⟨r, hr⟩ := hq k
        rw [← hr, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hver r) (ht0 k)
    _ = (∑ k, t k) * (wordCoordMaxNat w j : ℝ) := (Finset.sum_mul _ _ _).symm
    _ = (wordCoordMaxNat w j : ℝ) := by rw [ht1, one_mul]

/-! ## Part 2: Rational exponent and piecewise-linear convexity bounds -/

lemma natPow_eq_pow (a b : ℕ) (hb : b < 2 ^ 20) : natPow a b = a ^ b := by
  have haux : ∀ (fuel n : ℕ), n < 2 ^ fuel → natPowAux fuel a n = a ^ n := by
    intro fuel
    induction fuel with
    | zero =>
      intro n hn
      have hn0 : n = 0 := by omega
      subst hn0; rfl
    | succ fuel ih =>
      intro n hn
      rw [natPowAux_def.2]
      dsimp only
      by_cases hn0 : n = 0
      · subst hn0; simp
      · have hne : (n == 0) = false := beq_eq_false_iff_ne.2 hn0
        rw [hne]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hhalf : n / 2 < 2 ^ fuel := by
          rw [pow_succ'] at hn; omega
        rw [ih (n / 2) hhalf]
        by_cases hev : n % 2 = 0
        · have hev_b : (n % 2 == 0) = true := beq_iff_eq.2 hev
          rw [hev_b]
          simp only [↓reduceIte, ← pow_add]
          congr 1; omega
        · have hev_b : (n % 2 == 0) = false := beq_eq_false_iff_ne.2 hev
          rw [hev_b]
          simp only [Bool.false_eq_true, ↓reduceIte]
          calc a * a ^ (n / 2) * a ^ (n / 2) = a ^ (1 + n / 2 + n / 2) := by
                rw [pow_add, pow_add, pow_one]
            _ = a ^ n := by congr 1; omega
  exact haux 20 b hb

lemma allRangeAux_iff : ∀ (fuel lo len : ℕ) (p : ℕ → Bool),
    len ≤ 2 ^ fuel →
    (allRangeAux fuel lo len p = true ↔ ∀ i : ℕ, lo ≤ i → i < lo + len → p i = true)
  | 0, lo, len, p, hlen => by
    rw [allRangeAux_def.1]
    by_cases h0 : len = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, add_zero, true_iff]
      intro i hlo hhi; omega
    · have h1 : len = 1 := by simp at hlen; omega
      subst h1
      simp only [beq_iff_eq, one_ne_zero, ↓reduceIte]
      refine ⟨fun hp i hlo hhi ↦ ?_, fun h ↦ h lo le_rfl (by omega)⟩
      have : i = lo := by omega
      subst this; exact hp
  | fuel + 1, lo, len, p, hlen => by
    rw [allRangeAux_def.2]
    dsimp only
    by_cases h0 : len = 0
    · subst h0
      simp only [beq_self_eq_true, ↓reduceIte, add_zero, true_iff]
      intro i hlo hhi; omega
    · have h0b : (len == 0) = false := beq_eq_false_iff_ne.2 h0
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1
        simp only [beq_self_eq_true, ↓reduceIte]
        refine ⟨fun hp i hlo hhi ↦ ?_, fun h ↦ h lo le_rfl (by omega)⟩
        have : i = lo := by omega
        subst this; exact hp
      · have h1b : (len == 1) = false := beq_eq_false_iff_ne.2 h1
        rw [h1b]
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true]
        have hmid1 : len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        have hmid2 : len - len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        rw [allRangeAux_iff fuel lo (len / 2) p hmid1,
          allRangeAux_iff fuel (lo + len / 2) (len - len / 2) p hmid2]
        refine ⟨fun ⟨hL, hR⟩ i hlo hhi ↦ ?_, fun h ↦
          ⟨fun i hlo hhi ↦ h i hlo (by omega), fun i hlo hhi ↦ h i (by omega) (by omega)⟩⟩
        by_cases hlt : i < lo + len / 2
        · exact hL i hlo hlt
        · exact hR i (by omega) (by omega)

lemma allRange_iff {n : ℕ} (hn : n ≤ 2 ^ 16) (p : ℕ → Bool) :
    allRange n p = true ↔ ∀ i : ℕ, i < n → p i = true := by
  rw [allRange_def, allRangeAux_iff 16 0 n p hn]
  simp

private lemma sumRangeAux_eq : ∀ (fuel lo len : ℕ) (f : ℕ → ℕ),
    len ≤ 2 ^ fuel →
    sumRangeAux fuel lo len f = ∑ i ∈ Finset.Ico lo (lo + len), f i
  | 0, lo, len, f, hlen => by
    rw [sumRangeAux_def.1]
    by_cases h0 : len = 0
    · subst h0; simp
    · have h1 : len = 1 := by simp at hlen; omega
      subst h1
      simp [Nat.Ico_succ_singleton]
  | fuel + 1, lo, len, f, hlen => by
    rw [sumRangeAux_def.2]
    dsimp only
    by_cases h0 : len = 0
    · subst h0; simp
    · have h0b : (len == 0) = false := beq_eq_false_iff_ne.2 h0
      rw [h0b]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h1 : len = 1
      · subst h1
        simp [Nat.Ico_succ_singleton]
      · have h1b : (len == 1) = false := beq_eq_false_iff_ne.2 h1
        rw [h1b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmid1 : len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        have hmid2 : len - len / 2 ≤ 2 ^ fuel := by rw [pow_succ'] at hlen; omega
        have hsum_eq : lo + len / 2 + (len - len / 2) = lo + len := by omega
        have hcon := Finset.sum_Ico_consecutive f (show lo ≤ lo + len / 2 by omega)
          (show lo + len / 2 ≤ lo + len by omega)
        rw [sumRangeAux_eq fuel lo (len / 2) f hmid1,
          sumRangeAux_eq fuel (lo + len / 2) (len - len / 2) f hmid2,
          hsum_eq, ← hcon]

lemma sumRange_eq {n : ℕ} (hn : n ≤ 2 ^ 16) (f : ℕ → ℕ) :
    sumRange n f = ∑ i ∈ Finset.range n, f i := by
  rw [sumRange_def, sumRangeAux_eq 16 0 n f hn, zero_add, Finset.range_eq_Ico]

lemma rpow_rat_le_of_nat_pow {a b u S p q : ℕ}
    (hb : 0 < b) (hS : 0 < S) (hq : 0 < q)
    (hp16 : p ≤ 16384) (hq16 : q ≤ 16384)
    (hnat : natPow a p * natPow S q ≤ natPow u q * natPow b p) :
    ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) ≤ (u : ℝ) / (S : ℝ) := by
  rw [natPow_eq_pow a p (by omega), natPow_eq_pow S q (by omega),
    natPow_eq_pow u q (by omega), natPow_eq_pow b p (by omega)] at hnat
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 hS
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hreal : ((a : ℝ) / (b : ℝ)) ^ (p : ℝ) ≤ ((u : ℝ) / (S : ℝ)) ^ (q : ℝ) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) hb_pos.le,
      Real.div_rpow (Nat.cast_nonneg _) hS_pos.le,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      div_le_div_iff₀ (pow_pos hb_pos p) (pow_pos hS_pos q)]
    exact_mod_cast hnat
  calc ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ))
      = (((a : ℝ) / (b : ℝ)) ^ (p : ℝ)) ^ ((q : ℝ)⁻¹) := by
        rw [div_eq_mul_inv (p : ℝ) (q : ℝ), Real.rpow_mul (by positivity)]
    _ ≤ (((u : ℝ) / (S : ℝ)) ^ (q : ℝ)) ^ ((q : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hreal (inv_nonneg.2 hq_pos.le)
    _ = (u : ℝ) / (S : ℝ) := by
        rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]

lemma rpow_rat_ge_of_nat_pow {a b u S p q : ℕ}
    (hb : 0 < b) (hS : 0 < S) (hq : 0 < q)
    (hp16 : p ≤ 16384) (hq16 : q ≤ 16384)
    (hnat : natPow u q * natPow b p ≤ natPow a p * natPow S q) :
    (u : ℝ) / (S : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
  rw [natPow_eq_pow u q (by omega), natPow_eq_pow b p (by omega),
    natPow_eq_pow a p (by omega), natPow_eq_pow S q (by omega)] at hnat
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.2 hb
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.2 hS
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq
  have hreal : ((u : ℝ) / (S : ℝ)) ^ (q : ℝ) ≤ ((a : ℝ) / (b : ℝ)) ^ (p : ℝ) := by
    rw [Real.div_rpow (Nat.cast_nonneg _) hb_pos.le,
      Real.div_rpow (Nat.cast_nonneg _) hS_pos.le,
      Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast, Real.rpow_natCast,
      div_le_div_iff₀ (pow_pos hS_pos q) (pow_pos hb_pos p)]
    exact_mod_cast hnat
  calc (u : ℝ) / (S : ℝ)
      = (((u : ℝ) / (S : ℝ)) ^ (q : ℝ)) ^ ((q : ℝ)⁻¹) := by
        rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hq_pos.ne', Real.rpow_one]
    _ ≤ (((a : ℝ) / (b : ℝ)) ^ (p : ℝ)) ^ ((q : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hreal (inv_nonneg.2 hq_pos.le)
    _ = ((a : ℝ) / (b : ℝ)) ^ ((p : ℝ) / (q : ℝ)) := by
        rw [div_eq_mul_inv (p : ℝ) (q : ℝ), Real.rpow_mul (by positivity)]

private lemma grid_point_bounds {k : ℕ} (hk : k < 257) :
    (yLoFn k : ℝ) / (268435456 : ℝ) ≤ ((k : ℝ) / 256) ^ ((1165 : ℝ) / 473) ∧
      ((k : ℝ) / 256) ^ ((1165 : ℝ) / 473) ≤ (yHiFn k : ℝ) / (268435456 : ℝ) := by
  have hall := (allRange_iff (by norm_num) _).1 gridBounds_decide k hk
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
  refine ⟨?_, ?_⟩
  · exact rpow_rat_ge_of_nat_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hall.1.2
  · exact rpow_rat_le_of_nat_pow (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hall.2

private lemma rpow_1165_div_473_le_chord {b : ℕ} (hb : b < 256) {t : ℝ}
    (ht_lo : (b : ℝ) / 256 ≤ t) (ht_hi : t ≤ ((b + 1 : ℕ) : ℝ) / 256) :
    t ^ ((1165 : ℝ) / 473) ≤
      ((yHiFn b : ℝ) + ((yHiFn (b + 1) - yLoFn b : ℕ) : ℝ) * (256 * t - (b : ℝ))) /
        (268435456 : ℝ) := by
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ ↦ x ^ ((1165 : ℝ) / 473)) :=
    convexOn_rpow (by norm_num)
  let x₀ : ℝ := (b : ℝ) / 256
  let x₁ : ℝ := ((b + 1 : ℕ) : ℝ) / 256
  have hx₀ : x₀ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by dsimp [x₀]; positivity)
  have hx₁ : x₁ ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.2 (by dsimp [x₁]; positivity)
  let θ : ℝ := 256 * t - (b : ℝ)
  have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ1 : θ ≤ 1 := by
    dsimp [θ]
    have : t * 256 ≤ (b : ℝ) + 1 := by
      have := (le_div_iff₀ (by norm_num : (0 : ℝ) < 256)).1 ht_hi
      push_cast at this
      linarith
    linarith
  have ht_comb : (1 - θ) * x₀ + θ * x₁ = t := by
    dsimp [θ, x₀, x₁]
    push_cast
    ring
  have hsec := hconv.2 hx₀ hx₁ (sub_nonneg.2 hθ1) hθ0 (sub_add_cancel 1 θ)
  simp only [smul_eq_mul, ht_comb] at hsec
  obtain ⟨_, hhi0⟩ := grid_point_bounds (show b < 257 by omega)
  obtain ⟨hlo1, hhi1⟩ := grid_point_bounds (show b + 1 < 257 by omega)
  have hlo_le_hi : yLoFn b ≤ yHiFn (b + 1) := by
    have hall := (allRange_iff (by norm_num) _).1 gridBounds_decide b (by omega)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
    have h1 : (yLoFn b : ℝ) / 268435456 ≤ (yHiFn (b + 1) : ℝ) / 268435456 :=
      (grid_point_bounds (show b < 257 by omega)).1.trans
        ((Real.rpow_le_rpow (by positivity)
          (by gcongr; omega) (by norm_num)).trans hhi1)
    have h2 : (yLoFn b : ℝ) ≤ (yHiFn (b + 1) : ℝ) :=
      (div_le_div_iff_of_pos_right (by norm_num)).1 h1
    exact_mod_cast h2
  have hW_pos : (0 : ℝ) < 268435456 := by norm_num
  calc t ^ ((1165 : ℝ) / 473)
      ≤ (1 - θ) * (x₀ ^ ((1165 : ℝ) / 473)) + θ * (x₁ ^ ((1165 : ℝ) / 473)) := hsec
    _ ≤ (1 - θ) * ((yHiFn b : ℝ) / 268435456) + θ * ((yHiFn (b + 1) : ℝ) / 268435456) := by
        refine add_le_add (mul_le_mul_of_nonneg_left hhi0 (sub_nonneg.2 hθ1))
          (mul_le_mul_of_nonneg_left hhi1 hθ0)
    _ ≤ (1 - θ) * ((yHiFn b : ℝ) / 268435456) +
          θ * (((yHiFn (b + 1) : ℝ) + ((yHiFn b : ℝ) - (yLoFn b : ℝ))) / 268435456) := by
        refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hθ0)
        refine div_le_div_of_nonneg_right ?_ hW_pos.le
        have h0 : (yLoFn b : ℝ) ≤ (yHiFn b : ℝ) := by
          exact_mod_cast (show yLoFn b ≤ yHiFn b by
            have hall := (allRange_iff (by norm_num) _).1 gridBounds_decide b (by omega)
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hall
            exact hall.1.1)
        linarith
    _ = ((yHiFn b : ℝ) + ((yHiFn (b + 1) - yLoFn b : ℕ) : ℝ) * θ) / 268435456 := by
        rw [Nat.cast_sub hlo_le_hi]
        ring

lemma exponent_ge_1165_div_473 :
    (1165 : ℝ) / 473 ≤ 3 * ((1483 : ℝ) / 2000) + lambdaConst * (1 - (1483 : ℝ) / 2000) := by
  have hlam : lambdaConst = 3 / 2 - (Real.sqrt 3)⁻¹ := by
    rw [lambdaConst_def]; ring
  rw [hlam]
  have hsq : (489082 : ℝ) ≤ 282377 * Real.sqrt 3 := by
    have h1 : (489082 : ℝ) ^ 2 ≤ (282377 * Real.sqrt 3) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    nlinarith [Real.sqrt_nonneg 3]
  have hinv : (Real.sqrt 3)⁻¹ ≤ (282377 : ℝ) / 489082 := by
    rw [inv_le_comm₀ (Real.sqrt_pos.2 (by norm_num)) (by positivity)]
    linarith
  linarith

lemma maxInvRpow_le_wordWeightNat (idx : ℕ) (j : Fin 3) :
    maxInvRpow (decodeWord9 idx) j
      (3 * ((1483 : ℝ) / 2000) + lambdaConst * (1 - (1483 : ℝ) / 2000)) ≤
      (wordWeightNat idx j : ℝ) / (268435456 : ℝ) := by
  obtain ⟨x, hx, heq⟩ := exists_eq_maxInvRpow (decodeWord9 idx) j
    (3 * ((1483 : ℝ) / 2000) + lambdaConst * (1 - (1483 : ℝ) / 2000))
  rw [heq]
  have hxm := wordSimplex_subset_stdSimplex3 (decodeWord9 idx) hx
  have h1 : 1 ≤ 2 - x j := one_le_two_sub_coord hxm j
  have hpos : 0 < (2 - x j)⁻¹ := inv_pos.2 (by linarith)
  have hle1 : (2 - x j)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  have hexp := Real.rpow_le_rpow_of_exponent_ge hpos hle1 exponent_ge_1165_div_473
  refine hexp.trans ?_
  dsimp only [wordWeightNat]
  set xmax := wordCoordMaxNat (decodeWord9 idx) j
  by_cases hM : 1073741824 ≤ xmax
  · simp only [hM, ↓reduceIte]
    have hdiv : ((268435456 : ℕ) : ℝ) / (268435456 : ℝ) = 1 := by norm_num
    rw [hdiv]
    exact Real.rpow_le_one hpos.le hle1 (by norm_num)
  · simp only [hM, ↓reduceIte]
    have hxj_le : x j ≤ (xmax : ℝ) / 1073741824 :=
      wordSimplex_coord_le_wordCoordMaxNat (decodeWord9 idx) j hx
    set denom : ℕ := 2 * 1073741824 - xmax
    have hden_pos : 0 < denom := by dsimp [denom]; omega
    have hden_ge : 1073741824 < denom := by dsimp [denom]; omega
    have hinv_le : (2 - x j)⁻¹ ≤ (1073741824 : ℝ) / (denom : ℝ) := by
      have hden_cmp : (denom : ℝ) ≤ (2 - x j) * 1073741824 := by
        dsimp [denom]
        rw [Nat.cast_sub (by omega)]
        push_cast
        linarith
      rw [le_div_iff₀ (Nat.cast_pos.2 hden_pos), inv_mul_le_iff₀ (by linarith)]
      linarith
    set t : ℝ := (1073741824 : ℝ) / (denom : ℝ)
    have ht_pos : 0 < t := by dsimp [t]; positivity
    have hrpow_mono : (2 - x j)⁻¹ ^ ((1165 : ℝ) / 473) ≤ t ^ ((1165 : ℝ) / 473) :=
      Real.rpow_le_rpow hpos.le hinv_le (by norm_num)
    set num : ℕ := 1073741824 * 256
    set b : ℕ := num / denom
    set rem : ℕ := num - b * denom
    have hb_lt : b < 256 := by
      dsimp [b, num]
      exact Nat.div_lt_of_lt_mul (by omega)
    have ht_lo : (b : ℝ) / 256 ≤ t := by
      dsimp [t]
      rw [div_le_div_iff₀ (by norm_num) (Nat.cast_pos.2 hden_pos)]
      have hnat : b * denom ≤ 1073741824 * 256 := Nat.div_mul_le_self num denom
      exact_mod_cast hnat
    have ht_hi : t ≤ ((b + 1 : ℕ) : ℝ) / 256 := by
      dsimp [t]
      rw [div_le_div_iff₀ (Nat.cast_pos.2 hden_pos) (by norm_num)]
      have hnat : 1073741824 * 256 ≤ (b + 1) * denom := by
        have hdm := Nat.div_add_mod num denom
        have hml := Nat.mod_lt num hden_pos
        dsimp [b, num] at *
        nlinarith
      exact_mod_cast hnat
    have hchord := rpow_1165_div_473_le_chord hb_lt ht_lo ht_hi
    refine hrpow_mono.trans (hchord.trans ?_)
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hθ_eq : 256 * t - (b : ℝ) = (rem : ℝ) / (denom : ℝ) := by
      dsimp [t, rem]
      rw [Nat.cast_sub (Nat.div_mul_le_self num denom)]
      push_cast
      field_simp [(Nat.cast_pos.2 hden_pos).ne']
      ring
    rw [hθ_eq]
    set slope : ℕ := yHiFn (b + 1) - yLoFn b
    have hceil : ((slope : ℝ) * ((rem : ℝ) / (denom : ℝ))) ≤
        (((slope * rem + denom - 1) / denom : ℕ) : ℝ) := by
      rw [← mul_div_assoc, div_le_iff₀ (Nat.cast_pos.2 hden_pos)]
      have hnat : slope * rem ≤ ((slope * rem + denom - 1) / denom) * denom := by
        have hdm := Nat.div_add_mod (slope * rem + denom - 1) denom
        have hml := Nat.mod_lt (slope * rem + denom - 1) hden_pos
        have hcomm : denom * ((slope * rem + denom - 1) / denom) =
            ((slope * rem + denom - 1) / denom) * denom := Nat.mul_comm _ _
        omega
      exact_mod_cast hnat
    push_cast
    linarith

/-! ## Part 3: Bijection `Fin 9840 ≃ VSet 9` and transition compatibility -/

lemma blockOffset9_values :
    blockOffset9 1 = 0 ∧ blockOffset9 2 = 6561 ∧ blockOffset9 3 = 8748 ∧
    blockOffset9 4 = 9477 ∧ blockOffset9 5 = 9720 ∧ blockOffset9 6 = 9801 ∧
    blockOffset9 7 = 9828 ∧ blockOffset9 8 = 9837 ∧ blockOffset9 9 = 9840 := by
  decide

private lemma decodeWord9_isVWord {idx : ℕ} (_hidx : idx < 9840) :
    IsVWord 9 (decodeWord9 idx) := by
  rw [decodeWord9_def]
  dsimp only
  split_ifs with h1 h2 h3 h4 h5 h6 h7
  · refine ⟨1, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 1 by omega]
    · simp
  · refine ⟨2, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 2 by omega]
    · simp
  · refine ⟨3, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 3 by omega]
    · simp
  · refine ⟨4, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 4 by omega]
    · simp
  · refine ⟨5, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 5 by omega]
    · simp
  · refine ⟨6, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 6 by omega]
    · simp
  · refine ⟨7, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 7 by omega]
    · simp
  · refine ⟨8, by omega, by omega, fun i hi ↦ ?_, ?_⟩
    · simp [show i.val < 8 by omega]
    · simp

/-- Canonical state in `VSet 9` decoded from index `idx : Fin 9840`. -/
noncomputable def decodeVSet9 (idx : Fin 9840) : VSet 9 :=
  ⟨decodeWord9 idx.val, decodeWord9_isVWord idx.isLt⟩

private lemma decodeWord9_of_bounds {idx k : ℕ} (hk1 : 1 ≤ k) (hk9 : k < 9)
    (hlo : blockOffset9 k ≤ idx) (hhi : idx < blockOffset9 (k + 1)) (i : Fin 10) :
    decodeWord9 idx i =
      if i.val < k then 0
      else if i.val = k then 1
      else
        let pos := i.val - (k + 1)
        let digit := ((idx - blockOffset9 k) / 3 ^ (9 - k - 1 - pos)) % 3
        ⟨digit, Nat.mod_lt _ (by decide)⟩ := by
  have hbo := blockOffset9_values
  have hi10 := i.isLt
  rw [decodeWord9_def]
  dsimp only
  interval_cases k <;> simp only [hbo] at hlo hhi ⊢ <;>
    split_ifs <;> try omega
  all_goals (
    apply Fin.ext
    dsimp only
    simp only [hbo]
    rw [natPow_eq_pow 3 _ (by omega)])

private lemma firstDiff9_of_isVWord {v : Fin 10 → Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k < 9)
    (hpref : ∀ i : Fin 10, i.val < k → v i = 0) (hk_val : v ⟨k, by omega⟩ = 1) :
    firstDiff9 v = k := by
  have hv0 : v 0 = 0 := hpref 0 hk1
  have hne : ∀ j : ℕ, (hj1 : 1 ≤ j) → (hjk : j < k) → v ⟨j, by omega⟩ = v 0 := by
    intro j _ hjk
    rw [hpref ⟨j, by omega⟩ hjk, hv0]
  have hyes : v ⟨k, by omega⟩ ≠ v 0 := by rw [hk_val, hv0]; decide
  rw [firstDiff9_def]
  interval_cases k <;> simp_all

lemma encodeDigits9Aux_lt (u : Fin 10 → Fin 3) (p : ℕ) :
    ∀ (rem idx acc : ℕ), acc < 3 ^ p → encodeDigits9Aux u rem idx acc < 3 ^ (p + rem)
  | 0, _, acc, hacc => by simpa [(encodeDigits9Aux_def u).1] using hacc
  | rem + 1, idx, acc, hacc => by
    rw [(encodeDigits9Aux_def u).2]
    dsimp only
    have hd : (if h : idx < 10 then (u ⟨idx, h⟩).val else 0) < 3 := by
      split_ifs with h
      · exact (u ⟨idx, h⟩).isLt
      · omega
    have hstep : acc * 3 + (if h : idx < 10 then (u ⟨idx, h⟩).val else 0) < 3 ^ (p + 1) := by
      rw [pow_succ]; omega
    have hrec := encodeDigits9Aux_lt u (p + 1) rem (idx + 1) _ hstep
    rwa [show p + 1 + rem = p + (rem + 1) by omega] at hrec

private lemma encodeDigits9Aux_digit (u : Fin 10 → Fin 3) :
    ∀ (rem idx acc pos : ℕ), pos < rem → (hlt : idx + pos < 10) →
      (encodeDigits9Aux u rem idx acc / 3 ^ (rem - 1 - pos)) % 3 =
        (u ⟨idx + pos, hlt⟩).val
  | 0, _, _, pos, hpos, _ => by omega
  | rem + 1, idx, acc, pos, hpos, hlt10 => by
    rw [(encodeDigits9Aux_def u).2]
    dsimp only
    have hidx10 : idx < 10 := by omega
    simp only [hidx10, ↓reduceDIte]
    by_cases hp0 : pos = 0
    · subst hp0
      have hsub : rem + 1 - 1 - 0 = rem := by omega
      rw [hsub]
      have hbound : encodeDigits9Aux u rem (idx + 1) (acc * 3 + (u ⟨idx, hidx10⟩).val) <
          (acc * 3 + (u ⟨idx, hidx10⟩).val + 1) * 3 ^ rem := by
        have h1 : ∀ (r i a : ℕ), encodeDigits9Aux u r i a < (a + 1) * 3 ^ r := by
          intro r
          induction r with
          | zero => intro i a; simp [(encodeDigits9Aux_def u).1]
          | succ r ihr =>
            intro i a
            rw [(encodeDigits9Aux_def u).2]
            dsimp only
            have hd : (if h : i < 10 then (u ⟨i, h⟩).val else 0) < 3 := by
              split_ifs with h
              · exact (u ⟨i, h⟩).isLt
              · omega
            calc encodeDigits9Aux u r (i + 1) (a * 3 + _)
                < (a * 3 + _ + 1) * 3 ^ r := ihr _ _
              _ ≤ (a * 3 + 3) * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
              _ = (a + 1) * 3 ^ (r + 1) := by rw [pow_succ']; ring
        exact h1 rem (idx + 1) _
      have hlow : (acc * 3 + (u ⟨idx, hidx10⟩).val) * 3 ^ rem ≤
          encodeDigits9Aux u rem (idx + 1) (acc * 3 + (u ⟨idx, hidx10⟩).val) := by
        have h2 : ∀ (r i a : ℕ), a * 3 ^ r ≤ encodeDigits9Aux u r i a := by
          intro r
          induction r with
          | zero => intro i a; simp [(encodeDigits9Aux_def u).1]
          | succ r ihr =>
            intro i a
            rw [(encodeDigits9Aux_def u).2]
            dsimp only
            calc a * 3 ^ (r + 1) = (a * 3) * 3 ^ r := by rw [pow_succ']; ring
              _ ≤ (a * 3 + _) * 3 ^ r := Nat.mul_le_mul_right _ (by omega)
              _ ≤ encodeDigits9Aux u r (i + 1) _ := ihr _ _
        exact h2 rem (idx + 1) _
      have hdiv_eq :
          encodeDigits9Aux u rem (idx + 1) (acc * 3 + (u ⟨idx, hidx10⟩).val) / 3 ^ rem =
            acc * 3 + (u ⟨idx, hidx10⟩).val := by
        apply Nat.div_eq_of_lt_le hlow
        linarith [pow_pos (by decide : 0 < 3) rem]
      rw [hdiv_eq]
      have hd_lt : (u ⟨idx, hidx10⟩).val < 3 := (u ⟨idx, hidx10⟩).isLt
      have hidx_eq : (⟨idx + 0, hlt10⟩ : Fin 10) = ⟨idx, hidx10⟩ := Fin.ext (by simp)
      rw [hidx_eq]
      omega
    · have hsub : rem + 1 - 1 - pos = rem - 1 - (pos - 1) := by omega
      rw [hsub, encodeDigits9Aux_digit u rem (idx + 1) _ (pos - 1) (by omega) (by omega)]
      congr 2; ext; dsimp; omega

lemma encodeNormWord9_lt {u : Fin 10 → Fin 3} {k : ℕ} (hk1 : 1 ≤ k) (hk9 : k < 9) :
    blockOffset9 k ≤ encodeNormWord9 u k ∧ encodeNormWord9 u k < blockOffset9 (k + 1) := by
  rw [encodeNormWord9_def]
  refine ⟨Nat.le_add_right _ _, ?_⟩
  have hlt : encodeDigits9Aux u (9 - k) (k + 1) 0 < 3 ^ (9 - k) := by
    simpa using encodeDigits9Aux_lt u 0 (9 - k) (k + 1) 0 (by simp)
  have hbo := blockOffset9_values
  interval_cases k <;> simp [blockOffset9_def, natPow_eq_pow] at hlt ⊢ <;> omega

private lemma decodeWord9_encodeNormWord9 (v : VSet 9) :
    decodeWord9 (encodeNormWord9 v.1 (firstDiff9 v.1)) = v.1 := by
  obtain ⟨k, hk1, hk9, hpref, hk_val⟩ := v.2
  have hfd : firstDiff9 v.1 = k := firstDiff9_of_isVWord hk1 hk9 hpref hk_val
  rw [hfd]
  obtain ⟨hlo, hhi⟩ := encodeNormWord9_lt (u := v.1) hk1 hk9
  ext i
  rw [decodeWord9_of_bounds hk1 hk9 hlo hhi i]
  split_ifs with hlt heq
  · exact congrArg Fin.val (hpref i hlt).symm
  · have hi_eq : i = ⟨k, by omega⟩ := Fin.ext heq
    rw [hi_eq, hk_val]
  · simp only [encodeNormWord9_def, Nat.add_sub_cancel_left]
    rw [encodeDigits9Aux_digit v.1 (9 - k) (k + 1) 0 (i.val - (k + 1)) (by omega)
      (by have := i.isLt; omega)]
    congr 1
    exact congrArg v.1 (Fin.ext (by dsimp; omega))

private lemma decodeVSet9_injective : Function.Injective decodeVSet9 := by
  intro a b hab
  have hw : decodeWord9 a.val = decodeWord9 b.val := congrArg Subtype.val hab
  have hka := decodeWord9_isVWord a.isLt
  obtain ⟨ka, hka1, hka9, hprefa, hvala⟩ := hka
  have hfda : firstDiff9 (decodeWord9 a.val) = ka :=
    firstDiff9_of_isVWord hka1 hka9 hprefa hvala
  have henc_of_val : ∀ (x : Fin 9840), decodeWord9 x.val = decodeWord9 a.val →
      encodeNormWord9 (decodeWord9 x.val) ka = x.val := by
    intro x hx
    have hbo := blockOffset9_values
    have hfx : firstDiff9 (decodeWord9 x.val) = ka := by rw [hx]; exact hfda
    obtain ⟨hlo, hhi⟩ : blockOffset9 ka ≤ x.val ∧ x.val < blockOffset9 (ka + 1) := by
      have hx_lt := x.isLt
      have hcheck : ∀ k : ℕ, 1 ≤ k → k < 9 →
          blockOffset9 k ≤ x.val → x.val < blockOffset9 (k + 1) → ka = k := by
        intro k hk1 hk9 hlo' hhi'
        have hprefk : ∀ i : Fin 10, i.val < k → decodeWord9 x.val i = 0 := by
          intro i hi
          rw [decodeWord9_of_bounds hk1 hk9 hlo' hhi' i]
          simp [hi]
        have hvalk : decodeWord9 x.val ⟨k, by omega⟩ = 1 := by
          rw [decodeWord9_of_bounds hk1 hk9 hlo' hhi' ⟨k, by omega⟩]
          simp
        have hfdk := firstDiff9_of_isVWord hk1 hk9 hprefk hvalk
        exact hfx.symm.trans hfdk
      by_cases h1 : x.val < 6561
      · have hk_eq : ka = 1 := hcheck 1 (by omega) (by omega)
          (by simp only [hbo]; omega) (by simp only [hbo]; omega)
        subst hk_eq; simp only [hbo]; omega
      · by_cases h2 : x.val < 8748
        · have hk_eq : ka = 2 := hcheck 2 (by omega) (by omega)
            (by simp only [hbo]; omega) (by simp only [hbo]; omega)
          subst hk_eq; simp only [hbo]; omega
        · by_cases h3 : x.val < 9477
          · have hk_eq : ka = 3 := hcheck 3 (by omega) (by omega)
              (by simp only [hbo]; omega) (by simp only [hbo]; omega)
            subst hk_eq; simp only [hbo]; omega
          · by_cases h4 : x.val < 9720
            · have hk_eq : ka = 4 := hcheck 4 (by omega) (by omega)
                (by simp only [hbo]; omega) (by simp only [hbo]; omega)
              subst hk_eq; simp only [hbo]; omega
            · by_cases h5 : x.val < 9801
              · have hk_eq : ka = 5 := hcheck 5 (by omega) (by omega)
                  (by simp only [hbo]; omega) (by simp only [hbo]; omega)
                subst hk_eq; simp only [hbo]; omega
              · by_cases h6 : x.val < 9828
                · have hk_eq : ka = 6 := hcheck 6 (by omega) (by omega)
                    (by simp only [hbo]; omega) (by simp only [hbo]; omega)
                  subst hk_eq; simp only [hbo]; omega
                · by_cases h7 : x.val < 9837
                  · have hk_eq : ka = 7 := hcheck 7 (by omega) (by omega)
                      (by simp only [hbo]; omega) (by simp only [hbo]; omega)
                    subst hk_eq; simp only [hbo]; omega
                  · have hk_eq : ka = 8 := hcheck 8 (by omega) (by omega)
                      (by simp only [hbo]; omega) (by simp only [hbo]; omega)
                    subst hk_eq; simp only [hbo]; omega
    have hcode_lt : x.val - blockOffset9 ka < 3 ^ (9 - ka) := by
      interval_cases ka <;> simp only [hbo] at hlo hhi ⊢ <;> omega
    have hrec : ∀ (rem idx code : ℕ), code < 3 ^ rem → (hsum : idx + rem = 10) →
        (∀ (pos : ℕ) (hpos : pos < rem),
          (decodeWord9 x.val ⟨idx + pos, by omega⟩).val =
            (code / 3 ^ (rem - 1 - pos)) % 3) →
        encodeDigits9Aux (decodeWord9 x.val) rem idx 0 = code := by
      intro rem
      induction rem with
      | zero =>
        intro idx code hcode _ _
        rw [pow_zero, Nat.lt_one_iff] at hcode
        subst hcode; rfl
      | succ rem ihr =>
        intro idx code hcode hsum hdig
        have hacc_eq : ∀ (r i c : ℕ), c < 3 ^ r → (hsum' : i + r = 10) →
            (∀ (pos : ℕ) (hpos : pos < r),
              (decodeWord9 x.val ⟨i + pos, by omega⟩).val =
                (c / 3 ^ (r - 1 - pos)) % 3) →
            ∀ acc : ℕ, encodeDigits9Aux (decodeWord9 x.val) r i acc = acc * 3 ^ r + c := by
          intro r
          induction r with
          | zero =>
            intro i c hc _ _ acc
            rw [pow_zero, Nat.lt_one_iff] at hc
            subst hc; simp [(encodeDigits9Aux_def (decodeWord9 x.val)).1]
          | succ r ih_r =>
            intro i c hc hsum' hdig' acc
            rw [(encodeDigits9Aux_def (decodeWord9 x.val)).2]
            dsimp only
            have hi10 : i < 10 := by omega
            simp only [hi10, ↓reduceDIte]
            have hd0 := hdig' 0 (by omega)
            have hi_eq : (⟨i + 0, by omega⟩ : Fin 10) = ⟨i, hi10⟩ := Fin.ext (by simp)
            rw [hi_eq] at hd0
            have hsub0 : r + 1 - 1 - 0 = r := by omega
            rw [hsub0] at hd0
            have hc_mod : c % 3 ^ r < 3 ^ r := Nat.mod_lt c (pow_pos (by decide) r)
            rw [ih_r (i + 1) (c % 3 ^ r) hc_mod (by omega) (fun pos hpos ↦ ?_)]
            · rw [hd0]
              have hdiv_mod := Nat.div_add_mod c (3 ^ r)
              have hc_div : c / 3 ^ r < 3 := by
                rw [Nat.div_lt_iff_lt_mul (pow_pos (by decide) r)]
                rw [pow_succ'] at hc; omega
              have hmod3 : (c / 3 ^ r) % 3 = c / 3 ^ r := Nat.mod_eq_of_lt hc_div
              rw [hmod3, pow_succ']
              linarith
            · have hp := hdig' (pos + 1) (by omega)
              have hidx_p : (⟨i + (pos + 1), by omega⟩ : Fin 10) = ⟨i + 1 + pos, by omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [hidx_p] at hp
              rw [hp]
              have hsub_p : r + 1 - 1 - (pos + 1) = r - 1 - pos := by omega
              rw [hsub_p]
              have hdiv_mod2 : c % 3 ^ r / 3 ^ (r - 1 - pos) % 3 = c / 3 ^ (r - 1 - pos) % 3 := by
                have h3 : 3 ^ r = 3 ^ (r - 1 - pos) * (3 * 3 ^ pos) := by
                  rw [← pow_succ', ← pow_add]; congr 1; omega
                have hdm := Nat.div_add_mod c (3 ^ r)
                have hpos_pow : 0 < 3 ^ (r - 1 - pos) := pow_pos (by decide) _
                have hq : c / 3 ^ (r - 1 - pos) =
                    c % 3 ^ r / 3 ^ (r - 1 - pos) + 3 * (3 ^ pos * (c / 3 ^ r)) := by
                  calc c / 3 ^ (r - 1 - pos)
                      = (3 ^ r * (c / 3 ^ r) + c % 3 ^ r) / 3 ^ (r - 1 - pos) := by rw [hdm]
                    _ = (c % 3 ^ r + 3 ^ (r - 1 - pos) * (3 * (3 ^ pos * (c / 3 ^ r)))) /
                          3 ^ (r - 1 - pos) := by congr 1; rw [h3]; ring
                    _ = c % 3 ^ r / 3 ^ (r - 1 - pos) + 3 * (3 ^ pos * (c / 3 ^ r)) :=
                          Nat.add_mul_div_left _ _ hpos_pow
                rw [hq, Nat.add_mul_mod_self_left]
              exact hdiv_mod2.symm
        simpa using hacc_eq (rem + 1) idx code hcode hsum hdig 0
    rw [encodeNormWord9_def]
    rw [hrec (9 - ka) (ka + 1) (x.val - blockOffset9 ka) hcode_lt (by omega) fun pos hpos ↦ ?_]
    · omega
    · rw [decodeWord9_of_bounds hka1 hka9 hlo hhi ⟨ka + 1 + pos, by omega⟩]
      have hnot_lt : ¬(ka + 1 + pos < ka) := by omega
      have hnot_eq : ka + 1 + pos ≠ ka := by omega
      simp only [hnot_lt, hnot_eq, ↓reduceIte]
      congr 2
      congr 1
      omega
  have henc_a := henc_of_val a rfl
  have henc_b := henc_of_val b hw.symm
  exact Fin.ext (henc_a.symm.trans (by rw [hw]; exact henc_b))

private lemma decodeVSet9_surjective : Function.Surjective decodeVSet9 := by
  intro v
  obtain ⟨k, hk1, hk9, hpref, hk_val⟩ := v.2
  have hfd : firstDiff9 v.1 = k := firstDiff9_of_isVWord hk1 hk9 hpref hk_val
  obtain ⟨_, hhi⟩ := encodeNormWord9_lt (u := v.1) hk1 hk9
  have hbo := blockOffset9_values
  have hlt9840 : encodeNormWord9 v.1 k < 9840 := by
    interval_cases k <;> simp only [hbo] at hhi <;> omega
  refine ⟨⟨encodeNormWord9 v.1 k, hlt9840⟩, Subtype.ext ?_⟩
  simpa [decodeVSet9, hfd] using decodeWord9_encodeNormWord9 v

/-- Bijection `Fin 9840 ≃ VSet 9` enumerating canonical representatives at `m = 9`. -/
noncomputable def equivVSet9 : Fin 9840 ≃ VSet 9 :=
  Equiv.ofBijective decodeVSet9 ⟨decodeVSet9_injective, decodeVSet9_surjective⟩

lemma equivVSet9_apply (idx : Fin 9840) : equivVSet9 idx = decodeVSet9 idx := by
  dsimp only [equivVSet9]
  rfl

lemma decodeVSet9_val (idx : Fin 9840) : (decodeVSet9 idx).1 = decodeWord9 idx.val := by
  dsimp only [decodeVSet9]

lemma decodeVSet9_3280 : decodeVSet9 ⟨3280, by decide⟩ = ostarV (by decide : 2 ≤ 9) := by
  ext i
  fin_cases i <;> decide

lemma firstDiff9_spec (u : Fin 10 → Fin 3) :
    firstDiff9 u ≤ 9 ∧
      (∀ i : Fin 10, i.val < firstDiff9 u → u i = u 0) ∧
      ((hlt : firstDiff9 u < 9) → u ⟨firstDiff9 u, by omega⟩ ≠ u 0) := by
  have hdef : firstDiff9 u =
      if u 1 ≠ u 0 then 1
      else if u 2 ≠ u 0 then 2
      else if u 3 ≠ u 0 then 3
      else if u 4 ≠ u 0 then 4
      else if u 5 ≠ u 0 then 5
      else if u 6 ≠ u 0 then 6
      else if u 7 ≠ u 0 then 7
      else if u 8 ≠ u 0 then 8
      else 9 := rfl
  simp only [hdef]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h1⟩
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h2⟩
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h3⟩
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h4⟩
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h5⟩
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h6⟩
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h7⟩
  · exact ⟨by omega, fun i hi ↦ by fin_cases i <;> simp_all, fun _ ↦ h8⟩
  · exact ⟨le_rfl, fun i hi ↦ by fin_cases i <;> simp_all,
      fun hlt ↦ False.elim (Nat.lt_irrefl 9 hlt)⟩

lemma stepWord_decodeVSet9 (idx : Fin 9840) (j : Fin 3) :
    stepWord 9 (decodeVSet9 idx) j =
      if h : stepState9 idx.val j < 9840 then
        Sum.inl (decodeVSet9 ⟨stepState9 idx.val j, h⟩)
      else
        Sum.inr () := by
  let u : Fin 10 → Fin 3 :=
    fun i ↦ if i.val = 0 then j else decodeWord9 idx.val ⟨i.val - 1, by omega⟩
  have hsp := stepWord_spec 9 (decodeVSet9 idx) j
  dsimp only [decodeVSet9] at hsp ⊢
  obtain ⟨hfd_le, hfd_pref, hfd_ne⟩ := firstDiff9_spec u
  by_cases hk : firstDiff9 u < 9
  · have hab : u 0 ≠ u ⟨firstDiff9 u, by omega⟩ := (hfd_ne hk).symm
    have hperm_inj : ∀ (a b : Fin 3), a ≠ b →
        Function.Injective
          (fun x : Fin 3 ↦ if x = a then (0 : Fin 3) else if x = b then 1 else 2) := by
      intro a b hab' x y hxy
      fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all
    let perm : Fin 3 → Fin 3 :=
      fun x ↦ if x = u 0 then 0 else if x = u ⟨firstDiff9 u, by omega⟩ then 1 else 2
    let uNorm : Fin 10 → Fin 3 := fun i ↦ perm (u i)
    have hstep : stepState9 idx.val j = encodeNormWord9 uNorm (firstDiff9 u) :=
      dite_eq_left_of_eq_true (eq_true hk)
    have hfd_pos : 1 ≤ firstDiff9 u := by
      by_contra h0
      have heq0 : firstDiff9 u = 0 := by omega
      have hne0 := hfd_ne hk
      have hidx0 : (⟨firstDiff9 u, by omega⟩ : Fin 10) = 0 := Fin.ext heq0
      rw [hidx0] at hne0
      exact hne0 rfl
    have huNorm_isV : IsVWord 9 uNorm := by
      refine ⟨firstDiff9 u, hfd_pos, hk, fun i hi ↦ ?_, ?_⟩
      · dsimp only [uNorm, perm]
        rw [hfd_pref i hi]
        simp
      · dsimp only [uNorm, perm]
        simp [hab.symm]
    let vTarget : VSet 9 := ⟨uNorm, huNorm_isV⟩
    have hfd_norm : firstDiff9 uNorm = firstDiff9 u :=
      firstDiff9_of_isVWord hfd_pos hk
        (fun i hi ↦ by dsimp only [uNorm, perm]; rw [hfd_pref i hi]; simp)
        (by dsimp only [uNorm, perm]; simp [hab.symm])
    obtain ⟨_, hhi⟩ := encodeNormWord9_lt (u := uNorm) hfd_pos hk
    have hbo := blockOffset9_values
    have henc_lt : encodeNormWord9 uNorm (firstDiff9 u) < 9840 := by
      have hk_cases :
          firstDiff9 u = 1 ∨ firstDiff9 u = 2 ∨ firstDiff9 u = 3 ∨ firstDiff9 u = 4 ∨
          firstDiff9 u = 5 ∨ firstDiff9 u = 6 ∨ firstDiff9 u = 7 ∨ firstDiff9 u = 8 := by omega
      rcases hk_cases with h | h | h | h | h | h | h | h <;>
        rw [h] at hhi ⊢ <;> simp only [hbo] at hhi <;> omega
    simp only [hstep, henc_lt, ↓reduceDIte]
    have hdec_eq :
        (⟨decodeWord9 (encodeNormWord9 uNorm (firstDiff9 u)),
            decodeWord9_isVWord henc_lt⟩ : VSet 9) =
          vTarget := by
      apply Subtype.ext
      have := decodeWord9_encodeNormWord9 vTarget
      rwa [hfd_norm] at this
    rw [hdec_eq]
    let σ : Equiv.Perm (Fin 3) := Equiv.ofBijective perm
      ((Fintype.bijective_iff_injective_and_card perm).2 ⟨hperm_inj (u 0) _ hab, rfl⟩)
    cases hsw : stepWord 9 ⟨decodeWord9 idx.val, decodeWord9_isVWord idx.isLt⟩ j with
    | inr _ =>
      rw [hsw] at hsp
      exfalso
      exact hab (hsp ⟨firstDiff9 u, by omega⟩ hk).symm
    | inl v' =>
      rw [hsw] at hsp
      congr 1
      exact wordEquiv_vSet_eq (wordEquiv_trans (wordEquiv_symm hsp) ⟨σ, fun _ ↦ rfl⟩)
  · have hstep : stepState9 idx.val j = 9840 :=
      dite_eq_right_of_eq_false (eq_false hk)
    simp only [hstep, lt_self_iff_false, ↓reduceDIte]
    have hk9 : firstDiff9 u = 9 := by omega
    cases hsw : stepWord 9 ⟨decodeWord9 idx.val, decodeWord9_isVWord idx.isLt⟩ j with
    | inr _ => rfl
    | inl v' =>
      rw [hsw] at hsp
      exfalso
      obtain ⟨σ, hσ⟩ := hsp
      obtain ⟨k', hk'1, hk'9, hpref', hk'_val⟩ := v'.2
      have hu_eq : u ⟨k', by omega⟩ = u 0 :=
        hfd_pref ⟨k', by omega⟩ (by rw [hk9]; exact hk'9)
      have h0 : σ (u 0) = 0 := by
        have h := hσ 0
        simp only [hpref' 0 hk'1] at h
        exact h
      have h1 : σ (u ⟨k', by omega⟩) = 1 := by
        have h := hσ ⟨k', by omega⟩
        simp only [hk'_val] at h
        exact h
      rw [hu_eq, h0] at h1
      exact absurd h1 (by decide)

end Papers.arxiv_2110_07264
