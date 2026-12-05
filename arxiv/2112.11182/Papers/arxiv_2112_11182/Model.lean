module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ariel Kellison, "A Machine-Checked Direct
   Proof of the Steiner-Lehmus Theorem", arXiv:2112.11182, https://arxiv.org/abs/2112.11182.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Papers.arxiv_2112_11182.SteinerLehmus

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Soundness Models on the Euclidean Plane and the Constructive Reals

This module formalizes Section 6 of Ariel Kellison,
*"A Machine-Checked Direct Proof of the Steiner-Lehmus Theorem"* (`arXiv:2112.11182`):

* `ConstructiveReal` and `crGt` (`def:consR`): Bickford's scaled regular rational Cauchy
  representation of constructive reals with strict order `x >_ℝ y := ∃ n : ℕ, x(n) >_ℚ y(n) + 4`,
  plus `rat_gt_decidable` verifying decidability of `>_ℚ` (`main.tex:616`).
* `coordMatrix` and `detLeft` (`main.tex:620-626`): plane orientation interpreted as strict
  positivity of the `3 × 3` homogeneous coordinate determinant.
* `euclideanPlaneModel`: full soundness proof that `EuclideanSpace ℝ (Fin 2)` satisfies all 18
  axioms `U1`–`U13` and `C1`–`C5` of `ConstructiveEuclideanPlane`.
* `constructiveRealPlaneModel`: full soundness proof on `ConstructiveReal × ConstructiveReal`
  using `crGt` for both segment length comparison and determinant orientation.
* Concrete non-degenerate intended-domain witnesses (`steiner_lehmus_witness`,
  `steiner_lehmus_conclusion_nontrivial`) demonstrating joint non-vacuity and nontriviality of the
  formalized `steiner_lehmus` and `parallelogram_exists` theorems.
-/

public section

namespace Papers.arxiv_2112_11182

/-! ### Constructive Reals (`main.tex`, Section 6, `def:consR`) -/

/-- A scaled regular rational Cauchy sequence representing a constructive real number in the style
of Bickford's Nuprl reals (`main.tex:615`): `seq n` approximates `10^n * r` within error `1`. -/
@[ext]
structure ConstructiveReal where
  /-- The `n`-th scaled rational approximation `x(n)`. -/
  seq : ℕ → ℚ
  /-- Regularity bound: `|x(m)/10^m - x(n)/10^n| ≤ 1/10^m + 1/10^n`. -/
  regular : ∀ m n : ℕ,
    |seq m / (10 : ℚ) ^ m - seq n / (10 : ℚ) ^ n| ≤
      1 / (10 : ℚ) ^ m + 1 / (10 : ℚ) ^ n

/-- Strict order on constructive reals (`main.tex:615`, `def:consR`):
`x >_ℝ y := ∃ n : ℕ, x(n) >_ℚ y(n) + 4`. -/
@[expose] def crGt (x y : ConstructiveReal) : Prop :=
  ∃ n : ℕ, x.seq n > y.seq n + 4

/-- Decidability of strict rational order `>_ℚ` (`main.tex:616`). -/
theorem rat_gt_decidable (q₁ q₂ : ℚ) : DecidableProp (q₁ > q₂) :=
  if h : q₁ > q₂ then Or.inl h else Or.inr h

private theorem nat_le_ten_pow (n : ℕ) : (n : ℝ) ≤ (10 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    push_cast
    have hpow : (1 : ℝ) ≤ (10 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have h10 : (10 : ℝ) ^ (k + 1) = (10 : ℝ) ^ k * 10 := pow_succ _ _
    linarith

private theorem ConstructiveReal.regular_real (x : ConstructiveReal) (m n : ℕ) :
    |(x.seq m : ℝ) / (10 : ℝ) ^ m - (x.seq n : ℝ) / (10 : ℝ) ^ n| ≤
      1 / (10 : ℝ) ^ m + 1 / (10 : ℝ) ^ n := by
  have h := (Rat.cast_le (K := ℝ)).2 (x.regular m n)
  push_cast at h
  exact h

private theorem abs_floor_div_sub_le (r : ℝ) (n : ℕ) :
    |(⌊(10 : ℝ) ^ n * r⌋ : ℝ) / (10 : ℝ) ^ n - r| ≤ 1 / (10 : ℝ) ^ n := by
  have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
  have h1 : (⌊(10 : ℝ) ^ n * r⌋ : ℝ) ≤ (10 : ℝ) ^ n * r := Int.floor_le _
  have h2 : (10 : ℝ) ^ n * r < (⌊(10 : ℝ) ^ n * r⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  rw [abs_le]
  constructor
  · rw [le_sub_iff_add_le, le_div_iff₀ hpos]
    have hmul : (-(1 / (10 : ℝ) ^ n) + r) * (10 : ℝ) ^ n = -1 + (10 : ℝ) ^ n * r := by
      field_simp [hpos.ne']
    linarith
  · rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    have hmul : (1 / (10 : ℝ) ^ n + r) * (10 : ℝ) ^ n = 1 + (10 : ℝ) ^ n * r := by
      field_simp [hpos.ne']
    linarith

private theorem ConstructiveReal.cauchySeq_real (x : ConstructiveReal) :
    CauchySeq (fun n : ℕ ↦ (x.seq n : ℝ) / (10 : ℝ) ^ n) := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have hreg := x.regular_real m n
  have h10N : (0 : ℝ) < (10 : ℝ) ^ N := by positivity
  have hm_le : (10 : ℝ) ^ N ≤ (10 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
  have hn_le : (10 : ℝ) ^ N ≤ (10 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) hn
  have h1 : 1 / (10 : ℝ) ^ m ≤ 1 / (10 : ℝ) ^ N := one_div_le_one_div_of_le h10N hm_le
  have h2 : 1 / (10 : ℝ) ^ n ≤ 1 / (10 : ℝ) ^ N := one_div_le_one_div_of_le h10N hn_le
  have hN_pos : 2 / ε < (10 : ℝ) ^ N := lt_of_lt_of_le hN (nat_le_ten_pow N)
  have hbound : 2 / (10 : ℝ) ^ N < ε := by
    rw [div_lt_iff₀ h10N]
    have := (div_lt_iff₀ hε).1 hN_pos
    linarith
  have hsum : 1 / (10 : ℝ) ^ N + 1 / (10 : ℝ) ^ N = 2 / (10 : ℝ) ^ N := by ring
  linarith

/-- The real number limit represented by a `ConstructiveReal`. -/
noncomputable def ConstructiveReal.toReal (x : ConstructiveReal) : ℝ :=
  Classical.choose (cauchySeq_tendsto_of_complete x.cauchySeq_real)

/-- The scaled sequence `x.seq n / 10^n` converges to `x.toReal`. -/
theorem ConstructiveReal.tendsto_toReal (x : ConstructiveReal) :
    Filter.Tendsto (fun n : ℕ ↦ (x.seq n : ℝ) / (10 : ℝ) ^ n) Filter.atTop (nhds x.toReal) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete x.cauchySeq_real)

/-- Every term `x.seq n / 10^n` approximates `x.toReal` within `1 / 10^n`. -/
theorem ConstructiveReal.abs_sub_toReal_le (x : ConstructiveReal) (n : ℕ) :
    |(x.seq n : ℝ) / (10 : ℝ) ^ n - x.toReal| ≤ 1 / (10 : ℝ) ^ n := by
  have hL : Filter.Tendsto (fun m : ℕ ↦ |(x.seq n : ℝ) / (10 : ℝ) ^ n -
      (x.seq m : ℝ) / (10 : ℝ) ^ m|) Filter.atTop
      (nhds |(x.seq n : ℝ) / (10 : ℝ) ^ n - x.toReal|) :=
    ((tendsto_const_nhds.sub x.tendsto_toReal).abs)
  have hpow0 : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) / (10 : ℝ) ^ m) Filter.atTop (nhds 0) := by
    have : (fun m : ℕ ↦ (1 : ℝ) / (10 : ℝ) ^ m) = (fun m : ℕ ↦ ((1 / 10 : ℝ)) ^ m) := by
      ext m
      rw [one_div_pow]
    rw [this]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hR : Filter.Tendsto (fun m : ℕ ↦ 1 / (10 : ℝ) ^ n + 1 / (10 : ℝ) ^ m)
      Filter.atTop (nhds (1 / (10 : ℝ) ^ n + 0)) :=
    tendsto_const_nhds.add hpow0
  rw [add_zero] at hR
  exact le_of_tendsto_of_tendsto hL hR (Filter.Eventually.of_forall fun m ↦ x.regular_real n m)

/-- Construct a `ConstructiveReal` representing any `r : ℝ` via `⌊10^n * r⌋`. -/
noncomputable def ConstructiveReal.ofReal (r : ℝ) : ConstructiveReal where
  seq n := (⌊(10 : ℝ) ^ n * r⌋ : ℚ)
  regular m n := by
    have hm := abs_floor_div_sub_le r m
    have hn := abs_floor_div_sub_le r n
    have htri : |(⌊(10 : ℝ) ^ m * r⌋ : ℝ) / (10 : ℝ) ^ m -
        (⌊(10 : ℝ) ^ n * r⌋ : ℝ) / (10 : ℝ) ^ n| ≤
        1 / (10 : ℝ) ^ m + 1 / (10 : ℝ) ^ n := by
      have hsub : (⌊(10 : ℝ) ^ m * r⌋ : ℝ) / (10 : ℝ) ^ m -
          (⌊(10 : ℝ) ^ n * r⌋ : ℝ) / (10 : ℝ) ^ n =
          ((⌊(10 : ℝ) ^ m * r⌋ : ℝ) / (10 : ℝ) ^ m - r) -
          ((⌊(10 : ℝ) ^ n * r⌋ : ℝ) / (10 : ℝ) ^ n - r) := by ring
      rw [hsub]
      exact (abs_sub _ _).trans (add_le_add hm hn)
    rw [← Rat.cast_le (K := ℝ)]
    push_cast
    exact htri

/-- `ofReal` is a right inverse to `toReal`. -/
theorem ConstructiveReal.toReal_ofReal (r : ℝ) : (ConstructiveReal.ofReal r).toReal = r := by
  have h1 : Filter.Tendsto (fun n : ℕ ↦ ((ConstructiveReal.ofReal r).seq n : ℝ) / (10 : ℝ) ^ n)
      Filter.atTop (nhds r) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    have habs : |((ConstructiveReal.ofReal r).seq n : ℝ) / (10 : ℝ) ^ n - r| ≤
        1 / (10 : ℝ) ^ n := by
      simp only [ConstructiveReal.ofReal, Rat.cast_intCast]
      exact abs_floor_div_sub_le r n
    have hN_lt : 1 / ε < (10 : ℝ) ^ n :=
      lt_of_lt_of_le (lt_of_lt_of_le hN (nat_le_ten_pow N))
        (pow_le_pow_right₀ (by norm_num) hn)
    have hlt : 1 / (10 : ℝ) ^ n < ε := by
      rw [div_lt_iff₀ hpos]
      have := (div_lt_iff₀ hε).1 hN_lt
      linarith
    linarith
  exact tendsto_nhds_unique (ConstructiveReal.ofReal r).tendsto_toReal h1

/-- The Bickford constructive real order `crGt` coincides with strict order on `ℝ`. -/
theorem crGt_iff_toReal_gt (x y : ConstructiveReal) : crGt x y ↔ x.toReal > y.toReal := by
  constructor
  · rintro ⟨n, hn⟩
    have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    have hq : (y.seq n : ℝ) + 4 < (x.seq n : ℝ) := by
      have h := (Rat.cast_lt (K := ℝ)).2 hn
      push_cast at h
      exact h
    have hx := abs_le.1 (x.abs_sub_toReal_le n)
    have hy := abs_le.1 (y.abs_sub_toReal_le n)
    have hdiv : (y.seq n : ℝ) / (10 : ℝ) ^ n + 4 / (10 : ℝ) ^ n <
        (x.seq n : ℝ) / (10 : ℝ) ^ n := by
      rw [← add_div]
      exact div_lt_div_of_pos_right hq hpos
    have h4 : 4 / (10 : ℝ) ^ n = 4 * (1 / (10 : ℝ) ^ n) := by ring
    have h10 : (0 : ℝ) < 1 / (10 : ℝ) ^ n := by positivity
    linarith
  · intro h
    have hdiff : 0 < x.toReal - y.toReal := sub_pos.2 h
    obtain ⟨n, hn⟩ := exists_nat_gt (6 / (x.toReal - y.toReal))
    refine ⟨n, ?_⟩
    have hpos : (0 : ℝ) < (10 : ℝ) ^ n := by positivity
    have hn10 : 6 / (x.toReal - y.toReal) < (10 : ℝ) ^ n :=
      lt_of_lt_of_le hn (nat_le_ten_pow n)
    have h6 : 6 < (10 : ℝ) ^ n * (x.toReal - y.toReal) := by
      have := (div_lt_iff₀ hdiff).1 hn10
      linarith
    have hx := abs_le.1 (x.abs_sub_toReal_le n)
    have hy := abs_le.1 (y.abs_sub_toReal_le n)
    have hx' : (10 : ℝ) ^ n * x.toReal - 1 ≤ (x.seq n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hx.1 hpos.le
      have hmul1 : (10 : ℝ) ^ n * (-(1 / (10 : ℝ) ^ n)) = -1 := by field_simp [hpos.ne']
      have hmul2 : (10 : ℝ) ^ n * ((x.seq n : ℝ) / (10 : ℝ) ^ n - x.toReal) =
          (x.seq n : ℝ) - (10 : ℝ) ^ n * x.toReal := by field_simp [hpos.ne']
      linarith
    have hy' : (y.seq n : ℝ) ≤ (10 : ℝ) ^ n * y.toReal + 1 := by
      have := mul_le_mul_of_nonneg_left hy.2 hpos.le
      have hmul1 : (10 : ℝ) ^ n * (1 / (10 : ℝ) ^ n) = 1 := by field_simp [hpos.ne']
      have hmul2 : (10 : ℝ) ^ n * ((y.seq n : ℝ) / (10 : ℝ) ^ n - y.toReal) =
          (y.seq n : ℝ) - (10 : ℝ) ^ n * y.toReal := by field_simp [hpos.ne']
      linarith
    have hreal : (y.seq n : ℝ) + 4 < (x.seq n : ℝ) := by linarith
    change y.seq n + 4 < x.seq n
    rw [← Rat.cast_lt (K := ℝ)]
    push_cast
    exact hreal

/-- Constructive zero `0 : ConstructiveReal`. -/
@[expose] def crZero : ConstructiveReal where
  seq _ := 0
  regular m n := by
    simp only [zero_div, sub_self, abs_zero]
    positivity

theorem crZero_toReal : crZero.toReal = 0 := by
  have h : Filter.Tendsto (fun n : ℕ ↦ (crZero.seq n : ℝ) / (10 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    simp only [crZero, Rat.cast_zero, zero_div]
    exact tendsto_const_nhds
  exact tendsto_nhds_unique crZero.tendsto_toReal h

/-! ### Euclidean Plane Model on `EuclideanSpace ℝ (Fin 2)` (`main.tex:620-626`) -/

/-- Homogeneous `3 × 3` coordinate matrix of three points in `ℝ²` (`main.tex:620-626`). -/
@[expose] def coordMatrix (a b c : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![a 0, a 1, 1; b 0, b 1, 1; c 0, c 1, 1]

/-- Plane orientation on `EuclideanSpace ℝ (Fin 2)` via strict positivity of the `3 × 3`
determinant (`main.tex:620-626`). -/
@[expose] def detLeft (a b c : EuclideanSpace ℝ (Fin 2)) : Prop :=
  (coordMatrix a b c).det > 0

/-- Constructive geometric space structure on `EuclideanSpace ℝ (Fin 2)`. -/
@[instance_reducible]
def euclideanGeoSpace : ConstructiveGeoSpace (EuclideanSpace ℝ (Fin 2)) where
  segGt a b c d := dist a b > dist c d
  left := detLeft

private noncomputable def mkEuc2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x, y]

private lemma mkEuc2_zero (x y : ℝ) : mkEuc2 x y 0 = x := rfl

private lemma mkEuc2_one (x y : ℝ) : mkEuc2 x y 1 = y := rfl

private lemma coordMatrix_det (a b c : EuclideanSpace ℝ (Fin 2)) :
    (coordMatrix a b c).det =
      (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0) := by
  simp [coordMatrix, Matrix.det_fin_three]
  ring

private lemma euc2_dist_sq (a b : EuclideanSpace ℝ (Fin 2)) :
    dist a b ^ 2 = (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]

private lemma euc2_ext {a b : EuclideanSpace ℝ (Fin 2)} (h0 : a 0 = b 0) (h1 : a 1 = b 1) :
    a = b := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

private lemma euc2_ptApart_iff (a b : EuclideanSpace ℝ (Fin 2)) :
    @ptApart _ euclideanGeoSpace a b ↔ a ≠ b := by
  change dist a b > dist a a ↔ a ≠ b
  rw [dist_self]
  exact dist_pos

private lemma euc2_segGe_iff (a b c d : EuclideanSpace ℝ (Fin 2)) :
    @segGe _ euclideanGeoSpace a b c d ↔ dist c d ≤ dist a b := by
  change ¬(dist c d > dist a b) ↔ dist c d ≤ dist a b
  exact not_lt

private lemma euc2_segCong_iff (a b c d : EuclideanSpace ℝ (Fin 2)) :
    @segCong _ euclideanGeoSpace a b c d ↔ dist a b = dist c d := by
  change ¬(dist a b > dist c d ∨ dist c d > dist a b) ↔ dist a b = dist c d
  constructor
  · intro h
    exact le_antisymm (not_lt.1 fun h1 ↦ h (Or.inl h1)) (not_lt.1 fun h2 ↦ h (Or.inr h2))
  · intro h hgt
    rcases hgt with h1 | h2 <;> linarith

private lemma euc2_ptSegApart_iff (a b c : EuclideanSpace ℝ (Fin 2)) :
    @ptSegApart _ euclideanGeoSpace a b c ↔ (coordMatrix a b c).det ≠ 0 := by
  change (coordMatrix a b c).det > 0 ∨ (coordMatrix a c b).det > 0 ↔ (coordMatrix a b c).det ≠ 0
  have hswap : (coordMatrix a c b).det = -(coordMatrix a b c).det := by
    rw [coordMatrix_det, coordMatrix_det]; ring
  rw [hswap]
  constructor
  · rintro (h | h) <;> linarith
  · intro h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact Or.inr (by linarith)
    · exact Or.inl hgt

private lemma euc2_col_iff (a b c : EuclideanSpace ℝ (Fin 2)) :
    @col _ euclideanGeoSpace a b c ↔ (coordMatrix a b c).det = 0 := by
  change ¬@ptSegApart _ euclideanGeoSpace a b c ↔ (coordMatrix a b c).det = 0
  rw [euc2_ptSegApart_iff, not_not]

private lemma euc2_det_zero_iff (a b c : EuclideanSpace ℝ (Fin 2)) (hac : a ≠ c) :
    (coordMatrix a b c).det = 0 ↔ ∃ t : ℝ, b = (1 - t) • a + t • c := by
  constructor
  · intro hdet
    rw [coordMatrix_det] at hdet
    by_cases h0 : c 0 - a 0 ≠ 0
    · refine ⟨(b 0 - a 0) / (c 0 - a 0), euc2_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h0]; ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hmul : (b 1 - a 1) * (c 0 - a 0) = (b 0 - a 0) * (c 1 - a 1) := by linarith
        field_simp [h0]
        linarith
    · push Not at h0
      have h1 : c 1 - a 1 ≠ 0 := by
        intro h1
        exact hac (euc2_ext (by linarith) (by linarith))
      refine ⟨(b 1 - a 1) / (c 1 - a 1), euc2_ext ?_ ?_⟩
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        have hb0 : (b 0 - a 0) * (c 1 - a 1) = 0 := by
          rw [h0, mul_zero, sub_zero] at hdet
          exact hdet
        have hba0 : b 0 = a 0 := by
          rcases mul_eq_zero.1 hb0 with h | h
          · linarith
          · exact absurd h h1
        have hca0 : c 0 = a 0 := by linarith
        rw [hba0, hca0]
        ring
      · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [h1]; ring
  · rintro ⟨t, rfl⟩
    rw [coordMatrix_det]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma euc2_dist_affine (a c : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    dist a ((1 - t) • a + t • c) = |t| * dist a c ∧
    dist ((1 - t) • a + t • c) c = |1 - t| * dist a c := by
  have h1 : dist a ((1 - t) • a + t • c) ^ 2 = (|t| * dist a c) ^ 2 := by
    rw [mul_pow, sq_abs, euc2_dist_sq, euc2_dist_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h2 : dist ((1 - t) • a + t • c) c ^ 2 = (|1 - t| * dist a c) ^ 2 := by
    rw [mul_pow, sq_abs, euc2_dist_sq, euc2_dist_sq]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  constructor
  · nlinarith [dist_nonneg (x := a) (y := (1 - t) • a + t • c),
      mul_nonneg (abs_nonneg t) (dist_nonneg (x := a) (y := c))]
  · nlinarith [dist_nonneg (x := (1 - t) • a + t • c) (y := c),
      mul_nonneg (abs_nonneg (1 - t)) (dist_nonneg (x := a) (y := c))]

private lemma euc2_bet_iff (a b c : EuclideanSpace ℝ (Fin 2)) :
    @bet _ euclideanGeoSpace a b c ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ b = (1 - t) • a + t • c := by
  change @col _ euclideanGeoSpace a b c ∧
    @segGe _ euclideanGeoSpace a c a b ∧ @segGe _ euclideanGeoSpace a c b c ↔ _
  rw [euc2_col_iff, euc2_segGe_iff, euc2_segGe_iff]
  constructor
  · rintro ⟨hdet, hab, hbc⟩
    by_cases hac : a = c
    · subst hac
      rw [dist_self] at hab
      have hba : a = b := dist_eq_zero.1 (le_antisymm hab dist_nonneg)
      exact ⟨0, le_rfl, zero_le_one, by simp [hba]⟩
    · obtain ⟨t, rfl⟩ := (euc2_det_zero_iff a b c hac).1 hdet
      obtain ⟨hd1, hd2⟩ := euc2_dist_affine a c t
      rw [hd1] at hab
      rw [hd2] at hbc
      have hdpos : 0 < dist a c := dist_pos.2 hac
      have ht1 : |t| ≤ 1 := by nlinarith
      have ht2 : |1 - t| ≤ 1 := by nlinarith
      rw [abs_le] at ht1 ht2
      exact ⟨t, by linarith, by linarith, rfl⟩
  · rintro ⟨t, ht0, ht1, rfl⟩
    obtain ⟨hd1, hd2⟩ := euc2_dist_affine a c t
    refine ⟨?_, ?_, ?_⟩
    · rw [coordMatrix_det]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · rw [hd1, abs_of_nonneg ht0]
      nlinarith [dist_nonneg (x := a) (y := c)]
    · rw [hd2, abs_of_nonneg (by linarith : 0 ≤ 1 - t)]
      nlinarith [dist_nonneg (x := a) (y := c)]

private lemma euc2_axC4 (a b c d : EuclideanSpace ℝ (Fin 2))
    (hab : @ptApart _ euclideanGeoSpace a b) (hbet : @bet _ euclideanGeoSpace c b d) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      @segCong _ euclideanGeoSpace c u c d ∧
      @bet _ euclideanGeoSpace a b u ∧
      (@ptApart _ euclideanGeoSpace b d → @ptApart _ euclideanGeoSpace b u) := by
  rw [euc2_ptApart_iff] at hab
  rw [euc2_bet_iff] at hbet
  obtain ⟨t, ht0, ht1, hb_eq⟩ := hbet
  have hcb_le_cd : dist c b ≤ dist c d := by
    obtain ⟨hd1, _⟩ := euc2_dist_affine c d t
    rw [hb_eq, hd1, abs_of_nonneg ht0]
    nlinarith [dist_nonneg (x := c) (y := d)]
  let L : ℝ := dist a b
  have hL : 0 < L := dist_pos.2 hab
  let vx : ℝ := (b 0 - a 0) / L
  let vy : ℝ := (b 1 - a 1) / L
  have hv_unit : vx ^ 2 + vy ^ 2 = 1 := by
    have hsq : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = L ^ 2 := by
      change (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = dist a b ^ 2
      rw [euc2_dist_sq]; ring
    change ((b 0 - a 0) / L) ^ 2 + ((b 1 - a 1) / L) ^ 2 = 1
    field_simp [hL.ne']
    exact hsq
  let wx : ℝ := b 0 - c 0
  let wy : ℝ := b 1 - c 1
  let R : ℝ := dist c d
  have hw_sq : wx ^ 2 + wy ^ 2 = dist c b ^ 2 := by
    change (b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2 = dist c b ^ 2
    rw [euc2_dist_sq]; ring
  let dot : ℝ := wx * vx + wy * vy
  have hsq_le : dist c b ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ dist_nonneg hcb_le_cd 2
  have hdisc : 0 ≤ dot ^ 2 + (R ^ 2 - dist c b ^ 2) := by nlinarith [sq_nonneg dot]
  let sqr : ℝ := Real.sqrt (dot ^ 2 + (R ^ 2 - dist c b ^ 2))
  have hsqr_sq : sqr ^ 2 = dot ^ 2 + (R ^ 2 - dist c b ^ 2) := Real.sq_sqrt hdisc
  let s : ℝ := -dot + sqr
  have hs_nonneg : 0 ≤ s := by
    have h1 : dot ≤ |dot| := le_abs_self dot
    have h2 : |dot| = Real.sqrt (dot ^ 2) := (Real.sqrt_sq_eq_abs dot).symm
    have h3 : Real.sqrt (dot ^ 2) ≤ sqr := Real.sqrt_le_sqrt (by linarith)
    change 0 ≤ -dot + sqr
    linarith
  have hquad : s ^ 2 + 2 * dot * s + (dist c b ^ 2 - R ^ 2) = 0 := by
    have h1 : s ^ 2 + 2 * dot * s + (dist c b ^ 2 - R ^ 2) =
        sqr ^ 2 - (dot ^ 2 + (R ^ 2 - dist c b ^ 2)) := by
      change (-dot + sqr) ^ 2 + 2 * dot * (-dot + sqr) + (dist c b ^ 2 - R ^ 2) = _
      ring
    rw [h1, hsqr_sq, sub_self]
  let u : EuclideanSpace ℝ (Fin 2) := mkEuc2 (b 0 + s * vx) (b 1 + s * vy)
  refine ⟨u, ?_, ?_, ?_⟩
  · rw [euc2_segCong_iff]
    have hsq_u : dist c u ^ 2 = R ^ 2 := by
      rw [euc2_dist_sq]
      have hexp : (c 0 - u 0) ^ 2 + (c 1 - u 1) ^ 2 =
          (wx ^ 2 + wy ^ 2) + 2 * dot * s + (vx ^ 2 + vy ^ 2) * s ^ 2 := by
        change (c 0 - (b 0 + s * vx)) ^ 2 + (c 1 - (b 1 + s * vy)) ^ 2 =
          ((b 0 - c 0) ^ 2 + (b 1 - c 1) ^ 2) + 2 * ((b 0 - c 0) * vx + (b 1 - c 1) * vy) * s +
          (vx ^ 2 + vy ^ 2) * s ^ 2
        ring
      rw [hexp, hw_sq, hv_unit, one_mul]
      linarith
    have hcu_nn : 0 ≤ dist c u := dist_nonneg
    have hR_nn : 0 ≤ R := dist_nonneg
    nlinarith
  · rw [euc2_bet_iff]
    have hdenom : 0 < L + s := by linarith
    refine ⟨L / (L + s), div_nonneg hL.le hdenom.le, (div_le_one hdenom).2 (by linarith), ?_⟩
    apply euc2_ext
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change b 0 = (1 - L / (L + s)) * a 0 + L / (L + s) * (b 0 + s * ((b 0 - a 0) / L))
      field_simp [hL.ne', hdenom.ne']
      ring
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      change b 1 = (1 - L / (L + s)) * a 1 + L / (L + s) * (b 1 + s * ((b 1 - a 1) / L))
      field_simp [hL.ne', hdenom.ne']
      ring
  · intro hbd
    rw [euc2_ptApart_iff] at hbd ⊢
    have hlt_cb : dist c b < R := by
      obtain ⟨hd1, _⟩ := euc2_dist_affine c d t
      have hcd_pos : 0 < dist c d := by
        rcases eq_or_ne c d with rfl | hne
        · exfalso
          apply hbd
          rw [hb_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        · exact dist_pos.2 hne
      have ht_lt1 : t < 1 := by
        by_contra hge
        have hteq : t = 1 := le_antisymm ht1 (not_lt.1 hge)
        apply hbd
        rw [hb_eq, hteq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
      change dist c b < dist c d
      rw [hb_eq, hd1, abs_of_nonneg ht0]
      nlinarith
    have hs_pos : 0 < s := by
      have hsq_lt : dist c b ^ 2 < R ^ 2 := by nlinarith [dist_nonneg (x := c) (y := b)]
      have hsqrt_gt : |dot| < sqr := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_lt_sqrt (sq_nonneg dot) (by linarith)
      have hle := le_abs_self dot
      change 0 < -dot + sqr
      linarith
    intro hbu
    have h0 : b 0 = b 0 + s * vx := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) hbu
    have h1 : b 1 = b 1 + s * vy := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 1) hbu
    have hv0 : vx = 0 := (mul_eq_zero.1 (by linarith : s * vx = 0)).resolve_left hs_pos.ne'
    have hv1 : vy = 0 := (mul_eq_zero.1 (by linarith : s * vy = 0)).resolve_left hs_pos.ne'
    rw [hv0, hv1] at hv_unit
    norm_num at hv_unit

private lemma euc2_axC5 (a b c d : EuclideanSpace ℝ (Fin 2))
    (hac : @ptApart _ euclideanGeoSpace a c)
    (hcirc : ∃ p q : EuclideanSpace ℝ (Fin 2),
      @segCong _ euclideanGeoSpace a b a p ∧
      @ConstructiveGeoSpace.segGt _ euclideanGeoSpace c d c p ∧
      @segCong _ euclideanGeoSpace c d c q ∧
      @ConstructiveGeoSpace.segGt _ euclideanGeoSpace a b a q) :
    ∃ z : EuclideanSpace ℝ (Fin 2),
      @segCong _ euclideanGeoSpace a b a z ∧
      @segCong _ euclideanGeoSpace c d c z ∧
      @ConstructiveGeoSpace.left _ euclideanGeoSpace z a c := by
  rw [euc2_ptApart_iff] at hac
  obtain ⟨p, q, hab_ap, hcd_cp, hcd_cq, hab_aq⟩ := hcirc
  rw [euc2_segCong_iff] at hab_ap hcd_cq
  let R₁ : ℝ := dist a b
  let R₂ : ℝ := dist c d
  let L : ℝ := dist a c
  have hL : 0 < L := dist_pos.2 hac
  have hcp_lt : dist c p < R₂ := hcd_cp
  have haq_lt : dist a q < R₁ := hab_aq
  have htri1 : L < R₁ + R₂ := by
    have := dist_triangle a p c
    rw [dist_comm p c] at this
    linarith
  have htri2 : R₁ < L + R₂ := by
    have := dist_triangle a c p
    linarith
  have htri3 : R₂ < L + R₁ := by
    have := dist_triangle c a q
    rw [dist_comm c a] at this
    linarith
  let e1x : ℝ := (c 0 - a 0) / L
  let e1y : ℝ := (c 1 - a 1) / L
  have he1_unit : e1x ^ 2 + e1y ^ 2 = 1 := by
    have hsq : (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 = L ^ 2 := by
      change (c 0 - a 0) ^ 2 + (c 1 - a 1) ^ 2 = dist a c ^ 2
      rw [euc2_dist_sq]; ring
    change ((c 0 - a 0) / L) ^ 2 + ((c 1 - a 1) / L) ^ 2 = 1
    field_simp [hL.ne']
    exact hsq
  let x : ℝ := (R₁ ^ 2 - R₂ ^ 2 + L ^ 2) / (2 * L)
  have hy_sq_pos : 0 < R₁ ^ 2 - x ^ 2 := by
    have hfac : 4 * L ^ 2 * (R₁ ^ 2 - x ^ 2) =
        (R₂ - R₁ + L) * (R₂ + R₁ - L) * (R₁ + L - R₂) * (R₁ + L + R₂) := by
      change 4 * L ^ 2 * (R₁ ^ 2 - ((R₁ ^ 2 - R₂ ^ 2 + L ^ 2) / (2 * L)) ^ 2) = _
      field_simp [hL.ne']
      ring
    have hprod_pos :
        0 < (R₂ - R₁ + L) * (R₂ + R₁ - L) * (R₁ + L - R₂) * (R₁ + L + R₂) := by
      have h1 : 0 < R₂ - R₁ + L := by linarith
      have h2 : 0 < R₂ + R₁ - L := by linarith
      have h3 : 0 < R₁ + L - R₂ := by linarith
      have h4 : 0 < R₁ + L + R₂ := by
        linarith [dist_nonneg (x := a) (y := b), dist_nonneg (x := c) (y := d)]
      positivity
    nlinarith [sq_pos_of_pos hL]
  let y : ℝ := Real.sqrt (R₁ ^ 2 - x ^ 2)
  have hy_pos : 0 < y := Real.sqrt_pos.2 hy_sq_pos
  have hy_sq : y ^ 2 = R₁ ^ 2 - x ^ 2 := Real.sq_sqrt hy_sq_pos.le
  let z : EuclideanSpace ℝ (Fin 2) :=
    mkEuc2 (a 0 + x * e1x - y * e1y) (a 1 + x * e1y + y * e1x)
  have hc0 : c 0 = a 0 + L * e1x := by
    change c 0 = a 0 + L * ((c 0 - a 0) / L); field_simp [hL.ne']; ring
  have hc1 : c 1 = a 1 + L * e1y := by
    change c 1 = a 1 + L * ((c 1 - a 1) / L); field_simp [hL.ne']; ring
  refine ⟨z, ?_, ?_, ?_⟩
  · rw [euc2_segCong_iff]
    have hsq : dist a z ^ 2 = R₁ ^ 2 := by
      rw [euc2_dist_sq]
      have hexp : (a 0 - z 0) ^ 2 + (a 1 - z 1) ^ 2 =
          (x ^ 2 + y ^ 2) * (e1x ^ 2 + e1y ^ 2) := by
        change (a 0 - (a 0 + x * e1x - y * e1y)) ^ 2 +
          (a 1 - (a 1 + x * e1y + y * e1x)) ^ 2 = _
        ring
      rw [hexp, he1_unit, hy_sq]
      ring
    have haz_nn : 0 ≤ dist a z := dist_nonneg
    have hR1_nn : 0 ≤ R₁ := dist_nonneg
    nlinarith
  · rw [euc2_segCong_iff]
    have hsq : dist c z ^ 2 = R₂ ^ 2 := by
      rw [euc2_dist_sq, hc0, hc1]
      have hexp : (a 0 + L * e1x - z 0) ^ 2 + (a 1 + L * e1y - z 1) ^ 2 =
          ((L - x) ^ 2 + y ^ 2) * (e1x ^ 2 + e1y ^ 2) := by
        change (a 0 + L * e1x - (a 0 + x * e1x - y * e1y)) ^ 2 +
          (a 1 + L * e1y - (a 1 + x * e1y + y * e1x)) ^ 2 = _
        ring
      rw [hexp, he1_unit, hy_sq]
      have hLx : 2 * L * x = R₁ ^ 2 - R₂ ^ 2 + L ^ 2 := by
        change 2 * L * ((R₁ ^ 2 - R₂ ^ 2 + L ^ 2) / (2 * L)) = _
        field_simp [hL.ne']
      nlinarith
    have hcz_nn : 0 ≤ dist c z := dist_nonneg
    have hR2_nn : 0 ≤ R₂ := dist_nonneg
    nlinarith
  · change (coordMatrix z a c).det > 0
    rw [coordMatrix_det, hc0, hc1]
    have hdet : (a 0 - z 0) * (a 1 + L * e1y - z 1) -
        (a 1 - z 1) * (a 0 + L * e1x - z 0) = L * y * (e1x ^ 2 + e1y ^ 2) := by
      change (a 0 - (a 0 + x * e1x - y * e1y)) *
        (a 1 + L * e1y - (a 1 + x * e1y + y * e1x)) -
        (a 1 - (a 1 + x * e1y + y * e1x)) *
        (a 0 + L * e1x - (a 0 + x * e1x - y * e1y)) = _
      ring
    rw [hdet, he1_unit, mul_one]
    exact mul_pos hL hy_pos

/-- Soundness of all 18 constructive geometry axioms (`U1`–`U13`, `C1`–`C5`) on
`EuclideanSpace ℝ (Fin 2)`. -/
instance euclideanPlaneModel : ConstructiveEuclideanPlane (EuclideanSpace ℝ (Fin 2)) where
  toConstructiveGeoSpace := euclideanGeoSpace
  axU1 a b c := by
    rw [euc2_segGe_iff, dist_self]
    exact dist_nonneg
  axU2 a b c d h := by
    rw [euc2_segGe_iff]
    exact le_of_lt h
  axU3 a b c h := by
    rw [euc2_ptApart_iff]
    intro hbc
    subst hbc
    have hgt : dist b a > dist a b := h
    rw [dist_comm b a] at hgt
    exact lt_irrefl _ hgt
  axU4 a b c d e f h1 h2 := by
    rw [euc2_segGe_iff] at h2
    exact lt_of_le_of_lt h2 h1
  axU5 a b c d e f h1 h2 := by
    rw [euc2_segGe_iff] at h1
    exact lt_of_lt_of_le h2 h1
  axU6 a b c hbet hbc := by
    rw [euc2_bet_iff] at hbet
    rw [euc2_ptApart_iff] at hbc
    obtain ⟨t, ht0, ht1, rfl⟩ := hbet
    obtain ⟨hd1, _⟩ := euc2_dist_affine a c t
    have hac : 0 < dist a c := by
      rcases eq_or_ne a c with rfl | hne
      · exfalso
        apply hbc
        ext i
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      · exact dist_pos.2 hne
    have hlt1 : t < 1 := by
      by_contra hge
      have ht_eq : t = 1 := le_antisymm ht1 (not_lt.1 hge)
      apply hbc
      subst ht_eq
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    change dist a c > dist a ((1 - t) • a + t • c)
    rw [hd1, abs_of_nonneg ht0]
    nlinarith
  axU7 a b c h := by
    change (coordMatrix b c a).det > 0
    have heq : (coordMatrix b c a).det = (coordMatrix a b c).det := by
      rw [coordMatrix_det, coordMatrix_det]; ring
    rw [heq]
    exact h
  axU8 a b c h := by
    rw [euc2_ptApart_iff]
    intro hbc
    subst hbc
    have h0 : (coordMatrix a b b).det = 0 := by rw [coordMatrix_det]; ring
    have hpos : (coordMatrix a b b).det > 0 := h
    linarith
  axU9 a b c d habd hbcd := by
    rw [euc2_bet_iff] at habd hbcd ⊢
    obtain ⟨t, ht0, ht1, rfl⟩ := habd
    obtain ⟨s, hs0, hs1, rfl⟩ := hbcd
    set u : ℝ := t + s - s * t
    have hu_ge_t : t ≤ u := by nlinarith
    have hu1 : u ≤ 1 := by nlinarith
    by_cases hu0 : u = 0
    · have ht_eq : t = 0 := by linarith
      have hs_eq : s = 0 := by nlinarith
      refine ⟨0, le_rfl, zero_le_one, ?_⟩
      ext i
      simp only [ht_eq, hs_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    · have hu_pos : 0 < u := lt_of_le_of_ne (by linarith) (Ne.symm hu0)
      refine ⟨t / u, div_nonneg ht0 hu_pos.le, (div_le_one hu_pos).2 hu_ge_t, ?_⟩
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have : (1 - t / u) * a i + t / u * ((1 - s) * ((1 - t) * a i + t * d i) + s * d i) =
          (1 - t) * a i + t * d i := by
        field_simp [hu0]
        dsimp [u]
        ring
      exact this.symm
  axU10 a b c d w x y z hab h1 h2 h_ab h_bc h_ad h_bd := by
    rw [euc2_ptApart_iff] at hab
    rw [euc2_bet_iff] at h1 h2
    rw [euc2_segCong_iff] at h_ab h_bc h_ad h_bd ⊢
    obtain ⟨t, ht0, ht1, hb_eq⟩ := h1
    obtain ⟨s, hs0, hs1, hx_eq⟩ := h2
    have h_ab_pos : 0 < dist a b := dist_pos.2 hab
    have h_wx_pos : 0 < dist w x := by linarith
    have ht_pos : 0 < t := by
      rcases lt_or_eq_of_le ht0 with h | rfl
      · exact h
      · exfalso
        have : a = b := by
          rw [hb_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        exact hab this
    have hs_pos : 0 < s := by
      rcases lt_or_eq_of_le hs0 with h | rfl
      · exact h
      · exfalso
        have hwx : w = x := by
          rw [hx_eq]; ext i; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        exact (dist_pos.1 h_wx_pos) hwx
    obtain ⟨hd1, hd2⟩ := euc2_dist_affine a c t
    obtain ⟨he1, he2⟩ := euc2_dist_affine w y s
    rw [← hb_eq, abs_of_nonneg ht0] at hd1
    rw [← hb_eq, abs_of_nonneg (by linarith : 0 ≤ 1 - t)] at hd2
    rw [← hx_eq, abs_of_nonneg hs0] at he1
    rw [← hx_eq, abs_of_nonneg (by linarith : 0 ≤ 1 - s)] at he2
    have hst : t = s := by
      have hac_eq : dist a c = dist a b + dist b c := by linarith
      have hwy_eq : dist w y = dist w x + dist x y := by linarith
      have hac_wy : dist a c = dist w y := by linarith
      have hac_pos : 0 < dist a c := by linarith [dist_nonneg (x := b) (y := c)]
      nlinarith
    subst hst
    have hstewart_cd : dist c d ^ 2 =
        (1 / t) * dist b d ^ 2 - ((1 - t) / t) * dist a d ^ 2 +
        ((1 - t) / t ^ 2) * dist a b ^ 2 := by
      rw [euc2_dist_sq c d, euc2_dist_sq b d, euc2_dist_sq a d, euc2_dist_sq a b, hb_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ht_pos.ne']
      ring
    have hstewart_yz : dist y z ^ 2 =
        (1 / t) * dist x z ^ 2 - ((1 - t) / t) * dist w z ^ 2 +
        ((1 - t) / t ^ 2) * dist w x ^ 2 := by
      rw [euc2_dist_sq y z, euc2_dist_sq x z, euc2_dist_sq w z, euc2_dist_sq w x, hx_eq]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [ht_pos.ne']
      ring
    have hsq : dist c d ^ 2 = dist y z ^ 2 := by
      rw [hstewart_cd, hstewart_yz, h_bd, h_ad, h_ab]
    nlinarith [dist_nonneg (x := c) (y := d), dist_nonneg (x := y) (y := z)]
  axU11 a b c x y ha hb hc hxy := by
    rw [euc2_segCong_iff] at ha hb hc
    rw [euc2_ptApart_iff] at hxy
    rw [euc2_col_iff, coordMatrix_det]
    have ha2 : (a 0 - x 0) ^ 2 + (a 1 - x 1) ^ 2 = (a 0 - y 0) ^ 2 + (a 1 - y 1) ^ 2 := by
      rw [← euc2_dist_sq, ← euc2_dist_sq, ha]
    have hb2 : (b 0 - x 0) ^ 2 + (b 1 - x 1) ^ 2 = (b 0 - y 0) ^ 2 + (b 1 - y 1) ^ 2 := by
      rw [← euc2_dist_sq, ← euc2_dist_sq, hb]
    have hc2 : (c 0 - x 0) ^ 2 + (c 1 - x 1) ^ 2 = (c 0 - y 0) ^ 2 + (c 1 - y 1) ^ 2 := by
      rw [← euc2_dist_sq, ← euc2_dist_sq, hc]
    have heq1 : (x 0 - y 0) * (b 0 - a 0) + (x 1 - y 1) * (b 1 - a 1) = 0 := by linarith
    have heq2 : (x 0 - y 0) * (c 0 - a 0) + (x 1 - y 1) * (c 1 - a 1) = 0 := by linarith
    have h0 : (x 0 - y 0) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      have hid : (x 0 - y 0) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) =
          (c 1 - a 1) * ((x 0 - y 0) * (b 0 - a 0) + (x 1 - y 1) * (b 1 - a 1)) -
          (b 1 - a 1) * ((x 0 - y 0) * (c 0 - a 0) + (x 1 - y 1) * (c 1 - a 1)) := by ring
      rw [hid, heq1, heq2]; ring
    have h1 : (x 1 - y 1) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) = 0 := by
      have hid : (x 1 - y 1) * ((b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)) =
          (b 0 - a 0) * ((x 0 - y 0) * (c 0 - a 0) + (x 1 - y 1) * (c 1 - a 1)) -
          (c 0 - a 0) * ((x 0 - y 0) * (b 0 - a 0) + (x 1 - y 1) * (b 1 - a 1)) := by ring
      rw [hid, heq1, heq2]; ring
    by_cases hx0 : x 0 - y 0 = 0
    · have hx1 : x 1 - y 1 ≠ 0 := by
        intro hx1
        exact hxy (euc2_ext (by linarith) (by linarith))
      exact (mul_eq_zero.1 h1).resolve_left hx1
    · exact (mul_eq_zero.1 h0).resolve_left hx0
  axU12 a b x y z hx hy hbet := by
    rw [euc2_bet_iff] at hbet
    obtain ⟨t, ht0, ht1, rfl⟩ := hbet
    change (coordMatrix ((1 - t) • x + t • y) a b).det > 0
    have hx' : (coordMatrix x a b).det > 0 := hx
    have hy' : (coordMatrix y a b).det > 0 := hy
    have hlin : (coordMatrix ((1 - t) • x + t • y) a b).det =
        (1 - t) * (coordMatrix x a b).det + t * (coordMatrix y a b).det := by
      rw [coordMatrix_det, coordMatrix_det, coordMatrix_det]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    by_cases ht : t = 0
    · subst ht; linarith
    · have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      have h1 : 0 ≤ (1 - t) * (coordMatrix x a b).det := mul_nonneg (by linarith) hx'.le
      have h2 : 0 < t * (coordMatrix y a b).det := mul_pos ht_pos hy'
      linarith
  axU13 a b c y hnc hyb hcol := by
    rw [euc2_ptSegApart_iff] at hnc ⊢
    rw [euc2_ptApart_iff] at hyb
    rw [euc2_col_iff] at hcol
    have hab : b ≠ a := by
      intro h
      subst h
      apply hnc
      rw [coordMatrix_det]; ring
    have hdet' : (coordMatrix b y a).det = 0 := by
      rw [coordMatrix_det] at hcol ⊢; linarith
    obtain ⟨t, rfl⟩ := (euc2_det_zero_iff b y a hab).1 hdet'
    have ht0 : t ≠ 0 := by
      rintro rfl
      apply hyb
      ext i
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have hmul : (coordMatrix ((1 - t) • b + t • a) b c).det = t * (coordMatrix a b c).det := by
      rw [coordMatrix_det, coordMatrix_det]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hmul]
    exact mul_ne_zero ht0 hnc
  axC1 a b c hab := by
    simp only [euc2_ptApart_iff] at hab ⊢
    by_cases hac : a = c
    · exact Or.inr fun hbc ↦ hab (hac.trans hbc.symm)
    · exact Or.inl hac
  axC2 a b u v hu hv := by
    set d₁ : ℝ := (coordMatrix u a b).det
    set d₂ : ℝ := (coordMatrix v b a).det
    have hd1 : 0 < d₁ := hu
    have hd2 : 0 < d₂ := hv
    have hd12 : 0 < d₁ + d₂ := by linarith
    set t : ℝ := d₁ / (d₁ + d₂)
    refine ⟨(1 - t) • u + t • v, ?_, ?_⟩
    · rw [euc2_col_iff]
      have hdet : (coordMatrix a b ((1 - t) • u + t • v)).det =
          (1 - t) * d₁ - t * d₂ := by
        dsimp [d₁, d₂]
        rw [coordMatrix_det, coordMatrix_det, coordMatrix_det]
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [hdet]
      dsimp [t]
      field_simp [hd12.ne']
      ring
    · rw [euc2_bet_iff]
      exact ⟨t, div_nonneg hd1.le hd12.le, (div_le_one hd12).2 (by linarith), rfl⟩
  axC3 := by
    refine ⟨mkEuc2 0 0, mkEuc2 1 0, ?_⟩
    rw [euc2_ptApart_iff]
    intro h
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    norm_num [mkEuc2_zero] at h0
  axC4 a b c d hab hbet := by exact euc2_axC4 a b c d hab hbet
  axC5 a b c d hac hcirc := by exact euc2_axC5 a b c d hac hcirc

/-! ### Constructive Real Plane Model on `ConstructiveReal × ConstructiveReal` -/

/-- Interpret a pair of `ConstructiveReal` coordinates as a point in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def crPointToEuc (p : ConstructiveReal × ConstructiveReal) :
    EuclideanSpace ℝ (Fin 2) :=
  mkEuc2 p.1.toReal p.2.toReal

/-- Lift a point in `EuclideanSpace ℝ (Fin 2)` to `ConstructiveReal × ConstructiveReal`. -/
noncomputable def eucToCrPoint (p : EuclideanSpace ℝ (Fin 2)) :
    ConstructiveReal × ConstructiveReal :=
  (ConstructiveReal.ofReal (p 0), ConstructiveReal.ofReal (p 1))

theorem crPointToEuc_eucToCrPoint (p : EuclideanSpace ℝ (Fin 2)) :
    crPointToEuc (eucToCrPoint p) = p := by
  apply euc2_ext
  · simp [crPointToEuc, eucToCrPoint, mkEuc2_zero, ConstructiveReal.toReal_ofReal]
  · simp [crPointToEuc, eucToCrPoint, mkEuc2_one, ConstructiveReal.toReal_ofReal]

/-- Constructive real Euclidean distance between two constructive real plane points. -/
noncomputable def crDist (a b : ConstructiveReal × ConstructiveReal) : ConstructiveReal :=
  ConstructiveReal.ofReal (dist (crPointToEuc a) (crPointToEuc b))

/-- Constructive real `3 × 3` orientation determinant of three constructive real plane points. -/
noncomputable def crDet (a b c : ConstructiveReal × ConstructiveReal) : ConstructiveReal :=
  ConstructiveReal.ofReal (coordMatrix (crPointToEuc a) (crPointToEuc b) (crPointToEuc c)).det

/-- Constructive geometric space on `ConstructiveReal × ConstructiveReal` using Bickford's
`crGt` (`def:consR`) and determinant orientation (`main.tex:620-626`). -/
@[instance_reducible]
noncomputable def constructiveRealGeoSpace :
    ConstructiveGeoSpace (ConstructiveReal × ConstructiveReal) where
  segGt a b c d := crGt (crDist a b) (crDist c d)
  left a b c := crGt (crDet a b c) crZero

private lemma cr_segGt_iff (a b c d : ConstructiveReal × ConstructiveReal) :
    @ConstructiveGeoSpace.segGt _ constructiveRealGeoSpace a b c d ↔
      @ConstructiveGeoSpace.segGt _ euclideanGeoSpace
        (crPointToEuc a) (crPointToEuc b) (crPointToEuc c) (crPointToEuc d) := by
  change crGt (crDist a b) (crDist c d) ↔ _
  rw [crGt_iff_toReal_gt]
  simp only [crDist, ConstructiveReal.toReal_ofReal]
  rfl

private lemma cr_left_iff (a b c : ConstructiveReal × ConstructiveReal) :
    @ConstructiveGeoSpace.left _ constructiveRealGeoSpace a b c ↔
      @ConstructiveGeoSpace.left _ euclideanGeoSpace
        (crPointToEuc a) (crPointToEuc b) (crPointToEuc c) := by
  change crGt (crDet a b c) crZero ↔ _
  rw [crGt_iff_toReal_gt, crZero_toReal]
  simp only [crDet, ConstructiveReal.toReal_ofReal]
  rfl

private lemma cr_ptApart_iff (a b : ConstructiveReal × ConstructiveReal) :
    @ptApart _ constructiveRealGeoSpace a b ↔
      @ptApart _ euclideanGeoSpace (crPointToEuc a) (crPointToEuc b) :=
  cr_segGt_iff a b a a

private lemma cr_segGe_iff (a b c d : ConstructiveReal × ConstructiveReal) :
    @segGe _ constructiveRealGeoSpace a b c d ↔
      @segGe _ euclideanGeoSpace
        (crPointToEuc a) (crPointToEuc b) (crPointToEuc c) (crPointToEuc d) :=
  not_congr (cr_segGt_iff c d a b)

private lemma cr_segCong_iff (a b c d : ConstructiveReal × ConstructiveReal) :
    @segCong _ constructiveRealGeoSpace a b c d ↔
      @segCong _ euclideanGeoSpace
        (crPointToEuc a) (crPointToEuc b) (crPointToEuc c) (crPointToEuc d) :=
  not_congr (or_congr (cr_segGt_iff a b c d) (cr_segGt_iff c d a b))

private lemma cr_ptSegApart_iff (a b c : ConstructiveReal × ConstructiveReal) :
    @ptSegApart _ constructiveRealGeoSpace a b c ↔
      @ptSegApart _ euclideanGeoSpace (crPointToEuc a) (crPointToEuc b) (crPointToEuc c) :=
  or_congr (cr_left_iff a b c) (cr_left_iff a c b)

private lemma cr_col_iff (a b c : ConstructiveReal × ConstructiveReal) :
    @col _ constructiveRealGeoSpace a b c ↔
      @col _ euclideanGeoSpace (crPointToEuc a) (crPointToEuc b) (crPointToEuc c) :=
  not_congr (cr_ptSegApart_iff a b c)

private lemma cr_bet_iff (a b c : ConstructiveReal × ConstructiveReal) :
    @bet _ constructiveRealGeoSpace a b c ↔
      @bet _ euclideanGeoSpace (crPointToEuc a) (crPointToEuc b) (crPointToEuc c) :=
  and_congr (cr_col_iff a b c) (and_congr (cr_segGe_iff a c a b) (cr_segGe_iff a c b c))

/-- Soundness of all 18 constructive geometry axioms (`U1`–`U13`, `C1`–`C5`) on the Bickford
constructive real plane `ConstructiveReal × ConstructiveReal` (`main.tex`, Section 6). -/
noncomputable instance constructiveRealPlaneModel :
    ConstructiveEuclideanPlane (ConstructiveReal × ConstructiveReal) where
  toConstructiveGeoSpace := constructiveRealGeoSpace
  axU1 a b c := by
    exact (cr_segGe_iff b c a a).2
      (euclideanPlaneModel.axU1 (crPointToEuc a) (crPointToEuc b) (crPointToEuc c))
  axU2 a b c d h := by
    exact (cr_segGe_iff a b c d).2
      (euclideanPlaneModel.axU2 _ _ _ _ ((cr_segGt_iff a b c d).1 h))
  axU3 a b c h := by
    exact (cr_ptApart_iff b c).2
      (euclideanPlaneModel.axU3 _ _ _ ((cr_segGt_iff b a a c).1 h))
  axU4 a b c d e f h1 h2 := by
    exact (cr_segGt_iff a b e f).2
      (euclideanPlaneModel.axU4 _ _ _ _ _ _ ((cr_segGt_iff a b c d).1 h1)
        ((cr_segGe_iff c d e f).1 h2))
  axU5 a b c d e f h1 h2 := by
    exact (cr_segGt_iff a b e f).2
      (euclideanPlaneModel.axU5 _ _ _ _ _ _ ((cr_segGe_iff a b c d).1 h1)
        ((cr_segGt_iff c d e f).1 h2))
  axU6 a b c h1 h2 := by
    exact (cr_segGt_iff a c a b).2
      (euclideanPlaneModel.axU6 _ _ _ ((cr_bet_iff a b c).1 h1) ((cr_ptApart_iff b c).1 h2))
  axU7 a b c h := by
    exact (cr_left_iff b c a).2
      (euclideanPlaneModel.axU7 _ _ _ ((cr_left_iff a b c).1 h))
  axU8 a b c h := by
    exact (cr_ptApart_iff b c).2
      (euclideanPlaneModel.axU8 _ _ _ ((cr_left_iff a b c).1 h))
  axU9 a b c d h1 h2 := by
    exact (cr_bet_iff a b c).2
      (euclideanPlaneModel.axU9 _ _ _ _ ((cr_bet_iff a b d).1 h1) ((cr_bet_iff b c d).1 h2))
  axU10 a b c d w x y z hab h1 h2 h3 h4 h5 h6 := by
    exact (cr_segCong_iff c d y z).2
      (euclideanPlaneModel.axU10 _ _ _ _ _ _ _ _ ((cr_ptApart_iff a b).1 hab)
        ((cr_bet_iff a b c).1 h1) ((cr_bet_iff w x y).1 h2)
        ((cr_segCong_iff a b w x).1 h3) ((cr_segCong_iff b c x y).1 h4)
        ((cr_segCong_iff a d w z).1 h5) ((cr_segCong_iff b d x z).1 h6))
  axU11 a b c x y h1 h2 h3 h4 := by
    exact (cr_col_iff a b c).2
      (euclideanPlaneModel.axU11 _ _ _ _ _ ((cr_segCong_iff a x a y).1 h1)
        ((cr_segCong_iff b x b y).1 h2) ((cr_segCong_iff c x c y).1 h3)
        ((cr_ptApart_iff x y).1 h4))
  axU12 a b x y z h1 h2 h3 := by
    exact (cr_left_iff z a b).2
      (euclideanPlaneModel.axU12 _ _ _ _ _ ((cr_left_iff x a b).1 h1)
        ((cr_left_iff y a b).1 h2) ((cr_bet_iff x z y).1 h3))
  axU13 a b c y h1 h2 h3 := by
    exact (cr_ptSegApart_iff y b c).2
      (euclideanPlaneModel.axU13 _ _ _ _ ((cr_ptSegApart_iff a b c).1 h1)
        ((cr_ptApart_iff y b).1 h2) ((cr_col_iff y a b).1 h3))
  axC1 a b c h := by
    exact (euclideanPlaneModel.axC1 (crPointToEuc a) (crPointToEuc b) (crPointToEuc c)
      ((cr_ptApart_iff a b).1 h)).imp (cr_ptApart_iff a c).2 (cr_ptApart_iff b c).2
  axC2 a b u v h1 h2 := by
    obtain ⟨x, hx1, hx2⟩ := euclideanPlaneModel.axC2 (crPointToEuc a) (crPointToEuc b)
      (crPointToEuc u) (crPointToEuc v) ((cr_left_iff u a b).1 h1) ((cr_left_iff v b a).1 h2)
    refine ⟨eucToCrPoint x, ?_, ?_⟩
    · rw [cr_col_iff, crPointToEuc_eucToCrPoint]; exact hx1
    · rw [cr_bet_iff, crPointToEuc_eucToCrPoint]; exact hx2
  axC3 := by
    obtain ⟨a, b, hab⟩ := euclideanPlaneModel.axC3
    refine ⟨eucToCrPoint a, eucToCrPoint b, ?_⟩
    rw [cr_ptApart_iff, crPointToEuc_eucToCrPoint, crPointToEuc_eucToCrPoint]
    exact hab
  axC4 a b c d hab hbet := by
    obtain ⟨u, h1, h2, h3⟩ := euclideanPlaneModel.axC4 (crPointToEuc a) (crPointToEuc b)
      (crPointToEuc c) (crPointToEuc d) ((cr_ptApart_iff a b).1 hab) ((cr_bet_iff c b d).1 hbet)
    refine ⟨eucToCrPoint u, ?_, ?_, ?_⟩
    · rw [cr_segCong_iff, crPointToEuc_eucToCrPoint]; exact h1
    · rw [cr_bet_iff, crPointToEuc_eucToCrPoint]; exact h2
    · intro hbd
      rw [cr_ptApart_iff, crPointToEuc_eucToCrPoint]
      exact h3 ((cr_ptApart_iff b d).1 hbd)
  axC5 a b c d hac hcirc := by
    obtain ⟨p, q, h1, h2, h3, h4⟩ := hcirc
    obtain ⟨z, hz1, hz2, hz3⟩ := euclideanPlaneModel.axC5 (crPointToEuc a) (crPointToEuc b)
      (crPointToEuc c) (crPointToEuc d) ((cr_ptApart_iff a c).1 hac)
      ⟨crPointToEuc p, crPointToEuc q,
        (cr_segCong_iff a b a p).1 h1, (cr_segGt_iff c d c p).1 h2,
        (cr_segCong_iff c d c q).1 h3, (cr_segGt_iff a b a q).1 h4⟩
    refine ⟨eucToCrPoint z, ?_, ?_, ?_⟩
    · rw [cr_segCong_iff, crPointToEuc_eucToCrPoint]; exact hz1
    · rw [cr_segCong_iff, crPointToEuc_eucToCrPoint]; exact hz2
    · rw [cr_left_iff, crPointToEuc_eucToCrPoint]; exact hz3

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

private lemma dist_mkEuc2_eq (x₁ y₁ x₂ y₂ r : ℝ) (hr : 0 ≤ r)
    (hsq : (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 = r ^ 2) :
    dist (mkEuc2 x₁ y₁) (mkEuc2 x₂ y₂) = r := by
  have h : dist (mkEuc2 x₁ y₁) (mkEuc2 x₂ y₂) ^ 2 = r ^ 2 := by
    rw [euc2_dist_sq]
    simp only [mkEuc2_zero, mkEuc2_one]
    exact hsq
  nlinarith [dist_nonneg (x := mkEuc2 x₁ y₁) (y := mkEuc2 x₂ y₂)]

/-- Joint non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` (with `euclideanPlaneModel`): the
5-5-6 isosceles triangle `a = (-3, 0)`, `b = (0, 4)`, `c = (3, 0)` with internal angle bisector
feet `x = (-15/11, 24/11)` and `y = (15/11, 24/11)` satisfies every hypothesis of both
`steiner_lehmus` and `parallelogram_exists`. -/
theorem steiner_lehmus_witness :
    ∃ a b c x y : EuclideanSpace ℝ (Fin 2),
      ptSegApart a b c ∧ sbet a x b ∧ sbet c y b ∧
      segCong a y c x ∧ angleCong x a y c a y ∧ angleCong y c x a c x ∧
      segCong a b c b := by
  set a : EuclideanSpace ℝ (Fin 2) := mkEuc2 (-3) 0
  set b : EuclideanSpace ℝ (Fin 2) := mkEuc2 0 4
  set c : EuclideanSpace ℝ (Fin 2) := mkEuc2 3 0
  set x : EuclideanSpace ℝ (Fin 2) := mkEuc2 (-15 / 11) (24 / 11)
  set y : EuclideanSpace ℝ (Fin 2) := mkEuc2 (15 / 11) (24 / 11)
  have hnc : ptSegApart a b c := by
    rw [euc2_ptSegApart_iff, coordMatrix_det]
    simp only [a, b, c, mkEuc2_zero, mkEuc2_one]
    norm_num
  have hbet_axb : bet a x b := by
    rw [euc2_bet_iff]
    refine ⟨6 / 11, by norm_num, by norm_num, euc2_ext ?_ ?_⟩ <;>
    · simp only [a, b, x, mkEuc2_zero, mkEuc2_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
  have hbet_cyb : bet c y b := by
    rw [euc2_bet_iff]
    refine ⟨6 / 11, by norm_num, by norm_num, euc2_ext ?_ ?_⟩ <;>
    · simp only [c, b, y, mkEuc2_zero, mkEuc2_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      norm_num
  have hne_ax : a ≠ x := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [a, x, mkEuc2_zero] at h0; norm_num at h0
  have hne_xb : x ≠ b := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [x, b, mkEuc2_zero] at h0; norm_num at h0
  have hne_cy : c ≠ y := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [c, y, mkEuc2_zero] at h0; norm_num at h0
  have hne_yb : y ≠ b := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [y, b, mkEuc2_zero] at h0; norm_num at h0
  have hne_ay : a ≠ y := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [a, y, mkEuc2_zero] at h0; norm_num at h0
  have hne_cx : c ≠ x := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [c, x, mkEuc2_zero] at h0; norm_num at h0
  have hne_ac : a ≠ c := fun h ↦ by
    have h0 := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h
    simp only [a, c, mkEuc2_zero] at h0; norm_num at h0
  have hx : sbet a x b :=
    ⟨hbet_axb, (euc2_ptApart_iff a x).2 hne_ax, (euc2_ptApart_iff x b).2 hne_xb⟩
  have hy : sbet c y b :=
    ⟨hbet_cyb, (euc2_ptApart_iff c y).2 hne_cy, (euc2_ptApart_iff y b).2 hne_yb⟩
  have hay_cx : segCong a y c x := by
    rw [euc2_segCong_iff]
    have hsq : dist a y ^ 2 = dist c x ^ 2 := by
      rw [euc2_dist_sq, euc2_dist_sq]
      simp only [a, c, x, y, mkEuc2_zero, mkEuc2_one]
      norm_num
    nlinarith [dist_nonneg (x := a) (y := y), dist_nonneg (x := c) (y := x)]
  have hbisA : angleCong x a y c a y := by
    set a' : EuclideanSpace ℝ (Fin 2) := mkEuc2 (3 / 5) (24 / 5)
    refine ⟨(euc2_ptApart_iff x a).2 hne_ax.symm, (euc2_ptApart_iff a y).2 hne_ay,
      (euc2_ptApart_iff c a).2 hne_ac.symm, (euc2_ptApart_iff a y).2 hne_ay,
      a', y, c, y, ?_, bet_self_right a y, bet_self_right a c, bet_self_right a y,
      ?_, segCong_refl a y, ?_⟩
    · rw [euc2_bet_iff]
      refine ⟨5 / 11, by norm_num, by norm_num, euc2_ext ?_ ?_⟩ <;>
      · simp only [a, x, a', mkEuc2_zero, mkEuc2_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        norm_num
    · rw [euc2_segCong_iff]
      rw [dist_mkEuc2_eq (-3) 0 (3 / 5) (24 / 5) 6 (by norm_num) (by norm_num),
        dist_mkEuc2_eq (-3) 0 3 0 6 (by norm_num) (by norm_num)]
    · rw [euc2_segCong_iff]
      rw [dist_mkEuc2_eq (3 / 5) (24 / 5) (15 / 11) (24 / 11) (30 / 11) (by norm_num) (by norm_num),
        dist_mkEuc2_eq 3 0 (15 / 11) (24 / 11) (30 / 11) (by norm_num) (by norm_num)]
  have hbisC : angleCong y c x a c x := by
    set c' : EuclideanSpace ℝ (Fin 2) := mkEuc2 (-3 / 5) (24 / 5)
    refine ⟨(euc2_ptApart_iff y c).2 hne_cy.symm, (euc2_ptApart_iff c x).2 hne_cx,
      (euc2_ptApart_iff a c).2 hne_ac, (euc2_ptApart_iff c x).2 hne_cx,
      c', x, a, x, ?_, bet_self_right c x, bet_self_right c a, bet_self_right c x,
      ?_, segCong_refl c x, ?_⟩
    · rw [euc2_bet_iff]
      refine ⟨5 / 11, by norm_num, by norm_num, euc2_ext ?_ ?_⟩ <;>
      · simp only [c, y, c', mkEuc2_zero, mkEuc2_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        norm_num
    · rw [euc2_segCong_iff]
      rw [dist_mkEuc2_eq 3 0 (-3 / 5) (24 / 5) 6 (by norm_num) (by norm_num),
        dist_mkEuc2_eq 3 0 (-3) 0 6 (by norm_num) (by norm_num)]
    · rw [euc2_segCong_iff]
      rw [dist_mkEuc2_eq (-3 / 5) (24 / 5) (-15 / 11) (24 / 11) (30 / 11)
            (by norm_num) (by norm_num),
        dist_mkEuc2_eq (-3) 0 (-15 / 11) (24 / 11) (30 / 11) (by norm_num) (by norm_num)]
  exact ⟨a, b, c, x, y, hnc, hx, hy, hay_cx, hbisA, hbisC,
    steiner_lehmus a b c x y hnc hx hy hay_cx hbisA hbisC⟩

/-- Nontriviality witness on `EuclideanSpace ℝ (Fin 2)`: the 3-4-5 right triangle
`a = (0, 0)`, `b = (3, 0)`, `c = (0, 4)` is non-degenerate (`a # bc`) yet fails `ab ≅ cb`. -/
theorem steiner_lehmus_conclusion_nontrivial :
    ∃ a b c : EuclideanSpace ℝ (Fin 2), ptSegApart a b c ∧ ¬segCong a b c b := by
  refine ⟨mkEuc2 0 0, mkEuc2 3 0, mkEuc2 0 4, ?_, ?_⟩
  · rw [euc2_ptSegApart_iff, coordMatrix_det]
    simp only [mkEuc2_zero, mkEuc2_one]
    norm_num
  · rw [euc2_segCong_iff]
    rw [dist_mkEuc2_eq 0 0 3 0 3 (by norm_num) (by norm_num),
      dist_mkEuc2_eq 0 4 3 0 5 (by norm_num) (by norm_num)]
    norm_num

end Papers.arxiv_2112_11182

end
