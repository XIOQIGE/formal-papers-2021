module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenshan Bi, Zhen-Feng Cai, Kit Ian Kou,
   "Biquaternion Z Transform", arXiv:2108.02975, https://arxiv.org/abs/2108.02975. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2108_02975.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Operational Properties and Convolution of the Biquaternion Z Transform

This module formalizes the first part of Section 3 of Wenshan Bi, Zhen-Feng Cai, and Kit Ian Kou,
*Biquaternion Z Transform* (`arXiv:2108.02975v1`, `elsarticle-Z-0130.tex`, lines 380–549:
Theorem 3.1, Theorem 3.2, and Table 1) under standard Lean axioms, building on
`Papers.arxiv_2108_02975.Preliminaries`.

## Main declarations

* `Papers.arxiv_2108_02975.biquatZTransform_left_linear`,
  `Papers.arxiv_2108_02975.biquatZTransform_mul_left`,
  `Papers.arxiv_2108_02975.biquatZTransform_add`,
  `Papers.arxiv_2108_02975.biquatZTransform_sub`,
  `Papers.arxiv_2108_02975.biquatZTransform_smul_complex`: unconditional left `ℍ[ℂ]`-linearity,
  additivity, and complex scalar homogeneity of `biquatZTransform`.
* `Papers.arxiv_2108_02975.right_linear_counterexample`,
  `Papers.arxiv_2108_02975.exists_right_linear_counterexample`,
  `Papers.arxiv_2108_02975.biquatZTransform_right_linear`,
  `Papers.arxiv_2108_02975.biquatZTransform_two_sided_linear`,
  `Papers.arxiv_2108_02975.biquatZTransform_right_linear_complex`,
  `Papers.arxiv_2108_02975.biquatZTransform_two_sided_linear_complex`: counterexample to
  unrestricted right linearity at non-commuting biquaternion evaluation points, sharp commuting
  right and two-sided linearity on `ℍ[ℂ]`, and unconditional right and two-sided linearity at
  complex evaluation points `x : ℂ`.
* `Papers.arxiv_2108_02975.biquatZTransform_pow_scale`,
  `Papers.arxiv_2108_02975.biquatZTransform_pow_scale_complex`,
  `Papers.arxiv_2108_02975.biquatZTransform_pow_scale_toComplex`: right `q ^ n`-scaling under
  `IsUnit q` and `Commute q x`, together with complex and real-quaternion exterior-domain
  specializations.
* `Papers.arxiv_2108_02975.biquatZConvergesAt_shift_add_iff`,
  `Papers.arxiv_2108_02975.biquatZTransform_shift_add_factored`,
  `Papers.arxiv_2108_02975.biquatZTransform_shift_add`,
  `Papers.arxiv_2108_02975.biquatZTransform_shift_one`,
  `Papers.arxiv_2108_02975.biquatZTransform_shift_two`: forward index-shifting rules (Shifting I)
  in factored, expanded, first-order, and second-order forms.
* `Papers.arxiv_2108_02975.causalShift`,
  `Papers.arxiv_2108_02975.biquatZConvergesAt_causalShift_iff`,
  `Papers.arxiv_2108_02975.biquatZTransform_causalShift`: causal right-shift (delay) operator and
  backward index-shifting rule (Shifting II).
* `Papers.arxiv_2108_02975.nonneg_of_biquatZConvergesAt_exterior`,
  `Papers.arxiv_2108_02975.summable_norm_of_biquatZConvergesAt_exterior`,
  `Papers.arxiv_2108_02975.hasDerivAt_biquatZTransform_complex`,
  `Papers.arxiv_2108_02975.biquatZTransform_mul_nat_eq_neg_mul_deriv`: absolute convergence,
  complex differentiability on exterior regions `σ_f < ‖x‖`, and the `n`-scaling differentiation
  formula `𝒳[n f_n](x) = -x (d/dx) 𝒳[f](x)`.
* `Papers.arxiv_2108_02975.biquatConv`,
  `Papers.arxiv_2108_02975.biquatConv_eq_sum_right`,
  `Papers.arxiv_2108_02975.biquatZTransform_biquatConv_of_summable_norm`,
  `Papers.arxiv_2108_02975.biquatZTransform_biquatConv`: unilateral Cauchy convolution of
  biquaternion sequences and its Z-transform product formula at complex evaluation points.

## Source correspondence

* Section 3, Theorem 3.1 (I) (`\label{th1}`, Eqs. (18)–(20) `\label{linear1}`–`\label{linear3}`,
  lines 392–411, and Table 1 `\label{table:p1}` rows 1–3 on lines 533–537):
  `biquatZTransform_left_linear`, `biquatZTransform_left_linear_exterior`,
  `right_linear_counterexample`, `biquatZTransform_right_linear`,
  `biquatZTransform_two_sided_linear`, `biquatZTransform_right_linear_complex`,
  `biquatZTransform_two_sided_linear_complex`, `biquatZTransform_right_linear_exterior`,
  `biquatZTransform_two_sided_linear_exterior`.
* Section 3, Theorem 3.1 (II) (Eq. (21), lines 412–415, and Table 1 row 4 on line 538):
  `biquatZTransform_pow_scale`, `biquatZTransform_pow_scale_complex`,
  `biquatZTransform_pow_scale_toComplex`.
* Section 3, Theorem 3.1 (III) (Eq. (22) `\label{th3}`, lines 416–424, and Table 1 row 6 on
  line 540): `biquatZConvergesAt_shift_add_iff`, `biquatZTransform_shift_add_factored`,
  `biquatZTransform_shift_add`, `biquatZTransform_shift_one`, `biquatZTransform_shift_two`.
* Section 3, Theorem 3.1 (IV) (line 425 and Table 1 row 7 on line 541): `causalShift`,
  `biquatZConvergesAt_causalShift_iff`, `biquatZTransform_causalShift`.
* Section 3, Theorem 3.1 (V) (Eq. (23) `\label{33}`, lines 426–430, and Table 1 row 5 on line 539):
  `summable_norm_of_biquatZConvergesAt_exterior`, `hasDerivAt_biquatZTransform_complex`,
  `biquatZTransform_mul_nat_eq_neg_mul_deriv`.
* Section 3, Theorem 3.2 (Eqs. (27)–(28) `\label{convolution}`, lines 489–525, and Table 1 row 8 on
  line 542): `biquatConv`, `biquatConv_eq_sum_right`,
  `biquatZTransform_biquatConv_of_summable_norm`, `biquatZTransform_biquatConv`.

## Formalization Notes

* Section 3, Theorem 3.1 (I), Eqs. (19)–(20) (`\label{linear2}`, lines 400–411)
  and Table 1 rows 2–3 (lines 534–537) in `arXiv:2108.02975v1`: right multiplication of a sequence
  `f` by a biquaternion constant `c` inserts `c` between `f n` and `x⁻ⁿ`, yielding the general term
  `(f n * c) * x⁻ⁿ`, whereas `(𝒳[f](x)) * c` has general term `(f n * x⁻ⁿ) * c`. When `c` and `x`
  do not commute in `ℍ[ℂ]`, these differ: for `f₁ = 1` (and `f_n = 0` for `n ≠ 1`), `c₁ = i`, and
  `x = 2 j`, both Z-transform series converge everywhere on `(ℍ[ℂ])ˣ`, yet
  `𝒳[f c₁](x) = -2⁻¹ k ≠ 2⁻¹ k = 𝒳[f](x) c₁` (`right_linear_counterexample`,
  `exists_right_linear_counterexample`). Adding `Commute c₁ x` and `Commute c₂ x` restores right
  and two-sided linearity on `ℍ[ℂ]` (`biquatZTransform_right_linear`,
  `biquatZTransform_two_sided_linear`); in particular, both hold without extra hypotheses whenever
  `x : ℂ` is complex (`biquatZTransform_right_linear_complex`,
  `biquatZTransform_two_sided_linear_complex`). Note also a minor typographical transposition
  `\mathcal{X}[\mathbf{g}]\mathbf{c}_2(\mathbf{x})` in Eq. (20) (`\label{linear3}`, line 409),
  intended as `\mathcal{X}[\mathbf{g}](\mathbf{x})\mathbf{c}_2` as printed in Table 1 row 3.
-/

public section

open Filter Topology Finset
open scoped Quaternion

namespace Papers.arxiv_2108_02975

/-! ### 1. Private Series and Algebraic Helpers -/

private theorem summable_mul_right_iff_of_isUnit {g : ℕ → ℍ[ℂ]} {u : ℍ[ℂ]} (hu : IsUnit u) :
    Summable (fun n : ℕ ↦ g n * u) ↔ Summable g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.mul_right u⟩
  exact (h.mul_right (biquatInv u)).congr fun n ↦ by rw [mul_assoc, mul_biquatInv hu, mul_one]

private theorem zTerm_coe_complex (f : ℕ → ℍ[ℂ]) (z : ℂ) (n : ℕ) :
    f n * biquatInv (z : ℍ[ℂ]) ^ n = (z⁻¹ ^ n) • f n := by
  rw [biquatInv_coe_complex, ← Quaternion.coe_pow, Quaternion.mul_coe_eq_smul]

private theorem norm_zTerm_coe_complex (f : ℕ → ℍ[ℂ]) (z : ℂ) (n : ℕ) :
    ‖f n * biquatInv (z : ℍ[ℂ]) ^ n‖ = ‖z‖⁻¹ ^ n * ‖f n‖ := by
  rw [zTerm_coe_complex, norm_smul, norm_pow, norm_inv]

private theorem isUnit_coe_complex_of_ne_zero {z : ℂ} (hz : z ≠ 0) : IsUnit (z : ℍ[ℂ]) := by
  rw [Quaternion.isUnit_iff_normSq_ne_zero, Quaternion.normSq_coe]
  exact pow_ne_zero 2 hz

/-! ### 2. Left, Right, and Two-Sided Linearity & Right-Linearity Counterexample -/

/-- The zero sequence `0 : ℕ → ℍ[ℂ]` has convergent Z transform at every invertible `x : ℍ[ℂ]`. -/
theorem biquatZConvergesAt_zero {x : ℍ[ℂ]} (hx : IsUnit x) :
    BiquatZConvergesAt 0 x := by
  rw [biquatZConvergesAt_iff]
  exact ⟨hx, by simpa only [Pi.zero_apply, zero_mul] using summable_zero⟩

/-- The Z transform of the identically zero sequence vanishes at every `x : ℍ[ℂ]`. -/
@[simp, grind =] theorem biquatZTransform_zero (x : ℍ[ℂ]) :
    biquatZTransform 0 x = 0 := by
  simp [biquatZTransform_def]

/-- Convergence of `biquatZTransform` is preserved under pointwise negation. -/
theorem biquatZConvergesAt_neg_iff {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} :
    BiquatZConvergesAt (fun n ↦ -f n) x ↔ BiquatZConvergesAt f x := by
  rw [biquatZConvergesAt_iff, biquatZConvergesAt_iff]
  simp_rw [neg_mul]
  rw [summable_neg_iff]

/-- Convergence of `biquatZTransform` is preserved under function negation `-f`. -/
@[grind =] theorem biquatZConvergesAt_neg {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} :
    BiquatZConvergesAt (-f) x ↔ BiquatZConvergesAt f x :=
  biquatZConvergesAt_neg_iff

/-- Pointwise negation commutes unconditionally with `biquatZTransform`. -/
theorem biquatZTransform_neg (f : ℕ → ℍ[ℂ]) (x : ℍ[ℂ]) :
    biquatZTransform (fun n ↦ -f n) x = -biquatZTransform f x := by
  rw [biquatZTransform_def, biquatZTransform_def]
  simp_rw [neg_mul]
  exact tsum_neg

/-- Additivity of the biquaternion Z transform on sequences converging at `x : ℍ[ℂ]`. -/
theorem biquatZTransform_add {f g : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) (hg : BiquatZConvergesAt g x) :
    BiquatZConvergesAt (fun n ↦ f n + g n) x ∧
      biquatZTransform (fun n ↦ f n + g n) x =
        biquatZTransform f x + biquatZTransform g x := by
  have hterm :
      (fun n : ℕ ↦ (f n + g n) * biquatInv x ^ n) =
        fun n : ℕ ↦ f n * biquatInv x ^ n + g n * biquatInv x ^ n :=
    funext fun n ↦ add_mul (f n) (g n) (biquatInv x ^ n)
  have hsum : HasSum (fun n : ℕ ↦ (f n + g n) * biquatInv x ^ n)
      (biquatZTransform f x + biquatZTransform g x) := by
    rw [hterm]
    exact hf.hasSum.add hg.hasSum
  exact ⟨(biquatZConvergesAt_iff.mpr ⟨hf.isUnit, hsum.summable⟩),
    by rw [biquatZTransform_def, hsum.tsum_eq]⟩

/-- Subtractivity of the biquaternion Z transform on sequences converging at `x : ℍ[ℂ]`. -/
theorem biquatZTransform_sub {f g : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) (hg : BiquatZConvergesAt g x) :
    BiquatZConvergesAt (fun n ↦ f n - g n) x ∧
      biquatZTransform (fun n ↦ f n - g n) x =
        biquatZTransform f x - biquatZTransform g x := by
  have hterm :
      (fun n : ℕ ↦ (f n - g n) * biquatInv x ^ n) =
        fun n : ℕ ↦ f n * biquatInv x ^ n - g n * biquatInv x ^ n :=
    funext fun n ↦ sub_mul (f n) (g n) (biquatInv x ^ n)
  have hsum : HasSum (fun n : ℕ ↦ (f n - g n) * biquatInv x ^ n)
      (biquatZTransform f x - biquatZTransform g x) := by
    rw [hterm]
    exact hf.hasSum.sub hg.hasSum
  exact ⟨biquatZConvergesAt_iff.mpr ⟨hf.isUnit, hsum.summable⟩,
    by rw [biquatZTransform_def, hsum.tsum_eq]⟩

/-- Left `ℍ[ℂ]`-homogeneity of the biquaternion Z transform: no commutativity assumption between
`c` and `x` is required because `(c * f n) * x⁻ⁿ = c * (f n * x⁻ⁿ)` by associativity. -/
theorem biquatZTransform_mul_left (c : ℍ[ℂ]) {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) :
    BiquatZConvergesAt (fun n ↦ c * f n) x ∧
      biquatZTransform (fun n ↦ c * f n) x = c * biquatZTransform f x := by
  have hterm :
      (fun n : ℕ ↦ (c * f n) * biquatInv x ^ n) =
        fun n : ℕ ↦ c * (f n * biquatInv x ^ n) :=
    funext fun n ↦ mul_assoc c (f n) (biquatInv x ^ n)
  have hsum : HasSum (fun n : ℕ ↦ (c * f n) * biquatInv x ^ n)
      (c * biquatZTransform f x) := by
    rw [hterm]
    exact hf.hasSum.mul_left c
  exact ⟨biquatZConvergesAt_iff.mpr ⟨hf.isUnit, hsum.summable⟩,
    by rw [biquatZTransform_def, hsum.tsum_eq]⟩

/-- Complex scalar multiplication preserves `BiquatZConvergesAt`. -/
theorem biquatZConvergesAt_smul_complex (c : ℂ) {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) :
    BiquatZConvergesAt (fun n ↦ c • f n) x := by
  have h := (biquatZTransform_mul_left (c : ℍ[ℂ]) hf).1
  simpa only [Quaternion.coe_mul_eq_smul] using h

/-- Complex scalar multiplication commutes unconditionally with `biquatZTransform`. -/
theorem biquatZTransform_smul_complex (c : ℂ) (f : ℕ → ℍ[ℂ]) (x : ℍ[ℂ]) :
    biquatZTransform (fun n ↦ c • f n) x = c • biquatZTransform f x := by
  rw [biquatZTransform_def, biquatZTransform_def]
  simp_rw [smul_mul_assoc]
  exact tsum_const_smul'' c

/-- Full left `ℍ[ℂ]`-linearity of the biquaternion Z transform: for all `c₁, c₂ : ℍ[ℂ]` and
convergent sequences `f, g` at `x`, `𝒳[c₁ f + c₂ g](x) = c₁ 𝒳[f](x) + c₂ 𝒳[g](x)`. -/
theorem biquatZTransform_left_linear (c₁ c₂ : ℍ[ℂ]) {f g : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) (hg : BiquatZConvergesAt g x) :
    BiquatZConvergesAt (fun n ↦ c₁ * f n + c₂ * g n) x ∧
      biquatZTransform (fun n ↦ c₁ * f n + c₂ * g n) x =
        c₁ * biquatZTransform f x + c₂ * biquatZTransform g x := by
  obtain ⟨hf', hzf⟩ := biquatZTransform_mul_left c₁ hf
  obtain ⟨hg', hzg⟩ := biquatZTransform_mul_left c₂ hg
  obtain ⟨hadd, hzadd⟩ := biquatZTransform_add hf' hg'
  exact ⟨hadd, by rw [hzadd, hzf, hzg]⟩

/-- Exterior-region specialization of left `ℍ[ℂ]`-linearity for complex evaluation points
`x : ℂ` satisfying `max σ_f σ_g < ‖x‖`. -/
theorem biquatZTransform_left_linear_exterior (c₁ c₂ : ℍ[ℂ]) {f g : ℕ → ℍ[ℂ]} {σ_f σ_g : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    (hg : ∀ z : ℂ, σ_g < ‖z‖ → BiquatZConvergesAt g (z : ℍ[ℂ]))
    {x : ℂ} (hx : max σ_f σ_g < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ c₁ * f n + c₂ * g n) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ c₁ * f n + c₂ * g n) (x : ℍ[ℂ]) =
        c₁ * biquatZTransform f (x : ℍ[ℂ]) + c₂ * biquatZTransform g (x : ℍ[ℂ]) :=
  biquatZTransform_left_linear c₁ c₂
    (hf x ((le_max_left σ_f σ_g).trans_lt hx))
    (hg x ((le_max_right σ_f σ_g).trans_lt hx))

/-- Explicit counterexample to unrestricted right `ℍ[ℂ]`-linearity of `biquatZTransform`: for the
finite-support sequence `f n = if n = 1 then 1 else 0` (which converges at every unit in `ℍ[ℂ]`),
constant `c₁ = biquatI`, and invertible evaluation point `x = (2 : ℂ) • biquatJ` (`‖x‖ = 2`),
`𝒳[f c₁](x) = -(2⁻¹ • biquatK)` whereas `𝒳[f](x) * c₁ = 2⁻¹ • biquatK`. -/
theorem right_linear_counterexample :
    let f : ℕ → ℍ[ℂ] := fun n ↦ if n = 1 then 1 else 0
    let c₁ : ℍ[ℂ] := biquatI
    let x : ℍ[ℂ] := (2 : ℂ) • biquatJ
    (∀ y : ℍ[ℂ], IsUnit y → BiquatZConvergesAt f y) ∧
      IsUnit x ∧ gurlebeckModulus x = 2 ∧ ‖x‖ = 2 ∧
      BiquatZConvergesAt f x ∧ BiquatZConvergesAt (fun n ↦ f n * c₁) x ∧
      biquatZTransform (fun n ↦ f n * c₁) x = -((2⁻¹ : ℂ) • biquatK) ∧
      biquatZTransform f x * c₁ = (2⁻¹ : ℂ) • biquatK ∧
      biquatZTransform (fun n ↦ f n * c₁) x ≠ biquatZTransform f x * c₁ := by
  dsimp only
  let f : ℕ → ℍ[ℂ] := fun n ↦ if n = 1 then 1 else 0
  let c₁ : ℍ[ℂ] := biquatI
  let x : ℍ[ℂ] := (2 : ℂ) • biquatJ
  have hmod : gurlebeckModulus x = 2 := by
    have hj : gurlebeckModulus biquatJ = 1 := by
      rw [← toComplex_basisJ_eq_biquatJ, gurlebeckModulus_toComplex, ← norm_toComplex,
        toComplex_basisJ_eq_biquatJ, norm_biquatJ]
    rw [gurlebeckModulus_smul, Complex.norm_ofNat, hj, mul_one]
  have hnorm : ‖x‖ = 2 := by
    rw [norm_smul, Complex.norm_ofNat, norm_biquatJ, mul_one]
  have hx : IsUnit x := isUnit_iff_gurlebeckModulus_pos.mpr (by linarith)
  have hx_inv : biquatInv x = -((2⁻¹ : ℂ) • biquatJ) := by
    have hmul : x * (-((2⁻¹ : ℂ) • biquatJ)) = 1 := by
      simp only [x, mul_neg, smul_mul_smul_comm, ← sq, biquatJ_sq]
      norm_num
    rw [← mul_one (biquatInv x), ← hmul, ← mul_assoc, biquatInv_mul hx, one_mul]
  have hf_all : ∀ y : ℍ[ℂ], IsUnit y → BiquatZConvergesAt f y := fun y hy ↦ by
    rw [biquatZConvergesAt_iff]
    refine ⟨hy, summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_⟩
    have hn1 : n ≠ 1 := by simpa using hn
    simp [f, hn1]
  have hconv_f : BiquatZConvergesAt f x := hf_all x hx
  have hconv_fc : BiquatZConvergesAt (fun n ↦ f n * c₁) x := by
    rw [biquatZConvergesAt_iff]
    refine ⟨hx, summable_of_ne_finset_zero (s := {1}) fun n hn ↦ ?_⟩
    have hn1 : n ≠ 1 := by simpa using hn
    simp [f, hn1]
  have hzf : biquatZTransform f x = -((2⁻¹ : ℂ) • biquatJ) := by
    rw [biquatZTransform_def, tsum_eq_single 1]
    · simp [f, hx_inv]
    · intro n hn; simp [f, hn]
  have hzfc : biquatZTransform (fun n ↦ f n * c₁) x = -((2⁻¹ : ℂ) • biquatK) := by
    rw [biquatZTransform_def, tsum_eq_single 1]
    · simp [f, c₁, hx_inv, biquatI_mul_biquatJ]
    · intro n hn; simp [f, hn]
  have hz_rhs : biquatZTransform f x * c₁ = (2⁻¹ : ℂ) • biquatK := by
    rw [hzf]
    simp [c₁, biquatJ_mul_biquatI]
  have hne : biquatZTransform (fun n ↦ f n * c₁) x ≠ biquatZTransform f x * c₁ := by
    rw [hzfc, hz_rhs]
    intro h
    have himK := congrArg QuaternionAlgebra.imK h
    simp at himK
    norm_num at himK
  exact ⟨hf_all, hx, hmod, hnorm, hconv_f, hconv_fc, hzfc, hz_rhs, hne⟩

/-- Existential form of the counterexample to unrestricted right `ℍ[ℂ]`-linearity of
`biquatZTransform` on two-term combinations `f n * c₁ + g n * c₂`. -/
theorem exists_right_linear_counterexample :
    ∃ (f g : ℕ → ℍ[ℂ]) (c₁ c₂ x : ℍ[ℂ]),
      (∀ y : ℍ[ℂ], IsUnit y → BiquatZConvergesAt f y) ∧
      (∀ y : ℍ[ℂ], IsUnit y → BiquatZConvergesAt g y) ∧
      IsUnit x ∧ 1 < gurlebeckModulus x ∧ 1 < ‖x‖ ∧
      BiquatZConvergesAt (fun n ↦ f n * c₁ + g n * c₂) x ∧
      biquatZTransform (fun n ↦ f n * c₁ + g n * c₂) x ≠
        biquatZTransform f x * c₁ + biquatZTransform g x * c₂ := by
  obtain ⟨hf_all, hx, hmod, hnorm, _, hconv_fc, _, _, hne⟩ := right_linear_counterexample
  refine ⟨fun n ↦ if n = 1 then 1 else 0, 0, biquatI, 0, (2 : ℂ) • biquatJ,
    hf_all, fun y hy ↦ biquatZConvergesAt_zero hy, hx, by linarith, by linarith, ?_, ?_⟩
  · simpa using hconv_fc
  · simpa using hne

/-- Sharp commuting right `ℍ[ℂ]`-homogeneity of the biquaternion Z transform: if `Commute c x` and
`BiquatZConvergesAt f x`, then `𝒳[f c](x) = 𝒳[f](x) * c`. -/
theorem biquatZTransform_mul_right {c : ℍ[ℂ]} {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hc : Commute c x) (hf : BiquatZConvergesAt f x) :
    BiquatZConvergesAt (fun n ↦ f n * c) x ∧
      biquatZTransform (fun n ↦ f n * c) x = biquatZTransform f x * c := by
  have hterm :
      (fun n : ℕ ↦ (f n * c) * biquatInv x ^ n) =
        fun n : ℕ ↦ (f n * biquatInv x ^ n) * c :=
    funext fun n ↦ by
      rw [mul_assoc, ((Commute.biquatInv_right hc).pow_right n).eq, ← mul_assoc]
  have hsum : HasSum (fun n : ℕ ↦ (f n * c) * biquatInv x ^ n)
      (biquatZTransform f x * c) := by
    rw [hterm]
    exact hf.hasSum.mul_right c
  exact ⟨biquatZConvergesAt_iff.mpr ⟨hf.isUnit, hsum.summable⟩,
    by rw [biquatZTransform_def, hsum.tsum_eq]⟩

/-- Sharp repaired right `ℍ[ℂ]`-linearity of the biquaternion Z transform: when `c₁` and `c₂`
commute with `x`, `𝒳[f c₁ + g c₂](x) = 𝒳[f](x) * c₁ + 𝒳[g](x) * c₂`. -/
theorem biquatZTransform_right_linear {c₁ c₂ : ℍ[ℂ]} {f g : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hc₁ : Commute c₁ x) (hc₂ : Commute c₂ x)
    (hf : BiquatZConvergesAt f x) (hg : BiquatZConvergesAt g x) :
    BiquatZConvergesAt (fun n ↦ f n * c₁ + g n * c₂) x ∧
      biquatZTransform (fun n ↦ f n * c₁ + g n * c₂) x =
        biquatZTransform f x * c₁ + biquatZTransform g x * c₂ := by
  obtain ⟨hf', hzf⟩ := biquatZTransform_mul_right hc₁ hf
  obtain ⟨hg', hzg⟩ := biquatZTransform_mul_right hc₂ hg
  obtain ⟨hadd, hzadd⟩ := biquatZTransform_add hf' hg'
  exact ⟨hadd, by rw [hzadd, hzf, hzg]⟩

/-- Sharp repaired two-sided `ℍ[ℂ]`-linearity of the biquaternion Z transform: for arbitrary
`c₁ : ℍ[ℂ]` on the left and `c₂ : ℍ[ℂ]` commuting with `x` on the right,
`𝒳[c₁ f + g c₂](x) = c₁ * 𝒳[f](x) + 𝒳[g](x) * c₂`. -/
theorem biquatZTransform_two_sided_linear (c₁ : ℍ[ℂ]) {c₂ : ℍ[ℂ]} {f g : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hc₂ : Commute c₂ x) (hf : BiquatZConvergesAt f x) (hg : BiquatZConvergesAt g x) :
    BiquatZConvergesAt (fun n ↦ c₁ * f n + g n * c₂) x ∧
      biquatZTransform (fun n ↦ c₁ * f n + g n * c₂) x =
        c₁ * biquatZTransform f x + biquatZTransform g x * c₂ := by
  obtain ⟨hf', hzf⟩ := biquatZTransform_mul_left c₁ hf
  obtain ⟨hg', hzg⟩ := biquatZTransform_mul_right hc₂ hg
  obtain ⟨hadd, hzadd⟩ := biquatZTransform_add hf' hg'
  exact ⟨hadd, by rw [hzadd, hzf, hzg]⟩

/-- Unconditional right `ℍ[ℂ]`-homogeneity at complex evaluation points `x : ℂ`, requiring no
commutativity assumption since `(x : ℍ[ℂ])` lies in the center of `ℍ[ℂ]`. -/
theorem biquatZTransform_mul_right_complex (c : ℍ[ℂ]) {f : ℕ → ℍ[ℂ]} {x : ℂ}
    (hf : BiquatZConvergesAt f (x : ℍ[ℂ])) :
    BiquatZConvergesAt (fun n ↦ f n * c) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ f n * c) (x : ℍ[ℂ]) = biquatZTransform f (x : ℍ[ℂ]) * c :=
  biquatZTransform_mul_right (commute_coe_complex x c).symm hf

/-- Unconditional right `ℍ[ℂ]`-linearity at complex evaluation points `x : ℂ`. -/
theorem biquatZTransform_right_linear_complex (c₁ c₂ : ℍ[ℂ]) {f g : ℕ → ℍ[ℂ]} {x : ℂ}
    (hf : BiquatZConvergesAt f (x : ℍ[ℂ])) (hg : BiquatZConvergesAt g (x : ℍ[ℂ])) :
    BiquatZConvergesAt (fun n ↦ f n * c₁ + g n * c₂) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ f n * c₁ + g n * c₂) (x : ℍ[ℂ]) =
        biquatZTransform f (x : ℍ[ℂ]) * c₁ + biquatZTransform g (x : ℍ[ℂ]) * c₂ :=
  biquatZTransform_right_linear
    (commute_coe_complex x c₁).symm (commute_coe_complex x c₂).symm hf hg

/-- Unconditional two-sided `ℍ[ℂ]`-linearity at complex evaluation points `x : ℂ`. -/
theorem biquatZTransform_two_sided_linear_complex (c₁ c₂ : ℍ[ℂ]) {f g : ℕ → ℍ[ℂ]} {x : ℂ}
    (hf : BiquatZConvergesAt f (x : ℍ[ℂ])) (hg : BiquatZConvergesAt g (x : ℍ[ℂ])) :
    BiquatZConvergesAt (fun n ↦ c₁ * f n + g n * c₂) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ c₁ * f n + g n * c₂) (x : ℍ[ℂ]) =
        c₁ * biquatZTransform f (x : ℍ[ℂ]) + biquatZTransform g (x : ℍ[ℂ]) * c₂ :=
  biquatZTransform_two_sided_linear c₁ (commute_coe_complex x c₂).symm hf hg

/-- Exterior-region specialization of right `ℍ[ℂ]`-linearity at complex evaluation points `x : ℂ`
with `max σ_f σ_g < ‖x‖`. -/
theorem biquatZTransform_right_linear_exterior (c₁ c₂ : ℍ[ℂ]) {f g : ℕ → ℍ[ℂ]} {σ_f σ_g : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    (hg : ∀ z : ℂ, σ_g < ‖z‖ → BiquatZConvergesAt g (z : ℍ[ℂ]))
    {x : ℂ} (hx : max σ_f σ_g < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ f n * c₁ + g n * c₂) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ f n * c₁ + g n * c₂) (x : ℍ[ℂ]) =
        biquatZTransform f (x : ℍ[ℂ]) * c₁ + biquatZTransform g (x : ℍ[ℂ]) * c₂ :=
  biquatZTransform_right_linear_complex c₁ c₂
    (hf x ((le_max_left σ_f σ_g).trans_lt hx))
    (hg x ((le_max_right σ_f σ_g).trans_lt hx))

/-- Exterior-region specialization of two-sided `ℍ[ℂ]`-linearity at complex evaluation points
`x : ℂ` with `max σ_f σ_g < ‖x‖`. -/
theorem biquatZTransform_two_sided_linear_exterior (c₁ c₂ : ℍ[ℂ]) {f g : ℕ → ℍ[ℂ]} {σ_f σ_g : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    (hg : ∀ z : ℂ, σ_g < ‖z‖ → BiquatZConvergesAt g (z : ℍ[ℂ]))
    {x : ℂ} (hx : max σ_f σ_g < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ c₁ * f n + g n * c₂) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ c₁ * f n + g n * c₂) (x : ℍ[ℂ]) =
        c₁ * biquatZTransform f (x : ℍ[ℂ]) + biquatZTransform g (x : ℍ[ℂ]) * c₂ :=
  biquatZTransform_two_sided_linear_complex c₁ c₂
    (hf x ((le_max_left σ_f σ_g).trans_lt hx))
    (hg x ((le_max_right σ_f σ_g).trans_lt hx))

/-! ### 3. Right `q ^ n`-Scaling -/

private theorem pow_scale_term_eq {q x : ℍ[ℂ]} (hq : IsUnit q) (hqx : Commute q x)
    (f : ℕ → ℍ[ℂ]) (n : ℕ) :
    (f n * q ^ n) * biquatInv x ^ n = f n * biquatInv (biquatInv q * x) ^ n := by
  have hinv : biquatInv (biquatInv q * x) = q * biquatInv x := by
    rw [biquatInv_mul_rev, biquatInv_biquatInv hq, (Commute.biquatInv_right hqx).symm.eq]
  rw [hinv, (Commute.biquatInv_right hqx).mul_pow, mul_assoc]

/-- Right `q ^ n`-scaling for the biquaternion Z transform: when `q` is invertible in `ℍ[ℂ]` and
`Commute q x`, `𝒳[f_n q^n](x)` converges if and only if `𝒳[f](q⁻¹ x)` converges, and the two Z
transforms are equal. -/
theorem biquatZTransform_pow_scale {f : ℕ → ℍ[ℂ]} {q x : ℍ[ℂ]}
    (hq : IsUnit q) (hqx : Commute q x) :
    (BiquatZConvergesAt (fun n ↦ f n * q ^ n) x ↔ BiquatZConvergesAt f (biquatInv q * x)) ∧
      biquatZTransform (fun n ↦ f n * q ^ n) x = biquatZTransform f (biquatInv q * x) := by
  refine ⟨?_, ?_⟩
  · have hunit : IsUnit x ↔ IsUnit (biquatInv q * x) :=
      ⟨fun hx ↦ (isUnit_biquatInv hq).mul hx,
        fun h ↦ by simpa only [← mul_assoc, mul_biquatInv hq, one_mul] using hq.mul h⟩
    rw [biquatZConvergesAt_iff, biquatZConvergesAt_iff]
    exact and_congr hunit (summable_congr fun n ↦ pow_scale_term_eq hq hqx f n)
  · rw [biquatZTransform_def, biquatZTransform_def]
    exact tsum_congr fun n ↦ pow_scale_term_eq hq hqx f n

/-- Complex exterior-region specialization of `q ^ n`-scaling: if `f` has convergent Z transform
for `σ_f < ‖z‖` on `ℂ`, `q ≠ 0`, and `σ_f * ‖q‖ < ‖x‖`, then `f n * q ^ n` converges at `x` with
value `𝒳[f](q⁻¹ * x)`. -/
theorem biquatZTransform_pow_scale_complex {f : ℕ → ℍ[ℂ]} {σ_f : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    {q x : ℂ} (hq : q ≠ 0) (hx : σ_f * ‖q‖ < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ f n * ((q ^ n : ℂ) : ℍ[ℂ])) (x : ℍ[ℂ]) ∧
      biquatZTransform (fun n ↦ f n * ((q ^ n : ℂ) : ℍ[ℂ])) (x : ℍ[ℂ]) =
        biquatZTransform f (((q⁻¹ * x : ℂ) : ℍ[ℂ])) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hqx_norm : σ_f < ‖q⁻¹ * x‖ := by
    rw [norm_mul, norm_inv]
    exact (lt_mul_inv_iff₀ hq_pos).mpr hx |>.trans_eq (mul_comm _ _)
  obtain ⟨hiff, hval⟩ :=
    biquatZTransform_pow_scale (f := f) (isUnit_coe_complex_of_ne_zero hq)
      (commute_coe_complex q (x : ℍ[ℂ]))
  have hinv_eq : biquatInv (q : ℍ[ℂ]) * (x : ℍ[ℂ]) = (((q⁻¹ * x : ℂ) : ℍ[ℂ])) := by
    rw [biquatInv_coe_complex, ← Quaternion.coe_mul]
  have hfn :
      (fun n : ℕ ↦ f n * ((q ^ n : ℂ) : ℍ[ℂ])) = fun n : ℕ ↦ f n * (q : ℍ[ℂ]) ^ n :=
    funext fun n ↦ by rw [Quaternion.coe_pow]
  rw [hfn]
  rw [hinv_eq] at hiff hval
  exact ⟨hiff.mpr (hf (q⁻¹ * x) hqx_norm), hval⟩

/-- Real-quaternion exterior-region specialization of `q ^ n`-scaling: for commuting `q, x : ℍ[ℝ]`
with `q ≠ 0` and `σ_f * ‖q‖ < ‖x‖`, `f n * (toComplex q)^n` converges at `toComplex x` with value
`𝒳[f](toComplex (q⁻¹ * x))`. -/
theorem biquatZTransform_pow_scale_toComplex {f : ℕ → ℍ[ℂ]} {σ_f : ℝ}
    (hf : ∀ w : ℍ[ℝ], σ_f < ‖w‖ → BiquatZConvergesAt f (Quaternion.toComplex w))
    {q x : ℍ[ℝ]} (hq : q ≠ 0) (hqx : Commute q x) (hx : σ_f * ‖q‖ < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ f n * Quaternion.toComplex q ^ n) (Quaternion.toComplex x) ∧
      biquatZTransform (fun n ↦ f n * Quaternion.toComplex q ^ n) (Quaternion.toComplex x) =
        biquatZTransform f (Quaternion.toComplex (q⁻¹ * x)) := by
  have hq_pos : 0 < ‖q‖ := norm_pos_iff.mpr hq
  have hq_unit : IsUnit (Quaternion.toComplex q) := by
    rw [isUnit_iff_gurlebeckModulus_pos, gurlebeckModulus_toComplex]
    exact hq_pos
  have hqx_norm : σ_f < ‖q⁻¹ * x‖ := by
    rw [norm_mul, norm_inv]
    exact (lt_mul_inv_iff₀ hq_pos).mpr hx |>.trans_eq (mul_comm _ _)
  obtain ⟨hiff, hval⟩ :=
    biquatZTransform_pow_scale (f := f) hq_unit (hqx.map Quaternion.toComplex)
  have hinv_eq :
      biquatInv (Quaternion.toComplex q) * Quaternion.toComplex x =
        Quaternion.toComplex (q⁻¹ * x) := by
    rw [biquatInv_toComplex, ← map_mul]
  rw [hinv_eq] at hiff hval
  exact ⟨hiff.mpr (hf (q⁻¹ * x) hqx_norm), hval⟩

/-! ### 4. Forward Shifting I (`f (n + k)`) -/

private theorem shift_add_term_eq {x : ℍ[ℂ]} (hx : IsUnit x) (f : ℕ → ℍ[ℂ]) (k n : ℕ) :
    f (n + k) * biquatInv x ^ n = (f (n + k) * biquatInv x ^ (n + k)) * x ^ k := by
  rw [pow_add, ← mul_assoc (f (n + k)), mul_assoc _ (biquatInv x ^ k), ← biquatInv_pow x k,
    biquatInv_mul (hx.pow k), mul_one]

/-- Forward index shifting by `k : ℕ` preserves the region of convergence of `biquatZTransform`
exactly: `BiquatZConvergesAt (fun n ↦ f (n + k)) x ↔ BiquatZConvergesAt f x`. -/
theorem biquatZConvergesAt_shift_add_iff (k : ℕ) {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} :
    BiquatZConvergesAt (fun n ↦ f (n + k)) x ↔ BiquatZConvergesAt f x := by
  rw [biquatZConvergesAt_iff, biquatZConvergesAt_iff]
  refine and_congr_right fun hx ↦ ?_
  have hcongr :
      Summable (fun n : ℕ ↦ f (n + k) * biquatInv x ^ n) ↔
        Summable (fun n : ℕ ↦ (f (n + k) * biquatInv x ^ (n + k)) * x ^ k) :=
    summable_congr fun n ↦ shift_add_term_eq hx f k n
  rw [hcongr, summable_mul_right_iff_of_isUnit (hx.pow k),
    _root_.summable_nat_add_iff k (f := fun n : ℕ ↦ f n * biquatInv x ^ n)]

/-- Forward index-shifting rule (Shifting I, factored form): for `hf : BiquatZConvergesAt f x` and
`k : ℕ`, `𝒳[f_{n + k}](x) = (𝒳[f](x) - ∑_{n < k} f_n x⁻ⁿ) * x^k`. -/
theorem biquatZTransform_shift_add_factored {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) (k : ℕ) :
    biquatZTransform (fun n ↦ f (n + k)) x =
      (biquatZTransform f x - ∑ n ∈ Finset.range k, f n * biquatInv x ^ n) * x ^ k := by
  have hx : IsUnit x := hf.isUnit
  have hshift_sum :
      HasSum (fun n : ℕ ↦ f (n + k) * biquatInv x ^ (n + k))
        (biquatZTransform f x - ∑ n ∈ Finset.range k, f n * biquatInv x ^ n) :=
    (hasSum_nat_add_iff' k).mpr hf.hasSum
  have hmul := hshift_sum.mul_right (x ^ k)
  have hterm :
      (fun n : ℕ ↦ (f (n + k) * biquatInv x ^ (n + k)) * x ^ k) =
        fun n : ℕ ↦ f (n + k) * biquatInv x ^ n :=
    funext fun n ↦ (shift_add_term_eq hx f k n).symm
  rw [hterm] at hmul
  rw [biquatZTransform_def, hmul.tsum_eq]

/-- Forward index-shifting rule (Shifting I, expanded form): for `hf : BiquatZConvergesAt f x` and
`k : ℕ`, `𝒳[f_{n + k}](x) = 𝒳[f](x) * x^k - ∑_{n < k} f_n x^{k - n}`. -/
theorem biquatZTransform_shift_add {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) (k : ℕ) :
    biquatZTransform (fun n ↦ f (n + k)) x =
      biquatZTransform f x * x ^ k - ∑ n ∈ Finset.range k, f n * x ^ (k - n) := by
  have hx : IsUnit x := hf.isUnit
  rw [biquatZTransform_shift_add_factored hf k, sub_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnk : k = n + (k - n) := (Nat.add_sub_of_le (Finset.mem_range.mp hn).le).symm
  conv_lhs => rw [hnk]
  rw [pow_add, mul_assoc (f n), ← mul_assoc (biquatInv x ^ n), ← biquatInv_pow,
    biquatInv_mul (hx.pow n), one_mul]

/-- First-order forward shift (`k = 1`): `𝒳[f_{n + 1}](x) = 𝒳[f](x) * x - f 0 * x`. -/
theorem biquatZTransform_shift_one {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) :
    BiquatZConvergesAt (fun n ↦ f (n + 1)) x ∧
      biquatZTransform (fun n ↦ f (n + 1)) x = biquatZTransform f x * x - f 0 * x := by
  refine ⟨(biquatZConvergesAt_shift_add_iff 1).mpr hf, ?_⟩
  simpa using biquatZTransform_shift_add hf 1

/-- Second-order forward shift (`k = 2`):
`𝒳[f_{n + 2}](x) = 𝒳[f](x) * x^2 - f 0 * x^2 - f 1 * x`. -/
theorem biquatZTransform_shift_two {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) :
    BiquatZConvergesAt (fun n ↦ f (n + 2)) x ∧
      biquatZTransform (fun n ↦ f (n + 2)) x =
        biquatZTransform f x * x ^ 2 - f 0 * x ^ 2 - f 1 * x := by
  refine ⟨(biquatZConvergesAt_shift_add_iff 2).mpr hf, ?_⟩
  rw [biquatZTransform_shift_add hf 2, Finset.sum_range_succ, Finset.sum_range_one]
  simp [sub_add_eq_sub_sub]

/-! ### 5. Causal Backward Shifting II (`causalShift`) -/

/-- Causal right-shift (delay) operator on unilateral biquaternion sequences, mapping `f : ℕ → ℍ[ℂ]`
to `0` for `n < k` and `f (n - k)` for `k ≤ n`. -/
def causalShift (k : ℕ) (f : ℕ → ℍ[ℂ]) (n : ℕ) : ℍ[ℂ] :=
  if n < k then 0 else f (n - k)

/-- Defining piecewise formula for `causalShift`. -/
theorem causalShift_def (k : ℕ) (f : ℕ → ℍ[ℂ]) (n : ℕ) :
    causalShift k f n = if n < k then 0 else f (n - k) := by rfl

/-- `causalShift k f` vanishes at indices `n < k`. -/
@[simp, grind =] theorem causalShift_of_lt {k n : ℕ} (h : n < k) (f : ℕ → ℍ[ℂ]) :
    causalShift k f n = 0 := by
  rw [causalShift_def]
  split_ifs
  rfl

/-- `causalShift k f n = f (n - k)` at indices `k ≤ n`. -/
@[simp, grind =] theorem causalShift_of_le {k n : ℕ} (h : k ≤ n) (f : ℕ → ℍ[ℂ]) :
    causalShift k f n = f (n - k) := by
  rw [causalShift_def]
  split_ifs with hlt
  · omega
  · rfl

/-- Shifting by `k` and evaluating at `n + k` recovers `f n`. -/
@[grind =] theorem causalShift_add (k : ℕ) (f : ℕ → ℍ[ℂ]) (n : ℕ) :
    causalShift k f (n + k) = f n := by
  simp

/-- Causal right-shift by `0` is the identity on sequences. -/
@[simp, grind =] theorem causalShift_zero (f : ℕ → ℍ[ℂ]) :
    causalShift 0 f = f := by
  funext n; simp

/-- Causal backward shifting by `k : ℕ` preserves the region of convergence of `biquatZTransform`
exactly: `BiquatZConvergesAt (causalShift k f) x ↔ BiquatZConvergesAt f x`. -/
theorem biquatZConvergesAt_causalShift_iff (k : ℕ) {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]} :
    BiquatZConvergesAt (causalShift k f) x ↔ BiquatZConvergesAt f x := by
  rw [biquatZConvergesAt_iff, biquatZConvergesAt_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [← _root_.summable_nat_add_iff k (f := fun n : ℕ ↦ causalShift k f n * biquatInv x ^ n)]
  have hcongr :
      Summable (fun n : ℕ ↦ causalShift k f (n + k) * biquatInv x ^ (n + k)) ↔
        Summable (fun n : ℕ ↦ (f n * biquatInv x ^ n) * biquatInv x ^ k) :=
    summable_congr fun n ↦ by rw [causalShift_add, pow_add, mul_assoc]
  rw [hcongr, summable_mul_right_iff_of_isUnit ((isUnit_biquatInv hx).pow k)]

/-- Unconditional causal backward-shifting identity at any invertible `x : ℍ[ℂ]`:
`𝒳[causalShift k f](x) = 𝒳[f](x) * x⁻ᵏ`. -/
theorem biquatZTransform_causalShift_of_isUnit {x : ℍ[ℂ]} (hx : IsUnit x) (f : ℕ → ℍ[ℂ]) (k : ℕ) :
    biquatZTransform (causalShift k f) x = biquatZTransform f x * biquatInv x ^ k := by
  let g : ℕ → ℍ[ℂ] := fun n ↦ causalShift k f n * biquatInv x ^ n
  by_cases hf : Summable fun n : ℕ ↦ f n * biquatInv x ^ n
  · have hg : Summable g :=
      ((biquatZConvergesAt_causalShift_iff k).mpr (biquatZConvergesAt_iff.mpr ⟨hx, hf⟩)).summable
    have hinit : ∑ n ∈ Finset.range k, g n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by
        simp [g, causalShift_of_lt (Finset.mem_range.mp hn)]
    have hsplit := hg.sum_add_tsum_nat_add k
    rw [hinit, zero_add] at hsplit
    rw [biquatZTransform_def, ← hsplit]
    have htail :
        (fun n : ℕ ↦ g (n + k)) = fun n : ℕ ↦ (f n * biquatInv x ^ n) * biquatInv x ^ k :=
      funext fun n ↦ by simp [g, pow_add, mul_assoc]
    rw [htail, hf.tsum_mul_right, biquatZTransform_def]
  · have hg : ¬ Summable g := fun hg_sum ↦
      hf (((biquatZConvergesAt_causalShift_iff k).mp
        (biquatZConvergesAt_iff.mpr ⟨hx, hg_sum⟩)).summable)
    rw [biquatZTransform_def, biquatZTransform_def, tsum_eq_zero_of_not_summable hg,
      tsum_eq_zero_of_not_summable hf, zero_mul]

/-- Causal backward index-shifting rule (Shifting II): for `hf : BiquatZConvergesAt f x` and
`k : ℕ`, `𝒳[causalShift k f](x) = 𝒳[f](x) * x⁻ᵏ`. -/
theorem biquatZTransform_causalShift {f : ℕ → ℍ[ℂ]} {x : ℍ[ℂ]}
    (hf : BiquatZConvergesAt f x) (k : ℕ) :
    biquatZTransform (causalShift k f) x = biquatZTransform f x * biquatInv x ^ k :=
  biquatZTransform_causalShift_of_isUnit hf.isUnit f k

/-! ### 6. Exterior Absolute Convergence and `n`-Scaling Differentiation -/

/-- Any exterior convergence threshold `σ_f` for `BiquatZConvergesAt` on `ℂ` is automatically
nonnegative, since `0 : ℂ` is not invertible in `ℍ[ℂ]`. -/
theorem nonneg_of_biquatZConvergesAt_exterior {f : ℕ → ℍ[ℂ]} {σ_f : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ])) :
    0 ≤ σ_f := by
  by_contra hlt
  have h0 : σ_f < ‖(0 : ℂ)‖ := by rw [norm_zero]; linarith
  have hunit : IsUnit (0 : ℍ[ℂ]) := by simpa using (hf 0 h0).isUnit
  exact not_isUnit_zero hunit

/-- Absolute convergence and first-moment absolute convergence of `biquatZTransform` strictly
outside its complex convergence threshold `σ_f`: if `BiquatZConvergesAt f (z : ℍ[ℂ])` holds for all
`z : ℂ` with `σ_f < ‖z‖`, then for every `x : ℂ` with `σ_f < ‖x‖`, both `‖f n * x⁻ⁿ‖` and
`n * ‖f n * x⁻ⁿ‖` are summable. -/
theorem summable_norm_of_biquatZConvergesAt_exterior {f : ℕ → ℍ[ℂ]} {σ_f : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    {x : ℂ} (hx : σ_f < ‖x‖) :
    Summable (fun n : ℕ ↦ ‖f n * biquatInv (x : ℍ[ℂ]) ^ n‖) ∧
      Summable (fun n : ℕ ↦ (n : ℝ) * ‖f n * biquatInv (x : ℍ[ℂ]) ^ n‖) := by
  have hσ : 0 ≤ σ_f := nonneg_of_biquatZConvergesAt_exterior hf
  let r : ℝ := (σ_f + ‖x‖) / 2
  have hσr : σ_f < r := by dsimp [r]; linarith
  have hrx : r < ‖x‖ := by dsimp [r]; linarith
  have hr_pos : 0 < r := hσ.trans_lt hσr
  have hx_pos : 0 < ‖x‖ := hr_pos.trans hrx
  have hr_norm : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hconv_r : BiquatZConvergesAt f ((r : ℂ) : ℍ[ℂ]) := hf (r : ℂ) (by rwa [hr_norm])
  have htend : Tendsto (fun n : ℕ ↦ r⁻¹ ^ n * ‖f n‖) atTop (𝓝 0) := by
    have h0 := tendsto_zero_iff_norm_tendsto_zero.mp hconv_r.summable.tendsto_atTop_zero
    refine h0.congr fun n ↦ ?_
    rw [norm_zTerm_coe_complex, hr_norm]
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend) 1 zero_lt_one
  let C : ℝ := 1 + ∑ k ∈ Finset.range N, r⁻¹ ^ k * ‖f k‖
  have hC_nonneg : 0 ≤ C := by
    refine add_nonneg zero_le_one (Finset.sum_nonneg fun k _ ↦ ?_)
    positivity
  have hbound_r : ∀ n : ℕ, r⁻¹ ^ n * ‖f n‖ ≤ C := fun n ↦ by
    by_cases hn : n < N
    · have hmem : n ∈ Finset.range N := Finset.mem_range.mpr hn
      have hle : r⁻¹ ^ n * ‖f n‖ ≤ ∑ k ∈ Finset.range N, r⁻¹ ^ k * ‖f k‖ :=
        Finset.single_le_sum (f := fun k : ℕ ↦ r⁻¹ ^ k * ‖f k‖) (fun k _ ↦ by positivity) hmem
      dsimp [C]; linarith
    · have hlt := hN n (le_of_not_gt hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range N, r⁻¹ ^ k * ‖f k‖ :=
        Finset.sum_nonneg fun k _ ↦ by positivity
      dsimp [C]; linarith
  have hfn_le : ∀ n : ℕ, ‖f n‖ ≤ C * r ^ n := fun n ↦ by
    have hmul := mul_le_mul_of_nonneg_right (hbound_r n) (pow_nonneg hr_pos.le n)
    have hcancel : r⁻¹ ^ n * ‖f n‖ * r ^ n = ‖f n‖ := by
      calc
        r⁻¹ ^ n * ‖f n‖ * r ^ n = (r⁻¹ * r) ^ n * ‖f n‖ := by rw [mul_pow]; ring
        _ = ‖f n‖ := by rw [inv_mul_cancel₀ hr_pos.ne', one_pow, one_mul]
    rwa [hcancel] at hmul
  let q : ℝ := r / ‖x‖
  have hq_nonneg : 0 ≤ q := div_nonneg hr_pos.le hx_pos.le
  have hq_lt_one : q < 1 := (div_lt_one hx_pos).mpr hrx
  have hq_norm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq_nonneg]
  have hterm_le : ∀ n : ℕ, ‖f n * biquatInv (x : ℍ[ℂ]) ^ n‖ ≤ C * q ^ n := fun n ↦ by
    rw [norm_zTerm_coe_complex]
    calc
      ‖x‖⁻¹ ^ n * ‖f n‖ ≤ ‖x‖⁻¹ ^ n * (C * r ^ n) := by gcongr; exact hfn_le n
      _ = C * (r * ‖x‖⁻¹) ^ n := by rw [mul_pow]; ring
      _ = C * q ^ n := by dsimp [q]; rw [div_eq_mul_inv]
  have hsum0 : Summable fun n : ℕ ↦ ‖f n * biquatInv (x : ℍ[ℂ]) ^ n‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
      ((summable_geometric_of_norm_lt_one hq_norm).mul_left C)
  have hsum1 : Summable fun n : ℕ ↦ (n : ℝ) * ‖f n * biquatInv (x : ℍ[ℂ]) ^ n‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_)
      ((summable_pow_mul_geometric_of_norm_lt_one 1 hq_norm).mul_left C)
    calc
      (n : ℝ) * ‖f n * biquatInv (x : ℍ[ℂ]) ^ n‖ ≤ (n : ℝ) * (C * q ^ n) := by
        gcongr; exact hterm_le n
      _ = C * ((n : ℝ) ^ 1 * q ^ n) := by ring
  exact ⟨hsum0, hsum1⟩

private theorem nat_mul_zTerm_eq_smul (f : ℕ → ℍ[ℂ]) (y : ℍ[ℂ]) (n : ℕ) :
    ((n : ℍ[ℂ]) * f n) * biquatInv y ^ n = (n : ℂ) • (f n * biquatInv y ^ n) := by
  rw [mul_assoc, ← Quaternion.coe_mul_eq_smul, Quaternion.coe_natCast]

private theorem hasDerivAt_zTerm_coe_complex (f : ℕ → ℍ[ℂ]) (n : ℕ) {y : ℂ} (hy : y ≠ 0) :
    HasDerivAt (fun z : ℂ ↦ f n * biquatInv (z : ℍ[ℂ]) ^ n)
      (-(y⁻¹) • (((n : ℍ[ℂ]) * f n) * biquatInv (y : ℍ[ℂ]) ^ n)) y := by
  have hfn :
      (fun z : ℂ ↦ f n * biquatInv (z : ℍ[ℂ]) ^ n) = fun z : ℂ ↦ (z⁻¹ ^ n) • f n :=
    funext fun z ↦ zTerm_coe_complex f z n
  rw [hfn]
  have hscalar :
      (n : ℂ) * y⁻¹ ^ (n - 1) * -(y ^ 2)⁻¹ = -(y⁻¹) * ((n : ℂ) * y⁻¹ ^ n) := by
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ, inv_pow]
      ring
  have hd := (((hasDerivAt_inv hy).fun_pow n).smul_const (f n))
  rw [hscalar, mul_smul, mul_smul, ← zTerm_coe_complex f y n, ← nat_mul_zTerm_eq_smul,
    neg_smul, ← neg_smul] at hd
  exact hd

/-- Complex differentiability and derivative formula for `z ↦ biquatZTransform f (z : ℍ[ℂ])` on the
exterior region `σ_f < ‖x‖`: `(n : ℍ[ℂ]) * f n` has convergent Z transform at `x`, `𝒳[f]` is
`ℂ`-differentiable at `x`, and its derivative is `-x⁻¹ • 𝒳[n f_n](x)`. -/
theorem hasDerivAt_biquatZTransform_complex {f : ℕ → ℍ[ℂ]} {σ_f : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    {x : ℂ} (hx : σ_f < ‖x‖) :
    BiquatZConvergesAt (fun n ↦ (n : ℍ[ℂ]) * f n) (x : ℍ[ℂ]) ∧
      DifferentiableAt ℂ (fun z : ℂ ↦ biquatZTransform f (z : ℍ[ℂ])) x ∧
      HasDerivAt (fun z : ℂ ↦ biquatZTransform f (z : ℍ[ℂ]))
        (-(x⁻¹) • biquatZTransform (fun n ↦ (n : ℍ[ℂ]) * f n) (x : ℍ[ℂ])) x := by
  have hσ : 0 ≤ σ_f := nonneg_of_biquatZConvergesAt_exterior hf
  let ρ : ℝ := (σ_f + ‖x‖) / 2
  have hσρ : σ_f < ρ := by dsimp [ρ]; linarith
  have hρx : ρ < ‖x‖ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hσ.trans_lt hσρ
  have hρ_norm : ‖(ρ : ℂ)‖ = ρ := by rw [Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
  have hsum_ρ :=
    (summable_norm_of_biquatZConvergesAt_exterior hf (x := (ρ : ℂ)) (by rwa [hρ_norm])).2
  have hsum_x := (summable_norm_of_biquatZConvergesAt_exterior hf hx).2
  have hnf_norm :
      Summable fun n : ℕ ↦ ‖((n : ℍ[ℂ]) * f n) * biquatInv (x : ℍ[ℂ]) ^ n‖ := by
    refine hsum_x.congr fun n ↦ ?_
    rw [nat_mul_zTerm_eq_smul, norm_smul, Complex.norm_natCast]
  have hconv_nf : BiquatZConvergesAt (fun n ↦ (n : ℍ[ℂ]) * f n) (x : ℍ[ℂ]) :=
    biquatZConvergesAt_iff.mpr ⟨(hf x hx).isUnit, hnf_norm.of_norm⟩
  let t : Set ℂ := Metric.ball x (‖x‖ - ρ)
  have hx_mem : x ∈ t := Metric.mem_ball_self (sub_pos.mpr hρx)
  have ht_norm : ∀ y ∈ t, ρ < ‖y‖ := fun y hy ↦ by
    have hdist : ‖y - x‖ < ‖x‖ - ρ := by simpa [t, dist_eq_norm] using hy
    have hrev : ‖x‖ - ‖y‖ ≤ ‖x - y‖ := norm_sub_norm_le x y
    rw [norm_sub_rev] at hrev
    linarith
  let u : ℕ → ℝ := fun n ↦ ρ⁻¹ * ((n : ℝ) * ‖f n * biquatInv ((ρ : ℂ) : ℍ[ℂ]) ^ n‖)
  have hu : Summable u := hsum_ρ.mul_left ρ⁻¹
  let g : ℕ → ℂ → ℍ[ℂ] := fun n z ↦ f n * biquatInv (z : ℍ[ℂ]) ^ n
  let g' : ℕ → ℂ → ℍ[ℂ] :=
    fun n y ↦ -(y⁻¹) • (((n : ℍ[ℂ]) * f n) * biquatInv (y : ℍ[ℂ]) ^ n)
  have hg_deriv : ∀ n : ℕ, ∀ y ∈ t, HasDerivAt (g n) (g' n y) y := fun n y hy ↦
    hasDerivAt_zTerm_coe_complex f n (norm_pos_iff.mp (hρ_pos.trans (ht_norm y hy)))
  have hg'_bound : ∀ n : ℕ, ∀ y ∈ t, ‖g' n y‖ ≤ u n := fun n y hy ↦ by
    have hy_gt : ρ < ‖y‖ := ht_norm y hy
    have hy_pos : 0 < ‖y‖ := hρ_pos.trans hy_gt
    have hinv_le : ‖y‖⁻¹ ≤ ρ⁻¹ := inv_le_inv₀ hy_pos hρ_pos |>.mpr hy_gt.le
    rw [show ‖g' n y‖ = ‖y‖⁻¹ * ((n : ℝ) * (‖y‖⁻¹ ^ n * ‖f n‖)) by
      simp only [g', nat_mul_zTerm_eq_smul, norm_smul, norm_neg, norm_inv, Complex.norm_natCast,
        norm_zTerm_coe_complex]]
    rw [show u n = ρ⁻¹ * ((n : ℝ) * (ρ⁻¹ ^ n * ‖f n‖)) by
      simp only [u, norm_zTerm_coe_complex, hρ_norm]]
    gcongr
  have htsum_deriv :
      HasDerivAt (fun z : ℂ ↦ ∑' n : ℕ, g n z) (∑' n : ℕ, g' n x) x :=
    hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
      (convex_ball x (‖x‖ - ρ)).isPreconnected hg_deriv hg'_bound hx_mem (hf x hx).summable hx_mem
  have hfun_eq :
      (fun z : ℂ ↦ ∑' n : ℕ, g n z) = fun z : ℂ ↦ biquatZTransform f (z : ℍ[ℂ]) :=
    funext fun z ↦ (biquatZTransform_def f (z : ℍ[ℂ])).symm
  have hval_eq :
      (∑' n : ℕ, g' n x) =
        -(x⁻¹) • biquatZTransform (fun n ↦ (n : ℍ[ℂ]) * f n) (x : ℍ[ℂ]) := by
    simp only [g', tsum_const_smul'', biquatZTransform_def]
  rw [hfun_eq, hval_eq] at htsum_deriv
  exact ⟨hconv_nf, htsum_deriv.differentiableAt, htsum_deriv⟩

/-- The `n`-scaling differentiation rule for the biquaternion Z transform at complex evaluation
points `x : ℂ` with `σ_f < ‖x‖`: `𝒳[n f_n](x) = -x * (d/dx) 𝒳[f](x)`. -/
theorem biquatZTransform_mul_nat_eq_neg_mul_deriv {f : ℕ → ℍ[ℂ]} {σ_f : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    {x : ℂ} (hx : σ_f < ‖x‖) :
    biquatZTransform (fun n ↦ (n : ℍ[ℂ]) * f n) (x : ℍ[ℂ]) =
      -(x : ℍ[ℂ]) * deriv (fun z : ℂ ↦ biquatZTransform f (z : ℍ[ℂ])) x := by
  have hσ : 0 ≤ σ_f := nonneg_of_biquatZConvergesAt_exterior hf
  have hx_ne : x ≠ 0 := norm_pos_iff.mp (hσ.trans_lt hx)
  obtain ⟨_, _, hderiv⟩ := hasDerivAt_biquatZTransform_complex hf hx
  rw [hderiv.deriv, neg_mul, neg_smul, mul_neg, neg_neg, Quaternion.coe_mul_eq_smul, smul_smul,
    mul_inv_cancel₀ hx_ne, one_smul]

/-! ### 7. Unilateral Cauchy Convolution and the Convolution Theorem -/

/-- Discrete unilateral Cauchy convolution `(f * g)_n = ∑ k ∈ Finset.range (n + 1), f (n - k) * g k`
of two unilateral biquaternion sequences `f, g : ℕ → ℍ[ℂ]`. -/
def biquatConv (f g : ℕ → ℍ[ℂ]) (n : ℕ) : ℍ[ℂ] :=
  ∑ k ∈ Finset.range (n + 1), f (n - k) * g k

/-- Defining finite-sum formula for `biquatConv`. -/
theorem biquatConv_def (f g : ℕ → ℍ[ℂ]) (n : ℕ) :
    biquatConv f g n = ∑ k ∈ Finset.range (n + 1), f (n - k) * g k := by rfl

/-- Initial value `biquatConv f g 0 = f 0 * g 0`. -/
@[simp, grind =] theorem biquatConv_zero (f g : ℕ → ℍ[ℂ]) :
    biquatConv f g 0 = f 0 * g 0 := by
  simp [biquatConv_def]

/-- Step expansion of `biquatConv f g (n + 1)`. -/
theorem biquatConv_succ (f g : ℕ → ℍ[ℂ]) (n : ℕ) :
    biquatConv f g (n + 1) =
      ∑ k ∈ Finset.range (n + 1), f (n + 1 - k) * g k + f 0 * g (n + 1) := by
  rw [biquatConv_def, Finset.sum_range_succ, Nat.sub_self]

/-- Symmetric index-reversal presentation
`biquatConv f g n = ∑ k ∈ Finset.range (n + 1), f k * g (n - k)`. -/
theorem biquatConv_eq_sum_right (f g : ℕ → ℍ[ℂ]) (n : ℕ) :
    biquatConv f g n = ∑ k ∈ Finset.range (n + 1), f k * g (n - k) := by
  rw [biquatConv_def, ← Finset.sum_range_reflect (fun k ↦ f k * g (n - k)) (n + 1)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp [Nat.sub_sub_self hle]

/-- Left annihilation `biquatConv 0 g = 0`. -/
@[simp, grind =] theorem biquatConv_zero_left (g : ℕ → ℍ[ℂ]) :
    biquatConv 0 g = 0 := by
  funext n; simp [biquatConv_def]

/-- Right annihilation `biquatConv f 0 = 0`. -/
@[simp, grind =] theorem biquatConv_zero_right (f : ℕ → ℍ[ℂ]) :
    biquatConv f 0 = 0 := by
  funext n; simp [biquatConv_def]

/-- Left distributivity of `biquatConv` over sequence addition. -/
theorem biquatConv_add_left (f₁ f₂ g : ℕ → ℍ[ℂ]) (n : ℕ) :
    biquatConv (fun k ↦ f₁ k + f₂ k) g n = biquatConv f₁ g n + biquatConv f₂ g n := by
  simp only [biquatConv_def, add_mul, Finset.sum_add_distrib]

/-- Right distributivity of `biquatConv` over sequence addition. -/
theorem biquatConv_add_right (f g₁ g₂ : ℕ → ℍ[ℂ]) (n : ℕ) :
    biquatConv f (fun k ↦ g₁ k + g₂ k) n = biquatConv f g₁ n + biquatConv f g₂ n := by
  simp only [biquatConv_def, mul_add, Finset.sum_add_distrib]

/-- Norm-summable Banach-algebra Cauchy product theorem for `biquatZTransform` at any nonzero
complex scalar `x : ℂ`: if `f` and `g` have absolutely convergent Z-transform series at `x`, then
`biquatConv f g` has an absolutely convergent Z-transform series at `x` with value
`𝒳[f](x) * 𝒳[g](x)`. -/
theorem biquatZTransform_biquatConv_of_summable_norm {f g : ℕ → ℍ[ℂ]} {x : ℂ} (hx : x ≠ 0)
    (hf : Summable fun n : ℕ ↦ ‖f n * biquatInv (x : ℍ[ℂ]) ^ n‖)
    (hg : Summable fun n : ℕ ↦ ‖g n * biquatInv (x : ℍ[ℂ]) ^ n‖) :
    BiquatZConvergesAt (biquatConv f g) (x : ℍ[ℂ]) ∧
      Summable (fun n : ℕ ↦ ‖biquatConv f g n * biquatInv (x : ℍ[ℂ]) ^ n‖) ∧
      biquatZTransform (biquatConv f g) (x : ℍ[ℂ]) =
        biquatZTransform f (x : ℍ[ℂ]) * biquatZTransform g (x : ℍ[ℂ]) := by
  let F : ℕ → ℍ[ℂ] := fun n ↦ f n * biquatInv (x : ℍ[ℂ]) ^ n
  let G : ℕ → ℍ[ℂ] := fun n ↦ g n * biquatInv (x : ℍ[ℂ]) ^ n
  have hterm :
      ∀ n : ℕ, ∑ k ∈ Finset.range (n + 1), F k * G (n - k) =
        biquatConv f g n * biquatInv (x : ℍ[ℂ]) ^ n := fun n ↦ by
    rw [biquatConv_eq_sum_right, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hcomm : Commute (biquatInv (x : ℍ[ℂ]) ^ k) (g (n - k)) := by
      rw [biquatInv_coe_complex]
      exact (commute_coe_complex x⁻¹ (g (n - k))).pow_left k
    calc
      (f k * biquatInv (x : ℍ[ℂ]) ^ k) * (g (n - k) * biquatInv (x : ℍ[ℂ]) ^ (n - k))
          = f k * (biquatInv (x : ℍ[ℂ]) ^ k * g (n - k)) * biquatInv (x : ℍ[ℂ]) ^ (n - k) := by
              simp only [mul_assoc]
      _ = (f k * g (n - k)) * (biquatInv (x : ℍ[ℂ]) ^ k * biquatInv (x : ℍ[ℂ]) ^ (n - k)) := by
              rw [hcomm.eq]; simp only [mul_assoc]
      _ = (f k * g (n - k)) * biquatInv (x : ℍ[ℂ]) ^ n := by rw [← pow_add, hkn]
  have hnorm_sum : Summable fun n : ℕ ↦ ‖biquatConv f g n * biquatInv (x : ℍ[ℂ]) ^ n‖ :=
    (summable_norm_sum_mul_range_of_summable_norm hf hg).congr fun n ↦ by rw [hterm n]
  have hhasSum :
      HasSum (fun n : ℕ ↦ biquatConv f g n * biquatInv (x : ℍ[ℂ]) ^ n)
        ((∑' n : ℕ, F n) * ∑' n : ℕ, G n) :=
    (hasSum_sum_range_mul_of_summable_norm hf hg).congr_fun fun n ↦ (hterm n).symm
  exact ⟨biquatZConvergesAt_iff.mpr ⟨isUnit_coe_complex_of_ne_zero hx, hhasSum.summable⟩,
    hnorm_sum, by rw [biquatZTransform_def, biquatZTransform_def, biquatZTransform_def,
      hhasSum.tsum_eq]⟩

/-- Convolution theorem for the biquaternion Z transform at complex evaluation points: if `f` and
`g` have convergent Z transforms on `σ_f < ‖z‖` and `σ_g < ‖z‖` in `ℂ`, then for every `x : ℂ` with
`max σ_f σ_g < ‖x‖`, `biquatConv f g` has convergent Z transform at `x` with value
`𝒳[f](x) * 𝒳[g](x)`. -/
theorem biquatZTransform_biquatConv {f g : ℕ → ℍ[ℂ]} {σ_f σ_g : ℝ}
    (hf : ∀ z : ℂ, σ_f < ‖z‖ → BiquatZConvergesAt f (z : ℍ[ℂ]))
    (hg : ∀ z : ℂ, σ_g < ‖z‖ → BiquatZConvergesAt g (z : ℍ[ℂ]))
    {x : ℂ} (hx : max σ_f σ_g < ‖x‖) :
    BiquatZConvergesAt (biquatConv f g) (x : ℍ[ℂ]) ∧
      biquatZTransform (biquatConv f g) (x : ℍ[ℂ]) =
        biquatZTransform f (x : ℍ[ℂ]) * biquatZTransform g (x : ℍ[ℂ]) := by
  have hxf : σ_f < ‖x‖ := (le_max_left σ_f σ_g).trans_lt hx
  have hxg : σ_g < ‖x‖ := (le_max_right σ_f σ_g).trans_lt hx
  have hx_ne : x ≠ 0 := norm_pos_iff.mp ((nonneg_of_biquatZConvergesAt_exterior hf).trans_lt hxf)
  obtain ⟨hconv, _, hval⟩ :=
    biquatZTransform_biquatConv_of_summable_norm hx_ne
      (summable_norm_of_biquatZConvergesAt_exterior hf hxf).1
      (summable_norm_of_biquatZConvergesAt_exterior hg hxg).1
  exact ⟨hconv, hval⟩

end Papers.arxiv_2108_02975
