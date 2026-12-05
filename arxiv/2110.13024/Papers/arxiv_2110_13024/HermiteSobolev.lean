/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Delplace, "Berry-Chern monopoles and
   spectral flows", arXiv:2110.13024 (v1), https://arxiv.org/abs/2110.13024. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_13024.Defs
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval

/-!
# Hermite–Sobolev Spaces and Bosonic Power Operators

This module formalizes the weighted Hermite–Sobolev Hilbert space `HermiteSobolev k` and the
bounded bosonic shift operators `bosonicAnnihilPow d`, `bosonicRightInv d`, and
`bosonicCreatePow d` from Section 3.3.2 (`L1363–1491`) of Pierre Delplace,
*Berry-Chern monopoles and spectral flows* (`arXiv:2110.13024v1`, CC BY 4.0).

## Main definitions and results

* `sobolevWeight`, `HermiteSobolev`, `hermiteSobolevEll2Iso`, `HermiteSobolev.toLpCLM`,
  `HermiteSobolev.basis`: weighted `ℓ²(ℕ, ℂ)` Hilbert space `H_k` with weight `(n + 1)^k`,
  injective continuous embedding into `L²(ℝ, ℂ)`, and basis identification.
* `toLp_hermiteSchwartzC`: embeds `hermiteSchwartzC n` in `L²(ℝ, ℂ)` as `hermiteLpC n`.
* `bosonicAnnihilPow`, `bosonicRightInv`, `bosonicCreatePow`: bounded linear operators
  `H_d →L[ℂ] L²(ℝ, ℂ)` and right-inverse `L²(ℝ, ℂ) →L[ℂ] H_d`, with basis actions, right-inverse
  identity `bosonicAnnihilPow_comp_bosonicRightInv`, and surjectivity.
-/

public section

noncomputable section

open Complex MeasureTheory SchwartzMap
open scoped ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2110_13024

/-! ### Weighted Hermite–Sobolev Hilbert space `H_k` -/

/-- The Hermite–Sobolev weight `(n + 1)^k` on Hermite mode `n`. -/
def sobolevWeight (k n : ℕ) : ℝ := ((n : ℝ) + 1) ^ k

theorem sobolevWeight_def (k n : ℕ) : sobolevWeight k n = ((n : ℝ) + 1) ^ k := (rfl)
theorem sobolevWeight_pos (k n : ℕ) : 0 < sobolevWeight k n := by rw [sobolevWeight_def]; positivity
theorem one_le_sobolevWeight (k n : ℕ) : 1 ≤ sobolevWeight k n := by
  rw [sobolevWeight_def]; exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
@[simp] theorem sobolevWeight_zero (n : ℕ) : sobolevWeight 0 n = 1 := pow_zero _

/-- The weighted Hermite–Sobolev Hilbert space `H_k` of order `k`, realized via weighted `ℓ²(ℕ, ℂ)`
sequences `c_n = √((n + 1)^k) ⟨ψ_n, f⟩` embedded into `L²(ℝ, ℂ)`. -/
abbrev HermiteSobolev (_k : ℕ) : Type := lp (fun _ : ℕ ↦ ℂ) 2

/-- Underlying `ℓ²(ℕ, ℂ)` sequence of `f : HermiteSobolev k`. -/
def HermiteSobolev.toEll2 {k : ℕ} (f : HermiteSobolev k) : lp (fun _ : ℕ ↦ ℂ) 2 := f

@[simp] theorem HermiteSobolev.toEll2_def {k : ℕ} (f : HermiteSobolev k) : f.toEll2 = f := (rfl)

/-- Canonical linear isometry `HermiteSobolev k ≃ₗᵢ[ℂ] ℓ²(ℕ, ℂ)`. -/
def hermiteSobolevEll2Iso (k : ℕ) : HermiteSobolev k ≃ₗᵢ[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  LinearIsometryEquiv.refl ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
@[simp] theorem hermiteSobolevEll2Iso_apply (k : ℕ) (f : HermiteSobolev k) :
    hermiteSobolevEll2Iso k f = f.toEll2 := (rfl)
theorem hermiteSobolevEll2Iso_symm_apply (k : ℕ) (x : lp (fun _ : ℕ ↦ ℂ) 2) :
    ((hermiteSobolevEll2Iso k).symm x).toEll2 = x := (rfl)

private abbrev ell2C := lp (fun _ : ℕ ↦ ℂ) 2
private lemma lp_summable_sq (x : ell2C) : Summable fun n : ℕ ↦ ‖x n‖ ^ 2 := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp x).summable (by norm_num : 0 < (2 : ENNReal).toReal)
private lemma lp_norm_sq_eq_tsum (x : ell2C) : ∑' n : ℕ, ‖x n‖ ^ 2 = ‖x‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h; exact h.symm
private lemma lp_sum_le_mul_sq (x : ell2C) (t : Finset ℕ) (C : ℝ) :
    C ^ 2 * ∑ n ∈ t, ‖x n‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := calc
  C ^ 2 * ∑ n ∈ t, ‖x n‖ ^ 2 ≤ C ^ 2 * ∑' n : ℕ, ‖x n‖ ^ 2 :=
      mul_le_mul_of_nonneg_left ((lp_summable_sq x).sum_le_tsum _ fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _)
  _ = (C * ‖x‖) ^ 2 := by rw [lp_norm_sq_eq_tsum x]; ring
private lemma norm_real_mul_sq_le {r C : ℝ} (hC : 0 ≤ C) (hr : |r| ≤ C) (z : ℂ) :
    ‖(r : ℂ) * z‖ ^ 2 ≤ C ^ 2 * ‖z‖ ^ 2 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
  exact mul_le_mul_of_nonneg_right
    (sq_le_sq.mpr (by rw [abs_of_nonneg hC, abs_abs]; exact hr)) (sq_nonneg _)

private def ell2Mk (F : ell2C →ₗ[ℂ] (ℕ → ℂ)) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ x (s : Finset ℕ), ∑ n ∈ s, ‖F x n‖ ^ 2 ≤ (C * ‖x‖) ^ 2) : ell2C →L[ℂ] ell2C :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨F x, memℓp_gen' fun s ↦ by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hF x s⟩
      map_add' := fun x y ↦ by ext n; exact congrFun (F.map_add x y) n
      map_smul' := fun c x ↦ by ext n; exact congrFun (F.map_smul c x) n }
    C fun x ↦ by
      have hnorm : ‖(⟨F x, memℓp_gen' fun s ↦ by
          simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hF x s⟩ : ell2C)‖ ^ 2 =
          ∑' n : ℕ, ‖F x n‖ ^ 2 := (lp_norm_sq_eq_tsum _).symm
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (mul_nonneg hC (norm_nonneg x))]
      exact Real.sqrt_le_sqrt (hnorm ▸ Real.tsum_le_of_sum_le (fun _ ↦ sq_nonneg _) (hF x))

private def ell2DownShift (d : ℕ) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m, |w m| ≤ C) :
    ell2C →L[ℂ] ell2C :=
  ell2Mk ⟨⟨fun x m ↦ (w m : ℂ) * x (m + d), fun _ _ ↦ funext fun _ ↦ by simp [mul_add]⟩,
    fun _ _ ↦ funext fun _ ↦ by simp; ring⟩ C hC fun x s ↦ calc
    ∑ m ∈ s, ‖(w m : ℂ) * x (m + d)‖ ^ 2 ≤ ∑ m ∈ s, C ^ 2 * ‖x (m + d)‖ ^ 2 :=
        Finset.sum_le_sum fun m _ ↦ norm_real_mul_sq_le hC (hw m) _
    _ = C ^ 2 * ∑ n ∈ s.image (· + d), ‖x n‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]
    _ ≤ (C * ‖x‖) ^ 2 := lp_sum_le_mul_sq x _ C
private lemma ell2DownShift_apply (d : ℕ) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m, |w m| ≤ C)
    (x : ell2C) (m : ℕ) : ell2DownShift d w C hC hw x m = (w m : ℂ) * x (m + d) := (rfl)

private def ell2UpShift (d : ℕ) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m, |w m| ≤ C) :
    ell2C →L[ℂ] ell2C :=
  ell2Mk ⟨⟨fun x n ↦ if d ≤ n then (w (n - d) : ℂ) * x (n - d) else 0,
      fun _ _ ↦ funext fun n ↦ by simp only [Pi.add_apply, lp.coeFn_add]; split_ifs <;>
        simp [mul_add]⟩,
      fun _ _ ↦ funext fun n ↦ by
        simp only [Pi.smul_apply, lp.coeFn_smul, smul_eq_mul]
        split_ifs <;> simp [mul_left_comm]⟩ C hC fun x s ↦ calc
    ∑ n ∈ s, ‖(if d ≤ n then (w (n - d) : ℂ) * x (n - d) else 0)‖ ^ 2
      ≤ ∑ n ∈ s, if d ≤ n then C ^ 2 * ‖x (n - d)‖ ^ 2 else 0 := Finset.sum_le_sum fun n _ ↦ by
          split_ifs; exacts [norm_real_mul_sq_le hC (hw (n - d)) _, by simp]
    _ = C ^ 2 * ∑ m ∈ (s.filter (d ≤ ·)).image (· - d), ‖x m‖ ^ 2 := by
          rw [← Finset.sum_filter, Finset.mul_sum, Finset.sum_image fun a ha b hb _ ↦ by
            simp only [Finset.mem_coe, Finset.mem_filter] at ha hb; omega]
    _ ≤ (C * ‖x‖) ^ 2 := lp_sum_le_mul_sq x _ C
private lemma ell2UpShift_apply (d : ℕ) (w : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (hw : ∀ m, |w m| ≤ C)
    (x : ell2C) (n : ℕ) :
    ell2UpShift d w C hC hw x n = if d ≤ n then (w (n - d) : ℂ) * x (n - d) else 0 := (rfl)

private lemma invSqrtSobolev_le (k n : ℕ) : |(Real.sqrt (sobolevWeight k n))⁻¹| ≤ 1 := by
  have h1 : 1 ≤ Real.sqrt (sobolevWeight k n) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (one_le_sobolevWeight k n)
  rw [abs_of_pos (inv_pos.mpr (by linarith))]; exact inv_le_one_of_one_le₀ h1

/-- Continuous embedding `HermiteSobolev k →L[ℂ] L²(ℝ, ℂ)`. -/
def HermiteSobolev.toLpCLM (k : ℕ) : HermiteSobolev k →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((TauCeti.hermiteHilbertBasis ℂ).repr.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
    ((ell2DownShift 0 (fun n ↦ (Real.sqrt (sobolevWeight k n))⁻¹) 1 zero_le_one
      (invSqrtSobolev_le k)).comp ((hermiteSobolevEll2Iso k).toContinuousLinearEquiv : _ →L[ℂ] _))
/-- Underlying `L²(ℝ, ℂ)` function of `f : HermiteSobolev k`. -/
def HermiteSobolev.toLp {k : ℕ} (f : HermiteSobolev k) : Lp ℂ 2 (volume : Measure ℝ) :=
  HermiteSobolev.toLpCLM k f
@[simp] theorem HermiteSobolev.toLpCLM_apply (k : ℕ) (f : HermiteSobolev k) :
    HermiteSobolev.toLpCLM k f = f.toLp := (rfl)

theorem HermiteSobolev.inner_hermiteLpC_toLp (k : ℕ) (f : HermiteSobolev k) (n : ℕ) :
    ⟪hermiteLpC n, f.toLp⟫_ℂ = ((Real.sqrt (sobolevWeight k n) : ℂ)⁻¹) * f.toEll2 n := by
  rw [hermiteLpC_def, ← TauCeti.hermiteHilbertBasis_repr_apply]
  change ((TauCeti.hermiteHilbertBasis ℂ).repr (HermiteSobolev.toLpCLM k f)) n = _
  simp only [HermiteSobolev.toLpCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    (TauCeti.hermiteHilbertBasis ℂ).repr.apply_symm_apply, ell2DownShift_apply, add_zero,
    hermiteSobolevEll2Iso_apply, Complex.ofReal_inv]

theorem HermiteSobolev.toLpCLM_injective (k : ℕ) :
    Function.Injective (HermiteSobolev.toLpCLM k) := by
  intro f g h; ext n
  have hn := congrArg (fun u : Lp ℂ 2 (volume : Measure ℝ) ↦ ⟪hermiteLpC n, u⟫_ℂ) h
  simp only [HermiteSobolev.toLpCLM_apply, HermiteSobolev.inner_hermiteLpC_toLp,
    HermiteSobolev.toEll2_def] at hn
  exact mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr (sobolevWeight_pos k n)).ne')) hn

private lemma HermiteSobolev.weight_mul_inner_sq (k : ℕ) (f : HermiteSobolev k) (n : ℕ) :
    sobolevWeight k n * ‖⟪hermiteLpC n, f.toLp⟫_ℂ‖ ^ 2 = ‖f.toEll2 n‖ ^ 2 := by
  rw [HermiteSobolev.inner_hermiteLpC_toLp, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, inv_pow,
    Real.sq_sqrt (sobolevWeight_pos k n).le]
  field_simp [(sobolevWeight_pos k n).ne']

theorem HermiteSobolev.norm_toLp_le (k : ℕ) (f : HermiteSobolev k) : ‖f.toLp‖ ≤ ‖f‖ := by
  have hle : ‖f.toLp‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    rw [← TauCeti.tsum_norm_sq_inner_hermiteFunctionLp f.toLp,
      show ‖f‖ ^ 2 = ‖f.toEll2‖ ^ 2 from rfl, ← lp_norm_sq_eq_tsum f.toEll2]
    refine (TauCeti.summable_norm_sq_inner_hermiteFunctionLp f.toLp).tsum_le_tsum
      (fun n ↦ ?_) (lp_summable_sq f.toEll2)
    rw [← hermiteLpC_def, ← HermiteSobolev.weight_mul_inner_sq k f n]
    exact le_mul_of_one_le_left (sq_nonneg _) (one_le_sobolevWeight k n)
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (norm_nonneg f)]
  exact Real.sqrt_le_sqrt hle

theorem HermiteSobolev.summable_sobolev (k : ℕ) (f : HermiteSobolev k) :
    Summable fun n : ℕ ↦ sobolevWeight k n * ‖⟪hermiteLpC n, f.toLp⟫_ℂ‖ ^ 2 :=
  (lp_summable_sq f.toEll2).congr fun n ↦ (HermiteSobolev.weight_mul_inner_sq k f n).symm
theorem HermiteSobolev.norm_sq_eq_tsum (k : ℕ) (f : HermiteSobolev k) :
    ‖f‖ ^ 2 = ∑' n : ℕ, sobolevWeight k n * ‖⟪hermiteLpC n, f.toLp⟫_ℂ‖ ^ 2 := by
  rw [show ‖f‖ ^ 2 = ‖f.toEll2‖ ^ 2 from rfl, ← lp_norm_sq_eq_tsum f.toEll2]
  exact tsum_congr fun n ↦ (HermiteSobolev.weight_mul_inner_sq k f n).symm

theorem HermiteSobolev.inner_eq_tsum (k : ℕ) (f g : HermiteSobolev k) :
    ⟪f, g⟫_ℂ = ∑' n : ℕ, (sobolevWeight k n : ℂ) * starRingEnd ℂ ⟪hermiteLpC n, f.toLp⟫_ℂ *
      ⟪hermiteLpC n, g.toLp⟫_ℂ := by
  change ⟪f.toEll2, g.toEll2⟫_ℂ = _; rw [lp.inner_eq_tsum]; refine tsum_congr fun n ↦ ?_
  have hne : (Real.sqrt (sobolevWeight k n) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sobolevWeight_pos k n)).ne'
  simp only [HermiteSobolev.inner_hermiteLpC_toLp, RCLike.inner_apply, map_mul, map_inv₀,
    Complex.conj_ofReal]; field_simp [hne]
  rw [← Complex.ofReal_pow, Real.sq_sqrt (sobolevWeight_pos k n).le]

/-- The `n`-th Hermite state regarded as an element of `HermiteSobolev k`. -/
def HermiteSobolev.basis (k n : ℕ) : HermiteSobolev k :=
  lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (Real.sqrt (sobolevWeight k n) : ℂ)
theorem HermiteSobolev.toEll2_basis (k n : ℕ) :
    (HermiteSobolev.basis k n).toEll2 =
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (Real.sqrt (sobolevWeight k n) : ℂ)) := (rfl)
@[simp] theorem HermiteSobolev.toLp_basis (k n : ℕ) :
    (HermiteSobolev.basis k n).toLp = hermiteLpC n := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective; ext m
  rw [TauCeti.hermiteHilbertBasis_repr_apply, ← hermiteLpC_def,
    HermiteSobolev.inner_hermiteLpC_toLp, HermiteSobolev.toEll2_basis, hermiteLpC_def,
    TauCeti.hermiteHilbertBasis_repr_self, lp.single_apply, lp.single_apply]
  by_cases hmn : m = n
  · subst hmn; simp [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr (sobolevWeight_pos k m)).ne')]
  · simp [hmn]
theorem HermiteSobolev.norm_basis (k n : ℕ) :
    ‖HermiteSobolev.basis k n‖ = Real.sqrt (sobolevWeight k n) := by
  change ‖lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (Real.sqrt (sobolevWeight k n) : ℂ)‖ = _
  rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
theorem HermiteSobolev.basis_ne_zero (k n : ℕ) : HermiteSobolev.basis k n ≠ 0 := by
  rw [← norm_pos_iff, HermiteSobolev.norm_basis]; exact Real.sqrt_pos.mpr (sobolevWeight_pos k n)

/-- Each Schwartz Hermite state embeds in `L²` as `hermiteLpC n`. -/
theorem toLp_hermiteSchwartzC (n : ℕ) :
    (hermiteSchwartzC n).toLp 2 (volume : Measure ℝ) = hermiteLpC n := by
  rw [hermiteLpC_def]; refine MeasureTheory.Lp.ext ?_
  filter_upwards [SchwartzMap.coeFn_toLp (hermiteSchwartzC n) 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x hx1 hx2
  rw [hx1, hx2, hermiteSchwartzC_apply]; rfl

/-! ### Bounded bosonic shift operators `bosonicAnnihilPow` and `bosonicCreatePow` -/

private lemma sobolevWeight_eq_prod (d n : ℕ) :
    sobolevWeight d n = ∏ _r ∈ Finset.range d, ((n : ℝ) + 1) := by
  rw [sobolevWeight_def, Finset.prod_const, Finset.card_range]
private lemma prod_mul_le_range (d : ℕ) {a b : ℕ → ℝ}
    (h : ∀ r ∈ Finset.range d, 0 ≤ a r ∧ a r ≤ (d + 1 : ℝ) * b r) :
    ∏ r ∈ Finset.range d, a r ≤ (d + 1 : ℝ) ^ d * ∏ r ∈ Finset.range d, b r := by
  rw [show (d + 1 : ℝ) ^ d = ∏ _r ∈ Finset.range d, (d + 1 : ℝ) by
    rw [Finset.prod_const, Finset.card_range], ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun r hr ↦ (h r hr).1) (fun r hr ↦ (h r hr).2)

/-- Normalized ratio `√(∏_{r < d} (m + d - r)) / √((m + d + 1)^d)` for `bosonicAnnihilPow`. -/
def annihilRatio (d m : ℕ) : ℝ :=
  Real.sqrt (∏ r ∈ Finset.range d, ((m + d : ℝ) - r)) / Real.sqrt (sobolevWeight d (m + d))

theorem annihilRatio_def (d m : ℕ) :
    annihilRatio d m =
      Real.sqrt (∏ r ∈ Finset.range d, ((m + d : ℝ) - r)) / Real.sqrt (sobolevWeight d (m + d)) :=
  (rfl)

private lemma annihilRatio_bounds (d m : ℕ) :
    (Real.sqrt ((d + 1 : ℝ) ^ d))⁻¹ ≤ annihilRatio d m ∧ annihilRatio d m ≤ 1 := by
  have hw := sobolevWeight_eq_prod d (m + d); rw [Nat.cast_add] at hw
  have hwpos : 0 < Real.sqrt (sobolevWeight d (m + d)) :=
    Real.sqrt_pos.mpr (sobolevWeight_pos d (m + d))
  refine ⟨?_, ?_⟩
  · rw [annihilRatio, le_div_iff₀ hwpos, inv_mul_le_iff₀ (Real.sqrt_pos.mpr (by positivity)),
      ← Real.sqrt_mul (by positivity), hw]
    refine Real.sqrt_le_sqrt (prod_mul_le_range d fun r hr ↦ ⟨by positivity, ?_⟩)
    have hrd : (r : ℝ) + 1 ≤ d := by exact_mod_cast Finset.mem_range.mp hr
    have hdm : 0 ≤ (d : ℝ) * (m : ℝ) := by positivity
    nlinarith
  · rw [annihilRatio, div_le_one hwpos, hw]
    exact Real.sqrt_le_sqrt (Finset.prod_le_prod₀ (fun r hr ↦ by
      have : (r : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hr).le
      linarith [Nat.cast_nonneg (α := ℝ) m]) (fun r _ ↦ by linarith))

theorem annihilRatio_pos (d m : ℕ) : 0 < annihilRatio d m :=
  lt_of_lt_of_le (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))) (annihilRatio_bounds d m).1

private lemma abs_annihilRatio_le (d m : ℕ) : |annihilRatio d m| ≤ 1 := by
  rw [abs_of_pos (annihilRatio_pos d m)]; exact (annihilRatio_bounds d m).2

private lemma abs_inv_annihilRatio_le (d m : ℕ) :
    |(annihilRatio d m)⁻¹| ≤ Real.sqrt ((d + 1 : ℝ) ^ d) := by
  rw [abs_of_pos (inv_pos.mpr (annihilRatio_pos d m))]
  exact inv_le_of_inv_le₀ (Real.sqrt_pos.mpr (by positivity)) (annihilRatio_bounds d m).1

/-- Normalized ratio `√(∏_{r < d} (n + r + 1)) / √((n + 1)^d)` for `bosonicCreatePow`. -/
def createRatio (d n : ℕ) : ℝ :=
  Real.sqrt (∏ r ∈ Finset.range d, ((n : ℝ) + r + 1)) / Real.sqrt (sobolevWeight d n)

theorem createRatio_def (d n : ℕ) :
    createRatio d n =
      Real.sqrt (∏ r ∈ Finset.range d, ((n : ℝ) + r + 1)) / Real.sqrt (sobolevWeight d n) :=
  (rfl)

theorem createRatio_pos (d n : ℕ) : 0 < createRatio d n :=
  div_pos (Real.sqrt_pos.mpr (Finset.prod_pos fun _ _ ↦ by positivity))
    (Real.sqrt_pos.mpr (sobolevWeight_pos d n))

private lemma abs_createRatio_le (d n : ℕ) :
    |createRatio d n| ≤ Real.sqrt ((d + 1 : ℝ) ^ d) := by
  rw [abs_of_pos (createRatio_pos d n), createRatio,
    div_le_iff₀ (Real.sqrt_pos.mpr (sobolevWeight_pos d n)), ← Real.sqrt_mul (by positivity),
    sobolevWeight_eq_prod]
  refine Real.sqrt_le_sqrt (prod_mul_le_range d fun r hr ↦ ⟨by positivity, ?_⟩)
  have hrd : (r : ℝ) ≤ d := by exact_mod_cast (Finset.mem_range.mp hr).le
  have hdn : 0 ≤ (d : ℝ) * (n : ℝ) := by positivity
  nlinarith

/-- The `d`-fold bosonic lowering operator `a^d : HermiteSobolev d →L[ℂ] L²(ℝ, ℂ)`. -/
def bosonicAnnihilPow (d : ℕ) : HermiteSobolev d →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((TauCeti.hermiteHilbertBasis ℂ).repr.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
    ((ell2DownShift d (annihilRatio d) 1 zero_le_one (abs_annihilRatio_le d)).comp
      ((hermiteSobolevEll2Iso d).toContinuousLinearEquiv : _ →L[ℂ] _))
/-- Bounded right inverse of `bosonicAnnihilPow d` from `L²(ℝ, ℂ)` to `HermiteSobolev d`. -/
def bosonicRightInv (d : ℕ) : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] HermiteSobolev d :=
  ((hermiteSobolevEll2Iso d).symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
    ((ell2UpShift d (fun m ↦ (annihilRatio d m)⁻¹) (Real.sqrt ((d + 1 : ℝ) ^ d))
      (Real.sqrt_nonneg _) (abs_inv_annihilRatio_le d)).comp
      ((TauCeti.hermiteHilbertBasis ℂ).repr.toContinuousLinearEquiv : _ →L[ℂ] _))
/-- The `d`-fold bosonic raising operator `(a†)^d : HermiteSobolev d →L[ℂ] L²(ℝ, ℂ)`. -/
def bosonicCreatePow (d : ℕ) : HermiteSobolev d →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  ((TauCeti.hermiteHilbertBasis ℂ).repr.symm.toContinuousLinearEquiv : _ →L[ℂ] _).comp
    ((ell2UpShift d (createRatio d) (Real.sqrt ((d + 1 : ℝ) ^ d)) (Real.sqrt_nonneg _)
      (abs_createRatio_le d)).comp ((hermiteSobolevEll2Iso d).toContinuousLinearEquiv : _ →L[ℂ] _))

theorem repr_bosonicAnnihilPow (d : ℕ) (f : HermiteSobolev d) (m : ℕ) :
    ((TauCeti.hermiteHilbertBasis ℂ).repr (bosonicAnnihilPow d f)) m =
      (annihilRatio d m : ℂ) * f.toEll2 (m + d) := by
  simp only [bosonicAnnihilPow, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    (TauCeti.hermiteHilbertBasis ℂ).repr.apply_symm_apply, ell2DownShift_apply,
    hermiteSobolevEll2Iso_apply]
theorem repr_bosonicCreatePow (d : ℕ) (f : HermiteSobolev d) (n : ℕ) :
    ((TauCeti.hermiteHilbertBasis ℂ).repr (bosonicCreatePow d f)) n =
      if d ≤ n then (createRatio d (n - d) : ℂ) * f.toEll2 (n - d) else 0 := by
  simp only [bosonicCreatePow, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    (TauCeti.hermiteHilbertBasis ℂ).repr.apply_symm_apply, ell2UpShift_apply,
    hermiteSobolevEll2Iso_apply]

/-- Action of `bosonicAnnihilPow d` on the Hermite basis `HermiteSobolev.basis d p`. -/
theorem bosonicAnnihilPow_basis (d p : ℕ) :
    bosonicAnnihilPow d (HermiteSobolev.basis d p) =
      (Real.sqrt (∏ r ∈ Finset.range d, ((p : ℝ) - r)) : ℂ) • hermiteLpC (p - d) := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective; ext m
  rw [repr_bosonicAnnihilPow, HermiteSobolev.toEll2_basis, lp.single_apply, map_smul,
    hermiteLpC_def, TauCeti.hermiteHilbertBasis_repr_self, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.single_apply]
  simp only [Pi.single_apply]
  by_cases h : m + d = p
  · subst h
    have hw : (Real.sqrt (sobolevWeight d (m + d)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sobolevWeight_pos d (m + d))).ne'
    simp only [Nat.add_sub_cancel, ↓reduceIte, mul_one]
    rw [annihilRatio, Complex.ofReal_div, div_mul_cancel₀ _ hw, Nat.cast_add]
  · simp only [h, ↓reduceIte, mul_zero]
    by_cases hdp : d ≤ p
    · have hm : m ≠ p - d := by omega
      simp only [hm, ↓reduceIte, mul_zero]
    · have hprod : (∏ r ∈ Finset.range d, ((p : ℝ) - r)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr (by omega)) (sub_self (p : ℝ))
      rw [hprod, Real.sqrt_zero, Complex.ofReal_zero, zero_mul]

/-- Action of `bosonicCreatePow d` on the Hermite basis `HermiteSobolev.basis d p`. -/
theorem bosonicCreatePow_basis (d p : ℕ) :
    bosonicCreatePow d (HermiteSobolev.basis d p) =
      (Real.sqrt (∏ r ∈ Finset.range d, ((p : ℝ) + r + 1)) : ℂ) • hermiteLpC (p + d) := by
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective; ext n
  rw [repr_bosonicCreatePow, HermiteSobolev.toEll2_basis, lp.single_apply, map_smul,
    hermiteLpC_def, TauCeti.hermiteHilbertBasis_repr_self, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, lp.single_apply]
  simp only [Pi.single_apply]
  by_cases hn : n = p + d
  · subst hn
    have hw : (Real.sqrt (sobolevWeight d p) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (sobolevWeight_pos d p)).ne'
    simp only [Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, mul_one]
    rw [createRatio, Complex.ofReal_div, div_mul_cancel₀ _ hw]
  · simp only [hn, ↓reduceIte, mul_zero]
    by_cases hdn : d ≤ n
    · have hnd : n - d ≠ p := by omega
      simp only [hdn, hnd, ↓reduceIte, mul_zero]
    · simp only [hdn, ↓reduceIte]

/-- Right-inverse identity `bosonicAnnihilPow d ∘L bosonicRightInv d = id`. -/
theorem bosonicAnnihilPow_comp_bosonicRightInv (d : ℕ) :
    bosonicAnnihilPow d ∘L bosonicRightInv d =
      ContinuousLinearMap.id ℂ (Lp ℂ 2 (volume : Measure ℝ)) := by
  refine ContinuousLinearMap.ext fun u ↦ (TauCeti.hermiteHilbertBasis ℂ).repr.injective ?_
  ext m; rw [ContinuousLinearMap.comp_apply, repr_bosonicAnnihilPow]
  simp only [bosonicRightInv, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, hermiteSobolevEll2Iso_symm_apply,
    ell2UpShift_apply, Nat.le_add_left, ↓reduceIte, Nat.add_sub_cancel, Complex.ofReal_inv,
    ContinuousLinearMap.id_apply]
  exact mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.mpr (annihilRatio_pos d m).ne') _

theorem bosonicAnnihilPow_surjective (d : ℕ) : Function.Surjective (bosonicAnnihilPow d) :=
  fun u ↦ ⟨bosonicRightInv d u, by
    simpa using congrArg (· u) (bosonicAnnihilPow_comp_bosonicRightInv d)⟩

theorem range_bosonicAnnihilPow (d : ℕ) :
    LinearMap.range (bosonicAnnihilPow d : HermiteSobolev d →ₗ[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      ⊤ := LinearMap.range_eq_top_of_surjective _ (bosonicAnnihilPow_surjective d)

end Papers.arxiv_2110_13024

end
