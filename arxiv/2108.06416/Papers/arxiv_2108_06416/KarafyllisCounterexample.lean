module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Álvaro Castañeda, Ignacio Huerta, Gonzalo
   Robledo, "An application of a nonuniform global stability problem to the study of
   parametrized polynomial automorphisms", arXiv:2108.06416 (v8),
   https://arxiv.org/abs/2108.06416. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_06416.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.ODE.Gronwall

/-!
# Counterexamples to Proposition 1 (`arXiv:2108.06416v8` §2.1)

Formalizes two sharpness counterexamples for Proposition 1 (`\label{karaf}`) of
`arXiv:2108.06416v8`:

1. `prop1_converse_counterexample`: a smooth planar shear system showing that the paper's literal
   Definition 1 (`IsGNUAS`, `\label{DNU}`) without uniform boundedness and uniform attractivity on
   compact sets does not imply a `(\mathcal{KL}, \mathcal{N})` comparison bound.
2. `prop1_paper_kl_without_g1_counterexample`: a 1D system satisfying only the literal ODE
   hypotheses (`HasUniqueGlobalForwardSolutions g ∧ HasOriginEquilibrium g`, without `SatisfiesG1`)
   and admitting an `IsPaperClassKL` bound with `θ ≡ 1` that is not `IsGNUAS`.

## Main declarations

* `Papers.«arxiv-2108.06416».prop1_converse_counterexample`
* `Papers.«arxiv-2108.06416».prop1_paper_kl_without_g1_counterexample`

## Source correspondence

* `main.tex` (`arXiv:2108.06416v8`):
  `\label{referencial}`, `\label{DNU}`, `\label{karaf}`, `\label{referencial2}`.
-/

public section

namespace Papers.arxiv_2108_06416

open Filter Function MeasureTheory Set
open scoped NNReal Topology

local notation "Euc " n:arg => EuclideanSpace ℝ (Fin n)
local notation "Op " n:arg => EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)

/-! ### Counterexample to Converse of Proposition 1 under `IsGNUAS` (`\label{DNU}`) -/

section Prop1Counterexample

private noncomputable def mkEuc2 (u v : ℝ) : Euc 2 :=
  u • EuclideanSpace.single (0 : Fin 2) 1 + v • EuclideanSpace.single (1 : Fin 2) 1

private lemma mkEuc2_apply_zero (u v : ℝ) : mkEuc2 u v 0 = u := by
  simp [mkEuc2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

private lemma mkEuc2_apply_one (u v : ℝ) : mkEuc2 u v 1 = v := by
  simp [mkEuc2, PiLp.add_apply, PiLp.smul_apply, EuclideanSpace.single]

private lemma euc2_eq_mkEuc2 (x : Euc 2) : x = mkEuc2 (x 0) (x 1) := by
  ext i; fin_cases i
  · exact (mkEuc2_apply_zero _ _).symm
  · exact (mkEuc2_apply_one _ _).symm

private lemma norm_mkEuc2_le (u v : ℝ) : ‖mkEuc2 u v‖ ≤ |u| + |v| := by
  have he0 : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 0
  have he1 : ‖EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 1
  calc ‖mkEuc2 u v‖
    _ ≤ ‖u • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ +
          ‖v • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)‖ := norm_add_le _ _
    _ = |u| + |v| := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, he0, he1]; ring

private lemma abs_apply_le_norm_euc2 (x : Euc 2) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i

private def cubePos (u : ℝ) : ℝ := (max 0 u) ^ 3

private lemma hasDerivAt_cubePos (u : ℝ) : HasDerivAt cubePos (3 * (max 0 u) ^ 2) u := by
  rcases lt_trichotomy u 0 with hu | rfl | hu
  · have hev : cubePos =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hu] with y hy; simp [cubePos, max_eq_left hy.le]
    have h0 : 3 * (max 0 u) ^ 2 = 0 := by simp [max_eq_left hu.le]
    rw [h0]; exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [hasDerivAt_iff_tendsto]
    simp only [cubePos, max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero, mul_zero, smul_zero]
    refine squeeze_zero (fun _ ↦ by positivity) (fun y ↦ ?_)
      (by simpa using (continuous_abs.tendsto (0 : ℝ)).pow 2)
    by_cases hy : y = 0
    · simp [hy]
    · have hmax : |max 0 y| ≤ |y| := by
        rcases le_total 0 y with h | h
        · simp [max_eq_right h]
        · simp [max_eq_left h]
      simp_rw [Real.norm_eq_abs]
      rw [abs_pow]
      calc |y|⁻¹ * |max 0 y| ^ 3
        _ ≤ |y|⁻¹ * |y| ^ 3 := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) hmax 3) (inv_nonneg.mpr (abs_nonneg _))
        _ = |y| ^ 2 := by field_simp [abs_ne_zero.mpr hy]
        _ = y ^ 2 := sq_abs y
  · have hev : cubePos =ᶠ[𝓝 u] fun y ↦ y ^ 3 := by
      filter_upwards [Ioi_mem_nhds hu] with y hy; simp [cubePos, max_eq_right hy.le]
    have hpos : 3 * (max 0 u) ^ 2 = 3 * u ^ 2 := by simp [max_eq_right hu.le]
    rw [hpos]
    have hp : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * u ^ 2) u := by simpa using hasDerivAt_pow 3 u
    exact hp.congr_of_eventuallyEq hev

private lemma contDiff_cubePos : ContDiff ℝ 1 cubePos :=
  contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_cubePos u).differentiableAt, by
    have heq : deriv cubePos = fun u ↦ 3 * (max 0 u) ^ 2 :=
      funext fun u ↦ (hasDerivAt_cubePos u).deriv
    rw [heq]; fun_prop⟩

private def bumpFn (s : ℝ) : ℝ := cubePos (1 - 9 * s ^ 2)
private def bumpFnDeriv (s : ℝ) : ℝ := 3 * (max 0 (1 - 9 * s ^ 2)) ^ 2 * (-18 * s)

private lemma hasDerivAt_bumpFn (s : ℝ) : HasDerivAt bumpFn (bumpFnDeriv s) s := by
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - 9 * x ^ 2) (-18 * s) s := by
    convert ((hasDerivAt_const s (1 : ℝ)).sub ((hasDerivAt_pow 2 s).const_mul 9)) using 1; ring
  exact (hasDerivAt_cubePos (1 - 9 * s ^ 2)).comp s hinner

private lemma contDiff_bumpFn : ContDiff ℝ 1 bumpFn :=
  contDiff_cubePos.comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))

private lemma continuous_bumpFnDeriv : Continuous bumpFnDeriv := by
  unfold bumpFnDeriv; fun_prop

private lemma bumpFn_zero_val : bumpFn 0 = 1 := by simp [bumpFn, cubePos]

private lemma bumpFn_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 3 ≤ |s|) : bumpFn s = 0 := by
  have h1 : (1 / 3 : ℝ) ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
  rw [sq_abs] at h1
  simp [bumpFn, cubePos, max_eq_left (by linarith : 1 - 9 * s ^ 2 ≤ 0)]

private lemma bumpFnDeriv_eq_zero_of_abs_ge {s : ℝ} (hs : 1 / 3 ≤ |s|) : bumpFnDeriv s = 0 := by
  have h1 : (1 / 3 : ℝ) ^ 2 ≤ |s| ^ 2 := pow_le_pow_left₀ (by norm_num) hs 2
  rw [sq_abs] at h1
  simp [bumpFnDeriv, max_eq_left (by linarith : 1 - 9 * s ^ 2 ≤ 0)]

private noncomputable def shearCenter (k : ℕ) : ℝ := 1 - 1 / (2 : ℝ) ^ (k + 1)
private noncomputable def shearWidth (k : ℕ) : ℝ := 1 / (2 : ℝ) ^ (k + 3)
private lemma shearWidth_pos (k : ℕ) : 0 < shearWidth k := by dsimp only [shearWidth]; positivity

private noncomputable def shearIdx (t : ℝ) : ℕ := ⌊max (t - 1 / 2) 0⌋₊

private noncomputable def shearBump (t ξ : ℝ) : ℝ :=
  bumpFn (t - ((shearIdx t : ℝ) + 1)) *
    bumpFn ((ξ - shearCenter (shearIdx t)) / shearWidth (shearIdx t))

private noncomputable def shearBumpDt (t ξ : ℝ) : ℝ :=
  bumpFnDeriv (t - ((shearIdx t : ℝ) + 1)) *
    bumpFn ((ξ - shearCenter (shearIdx t)) / shearWidth (shearIdx t))

private lemma shearIdx_spec_le (t : ℝ) : (shearIdx t : ℝ) ≤ max (t - 1 / 2) 0 :=
  Nat.floor_le (le_max_right _ _)

private lemma shearIdx_spec_lt (t : ℝ) : max (t - 1 / 2) 0 < (shearIdx t : ℝ) + 1 :=
  Nat.lt_floor_add_one _

private lemma shearBump_eq_single_of_mem {t₀ t : ℝ} (ht : t ∈ Ioo (t₀ - 1 / 6) (t₀ + 1 / 6))
    (ξ : ℝ) :
    shearBump t ξ =
      bumpFn (t - ((shearIdx t₀ : ℝ) + 1)) *
        bumpFn ((ξ - shearCenter (shearIdx t₀)) / shearWidth (shearIdx t₀)) ∧
    shearBumpDt t ξ =
      bumpFnDeriv (t - ((shearIdx t₀ : ℝ) + 1)) *
        bumpFn ((ξ - shearCenter (shearIdx t₀)) / shearWidth (shearIdx t₀)) := by
  let m := shearIdx t
  let k₀ := shearIdx t₀
  by_cases hk : m = k₀
  · refine ⟨?_, ?_⟩ <;> dsimp only [shearBump, shearBumpDt] <;>
      simp only [show shearIdx t = m from rfl, show shearIdx t₀ = k₀ from rfl, hk]
  · have hm_le : (m : ℝ) ≤ max (t - 1 / 2) 0 := shearIdx_spec_le t
    have hm_lt : max (t - 1 / 2) 0 < (m : ℝ) + 1 := shearIdx_spec_lt t
    have hk_le : (k₀ : ℝ) ≤ max (t₀ - 1 / 2) 0 := shearIdx_spec_le t₀
    have hk_lt : max (t₀ - 1 / 2) 0 < (k₀ : ℝ) + 1 := shearIdx_spec_lt t₀
    have hfar : 1 / 3 ≤ |t - ((m : ℝ) + 1)| ∧ 1 / 3 ≤ |t - ((k₀ : ℝ) + 1)| := by
      rcases lt_or_gt_of_ne hk with hlt | hgt
      · have hmk : (m : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        have hk_pos : (1 : ℝ) ≤ (k₀ : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) m)]
        have ht0_pos : 0 ≤ t₀ - 1 / 2 := by
          by_contra hneg
          rw [max_eq_right (le_of_not_ge hneg)] at hk_le; linarith
        rw [max_eq_left ht0_pos] at hk_le
        have htm : t - 1 / 2 < (m : ℝ) + 1 := (le_max_left _ _).trans_lt hm_lt
        have htk : (k₀ : ℝ) ≤ t₀ - 1 / 2 := hk_le
        have hdiff_m : (1 / 3 : ℝ) ≤ t - ((m : ℝ) + 1) := by linarith [ht.1]
        have hdiff_k : (1 / 3 : ℝ) ≤ ((k₀ : ℝ) + 1) - t := by linarith [ht.1]
        exact ⟨by rw [abs_of_nonneg (by linarith)]; linarith,
          by rw [abs_of_nonpos (by linarith)]; linarith⟩
      · have hkm : (k₀ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        have hm_pos : (1 : ℝ) ≤ (m : ℝ) := by linarith [(Nat.cast_nonneg (α := ℝ) k₀)]
        have ht_pos : 0 ≤ t - 1 / 2 := by
          by_contra hneg
          rw [max_eq_right (le_of_not_ge hneg)] at hm_le; linarith
        rw [max_eq_left ht_pos] at hm_le
        have ht0_lt : t₀ - 1 / 2 < (k₀ : ℝ) + 1 := (le_max_left _ _).trans_lt hk_lt
        exact ⟨by rw [abs_of_nonpos (by linarith [ht.2])]; linarith [ht.2],
          by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.2]⟩
    refine ⟨?_, ?_⟩
    · dsimp only [shearBump]
      rw [bumpFn_eq_zero_of_abs_ge hfar.1, bumpFn_eq_zero_of_abs_ge hfar.2, zero_mul, zero_mul]
    · dsimp only [shearBumpDt]
      rw [bumpFnDeriv_eq_zero_of_abs_ge hfar.1, bumpFnDeriv_eq_zero_of_abs_ge hfar.2,
        zero_mul, zero_mul]

private lemma hasDerivAt_shearBump_left (t ξ : ℝ) :
    HasDerivAt (fun s ↦ shearBump s ξ) (shearBumpDt t ξ) t := by
  let k₀ := shearIdx t
  have hloc : HasDerivAt
      (fun s ↦ bumpFn (s - ((k₀ : ℝ) + 1)) * bumpFn ((ξ - shearCenter k₀) / shearWidth k₀))
      (bumpFnDeriv (t - ((k₀ : ℝ) + 1)) * bumpFn ((ξ - shearCenter k₀) / shearWidth k₀)) t :=
    ((hasDerivAt_bumpFn (t - ((k₀ : ℝ) + 1))).comp t
      ((hasDerivAt_id' t).sub_const ((k₀ : ℝ) + 1))).mul_const _ |>.congr_deriv (by ring)
  have heq_t := shearBump_eq_single_of_mem (t₀ := t) (t := t) ⟨by linarith, by linarith⟩ ξ
  rw [heq_t.2]
  refine hloc.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds (by linarith : t - 1 / 6 < t) (by linarith : t < t + 1 / 6)]
    with s hs
  exact (shearBump_eq_single_of_mem hs ξ).1

private lemma shearBump_eq_zero_of_abs_le_quarter {t ξ : ℝ} (hξ : |ξ| ≤ 1 / 4) :
    shearBump t ξ = 0 ∧ shearBumpDt t ξ = 0 := by
  let k := shearIdx t
  have hc : 1 / 2 ≤ shearCenter k := by
    dsimp only [shearCenter]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow]
  have hw : shearWidth k ≤ 1 / 8 := by
    dsimp only [shearWidth]
    have hpow : (8 : ℝ) ≤ (2 : ℝ) ^ (k + 3) := by
      have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 3 ≤ k + 3 by omega)
      norm_num at this; exact this
    exact one_div_le_one_div_of_le (by norm_num) hpow
  have hfar : 1 / 3 ≤ |(ξ - shearCenter k) / shearWidth k| := by
    rw [abs_div, abs_of_pos (shearWidth_pos k), le_div_iff₀ (shearWidth_pos k)]
    have hsub : 1 / 4 ≤ |ξ - shearCenter k| := by
      have := abs_le.mp hξ; rw [abs_of_nonpos (by linarith)]; linarith
    linarith
  refine ⟨?_, ?_⟩
  · dsimp only [shearBump]; rw [bumpFn_eq_zero_of_abs_ge hfar, mul_zero]
  · dsimp only [shearBumpDt]; rw [bumpFn_eq_zero_of_abs_ge hfar, mul_zero]

private noncomputable def shearField (t : ℝ) (x : Euc 2) : Euc 2 :=
  mkEuc2 (-(x 0)) (-(x 1) + shearBump t (Real.exp t * x 0) + shearBumpDt t (Real.exp t * x 0))

private noncomputable def shearFlow (t₀ : ℝ) (x₀ : Euc 2) (t : ℝ) : Euc 2 :=
  mkEuc2 (Real.exp (-(t - t₀)) * x₀ 0)
    (Real.exp (-(t - t₀)) * (x₀ 1 - shearBump t₀ (Real.exp t₀ * x₀ 0)) +
      shearBump t (Real.exp t₀ * x₀ 0))

private lemma hasDerivAt_shearFlow (t₀ : ℝ) (x₀ : Euc 2) (t : ℝ) :
    HasDerivAt (shearFlow t₀ x₀) (shearField t (shearFlow t₀ x₀ t)) t := by
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let ξ₀ : ℝ := Real.exp t₀ * x₀ 0
  have hd_exp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(s - t₀))) (-Real.exp (-(t - t₀))) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ -(s - t₀)) (-1) t := ((hasDerivAt_id' t).sub_const t₀).neg
    simpa using h1.exp
  have hd0 : HasDerivAt (fun s ↦ Real.exp (-(s - t₀)) * x₀ 0)
      (-(Real.exp (-(t - t₀)) * x₀ 0)) t :=
    (hd_exp.mul_const (x₀ 0)).congr_deriv (by ring)
  have hd1 : HasDerivAt
      (fun s ↦ Real.exp (-(s - t₀)) * (x₀ 1 - shearBump t₀ ξ₀) + shearBump s ξ₀)
      (-(Real.exp (-(t - t₀)) * (x₀ 1 - shearBump t₀ ξ₀) + shearBump t ξ₀) +
        shearBump t ξ₀ + shearBumpDt t ξ₀) t :=
    ((hd_exp.mul_const (x₀ 1 - shearBump t₀ ξ₀)).add
      (hasDerivAt_shearBump_left t ξ₀)).congr_deriv (by ring)
  have hexp_eq : Real.exp t * (shearFlow t₀ x₀ t 0) = ξ₀ := by
    dsimp only [shearFlow, ξ₀]
    rw [mkEuc2_apply_zero, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  have hval : shearField t (shearFlow t₀ x₀ t) =
      (-(Real.exp (-(t - t₀)) * x₀ 0)) • e₀ +
      (-(Real.exp (-(t - t₀)) * (x₀ 1 - shearBump t₀ ξ₀) + shearBump t ξ₀) +
        shearBump t ξ₀ + shearBumpDt t ξ₀) • e₁ := by
    dsimp only [shearField, mkEuc2, e₀, e₁]
    rw [hexp_eq, show shearFlow t₀ x₀ t 0 = Real.exp (-(t - t₀)) * x₀ 0 from mkEuc2_apply_zero _ _,
      show shearFlow t₀ x₀ t 1 =
        Real.exp (-(t - t₀)) * (x₀ 1 - shearBump t₀ ξ₀) + shearBump t ξ₀ from mkEuc2_apply_one _ _]
  rw [hval]
  exact (hd0.smul_const e₀).add (hd1.smul_const e₁)

private lemma isForwardSol_shearFlow (t₀ : ℝ) (x₀ : Euc 2) :
    IsForwardSol shearField t₀ x₀ (shearFlow t₀ x₀) := by
  rw [isForwardSol_iff]
  refine ⟨?_, fun t _ ↦ (hasDerivAt_shearFlow t₀ x₀ t).hasDerivWithinAt⟩
  dsimp only [shearFlow]
  simp only [sub_self, neg_zero, Real.exp_zero, one_mul, sub_add_cancel]
  exact (euc2_eq_mkEuc2 x₀).symm

private lemma satisfiesG1_shearField : SatisfiesG1 shearField := by
  rw [satisfiesG1_iff]
  let e₀ := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let c0 : Euc 2 →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 0
  let c1 : Euc 2 →L[ℝ] ℝ := PiLp.proj (2 : ENNReal) (fun _ : Fin 2 ↦ ℝ) 1
  refine ⟨?_, ?_, ?_, fun t₀ _ x₀ ↦ ⟨shearFlow t₀ x₀, isForwardSol_shearFlow t₀ x₀⟩⟩
  · intro p _
    let k₀ := shearIdx p.1
    let locF : ℝ × Euc 2 → Euc 2 := fun q ↦
      (-(q.2 0)) • e₀ +
      (-(q.2 1) +
        bumpFn (q.1 - ((k₀ : ℝ) + 1)) *
          bumpFn ((Real.exp q.1 * q.2 0 - shearCenter k₀) / shearWidth k₀) +
        bumpFnDeriv (q.1 - ((k₀ : ℝ) + 1)) *
          bumpFn ((Real.exp q.1 * q.2 0 - shearCenter k₀) / shearWidth k₀)) • e₁
    have hloc_cont : Continuous locF := by
      have hb := contDiff_bumpFn.continuous
      have hbd := continuous_bumpFnDeriv
      have hcoord0 : Continuous (fun q : ℝ × Euc 2 ↦ q.2 0) :=
        c0.continuous.comp continuous_snd
      have hcoord1 : Continuous (fun q : ℝ × Euc 2 ↦ q.2 1) :=
        c1.continuous.comp continuous_snd
      dsimp only [locF]; fun_prop
    have hev : Function.uncurry shearField =ᶠ[𝓝 p] locF := by
      filter_upwards [prod_mem_nhds (Ioo_mem_nhds (by linarith : p.1 - 1 / 6 < p.1)
        (by linarith : p.1 < p.1 + 1 / 6)) univ_mem] with q hq
      have hsq := shearBump_eq_single_of_mem hq.1 (Real.exp q.1 * q.2 0)
      dsimp only [Function.uncurry, shearField, mkEuc2, locF, e₀, e₁]
      rw [hsq.1, hsq.2]
    exact (hloc_cont.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt
  · intro t _
    let k := shearIdx t
    have harg : ContDiff ℝ 1 (fun x : Euc 2 ↦ (Real.exp t * x 0 - shearCenter k) / shearWidth k) :=
      ((contDiff_const.mul c0.contDiff).sub contDiff_const).div_const _
    have hcomp : ContDiff ℝ 1 (fun x : Euc 2 ↦
        bumpFn ((Real.exp t * x 0 - shearCenter k) / shearWidth k)) := contDiff_bumpFn.comp harg
    exact ((c0.contDiff.neg).smul contDiff_const).add
      ((((c1.contDiff.neg).add (contDiff_const.mul hcomp)).add (contDiff_const.mul hcomp)).smul
        contDiff_const)
  · intro p _
    let k₀ := shearIdx p.1
    let derivOp : ℝ × Euc 2 → Op 2 := fun q ↦
      (-c0).smulRight e₀ +
      (-c1 +
        ((bumpFn (q.1 - ((k₀ : ℝ) + 1)) + bumpFnDeriv (q.1 - ((k₀ : ℝ) + 1))) *
          bumpFnDeriv ((Real.exp q.1 * q.2 0 - shearCenter k₀) / shearWidth k₀) *
          (Real.exp q.1 / shearWidth k₀)) • c0).smulRight e₁
    have hderivOp_cont : Continuous derivOp := by
      have hb := contDiff_bumpFn.continuous
      have hbd := continuous_bumpFnDeriv
      have hcoord0 : Continuous (fun q : ℝ × Euc 2 ↦ q.2 0) := c0.continuous.comp continuous_snd
      have hsr : Continuous (fun f : Euc 2 →L[ℝ] ℝ ↦ f.smulRight e₁) :=
        ((ContinuousLinearMap.smulRightL ℝ (Euc 2) (Euc 2)).flip e₁).continuous
      dsimp only [derivOp]
      refine continuous_const.add (hsr.comp (continuous_const.add ?_))
      exact ((by fun_prop : Continuous fun q : ℝ × Euc 2 ↦
        (bumpFn (q.1 - ((k₀ : ℝ) + 1)) + bumpFnDeriv (q.1 - ((k₀ : ℝ) + 1))) *
          bumpFnDeriv ((Real.exp q.1 * q.2 0 - shearCenter k₀) / shearWidth k₀) *
          (Real.exp q.1 / shearWidth k₀))).smul continuous_const
    have hev : (fun q : ℝ × Euc 2 ↦ fderiv ℝ (shearField q.1) q.2) =ᶠ[𝓝 p] derivOp := by
      filter_upwards [prod_mem_nhds (Ioo_mem_nhds (by linarith : p.1 - 1 / 6 < p.1)
        (by linarith : p.1 < p.1 + 1 / 6)) univ_mem] with q hq
      have hsq := shearBump_eq_single_of_mem hq.1
      have hfd : HasFDerivAt (shearField q.1) (derivOp q) q.2 := by
        have harg : HasFDerivAt (fun x : Euc 2 ↦
            (Real.exp q.1 * x 0 - shearCenter k₀) / shearWidth k₀)
            ((Real.exp q.1 / shearWidth k₀) • c0) q.2 := by
          have hsub : HasFDerivAt (fun x : Euc 2 ↦ Real.exp q.1 * x 0 - shearCenter k₀)
              (Real.exp q.1 • c0) q.2 :=
            (c0.hasFDerivAt.const_mul (Real.exp q.1)).sub_const (shearCenter k₀)
          refine (hsub.const_mul (shearWidth k₀)⁻¹).congr_fderiv ?_ |>.congr_of_eventuallyEq ?_
          · ext v; simp only [smul_apply, smul_eq_mul]; ring
          · filter_upwards with x; ring
        have hbump_x : HasFDerivAt
            (fun x : Euc 2 ↦ bumpFn ((Real.exp q.1 * x 0 - shearCenter k₀) / shearWidth k₀))
            ((bumpFnDeriv ((Real.exp q.1 * q.2 0 - shearCenter k₀) / shearWidth k₀) *
              (Real.exp q.1 / shearWidth k₀)) • c0) q.2 := by
          refine ((hasDerivAt_bumpFn _).hasFDerivAt.comp q.2 harg).congr_fderiv ?_
          ext v; simp only [ContinuousLinearMap.comp_apply, smul_apply,
            ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]; ring
        have hlin_comb : HasFDerivAt
            (fun x : Euc 2 ↦ -(x 1) +
              bumpFn (q.1 - ((k₀ : ℝ) + 1)) *
                bumpFn ((Real.exp q.1 * x 0 - shearCenter k₀) / shearWidth k₀) +
              bumpFnDeriv (q.1 - ((k₀ : ℝ) + 1)) *
                bumpFn ((Real.exp q.1 * x 0 - shearCenter k₀) / shearWidth k₀))
            (-c1 +
              ((bumpFn (q.1 - ((k₀ : ℝ) + 1)) + bumpFnDeriv (q.1 - ((k₀ : ℝ) + 1))) *
                bumpFnDeriv ((Real.exp q.1 * q.2 0 - shearCenter k₀) / shearWidth k₀) *
                (Real.exp q.1 / shearWidth k₀)) • c0) q.2 := by
          refine ((c1.hasFDerivAt.neg.add (hbump_x.const_mul (bumpFn (q.1 - ((k₀ : ℝ) + 1))))).add
            (hbump_x.const_mul (bumpFnDeriv (q.1 - ((k₀ : ℝ) + 1))))).congr_fderiv ?_
          ext v; simp only [add_apply, neg_apply, smul_apply, smul_eq_mul]; ring
        have heq_fn : shearField q.1 = fun x : Euc 2 ↦
            (-(x 0)) • e₀ +
            (-(x 1) +
              bumpFn (q.1 - ((k₀ : ℝ) + 1)) *
                bumpFn ((Real.exp q.1 * x 0 - shearCenter k₀) / shearWidth k₀) +
              bumpFnDeriv (q.1 - ((k₀ : ℝ) + 1)) *
                bumpFn ((Real.exp q.1 * x 0 - shearCenter k₀) / shearWidth k₀)) • e₁ := by
          ext x : 1
          have hsqx := hsq (Real.exp q.1 * x 0)
          dsimp only [shearField, mkEuc2, e₀, e₁]
          rw [hsqx.1, hsqx.2]
        rw [heq_fn]
        exact (c0.hasFDerivAt.neg.smul_const e₀).add (hlin_comb.smul_const e₁)
      exact hfd.fderiv
    exact (hderivOp_cont.continuousAt.congr_of_eventuallyEq hev).continuousWithinAt

private lemma satisfiesG2_shearField : SatisfiesG2 shearField := by
  rw [satisfiesG2_iff]
  intro t _
  have h0 : |Real.exp t * (0 : Euc 2) 0| ≤ 1 / 4 := by norm_num
  have hsb := shearBump_eq_zero_of_abs_le_quarter (t := t) h0
  dsimp only [shearField, mkEuc2]; rw [hsb.1, hsb.2]; simp

private lemma shearWidth_third_le (k : ℕ) :
    (1 / 3 : ℝ) * shearWidth k ≤ 1 / (2 : ℝ) ^ (k + 1) := by
  dsimp only [shearWidth]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k + 1) := by positivity
  have hpow : (2 : ℝ) ^ (k + 3) = (2 : ℝ) ^ (k + 1) * 4 := by ring
  rw [hpow, show (1 / 3 : ℝ) * (1 / ((2 : ℝ) ^ (k + 1) * 4)) =
    (1 / 12 : ℝ) * (1 / (2 : ℝ) ^ (k + 1)) by ring]
  nlinarith [one_div_pos.mpr hpos]

private lemma shearPoint_norm_lt_one (k : ℕ) : ‖mkEuc2 (shearCenter k) 0‖ < 1 := by
  have hnorm : ‖mkEuc2 (shearCenter k) 0‖ ≤ |shearCenter k| + |0| := norm_mkEuc2_le _ _
  have hc_pos : 0 < shearCenter k := by
    dsimp only [shearCenter]
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_pos k)
    linarith [one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hpow]
  have hc_lt1 : shearCenter k < 1 := by
    dsimp only [shearCenter]; linarith [show (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) by positivity]
  rw [abs_of_pos hc_pos, abs_zero, add_zero] at hnorm
  exact hnorm.trans_lt hc_lt1

private lemma shearFlow_peak_ge_one (k : ℕ) :
    1 ≤ ‖shearFlow 0 (mkEuc2 (shearCenter k) 0) ((k : ℝ) + 1)‖ := by
  let xk : Euc 2 := mkEuc2 (shearCenter k) 0
  have hsb0 : shearBump 0 (Real.exp 0 * xk 0) = 0 := by
    dsimp only [shearBump]
    have hfar : 1 / 3 ≤ |0 - ((shearIdx 0 : ℝ) + 1)| := by
      rw [abs_of_nonpos (by linarith [(Nat.cast_nonneg (α := ℝ) (shearIdx 0))])]
      linarith [(Nat.cast_nonneg (α := ℝ) (shearIdx 0))]
    rw [bumpFn_eq_zero_of_abs_ge hfar, zero_mul]
  have hidx : shearIdx ((k : ℝ) + 1) = k := by
    dsimp only [shearIdx]
    have hpos : 0 ≤ ((k : ℝ) + 1) - 1 / 2 := by linarith [(Nat.cast_nonneg (α := ℝ) k)]
    rw [max_eq_left hpos]
    exact (Nat.floor_eq_iff hpos).mpr ⟨by linarith, by linarith⟩
  have hsbk : shearBump ((k : ℝ) + 1) (Real.exp 0 * xk 0) = 1 := by
    dsimp only [shearBump, xk]
    rw [hidx, Real.exp_zero, one_mul, mkEuc2_apply_zero, sub_self, sub_self, zero_div,
      bumpFn_zero_val, mul_one]
  have hy1 : shearFlow 0 xk ((k : ℝ) + 1) 1 = 1 := by
    dsimp only [shearFlow]
    rw [mkEuc2_apply_one, hsb0, hsbk, mkEuc2_apply_one]; ring
  calc (1 : ℝ) = |shearFlow 0 xk ((k : ℝ) + 1) 1| := by rw [hy1, abs_one]
    _ ≤ ‖shearFlow 0 xk ((k : ℝ) + 1)‖ := abs_apply_le_norm_euc2 _ 1

private lemma isGNUAS_shearField : IsGNUAS shearField := by
  rw [isGNUAS_iff]
  have huniq := satisfiesG1_shearField.hasUniqueGlobalForwardSolutions
  refine ⟨?_, ?_⟩
  · intro t₀ ht₀ η hη
    let δ : ℝ := min (Real.exp (-t₀) / 4) (η / 2)
    refine ⟨δ, lt_min (div_pos (Real.exp_pos _) (by norm_num)) (half_pos hη),
      fun x₀ hx₀ x hx t ht ↦ ?_⟩
    rw [eqOn_forwardSol_of_isForwardSol huniq ht₀ hx ht,
      ← eqOn_forwardSol_of_isForwardSol huniq ht₀ (isForwardSol_shearFlow t₀ x₀) ht]
    have hξ0 : |Real.exp t₀ * x₀ 0| ≤ 1 / 4 := by
      calc |Real.exp t₀ * x₀ 0|
        _ = Real.exp t₀ * |x₀ 0| := by rw [abs_mul, abs_of_pos (Real.exp_pos t₀)]
        _ ≤ Real.exp t₀ * ‖x₀‖ :=
            mul_le_mul_of_nonneg_left (abs_apply_le_norm_euc2 x₀ 0) (Real.exp_pos t₀).le
        _ ≤ Real.exp t₀ * (Real.exp (-t₀) / 4) :=
            mul_le_mul_of_nonneg_left (hx₀.le.trans (min_le_left _ _)) (Real.exp_pos t₀).le
        _ = 1 / 4 := by
            rw [mul_div_assoc', ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_div]
    dsimp only [shearFlow]
    rw [(shearBump_eq_zero_of_abs_le_quarter (t := t₀) hξ0).1,
      (shearBump_eq_zero_of_abs_le_quarter (t := t) hξ0).1, sub_zero, add_zero]
    have hexp1 : Real.exp (-(t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    calc ‖mkEuc2 (Real.exp (-(t - t₀)) * x₀ 0) (Real.exp (-(t - t₀)) * x₀ 1)‖
      _ ≤ |Real.exp (-(t - t₀)) * x₀ 0| + |Real.exp (-(t - t₀)) * x₀ 1| := norm_mkEuc2_le _ _
      _ = Real.exp (-(t - t₀)) * |x₀ 0| + Real.exp (-(t - t₀)) * |x₀ 1| := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      _ ≤ 1 * ‖x₀‖ + 1 * ‖x₀‖ :=
          add_le_add (mul_le_mul hexp1 (abs_apply_le_norm_euc2 x₀ 0) (abs_nonneg _) zero_le_one)
            (mul_le_mul hexp1 (abs_apply_le_norm_euc2 x₀ 1) (abs_nonneg _) zero_le_one)
      _ < η := by linarith [hx₀.trans_le (min_le_right _ _)]
  · intro t₀ ht₀ x₀ x hx
    let ξ₀ : ℝ := Real.exp t₀ * x₀ 0
    have hevent_zero : ∃ T_cut : ℝ, ∀ t : ℝ, T_cut ≤ t → shearBump t ξ₀ = 0 := by
      rcases le_or_gt 1 ξ₀ with hge1 | hlt1
      · refine ⟨0, fun t _ ↦ ?_⟩
        let k := shearIdx t
        have hpos_p : (0 : ℝ) < 1 / (2 : ℝ) ^ (k + 1) := by positivity
        have hfar : 1 / 3 ≤ |(ξ₀ - shearCenter k) / shearWidth k| := by
          rw [abs_div, abs_of_pos (shearWidth_pos k), le_div_iff₀ (shearWidth_pos k)]
          have hsub : 1 / (2 : ℝ) ^ (k + 1) ≤ |ξ₀ - shearCenter k| := by
            have hd : 0 ≤ ξ₀ - shearCenter k := by dsimp only [shearCenter]; linarith
            rw [abs_of_nonneg hd]; dsimp only [shearCenter]; linarith
          exact (shearWidth_third_le k).trans hsub
        dsimp only [shearBump]; rw [bumpFn_eq_zero_of_abs_ge hfar, mul_zero]
      · obtain ⟨K, hK⟩ := exists_nat_gt (2 / (1 - ξ₀))
        have hK_small : 1 / (2 : ℝ) ^ (K + 1) ≤ (1 - ξ₀) / 2 := by
          have hpow_ge : (K : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by
            exact_mod_cast (Nat.lt_two_pow_self (n := K + 1)).le
          have h1 : 2 < (1 - ξ₀) * (K : ℝ) := (div_lt_iff₀' (by linarith)).mp hK
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        refine ⟨(K : ℝ) + 2, fun t ht ↦ ?_⟩
        let k := shearIdx t
        have hk_ge : K ≤ k :=
          Nat.le_floor ((by linarith : (K : ℝ) ≤ t - 1 / 2).trans (le_max_left _ _))
        have hfar : 1 / 3 ≤ |(ξ₀ - shearCenter k) / shearWidth k| := by
          rw [abs_div, abs_of_pos (shearWidth_pos k), le_div_iff₀ (shearWidth_pos k)]
          have hpow_le : 1 / (2 : ℝ) ^ (k + 1) ≤ 1 / (2 : ℝ) ^ (K + 1) :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
          have hsub : (1 - ξ₀) / 2 ≤ |ξ₀ - shearCenter k| := by
            have hd : ξ₀ - shearCenter k ≤ -((1 - ξ₀) / 2) := by
              dsimp only [shearCenter]; linarith
            rw [abs_of_nonpos (by linarith)]; linarith
          exact (shearWidth_third_le k).trans (hpow_le.trans (hK_small.trans hsub))
        dsimp only [shearBump]; rw [bumpFn_eq_zero_of_abs_ge hfar, mul_zero]
    obtain ⟨T_cut, hT_cut⟩ := hevent_zero
    rw [tendsto_zero_iff_norm_tendsto_zero]
    let C : ℝ := |x₀ 0| + |x₀ 1 - shearBump t₀ ξ₀|
    have hlim : Tendsto (fun t : ℝ ↦ C * Real.exp (-(t - t₀))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ -(t - t₀)) atTop atBot :=
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using (Real.tendsto_exp_atBot.comp h1).const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (max t₀ T_cut)] with t ht
    have ht_ge : t₀ ≤ t := (le_max_left t₀ T_cut).trans ht
    rw [eqOn_forwardSol_of_isForwardSol huniq ht₀ hx ht_ge,
      ← eqOn_forwardSol_of_isForwardSol huniq ht₀ (isForwardSol_shearFlow t₀ x₀) ht_ge]
    dsimp only [shearFlow]
    rw [hT_cut t ((le_max_right t₀ T_cut).trans ht), add_zero]
    calc ‖mkEuc2 (Real.exp (-(t - t₀)) * x₀ 0)
          (Real.exp (-(t - t₀)) * (x₀ 1 - shearBump t₀ ξ₀))‖
      _ ≤ |Real.exp (-(t - t₀)) * x₀ 0| +
            |Real.exp (-(t - t₀)) * (x₀ 1 - shearBump t₀ ξ₀)| := norm_mkEuc2_le _ _
      _ = C * Real.exp (-(t - t₀)) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]; dsimp only [C]; ring

/-- **Counterexample to the converse of Proposition 1 (`\label{karaf}`) under `\label{DNU}`**:
there exists a vector field `g : ℝ → ℝ² → ℝ²` satisfying `(G1)`, `(G2)`, and `IsGNUAS g`
(`\label{DNU}`), together with initial states `x_k` (`‖x_k‖ < 1`) at `t₀ = 0` whose trajectories
reach `‖forwardSol g 0 x_k (k + 1)‖ ≥ 1`, so no `IsPaperClassKL` function `β` and `IsClassN`
function `θ` can satisfy `‖x(t)‖ ≤ β(θ(t₀) ‖x₀‖, t - t₀)`. -/
theorem prop1_converse_counterexample :
    ∃ g : ℝ → Euc 2 → Euc 2,
      SatisfiesG1 g ∧ SatisfiesG2 g ∧ IsGNUAS g ∧
      (∀ k : ℕ, ∃ x₀ : Euc 2, ‖x₀‖ < 1 ∧ 1 ≤ ‖forwardSol g 0 x₀ ((k : ℝ) + 1)‖) ∧
      ¬ ∃ β : ℝ → ℝ → ℝ, ∃ θ : ℝ → ℝ, IsPaperClassKL β ∧ IsClassN θ ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc 2, ∀ x : ℝ → Euc 2,
          IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (θ t₀ * ‖x₀‖) (t - t₀) := by
  refine ⟨shearField, satisfiesG1_shearField, satisfiesG2_shearField, isGNUAS_shearField, ?_, ?_⟩
  · intro k
    refine ⟨mkEuc2 (shearCenter k) 0, shearPoint_norm_lt_one k, ?_⟩
    have heq := eqOn_forwardSol_of_isForwardSol
      satisfiesG1_shearField.hasUniqueGlobalForwardSolutions le_rfl
      (isForwardSol_shearFlow 0 (mkEuc2 (shearCenter k) 0)) (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    rw [← heq]; exact shearFlow_peak_ge_one k
  · rintro ⟨β, θ, hβ, hθ, hbnd⟩
    rw [isPaperClassKL_iff] at hβ; rw [isClassN_iff] at hθ
    have hθ0 : 0 < θ 0 := hθ.1 0 le_rfl
    obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp (hβ.2 (θ 0) hθ0.le).2 (1 / 2) (by norm_num)
    let k : ℕ := ⌊max K 0⌋₊
    let xk : Euc 2 := mkEuc2 (shearCenter k) 0
    have hupper := hbnd 0 le_rfl xk (shearFlow 0 xk) (isForwardSol_shearFlow 0 xk)
      ((k : ℝ) + 1) (by positivity)
    rw [sub_zero] at hupper
    have hmono : β (θ 0 * ‖xk‖) ((k : ℝ) + 1) ≤ β (θ 0) ((k : ℝ) + 1) :=
      (hβ.1 ((k : ℝ) + 1) (by positivity)).2
        (mul_nonneg hθ0.le (norm_nonneg xk)) hθ0.le (by nlinarith [shearPoint_norm_lt_one k])
    have hlim_k := hK ((k : ℝ) + 1) ((le_max_left K 0).trans (Nat.lt_floor_add_one _).le)
    have hβ_nonneg : 0 ≤ β (θ 0) ((k : ℝ) + 1) := by
      have hmono0 : β 0 ((k : ℝ) + 1) ≤ β (θ 0) ((k : ℝ) + 1) :=
        (hβ.1 ((k : ℝ) + 1) (by positivity)).2 le_rfl hθ0.le hθ0.le
      rwa [(hβ.1 ((k : ℝ) + 1) (by positivity)).1] at hmono0
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hβ_nonneg] at hlim_k
    linarith [shearFlow_peak_ge_one k]

end Prop1Counterexample

/-! ### Counterexample to Proposition 1 without `(G1)` under `IsPaperClassKL` -/

section Prop1PaperKLWithoutG1Counterexample

private noncomputable def e0_1 : Euc 1 := EuclideanSpace.single (0 : Fin 1) 1

private lemma e0_1_apply : e0_1 0 = 1 := by simp [e0_1]

private lemma norm_e0_1 : ‖e0_1‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 1)).1 0

private lemma norm_smul_e0_1 (c : ℝ) : ‖c • e0_1‖ = |c| := by
  rw [norm_smul, Real.norm_eq_abs, norm_e0_1, mul_one]

private lemma eq_smul_e0_1 (x : Euc 1) : x = (x 0) • e0_1 := by
  ext i; rw [Subsingleton.elim i 0]; simp [e0_1]

private lemma smul_e0_1_apply (c : ℝ) : (c • e0_1) 0 = c := by simp [e0_1]

private noncomputable def h1D (u : ℝ) : ℝ := u * max (1 / 2 - |u|) 0

private lemma h1D_zero : h1D 0 = 0 := by simp [h1D]

private lemma h1D_neg (u : ℝ) : h1D (-u) = -h1D u := by simp [h1D, abs_neg, neg_mul]

private lemma h1D_eq_zero_of_abs_ge {u : ℝ} (hu : 1 / 2 ≤ |u|) : h1D u = 0 := by
  rw [h1D, max_eq_right (by linarith : 1 / 2 - |u| ≤ 0), mul_zero]

private lemma h1D_of_mem_Icc {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    h1D u = u * (1 / 2 - u) := by
  rw [h1D, abs_of_nonneg hu0, max_eq_left (by linarith : 0 ≤ 1 / 2 - u)]

private lemma abs_h1D_sub_le (u v : ℝ) : |h1D u - h1D v| ≤ (1 / 2) * |u - v| := by
  let clamp : ℝ → ℝ := fun z ↦ max (-(1 / 2)) (min (1 / 2) z)
  have hclamp_eq : ∀ z : ℝ, h1D (clamp z) = h1D z := fun z ↦ by
    rcases lt_trichotomy z (-(1 / 2)) with hz | rfl | hz
    · have hcz : clamp z = -(1 / 2) := by
        dsimp only [clamp]
        rw [min_eq_right (by linarith), max_eq_left hz.le]
      rw [hcz, h1D_eq_zero_of_abs_ge (by norm_num),
        h1D_eq_zero_of_abs_ge (by rw [abs_of_neg (by linarith)]; linarith)]
    · have hcz : clamp (-(1 / 2)) = -(1 / 2) := by
        dsimp only [clamp]; norm_num
      rw [hcz]
    · rcases le_or_gt z (1 / 2) with hz2 | hz2
      · have hcz : clamp z = z := by
          dsimp only [clamp]; rw [min_eq_right hz2, max_eq_right hz.le]
        rw [hcz]
      · have hcz : clamp z = 1 / 2 := by
          dsimp only [clamp]; rw [min_eq_left hz2.le, max_eq_right (by norm_num)]
        rw [hcz, h1D_eq_zero_of_abs_ge (by norm_num),
          h1D_eq_zero_of_abs_ge (by rw [abs_of_pos (by linarith)]; linarith)]
  have hclamp_abs : ∀ z : ℝ, |clamp z| ≤ 1 / 2 := fun z ↦ by
    rw [abs_le]; exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_lip : ∀ a b : ℝ, |clamp a - clamp b| ≤ |a - b| := by
    have hmono : ∀ a b : ℝ, clamp a ≤ clamp b + |a - b| := fun a b ↦ by
      refine max_le
        (by linarith [le_max_left (-(1 / 2 : ℝ)) (min (1 / 2) b), abs_nonneg (a - b)]) ?_
      have hmin : min (1 / 2) a ≤ min (1 / 2) b + |a - b| := by
        rcases le_total (1 / 2) b with hb | hb
        · rw [min_eq_left hb]
          linarith [min_le_left (1 / 2 : ℝ) a, abs_nonneg (a - b)]
        · rw [min_eq_right hb]
          linarith [min_le_right (1 / 2 : ℝ) a, le_abs_self (a - b)]
      linarith [hmin, le_max_right (-(1 / 2 : ℝ)) (min (1 / 2) b)]
    intro a b; rw [abs_sub_le_iff]
    exact ⟨by linarith [hmono a b], by linarith [hmono b a, abs_sub_comm a b]⟩
  have hsym : ∀ a b : ℝ, 0 ≤ a → a ≤ 1 / 2 → -(1 / 2) ≤ b → b ≤ a →
      |h1D a - h1D b| ≤ (1 / 2) * (a - b) := fun a b ha0 ha1 hb1 hba ↦ by
    rcases le_or_gt 0 b with hb0 | hb0
    · rw [h1D_of_mem_Icc ha0 ha1, h1D_of_mem_Icc hb0 (hba.trans ha1), abs_le]
      constructor <;> nlinarith
    · have hnb : h1D b = -((-b) * (1 / 2 - (-b))) := by
        rw [← h1D_of_mem_Icc (by linarith) (by linarith), h1D_neg, neg_neg]
      rw [h1D_of_mem_Icc ha0 ha1, hnb, abs_le]
      constructor <;> nlinarith
  have hcore : ∀ a b : ℝ, |a| ≤ 1 / 2 → |b| ≤ 1 / 2 → |h1D a - h1D b| ≤ (1 / 2) * |a - b| := by
    intro a b ha hb
    rw [abs_le] at ha hb
    rcases le_total b a with hba | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      rcases le_or_gt 0 a with ha0 | ha0
      · exact hsym a b ha0 ha.2 hb.1 hba
      · have hflip : |h1D a - h1D b| = |h1D (-b) - h1D (-a)| := by
          rw [h1D_neg, h1D_neg]; congr 1; ring
        rw [hflip, show a - b = (-b) - (-a) by ring]
        exact hsym (-b) (-a) (by linarith) (by linarith) (by linarith) (by linarith)
    · rw [abs_sub_comm a b, abs_sub_comm (h1D a) (h1D b), abs_of_nonneg (sub_nonneg.mpr hab)]
      rcases le_or_gt 0 b with hb0 | hb0
      · exact hsym b a hb0 hb.2 ha.1 hab
      · have hflip : |h1D b - h1D a| = |h1D (-a) - h1D (-b)| := by
          rw [h1D_neg, h1D_neg]; congr 1; ring
        rw [hflip, show b - a = (-a) - (-b) by ring]
        exact hsym (-a) (-b) (by linarith) (by linarith) (by linarith) (by linarith)
  calc |h1D u - h1D v| = |h1D (clamp u) - h1D (clamp v)| := by rw [hclamp_eq u, hclamp_eq v]
    _ ≤ (1 / 2) * |clamp u - clamp v| := hcore _ _ (hclamp_abs u) (hclamp_abs v)
    _ ≤ (1 / 2) * |u - v| := mul_le_mul_of_nonneg_left (hclamp_lip u v) (by norm_num)

private noncomputable def paperKLCounterField (t : ℝ) (x : Euc 1) : Euc 1 :=
  if t < 1 then ((2 / (1 - t) ^ 2) * h1D (x 0)) • e0_1 else (-(t - 1) * x 0) • e0_1

private lemma hasOriginEquilibrium_paperKLCounterField :
    HasOriginEquilibrium paperKLCounterField := by
  rw [hasOriginEquilibrium_iff]
  intro t _
  dsimp only [paperKLCounterField]
  split_ifs
  · simp [h1D_zero]
  · simp

private noncomputable def paperKLCounterPhi (t₀ a t : ℝ) : ℝ :=
  if t < 1 then (1 / 2) / (1 + a * Real.exp (-(1 / (1 - t) - 1 / (1 - t₀))))
  else (1 / 2) * Real.exp (-((t - 1) ^ 2 / 2))

private lemma paperKLCounterPhi_self {t₀ a : ℝ} (ht₀ : t₀ < 1) :
    paperKLCounterPhi t₀ a t₀ = (1 / 2) / (1 + a) := by
  simp [paperKLCounterPhi, ht₀]

private lemma paperKLCounterPhi_one (t₀ a : ℝ) : paperKLCounterPhi t₀ a 1 = 1 / 2 := by
  simp [paperKLCounterPhi]

private lemma paperKLCounterPhi_pos {t₀ a : ℝ} (ha : 0 < a) (t : ℝ) :
    0 < paperKLCounterPhi t₀ a t := by
  dsimp only [paperKLCounterPhi]
  split_ifs <;> positivity

private lemma paperKLCounterPhi_lt_half_of_lt {t₀ a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    paperKLCounterPhi t₀ a t < 1 / 2 := by
  dsimp only [paperKLCounterPhi]
  rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim, div_lt_iff₀ (by positivity)]
  have hexp : 0 < a * Real.exp (-(1 / (1 - t) - 1 / (1 - t₀))) := by positivity
  linarith

private lemma paperKLCounterPhi_le_half {t₀ a : ℝ} (ha : 0 < a) (t : ℝ) :
    paperKLCounterPhi t₀ a t ≤ 1 / 2 := by
  by_cases ht : t < 1
  · exact (paperKLCounterPhi_lt_half_of_lt ha ht).le
  · dsimp only [paperKLCounterPhi]
    rw [ite_eq_right_iff.mpr fun h ↦ (ht h).elim]
    have hexp : Real.exp (-((t - 1) ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    linarith

private lemma hasDerivAt_paperKLCounterPhi_of_lt {t₀ a t : ℝ} (ha : 0 < a) (ht : t < 1) :
    HasDerivAt (paperKLCounterPhi t₀ a)
      ((2 / (1 - t) ^ 2) * h1D (paperKLCounterPhi t₀ a t)) t := by
  let E : ℝ → ℝ := fun s ↦ a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀)))
  have h1s : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (1 / (1 - t) ^ 2) t :=
    (h1s.inv (sub_ne_zero.mpr ht.ne')).congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ -(1 / (1 - s) - 1 / (1 - t₀))) (-(1 / (1 - t) ^ 2)) t := by
    have hinv' : HasDerivAt (fun s : ℝ ↦ 1 / (1 - s)) (1 / (1 - t) ^ 2) t := by
      simpa only [one_div] using hinv
    exact (hinv'.sub_const (1 / (1 - t₀))).neg
  have hE : HasDerivAt E (-(1 / (1 - t) ^ 2) * E t) t :=
    (harg.exp.const_mul a).congr_deriv (by dsimp only [E]; ring)
  have hdenom_ne : 1 + E t ≠ 0 := by dsimp only [E]; positivity
  have hphi_deriv : HasDerivAt (fun s : ℝ ↦ (1 / 2) * (1 + E s)⁻¹)
      ((1 / 2) * ((1 / (1 - t) ^ 2 * E t) / (1 + E t) ^ 2)) t :=
    (((hasDerivAt_const t (1 : ℝ)).add hE).inv hdenom_ne).const_mul (1 / 2) |>.congr_deriv
      (by dsimp; ring)
  have hphi_val : paperKLCounterPhi t₀ a t = (1 / 2) / (1 + E t) := by
    dsimp only [paperKLCounterPhi, E]
    rw [ite_eq_left_iff.mpr fun h ↦ (h ht).elim]
  have hh1d : h1D (paperKLCounterPhi t₀ a t) =
      paperKLCounterPhi t₀ a t * (1 / 2 - paperKLCounterPhi t₀ a t) :=
    h1D_of_mem_Icc (paperKLCounterPhi_pos ha t).le (paperKLCounterPhi_lt_half_of_lt ha ht).le
  have hderiv_eq : (1 / 2) * ((1 / (1 - t) ^ 2 * E t) / (1 + E t) ^ 2) =
      (2 / (1 - t) ^ 2) * h1D (paperKLCounterPhi t₀ a t) := by
    rw [hh1d, hphi_val]
    have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht.ne'
    field_simp [hdenom_ne, h1t]
    ring
  rw [← hderiv_eq]
  refine hphi_deriv.congr_of_eventuallyEq ?_
  filter_upwards [Iio_mem_nhds ht] with s hs
  dsimp only [paperKLCounterPhi, E]
  rw [ite_eq_left_iff.mpr fun h ↦ (h (mem_Iio.mp hs)).elim, div_eq_mul_inv]

private lemma hasDerivAt_paperKLCounterPhi_of_gt {t₀ a t : ℝ} (ht : 1 < t) :
    HasDerivAt (paperKLCounterPhi t₀ a) (-(t - 1) * paperKLCounterPhi t₀ a t) t := by
  let f : ℝ → ℝ := fun s ↦ (1 / 2) * Real.exp (-((s - 1) ^ 2 / 2))
  have hf_arg : HasDerivAt (fun s : ℝ ↦ -((s - 1) ^ 2 / 2)) (-(t - 1)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
      ((hasDerivAt_id' t).sub_const 1).pow 2
    exact ((h1.div_const 2).neg).congr_deriv (by ring)
  have hf : HasDerivAt f (-(t - 1) * f t) t :=
    (hf_arg.exp.const_mul (1 / 2)).congr_deriv (by dsimp only [f]; ring)
  have hft : paperKLCounterPhi t₀ a t = f t := by
    dsimp only [paperKLCounterPhi, f]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht.le h).elim]
  rw [hft]
  refine hf.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  dsimp only [paperKLCounterPhi, f]
  rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (mem_Ioi.mp hs).le h).elim]

private lemma hasDerivAt_paperKLCounterPhi_one {t₀ a : ℝ} (ht₀ : t₀ < 1) (ha : 0 < a) :
    HasDerivAt (paperKLCounterPhi t₀ a) 0 1 := by
  let f : ℝ → ℝ := fun s ↦ (1 / 2) * Real.exp (-((s - 1) ^ 2 / 2))
  have hf_arg : HasDerivAt (fun s : ℝ ↦ -((s - 1) ^ 2 / 2)) 0 1 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * ((1 : ℝ) - 1) ^ 1 * 1) 1 :=
      ((hasDerivAt_id' 1).sub_const 1).pow 2
    exact ((h1.div_const 2).neg).congr_deriv (by ring)
  have hf1 : HasDerivAt f 0 1 := by
    simpa only [mul_zero] using (hf_arg.exp.const_mul (1 / 2))
  have hright : HasDerivWithinAt (paperKLCounterPhi t₀ a) 0 (Ici 1) 1 := by
    refine hf1.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [paperKLCounterPhi, f])
    dsimp only [paperKLCounterPhi, f]
    rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (mem_Ici.mp hs) h).elim]
  have hleft_Iio : HasDerivWithinAt (paperKLCounterPhi t₀ a) 0 (Iio 1) 1 := by
    rw [hasDerivWithinAt_iff_tendsto]
    let C : ℝ := (1 / 2) * (a * Real.exp (1 / (1 - t₀)))
    have hinv_tend : Tendsto (fun s : ℝ ↦ (1 - s)⁻¹ * Real.exp (-(1 - s)⁻¹))
        (𝓝[Iio 1] 1) (𝓝 0) := by
      have hsub : Tendsto (fun s : ℝ ↦ 1 - s) (𝓝[Iio 1] 1) (𝓝[Ioi 0] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
          (eventually_nhdsWithin_of_forall fun s hs ↦ sub_pos.mpr (mem_Iio.mp hs))
        have hcont : Continuous (fun s : ℝ ↦ 1 - s) := continuous_const.sub continuous_id
        simpa only [sub_self] using (hcont.tendsto 1).mono_left nhdsWithin_le_nhds
      have hpow1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (tendsto_inv_nhdsGT_zero.comp hsub)
      simpa only [Function.comp_def, pow_one] using hpow1
    have hC_tend : Tendsto (fun s : ℝ ↦ C * ((1 - s)⁻¹ * Real.exp (-(1 - s)⁻¹)))
        (𝓝[Iio 1] 1) (𝓝 0) := by
      simpa only [mul_zero] using hinv_tend.const_mul C
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hC_tend
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs1 : s < 1 := mem_Iio.mp hs
    have hs1_pos : 0 < 1 - s := sub_pos.mpr hs1
    simp only [smul_zero, sub_zero, Real.norm_eq_abs, paperKLCounterPhi_one]
    have hphi_lt := paperKLCounterPhi_lt_half_of_lt (t₀ := t₀) ha hs1
    have hnorm_s : |s - 1|⁻¹ = (1 - s)⁻¹ := by
      rw [abs_of_neg (by linarith), neg_sub]
    have hphi_s : paperKLCounterPhi t₀ a s =
        (1 / 2) / (1 + a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀)))) := by
      dsimp only [paperKLCounterPhi]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hs1).elim]
    have hE_pos : 0 < a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀))) := by positivity
    have hdiff_abs : |paperKLCounterPhi t₀ a s - 1 / 2| =
        (1 / 2) * (a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀)))) /
          (1 + a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀)))) := by
      rw [abs_of_neg (by linarith), neg_sub, hphi_s]
      have hne : 1 + a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀))) ≠ 0 := by positivity
      field_simp [hne]; ring
    have hdiff_le : |paperKLCounterPhi t₀ a s - 1 / 2| ≤
        (1 / 2) * (a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀)))) := by
      rw [hdiff_abs]
      exact div_le_self (by positivity) (by linarith)
    have hE_eq : a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀))) =
        (a * Real.exp (1 / (1 - t₀))) * Real.exp (-(1 - s)⁻¹) := by
      rw [mul_assoc a, ← Real.exp_add]
      congr 2; rw [one_div]; ring
    rw [hnorm_s]
    calc (1 - s)⁻¹ * |paperKLCounterPhi t₀ a s - 1 / 2|
      _ ≤ (1 - s)⁻¹ * ((1 / 2) * (a * Real.exp (-(1 / (1 - s) - 1 / (1 - t₀))))) :=
          mul_le_mul_of_nonneg_left hdiff_le (inv_nonneg.mpr hs1_pos.le)
      _ = C * ((1 - s)⁻¹ * Real.exp (-(1 - s)⁻¹)) := by
          rw [hE_eq]; dsimp only [C]; ring
  have hleft : HasDerivWithinAt (paperKLCounterPhi t₀ a) 0 (Iic 1) 1 := hleft_Iio.Iic_of_Iio
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
  exact hleft.union hright

private noncomputable def paperKLCounterCoord (t₀ c t : ℝ) : ℝ :=
  if 1 ≤ t₀ then c * Real.exp (-(((t - 1) ^ 2 - (t₀ - 1) ^ 2) / 2))
  else if c = 0 then 0
  else if 1 / 2 ≤ |c| then if t < 1 then c else c * Real.exp (-((t - 1) ^ 2 / 2))
  else (if 0 ≤ c then (1 : ℝ) else -1) * paperKLCounterPhi t₀ ((1 / 2 - |c|) / |c|) t

private noncomputable def paperKLCounterSol (t₀ : ℝ) (x₀ : Euc 1) (t : ℝ) : Euc 1 :=
  paperKLCounterCoord t₀ (x₀ 0) t • e0_1

private lemma paperKLCounterSol_initial (t₀ : ℝ) (x₀ : Euc 1) :
    paperKLCounterSol t₀ x₀ t₀ = x₀ := by
  suffices h : paperKLCounterCoord t₀ (x₀ 0) t₀ = x₀ 0 by
    dsimp only [paperKLCounterSol]; rw [h]; exact (eq_smul_e0_1 x₀).symm
  dsimp only [paperKLCounterCoord]
  by_cases ht₀ : 1 ≤ t₀
  · rw [ite_eq_left_iff.mpr fun h ↦ (h ht₀).elim]
    simp
  · rw [ite_eq_right_iff.mpr fun h ↦ (ht₀ h).elim]
    by_cases hc : x₀ 0 = 0
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hc).elim, hc]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hc h).elim]
      have ht₀_lt : t₀ < 1 := not_le.mp ht₀
      by_cases hhalf : 1 / 2 ≤ |x₀ 0|
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hhalf).elim,
          ite_eq_left_iff.mpr fun h ↦ (h ht₀_lt).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (hhalf h).elim, paperKLCounterPhi_self ht₀_lt]
        have hc_abs_pos : 0 < |x₀ 0| := abs_pos.mpr hc
        have hdenom : 1 + (1 / 2 - |x₀ 0|) / |x₀ 0| = (1 / 2) / |x₀ 0| := by
          field_simp [hc_abs_pos.ne']; ring
        rw [hdenom, show (1 / 2 : ℝ) / ((1 / 2) / |x₀ 0|) = |x₀ 0| by field_simp]
        split_ifs with hpos
        · rw [one_mul, abs_of_nonneg hpos]
        · rw [abs_of_neg (not_le.mp hpos)]; ring

private lemma isForwardSol_paperKLCounterSol {t₀ : ℝ} (_ht₀ : 0 ≤ t₀) (x₀ : Euc 1) :
    IsForwardSol paperKLCounterField t₀ x₀ (paperKLCounterSol t₀ x₀) := by
  refine isForwardSol_iff.mpr ⟨paperKLCounterSol_initial t₀ x₀, fun t ht ↦ ?_⟩
  have hderiv_coord : HasDerivAt (paperKLCounterCoord t₀ (x₀ 0))
      ((paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0) t := by
    by_cases ht₀_ge : 1 ≤ t₀
    · have ht_ge : 1 ≤ t := ht₀_ge.trans (mem_Ici.mp ht)
      have harg : HasDerivAt (fun s : ℝ ↦ -(((s - 1) ^ 2 - (t₀ - 1) ^ 2) / 2)) (-(t - 1)) t := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
          ((hasDerivAt_id' t).sub_const 1).pow 2
        exact (((h1.sub_const _).div_const 2).neg).congr_deriv (by ring)
      have hd := harg.exp.const_mul (x₀ 0)
      have hfld : (paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0 =
          -(t - 1) * (x₀ 0 * Real.exp (-(((t - 1) ^ 2 - (t₀ - 1) ^ 2) / 2))) := by
        dsimp only [paperKLCounterField, paperKLCounterSol, paperKLCounterCoord]
        rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht_ge h).elim, smul_e0_1_apply,
          ite_eq_left_iff.mpr fun h ↦ (h ht₀_ge).elim, smul_e0_1_apply]
      rw [hfld]
      refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only [paperKLCounterCoord]
      exact ite_eq_left_iff.mpr fun h ↦ (h ht₀_ge).elim
    · have ht₀_lt : t₀ < 1 := not_le.mp ht₀_ge
      by_cases hc : x₀ 0 = 0
      · have hfld : (paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0 = 0 := by
          dsimp only [paperKLCounterField, paperKLCounterSol, paperKLCounterCoord]
          simp [ht₀_ge, hc, h1D_zero]
        rw [hfld]
        refine (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Eventually.of_forall fun s ↦ ?_)
        dsimp only [paperKLCounterCoord]
        rw [ite_eq_right_iff.mpr fun h ↦ (ht₀_ge h).elim,
          ite_eq_left_iff.mpr fun h ↦ (h hc).elim]
      · by_cases hhalf : 1 / 2 ≤ |x₀ 0|
        · let ψ : ℝ → ℝ := fun s ↦ if s < 1 then x₀ 0 else x₀ 0 * Real.exp (-((s - 1) ^ 2 / 2))
          have hcoord_ψ : paperKLCounterCoord t₀ (x₀ 0) = ψ := by
            ext s; dsimp only [paperKLCounterCoord, ψ]
            rw [ite_eq_right_iff.mpr fun h ↦ (ht₀_ge h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hhalf).elim]
          have hfld_ψ : ∀ s : ℝ, paperKLCounterSol t₀ x₀ s = ψ s • e0_1 := fun s ↦ by
            dsimp only [paperKLCounterSol]; rw [hcoord_ψ]
          rw [hcoord_ψ]
          rcases lt_trichotomy t 1 with ht1 | rfl | ht1
          · have hfld : (paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0 = 0 := by
              rw [hfld_ψ t]; dsimp only [paperKLCounterField, ψ]
              rw [ite_eq_left_iff.mpr fun h ↦ (h ht1).elim,
                ite_eq_left_iff.mpr fun h ↦ (h ht1).elim, smul_e0_1_apply, smul_e0_1_apply,
                h1D_eq_zero_of_abs_ge hhalf, mul_zero]
            rw [hfld]
            refine (hasDerivAt_const t (x₀ 0)).congr_of_eventuallyEq ?_
            filter_upwards [Iio_mem_nhds ht1] with s hs
            dsimp only [ψ]
            exact ite_eq_left_iff.mpr fun h ↦ (h (mem_Iio.mp hs)).elim
          · have hfld : (paperKLCounterField 1 (paperKLCounterSol t₀ x₀ 1)) 0 = 0 := by
              rw [hfld_ψ 1]; dsimp only [paperKLCounterField]
              rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) h).elim, smul_e0_1_apply]
              simp
            rw [hfld]
            have hright : HasDerivWithinAt ψ 0 (Ici 1) 1 := by
              have harg : HasDerivAt (fun s : ℝ ↦ -((s - 1) ^ 2 / 2)) 0 1 := by
                have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * ((1 : ℝ) - 1) ^ 1 * 1) 1 :=
                  ((hasDerivAt_id' 1).sub_const 1).pow 2
                exact ((h1.div_const 2).neg).congr_deriv (by ring)
              have hd : HasDerivAt (fun s : ℝ ↦ x₀ 0 * Real.exp (-((s - 1) ^ 2 / 2))) 0 1 := by
                simpa only [mul_zero] using (harg.exp.const_mul (x₀ 0))
              refine hd.hasDerivWithinAt.congr (fun s hs ↦ ?_) (by simp [ψ])
              dsimp only [ψ]
              rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (mem_Ici.mp hs) h).elim]
            have hleft : HasDerivWithinAt ψ 0 (Iic 1) 1 := by
              refine (hasDerivAt_const 1 (x₀ 0)).hasDerivWithinAt.congr (fun s hs ↦ ?_)
                (by simp [ψ])
              rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hs1
              · simp [ψ]
              · simp [ψ, hs1]
            rw [← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (1 : ℝ))]
            exact hleft.union hright
          · have hfld : (paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0 =
                -(t - 1) * (x₀ 0 * Real.exp (-((t - 1) ^ 2 / 2))) := by
              rw [hfld_ψ t]; dsimp only [paperKLCounterField, ψ]
              rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht1.le h).elim,
                ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht1.le h).elim,
                smul_e0_1_apply, smul_e0_1_apply]
            rw [hfld]
            have harg : HasDerivAt (fun s : ℝ ↦ -((s - 1) ^ 2 / 2)) (-(t - 1)) t := by
              have h1 : HasDerivAt (fun s : ℝ ↦ (s - 1) ^ 2) (2 * (t - 1) ^ 1 * 1) t :=
                ((hasDerivAt_id' t).sub_const 1).pow 2
              exact ((h1.div_const 2).neg).congr_deriv (by ring)
            have hd := harg.exp.const_mul (x₀ 0)
            refine (hd.congr_deriv (by ring)).congr_of_eventuallyEq ?_
            filter_upwards [Ioi_mem_nhds ht1] with s hs
            dsimp only [ψ]
            exact ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr (mem_Ioi.mp hs).le h).elim
        · let a : ℝ := (1 / 2 - |x₀ 0|) / |x₀ 0|
          let sgn : ℝ := if 0 ≤ x₀ 0 then 1 else -1
          have ha : 0 < a := div_pos (sub_pos.mpr (not_le.mp hhalf)) (abs_pos.mpr hc)
          have hcoord_eq :
              paperKLCounterCoord t₀ (x₀ 0) = fun s ↦ sgn * paperKLCounterPhi t₀ a s := by
            ext s; dsimp only [paperKLCounterCoord, a, sgn]
            rw [ite_eq_right_iff.mpr fun h ↦ (ht₀_ge h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hhalf h).elim]
          have hsol_eq : ∀ s : ℝ,
              paperKLCounterSol t₀ x₀ s = (sgn * paperKLCounterPhi t₀ a s) • e0_1 := fun s ↦ by
            dsimp only [paperKLCounterSol]; rw [hcoord_eq]
          have hsgn_h1d : ∀ u : ℝ, sgn * h1D u = h1D (sgn * u) := fun u ↦ by
            dsimp only [sgn]; split_ifs
            · simp
            · simp [h1D_neg]
          rw [hcoord_eq]
          rcases lt_trichotomy t 1 with ht1 | rfl | ht1
          · have hfld : (paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0 =
                sgn * ((2 / (1 - t) ^ 2) * h1D (paperKLCounterPhi t₀ a t)) := by
              rw [hsol_eq t]; dsimp only [paperKLCounterField]
              rw [ite_eq_left_iff.mpr fun h ↦ (h ht1).elim,
                smul_e0_1_apply, smul_e0_1_apply, ← hsgn_h1d]
              ring
            rw [hfld]
            exact (hasDerivAt_paperKLCounterPhi_of_lt ha ht1).const_mul sgn
          · have hfld : (paperKLCounterField 1 (paperKLCounterSol t₀ x₀ 1)) 0 = 0 := by
              rw [hsol_eq 1]; dsimp only [paperKLCounterField]
              rw [ite_eq_right_iff.mpr fun h ↦ (lt_irrefl (1 : ℝ) h).elim, smul_e0_1_apply]
              simp
            rw [hfld]
            simpa only [mul_zero] using
              (hasDerivAt_paperKLCounterPhi_one ht₀_lt ha).const_mul sgn
          · have hfld : (paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0 =
                sgn * (-(t - 1) * paperKLCounterPhi t₀ a t) := by
              rw [hsol_eq t]; dsimp only [paperKLCounterField]
              rw [ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr ht1.le h).elim,
                smul_e0_1_apply, smul_e0_1_apply]
              ring
            rw [hfld]
            exact (hasDerivAt_paperKLCounterPhi_of_gt ht1).const_mul sgn
  have hvec := hderiv_coord.smul_const e0_1
  have hfld_eq : paperKLCounterField t (paperKLCounterSol t₀ x₀ t) =
      ((paperKLCounterField t (paperKLCounterSol t₀ x₀ t)) 0) • e0_1 :=
    eq_smul_e0_1 _
  rw [← hfld_eq] at hvec
  exact hvec.hasDerivWithinAt

private lemma eqOn_of_isForwardSol_lt_one {a r : ℝ} (hr : r < 1) (_har : a ≤ r) {x₀ : Euc 1}
    {y₁ y₂ : ℝ → Euc 1} (hy₁ : IsForwardSol paperKLCounterField a x₀ y₁)
    (hy₂ : IsForwardSol paperKLCounterField a x₀ y₂) : EqOn y₁ y₂ (Icc a r) := by
  let K : ℝ≥0 := Real.toNNReal (1 / (1 - r) ^ 2)
  have hK_nonneg : 0 ≤ 1 / (1 - r) ^ 2 := by positivity
  have hlip : ∀ t ∈ Ico a r, LipschitzOnWith K (paperKLCounterField t) Set.univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    have ht1 : t < 1 := ht.2.trans hr
    have hr_pos : 0 < 1 - r := sub_pos.mpr hr
    have hsq_le : (1 - r) ^ 2 ≤ (1 - t) ^ 2 :=
      pow_le_pow_left₀ hr_pos.le (by linarith [ht.2]) 2
    have hinv_le : 2 / (1 - t) ^ 2 ≤ 2 / (1 - r) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (pow_pos hr_pos 2) hsq_le
    rw [Real.coe_toNNReal _ hK_nonneg, dist_eq_norm, dist_eq_norm]
    dsimp only [paperKLCounterField]
    simp only [ite_eq_left_iff.mpr fun h ↦ (h ht1).elim]
    rw [← sub_smul, ← mul_sub, norm_smul_e0_1,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 / (1 - t) ^ 2)]
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
    calc (2 / (1 - t) ^ 2) * |h1D (x 0) - h1D (y 0)|
      _ ≤ (2 / (1 - r) ^ 2) * ((1 / 2) * |x 0 - y 0|) :=
          mul_le_mul hinv_le (abs_h1D_sub_le (x 0) (y 0)) (abs_nonneg _) (by positivity)
      _ = (1 / (1 - r) ^ 2) * |x 0 - y 0| := by ring
      _ ≤ (1 / (1 - r) ^ 2) * ‖x - y‖ := mul_le_mul_of_nonneg_left hcoord hK_nonneg
  intro t ht
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := paperKLCounterField) (δ := 0) hlip
    (hy₁.continuousOn.mono Icc_subset_Ici_self)
    (fun u hu ↦ (hy₁.hasDerivWithinAt hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun _ _ ↦ trivial)
    (hy₂.continuousOn.mono Icc_subset_Ici_self)
    (fun u hu ↦ (hy₂.hasDerivWithinAt hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun _ _ ↦ trivial)
    (by simp [hy₁.initial, hy₂.initial]) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

private lemma eqOn_of_isForwardSol_ge_one {a : ℝ} (ha : 1 ≤ a) {x₀ : Euc 1}
    {y₁ y₂ : ℝ → Euc 1} (hy₁ : IsForwardSol paperKLCounterField a x₀ y₁)
    (hy₂ : IsForwardSol paperKLCounterField a x₀ y₂) : EqOn y₁ y₂ (Ici a) := by
  intro b hb
  have hab : a ≤ b := mem_Ici.mp hb
  let L : ℝ := max (b - 1) 0
  have hL_nonneg : 0 ≤ L := le_max_right _ 0
  let K : ℝ≥0 := Real.toNNReal L
  have hlip : ∀ t ∈ Ico a b, LipschitzOnWith K (paperKLCounterField t) Set.univ := by
    intro t ht
    refine LipschitzOnWith.of_dist_le_mul fun x _ y _ ↦ ?_
    have ht1 : ¬ t < 1 := not_lt.mpr (ha.trans ht.1)
    rw [Real.coe_toNNReal _ hL_nonneg, dist_eq_norm, dist_eq_norm]
    dsimp only [paperKLCounterField]
    simp only [ite_eq_right_iff.mpr fun h ↦ (ht1 h).elim]
    rw [← sub_smul, show -(t - 1) * x 0 - -(t - 1) * y 0 = -(t - 1) * (x 0 - y 0) by ring,
      norm_smul_e0_1, abs_mul, abs_of_nonpos (by linarith [ha, ht.1]), neg_neg]
    have hcoord : |x 0 - y 0| ≤ ‖x - y‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0
    have htle : t - 1 ≤ L := (by linarith [ht.2] : t - 1 ≤ b - 1).trans (le_max_left _ 0)
    exact mul_le_mul htle hcoord (abs_nonneg _) hL_nonneg
  have hdist := dist_le_of_trajectories_ODE_of_mem (v := paperKLCounterField) (δ := 0) hlip
    (hy₁.continuousOn.mono Icc_subset_Ici_self)
    (fun u hu ↦ (hy₁.hasDerivWithinAt hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun _ _ ↦ trivial)
    (hy₂.continuousOn.mono Icc_subset_Ici_self)
    (fun u hu ↦ (hy₂.hasDerivWithinAt hu.1).mono (Ici_subset_Ici.mpr hu.1))
    (fun _ _ ↦ trivial)
    (by simp [hy₁.initial, hy₂.initial]) b ⟨hab, le_rfl⟩
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

private lemma hasUniqueGlobalForwardSolutions_paperKLCounterField :
    HasUniqueGlobalForwardSolutions paperKLCounterField := by
  rw [hasUniqueGlobalForwardSolutions_iff]
  intro t₀ ht₀ x₀
  let x := paperKLCounterSol t₀ x₀
  have hx : IsForwardSol paperKLCounterField t₀ x₀ x := isForwardSol_paperKLCounterSol ht₀ x₀
  refine ⟨x, hx, fun y hy t ht ↦ ?_⟩
  by_cases ht₀_ge : 1 ≤ t₀
  · exact eqOn_of_isForwardSol_ge_one ht₀_ge hy hx ht
  · have ht₀_lt : t₀ < 1 := not_le.mp ht₀_ge
    have h_lt1 : EqOn y x (Ico t₀ 1) := fun r hr ↦
      eqOn_of_isForwardSol_lt_one hr.2 hr.1 hy hx ⟨hr.1, le_rfl⟩
    by_cases ht1 : t < 1
    · exact h_lt1 ⟨mem_Ici.mp ht, ht1⟩
    · have ht_ge1 : 1 ≤ t := not_lt.mp ht1
      have hne : (𝓝[Ico t₀ 1] (1 : ℝ)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ico ht₀_lt.ne]; exact ⟨ht₀_lt.le, le_rfl⟩)
      have hy_lim : Tendsto y (𝓝[Ico t₀ 1] 1) (𝓝 (y 1)) :=
        (hy.continuousOn 1 ht₀_lt.le).tendsto.mono_left (nhdsWithin_mono _ Ico_subset_Ici_self)
      have hx_lim : Tendsto x (𝓝[Ico t₀ 1] 1) (𝓝 (x 1)) :=
        (hx.continuousOn 1 ht₀_lt.le).tendsto.mono_left (nhdsWithin_mono _ Ico_subset_Ici_self)
      have hyx_1 : y 1 = x 1 := tendsto_nhds_unique hy_lim
        (hx_lim.congr' (eventually_nhdsWithin_of_forall fun u hu ↦ (h_lt1 hu).symm))
      have hy1 : IsForwardSol paperKLCounterField 1 (x 1) y := isForwardSol_iff.mpr
        ⟨hyx_1, fun u hu ↦ (hy.hasDerivWithinAt (ht₀_lt.le.trans hu)).mono
          (Ici_subset_Ici.mpr ht₀_lt.le)⟩
      have hx1 : IsForwardSol paperKLCounterField 1 (x 1) x := isForwardSol_iff.mpr
        ⟨rfl, fun u hu ↦ (hx.hasDerivWithinAt (ht₀_lt.le.trans hu)).mono
          (Ici_subset_Ici.mpr ht₀_lt.le)⟩
      exact eqOn_of_isForwardSol_ge_one le_rfl hy1 hx1 ht_ge1

private noncomputable def paperKLCounterBeta (r s : ℝ) : ℝ :=
  if r ≤ 0 then 0 else max (1 / 2) r * (if s ≤ 1 then 1 else Real.exp (-((s - 1) ^ 2 / 2)))

private lemma isPaperClassKL_paperKLCounterBeta : IsPaperClassKL paperKLCounterBeta := by
  let ψ : ℝ → ℝ := fun s ↦ if s ≤ 1 then 1 else Real.exp (-((s - 1) ^ 2 / 2))
  have hψ_nonneg : ∀ s : ℝ, 0 ≤ ψ s := fun s ↦ by
    dsimp only [ψ]; split_ifs <;> positivity
  have hψ_anti : AntitoneOn ψ (Ici 0) := by
    intro s₁ _ s₂ _ h12
    dsimp only [ψ]
    by_cases h1 : s₁ ≤ 1 <;> by_cases h2 : s₂ ≤ 1
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
        ite_eq_left_iff.mpr fun h ↦ (h h2).elim, le_rfl]
    · simp only [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    · exact False.elim (h1 (h12.trans h2))
    · simp only [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
        ite_eq_right_iff.mpr fun h ↦ (h2 h).elim, Real.exp_le_exp]
      have hs1 : 0 < s₁ - 1 := sub_pos.mpr (not_le.mp h1)
      have hsq : (s₁ - 1) ^ 2 ≤ (s₂ - 1) ^ 2 :=
        pow_le_pow_left₀ hs1.le (by linarith) 2
      linarith
  have hψ_tend : Tendsto ψ atTop (𝓝 0) := by
    have hquad : Tendsto (fun s : ℝ ↦ -((s - 1) ^ 2 / 2)) atTop atBot := by
      have hsub : Tendsto (fun s : ℝ ↦ s - 1) atTop atTop :=
        tendsto_id.atTop_add tendsto_const_nhds
      have hsq : Tendsto (fun s : ℝ ↦ (s - 1) ^ 2) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
      exact tendsto_neg_atTop_atBot.comp (hsq.atTop_div_const (by norm_num))
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-((s - 1) ^ 2 / 2))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hquad
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
    dsimp only [ψ]
    exact (ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hs h).elim).symm
  rw [isPaperClassKL_iff]
  refine ⟨fun s hs ↦ ⟨by simp [paperKLCounterBeta], fun r₁ hr₁ r₂ hr₂ h12 ↦ ?_⟩,
    fun r hr ↦ ⟨?_, ?_⟩⟩
  · by_cases hr1 : r₁ ≤ 0 <;> by_cases hr2 : r₂ ≤ 0
    · simp [paperKLCounterBeta, hr1, hr2]
    · have h1 : paperKLCounterBeta r₁ s = 0 := by
        dsimp only [paperKLCounterBeta]; exact ite_eq_left_iff.mpr fun h ↦ (h hr1).elim
      have h2 : paperKLCounterBeta r₂ s = max (1 / 2) r₂ * ψ s := by
        dsimp only [paperKLCounterBeta, ψ]; exact ite_eq_right_iff.mpr fun h ↦ (hr2 h).elim
      dsimp only; rw [h1, h2]
      exact mul_nonneg (by positivity) (hψ_nonneg s)
    · exact False.elim (hr1 (h12.trans hr2))
    · have h1 : paperKLCounterBeta r₁ s = max (1 / 2) r₁ * ψ s := by
        dsimp only [paperKLCounterBeta, ψ]; exact ite_eq_right_iff.mpr fun h ↦ (hr1 h).elim
      have h2 : paperKLCounterBeta r₂ s = max (1 / 2) r₂ * ψ s := by
        dsimp only [paperKLCounterBeta, ψ]; exact ite_eq_right_iff.mpr fun h ↦ (hr2 h).elim
      dsimp only; rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (max_le_max_left (1 / 2) h12) (hψ_nonneg s)
  · intro s₁ hs₁ s₂ hs₂ h12
    by_cases hr0 : r ≤ 0
    · simp [paperKLCounterBeta, hr0]
    · have hbeta : ∀ s, paperKLCounterBeta r s = max (1 / 2) r * ψ s := fun s ↦ by
        dsimp only [paperKLCounterBeta, ψ]; exact ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim
      dsimp only; rw [hbeta s₂, hbeta s₁]
      exact mul_le_mul_of_nonneg_left (hψ_anti hs₁ hs₂ h12) (by positivity)
  · by_cases hr0 : r ≤ 0
    · simp [paperKLCounterBeta, hr0]
    · have hconst : Tendsto (fun s : ℝ ↦ max (1 / 2) r * ψ s) atTop (𝓝 0) := by
        simpa only [mul_zero] using hψ_tend.const_mul (max (1 / 2) r)
      refine hconst.congr' (Eventually.of_forall fun s ↦ ?_)
      dsimp only [paperKLCounterBeta, ψ]
      exact (ite_eq_right_iff.mpr fun h ↦ (hr0 h).elim).symm

private lemma paperKLCounterField_bound :
    ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc 1, ∀ x : ℝ → Euc 1,
      IsForwardSol paperKLCounterField t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t →
        ‖x t‖ ≤ paperKLCounterBeta (1 * ‖x₀‖) (t - t₀) := by
  intro t₀ ht₀ x₀ x hx t ht
  rw [eqOn_forwardSol_of_isForwardSol hasUniqueGlobalForwardSolutions_paperKLCounterField
    ht₀ hx ht,
    ← eqOn_forwardSol_of_isForwardSol hasUniqueGlobalForwardSolutions_paperKLCounterField
    ht₀ (isForwardSol_paperKLCounterSol ht₀ x₀) ht]
  have hx₀_norm : ‖x₀‖ = |x₀ 0| := by
    conv_lhs => rw [eq_smul_e0_1 x₀]
    exact norm_smul_e0_1 (x₀ 0)
  have hsol_norm : ‖paperKLCounterSol t₀ x₀ t‖ = |paperKLCounterCoord t₀ (x₀ 0) t| :=
    norm_smul_e0_1 _
  rw [one_mul, hx₀_norm, hsol_norm]
  by_cases hc : x₀ 0 = 0
  · have hcoord0 : paperKLCounterCoord t₀ (x₀ 0) t = 0 := by
      dsimp only [paperKLCounterCoord]
      rw [hc]
      by_cases ht₀_ge : 1 ≤ t₀
      · simp [ht₀_ge]
      · simp [ht₀_ge]
    rw [hcoord0, hc, abs_zero]
    simp [paperKLCounterBeta]
  · have hc_pos : 0 < |x₀ 0| := abs_pos.mpr hc
    have hbeta : paperKLCounterBeta |x₀ 0| (t - t₀) =
        max (1 / 2) |x₀ 0| *
          (if t - t₀ ≤ 1 then 1 else Real.exp (-((t - t₀ - 1) ^ 2 / 2))) := by
      dsimp only [paperKLCounterBeta]
      exact ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hc_pos h).elim
    rw [hbeta]
    have hexp_ge_one_case : ∀ s_arg : ℝ, 0 ≤ s_arg →
        (t - t₀ ≤ 1 → s_arg ≥ 0) →
        (1 < t - t₀ → (t - t₀ - 1) ^ 2 / 2 ≤ s_arg) →
        Real.exp (-s_arg) ≤
          if t - t₀ ≤ 1 then 1 else Real.exp (-((t - t₀ - 1) ^ 2 / 2)) := by
      intro s_arg hs0 _ hgt
      split_ifs with hs1
      · exact Real.exp_le_one_iff.mpr (by linarith)
      · exact Real.exp_le_exp.mpr (by linarith [hgt (not_le.mp hs1)])
    by_cases ht₀_ge : 1 ≤ t₀
    · have hcoord : |paperKLCounterCoord t₀ (x₀ 0) t| =
          |x₀ 0| * Real.exp (-(((t - 1) ^ 2 - (t₀ - 1) ^ 2) / 2)) := by
        dsimp only [paperKLCounterCoord]
        rw [ite_eq_left_iff.mpr fun h ↦ (h ht₀_ge).elim, abs_mul, abs_of_pos (Real.exp_pos _)]
      rw [hcoord]
      have hexp_le := hexp_ge_one_case (((t - 1) ^ 2 - (t₀ - 1) ^ 2) / 2)
        (by
          have hsq : (t₀ - 1) ^ 2 ≤ (t - 1) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith)
        (fun _ ↦ by
          have hsq : (t₀ - 1) ^ 2 ≤ (t - 1) ^ 2 :=
            pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith)
        (fun hlt ↦ by nlinarith)
      exact mul_le_mul (le_max_right _ _) hexp_le (Real.exp_nonneg _) (by positivity)
    · have ht₀_lt : t₀ < 1 := not_le.mp ht₀_ge
      by_cases hhalf : 1 / 2 ≤ |x₀ 0|
      · have hmax : max (1 / 2) |x₀ 0| = |x₀ 0| := max_eq_right hhalf
        rw [hmax]
        by_cases ht1 : t < 1
        · have hcoord : |paperKLCounterCoord t₀ (x₀ 0) t| = |x₀ 0| := by
            dsimp only [paperKLCounterCoord]
            rw [ite_eq_right_iff.mpr fun h ↦ (ht₀_ge h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hhalf).elim,
              ite_eq_left_iff.mpr fun h ↦ (h ht1).elim]
          have hsub : t - t₀ ≤ 1 := by linarith
          rw [hcoord, ite_eq_left_iff.mpr fun h ↦ (h hsub).elim, mul_one]
        · have hcoord : |paperKLCounterCoord t₀ (x₀ 0) t| =
              |x₀ 0| * Real.exp (-((t - 1) ^ 2 / 2)) := by
            dsimp only [paperKLCounterCoord]
            rw [ite_eq_right_iff.mpr fun h ↦ (ht₀_ge h).elim,
              ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
              ite_eq_left_iff.mpr fun h ↦ (h hhalf).elim,
              ite_eq_right_iff.mpr fun h ↦ (ht1 h).elim,
              abs_mul, abs_of_pos (Real.exp_pos _)]
          rw [hcoord]
          have hexp_le := hexp_ge_one_case ((t - 1) ^ 2 / 2) (by positivity)
            (fun _ ↦ by positivity)
            (fun hlt ↦ by
              have h1 : t - t₀ - 1 ≤ t - 1 := by linarith
              have hsq : (t - t₀ - 1) ^ 2 ≤ (t - 1) ^ 2 :=
                pow_le_pow_left₀ (by linarith) h1 2
              linarith)
          exact mul_le_mul_of_nonneg_left hexp_le hc_pos.le
      · have hmax : max (1 / 2) |x₀ 0| = 1 / 2 := max_eq_left (not_le.mp hhalf).le
        rw [hmax]
        let a : ℝ := (1 / 2 - |x₀ 0|) / |x₀ 0|
        have ha : 0 < a := div_pos (sub_pos.mpr (not_le.mp hhalf)) hc_pos
        have hcoord : |paperKLCounterCoord t₀ (x₀ 0) t| = paperKLCounterPhi t₀ a t := by
          dsimp only [paperKLCounterCoord]
          rw [ite_eq_right_iff.mpr fun h ↦ (ht₀_ge h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hc h).elim,
            ite_eq_right_iff.mpr fun h ↦ (hhalf h).elim, abs_mul]
          have hsgn : |if 0 ≤ x₀ 0 then (1 : ℝ) else -1| = 1 := by
            split_ifs <;> norm_num
          rw [hsgn, one_mul, abs_of_pos (paperKLCounterPhi_pos ha t)]
        rw [hcoord]
        by_cases ht1 : t < 1
        · have hsub : t - t₀ ≤ 1 := by linarith
          rw [ite_eq_left_iff.mpr fun h ↦ (h hsub).elim, mul_one]
          exact paperKLCounterPhi_le_half ha t
        · have hphi : paperKLCounterPhi t₀ a t = (1 / 2) * Real.exp (-((t - 1) ^ 2 / 2)) := by
            dsimp only [paperKLCounterPhi]
            exact ite_eq_right_iff.mpr fun h ↦ (ht1 h).elim
          rw [hphi]
          have hexp_le := hexp_ge_one_case ((t - 1) ^ 2 / 2) (by positivity)
            (fun _ ↦ by positivity)
            (fun hlt ↦ by
              have h1 : t - t₀ - 1 ≤ t - 1 := by linarith
              have hsq : (t - t₀ - 1) ^ 2 ≤ (t - 1) ^ 2 :=
                pow_le_pow_left₀ (by linarith) h1 2
              linarith)
          exact mul_le_mul_of_nonneg_left hexp_le (by norm_num)

/-- **Necessity of `(G1)` for `IsPaperClassKL` sufficiency in Proposition 1 (`\label{karaf}`)**:
under only the literal ODE hypotheses of `main.tex:269, 276` (`HasUniqueGlobalForwardSolutions g`
and `HasOriginEquilibrium g`, without `SatisfiesG1 g`), there exists a `1`-dimensional system
admitting an `IsPaperClassKL` bound `‖x(t)‖ ≤ β(1 * ‖x₀‖, t - t₀)` (`θ ≡ 1`) that is not
`IsGNUAS`. -/
theorem prop1_paper_kl_without_g1_counterexample :
    ∃ g : ℝ → Euc 1 → Euc 1,
      HasUniqueGlobalForwardSolutions g ∧ HasOriginEquilibrium g ∧
      (∃ β : ℝ → ℝ → ℝ, IsPaperClassKL β ∧
        ∀ t₀ : ℝ, 0 ≤ t₀ → ∀ x₀ : Euc 1, ∀ x : ℝ → Euc 1,
          IsForwardSol g t₀ x₀ x → ∀ t : ℝ, t₀ ≤ t → ‖x t‖ ≤ β (1 * ‖x₀‖) (t - t₀)) ∧
      ¬ IsGNUAS g := by
  refine ⟨paperKLCounterField, hasUniqueGlobalForwardSolutions_paperKLCounterField,
    hasOriginEquilibrium_paperKLCounterField,
    ⟨paperKLCounterBeta, isPaperClassKL_paperKLCounterBeta, paperKLCounterField_bound⟩, ?_⟩
  intro hgnuas
  obtain ⟨δ, hδ, hstab⟩ := (isGNUAS_iff.mp hgnuas).1 0 le_rfl (1 / 4) (by norm_num)
  let c : ℝ := min (δ / 2) (1 / 4)
  have hc_pos : 0 < c := lt_min (half_pos hδ) (by norm_num)
  have hc_lt_δ : c < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hc_lt_half : c < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let x₀ : Euc 1 := c • e0_1
  have hx₀_norm : ‖x₀‖ < δ := by
    dsimp only [x₀]; rwa [norm_smul_e0_1, abs_of_pos hc_pos]
  have h1 := hstab x₀ hx₀_norm (paperKLCounterSol 0 x₀) (isForwardSol_paperKLCounterSol le_rfl x₀)
    1 zero_le_one
  have hx₀_0 : x₀ 0 = c := smul_e0_1_apply c
  have hcoord1 : paperKLCounterCoord 0 (x₀ 0) 1 = 1 / 2 := by
    dsimp only [paperKLCounterCoord]
    rw [hx₀_0,
      ite_eq_right_iff.mpr fun h ↦ by norm_num at h,
      ite_eq_right_iff.mpr fun h ↦ (hc_pos.ne' h).elim,
      ite_eq_right_iff.mpr fun h ↦
        (not_le.mpr (by rw [abs_of_pos hc_pos]; exact hc_lt_half) h).elim,
      ite_eq_left_iff.mpr fun h ↦ (h hc_pos.le).elim,
      one_mul, paperKLCounterPhi_one]
  have hnorm1 : ‖paperKLCounterSol 0 x₀ 1‖ = 1 / 2 := by
    dsimp only [paperKLCounterSol]
    rw [hcoord1, norm_smul_e0_1, abs_of_pos (by norm_num)]
  linarith

end Prop1PaperKLWithoutG1Counterexample

end Papers.arxiv_2108_06416
