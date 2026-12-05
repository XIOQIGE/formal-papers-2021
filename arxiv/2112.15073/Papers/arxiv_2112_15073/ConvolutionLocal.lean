module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry Treschev, "$\mu$-norm of an
   operator", arXiv:2112.15073, https://arxiv.org/abs/2112.15073, DOI:
   https://doi.org/10.1134/S008154382005020X. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircle
public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.Technical
public import TauCeti.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Group.AddCircle
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Convolution Operators and Local Estimates on `L²(𝕋)`

This module formalizes Sections 6.1 and 6.2 of the paper, covering bounded Fourier convolution
operators on `L²(AddCircle T)` (with normalized Haar probability measure `haarAddCircle`),
Dirichlet projections, localization estimates on small intervals/balls, the local norm bounds
for `Conv_λ π_Y`, the repaired `o(1)` convergence corollary, and the open-set Condition C2
lower bound.

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 6.1 (a–d): `convOp`, `norm_convOp_eq_iSup` (`\label{Cnorm}`),
  `norm_sq_eq_tsum_sq_fourierCoeff` (`\label{|d|}`), `convOp_fourierLp_smul` and `norm_lpSMul_le`
  (`\label{d*e}`), `dirichletProj`, `dirichletProjShift`, `norm_dirichletProjShift_union_sq`
  (`\label{d+d}`), `dirichletProjShift_singleton` (`\label{Fcoeff}`), and
  `inner_eq_tsum_fourierCoeff`.
* Section 6.1 (e), Lemma `lem:YfJ`: `norm_sub_fourier_translate_le` (`\label{f-ef}`),
  `norm_fourierCoeff_sub_shift_le` (`\label{f-fe}`), and
  `norm_tsum_fourierCoeff_shift_sub_norm_sq_le` (`\label{ff-f}`).
* Section 6.2, Lemma `lem:conv`: `norm_convOp_projSet_sq_le` (`\label{d*f}`) and
  `exists_ball_norm_convOp_sq_ge` (`\label{inverse}`).
* Repaired Corollary `cor:conv` (`\label{|conv|=o}`): `tendsto_norm_convOp_projSet_ball_sq`.
* Open-set Condition C2 lower bound: `exists_mod_indicator_norm_convOp_sq_ge`.

## Formalization notes

* Corollary `cor:conv` (`\label{|conv|=o}`) in the source claims `|‖Conv_λ π_Y‖ - ρ| = o(μ(Y))`,
  which fails at rate `o(μ(Y))`; we prove the repaired convergence `‖Conv_λ π_Y‖² → ρ(λ)` as
  `ε → 0⁺`. (A counterexample to the `o(μ(Y))` rate is recorded in `Errata.lean`.)
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set Filter ContinuousLinearMap AddCircle
open scoped ENNReal ComplexInnerProductSpace Topology lp

section ConvolutionOps

variable {T : ℝ} [Fact (0 < T)]

private lemma norm_fourier_eval {T : ℝ} (n : ℤ) (a : AddCircle T) : ‖fourier n a‖ = 1 := by
  rw [fourier_apply]; exact Circle.norm_coe _

private lemma fourier_add_right {T : ℝ} (n : ℤ) (x a : AddCircle T) :
    fourier n (x + a) = fourier n x * fourier n a := by
  simp only [fourier_apply, smul_add, toCircle_add, Circle.coe_mul]

private lemma fourier_sub_right {T : ℝ} (n : ℤ) (x a : AddCircle T) :
    fourier n (x - a) = fourier n x * fourier (-n) a := by
  simp only [fourier_apply, sub_eq_add_neg, smul_add, smul_neg, neg_smul, toCircle_add,
    toCircle_neg, Circle.coe_mul]

private lemma fourierCoeff_const_smul (c : ℂ) (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (c • f) k = c * fourierCoeff f k := by
  rw [← fourierBasis_repr, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    fourierBasis_repr]

private lemma fourierCoeff_fourierLp_const_smul (m : ℤ) (c : ℂ)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (fourierLp (T := T) ∞ m • (c • f)) k = c * fourierCoeff f (k - m) := by
  rw [TauCeti.fourierCoeff_fourierLp_smul, fourierCoeff_const_smul]

private lemma norm_sq_sub_le_of_dist {E : Type*} [NormedAddCommGroup E] {u v : E} {M d : ℝ}
    (hv : ‖v‖ ≤ M) (hd : ‖u - v‖ ≤ d) :
    ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 + (2 * M * d + d ^ 2) := by
  have hd0 : 0 ≤ d := (norm_nonneg _).trans hd
  have htri : ‖u‖ ≤ ‖v‖ + d := by
    calc ‖u‖ = ‖v + (u - v)‖ := by rw [add_sub_cancel]
      _ ≤ ‖v‖ + ‖u - v‖ := norm_add_le _ _
      _ ≤ ‖v‖ + d := by gcongr
  have hsq : ‖u‖ ^ 2 ≤ (‖v‖ + d) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hcross : 2 * ‖v‖ * d ≤ 2 * M * d := by gcongr
  linarith

private lemma norm_sq_indicatorConstLp {O : Set (AddCircle T)} (hO : MeasurableSet O) (c : ℂ) :
    ‖indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) c‖ ^ 2 =
      ‖c‖ ^ 2 * (haarAddCircle (T := T)).real O := by
  rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_pow]
  simp only [ENNReal.toReal_ofNat, one_div]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg,
    show ((2 : ℝ)⁻¹ * (2 : ℕ)) = 1 by norm_num, Real.rpow_one]

/-- Bounded convolution operator `Conv_λ : L²(𝕋) →L[ℂ] L²(𝕋)` associated with a bounded
sequence of Fourier multipliers `lam : ℤ → ℂ`, defined via the Fourier Hilbert basis
`fourierBasis`. -/
def convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  (fourierBasis (T := T)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    ((lp.diagonalCLM (p := 2) ⟨lam, memℓp_infty
      ⟨hlam.choose, by rintro _ ⟨k, rfl⟩; exact hlam.choose_spec k⟩⟩).comp
      (fourierBasis (T := T)).repr.toContinuousLinearEquiv.toContinuousLinearMap)

theorem convOp_def (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    convOp (T := T) lam hlam =
      (fourierBasis (T := T)).repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
        ((lp.diagonalCLM (p := 2) ⟨lam, memℓp_infty
          ⟨hlam.choose, by rintro _ ⟨k, rfl⟩; exact hlam.choose_spec k⟩⟩).comp
          (fourierBasis (T := T)).repr.toContinuousLinearEquiv.toContinuousLinearMap) := by
  rw [convOp]

@[simp]
theorem repr_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    (fourierBasis (T := T)).repr (convOp (T := T) lam hlam f) k =
      lam k * (fourierBasis (T := T)).repr f k := by
  rw [convOp_def]; simp

@[simp]
theorem fourierCoeff_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (convOp (T := T) lam hlam f) k = lam k * fourierCoeff f k := by
  rw [← fourierBasis_repr, repr_convOp, fourierBasis_repr]

/-- Two bounded multiplier sequences that agree pointwise define the same convolution
operator. -/
theorem convOp_congr {lam lam' : ℤ → ℂ} (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    (hlam' : ∃ C : ℝ, ∀ k, ‖lam' k‖ ≤ C) (h : ∀ k, lam k = lam' k) :
    convOp (T := T) lam hlam = convOp (T := T) lam' hlam' := by
  ext1 f; apply (fourierBasis (T := T)).repr.injective; ext k; simp [h k]

@[simp]
theorem convOp_fourierLp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) (n : ℤ) :
    convOp (T := T) lam hlam (fourierLp (T := T) 2 n) = lam n • fourierLp (T := T) 2 n := by
  apply (fourierBasis (T := T)).repr.injective
  ext k
  rw [repr_convOp, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    ← coe_fourierBasis (T := T), HilbertBasis.repr_self, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

theorem convOp_const_smul (c : ℂ) {lam : ℤ → ℂ} (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    (hclam : ∃ C : ℝ, ∀ k, ‖c * lam k‖ ≤ C := ⟨‖c‖ * max hlam.choose 0, fun k ↦ by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hlam.choose_spec k).trans (le_max_left _ _))
        (norm_nonneg c)⟩) :
    c • convOp (T := T) lam hlam = convOp (T := T) (fun k ↦ c * lam k) hclam := by
  ext1 f; apply (fourierBasis (T := T)).repr.injective; ext k; simp [mul_assoc]

theorem convOp_add {lam₁ lam₂ : ℤ → ℂ} (hlam₁ : ∃ C : ℝ, ∀ k, ‖lam₁ k‖ ≤ C)
    (hlam₂ : ∃ C : ℝ, ∀ k, ‖lam₂ k‖ ≤ C)
    (hadd : ∃ C : ℝ, ∀ k, ‖lam₁ k + lam₂ k‖ ≤ C := ⟨hlam₁.choose + hlam₂.choose, fun k ↦
      (norm_add_le _ _).trans (add_le_add (hlam₁.choose_spec k) (hlam₂.choose_spec k))⟩) :
    convOp (T := T) lam₁ hlam₁ + convOp (T := T) lam₂ hlam₂ =
      convOp (T := T) (fun k ↦ lam₁ k + lam₂ k) hadd := by
  ext1 f; apply (fourierBasis (T := T)).repr.injective; ext k; simp [add_mul]

theorem convOp_sub {lam₁ lam₂ : ℤ → ℂ} (hlam₁ : ∃ C : ℝ, ∀ k, ‖lam₁ k‖ ≤ C)
    (hlam₂ : ∃ C : ℝ, ∀ k, ‖lam₂ k‖ ≤ C)
    (hsub : ∃ C : ℝ, ∀ k, ‖lam₁ k - lam₂ k‖ ≤ C := ⟨hlam₁.choose + hlam₂.choose, fun k ↦
      (norm_sub_le _ _).trans (add_le_add (hlam₁.choose_spec k) (hlam₂.choose_spec k))⟩) :
    convOp (T := T) lam₁ hlam₁ - convOp (T := T) lam₂ hlam₂ =
      convOp (T := T) (fun k ↦ lam₁ k - lam₂ k) hsub := by
  ext1 f; apply (fourierBasis (T := T)).repr.injective; ext k; simp [sub_mul]

theorem convOp_comp {lam₁ lam₂ : ℤ → ℂ} (hlam₁ : ∃ C : ℝ, ∀ k, ‖lam₁ k‖ ≤ C)
    (hlam₂ : ∃ C : ℝ, ∀ k, ‖lam₂ k‖ ≤ C)
    (hmul : ∃ C : ℝ, ∀ k, ‖lam₁ k * lam₂ k‖ ≤ C :=
      ⟨max hlam₁.choose 0 * max hlam₂.choose 0, fun k ↦ by
        rw [norm_mul]
        exact mul_le_mul ((hlam₁.choose_spec k).trans (le_max_left _ _))
          ((hlam₂.choose_spec k).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)⟩) :
    (convOp (T := T) lam₁ hlam₁).comp (convOp (T := T) lam₂ hlam₂) =
      convOp (T := T) (fun k ↦ lam₁ k * lam₂ k) hmul := by
  ext1 f; apply (fourierBasis (T := T)).repr.injective; ext k; simp [mul_assoc]

@[simp]
theorem convOp_one (h1 : ∃ C : ℝ, ∀ _ : ℤ, ‖(1 : ℂ)‖ ≤ C := ⟨1, fun _ ↦ by norm_num⟩) :
    convOp (T := T) (fun _ ↦ 1) h1 = 1 := by
  ext1 f; apply (fourierBasis (T := T)).repr.injective; ext k; simp

@[simp]
theorem convOp_zero (h0 : ∃ C : ℝ, ∀ _ : ℤ, ‖(0 : ℂ)‖ ≤ C := ⟨0, fun _ ↦ by norm_num⟩) :
    convOp (T := T) (fun _ ↦ 0) h0 = 0 := by
  ext1 f; apply (fourierBasis (T := T)).repr.injective; ext k; simp

/-- Summability of squared Fourier coefficients for any `L²` function on `AddCircle T`. -/
theorem summable_sq_fourierCoeff (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    Summable fun k : ℤ ↦ ‖fourierCoeff f k‖ ^ 2 :=
  (hasSum_sq_fourierCoeff f).summable

private lemma summable_indicator_sq_fourierCoeff (Λ : Set ℤ)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    Summable fun k : ℤ ↦ Λ.indicator (fun j ↦ ‖fourierCoeff f j‖ ^ 2) k :=
  .of_nonneg_of_le (fun _ ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) _)
    (fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk]) (summable_sq_fourierCoeff f)

private lemma summable_lam_shift_sq_fourierCoeff {lam : ℤ → ℂ} {C : ℝ}
    (hC : ∀ k, ‖lam k‖ ≤ C) (f : Lp ℂ 2 (haarAddCircle (T := T))) (r : ℤ) :
    Summable fun m : ℤ ↦ ‖lam (m + r)‖ ^ 2 * ‖fourierCoeff f m‖ ^ 2 :=
  .of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hC _) 2) (sq_nonneg _))
    ((summable_sq_fourierCoeff f).mul_left (C ^ 2))

private lemma rhoInterval_shift_eq_avg (lam : ℤ → ℂ) (I : IntInterval) (m : ℤ) :
    (I.card : ℝ)⁻¹ * ∑ r ∈ I.toFinset, ‖lam (m + r)‖ ^ 2 = rhoInterval lam (I.shift m) := by
  rw [rhoInterval_def, IntInterval.shift_card]
  congr 1
  refine Finset.sum_bij (fun r _ ↦ r + m)
    (fun r hr ↦ by simpa [IntInterval.mem_shift_toFinset] using hr)
    (fun _ _ _ _ h ↦ by omega)
    (fun k hk ↦ ⟨k - m, by simpa [IntInterval.mem_shift_toFinset] using hk, by omega⟩)
    (fun _ _ ↦ by rw [add_comm])

/-- Parseval identity for the squared `L²` norm in terms of Fourier coefficients. -/
theorem norm_sq_eq_tsum_sq_fourierCoeff (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖f‖ ^ 2 = ∑' k : ℤ, ‖fourierCoeff f k‖ ^ 2 := by
  rw [tsum_sq_fourierCoeff f, Lp.integral_norm_sq_eq_norm_sq f]

/-- Parseval identity for the squared `L²` norm of `Conv_λ f`. -/
theorem norm_sq_convOp_apply (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖convOp (T := T) lam hlam f‖ ^ 2 = ∑' k : ℤ, ‖lam k‖ ^ 2 * ‖fourierCoeff f k‖ ^ 2 := by
  rw [norm_sq_eq_tsum_sq_fourierCoeff]
  exact tsum_congr fun k ↦ by rw [fourierCoeff_convOp, norm_mul, mul_pow]

/-- Parseval identity for the complex inner product on `L²(𝕋)`. -/
theorem inner_eq_tsum_fourierCoeff (g f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ⟪g, f⟫ = ∑' k : ℤ, starRingEnd ℂ (fourierCoeff g k) * fourierCoeff f k := by
  rw [← (fourierBasis (T := T)).tsum_inner_mul_inner g f]
  refine tsum_congr fun k ↦ ?_
  have h1 : ⟪g, (fourierBasis (T := T)) k⟫ = starRingEnd ℂ (fourierCoeff g k) := by
    rw [← inner_conj_symm, ← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  have h2 : ⟪(fourierBasis (T := T)) k, f⟫ = fourierCoeff f k := by
    rw [← HilbertBasis.repr_apply_apply, fourierBasis_repr]
  rw [h1, h2]

@[simp]
theorem adjoint_convOp (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    (hstar : ∃ C : ℝ, ∀ k, ‖starRingEnd ℂ (lam k)‖ ≤ C :=
      ⟨hlam.choose, fun k ↦ by simpa using hlam.choose_spec k⟩) :
    ContinuousLinearMap.adjoint (convOp (T := T) lam hlam) =
      convOp (T := T) (fun k ↦ starRingEnd ℂ (lam k)) hstar := by
  refine ((eq_adjoint_iff _ _).2 fun f g ↦ ?_).symm
  rw [inner_eq_tsum_fourierCoeff, inner_eq_tsum_fourierCoeff]
  refine tsum_congr fun k ↦ ?_
  simp only [fourierCoeff_convOp, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

/-- Operator norm upper bound for a convolution operator from a uniform multiplier bound. -/
theorem norm_convOp_le {lam : ℤ → ℂ} (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) {C : ℝ}
    (hC : ∀ k, ‖lam k‖ ≤ C) :
    ‖convOp (T := T) lam hlam‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg (lam 0)).trans (hC 0)
  refine opNorm_le_bound _ hC0 fun f ↦ ?_
  let d : ℓ^∞(ℤ, ℂ) :=
    ⟨lam, memℓp_infty ⟨hlam.choose, by rintro _ ⟨k, rfl⟩; exact hlam.choose_spec k⟩⟩
  have hd : ‖d‖ ≤ C := lp.norm_le_of_forall_le hC0 hC
  calc
    ‖convOp (T := T) lam hlam f‖
        = ‖lp.diagonalCLM (p := 2) d ((fourierBasis (T := T)).repr f)‖ := by
      rw [convOp_def]; simp [d]
    _ ≤ ‖lp.diagonalCLM (p := 2) d‖ * ‖(fourierBasis (T := T)).repr f‖ := le_opNorm _ _
    _ = ‖d‖ * ‖f‖ := by rw [lp.norm_diagonalCLM, (fourierBasis (T := T)).repr.norm_map]
    _ ≤ C * ‖f‖ := mul_le_mul_of_nonneg_right hd (norm_nonneg f)

/-- Exact operator norm formula for a convolution operator: `‖Conv_λ‖ = sup_{k ∈ ℤ} |λ_k|`. -/
theorem norm_convOp_eq_iSup (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) :
    ‖convOp (T := T) lam hlam‖ = ⨆ k : ℤ, ‖lam k‖ := by
  have hbdd : BddAbove (Set.range fun k : ℤ ↦ ‖lam k‖) :=
    ⟨hlam.choose, by rintro _ ⟨k, rfl⟩; exact hlam.choose_spec k⟩
  refine le_antisymm (norm_convOp_le hlam fun k ↦ le_ciSup hbdd k) (ciSup_le fun k ↦ ?_)
  have hk_norm : ‖fourierLp (T := T) 2 k‖ = 1 := by
    rw [← coe_fourierBasis (T := T)]
    exact (fourierBasis (T := T)).orthonormal.1 k
  have hle := (convOp (T := T) lam hlam).le_opNorm (fourierLp (T := T) 2 k)
  simpa only [convOp_fourierLp, norm_smul, hk_norm, mul_one] using hle

/-- Pointwise `L∞`-`L²` multiplication bound `‖a • f‖ ≤ ‖a‖ * ‖f‖`. -/
theorem norm_lpSMul_le {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (a : Lp ℂ ∞ μ) (f : Lp ℂ 2 μ) :
    ‖a • f‖ ≤ ‖a‖ * ‖f‖ :=
  Lp.norm_smul_le a f

/-- Multiplication by a Fourier monomial `e_n` is isometric on `L²(𝕋)`. -/
theorem norm_fourierLp_smul (n : ℤ) (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖fourierLp (T := T) ∞ n • f‖ = ‖f‖ := by
  rw [← Lp.multiplicationOperator_apply]
  exact Lp.norm_multiplicationOperator_apply_of_ae_norm_eq_one
    (TauCeti.ae_norm_fourierLp_eq_one (T := T) ∞ n) f

/-- Intertwining relation between convolution operators and frequency shifts by `e^{inx}`. -/
theorem convOp_fourierLp_smul (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) (n : ℤ)
    (f : Lp ℂ 2 (haarAddCircle (T := T)))
    (hshift : ∃ C : ℝ, ∀ k, ‖lam (k + n)‖ ≤ C := ⟨hlam.choose, fun _ ↦ hlam.choose_spec _⟩) :
    convOp (T := T) lam hlam (fourierLp (T := T) ∞ n • f) =
      fourierLp (T := T) ∞ n • convOp (T := T) (fun k ↦ lam (k + n)) hshift f := by
  apply (fourierBasis (T := T)).repr.injective
  ext k
  rw [fourierBasis_repr, fourierBasis_repr, fourierCoeff_convOp,
    TauCeti.fourierCoeff_fourierLp_smul, TauCeti.fourierCoeff_fourierLp_smul,
    fourierCoeff_convOp, sub_add_cancel]

/-- Projection `π_O` fixes `e^{iqx} 1_O`. -/
theorem projSet_fourierLp_smul_indicatorConstLp {O : Set (AddCircle T)} (hO : MeasurableSet O)
    (q : ℤ) (c : ℂ) :
    projSet (haarAddCircle (T := T)) hO
        (fourierLp (T := T) ∞ q •
          indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) c) =
      fourierLp (T := T) ∞ q •
        indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) c := by
  apply Lp.ext
  filter_upwards [projSet_apply_ae (haarAddCircle (T := T)) hO
      (fourierLp (T := T) ∞ q •
        indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) c),
    TauCeti.coeFn_fourierLp_smul (T := T) q
      (indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) c),
    indicatorConstLp_coeFn (μ := haarAddCircle (T := T)) (p := 2) (hs := hO)
      (hμs := measure_ne_top (haarAddCircle (T := T)) O) (c := c)] with x hproj hsmul hind
  rw [hproj]
  by_cases hx : x ∈ O <;> simp [hx, hsmul, hind]

/-- Almost-everywhere modulus of `e^{iqx} c 1_O` on `O`. -/
theorem ae_norm_fourierLp_smul_indicatorConstLp {O : Set (AddCircle T)} (hO : MeasurableSet O)
    (q : ℤ) (c : ℂ) :
    ∀ᵐ x ∂haarAddCircle (T := T),
      x ∈ O →
        ‖(fourierLp (T := T) ∞ q •
          indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) c) x‖ = ‖c‖ := by
  filter_upwards [TauCeti.coeFn_fourierLp_smul (T := T) q
      (indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) c),
    indicatorConstLp_coeFn (μ := haarAddCircle (T := T)) (p := 2) (hs := hO)
      (hμs := measure_ne_top (haarAddCircle (T := T)) O) (c := c)] with x hsmul hind hx
  rw [hsmul, hind, Set.indicator_of_mem hx, norm_mul, norm_fourier_eval, one_mul]

/-- Spectral Dirichlet projection `d_Λ *` onto Fourier frequencies in `Λ ⊆ ℤ`. -/
def dirichletProj (Λ : Set ℤ) :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  convOp (Λ.indicator fun _ ↦ (1 : ℂ))
    ⟨1, fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk]⟩

theorem dirichletProj_def (Λ : Set ℤ) :
    dirichletProj (T := T) Λ =
      convOp (Λ.indicator fun _ ↦ (1 : ℂ))
        ⟨1, fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk]⟩ := by
  rw [dirichletProj]

@[simp]
theorem fourierCoeff_dirichletProj (Λ : Set ℤ) (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (dirichletProj (T := T) Λ f) k = Λ.indicator (fourierCoeff f) k := by
  rw [dirichletProj_def, fourierCoeff_convOp]
  by_cases hk : k ∈ Λ <;> simp [hk]

theorem norm_dirichletProj_le (Λ : Set ℤ) : ‖dirichletProj (T := T) Λ‖ ≤ 1 := by
  rw [dirichletProj_def]
  exact norm_convOp_le _ fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk]

/-- Translated spectral Dirichlet projection `d_{a, Λ} *` with multiplier
`k ↦ e^{-ika} 1_Λ(k)`. -/
def dirichletProjShift (a : AddCircle T) (Λ : Set ℤ) :
    Lp ℂ 2 (haarAddCircle (T := T)) →L[ℂ] Lp ℂ 2 (haarAddCircle (T := T)) :=
  convOp (Λ.indicator fun k ↦ fourier (-k) a)
    ⟨1, fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk, fourier_apply, Circle.norm_coe]⟩

theorem dirichletProjShift_def (a : AddCircle T) (Λ : Set ℤ) :
    dirichletProjShift (T := T) a Λ =
      convOp (Λ.indicator fun k ↦ fourier (-k) a)
        ⟨1, fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk, fourier_apply, Circle.norm_coe]⟩ := by
  rw [dirichletProjShift]

@[simp]
theorem fourierCoeff_dirichletProjShift (a : AddCircle T) (Λ : Set ℤ)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) (k : ℤ) :
    fourierCoeff (dirichletProjShift (T := T) a Λ f) k =
      Λ.indicator (fun j ↦ fourier (-j) a * fourierCoeff f j) k := by
  rw [dirichletProjShift_def, fourierCoeff_convOp]
  by_cases hk : k ∈ Λ <;> simp [hk]

@[simp]
theorem dirichletProjShift_zero (Λ : Set ℤ) :
    dirichletProjShift (T := T) 0 Λ = dirichletProj (T := T) Λ := by
  rw [dirichletProjShift_def, dirichletProj_def]
  exact convOp_congr _ _ fun k ↦ by by_cases hk : k ∈ Λ <;> simp [hk]

theorem norm_dirichletProjShift_le (a : AddCircle T) (Λ : Set ℤ) :
    ‖dirichletProjShift (T := T) a Λ‖ ≤ 1 := by
  rw [dirichletProjShift_def]
  exact norm_convOp_le _ fun k ↦ by
    by_cases hk : k ∈ Λ <;> simp [hk, fourier_apply, Circle.norm_coe]

/-- Squared `L²` norm of `d_{a, Λ} * f`. -/
theorem norm_sq_dirichletProjShift (a : AddCircle T) (Λ : Set ℤ)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖dirichletProjShift (T := T) a Λ f‖ ^ 2 =
      ∑' k : ℤ, Λ.indicator (fun j ↦ ‖fourierCoeff f j‖ ^ 2) k := by
  rw [norm_sq_eq_tsum_sq_fourierCoeff]
  refine tsum_congr fun k ↦ ?_
  rw [fourierCoeff_dirichletProjShift]
  by_cases hk : k ∈ Λ <;> simp [hk, fourier_apply, Circle.norm_coe]

/-- Squared `L²` norm of `f - d_Λ * f`. -/
theorem norm_sq_sub_dirichletProj (Λ : Set ℤ) (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖f - dirichletProj (T := T) Λ f‖ ^ 2 =
      ∑' k : ℤ, Λᶜ.indicator (fun j ↦ ‖fourierCoeff f j‖ ^ 2) k := by
  rw [norm_sq_eq_tsum_sq_fourierCoeff]
  refine tsum_congr fun k ↦ ?_
  have hfc : fourierCoeff (f - dirichletProj (T := T) Λ f) k =
      fourierCoeff f k - fourierCoeff (dirichletProj (T := T) Λ f) k := by
    rw [← fourierBasis_repr, map_sub, lp.coeFn_sub, Pi.sub_apply, fourierBasis_repr,
      fourierBasis_repr]
  rw [hfc, fourierCoeff_dirichletProj]
  by_cases hk : k ∈ Λ <;> simp [hk]

/-- Orthogonality of translated Dirichlet projections on disjoint frequency sets. -/
theorem norm_dirichletProjShift_union_sq (a : AddCircle T) {A B : Set ℤ} (hAB : Disjoint A B)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    ‖dirichletProjShift (T := T) a (A ∪ B) f‖ ^ 2 =
      ‖dirichletProjShift (T := T) a A f‖ ^ 2 + ‖dirichletProjShift (T := T) a B f‖ ^ 2 := by
  rw [norm_sq_dirichletProjShift, norm_sq_dirichletProjShift, norm_sq_dirichletProjShift,
    ← (summable_indicator_sq_fourierCoeff A f).tsum_add
      (summable_indicator_sq_fourierCoeff B f)]
  refine tsum_congr fun k ↦ ?_
  rw [Set.indicator_union_of_disjoint hAB]

/-- Action of a singleton translated Dirichlet projection `d_{a, {k}} * f = f_k d_{a, {k}}`. -/
theorem dirichletProjShift_singleton (a : AddCircle T) (k : ℤ)
    (f : Lp ℂ 2 (haarAddCircle (T := T))) :
    dirichletProjShift (T := T) a {k} f =
      fourierCoeff f k • (fourier (-k) a • fourierLp (T := T) 2 k) := by
  apply (fourierBasis (T := T)).repr.injective
  ext j
  rw [fourierBasis_repr, fourierCoeff_dirichletProjShift, map_smul, map_smul,
    lp.coeFn_smul, lp.coeFn_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← coe_fourierBasis (T := T), HilbertBasis.repr_self, lp.single_apply]
  by_cases hj : j = k
  · subst hj; simp [mul_comm]
  · simp [hj]

end ConvolutionOps

section CircleTwoPi

local instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-- Pointwise bound `‖e^{iny} - 1‖ ≤ ‖n‖ * ‖y‖` on `AddCircle (2π)`. -/
theorem norm_fourier_sub_one_le (n : ℤ) (y : AddCircle (2 * Real.pi)) :
    ‖fourier n y - 1‖ ≤ ‖n‖ * ‖y‖ := by
  induction y using QuotientAddGroup.induction_on with
  | H t =>
    let k : ℤ := round ((2 * Real.pi)⁻¹ * t)
    let s : ℝ := t - k * (2 * Real.pi)
    have hs_eq : (s : AddCircle (2 * Real.pi)) = (t : AddCircle (2 * Real.pi)) :=
      QuotientAddGroup.eq.mpr ⟨k, by simp [s, zsmul_eq_mul]⟩
    have hs_norm : |s| = ‖(t : AddCircle (2 * Real.pi))‖ := by rw [AddCircle.norm_eq]
    have hfour : fourier n (t : AddCircle (2 * Real.pi)) =
        Complex.exp (Complex.I * ((n : ℝ) * s : ℝ)) := by
      rw [← hs_eq, fourier_coe_apply]
      congr 1
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
      push_cast; field_simp
    rw [hfour]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    rw [Real.norm_eq_abs, abs_mul, ← Int.norm_eq_abs, hs_norm]

/-- Normalized Haar measure of a closed ball of radius `ε` on `AddCircle (2π)` is at most
`ε / π`. -/
theorem haarAddCircle_closedBall_le (a : AddCircle (2 * Real.pi)) (ε : ℝ) :
    haarAddCircle (Metric.closedBall a ε) ≤ ENNReal.ofReal (ε / Real.pi) := by
  rw [AddCircle.haarAddCircle_eq_smul_volume, smul_apply, smul_eq_mul,
    AddCircle.volume_closedBall]
  calc
    (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (min (2 * Real.pi) (2 * ε))
        ≤ (ENNReal.ofReal (2 * Real.pi))⁻¹ * ENNReal.ofReal (2 * ε) := by
      gcongr; exact min_le_right _ _
    _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 * ε)) := by
      rw [← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
        ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le)]
    _ = ENNReal.ofReal (ε / Real.pi) := by congr 1; field_simp

/-- Localization bound `‖f - e^{im(x-a)} f‖ ≤ ‖m‖ ε ‖f‖` for `f` supported in a closed ball
of radius `ε`. -/
theorem norm_sub_fourier_translate_le {a : AddCircle (2 * Real.pi)} {ε : ℝ} (hε : 0 ≤ ε)
    {Y : Set (AddCircle (2 * Real.pi))} (hY : MeasurableSet Y)
    (hYsub : Y ⊆ Metric.closedBall a ε) {f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))}
    (hf : projSet haarAddCircle hY f = f) (m : ℤ) :
    ‖f - fourierLp (T := 2 * Real.pi) ∞ m • (fourier (-m) a • f)‖ ≤ ‖m‖ * ε * ‖f‖ := by
  have hf_ind : f =ᵐ[haarAddCircle (T := 2 * Real.pi)] Y.indicator f := by
    have h := projSet_apply_ae (haarAddCircle (T := 2 * Real.pi)) hY f
    rwa [hf] at h
  have hpoint : ∀ᵐ x ∂haarAddCircle (T := 2 * Real.pi),
      ‖(f - fourierLp (T := 2 * Real.pi) ∞ m • (fourier (-m) a • f)) x‖ ≤
        ‖((‖m‖ * ε : ℝ) • f) x‖ := by
    filter_upwards [Lp.coeFn_sub f (fourierLp (T := 2 * Real.pi) ∞ m • (fourier (-m) a • f)),
      TauCeti.coeFn_fourierLp_smul (T := 2 * Real.pi) m (fourier (-m) a • f),
      Lp.coeFn_smul (fourier (-m) a) f, Lp.coeFn_smul (‖m‖ * ε : ℝ) f, hf_ind] with
      x hsub hfm hfa hsc hfx
    rw [hsub, Pi.sub_apply, hfm, hfa, Pi.smul_apply, smul_eq_mul, hsc, Pi.smul_apply,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg m) hε),
      ← mul_assoc, ← fourier_sub_right m x a,
      show f x - fourier m (x - a) * f x = (1 - fourier m (x - a)) * f x by ring, norm_mul]
    by_cases hxY : x ∈ Y
    · have hdist : ‖x - a‖ ≤ ε := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hYsub hxY
      have hbd : ‖1 - fourier m (x - a)‖ ≤ ‖m‖ * ε := by
        rw [norm_sub_rev]
        exact (norm_fourier_sub_one_le m (x - a)).trans
          (mul_le_mul_of_nonneg_left hdist (norm_nonneg m))
      exact mul_le_mul_of_nonneg_right hbd (norm_nonneg _)
    · have hf0 : f x = 0 := by simpa [Set.indicator_of_notMem hxY] using hfx
      simp [hf0]
  calc
    ‖f - fourierLp (T := 2 * Real.pi) ∞ m • (fourier (-m) a • f)‖ ≤ ‖(‖m‖ * ε : ℝ) • f‖ :=
      Lp.norm_le_norm_of_ae_le hpoint
    _ = ‖m‖ * ε * ‖f‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg m) hε)]

/-- Localization bound `|f_m - e^{ila} f_{m+l}| ≤ (ε^{3/2} / √π) |l| ‖f‖` for `f` supported
in a closed ball of radius `ε`. -/
theorem norm_fourierCoeff_sub_shift_le {a : AddCircle (2 * Real.pi)} {ε : ℝ} (hε : 0 ≤ ε)
    {Y : Set (AddCircle (2 * Real.pi))} (hY : MeasurableSet Y)
    (hYsub : Y ⊆ Metric.closedBall a ε) {f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))}
    (hf : projSet haarAddCircle hY f = f) (m l : ℤ) :
    ‖fourierCoeff f m - fourier l a * fourierCoeff f (m + l)‖ ≤
      ε ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * ‖l‖ * ‖f‖ := by
  have hf_int : Integrable (⇑f) (haarAddCircle (T := 2 * Real.pi)) :=
    (Lp.memLp f).integrable one_le_two
  have hf_ind : f =ᵐ[haarAddCircle (T := 2 * Real.pi)] Y.indicator f := by
    have h := projSet_apply_ae (haarAddCircle (T := 2 * Real.pi)) hY f
    rwa [hf] at h
  let w : AddCircle (2 * Real.pi) → ℂ := fun x ↦
    Y.indicator (fun x ↦ starRingEnd ℂ (fourier (-m) x * (1 - fourier (-l) (x - a)))) x
  have hw_meas : Measurable w :=
    (continuous_star.comp ((fourier (-m)).continuous.mul (continuous_const.sub
      ((fourier (-l)).continuous.comp
        (continuous_id.sub continuous_const))))).measurable.indicator hY
  have hw_memLp : MemLp w 2 (haarAddCircle (T := 2 * Real.pi)) :=
    MemLp.of_bound hw_meas.aestronglyMeasurable 2 (Eventually.of_forall fun x ↦ by
      dsimp [w]; by_cases hx : x ∈ Y
      · simp only [Set.indicator_of_mem hx, Complex.norm_conj, norm_mul,
          Circle.norm_coe, one_mul]
        exact (norm_sub_le _ _).trans (by norm_num [Circle.norm_coe])
      · simp [Set.indicator_of_notMem hx])
  let g : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := hw_memLp.toLp w
  have hinner : ⟪g, f⟫ = fourierCoeff f m - fourier l a * fourierCoeff f (m + l) := by
    rw [L2.inner_def]
    have h_ae : (fun x ↦ ⟪g x, f x⟫) =ᵐ[haarAddCircle (T := 2 * Real.pi)]
        fun x ↦ fourier (-m) x * f x - fourier l a * (fourier (-(m + l)) x * f x) := by
      filter_upwards [hw_memLp.coeFn_toLp, hf_ind] with x hgx hfx
      rw [hgx, RCLike.inner_apply']
      dsimp [w]
      have hfl : fourier (-m) x * fourier (-l) (x - a) =
          fourier l a * fourier (-(m + l)) x := by
        rw [fourier_sub_right, neg_neg, ← mul_assoc, ← fourier_add, neg_add, mul_comm]
      by_cases hx : x ∈ Y
      · simp only [Set.indicator_of_mem hx, starRingEnd_apply, star_star]
        calc fourier (-m) x * (1 - fourier (-l) (x - a)) * f x
            = fourier (-m) x * f x - fourier (-m) x * fourier (-l) (x - a) * f x := by ring
          _ = fourier (-m) x * f x - fourier l a * (fourier (-(m + l)) x * f x) := by
              rw [hfl]; ring
      · have hf0 : f x = 0 := by simpa [Set.indicator_of_notMem hx] using hfx
        simp [Set.indicator_of_notMem hx, hf0]
    have hint1 : Integrable (fun x ↦ fourier (-m) x * f x)
        (haarAddCircle (T := 2 * Real.pi)) := by
      simpa only [smul_eq_mul] using hf_int.fourier_smul (-m)
    have hint2 : Integrable (fun x ↦ fourier l a * (fourier (-(m + l)) x * f x))
        (haarAddCircle (T := 2 * Real.pi)) :=
      (by simpa only [smul_eq_mul] using hf_int.fourier_smul (-(m + l)) :
        Integrable (fun x ↦ fourier (-(m + l)) x * f x)
          (haarAddCircle (T := 2 * Real.pi))).const_mul (fourier l a)
    rw [integral_congr_ae h_ae, integral_sub hint1 hint2, integral_const_mul]
    simp only [fourierCoeff, smul_eq_mul]
  have hg_sq : ‖g‖ ^ 2 ≤ (ε / Real.pi) * (‖l‖ * ε) ^ 2 := by
    rw [hw_memLp.norm_toLp_sq]
    have hpt : (fun x ↦ ‖w x‖ ^ 2) ≤ᵐ[haarAddCircle (T := 2 * Real.pi)]
        Y.indicator (fun _ ↦ (‖l‖ * ε) ^ 2) := by
      filter_upwards with x
      dsimp [w]; by_cases hx : x ∈ Y
      · simp only [Set.indicator_of_mem hx, Complex.norm_conj, norm_mul,
          Circle.norm_coe, one_mul]
        have hdist : ‖x - a‖ ≤ ε := by
          simpa [Metric.mem_closedBall, dist_eq_norm] using hYsub hx
        have hbd : ‖1 - fourier (-l) (x - a)‖ ≤ ‖l‖ * ε := by
          rw [norm_sub_rev]
          refine (norm_fourier_sub_one_le (-l) (x - a)).trans ?_
          rw [norm_neg]
          exact mul_le_mul_of_nonneg_left hdist (norm_nonneg l)
        exact pow_le_pow_left₀ (norm_nonneg _) hbd 2
      · simp [Set.indicator_of_notMem hx]
    have hle1 := integral_mono_ae (hw_memLp.integrable_norm_pow two_ne_zero)
      ((integrableOn_const (measure_ne_top _ _)).integrable_indicator hY) hpt
    rw [integral_indicator hY, setIntegral_const, smul_eq_mul] at hle1
    refine hle1.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    have hm : haarAddCircle Y ≤ ENNReal.ofReal (ε / Real.pi) :=
      (measure_mono hYsub).trans (haarAddCircle_closedBall_le a ε)
    rw [measureReal_def, ← ENNReal.toReal_ofReal (div_nonneg hε Real.pi_pos.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  have hrhs_sq : (ε ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * ‖l‖) ^ 2 =
      (ε / Real.pi) * (‖l‖ * ε) ^ 2 := by
    rw [mul_pow, div_pow, Real.sq_sqrt Real.pi_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hε]
    norm_num; ring
  have hg_norm : ‖g‖ ≤ ε ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * ‖l‖ := by
    rw [← Real.sqrt_sq (norm_nonneg g), ← Real.sqrt_sq
      (mul_nonneg (div_nonneg (Real.rpow_nonneg hε _) (Real.sqrt_nonneg _)) (norm_nonneg l)),
      hrhs_sq]
    exact Real.sqrt_le_sqrt hg_sq
  calc
    ‖fourierCoeff f m - fourier l a * fourierCoeff f (m + l)‖ = ‖⟪g, f⟫‖ := by rw [hinner]
    _ ≤ ‖g‖ * ‖f‖ := norm_inner_le_norm g f
    _ ≤ (ε ^ ((3 : ℝ) / 2) / Real.sqrt Real.pi * ‖l‖) * ‖f‖ :=
      mul_le_mul_of_nonneg_right hg_norm (norm_nonneg f)

/-- Localization bound `|∑_k e^{-ima} f_k \overline{f_{k+m}} - ‖f‖²| ≤ ‖m‖ ε ‖f‖²`. -/
theorem norm_tsum_fourierCoeff_shift_sub_norm_sq_le {a : AddCircle (2 * Real.pi)} {ε : ℝ}
    (hε : 0 ≤ ε) {Y : Set (AddCircle (2 * Real.pi))} (hY : MeasurableSet Y)
    (hYsub : Y ⊆ Metric.closedBall a ε) {f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))}
    (hf : projSet haarAddCircle hY f = f) (m : ℤ) :
    ‖(∑' k : ℤ, fourier (-m) a * fourierCoeff f k *
        starRingEnd ℂ (fourierCoeff f (k + m))) - (‖f‖ ^ 2 : ℂ)‖ ≤
      ‖m‖ * ε * ‖f‖ ^ 2 := by
  let g : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) :=
    fourierLp (T := 2 * Real.pi) ∞ m • (fourier (-m) a • f)
  have hfg : ⟪f, g⟫ =
      ∑' k : ℤ, fourier (-m) a * fourierCoeff f k * starRingEnd ℂ (fourierCoeff f (k + m)) := by
    rw [inner_eq_tsum_fourierCoeff]
    refine (Equiv.addRight m).tsum_eq
      (fun j ↦ starRingEnd ℂ (fourierCoeff f j) * fourierCoeff g j) |>.symm.trans ?_
    refine tsum_congr fun k ↦ ?_
    change starRingEnd ℂ (fourierCoeff f (k + m)) *
        fourierCoeff (fourierLp (T := 2 * Real.pi) ∞ m • ((fourier (-m) a : ℂ) • f)) (k + m) =
      _
    rw [fourierCoeff_fourierLp_const_smul, add_sub_cancel_right]
    ring
  have hff : ⟪f, f⟫ = (‖f‖ ^ 2 : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have hdiff : ⟪f, f - g⟫ = (‖f‖ ^ 2 : ℂ) -
      ∑' k : ℤ, fourier (-m) a * fourierCoeff f k * starRingEnd ℂ (fourierCoeff f (k + m)) := by
    rw [inner_sub_right, hff, hfg]
  rw [norm_sub_rev, ← hdiff]
  calc
    ‖⟪f, f - g⟫‖ ≤ ‖f‖ * ‖f - g‖ := norm_inner_le_norm f (f - g)
    _ ≤ ‖f‖ * (‖m‖ * ε * ‖f‖) :=
      mul_le_mul_of_nonneg_left (norm_sub_fourier_translate_le hε hY hYsub hf m) (norm_nonneg f)
    _ = ‖m‖ * ε * ‖f‖ ^ 2 := by ring

private lemma norm_sq_convOp_fourierLp_translate (lam : ℤ → ℂ)
    (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) (a : AddCircle (2 * Real.pi))
    (f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))) (r : ℤ) :
    ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 =
      ∑' m : ℤ, ‖lam (m + r)‖ ^ 2 * ‖fourierCoeff f m‖ ^ 2 := by
  rw [norm_sq_convOp_apply]
  refine (Equiv.addRight r).tsum_eq
    (fun k ↦ ‖lam k‖ ^ 2 *
      ‖fourierCoeff (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f)) k‖ ^ 2)
    |>.symm.trans ?_
  refine tsum_congr fun m ↦ ?_
  change ‖lam (m + r)‖ ^ 2 *
      ‖fourierCoeff (fourierLp (T := 2 * Real.pi) ∞ r • ((fourier (-r) a : ℂ) • f)) (m + r)‖ ^ 2 =
    _
  rw [fourierCoeff_fourierLp_const_smul, add_sub_cancel_right, norm_mul, norm_fourier_eval,
    one_mul]

private lemma avg_norm_sq_convOp_translate (lam : ℤ → ℂ)
    (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) {C : ℝ} (hC : ∀ k, ‖lam k‖ ≤ C)
    (a : AddCircle (2 * Real.pi)) (f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)))
    (I : IntInterval) :
    (I.card : ℝ)⁻¹ * ∑ r ∈ I.toFinset,
        ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 =
      ∑' m : ℤ, rhoInterval lam (I.shift m) * ‖fourierCoeff f m‖ ^ 2 := by
  simp_rw [norm_sq_convOp_fourierLp_translate lam hlam a f]
  rw [← Summable.tsum_finsetSum (fun r _ ↦ summable_lam_shift_sq_fourierCoeff hC f r),
    ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [← Finset.sum_mul, ← mul_assoc, rhoInterval_shift_eq_avg]

private lemma avg_norm_sq_translate_diff_le (lam : ℤ → ℂ)
    (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) {C : ℝ} (hC : ∀ k, ‖lam k‖ ≤ C)
    (hC_pos : 0 < C) (a : AddCircle (2 * Real.pi)) {ε : ℝ} (hε0 : 0 ≤ ε)
    {Y : Set (AddCircle (2 * Real.pi))} (hY : MeasurableSet Y)
    (hYsub : Y ⊆ Metric.closedBall a ε) {f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))}
    (hf : projSet haarAddCircle hY f = f) (B : ℕ) :
    ‖convOp lam hlam f‖ ^ 2 ≤
      ((IntInterval.symm B).card : ℝ)⁻¹ * ∑ r ∈ (IntInterval.symm B).toFinset,
          ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 +
        (2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2) * ‖f‖ ^ 2 ∧
      ((IntInterval.symm B).card : ℝ)⁻¹ * ∑ r ∈ (IntInterval.symm B).toFinset,
          ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 ≤
        ‖convOp lam hlam f‖ ^ 2 + (2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2) * ‖f‖ ^ 2 := by
  let I : IntInterval := IntInterval.symm B
  have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr I.card_pos
  have hdiff : ∀ r ∈ I.toFinset, ‖convOp lam hlam f -
      convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ≤
        C * B * ε * ‖f‖ := fun r hr ↦ by
    rw [IntInterval.mem_toFinset_iff, IntInterval.symm_lo, IntInterval.symm_hi] at hr
    have hr_norm : ‖r‖ ≤ (B : ℝ) := by
      rw [Int.norm_eq_abs, abs_le]; exact ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩
    calc ‖convOp lam hlam f -
          convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖
        = ‖convOp lam hlam (f - fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ := by
          rw [← map_sub]
      _ ≤ C * ‖f - fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f)‖ :=
          (le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_convOp_le hlam hC) (norm_nonneg _))
      _ ≤ C * (‖r‖ * ε * ‖f‖) :=
          mul_le_mul_of_nonneg_left (norm_sub_fourier_translate_le hε0 hY hYsub hf r) hC_pos.le
      _ ≤ C * (B * ε * ‖f‖) := by gcongr
      _ = C * B * ε * ‖f‖ := by ring
  have hcross : 2 * (C * ‖f‖) * (C * B * ε * ‖f‖) + (C * B * ε * ‖f‖) ^ 2 =
      (2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2) * ‖f‖ ^ 2 := by ring
  have hu : ‖convOp lam hlam f‖ ≤ C * ‖f‖ :=
    (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right (norm_convOp_le hlam hC) (norm_nonneg _))
  have hsum_le : ∀ g : ℤ → ℝ, ∀ c0, (∀ r ∈ I.toFinset, g r ≤ c0) →
      (I.card : ℝ)⁻¹ * ∑ r ∈ I.toFinset, g r ≤ c0 := fun g c0 hg ↦ by
    have h1 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hg) (inv_nonneg.2 hI_pos.le)
    rwa [Finset.sum_const, IntInterval.toFinset_card, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hI_pos.ne', one_mul] at h1
  constructor
  · have h1 : (I.card : ℝ)⁻¹ * ∑ r ∈ I.toFinset, (‖convOp lam hlam f‖ ^ 2 -
        (2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2) * ‖f‖ ^ 2) ≤
        (I.card : ℝ)⁻¹ * ∑ r ∈ I.toFinset,
          ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r hr ↦ ?_) (inv_nonneg.2 hI_pos.le)
      have hvr : ‖convOp lam hlam
          (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ≤ C * ‖f‖ := by
        refine (le_opNorm _ _).trans ?_
        rw [norm_fourierLp_smul, norm_smul, norm_fourier_eval, one_mul]
        exact mul_le_mul_of_nonneg_right (norm_convOp_le hlam hC) (norm_nonneg _)
      have hsq := norm_sq_sub_le_of_dist hvr (hdiff r hr)
      rw [hcross] at hsq; linarith
    rw [Finset.sum_const, IntInterval.toFinset_card, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hI_pos.ne', one_mul] at h1
    linarith
  · refine hsum_le _ _ fun r hr ↦ ?_
    have h := hdiff r hr
    rw [norm_sub_rev] at h
    have hsq := norm_sq_sub_le_of_dist hu h
    rwa [hcross] at hsq

/-- Uniform local upper bound (`\label{d*f}`) on closed balls: for any `γ > 0`, there exists
`ε₀ > 0` depending only on `lam`, `hlam`, and `γ` such that `‖Conv_λ f‖² ≤ (ρ(λ) + γ) ‖f‖²`
whenever `f` is supported in a closed ball of radius `0 ≤ ε ≤ ε₀`. -/
theorem norm_convOp_projSet_sq_le_closedBall (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ ε₀ →
      ∀ (a : AddCircle (2 * Real.pi)) {Y : Set (AddCircle (2 * Real.pi))}
        (hY : MeasurableSet Y), Y ⊆ Metric.closedBall a ε →
        ∀ {f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))}, projSet haarAddCircle hY f = f →
          ‖convOp lam hlam f‖ ^ 2 ≤ (rho lam + γ) * ‖f‖ ^ 2 := by
  let C : ℝ := max hlam.choose 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC : ∀ k, ‖lam k‖ ≤ C := fun k ↦ (hlam.choose_spec k).trans (le_max_left _ _)
  obtain ⟨M', hM'⟩ := eventually_rhoInterval_le hC (by positivity : 0 < γ / 3)
  let B : ℕ := max M' 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBM' : M' ≤ (IntInterval.symm B).card := by
    rw [IntInterval.symm_card]; have : M' ≤ B := le_max_left _ _; omega
  let errCoeff : ℝ := 2 * C ^ 2 * B + C ^ 2 * B ^ 2
  have herr_pos : 0 < errCoeff := by
    have hB_real : (0 : ℝ) < B := Nat.cast_pos.mpr hB_pos; positivity
  refine ⟨min 1 (γ / (3 * errCoeff)), lt_min zero_lt_one (div_pos hγ (by positivity)),
    fun {ε} hε0 hε a Y hY hYsub f hf ↦ ?_⟩
  have herr_bd : 2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2 ≤ γ / 3 := by
    have hε2 : ε ^ 2 ≤ ε := by nlinarith [hε.trans (min_le_left _ _)]
    calc 2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2
        ≤ 2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε := by gcongr
      _ = errCoeff * ε := by dsimp [errCoeff]; ring
      _ ≤ errCoeff * (γ / (3 * errCoeff)) :=
          mul_le_mul_of_nonneg_left (hε.trans (min_le_right _ _)) herr_pos.le
      _ = γ / 3 := by field_simp
  have htri := (avg_norm_sq_translate_diff_le lam hlam hC hC_pos a hε0 hY hYsub hf B).1
  have havg : ((IntInterval.symm B).card : ℝ)⁻¹ * ∑ r ∈ (IntInterval.symm B).toFinset,
        ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 ≤
      (rho lam + γ / 3) * ‖f‖ ^ 2 := by
    rw [avg_norm_sq_convOp_translate lam hlam hC a f (IntInterval.symm B)]
    have hle : ∑' m : ℤ, rhoInterval lam ((IntInterval.symm B).shift m) * ‖fourierCoeff f m‖ ^ 2 ≤
        ∑' m : ℤ, (rho lam + γ / 3) * ‖fourierCoeff f m‖ ^ 2 := by
      refine Summable.tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_right
          (hM' ((IntInterval.symm B).shift m) (by rw [IntInterval.shift_card]; exact hBM'))
          (sq_nonneg _))
        (.of_nonneg_of_le (fun m ↦ mul_nonneg (rhoInterval_nonneg _ _) (sq_nonneg _))
          (fun m ↦ mul_le_mul_of_nonneg_right
            (rhoInterval_le_of_norm_le hC hC_pos.le _) (sq_nonneg _))
          ((summable_sq_fourierCoeff f).mul_left _))
        ((summable_sq_fourierCoeff f).mul_left _)
    refine hle.trans_eq ?_
    rw [tsum_mul_left, norm_sq_eq_tsum_sq_fourierCoeff]
  nlinarith [sq_nonneg ‖f‖]

/-- Uniform local upper bound (`\label{d*f}`) on open balls. -/
theorem norm_convOp_projSet_sq_le (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (a : AddCircle (2 * Real.pi)) {Y : Set (AddCircle (2 * Real.pi))}
        (hY : MeasurableSet Y), Y ⊆ Metric.ball a ε →
        ∀ {f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi))}, projSet haarAddCircle hY f = f →
          ‖convOp lam hlam f‖ ^ 2 ≤ (rho lam + γ) * ‖f‖ ^ 2 := by
  obtain ⟨ε₀, hε₀_pos, hbd⟩ := norm_convOp_projSet_sq_le_closedBall lam hlam hγ
  exact ⟨ε₀, hε₀_pos, fun hε_pos hε a Y hY hYsub f hf ↦
    hbd hε_pos.le hε a hY (hYsub.trans Metric.ball_subset_closedBall) hf⟩

/-- Operator-norm form of the uniform local upper bound on open balls. -/
theorem norm_convOp_comp_projSet_sq_le (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (a : AddCircle (2 * Real.pi)) {Y : Set (AddCircle (2 * Real.pi))}
        (hY : MeasurableSet Y), Y ⊆ Metric.ball a ε →
          ‖convOp lam hlam ∘L projSet (haarAddCircle (T := 2 * Real.pi)) hY‖ ^ 2 ≤
            rho lam + γ := by
  obtain ⟨ε₀, hε₀_pos, hbd⟩ := norm_convOp_projSet_sq_le lam hlam hγ
  refine ⟨ε₀, hε₀_pos, fun hε_pos hε a Y hY hYsub ↦ ?_⟩
  have hrho_nonneg : 0 ≤ rho lam + γ := add_nonneg (rho_nonneg hlam.choose_spec) hγ.le
  have hop : ‖convOp lam hlam ∘L projSet haarAddCircle hY‖ ≤ Real.sqrt (rho lam + γ) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    have hfix : projSet haarAddCircle hY (projSet haarAddCircle hY f) =
        projSet haarAddCircle hY f :=
      congrArg (· f) (isIdempotentElem_projSet (haarAddCircle (T := 2 * Real.pi)) hY)
    have h3 : ‖(convOp lam hlam ∘L projSet haarAddCircle hY) f‖ ^ 2 ≤ (rho lam + γ) * ‖f‖ ^ 2 :=
      (hbd hε_pos hε a hY hYsub hfix).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (norm_projSet_apply_le haarAddCircle hY f) 2)
        hrho_nonneg)
    calc
      ‖(convOp lam hlam ∘L projSet haarAddCircle hY) f‖
          = Real.sqrt (‖(convOp lam hlam ∘L projSet haarAddCircle hY) f‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((rho lam + γ) * ‖f‖ ^ 2) := Real.sqrt_le_sqrt h3
      _ = Real.sqrt (rho lam + γ) * ‖f‖ := by
        rw [Real.sqrt_mul hrho_nonneg, Real.sqrt_sq (norm_nonneg f)]
  calc
    ‖convOp lam hlam ∘L projSet haarAddCircle hY‖ ^ 2 ≤ (Real.sqrt (rho lam + γ)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hop 2
    _ = rho lam + γ := Real.sq_sqrt hrho_nonneg

/-- Haar measure of `Metric.ball a ε` on `AddCircle (2π)` equals `ε / π` for `ε ≤ π`. -/
theorem haarAddCircle_ball_eq {a : AddCircle (2 * Real.pi)} {ε : ℝ}
    (hεpi : ε ≤ Real.pi) :
    haarAddCircle (Metric.ball a ε) = ENNReal.ofReal (ε / Real.pi) := by
  have hae : (Metric.ball a ε : Set (AddCircle (2 * Real.pi))) =ᵐ[haarAddCircle]
      Metric.closedBall a ε := by
    rw [AddCircle.haarAddCircle_eq_smul_volume]
    exact Measure.ae_smul_measure AddCircle.closedBall_ae_eq_ball.symm _
  rw [measure_congr hae, AddCircle.haarAddCircle_eq_smul_volume, smul_apply, smul_eq_mul,
    AddCircle.volume_closedBall, min_eq_right (by linarith),
    ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.two_pi_pos.le)]
  congr 1; field_simp

/-- Fourier coefficient decay `‖φ_k‖ ≤ 1 / (π ‖k‖)` for `φ = 1_{ball 0 ε}` when
`0 < ε < π` and `k ≠ 0`. -/
theorem norm_fourierCoeff_indicator_ball_zero_le {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi)
    {k : ℤ} (hk : k ≠ 0) :
    ‖fourierCoeff (indicatorConstLp 2
      (measurableSet_ball (x := (0 : AddCircle (2 * Real.pi))) (ε := ε))
      (measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (1 : ℂ)) k‖ ≤
      1 / (Real.pi * ‖k‖) := by
  have hcoe := indicatorConstLp_coeFn (μ := haarAddCircle (T := 2 * Real.pi)) (p := 2)
    (hs := measurableSet_ball (x := (0 : AddCircle (2 * Real.pi))) (ε := ε))
    (hμs := measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (c := (1 : ℂ))
  rw [fourierCoeff_congr_ae hcoe, fourierCoeff_eq_intervalIntegral _ _ (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring,
    intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hmem : ∀ x ∈ Ioc (-Real.pi) Real.pi,
      ((x : AddCircle (2 * Real.pi)) ∈ Metric.ball (0 : AddCircle (2 * Real.pi)) ε ↔
        x ∈ Ioo (-ε) ε) := fun x hx ↦ by
    have hhalf : |x| ≤ |2 * Real.pi| / 2 := by
      rw [abs_of_pos Real.two_pi_pos, mul_div_cancel_left₀ _ two_ne_zero, abs_le]
      exact ⟨hx.1.le, hx.2⟩
    have hnorm : ‖(x : AddCircle (2 * Real.pi))‖ = |x| :=
      (AddCircle.norm_coe_eq_abs_iff (2 * Real.pi) Real.two_pi_pos.ne').2 hhalf
    simp only [Metric.mem_ball, dist_zero_right, hnorm, mem_Ioo, abs_lt]
  have hset : ∫ x in Ioc (-Real.pi) Real.pi,
      fourier (-k) (x : AddCircle (2 * Real.pi)) •
        (Metric.ball (0 : AddCircle (2 * Real.pi)) ε).indicator (fun _ ↦ (1 : ℂ)) x =
      ∫ x in (-ε)..ε, fourier (-k) (x : AddCircle (2 * Real.pi)) := by
    have hcongr : EqOn
        (fun x : ℝ ↦ fourier (-k) (x : AddCircle (2 * Real.pi)) •
          (Metric.ball (0 : AddCircle (2 * Real.pi)) ε).indicator (fun _ ↦ (1 : ℂ)) x)
        ((Ioo (-ε) ε).indicator (fun x : ℝ ↦ fourier (-k) (x : AddCircle (2 * Real.pi))))
        (Ioc (-Real.pi) Real.pi) := fun x hx ↦ by
      by_cases hxm : x ∈ Ioo (-ε) ε
      · simp [Set.indicator_of_mem hxm, Set.indicator_of_mem ((hmem x hx).2 hxm)]
      · simp [Set.indicator_of_notMem hxm,
          Set.indicator_of_notMem (fun h ↦ hxm ((hmem x hx).1 h))]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.2 (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by linarith) (by linarith))),
      ← integral_Ioc_eq_integral_Ioo, intervalIntegral.integral_of_le (by linarith)]
  rw [hset]
  have hint : IntervalIntegrable (fun x : ℝ ↦ fourier (-k) (x : AddCircle (2 * Real.pi)))
      volume (-ε) ε :=
    ((fourier (-k)).continuous.comp (AddCircle.continuous_mk' _)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ has_antideriv_at_fourier_neg instFactTwoPiPos hk x) hint, ← mul_sub]
  let c : ℂ := ((2 * Real.pi : ℝ) : ℂ) / (-2 * Real.pi * Complex.I * k)
  have hc_norm : ‖c‖ = 1 / ‖k‖ := by
    have h2pi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
    have hk0 : ‖k‖ ≠ 0 := by simp [hk]
    dsimp [c]
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg Real.two_pi_pos.le, Real.norm_of_nonneg Real.pi_pos.le,
      Complex.norm_ofNat, Complex.norm_I, Complex.norm_intCast, Int.norm_eq_abs, mul_one]
    field_simp
  have hdiff_norm : ‖fourier (-k) (ε : AddCircle (2 * Real.pi)) -
      fourier (-k) ((-ε : ℝ) : AddCircle (2 * Real.pi))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by simp only [fourier_apply, Circle.norm_coe]; norm_num)
  rw [norm_smul, Real.norm_of_nonneg (by positivity), norm_mul,
    show ‖((2 * Real.pi : ℝ) : ℂ) / (-2 * Real.pi * Complex.I * k)‖ = ‖c‖ from rfl, hc_norm]
  calc 1 / (2 * Real.pi) * (1 / ‖k‖ *
        ‖fourier (-k) (ε : AddCircle (2 * Real.pi)) -
          fourier (-k) ((-ε : ℝ) : AddCircle (2 * Real.pi))‖)
      ≤ 1 / (2 * Real.pi) * (1 / ‖k‖ * 2) := by gcongr
    _ = 1 / (Real.pi * ‖k‖) := by ring

private lemma sum_Ico_inv_sq_le (b N : ℕ) (hb : 1 ≤ b) :
    ∑ n ∈ Finset.Ico (b + 1) (b + 1 + N), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (b : ℝ) := by
  have hind : ∀ M : ℕ, ∑ n ∈ Finset.Ico (b + 1) (b + 1 + M), (1 : ℝ) / (n : ℝ) ^ 2 ≤
      1 / (b : ℝ) - 1 / ((b + M : ℕ) : ℝ) := by
    intro M
    induction M with
    | zero => simp
    | succ M ihM =>
      rw [show b + 1 + (M + 1) = (b + 1 + M) + 1 by omega, Finset.sum_Ico_succ_top (by omega)]
      have hbM : (0 : ℝ) < (b + M : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((b + 1 + M : ℕ) : ℝ) ^ 2 ≤
          1 / ((b + M : ℕ) : ℝ) - 1 / ((b + (M + 1) : ℕ) : ℝ) := by
        rw [← sub_nonneg]
        have hEq : 1 / ((b + M : ℕ) : ℝ) - 1 / ((b + (M + 1) : ℕ) : ℝ) -
              1 / ((b + 1 + M : ℕ) : ℝ) ^ 2 =
            1 / (((b + M : ℕ) : ℝ) * ((b + 1 + M : ℕ) : ℝ) ^ 2) := by
          push_cast; field_simp; ring
        rw [hEq]; positivity
      linarith
  have hpos : (0 : ℝ) ≤ 1 / ((b + N : ℕ) : ℝ) := by positivity
  linarith [hind N]

/-- Fourier tail bound `‖φ - d_{[-b, b]} * φ‖² ≤ (b ε)⁻¹ ‖φ‖²` for `φ = 1_{ball 0 ε}`. -/
theorem norm_sub_dirichletProj_indicator_ball_sq_le {ε : ℝ} (hε0 : 0 < ε) (hεpi : ε < Real.pi)
    {b : ℕ} (hb : 1 ≤ b) :
    let φ : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := indicatorConstLp 2
      (measurableSet_ball (x := (0 : AddCircle (2 * Real.pi))) (ε := ε))
      (measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (1 : ℂ)
    ‖φ - dirichletProj (IntInterval.symm b).toFinset φ‖ ^ 2 ≤
      (1 / ((b : ℝ) * ε)) * ‖φ‖ ^ 2 := by
  intro φ
  have hφ_norm_sq : ‖φ‖ ^ 2 = ε / Real.pi := by
    rw [norm_sq_indicatorConstLp measurableSet_ball (1 : ℂ), norm_one, one_pow, one_mul,
      measureReal_def, haarAddCircle_ball_eq hεpi.le,
      ENNReal.toReal_ofReal (div_nonneg hε0.le Real.pi_pos.le)]
  have hbound_fin : ∀ s : Finset ℤ,
      ∑ k ∈ s, (((IntInterval.symm b).toFinset : Set ℤ)ᶜ).indicator
          (fun j ↦ ‖fourierCoeff φ j‖ ^ 2) k ≤
        2 / (Real.pi ^ 2 * (b : ℝ)) := by
    classical
    intro s
    let N : ℕ := s.sup Int.natAbs + 1
    let J : Finset ℕ := Finset.Ico (b + 1) (b + 1 + N)
    let posI : Finset ℤ := J.image (fun n : ℕ ↦ (n : ℤ))
    let negI : Finset ℤ := J.image (fun n : ℕ ↦ -(n : ℤ))
    let filt : Finset ℤ := s.filter (fun k ↦ k ∉ ((IntInterval.symm b).toFinset : Set ℤ))
    have hsub : filt ⊆ posI ∪ negI := fun k hk ↦ by
      rw [Finset.mem_filter, Finset.mem_coe, IntInterval.mem_toFinset_iff,
        IntInterval.symm_lo, IntInterval.symm_hi] at hk
      have hkJ : k.natAbs ∈ J := by
        have hle := Finset.le_sup (f := Int.natAbs) hk.1
        rw [Finset.mem_Ico]; dsimp [N] at *; omega
      rw [Finset.mem_union]
      rcases le_or_gt 0 k with hkp | hkn
      · left; exact Finset.mem_image.2 ⟨k.natAbs, hkJ, by omega⟩
      · right; exact Finset.mem_image.2 ⟨k.natAbs, hkJ, by omega⟩
    have hsum_filt : ∑ k ∈ s, (((IntInterval.symm b).toFinset : Set ℤ)ᶜ).indicator
          (fun j ↦ ‖fourierCoeff φ j‖ ^ 2) k = ∑ k ∈ filt, ‖fourierCoeff φ k‖ ^ 2 := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun k _ ↦ by
        by_cases hk : k ∈ ((IntInterval.symm b).toFinset : Set ℤ) <;> simp [hk]
    have hdisj : Disjoint posI negI := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.1 hk1
      obtain ⟨n₂, hn₂, hEq⟩ := Finset.mem_image.1 hk2
      rw [Finset.mem_Ico] at hn₁ hn₂; omega
    have hle_union : ∑ k ∈ filt, ‖fourierCoeff φ k‖ ^ 2 ≤
        ∑ k ∈ posI, ‖fourierCoeff φ k‖ ^ 2 + ∑ k ∈ negI, ‖fourierCoeff φ k‖ ^ 2 := by
      rw [← Finset.sum_union hdisj]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ sq_nonneg _
    have hhalf_bd : ∀ (g : ℕ → ℤ), Function.Injective g →
        (∀ n ∈ J, ‖g n‖ = (n : ℝ)) → (∀ n ∈ J, g n ≠ 0) →
        ∑ k ∈ J.image g, ‖fourierCoeff φ k‖ ^ 2 ≤ 1 / (Real.pi ^ 2 * (b : ℝ)) := by
      intro g hg_inj hg_norm hg_nz
      rw [Finset.sum_image (fun x _ y _ h ↦ hg_inj h)]
      calc ∑ n ∈ J, ‖fourierCoeff φ (g n)‖ ^ 2
          ≤ ∑ n ∈ J, (Real.pi ^ 2)⁻¹ * ((1 : ℝ) / (n : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            have hkbd := norm_fourierCoeff_indicator_ball_zero_le hε0 hεpi (hg_nz n hn)
            rw [hg_norm n hn] at hkbd
            exact (pow_le_pow_left₀ (norm_nonneg _) hkbd 2).trans_eq (by ring)
        _ = (Real.pi ^ 2)⁻¹ * ∑ n ∈ J, (1 : ℝ) / (n : ℝ) ^ 2 := (Finset.mul_sum _ _ _).symm
        _ ≤ (Real.pi ^ 2)⁻¹ * (1 / (b : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_inv_sq_le b N hb) (by positivity)
        _ = 1 / (Real.pi ^ 2 * (b : ℝ)) := by ring
    have hpos_bd : ∑ k ∈ posI, ‖fourierCoeff φ k‖ ^ 2 ≤ 1 / (Real.pi ^ 2 * (b : ℝ)) :=
      hhalf_bd (fun n : ℕ ↦ (n : ℤ)) Nat.cast_injective
        (fun n _ ↦ by simp) (fun n hn ↦ by rw [Finset.mem_Ico] at hn; omega)
    have hneg_bd : ∑ k ∈ negI, ‖fourierCoeff φ k‖ ^ 2 ≤ 1 / (Real.pi ^ 2 * (b : ℝ)) :=
      hhalf_bd (fun n : ℕ ↦ -(n : ℤ)) (fun _ _ h ↦ by exact_mod_cast neg_injective h)
        (fun n _ ↦ by simp) (fun n hn ↦ by rw [Finset.mem_Ico] at hn; omega)
    rw [hsum_filt]
    exact hle_union.trans ((add_le_add hpos_bd hneg_bd).trans_eq (by ring))
  rw [norm_sq_sub_dirichletProj]
  refine (summable_indicator_sq_fourierCoeff (((IntInterval.symm b).toFinset : Set ℤ)ᶜ) φ
    |>.tsum_le_of_sum_le hbound_fin).trans ?_
  rw [hφ_norm_sq]
  have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
  have h2pi : (2 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_three]
  calc 2 / (Real.pi ^ 2 * (b : ℝ)) ≤ Real.pi / (Real.pi ^ 2 * (b : ℝ)) := by gcongr
    _ = 1 / ((b : ℝ) * ε) * (ε / Real.pi) := by field_simp

private lemma ball_shift_rhoInterval_ge {lam : ℤ → ℂ} {M' b B : ℕ} {s ε : ℝ} (hs : 0 < s)
    (hε : 0 < ε) (hB_ge : s / (2 * ε) ≤ (B : ℝ))
    (hM' : ∀ I : IntInterval, M' ≤ I.card → rhoInterval lam I ≤ rho lam + s ^ 3)
    {J : IntInterval} (hJ_rho : rho lam - s ^ 3 < rhoInterval lam J)
    (hJ_hi : (J.card : ℝ) ≤ 2 * (2 / (s * ε) + 1) + 1) (h3s : 3 * s * ε ≤ 1) {q : ℤ}
    (hq_dist : (b : ℤ) + B + M' ≤ q - J.lo ∧ (b : ℤ) + B + M' ≤ J.hi - q) :
    ∀ m ∈ ((IntInterval.symm b).shift q).toFinset,
      max (rho lam - 10 * s) 0 ≤ rhoInterval lam ((IntInterval.symm B).shift m) := by
  intro m hm
  refine max_le ?_ (rhoInterval_nonneg lam _)
  rw [IntInterval.mem_shift_toFinset, IntInterval.mem_toFinset_iff,
    IntInterval.symm_lo, IntInterval.symm_hi] at hm
  have hleft : J.lo + M' ≤ ((IntInterval.symm B).shift m).lo := by
    simp only [IntInterval.shift_lo, IntInterval.symm_lo]; omega
  have hright : ((IntInterval.symm B).shift m).hi + M' ≤ J.hi := by
    simp only [IntInterval.shift_hi, IntInterval.symm_hi]; omega
  have hlem := rho_sub_rhoInterval_subset_le hM' hJ_rho.le hleft hright
  have hJ_ub : (J.card : ℝ) ≤ 5 / (s * ε) := by
    have h1 : (3 : ℝ) ≤ 1 / (s * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hdiv : 2 * (2 / (s * ε) + 1) + 1 = 4 * (1 / (s * ε)) + 3 := by ring
    have h5 : 5 / (s * ε) = 5 * (1 / (s * ε)) := by ring
    linarith
  have hIB_lb : s / ε ≤ (((IntInterval.symm B).shift m).card : ℝ) := by
    rw [IntInterval.shift_card, IntInterval.symm_card]
    have h2 : s / ε = 2 * (s / (2 * ε)) := by ring
    push_cast; linarith
  have hcard_ratio :
      (J.card : ℝ) / (((IntInterval.symm B).shift m).card : ℝ) ≤ 5 / s ^ 2 :=
    (div_le_div₀ (by positivity) hJ_ub (by positivity) hIB_lb).trans_eq (by field_simp)
  have hbound : rho lam - rhoInterval lam ((IntInterval.symm B).shift m) ≤ 10 * s := calc
    rho lam - rhoInterval lam ((IntInterval.symm B).shift m)
        ≤ (s ^ 3 + s ^ 3) * ((J.card : ℝ) / (((IntInterval.symm B).shift m).card : ℝ)) -
            s ^ 3 := hlem
    _ ≤ (2 * s ^ 3) * (5 / s ^ 2) - s ^ 3 := by rw [two_mul]; gcongr
    _ = 10 * s - s ^ 3 := by field_simp; ring
    _ ≤ 10 * s := by linarith [pow_pos hs 3]
  linarith

private lemma ball_indicator_trunc_norm_sq (a : AddCircle (2 * Real.pi)) {ε c s : ℝ}
    (hε0 : 0 < ε) (hεpi : ε < Real.pi) (hc : 0 < c) {b : ℕ} (hb : 1 ≤ b)
    (hb_inv : 1 / ((b : ℝ) * ε) ≤ 3 * s) (q : ℤ) :
    let φ := indicatorConstLp 2 (measurableSet_ball (x := a) (ε := ε))
      (measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (c : ℂ)
    let f := fourierLp (T := 2 * Real.pi) ∞ q • φ
    (1 - 3 * s) * ‖f‖ ^ 2 ≤
      ∑ m ∈ ((IntInterval.symm b).shift q).toFinset, ‖fourierCoeff f m‖ ^ 2 := by
  intro φ f
  let φ₀ : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)) := indicatorConstLp 2
    (measurableSet_ball (x := (0 : AddCircle (2 * Real.pi))) (ε := ε))
    (measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (1 : ℂ)
  have hf_norm_sq : ‖f‖ ^ 2 = c ^ 2 * ‖φ₀‖ ^ 2 := by
    dsimp [f, φ, φ₀]
    rw [norm_fourierLp_smul, norm_sq_indicatorConstLp, norm_sq_indicatorConstLp,
      measureReal_def, measureReal_def, haarAddCircle_ball_eq hεpi.le,
      haarAddCircle_ball_eq hεpi.le, Complex.norm_real, Real.norm_of_nonneg hc.le,
      norm_one, one_pow, one_mul]
  have hcoeff_mod : ∀ k : ℤ, ‖fourierCoeff φ k‖ = c * ‖fourierCoeff φ₀ k‖ := fun k ↦ by
    have h1 : fourierCoeff φ k = (c : ℂ) * fourier (-k) a * fourierCoeff φ₀ k := by
      rw [fourierCoeff_congr_ae (indicatorConstLp_coeFn
            (μ := haarAddCircle (T := 2 * Real.pi)) (p := 2)
            (hs := measurableSet_ball (x := a) (ε := ε))
            (hμs := measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (c := (c : ℂ))),
        fourierCoeff_congr_ae (indicatorConstLp_coeFn
            (μ := haarAddCircle (T := 2 * Real.pi)) (p := 2)
            (hs := measurableSet_ball (x := (0 : AddCircle (2 * Real.pi))) (ε := ε))
            (hμs := measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (c := (1 : ℂ)))]
      simp only [fourierCoeff, smul_eq_mul]
      rw [← integral_add_right_eq_self _ a]
      have hpt : (fun x ↦ fourier (-k) (x + a) *
            (Metric.ball a ε).indicator (fun _ ↦ (c : ℂ)) (x + a)) =
          fun x ↦ ((c : ℂ) * fourier (-k) a) * (fourier (-k) x *
            (Metric.ball (0 : AddCircle (2 * Real.pi)) ε).indicator (fun _ ↦ (1 : ℂ)) x) := by
        funext x
        have hmem : x + a ∈ Metric.ball a ε ↔
            x ∈ Metric.ball (0 : AddCircle (2 * Real.pi)) ε := by
          simp [Metric.mem_ball, dist_eq_norm]
        by_cases hx : x ∈ Metric.ball (0 : AddCircle (2 * Real.pi)) ε
        · simp only [Set.indicator_of_mem hx, Set.indicator_of_mem (hmem.2 hx),
            fourier_add_right]; ring
        · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h ↦ hx (hmem.1 h))]
      rw [hpt, integral_const_mul]
    rw [h1, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le,
      norm_fourier_eval, mul_one]
  have hshift_sum : ∑ m ∈ ((IntInterval.symm b).shift q).toFinset, ‖fourierCoeff f m‖ ^ 2 =
      c ^ 2 * ∑ k ∈ (IntInterval.symm b).toFinset, ‖fourierCoeff φ₀ k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun m _ ↦ m - q)
      (fun m hm ↦ by simpa [IntInterval.mem_shift_toFinset] using hm)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k + q, by simpa [IntInterval.mem_shift_toFinset] using hk, by omega⟩)
      (fun m _ ↦ by dsimp [f]; rw [TauCeti.fourierCoeff_fourierLp_smul, hcoeff_mod, mul_pow])
  have hsplit : ‖φ₀‖ ^ 2 = ∑ k ∈ (IntInterval.symm b).toFinset, ‖fourierCoeff φ₀ k‖ ^ 2 +
      ‖φ₀ - dirichletProj (IntInterval.symm b).toFinset φ₀‖ ^ 2 := by
    let I : Finset ℤ := (IntInterval.symm b).toFinset
    have hfin_tsum : ∑ k ∈ I, ‖fourierCoeff φ₀ k‖ ^ 2 =
        ∑' k : ℤ, (I : Set ℤ).indicator (fun j ↦ ‖fourierCoeff φ₀ j‖ ^ 2) k :=
      (Finset.sum_congr rfl fun k hk ↦
        (Set.indicator_of_mem hk fun j ↦ ‖fourierCoeff φ₀ j‖ ^ 2).symm).trans
        (tsum_eq_sum fun _ hk ↦ Set.indicator_of_notMem hk _).symm
    rw [norm_sq_sub_dirichletProj, norm_sq_eq_tsum_sq_fourierCoeff, hfin_tsum,
      ← (summable_indicator_sq_fourierCoeff (I : Set ℤ) φ₀).tsum_add
        (summable_indicator_sq_fourierCoeff ((I : Set ℤ)ᶜ) φ₀)]
    exact tsum_congr fun k ↦ by by_cases hk : k ∈ (I : Set ℤ) <;> simp [hk]
  have htail := (norm_sub_dirichletProj_indicator_ball_sq_le hε0 hεpi hb).trans
    (mul_le_mul_of_nonneg_right hb_inv (sq_nonneg _))
  rw [hshift_sum, hf_norm_sq]
  exact (by ring : (1 - 3 * s) * (c ^ 2 * ‖φ₀‖ ^ 2) = c ^ 2 * ((1 - 3 * s) * ‖φ₀‖ ^ 2)) ▸
    mul_le_mul_of_nonneg_left (by linarith :
      (1 - 3 * s) * ‖φ₀‖ ^ 2 ≤ ∑ k ∈ (IntInterval.symm b).toFinset, ‖fourierCoeff φ₀ k‖ ^ 2)
      (sq_nonneg c)

/-- Local lower bound (`\label{inverse}`) on open balls `Metric.ball a ε`, constructed faithfully
via `exists_intInterval_card_between` (`lem:C<J<2C`), `rho_sub_rhoInterval_subset_le`
(`lem:rhoJ0`), and the Fourier tail decay of `1_{ball 0 ε}`. -/
theorem exists_ball_norm_convOp_sq_ge (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    {γ : ℝ} (hγ : 0 < γ) :
    ∃ ε₀ > 0, ∀ {ε : ℝ}, 0 < ε → ε ≤ ε₀ →
      ∀ (a : AddCircle (2 * Real.pi)) {c : ℝ}, 0 < c →
        ∃ f : Lp ℂ 2 (haarAddCircle (T := 2 * Real.pi)),
          projSet haarAddCircle (measurableSet_ball (x := a) (ε := ε)) f = f ∧
          (∀ᵐ x ∂haarAddCircle (T := 2 * Real.pi), x ∈ Metric.ball a ε → ‖f x‖ = c) ∧
          (rho lam - γ) * ‖f‖ ^ 2 ≤ ‖convOp lam hlam f‖ ^ 2 := by
  let C : ℝ := max hlam.choose 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hC : ∀ k, ‖lam k‖ ≤ C := fun k ↦ (hlam.choose_spec k).trans (le_max_left _ _)
  have hrho_nonneg : 0 ≤ rho lam := rho_nonneg hC
  let denom : ℝ := 2 * (10 + 3 * rho lam + 3 * C ^ 2)
  have hdenom_pos : 0 < denom := by positivity
  let s : ℝ := min (1 / 10) (γ / denom)
  have hs_pos : 0 < s := lt_min (by norm_num) (div_pos hγ hdenom_pos)
  have hs_le_tenth : s ≤ 1 / 10 := min_le_left _ _
  have hs_le_γ : s ≤ γ / denom := min_le_right _ _
  obtain ⟨M', hM'⟩ := eventually_rhoInterval_le hC (pow_pos hs_pos 3)
  let ε₀ : ℝ := min 1 (min (Real.pi / 2) (min (s / (4 * (M' : ℝ) + 4)) (s ^ 2 / 40)))
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (lt_min (half_pos Real.pi_pos)
    (lt_min (div_pos hs_pos (by positivity)) (div_pos (sq_pos_of_pos hs_pos) (by norm_num))))
  refine ⟨ε₀, hε₀_pos, fun {ε} hε0 hε a {c} hc ↦ ?_⟩
  have hε_le_one : ε ≤ 1 := hε.trans (min_le_left _ _)
  have hε_lt_pi : ε < Real.pi := by
    have := hε.trans ((min_le_right _ _).trans (min_le_left _ _)); linarith [Real.pi_pos]
  have hε_s2_mul : 40 * ε ≤ s ^ 2 := by
    have := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  have hε_M' : (M' : ℝ) + 1 ≤ s / (4 * ε) := by
    have h1 := hε.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    rw [le_div_iff₀ (by positivity)] at h1 ⊢; linarith
  have hs_le_s2 : s ^ 2 ≤ s := (sq s).trans_le (by nlinarith)
  have h6s : 6 * s * ε ≤ 1 := (by gcongr : 6 * s * ε ≤ 6 * (1 / 10) * 1).trans (by norm_num)
  have h3s : 3 * s * ε ≤ 1 := by linarith [mul_pos hs_pos hε0]
  have h4s2 : 4 * s ^ 2 ≤ 1 := (by gcongr : 4 * s ^ 2 ≤ 4 * (1 / 10) ^ 2).trans (by norm_num)
  let C_len : ℝ := 2 / (s * ε) + 1
  have hC_len : 1 < C_len := by dsimp [C_len]; linarith [show 0 < 2 / (s * ε) by positivity]
  obtain ⟨J, hJ_lo, hJ_hi, hJ_rho⟩ := exists_intInterval_card_between hC (pow_pos hs_pos 3) hC_len
  let q : ℤ := (J.lo + J.hi) / 2
  let B : ℕ := Nat.floor (s / ε)
  let b : ℕ := Nat.floor (1 / (2 * s * ε))
  have hB_ge : s / (2 * ε) ≤ (B : ℝ) := by
    have hsε : 1 ≤ s / (2 * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hfl := Nat.lt_floor_add_one (s / ε)
    have hhalf : s / ε - s / (2 * ε) = s / (2 * ε) := by ring
    linarith
  have hB_le : (B : ℝ) ≤ s / ε := Nat.floor_le (by positivity)
  have hb_ge : 1 / (3 * s * ε) ≤ (b : ℝ) := by
    have hsε : 1 ≤ 1 / (6 * s * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hfl := Nat.lt_floor_add_one (1 / (2 * s * ε))
    have hsub : 1 / (2 * s * ε) - 1 / (3 * s * ε) = 1 / (6 * s * ε) := by field_simp; ring
    linarith
  have hb_pos : 1 ≤ b := by
    have h1 : (1 : ℝ) ≤ 1 / (3 * s * ε) := by rw [le_div_iff₀ (by positivity)]; linarith
    exact_mod_cast h1.trans hb_ge
  have hmargin : (b : ℝ) + (B : ℝ) + (M' : ℝ) ≤ (J.card - 1 : ℝ) / 2 := by
    have hJ_half : 1 / (s * ε) ≤ (J.card - 1 : ℝ) / 2 := by
      dsimp [C_len] at hJ_lo; linarith [show (2 / (s * ε)) / 2 = 1 / (s * ε) by ring]
    have hse : s / ε ≤ 1 / (4 * s * ε) := by
      rw [div_le_div_iff₀ hε0 (by positivity)]
      exact (by ring : (4 * s ^ 2) * ε = s * (4 * s * ε)) ▸
        mul_le_mul_of_nonneg_right h4s2 hε0.le
    have hB_bd : (B : ℝ) ≤ 1 / (4 * s * ε) := hB_le.trans hse
    have hM_bd : (M' : ℝ) ≤ 1 / (4 * s * ε) := by
      have hq : s / (4 * ε) ≤ s / ε :=
        div_le_div_of_nonneg_left hs_pos.le hε0 (by linarith)
      linarith
    have hb_le : (b : ℝ) ≤ 1 / (2 * s * ε) := Nat.floor_le (by positivity)
    have hsum_1 : 1 / (2 * s * ε) + 1 / (4 * s * ε) + 1 / (4 * s * ε) = 1 / (s * ε) := by
      field_simp; ring
    linarith
  have hq_dist : (b : ℤ) + B + M' ≤ q - J.lo ∧ (b : ℤ) + B + M' ≤ J.hi - q := by
    have hcard_eq : (J.card : ℤ) - 1 = J.hi - J.lo := by
      have := J.hle; rw [IntInterval.card_def]; omega
    have h2' : 2 * ((b : ℤ) + B + M') ≤ (J.card : ℤ) - 1 := by
      exact_mod_cast (by push_cast; linarith :
        (2 : ℝ) * (((b : ℤ) + B + M' : ℤ) : ℝ) ≤ ((J.card : ℤ) - 1 : ℝ))
    dsimp [q]; omega
  let φ := indicatorConstLp 2 (measurableSet_ball (x := a) (ε := ε))
    (measure_ne_top (haarAddCircle (T := 2 * Real.pi)) _) (c : ℂ)
  let f := fourierLp (T := 2 * Real.pi) ∞ q • φ
  refine ⟨f, projSet_fourierLp_smul_indicatorConstLp measurableSet_ball q (c : ℂ), ?_, ?_⟩
  · filter_upwards [ae_norm_fourierLp_smul_indicatorConstLp
        (T := 2 * Real.pi) measurableSet_ball q (c : ℂ)] with x hx hmem
    simpa [Complex.norm_real, Real.norm_of_nonneg hc.le] using hx hmem
  · have hBe : (B : ℝ) * ε ≤ s :=
      (mul_le_mul_of_nonneg_right hB_le hε0.le).trans_eq (div_mul_cancel₀ _ hε0.ne')
    have hub_raw := (avg_norm_sq_translate_diff_le lam hlam hC hC_pos a hε0.le measurableSet_ball
      Metric.ball_subset_closedBall
      (projSet_fourierLp_smul_indicatorConstLp measurableSet_ball q (c : ℂ)) B).2
    have hBe_sq : 2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2 ≤
        2 * C ^ 2 * s + C ^ 2 * s ^ 2 := by
      have h2 : (B : ℝ) ^ 2 * ε ^ 2 ≤ s ^ 2 :=
        (mul_pow (B : ℝ) ε 2).symm.trans_le (pow_le_pow_left₀ (by positivity) hBe 2)
      calc 2 * C ^ 2 * B * ε + C ^ 2 * B ^ 2 * ε ^ 2
          = 2 * C ^ 2 * ((B : ℝ) * ε) + C ^ 2 * ((B : ℝ) ^ 2 * ε ^ 2) := by ring
        _ ≤ 2 * C ^ 2 * s + C ^ 2 * s ^ 2 := by gcongr
    have havg_ub : ((IntInterval.symm B).card : ℝ)⁻¹ * ∑ r ∈ (IntInterval.symm B).toFinset,
          ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 ≤
        ‖convOp lam hlam f‖ ^ 2 + (2 * C ^ 2 * s + C ^ 2 * s ^ 2) * ‖f‖ ^ 2 :=
      hub_raw.trans (by gcongr)
    have hb_inv : 1 / ((b : ℝ) * ε) ≤ 3 * s := by
      have h1 : (1 / (3 * s) : ℝ) ≤ (b : ℝ) * ε :=
        (le_of_eq (by field_simp)).trans (mul_le_mul_of_nonneg_right hb_ge hε0.le)
      rw [one_div_le (by positivity) (by positivity)]
      convert h1 using 1
    have hf_trunc := ball_indicator_trunc_norm_sq a hε0 hε_lt_pi hc hb_pos hb_inv q
    have hm_rho := ball_shift_rhoInterval_ge hs_pos hε0 hB_ge hM' hJ_rho hJ_hi h3s hq_dist
    have havg_lb : max (rho lam - 10 * s) 0 * (1 - 3 * s) * ‖f‖ ^ 2 ≤
        ((IntInterval.symm B).card : ℝ)⁻¹ * ∑ r ∈ (IntInterval.symm B).toFinset,
          ‖convOp lam hlam (fourierLp (T := 2 * Real.pi) ∞ r • (fourier (-r) a • f))‖ ^ 2 := by
      rw [avg_norm_sq_convOp_translate lam hlam hC a f (IntInterval.symm B)]
      have hsumm_all : Summable fun m : ℤ ↦
          rhoInterval lam ((IntInterval.symm B).shift m) * ‖fourierCoeff f m‖ ^ 2 :=
        .of_nonneg_of_le (fun m ↦ mul_nonneg (rhoInterval_nonneg _ _) (sq_nonneg _))
          (fun m ↦ mul_le_mul_of_nonneg_right (rhoInterval_le_of_norm_le hC hC_pos.le _)
            (sq_nonneg _)) ((summable_sq_fourierCoeff f).mul_left _)
      calc max (rho lam - 10 * s) 0 * (1 - 3 * s) * ‖f‖ ^ 2
          ≤ max (rho lam - 10 * s) 0 *
              ∑ m ∈ ((IntInterval.symm b).shift q).toFinset, ‖fourierCoeff f m‖ ^ 2 := by
            rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hf_trunc (le_max_right _ _)
        _ = ∑ m ∈ ((IntInterval.symm b).shift q).toFinset,
              max (rho lam - 10 * s) 0 * ‖fourierCoeff f m‖ ^ 2 := Finset.mul_sum _ _ _
        _ ≤ ∑ m ∈ ((IntInterval.symm b).shift q).toFinset,
              rhoInterval lam ((IntInterval.symm B).shift m) * ‖fourierCoeff f m‖ ^ 2 :=
            Finset.sum_le_sum fun m hm ↦ mul_le_mul_of_nonneg_right (hm_rho m hm) (sq_nonneg _)
        _ ≤ ∑' m : ℤ, rhoInterval lam ((IntInterval.symm B).shift m) * ‖fourierCoeff f m‖ ^ 2 :=
            hsumm_all.sum_le_tsum _ fun _ _ ↦ mul_nonneg (rhoInterval_nonneg _ _) (sq_nonneg _)
    have herr_s : (10 + 3 * rho lam + 3 * C ^ 2) * s ≤ γ / 2 :=
      (mul_le_mul_of_nonneg_left hs_le_γ (by positivity)).trans_eq (by dsimp [denom]; field_simp)
    have hcomb2 : rho lam - γ ≤
        max (rho lam - 10 * s) 0 * (1 - 3 * s) - (2 * C ^ 2 * s + C ^ 2 * s ^ 2) := by
      have hcomb1 : (rho lam - 10 * s) * (1 - 3 * s) ≤ max (rho lam - 10 * s) 0 * (1 - 3 * s) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
      have hcs : C ^ 2 * s ^ 2 ≤ C ^ 2 * s := mul_le_mul_of_nonneg_left hs_le_s2 (sq_nonneg _)
      have hexp : (rho lam - 10 * s) * (1 - 3 * s) =
          rho lam - (10 + 3 * rho lam) * s + 30 * s ^ 2 := by ring
      linarith [sq_nonneg s]
    have hmul_comb := mul_le_mul_of_nonneg_right hcomb2 (sq_nonneg ‖f‖)
    rw [sub_mul] at hmul_comb
    linarith

/-- Repaired Corollary `cor:conv`: `‖Conv_λ π_{B(a, ε)}‖² → ρ(λ)` as `ε → 0⁺`. -/
theorem tendsto_norm_convOp_projSet_ball_sq (lam : ℤ → ℂ) (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C)
    (a : AddCircle (2 * Real.pi)) :
    Tendsto (fun ε : ℝ ↦
        ‖convOp lam hlam ∘L
          projSet (haarAddCircle (T := 2 * Real.pi)) (measurableSet_ball (x := a) (ε := ε))‖ ^ 2)
      (𝓝[>] 0) (𝓝 (rho lam)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro γ hγ
  obtain ⟨ε₁, hε₁_pos, hub⟩ := norm_convOp_comp_projSet_sq_le lam hlam (half_pos hγ)
  obtain ⟨ε₂, hε₂_pos, hlb⟩ := exists_ball_norm_convOp_sq_ge lam hlam (half_pos hγ)
  refine ⟨min ε₁ ε₂, lt_min hε₁_pos hε₂_pos, fun {ε} hε_pos hdist ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  rw [Real.dist_eq, sub_zero, abs_of_pos hε0] at hdist
  let op := convOp lam hlam ∘L
    projSet (haarAddCircle (T := 2 * Real.pi)) (measurableSet_ball (x := a) (ε := ε))
  have hU : ‖op‖ ^ 2 ≤ rho lam + γ / 2 :=
    hub hε0 (hdist.le.trans (min_le_left _ _)) a measurableSet_ball Subset.rfl
  obtain ⟨f, hf_proj, hf_mod, hf_sq⟩ :=
    hlb hε0 (hdist.le.trans (min_le_right _ _)) a (c := 1) zero_lt_one
  have hf_pos : 0 < ‖f‖ ^ 2 := by
    rw [← Lp.integral_norm_sq_eq_norm_sq f]
    have hball_pos : 0 < haarAddCircle (Metric.ball a ε) := by
      rw [AddCircle.haarAddCircle_eq_smul_volume, smul_apply, smul_eq_mul,
        measure_congr AddCircle.closedBall_ae_eq_ball.symm, AddCircle.volume_closedBall]
      exact pos_iff_ne_zero.2 (mul_ne_zero (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top)
        (ENNReal.ofReal_pos.2 (lt_min Real.two_pi_pos (by linarith))).ne')
    have hreal_pos : 0 < (haarAddCircle (T := 2 * Real.pi)).real (Metric.ball a ε) :=
      ENNReal.toReal_pos hball_pos.ne' (measure_ne_top _ _)
    have hball_int :
        ∫ x in Metric.ball a ε, ‖f x‖ ^ 2 ∂haarAddCircle (T := 2 * Real.pi) =
          (haarAddCircle (T := 2 * Real.pi)).real (Metric.ball a ε) := by
      rw [setIntegral_congr_ae measurableSet_ball
        (hf_mod.mono fun x hx hmem ↦ by rw [hx hmem, one_pow])]; simp
    have hle :
        ∫ x in Metric.ball a ε, ‖f x‖ ^ 2 ∂haarAddCircle (T := 2 * Real.pi) ≤
          ∫ x, ‖f x‖ ^ 2 ∂haarAddCircle (T := 2 * Real.pi) :=
      setIntegral_le_integral ((Lp.memLp f).integrable_norm_pow two_ne_zero)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    linarith
  have hL : rho lam - γ / 2 ≤ ‖op‖ ^ 2 := by
    have h1 : ‖convOp lam hlam f‖ ≤ ‖op‖ * ‖f‖ := by
      simpa only [op, comp_apply, hf_proj] using op.le_opNorm f
    have h2 : ‖convOp lam hlam f‖ ^ 2 ≤ ‖op‖ ^ 2 * ‖f‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans_eq (by ring)
    nlinarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end CircleTwoPi

section ConditionC2

variable {T : ℝ} [Fact (0 < T)]

/-- Open-set Condition C2 lower bound: for any measurable set `O` of positive Haar measure and
any `γ > 0`, some Fourier-modulated indicator `e^{iqx} 1_O` realizes
`(ρ(λ) - γ) ‖f‖² ≤ ‖Conv_λ f‖²`. -/
theorem exists_mod_indicator_norm_convOp_sq_ge (lam : ℤ → ℂ)
    (hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C) {O : Set (AddCircle T)} (hO : MeasurableSet O)
    (hOpos : 0 < haarAddCircle O) {γ : ℝ} (hγ : 0 < γ) :
    ∃ q : ℤ,
      (rho lam - γ) *
        ‖fourierLp (T := T) ∞ q •
          indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) (1 : ℂ)‖ ^ 2 ≤
        ‖convOp lam hlam
          (fourierLp (T := T) ∞ q •
            indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) (1 : ℂ))‖ ^ 2 := by
  let φ : Lp ℂ 2 (haarAddCircle (T := T)) :=
    indicatorConstLp 2 hO (measure_ne_top (haarAddCircle (T := T)) O) (1 : ℂ)
  have hφ_pos : 0 < ‖φ‖ ^ 2 := by
    rw [norm_sq_indicatorConstLp hO (1 : ℂ), norm_one, one_pow, one_mul, measureReal_def]
    exact ENNReal.toReal_pos hOpos.ne' (measure_ne_top _ O)
  by_cases hrho : rho lam ≤ γ
  · exact ⟨0, (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hrho) (sq_nonneg _)).trans
      (sq_nonneg _)⟩
  · push Not at hrho
    let C : ℝ := max hlam.choose 1
    have hC : ∀ k, ‖lam k‖ ≤ C := fun k ↦ (hlam.choose_spec k).trans (le_max_left _ _)
    have hrho_pos : 0 < rho lam := hγ.trans hrho
    let δ : ℝ := γ / (2 * rho lam)
    have hhas : HasSum (fun m : ℤ ↦ ‖fourierCoeff φ m‖ ^ 2) (‖φ‖ ^ 2) := by
      rw [norm_sq_eq_tsum_sq_fourierCoeff]; exact (summable_sq_fourierCoeff φ).hasSum
    have hlt_target : (1 - δ) * ‖φ‖ ^ 2 < ‖φ‖ ^ 2 := by
      have : 0 < δ := div_pos hγ (by positivity)
      nlinarith
    obtain ⟨s, hs⟩ := (hhas.eventually (Ioi_mem_nhds hlt_target)).exists
    let R : ℕ := s.sup Int.natAbs
    let N : ℕ := Nat.ceil ((2 * (R : ℝ) * C ^ 2) / (γ / 4)) + 2 * R + 1
    obtain ⟨I, hIN, hI_rho⟩ := frequently_lt_rhoInterval ⟨C, hC⟩ (by positivity : 0 < γ / 4) N
    have hI_hle : I.lo + R ≤ I.hi - R := by
      have := I.card_def; have := I.hle; omega
    let I_core : IntInterval := ⟨I.lo + R, I.hi - R, hI_hle⟩
    have hI_pos : (0 : ℝ) < I.card := Nat.cast_pos.mpr I.card_pos
    have hsub_core : I_core.toFinset ⊆ I.toFinset := fun k hk ↦ by
      rw [IntInterval.mem_toFinset_iff] at hk ⊢; dsimp [I_core] at hk; omega
    have hcard_sdiff : (I.toFinset \ I_core.toFinset).card ≤ 2 * R := by
      rw [Finset.card_sdiff_of_subset hsub_core, IntInterval.toFinset_card,
        IntInterval.toFinset_card, IntInterval.card_def, IntInterval.card_def]
      dsimp [I_core]; omega
    have hcore_diff : ∑ k ∈ I.toFinset, ‖lam k‖ ^ 2 - ∑ k ∈ I_core.toFinset, ‖lam k‖ ^ 2 ≤
        (2 * R : ℝ) * C ^ 2 := by
      rw [← Finset.sum_sdiff hsub_core, add_sub_cancel_right]
      refine (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hC k) 2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_sdiff) (sq_nonneg _)
    have hm_lb : ∀ m ∈ s, rho lam - γ / 2 ≤
        (I.card : ℝ)⁻¹ * ∑ q ∈ I.toFinset, ‖lam (q + m)‖ ^ 2 := fun m hm ↦ by
      have hmR : m.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hm
      have hcore_shift : I_core.toFinset ⊆ (I.shift m).toFinset := fun k hk ↦ by
        rw [IntInterval.mem_shift_toFinset, IntInterval.mem_toFinset_iff]
        rw [IntInterval.mem_toFinset_iff] at hk; dsimp [I_core] at hk; omega
      have hshift_eq : ∑ q ∈ I.toFinset, ‖lam (q + m)‖ ^ 2 =
          ∑ k ∈ (I.shift m).toFinset, ‖lam k‖ ^ 2 :=
        Finset.sum_bij (fun q _ ↦ q + m)
          (fun q hq ↦ by simpa [IntInterval.mem_shift_toFinset] using hq)
          (fun _ _ _ _ h ↦ by omega)
          (fun k hk ↦ ⟨k - m, by simpa [IntInterval.mem_shift_toFinset] using hk, by omega⟩)
          (fun _ _ ↦ rfl)
      have hsum_ge : ∑ k ∈ I_core.toFinset, ‖lam k‖ ^ 2 ≤ ∑ q ∈ I.toFinset, ‖lam (q + m)‖ ^ 2 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hcore_shift fun _ _ _ ↦ sq_nonneg _).trans_eq
          hshift_eq.symm
      have hN_bd : (2 * R : ℝ) * C ^ 2 / (I.card : ℝ) ≤ γ / 4 := by
        have h1 : (2 * R : ℝ) * C ^ 2 / (γ / 4) ≤ (I.card : ℝ) := by
          have hNI : (Nat.ceil ((2 * (R : ℝ) * C ^ 2) / (γ / 4)) : ℝ) ≤ I.card := by
            exact_mod_cast (Nat.le_add_right _ _ |>.trans (Nat.le_add_right _ _)).trans hIN
          exact (by ring : (2 * R : ℝ) * C ^ 2 / (γ / 4) =
            2 * (R : ℝ) * C ^ 2 / (γ / 4)).trans_le ((Nat.le_ceil _).trans hNI)
        rw [div_le_iff₀ hI_pos]
        exact (div_le_iff₀ (by positivity : 0 < γ / 4)).1 h1 |>.trans_eq (mul_comm _ _)
      have hrho_core : rho lam - γ / 2 ≤ (I.card : ℝ)⁻¹ * ∑ k ∈ I_core.toFinset, ‖lam k‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hcore_diff (inv_nonneg.2 hI_pos.le)
        rw [mul_sub, ← rhoInterval_def] at hmul
        linarith [show (I.card : ℝ)⁻¹ * ((2 * R : ℝ) * C ^ 2) =
          (2 * R : ℝ) * C ^ 2 / (I.card : ℝ) by ring]
      exact hrho_core.trans (mul_le_mul_of_nonneg_left hsum_ge (inv_nonneg.2 hI_pos.le))
    have hq_norm : ∀ q : ℤ,
        ∑ m ∈ s, ‖lam (q + m)‖ ^ 2 * ‖fourierCoeff φ m‖ ^ 2 ≤
          ‖convOp lam hlam (fourierLp (T := T) ∞ q • φ)‖ ^ 2 := fun q ↦ by
      rw [norm_sq_convOp_apply]
      have htsum_eq : ∑' k : ℤ, ‖lam k‖ ^ 2 * ‖fourierCoeff (fourierLp (T := T) ∞ q • φ) k‖ ^ 2 =
          ∑' m : ℤ, ‖lam (q + m)‖ ^ 2 * ‖fourierCoeff φ m‖ ^ 2 := by
        refine (Equiv.addLeft q).tsum_eq
          (fun k ↦ ‖lam k‖ ^ 2 * ‖fourierCoeff (fourierLp (T := T) ∞ q • φ) k‖ ^ 2)
          |>.symm.trans (tsum_congr fun m ↦ ?_)
        change ‖lam (q + m)‖ ^ 2 *
            ‖fourierCoeff (fourierLp (T := T) ∞ q • φ) (q + m)‖ ^ 2 = _
        rw [TauCeti.fourierCoeff_fourierLp_smul, add_sub_cancel_left]
      have hsumm : Summable fun m : ℤ ↦ ‖lam (q + m)‖ ^ 2 * ‖fourierCoeff φ m‖ ^ 2 := by
        simpa only [add_comm q] using summable_lam_shift_sq_fourierCoeff hC φ q
      rw [htsum_eq]
      exact hsumm.sum_le_tsum s fun _ _ ↦ by positivity
    have havg : (rho lam - γ) * ‖φ‖ ^ 2 ≤
        (I.card : ℝ)⁻¹ * ∑ q ∈ I.toFinset,
          ‖convOp lam hlam (fourierLp (T := T) ∞ q • φ)‖ ^ 2 := by
      have hstep : rho lam - γ ≤ (rho lam - γ / 2) * (1 - δ) := by
        have hcalc : (rho lam - γ / 2) * (1 - δ) = rho lam - γ + γ ^ 2 / (4 * rho lam) := by
          dsimp [δ]; field_simp; ring
        linarith [show 0 ≤ γ ^ 2 / (4 * rho lam) by positivity]
      calc (rho lam - γ) * ‖φ‖ ^ 2
          ≤ (rho lam - γ / 2) * ((1 - δ) * ‖φ‖ ^ 2) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hstep (sq_nonneg _)
        _ ≤ (rho lam - γ / 2) * ∑ m ∈ s, ‖fourierCoeff φ m‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hs.le (by linarith)
        _ ≤ ∑ m ∈ s, ((I.card : ℝ)⁻¹ * ∑ q ∈ I.toFinset, ‖lam (q + m)‖ ^ 2) *
              ‖fourierCoeff φ m‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun m hm ↦
              mul_le_mul_of_nonneg_right (hm_lb m hm) (sq_nonneg _)
        _ = (I.card : ℝ)⁻¹ * ∑ q ∈ I.toFinset,
              ∑ m ∈ s, ‖lam (q + m)‖ ^ 2 * ‖fourierCoeff φ m‖ ^ 2 := by
            simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]; rw [Finset.sum_comm]
        _ ≤ (I.card : ℝ)⁻¹ * ∑ q ∈ I.toFinset,
              ‖convOp lam hlam (fourierLp (T := T) ∞ q • φ)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ ↦ hq_norm q)
              (inv_nonneg.2 hI_pos.le)
    by_contra hnone
    push Not at hnone
    have hne : I.toFinset.Nonempty := by
      rw [← Finset.card_pos, IntInterval.toFinset_card]; exact I.card_pos
    have hlt_sum : ∑ q ∈ I.toFinset, ‖convOp lam hlam (fourierLp (T := T) ∞ q • φ)‖ ^ 2 <
        ∑ q ∈ I.toFinset, (rho lam - γ) * ‖fourierLp (T := T) ∞ q • φ‖ ^ 2 :=
      Finset.sum_lt_sum_of_nonempty hne fun q _ ↦ hnone q
    have hrhs_eq : ∑ q ∈ I.toFinset, (rho lam - γ) * ‖fourierLp (T := T) ∞ q • φ‖ ^ 2 =
        (I.card : ℝ) * ((rho lam - γ) * ‖φ‖ ^ 2) := by
      simp_rw [norm_fourierLp_smul]
      rw [Finset.sum_const, IntInterval.toFinset_card, nsmul_eq_mul]
    rw [hrhs_eq] at hlt_sum
    have hlt_avg := mul_lt_mul_of_pos_left hlt_sum (inv_pos.2 hI_pos)
    rw [← mul_assoc, inv_mul_cancel₀ hI_pos.ne', one_mul] at hlt_avg
    linarith

end ConditionC2

end Papers.arxiv_2112_15073
