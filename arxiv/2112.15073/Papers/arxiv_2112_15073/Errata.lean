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
public import Papers.arxiv_2112_15073.Convolution
public import Papers.arxiv_2112_15073.ConvolutionLocal
public import Papers.arxiv_2112_15073.Defs
public import Papers.arxiv_2112_15073.DiagonalType
public import Papers.arxiv_2112_15073.DiagonalTypeFormula
public import Papers.arxiv_2112_15073.MetricIntegral
public import Papers.arxiv_2112_15073.MetricTheta
public import Papers.arxiv_2112_15073.Technical

import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.MeasureTheory.Group.AddCircle
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Counterexamples and Joint Non-Vacuity Witnesses

This module formalizes explicit genuine-carrier counterexamples on `L²(AddCircle (2π))` for the
two discrepancies in Dmitry Treschev's paper "$\mu$-norm of an operator", together with joint
non-vacuity witnesses for the integral formula propositions:

* `Papers.«arxiv-2112.15073».cor_conv_unsquared_counterexample`: counterexample to `cor:conv`
  without squaring the operator norm (`λ_k ≡ 2`, where `ρ(λ) = 4` while
  `‖Conv_λ π_{B_ε(0)}‖ = 2` for every `0 < ε < π`).
* `Papers.«arxiv-2112.15073».cor_conv_little_o_counterexample`: counterexample to the `o(μ(Y))`
  rate in `cor:conv` even after squaring (`λ_k = δ_{k, 0}`, where `ρ(λ) = 0` while
  `‖Conv_λ π_{B_ε(0)}‖² = μ(B_ε(0)) > 0` for every `0 < ε < π`).
* `Papers.«arxiv-2112.15073».cor_cstar_counterexample`: counterexample to `cor:C*` showing that
  `(𝒟𝒯, ‖·‖_{𝒟𝒯})` is not a `C*`-algebra (`‖W‖_{𝒟𝒯} = 3` and `‖W* W‖_{𝒟𝒯} = 5 ≠ 9` for
  multiplication `W` by `1 + e^{ix} - e^{-ix}`).
* `Papers.«arxiv-2112.15073».nonvacuity_prop_dim_eq_int_and_diagonal`: joint non-vacuity witness
  satisfying `IsDiagonalType W`, `ConditionC1`, `ConditionC2`, and `‖W‖_μ² = 3 > 0`.

All statements and proofs hold under standard Lean axioms.

## Source correspondence

* Section 5, Conditions **C1**–**C2** and Proposition `prop:dim=int`.
* Section 6.2, Corollary `cor:conv` (`main.tex:1438`, equation `(\ref{|conv|=o})`).
* Section 7.1, Corollary `cor:C*` (`main.tex:1770`).
* Section 7.2, Proposition `prop:diagonal` (`\label{dimdiag}`).

## Formalization notes

* **Note 1 (`cor:conv`, `main.tex:1438`, equation `(\ref{|conv|=o})`)**: the paper writes
  `|‖Conv_λ π_Y‖ - ρ(λ)| = o(μ(Y))` for small intervals `Y`. Without squaring `‖Conv_λ π_Y‖`,
  the difference need not even converge to `0` (`cor_conv_unsquared_counterexample`); after
  squaring, `‖Conv_λ π_Y‖² → ρ(λ)` holds (proved in `ConvolutionLocal.lean`), but the `o(μ(Y))`
  rate still fails (`cor_conv_little_o_counterexample`).
* **Note 2 (`cor:C*`, `main.tex:1770`)**: the paper asserts that `(𝒟𝒯, ‖·‖_{𝒟𝒯})` is a
  `C*`-algebra. In fact `(𝒟𝒯, ‖·‖_{𝒟𝒯})` is a unital Banach `*`-algebra (`DiagonalType.lean`),
  while the `C*`-identity `‖W* W‖_{𝒟𝒯} = ‖W‖_{𝒟𝒯}²` fails (`cor_cstar_counterexample`).
-/

public section

noncomputable section

namespace Papers.arxiv_2112_15073

open MeasureTheory Set Filter ContinuousLinearMap AddCircle
open scoped ENNReal ComplexInnerProductSpace Topology

local instance instFactTwoPiPosErrata : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

section Erratum1Convolution

private lemma rho_const_two : rho (fun _ : ℤ ↦ (2 : ℂ)) = 4 := by
  have hconst : rhoInterval (fun _ : ℤ ↦ (2 : ℂ)) = fun _ ↦ (4 : ℝ) := by
    ext I
    rw [rhoInterval_def]
    have hsum : ∑ _k ∈ I.toFinset, ‖(2 : ℂ)‖ ^ 2 = (I.card : ℝ) * 4 := by
      simp only [Complex.norm_ofNat, Finset.sum_const, IntInterval.toFinset_card, nsmul_eq_mul]
      norm_num
    have hpos : (0 : ℝ) < I.card := Nat.cast_pos.mpr I.card_pos
    rw [hsum]
    field_simp
  rw [rho_def, hconst, limsup_const]

private lemma convOp_const_two (hlam : ∃ C : ℝ, ∀ _ : ℤ, ‖(2 : ℂ)‖ ≤ C) :
    convOp (T := 2 * Real.pi) (fun _ : ℤ ↦ (2 : ℂ)) hlam = (2 : ℂ) • (1 : L2T →L[ℂ] L2T) := by
  ext1 f
  apply (fourierBasis (T := 2 * Real.pi)).repr.injective
  ext k
  simp [repr_convOp]

/-- **Erratum 1(a) (`cor:conv`, `main.tex:1438`, equation `(\ref{|conv|=o})`)**:
without squaring the operator norm, `|‖Conv_λ π_Y‖ - ρ(λ)|` need not even tend to `0` as the
ball radius `ε → 0⁺`. For `λ_k ≡ 2` on `AddCircle (2π)`, `ρ(λ) = 4` while
`‖Conv_λ π_{B_ε(0)}‖ = 2` for every `0 < ε < π`, so `|‖Conv_λ π_{B_ε(0)}‖ - ρ(λ)| = 2`. -/
theorem cor_conv_unsquared_counterexample :
    let lam : ℤ → ℂ := fun _ ↦ (2 : ℂ)
    let hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C := ⟨2, fun _ ↦ by norm_num⟩
    rho lam = 4 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < Real.pi →
        ‖(convOp (T := 2 * Real.pi) lam hlam).comp
            (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi))
              (Metric.isOpen_ball (x := (0 : AddCircle (2 * Real.pi))) (ε := ε)).measurableSet)‖ =
          2 ∧
        |‖(convOp (T := 2 * Real.pi) lam hlam).comp
            (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi))
              (Metric.isOpen_ball (x := (0 : AddCircle (2 * Real.pi))) (ε := ε)).measurableSet)‖ -
          rho lam| = 2 := by
  dsimp only
  refine ⟨rho_const_two, fun {ε} hε _ ↦ ?_⟩
  let B : Set (AddCircle (2 * Real.pi)) := Metric.ball 0 ε
  let hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < AddCircle.haarAddCircle (T := 2 * Real.pi) B :=
    Metric.isOpen_ball.measure_pos AddCircle.haarAddCircle ⟨0, Metric.mem_ball_self hε⟩
  have hproj_norm : ‖projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB‖ = 1 :=
    norm_projSet_of_pos AddCircle.haarAddCircle hB hB_pos
  have hop_eq :
      (convOp (T := 2 * Real.pi) (fun _ : ℤ ↦ (2 : ℂ)) ⟨2, fun _ ↦ by norm_num⟩).comp
          (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB) =
        (2 : ℂ) • projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB := by
    rw [convOp_const_two]
    ext1 f
    simp
  have hnorm :
      ‖(convOp (T := 2 * Real.pi) (fun _ : ℤ ↦ (2 : ℂ)) ⟨2, fun _ ↦ by norm_num⟩).comp
          (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB)‖ = 2 := by
    rw [hop_eq, norm_smul, Complex.norm_ofNat, hproj_norm, mul_one]
  refine ⟨hnorm, ?_⟩
  rw [hnorm, rho_const_two]
  norm_num

private lemma rho_single_zero : rho (fun k : ℤ ↦ if k = 0 then (1 : ℂ) else 0) = 0 := by
  have h0 : Tendsto (fun _ : IntInterval ↦ (0 : ℝ)) IntInterval.atCardTop (𝓝 0) :=
    tendsto_const_nhds
  have hinv : Tendsto (fun I : IntInterval ↦ (I.card : ℝ)⁻¹) IntInterval.atCardTop (𝓝 0) := by
    rw [IntInterval.atCardTop_def]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).comp tendsto_comap
  have hlim :
      Tendsto (rhoInterval (fun k : ℤ ↦ if k = 0 then (1 : ℂ) else 0))
        IntInterval.atCardTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h0 hinv (rhoInterval_nonneg _)
      fun I ↦ ?_
    rw [rhoInterval_def]
    have hsum : ∑ k ∈ I.toFinset, ‖if k = 0 then (1 : ℂ) else 0‖ ^ 2 ≤ 1 := by
      have hterm :
          ∀ k ∈ I.toFinset, ‖if k = 0 then (1 : ℂ) else 0‖ ^ 2 = if k = 0 then (1 : ℝ) else 0 :=
        fun k _ ↦ by split_ifs <;> norm_num
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      split_ifs <;> norm_num
    exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq (mul_one _)
  rw [rho_def]
  exact hlim.limsup_eq

private lemma fourierCoeff_zero_eq_inner_indicator {B : Set (AddCircle (2 * Real.pi))}
    (hB : MeasurableSet B) (f : L2T) :
    fourierCoeff (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB f) 0 =
      ⟪indicatorConstLp 2 hB
          (measure_ne_top (AddCircle.haarAddCircle (T := 2 * Real.pi)) B) (1 : ℂ),
        projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB f⟫ := by
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  rw [fourierCoeff, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [projSet_apply_ae μ hB f,
    indicatorConstLp_coeFn (μ := μ) (p := 2) (hs := hB) (hμs := measure_ne_top μ B)
      (c := (1 : ℂ))] with x hproj hχ
  rw [RCLike.inner_apply', hχ, hproj]
  by_cases hx : x ∈ B <;> simp [hx]

private lemma norm_sq_singleZeroConvOp_projSet {B : Set (AddCircle (2 * Real.pi))}
    (hB : MeasurableSet B)
    (hlam : ∃ C : ℝ, ∀ k : ℤ, ‖if k = 0 then (1 : ℂ) else 0‖ ≤ C) :
    ‖(convOp (T := 2 * Real.pi) (fun k : ℤ ↦ if k = 0 then (1 : ℂ) else 0) hlam).comp
        (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB)‖ ^ 2 =
      (AddCircle.haarAddCircle (T := 2 * Real.pi)).real B := by
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  let P := projSet μ hB
  let C₀ := convOp (T := 2 * Real.pi) (fun k : ℤ ↦ if k = 0 then (1 : ℂ) else 0) hlam
  let χ : L2T := indicatorConstLp 2 hB (measure_ne_top μ B) (1 : ℂ)
  have hχ_norm_sq : ‖χ‖ ^ 2 = μ.real B := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top, mul_pow]
    simp only [norm_one, one_pow, one_mul, ENNReal.toReal_ofNat, one_div]
    rw [← Real.rpow_natCast, ← Real.rpow_mul measureReal_nonneg,
      show ((2 : ℝ)⁻¹ * (2 : ℕ)) = 1 by norm_num, Real.rpow_one]
  have happly_sq : ∀ f : L2T, ‖(C₀.comp P) f‖ ^ 2 = ‖fourierCoeff (P f) 0‖ ^ 2 := by
    intro f
    rw [comp_apply, norm_sq_eq_tsum_sq_fourierCoeff]
    have hcoeff : ∀ k : ℤ, ‖fourierCoeff (C₀ (P f)) k‖ ^ 2 =
        if k = 0 then ‖fourierCoeff (P f) 0‖ ^ 2 else 0 := by
      intro k
      rw [fourierCoeff_convOp]
      split_ifs with hk
      · subst hk; simp
      · simp
    simp_rw [hcoeff]
    exact tsum_ite_eq 0 _
  have hub_op : ‖C₀.comp P‖ ≤ Real.sqrt (μ.real B) := by
    refine opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
    have hsq : ‖(C₀.comp P) f‖ ^ 2 ≤ (Real.sqrt (μ.real B) * ‖f‖) ^ 2 := by
      rw [happly_sq f, fourierCoeff_zero_eq_inner_indicator hB f]
      have hcs : ‖⟪χ, P f⟫‖ ≤ ‖χ‖ * ‖f‖ :=
        (norm_inner_le_norm χ (P f)).trans
          (mul_le_mul_of_nonneg_left (norm_projSet_apply_le μ hB f) (norm_nonneg χ))
      calc
        ‖⟪χ, P f⟫‖ ^ 2 ≤ (‖χ‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
        _ = ‖χ‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
        _ = μ.real B * ‖f‖ ^ 2 := by rw [hχ_norm_sq]
        _ = Real.sqrt (μ.real B) ^ 2 * ‖f‖ ^ 2 := by rw [Real.sq_sqrt measureReal_nonneg]
        _ = (Real.sqrt (μ.real B) * ‖f‖) ^ 2 := (mul_pow _ _ 2).symm
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 hsq
  have hlb_op : Real.sqrt (μ.real B) ≤ ‖C₀.comp P‖ := by
    by_cases hμB : μ B = 0
    · have hreal0 : μ.real B = 0 := by simp [measureReal_def, hμB]
      rw [hreal0, Real.sqrt_zero]
      exact norm_nonneg _
    · have hreal_pos : 0 < μ.real B := ENNReal.toReal_pos hμB (measure_ne_top μ B)
      have hχ_ne : ‖χ‖ ≠ 0 := by
        have h1 : 0 < ‖χ‖ ^ 2 := by rw [hχ_norm_sq]; exact hreal_pos
        exact sq_pos_iff.mp h1
      have hχ_pos : 0 < ‖χ‖ := lt_of_le_of_ne (norm_nonneg χ) hχ_ne.symm
      have hPχ : P χ = χ := projSet_apply_indicatorConstLp μ hB hB Subset.rfl (1 : ℂ)
      have hinner_χ : fourierCoeff (P χ) 0 = (μ.real B : ℂ) := by
        rw [fourierCoeff_zero_eq_inner_indicator hB χ, hPχ, inner_self_eq_norm_sq_to_K]
        have h1 := congrArg Complex.ofReal hχ_norm_sq
        dsimp [χ] at h1
        push_cast at h1
        exact h1
      have hval_sq : ‖(C₀.comp P) χ‖ ^ 2 = (Real.sqrt (μ.real B) * ‖χ‖) ^ 2 := by
        rw [happly_sq χ, hinner_χ, Complex.norm_real, Real.norm_of_nonneg measureReal_nonneg,
          mul_pow, Real.sq_sqrt measureReal_nonneg, hχ_norm_sq]
        ring
      have hval : ‖(C₀.comp P) χ‖ = Real.sqrt (μ.real B) * ‖χ‖ :=
        (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hval_sq
      have hle := (C₀.comp P).le_opNorm χ
      rw [hval] at hle
      exact (mul_le_mul_iff_left₀ hχ_pos).1 hle
  have hop_eq : ‖C₀.comp P‖ = Real.sqrt (μ.real B) := le_antisymm hub_op hlb_op
  rw [hop_eq, Real.sq_sqrt measureReal_nonneg]

/-- **Erratum 1(b) (`cor:conv`, `main.tex:1438`, equation `(\ref{|conv|=o})`)**:
even after squaring the operator norm, `|‖Conv_λ π_Y‖² - ρ(λ)| = o(μ(Y))` fails. For the
rank-1 Fourier projection `λ_k = δ_{k, 0}` onto constants, `ρ(λ) = 0` while on every open ball
`B = B_ε(0)` (`0 < ε < π`) we have `0 < μ(B)` and `‖Conv_λ π_B‖² = μ(B)`, so the ratio
`|‖Conv_λ π_B‖² - ρ(λ)| / μ(B)` is identically `1`. -/
theorem cor_conv_little_o_counterexample :
    let lam : ℤ → ℂ := fun k ↦ if k = 0 then (1 : ℂ) else 0
    let hlam : ∃ C : ℝ, ∀ k, ‖lam k‖ ≤ C :=
      ⟨1, fun k ↦ by dsimp [lam]; split_ifs <;> norm_num⟩
    rho lam = 0 ∧
      ∀ {ε : ℝ}, 0 < ε → ε < Real.pi →
        let B : Set (AddCircle (2 * Real.pi)) := Metric.ball 0 ε
        let hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
        0 < (AddCircle.haarAddCircle (T := 2 * Real.pi)).real B ∧
          ‖(convOp (T := 2 * Real.pi) lam hlam).comp
              (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB)‖ ^ 2 =
            (AddCircle.haarAddCircle (T := 2 * Real.pi)).real B ∧
          |‖(convOp (T := 2 * Real.pi) lam hlam).comp
              (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB)‖ ^ 2 -
            rho lam| / (AddCircle.haarAddCircle (T := 2 * Real.pi)).real B = 1 := by
  dsimp only
  refine ⟨rho_single_zero, fun {ε} hε _ ↦ ?_⟩
  let B : Set (AddCircle (2 * Real.pi)) := Metric.ball 0 ε
  let hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hB_pos : 0 < AddCircle.haarAddCircle (T := 2 * Real.pi) B :=
    Metric.isOpen_ball.measure_pos AddCircle.haarAddCircle ⟨0, Metric.mem_ball_self hε⟩
  have hB_real_pos : 0 < (AddCircle.haarAddCircle (T := 2 * Real.pi)).real B :=
    ENNReal.toReal_pos hB_pos.ne' (measure_ne_top _ B)
  have hsq :
      ‖(convOp (T := 2 * Real.pi) (fun k : ℤ ↦ if k = 0 then (1 : ℂ) else 0)
            ⟨1, fun k ↦ by split_ifs <;> norm_num⟩).comp
          (projSet (AddCircle.haarAddCircle (T := 2 * Real.pi)) hB)‖ ^ 2 =
        (AddCircle.haarAddCircle (T := 2 * Real.pi)).real B :=
    norm_sq_singleZeroConvOp_projSet hB ⟨1, fun k ↦ by split_ifs <;> norm_num⟩
  refine ⟨hB_real_pos, hsq, ?_⟩
  rw [hsq, rho_single_zero, sub_zero, abs_of_pos hB_real_pos, div_self hB_real_pos.ne']

end Erratum1Convolution

section Erratum2CStarAndNonVacuity

private def cstarCounterSym : C(AddCircle (2 * Real.pi), ℂ) :=
  1 + fourier (T := 2 * Real.pi) 1 - fourier (T := 2 * Real.pi) (-1)

private def cstarProdSym : C(AddCircle (2 * Real.pi), ℂ) :=
  (3 : ℂ) • (1 : C(AddCircle (2 * Real.pi), ℂ)) -
    fourier (T := 2 * Real.pi) 2 - fourier (T := 2 * Real.pi) (-2)

private lemma star_fourier_continuousMap (n : ℤ) :
    star (fourier (T := 2 * Real.pi) n) = fourier (T := 2 * Real.pi) (-n) := by
  ext x
  simp only [ContinuousMap.star_apply, RCLike.star_def]
  have hne : fourier (T := 2 * Real.pi) n x ≠ 0 := by
    rw [fourier_apply]
    exact Circle.coe_ne_zero _
  refine mul_left_cancel₀ hne ?_
  have h1 :
      fourier (T := 2 * Real.pi) n x * starRingEnd ℂ (fourier (T := 2 * Real.pi) n x) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, fourier_apply, Circle.norm_coe]
    norm_num
  have h2 : fourier (T := 2 * Real.pi) n x * fourier (T := 2 * Real.pi) (-n) x = 1 := by
    rw [← fourier_add, add_neg_cancel, fourier_zero]
  rw [h1, h2]

private lemma star_cstarCounterSym_mul_self :
    star cstarCounterSym * cstarCounterSym = cstarProdSym := by
  have hstar :
      star cstarCounterSym =
        1 + fourier (T := 2 * Real.pi) (-1) - fourier (T := 2 * Real.pi) 1 := by
    simp only [cstarCounterSym, star_sub, star_add, star_one, star_fourier_continuousMap, neg_neg]
  rw [hstar]
  dsimp [cstarCounterSym, cstarProdSym]
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.sub_apply, ContinuousMap.add_apply,
    ContinuousMap.one_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have h1 : fourier (T := 2 * Real.pi) 1 x * fourier (T := 2 * Real.pi) (-1) x = 1 := by
    rw [← fourier_add]; simp
  have h2 : fourier (T := 2 * Real.pi) (-1) x * fourier (T := 2 * Real.pi) 1 x = 1 := by
    rw [← fourier_add]; simp
  have hm2 :
      fourier (T := 2 * Real.pi) (-1) x * fourier (T := 2 * Real.pi) (-1) x =
        fourier (T := 2 * Real.pi) (-2) x := by
    rw [← fourier_add]; norm_num
  have hp2 :
      fourier (T := 2 * Real.pi) 1 x * fourier (T := 2 * Real.pi) 1 x =
        fourier (T := 2 * Real.pi) 2 x := by
    rw [← fourier_add]; norm_num
  calc
    (1 + fourier (T := 2 * Real.pi) (-1) x - fourier (T := 2 * Real.pi) 1 x) *
        (1 + fourier (T := 2 * Real.pi) 1 x - fourier (T := 2 * Real.pi) (-1) x)
        = 1 + fourier (T := 2 * Real.pi) 1 x * fourier (T := 2 * Real.pi) (-1) x +
            fourier (T := 2 * Real.pi) (-1) x * fourier (T := 2 * Real.pi) 1 x -
            fourier (T := 2 * Real.pi) 1 x * fourier (T := 2 * Real.pi) 1 x -
            fourier (T := 2 * Real.pi) (-1) x * fourier (T := 2 * Real.pi) (-1) x := by ring
    _ = 3 * 1 - fourier (T := 2 * Real.pi) 2 x - fourier (T := 2 * Real.pi) (-2) x := by
          rw [h1, h2, hp2, hm2]; ring

private lemma fourierCoeff_cstarCounterSym (s : ℤ) :
    fourierCoeff (⇑cstarCounterSym) s =
      (if s = 0 then (1 : ℂ) else 0) +
        (if s = 1 then (1 : ℂ) else 0) -
        (if s = -1 then (1 : ℂ) else 0) := by
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  have hint : ∀ k : ℤ, Integrable (fun x : AddCircle (2 * Real.pi) ↦
      fourier (-s) x • fourier k x) μ := fun k ↦
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.fourier_smul (-s)
  rw [fourierCoeff]
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ fourier (-s) x • cstarCounterSym x) =
      fun x ↦ (fourier (-s) x • fourier (T := 2 * Real.pi) 0 x +
        fourier (-s) x • fourier (T := 2 * Real.pi) 1 x) -
        fourier (-s) x • fourier (T := 2 * Real.pi) (-1) x := by
    ext x
    simp only [cstarCounterSym, ContinuousMap.sub_apply, ContinuousMap.add_apply,
      ContinuousMap.one_apply, fourier_zero, smul_eq_mul]
    ring
  rw [hfun,
    integral_sub ((hint 0).add (hint 1)) (hint (-1))
      (f := fun x ↦ fourier (-s) x • fourier (T := 2 * Real.pi) 0 x +
        fourier (-s) x • fourier (T := 2 * Real.pi) 1 x)
      (g := fun x ↦ fourier (-s) x • fourier (T := 2 * Real.pi) (-1) x),
    integral_add (hint 0) (hint 1)
      (f := fun x ↦ fourier (-s) x • fourier (T := 2 * Real.pi) 0 x)
      (g := fun x ↦ fourier (-s) x • fourier (T := 2 * Real.pi) 1 x)]
  change fourierCoeff (⇑(fourier (T := 2 * Real.pi) 0)) s +
      fourierCoeff (⇑(fourier (T := 2 * Real.pi) 1)) s -
      fourierCoeff (⇑(fourier (T := 2 * Real.pi) (-1))) s = _
  rw [fourierCoeff_fourier, fourierCoeff_fourier, fourierCoeff_fourier]
  simp only [Pi.single_apply]

private lemma fourierCoeff_cstarProdSym (s : ℤ) :
    fourierCoeff (⇑cstarProdSym) s =
      (if s = 0 then (3 : ℂ) else 0) -
        (if s = 2 then (1 : ℂ) else 0) -
        (if s = -2 then (1 : ℂ) else 0) := by
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  have hint : ∀ k : ℤ, Integrable (fun x : AddCircle (2 * Real.pi) ↦
      fourier (-s) x • fourier k x) μ := fun k ↦
    (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      |>.fourier_smul (-s)
  rw [fourierCoeff]
  have hfun : (fun x : AddCircle (2 * Real.pi) ↦ fourier (-s) x • cstarProdSym x) =
      fun x ↦ ((3 : ℂ) * (fourier (-s) x • fourier (T := 2 * Real.pi) 0 x) -
        fourier (-s) x • fourier (T := 2 * Real.pi) 2 x) -
        fourier (-s) x • fourier (T := 2 * Real.pi) (-2) x := by
    ext x
    simp only [cstarProdSym, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, fourier_zero, smul_eq_mul]
    ring
  rw [hfun,
    integral_sub (((hint 0).const_mul (3 : ℂ)).sub (hint 2)) (hint (-2))
      (f := fun x ↦ (3 : ℂ) * (fourier (-s) x • fourier (T := 2 * Real.pi) 0 x) -
        fourier (-s) x • fourier (T := 2 * Real.pi) 2 x)
      (g := fun x ↦ fourier (-s) x • fourier (T := 2 * Real.pi) (-2) x),
    integral_sub ((hint 0).const_mul (3 : ℂ)) (hint 2)
      (f := fun x ↦ (3 : ℂ) * (fourier (-s) x • fourier (T := 2 * Real.pi) 0 x))
      (g := fun x ↦ fourier (-s) x • fourier (T := 2 * Real.pi) 2 x),
    integral_const_mul]
  change (3 : ℂ) * fourierCoeff (⇑(fourier (T := 2 * Real.pi) 0)) s -
      fourierCoeff (⇑(fourier (T := 2 * Real.pi) 2)) s -
      fourierCoeff (⇑(fourier (T := 2 * Real.pi) (-2))) s = _
  rw [fourierCoeff_fourier, fourierCoeff_fourier, fourierCoeff_fourier]
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero]

private lemma isDiagonalType_cstarCounter :
    IsDiagonalType
      (Lp.multiplicationOperator (E := ℂ)
        (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
          cstarCounterSym)) := by
  refine isDiagonalType_multiplicationOperator_continuousMap ?_
  refine summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun s hs ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
  rw [fourierCoeff_cstarCounterSym]
  simp [hs.1, hs.2.1, hs.2.2]

private def cstarCounterOp : DiagonalTypeOp :=
  ⟨Lp.multiplicationOperator (E := ℂ)
      (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
        cstarCounterSym),
    isDiagonalType_cstarCounter⟩

private lemma dtNorm_cstarCounterOp : dtNorm cstarCounterOp.toOp = 3 := by
  dsimp [cstarCounterOp]
  rw [dtNorm_multiplicationOperator_continuousMap]
  rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))]
  · simp only [Finset.mem_insert, Finset.mem_singleton, show (-1 : ℤ) ≠ 0 by decide,
      show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, fourierCoeff_cstarCounterSym]
    norm_num
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rw [fourierCoeff_cstarCounterSym]
    simp [hs.1, hs.2.1, hs.2.2]

private lemma adjoint_multiplicationOperator_continuousMap
    (g : C(AddCircle (2 * Real.pi), ℂ)) :
    ContinuousLinearMap.adjoint
        (Lp.multiplicationOperator (E := ℂ)
          (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ g)) =
      Lp.multiplicationOperator (E := ℂ)
        (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
          (star g)) := by
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  refine ((eq_adjoint_iff _ _).2 fun f₁ f₂ ↦ ?_).symm
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [Lp.multiplicationOperator_ae
      (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ g) f₂,
    Lp.multiplicationOperator_ae
      (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ (star g)) f₁,
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) g,
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) (star g)] with x hm2 hm1 hg hsg
  rw [hm1, hm2, hg, hsg, RCLike.inner_apply', RCLike.inner_apply', ContinuousMap.star_apply,
    smul_eq_mul, smul_eq_mul, starRingEnd_apply, star_mul', star_star, ← RCLike.star_def]
  ring

private lemma comp_multiplicationOperator_continuousMap
    (g₁ g₂ : C(AddCircle (2 * Real.pi), ℂ)) :
    (Lp.multiplicationOperator (E := ℂ)
        (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ g₁)).comp
      (Lp.multiplicationOperator (E := ℂ)
        (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ g₂)) =
      Lp.multiplicationOperator (E := ℂ)
        (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
          (g₁ * g₂)) := by
  let μ := AddCircle.haarAddCircle (T := 2 * Real.pi)
  ext1 f
  apply Lp.ext
  filter_upwards [Lp.multiplicationOperator_ae (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ (g₁ * g₂)) f,
    Lp.multiplicationOperator_ae (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ g₁)
      (Lp.multiplicationOperator (E := ℂ) (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ g₂) f),
    Lp.multiplicationOperator_ae (ContinuousMap.toLp (E := ℂ) ∞ μ ℂ g₂) f,
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) (g₁ * g₂),
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) g₁,
    ContinuousMap.coeFn_toLp (p := ∞) (μ := μ) (𝕜 := ℂ) g₂] with x h12 h1 h2 hg12 hg1 hg2
  rw [comp_apply, h1, h2, h12, hg1, hg2, hg12, ContinuousMap.mul_apply, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, mul_assoc]

private lemma star_mul_cstarCounterOp_toOp :
    (star cstarCounterOp * cstarCounterOp).toOp =
      Lp.multiplicationOperator (E := ℂ)
        (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
          cstarProdSym) := by
  rw [DiagonalTypeOp.toOp_mul, DiagonalTypeOp.toOp_star]
  dsimp [cstarCounterOp]
  rw [adjoint_multiplicationOperator_continuousMap, ContinuousLinearMap.mul_def,
    comp_multiplicationOperator_continuousMap, star_cstarCounterSym_mul_self]

private lemma dtNorm_star_mul_cstarCounterOp :
    dtNorm (star cstarCounterOp * cstarCounterOp).toOp = 5 := by
  rw [star_mul_cstarCounterOp_toOp, dtNorm_multiplicationOperator_continuousMap]
  rw [tsum_eq_sum (s := ({-2, 0, 2} : Finset ℤ))]
  · simp only [Finset.mem_insert, Finset.mem_singleton, show (-2 : ℤ) ≠ 0 by decide,
      show (-2 : ℤ) ≠ 2 by decide, show (0 : ℤ) ≠ 2 by decide, or_self, not_false_eq_true,
      Finset.sum_insert, Finset.sum_singleton, fourierCoeff_cstarProdSym]
    norm_num
  · intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
    rw [fourierCoeff_cstarProdSym]
    simp [hs.1, hs.2.1, hs.2.2]

/-- **Erratum 2 (`cor:C*`, `main.tex:1770`)**:
`(𝒟𝒯, ‖·‖_{𝒟𝒯})` is not a `C*`-algebra because the `C*`-identity `‖W* W‖_{𝒟𝒯} = ‖W‖_{𝒟𝒯}²`
fails. For multiplication `W` by `g(x) = 1 + e^{ix} - e^{-ix}`, we have `‖W‖_{𝒟𝒯} = 3`
(`‖W‖_{𝒟𝒯}² = 9`), whereas `W* W` is multiplication by `|g(x)|² = 3 - e^{2ix} - e^{-2ix}`, so
`‖W* W‖_{𝒟𝒯} = 5 ≠ 9`. -/
theorem cor_cstar_counterexample :
    ∃ W : DiagonalTypeOp,
      W.toOp =
        Lp.multiplicationOperator (E := ℂ)
          (ContinuousMap.toLp (E := ℂ) ∞ (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
            (1 + fourier (T := 2 * Real.pi) 1 - fourier (T := 2 * Real.pi) (-1))) ∧
      dtNorm W.toOp = 3 ∧
      dtNorm (star W * W).toOp = 5 ∧
      dtNorm (star W * W).toOp ≠ dtNorm W.toOp ^ 2 ∧
      ‖star W * W‖ ≠ ‖W‖ ^ 2 := by
  refine ⟨cstarCounterOp, rfl, dtNorm_cstarCounterOp, dtNorm_star_mul_cstarCounterOp, ?_, ?_⟩
  · rw [dtNorm_cstarCounterOp, dtNorm_star_mul_cstarCounterOp]
    norm_num
  · simp only [DiagonalTypeOp.norm_eq_dtNorm]
    rw [dtNorm_cstarCounterOp, dtNorm_star_mul_cstarCounterOp]
    norm_num

/-- **Joint Non-Vacuity Witness (`prop:dim=int` and `prop:diagonal`)**:
the multiplication operator `W` by `g(x) = 1 + e^{ix} - e^{-ix}` on `L²(AddCircle (2π))`
simultaneously belongs to `𝒟𝒯` (`IsDiagonalType W`), satisfies regularity conditions **C1** and
**C2**, and has strictly positive squared `μ`-norm `‖W‖_μ² = 3 > 0`. -/
theorem nonvacuity_prop_dim_eq_int_and_diagonal :
    ∃ W : L2T →L[ℂ] L2T,
      IsDiagonalType W ∧
      ConditionC1 (AddCircle.haarAddCircle (T := 2 * Real.pi)) W ∧
      ConditionC2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) W ∧
      muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi)) W = 3 ∧
      0 < muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi)) W := by
  let W := cstarCounterOp.toOp
  have hW : IsDiagonalType W := cstarCounterOp.isDiagonalType
  have hper : IsPeriodicMatrix W 1 := (isPeriodicMatrix_iff W 1).2 fun j k ↦ by
    change matElem cstarCounterOp.toOp (k + 1) (j + 1) = matElem cstarCounterOp.toOp k j
    dsimp [cstarCounterOp]
    rw [matElem_multiplicationOperator, matElem_multiplicationOperator]
    congr 1
    ring
  have hsym0 : ∀ a : AddCircle (2 * Real.pi), symbolCoeff W 0 a = cstarCounterSym a := by
    intro a
    rw [symbolCoeff_eq_tsum_diag]
    have hsum_g : Summable (fun s : ℤ ↦ ‖fourierCoeff (⇑cstarCounterSym) s‖) :=
      summable_of_ne_finset_zero (s := ({-1, 0, 1} : Finset ℤ)) fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
        rw [fourierCoeff_cstarCounterSym]
        simp [hs.1, hs.2.1, hs.2.2]
    have hpt := (has_pointwise_sum_fourier_series_of_summable hsum_g.of_norm a).tsum_eq
    rw [← hpt]
    refine tsum_congr fun k ↦ ?_
    change matElem cstarCounterOp.toOp 0 (0 - k) * fourier k a =
      fourierCoeff (⇑cstarCounterSym) k • fourier k a
    dsimp [cstarCounterOp]
    rw [matElem_multiplicationOperator, fourierCoeff_toLp_infty]
    congr 2
    ring
  have hmu_sq : muNormSq (AddCircle.haarAddCircle (T := 2 * Real.pi)) W = 3 := by
    rw [muNormSq_of_isDiagonalType_periodic_one hW hper]
    have hint_eq :
        (∫ a, ‖symbolCoeff W 0 a‖ ^ 2 ∂AddCircle.haarAddCircle) =
          ‖ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
            cstarCounterSym‖ ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq
        (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ
          cstarCounterSym)]
      refine integral_congr_ae ?_
      filter_upwards [ContinuousMap.coeFn_toLp
        (p := 2) (μ := AddCircle.haarAddCircle (T := 2 * Real.pi)) (𝕜 := ℂ)
        cstarCounterSym] with a ha
      rw [ha, hsym0 a]
    rw [hint_eq, norm_sq_eq_tsum_sq_fourierCoeff]
    simp_rw [fourierCoeff_toLp]
    rw [tsum_eq_sum (s := ({-1, 0, 1} : Finset ℤ))]
    · simp only [Finset.mem_insert, Finset.mem_singleton, show (-1 : ℤ) ≠ 0 by decide,
        show (-1 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide, or_self, not_false_eq_true,
        Finset.sum_insert, Finset.sum_singleton, fourierCoeff_cstarCounterSym]
      norm_num
    · intro s hs
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs
      rw [fourierCoeff_cstarCounterSym]
      simp [hs.1, hs.2.1, hs.2.2]
  exact ⟨W, hW, conditionC1_of_isDiagonalType hW, conditionC2_of_isDiagonalType hW,
    hmu_sq, by linarith⟩

end Erratum2CStarAndNonVacuity

end Papers.arxiv_2112_15073
