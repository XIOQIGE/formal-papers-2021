module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wiktor Ejsmont, Bojana Milošević, Marko
   Obradović, "A test for normality and independence based on characteristic function",
   arXiv:2107.04845, https://arxiv.org/abs/2107.04845, DOI:
   https://doi.org/10.1007/s00362-022-01365-1. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Papers.arxiv_2107_04845.Auxiliary

/-!
# Characterization of Multivariate Normality and Independence

This module formalizes the theoretical characterization results of Ejsmont, Milošević, and
Obradović, *"A test for normality and independence based on characteristic function"*,
arXiv:2107.04845, anchored to `main.tex` (Sections 2 and 3).

## Main declarations

- `ejsmont_normal_characterization`: Ejsmont characterization (``): if `(X, A)`
  and `(Y, B)` are independent with at least one nondegenerate coordinate among `X_i, Y_j` and the
  law of `⟨a, X⟩ + ⟨b, Y⟩ + A + B` depends only on `‖a‖^2 + ‖b‖^2`, then `X_1, ..., X_m, Y_1, ...,
  Y_n` are independent and identically distributed `N(0, v)` for some `v > 0`.
- `sphere_constant_law_iff_iid_stdNormal`: Unit-sphere equivalence (``): when at least
  one coordinate has unit second moment and at least one coordinate is nondegenerate (in particular
  when all coordinates are nondegenerate with `E[X_i^2] = E[Y_j^2] = 1`), distributional constancy
  of `⟨a, X⟩ + ⟨b, Y⟩` on `‖a‖^2 + ‖b‖^2 = 1` holds iff `X_1, ..., X_m, Y_1, ..., Y_n` are
  i.i.d. `N(0, 1)`.
- `sphere_charFun_integral_eq_zero_iff`, `sphere_charFun_integral_eq_zero_of_iid_stdNormal`:
  spherical $L^2$ characteristic-function criterion (`\eqref{pstaccalkowa}`) and vanishing on
  i.i.d. `N(0, 1)` vectors.
- `sphere_charFun_integral_le`: sharp upper bound `(1 + exp(-1 / 2)) ^ 2 * |S_{m+n}|` repairing
  the misstated bound in `main.tex` Section 3 (L259–261).
- `exists_witness_normal_characterization`: joint intended-domain non-vacuity witness for
  general dimensions `m` and `n` with nondegenerate Gaussian nuisance variables `A, B`.

## Source correspondence

- Theorem 2.1 (``, `main.tex` L146–152): `ejsmont_normal_characterization`.
- Proposition 2.2 (``, `main.tex` L206–216): `sphere_constant_law_iff_iid_stdNormal`.
- Section 3 (`\eqref{pstaccalkowa}`, `main.tex` L253–258):
  `sphere_charFun_integral_eq_zero_iff`, `sphere_charFun_integral_eq_zero_of_iid_stdNormal`.
- Section 3 (`main.tex` L259–261, repaired): `sphere_charFun_integral_le`.

## Formalization Notes

- Section 3 (`main.tex` L259–261): the paper asserts the upper bound `(1 - exp(-1/2))^2 |S_{m+n}|`;
  `sphere_charFun_integral_le` establishes the true bound `(1 + exp(-1/2))^2 |S_{m+n}|`, and
  `Papers/arxiv_2107_04845/Errata.lean` refutes the printed bound under all standing hypotheses.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric ProbabilityTheory Set Real
open scoped BigOperators ENNReal InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2107_04845

section Characterization

private lemma charFun_map_linComb_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)) :
    charFun (P.map (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω))) 1 =
      ∫ ω, Complex.exp
        ((((∑ i, a i * X i ω) + (∑ j, b j * Y j ω) : ℝ) : ℂ) * Complex.I) ∂P := by
  have hmL : Measurable (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω)) := by
    refine Measurable.add ?_ ?_ <;> refine Finset.measurable_sum _ fun k _ ↦ ?_
    · exact measurable_const.mul (hX k)
    · exact measurable_const.mul (hY k)
  rw [charFun_apply_real, integral_map hmL.aemeasurable (by fun_prop)]
  simp

private lemma charFun_map_single_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (i : Fin m) (t : ℝ) :
    charFun (P.map (fun ω ↦ (∑ k, (t • EuclideanSpace.single i (1 : ℝ)) k * X k ω) +
      (∑ j, (0 : EuclideanSpace ℝ (Fin n)) j * Y j ω))) 1 =
      charFun (P.map (X i)) t := by
  have hm1 : Measurable (fun ω ↦ (∑ k, (t • EuclideanSpace.single i (1 : ℝ)) k * X k ω) +
      (∑ j, (0 : EuclideanSpace ℝ (Fin n)) j * Y j ω)) := by
    refine Measurable.add ?_ ?_ <;> refine Finset.measurable_sum _ fun k _ ↦ ?_
    · exact measurable_const.mul (hX k)
    · exact measurable_const.mul (hY k)
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm1.aemeasurable (by fun_prop),
    integral_map (hX i).aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp

private lemma charFun_map_single_right_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m n : ℕ} {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (j : Fin n) (t : ℝ) :
    charFun (P.map (fun ω ↦ (∑ i, (0 : EuclideanSpace ℝ (Fin m)) i * X i ω) +
      (∑ k, (t • EuclideanSpace.single j (1 : ℝ)) k * Y k ω))) 1 =
      charFun (P.map (Y j)) t := by
  have hm1 : Measurable (fun ω ↦ (∑ i, (0 : EuclideanSpace ℝ (Fin m)) i * X i ω) +
      (∑ k, (t • EuclideanSpace.single j (1 : ℝ)) k * Y k ω)) := by
    refine Measurable.add ?_ ?_ <;> refine Finset.measurable_sum _ fun k _ ↦ ?_
    · exact measurable_const.mul (hX k)
    · exact measurable_const.mul (hY k)
  rw [charFun_apply_real, charFun_apply_real,
    integral_map hm1.aemeasurable (by fun_prop),
    integral_map (hY j).aemeasurable (by fun_prop)]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp

private lemma norm_smul_single_sq {d : ℕ} (i : Fin d) (t : ℝ) :
    ‖t • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = t ^ 2 := by
  rw [norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one, mul_one, sq_abs]

/-- **Ejsmont characterization of multivariate normality and independence**: let
`(X₁, ..., X_m, A)` and `(Y₁, ..., Y_n, B)` be independent random vectors with positive dimensions
`m, n > 0` and at least one nondegenerate coordinate (`∃ i, X_i` nondegenerate or `∃ j, Y_j`
nondegenerate, strictly generalizing nondegeneracy of every coordinate). If the distribution of
`⟨a, X⟩ + ⟨b, Y⟩ + A + B` depends only on `‖a‖^2 + ‖b‖^2`, then `X₁, ..., X_m, Y₁, ..., Y_n` are
mutually independent and identically distributed `N(0, v)` for some variance `v > 0`. -/
theorem ejsmont_normal_characterization {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ} {A B : Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hA : Measurable A) (hB : Measurable B)
    (hXY : IndepFun (fun ω ↦ (fun i ↦ X i ω, A ω)) (fun ω ↦ (fun j ↦ Y j ω, B ω)) P)
    (hnondeg : (∃ i, ∀ c : ℝ, ¬ (X i =ᵐ[P] fun _ ↦ c)) ∨
      (∃ j, ∀ c : ℝ, ¬ (Y j =ᵐ[P] fun _ ↦ c)))
    (hdist : ∀ (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)),
      ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 →
        P.map (fun ω ↦ (∑ i, a₁ i * X i ω) + (∑ j, b₁ j * Y j ω) + A ω + B ω) =
        P.map (fun ω ↦ (∑ i, a₂ i * X i ω) + (∑ j, b₂ j * Y j ω) + A ω + B ω)) :
    ∃ v : ℝ≥0, 0 < v ∧ iIndepFun (Sum.elim X Y) P ∧
      (∀ i, P.map (X i) = gaussianReal 0 v) ∧ (∀ j, P.map (Y j) = gaussianReal 0 v) := by
  let L : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → Ω → ℝ :=
    fun a b ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω)
  have hL_meas : ∀ a b, Measurable (L a b) := fun a b ↦ by
    refine Measurable.add ?_ ?_ <;> refine Finset.measurable_sum _ fun k _ ↦ ?_
    · exact measurable_const.mul (hX k)
    · exact measurable_const.mul (hY k)
  have hL_eq : ∀ (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)),
      ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 →
      charFun (P.map (L a₁ b₁)) 1 = charFun (P.map (L a₂ b₂)) 1 := by
    intro a₁ a₂ b₁ b₂ hnorm
    have hmap_seq : ∀ k : ℕ,
        ∫ ω, Complex.exp (((L a₁ b₁ ω + (((k : ℝ) + 1)⁻¹) * (A ω + B ω) : ℝ) : ℂ) * Complex.I)
          ∂P =
        ∫ ω, Complex.exp (((L a₂ b₂ ω + (((k : ℝ) + 1)⁻¹) * (A ω + B ω) : ℝ) : ℂ) * Complex.I)
          ∂P := by
      intro k
      let r : ℝ := (k : ℝ) + 1
      have hr_pos : 0 < r := by positivity
      have hnorm_r : ‖r • a₁‖ ^ 2 + ‖r • b₁‖ ^ 2 = ‖r • a₂‖ ^ 2 + ‖r • b₂‖ ^ 2 := by
        simp only [norm_smul, Real.norm_of_nonneg hr_pos.le, mul_pow]
        linear_combination r ^ 2 * hnorm
      have hdist_r := congrArg (fun μ : Measure ℝ ↦ charFun μ (r⁻¹)) (hdist _ _ _ _ hnorm_r)
      have hm1 : Measurable (fun ω ↦ (∑ i, (r • a₁) i * X i ω) +
          (∑ j, (r • b₁) j * Y j ω) + A ω + B ω) :=
        (((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hX i)).add
          (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hY j))).add hA).add hB
      have hm2 : Measurable (fun ω ↦ (∑ i, (r • a₂) i * X i ω) +
          (∑ j, (r • b₂) j * Y j ω) + A ω + B ω) :=
        (((Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hX i)).add
          (Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hY j))).add hA).add hB
      rw [charFun_apply_real, charFun_apply_real,
        integral_map hm1.aemeasurable (by fun_prop),
        integral_map hm2.aemeasurable (by fun_prop)] at hdist_r
      have hrewrite : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)) (ω : Ω),
          r⁻¹ * ((∑ i, (r • a) i * X i ω) + (∑ j, (r • b) j * Y j ω) + A ω + B ω) =
            L a b ω + r⁻¹ * (A ω + B ω) := fun a b ω ↦ by
        have hs1 : ∑ i, (r • a) i * X i ω = r * ∑ i, a i * X i ω := by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        have hs2 : ∑ j, (r • b) j * Y j ω = r * ∑ j, b j * Y j ω := by
          simp only [PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
        rw [hs1, hs2]
        dsimp only [L]
        field_simp [hr_pos.ne']
        ring
      simp only [← Complex.ofReal_mul] at hdist_r
      simp_rw [hrewrite] at hdist_r
      exact hdist_r
    have hlim : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)),
        Tendsto (fun k : ℕ ↦
          ∫ ω, Complex.exp (((L a b ω + (((k : ℝ) + 1)⁻¹) * (A ω + B ω) : ℝ) : ℂ) * Complex.I)
            ∂P)
          atTop (𝓝 (charFun (P.map (L a b)) 1)) := by
      intro a b
      rw [charFun_map_linComb_eq_one hX hY a b]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun k ↦ ?_)
        (integrable_const 1) (fun k ↦ Eventually.of_forall fun ω ↦ ?_)
        (Eventually.of_forall fun ω ↦ ?_)
      · refine (Complex.continuous_exp.measurable.comp
          ((Complex.continuous_ofReal.measurable.comp ?_).mul
            measurable_const)).aestronglyMeasurable
        exact (hL_meas a b).add (measurable_const.mul (hA.add hB))
      · rw [Complex.norm_exp_ofReal_mul_I]
      · have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hlin : Tendsto (fun k : ℕ ↦ L a b ω + ((k : ℝ) + 1)⁻¹ * (A ω + B ω))
            atTop (𝓝 (L a b ω)) := by
          simpa using tendsto_const_nhds.add (hinv.mul_const (A ω + B ω))
        exact Complex.continuous_exp.continuousAt.tendsto.comp
          ((Complex.continuous_ofReal.continuousAt.tendsto.comp hlin).mul_const Complex.I)
    exact tendsto_nhds_unique ((hlim a₁ b₁).congr hmap_seq) (hlim a₂ b₂)
  let i₀ : Fin m := ⟨0, hm⟩
  let j₀ : Fin n := ⟨0, hn⟩
  let h : ℝ → ℂ := fun r ↦ charFun (P.map (X i₀)) (√r)
  have h_eq : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)),
      charFun (P.map (L a b)) 1 = h (‖a‖ ^ 2 + ‖b‖ ^ 2) := by
    intro a b
    have hnorm : ‖a‖ ^ 2 + ‖b‖ ^ 2 =
        ‖√(‖a‖ ^ 2 + ‖b‖ ^ 2) • EuclideanSpace.single i₀ (1 : ℝ)‖ ^ 2 +
          ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 := by
      rw [norm_smul_single_sq, norm_zero, zero_pow two_ne_zero, add_zero,
        Real.sq_sqrt (by positivity)]
    rw [hL_eq a _ b 0 hnorm]
    exact charFun_map_single_eq hX hY i₀ _
  have h_conj : ∀ r ≥ 0, starRingEnd ℂ (h r) = h r := by
    intro r hr
    have hneg : ‖-(√r • EuclideanSpace.single i₀ (1 : ℝ))‖ ^ 2 +
        ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2 = r := by
      rw [norm_neg, norm_smul_single_sq, norm_zero, zero_pow two_ne_zero, add_zero, Real.sq_sqrt hr]
    calc starRingEnd ℂ (h r)
        = charFun (P.map (X i₀)) (-(√r)) := (charFun_neg (√r)).symm
      _ = charFun (P.map (L (-(√r) • EuclideanSpace.single i₀ (1 : ℝ)) 0)) 1 :=
          (charFun_map_single_eq hX hY i₀ (-(√r))).symm
      _ = h (‖-(√r) • EuclideanSpace.single i₀ (1 : ℝ)‖ ^ 2 +
            ‖(0 : EuclideanSpace ℝ (Fin n))‖ ^ 2) := h_eq _ _
      _ = h r := by
          rw [neg_smul, hneg]
  have h_im_zero : ∀ r ≥ 0, (h r).im = 0 := fun r hr ↦ by
    have hcr := congrArg Complex.im (h_conj r hr)
    simp only [Complex.conj_im] at hcr
    linarith
  have h_mul : ∀ r ≥ 0, ∀ s ≥ 0, h (r + s) = h r * h s := by
    intro r hr s hs
    let a : EuclideanSpace ℝ (Fin m) := √r • EuclideanSpace.single i₀ (1 : ℝ)
    let b : EuclideanSpace ℝ (Fin n) := √s • EuclideanSpace.single j₀ (1 : ℝ)
    have ha_sq : ‖a‖ ^ 2 = r := by rw [norm_smul_single_sq, Real.sq_sqrt hr]
    have hb_sq : ‖b‖ ^ 2 = s := by rw [norm_smul_single_sq, Real.sq_sqrt hs]
    have hLa_meas : Measurable (fun ω ↦ ∑ i, a i * X i ω) :=
      Finset.measurable_sum _ fun i _ ↦ measurable_const.mul (hX i)
    have hLb_meas : Measurable (fun ω ↦ ∑ j, b j * Y j ω) :=
      Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (hY j)
    have hcomp : IndepFun (fun ω ↦ ∑ i, a i * X i ω) (fun ω ↦ ∑ j, b j * Y j ω) P := by
      let φ : (Fin m → ℝ) × ℝ → ℝ := fun p ↦ ∑ i, a i * p.1 i
      let ψ : (Fin n → ℝ) × ℝ → ℝ := fun q ↦ ∑ j, b j * q.1 j
      have hφ : Measurable φ :=
        Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)
      have hψ : Measurable ψ :=
        Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)
      exact hXY.comp hφ hψ
    have hindep := congrFun (hcomp.charFun_map_fun_add_eq_mul hLa_meas.aemeasurable
      hLb_meas.aemeasurable) 1
    have hL_a0 : charFun (P.map (fun ω ↦ ∑ i, a i * X i ω)) 1 = h r := by
      have heq1 : (fun ω ↦ ∑ i, a i * X i ω) = L a 0 := by ext ω; simp [L]
      rw [heq1, h_eq a 0, norm_zero, zero_pow two_ne_zero, add_zero, ha_sq]
    have hL_0b : charFun (P.map (fun ω ↦ ∑ j, b j * Y j ω)) 1 = h s := by
      have heq2 : (fun ω ↦ ∑ j, b j * Y j ω) = L 0 b := by ext ω; simp [L]
      rw [heq2, h_eq 0 b, norm_zero, zero_pow two_ne_zero, zero_add, hb_sq]
    rw [← ha_sq, ← hb_sq, ← h_eq a b]
    change charFun (P.map (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω))) 1 = _
    rw [hindep, Pi.mul_apply, hL_a0, hL_0b, ha_sq, hb_sq]
  let hRe : ℝ → ℝ := fun r ↦ (h r).re
  have hRe_cont : ContinuousOn hRe (Ici 0) :=
    (Complex.continuous_re.comp (continuous_charFun.comp Real.continuous_sqrt)).continuousOn
  have hRe_zero : hRe 0 = 1 := by
    simp [hRe, h]
  have hRe_mul : ∀ r ≥ 0, ∀ s ≥ 0, hRe (r + s) = hRe r * hRe s := by
    intro r hr s hs
    have hm := congrArg Complex.re (h_mul r hr s hs)
    simpa [hRe, Complex.mul_re, h_im_zero r hr, h_im_zero s hs] using hm
  obtain ⟨c, hc⟩ := exp_cauchy_continuousOn_Ici hRe_cont hRe_zero hRe_mul
  have h_exp : ∀ r ≥ 0, h r = Complex.exp ((c : ℂ) * (r : ℂ)) := by
    intro r hr
    apply Complex.ext
    · change hRe r = _
      rw [hc r hr, ← Complex.ofReal_mul, Complex.exp_ofReal_re]
    · rw [h_im_zero r hr, ← Complex.ofReal_mul, Complex.exp_ofReal_im]
  have hc_le : c ≤ 0 := by
    have h1 := norm_charFun_le_one (μ := P.map (X i₀)) (1 : ℝ)
    have hh1 : h 1 = Complex.exp (c : ℂ) := by simpa using h_exp 1 zero_le_one
    have hh1' : charFun (P.map (X i₀)) 1 = h 1 := by simp [h]
    rw [hh1', hh1, ← Complex.ofReal_exp, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos c).le] at h1
    exact Real.exp_le_one_iff.mp h1
  have hc_ne : c ≠ 0 := by
    intro hc0
    rcases hnondeg with ⟨i₁, hi₁⟩ | ⟨j₁, hj₁⟩
    · have h_all1 : charFun (P.map (X i₁)) = charFun (Measure.dirac (0 : ℝ)) := by
        ext t
        have ht : charFun (P.map (X i₁)) t = h (t ^ 2) := by
          rw [← charFun_map_single_eq hX hY i₁ t]
          change charFun (P.map (L (t • EuclideanSpace.single i₁ (1 : ℝ)) 0)) 1 = h (t ^ 2)
          rw [h_eq, norm_smul_single_sq, norm_zero, zero_pow two_ne_zero, add_zero]
        rw [ht, h_exp (t ^ 2) (sq_nonneg t), hc0, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          charFun_dirac]
        simp
      have hmap0 : P.map (X i₁) = Measure.dirac 0 := Measure.ext_of_charFun h_all1
      exact hi₁ 0 ((ae_eq_const_iff_map_eq_dirac (hX i₁).aemeasurable 0).mpr hmap0)
    · have h_all1 : charFun (P.map (Y j₁)) = charFun (Measure.dirac (0 : ℝ)) := by
        ext t
        have ht : charFun (P.map (Y j₁)) t = h (t ^ 2) := by
          rw [← charFun_map_single_right_eq hX hY j₁ t]
          change charFun (P.map (L 0 (t • EuclideanSpace.single j₁ (1 : ℝ)))) 1 = h (t ^ 2)
          rw [h_eq, norm_smul_single_sq, norm_zero, zero_pow two_ne_zero, zero_add]
        rw [ht, h_exp (t ^ 2) (sq_nonneg t), hc0, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
          charFun_dirac]
        simp
      have hmap0 : P.map (Y j₁) = Measure.dirac 0 := Measure.ext_of_charFun h_all1
      exact hj₁ 0 ((ae_eq_const_iff_map_eq_dirac (hY j₁).aemeasurable 0).mpr hmap0)
  have hc_neg : c < 0 := lt_of_le_of_ne hc_le hc_ne
  let v : ℝ≥0 := ⟨-2 * c, by linarith⟩
  have hv_pos : 0 < v := by
    change (0 : ℝ) < -2 * c
    linarith
  have hX_gauss : ∀ i : Fin m, P.map (X i) = gaussianReal 0 v := by
    intro i
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have ht : charFun (P.map (X i)) t = h (t ^ 2) := by
      rw [← charFun_map_single_eq hX hY i t]
      change charFun (P.map (L (t • EuclideanSpace.single i (1 : ℝ)) 0)) 1 = h (t ^ 2)
      rw [h_eq, norm_smul_single_sq, norm_zero, zero_pow two_ne_zero, add_zero]
    rw [ht, h_exp (t ^ 2) (sq_nonneg t), charFun_gaussianReal]
    congr 1
    have hv_coe : (v : ℝ) = -2 * c := rfl
    push_cast [hv_coe]
    ring
  have hY_gauss : ∀ j : Fin n, P.map (Y j) = gaussianReal 0 v := by
    intro j
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have ht : charFun (P.map (Y j)) t = h (t ^ 2) := by
      rw [← charFun_map_single_right_eq hX hY j t]
      change charFun (P.map (L 0 (t • EuclideanSpace.single j (1 : ℝ)))) 1 = h (t ^ 2)
      rw [h_eq, norm_smul_single_sq, norm_zero, zero_pow two_ne_zero, zero_add]
    rw [ht, h_exp (t ^ 2) (sq_nonneg t), charFun_gaussianReal]
    congr 1
    have hv_coe : (v : ℝ) = -2 * c := rfl
    push_cast [hv_coe]
    ring
  have hindep : iIndepFun (Sum.elim X Y) P := by
    have hmZ : ∀ k : Fin m ⊕ Fin n, AEMeasurable (Sum.elim X Y k) P := fun k ↦ by
      cases k with
      | inl i => exact (hX i).aemeasurable
      | inr j => exact (hY j).aemeasurable
    rw [iIndepFun_iff_charFun_pi hmZ]
    intro t
    let a : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (fun i ↦ t (Sum.inl i))
    let b : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun j ↦ t (Sum.inr j))
    have hZ_meas : Measurable (fun ω ↦ WithLp.toLp 2 (fun k ↦ Sum.elim X Y k ω)) := by
      refine (MeasurableEquiv.toLp 2 (Fin m ⊕ Fin n → ℝ)).measurable.comp ?_
      refine measurable_pi_iff.mpr fun k ↦ ?_
      cases k with
      | inl i => exact hX i
      | inr j => exact hY j
    have hinner : ∀ ω, ⟪WithLp.toLp 2 (fun k ↦ Sum.elim X Y k ω), t⟫_ℝ = L a b ω := by
      intro ω
      rw [PiLp.inner_apply, Fintype.sum_sum_type]
      simp only [Sum.elim_inl, Sum.elim_inr, RCLike.inner_apply, conj_trivial]
      rfl
    have hlhs : charFun (P.map (fun ω ↦ WithLp.toLp 2 (fun k ↦ Sum.elim X Y k ω))) t =
        charFun (P.map (L a b)) 1 := by
      rw [charFun_apply, integral_map hZ_meas.aemeasurable (by fun_prop),
        charFun_map_linComb_eq_one hX hY a b]
      refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only
      rw [hinner ω]
    have hnorm_sum : ‖a‖ ^ 2 + ‖b‖ ^ 2 = (∑ i, a i ^ 2) + (∑ j, b j ^ 2) := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp [Real.norm_eq_abs, sq_abs]
    rw [hlhs, h_eq a b, h_exp (‖a‖ ^ 2 + ‖b‖ ^ 2) (by positivity), hnorm_sum]
    rw [Fintype.prod_sum_type]
    have hprodL :
        ∏ i : Fin m, charFun (P.map (X i)) (t (Sum.inl i)) =
          Complex.exp ((c : ℂ) * ((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ)) := by
      have hterm : ∀ i : Fin m,
          charFun (P.map (X i)) (t (Sum.inl i)) =
            Complex.exp ((c : ℂ) * (a i : ℂ) ^ 2) := fun i ↦ by
        rw [hX_gauss i, charFun_gaussianReal]
        congr 1
        have hv_coe : (v : ℝ) = -2 * c := rfl
        have ha_coe : a i = t (Sum.inl i) := rfl
        push_cast [hv_coe, ha_coe]
        ring
      simp_rw [hterm, ← Complex.exp_sum]
      congr 1
      calc ∑ i : Fin m, (c : ℂ) * (a i : ℂ) ^ 2
          = (c : ℂ) * ∑ i : Fin m, (a i : ℂ) ^ 2 := by rw [← Finset.mul_sum]
        _ = (c : ℂ) * ((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    have hprodR :
        ∏ j : Fin n, charFun (P.map (Y j)) (t (Sum.inr j)) =
          Complex.exp ((c : ℂ) * ((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ)) := by
      have hterm : ∀ j : Fin n,
          charFun (P.map (Y j)) (t (Sum.inr j)) =
            Complex.exp ((c : ℂ) * (b j : ℂ) ^ 2) := fun j ↦ by
        rw [hY_gauss j, charFun_gaussianReal]
        congr 1
        have hv_coe : (v : ℝ) = -2 * c := rfl
        have hb_coe : b j = t (Sum.inr j) := rfl
        push_cast [hv_coe, hb_coe]
        ring
      simp_rw [hterm, ← Complex.exp_sum]
      congr 1
      calc ∑ j : Fin n, (c : ℂ) * (b j : ℂ) ^ 2
          = (c : ℂ) * ∑ j : Fin n, (b j : ℂ) ^ 2 := by rw [← Finset.mul_sum]
        _ = (c : ℂ) * ((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    simp only [Sum.elim_inl, Sum.elim_inr, hprodL, hprodR, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  exact ⟨v, hv_pos, hindep, hX_gauss, hY_gauss⟩

/-- **Unit-sphere characterization of i.i.d. standard normality**: let `(X₁, ..., X_m)` and
`(Y₁, ..., Y_n)` be independent random vectors with positive dimensions `m, n > 0`, at least one
nondegenerate coordinate, and at least one coordinate having unit second moment
(`∃ i, E[X_i^2] = 1` or `∃ j, E[Y_j^2] = 1`, strictly generalizing nondegeneracy of every
coordinate and `E[X_i^2] = E[Y_j^2] = 1`). Then the distribution of `⟨a, X⟩ + ⟨b, Y⟩` is constant
on the unit sphere `‖a‖^2 + ‖b‖^2 = 1` if and only if `X₁, ..., X_m, Y₁, ..., Y_n` are mutually
independent and identically distributed `N(0, 1)`. -/
theorem sphere_constant_law_iff_iid_stdNormal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hXY : IndepFun (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P)
    (hnondeg : (∃ i, ∀ c : ℝ, ¬ (X i =ᵐ[P] fun _ ↦ c)) ∨
      (∃ j, ∀ c : ℝ, ¬ (Y j =ᵐ[P] fun _ ↦ c)))
    (hnorm : (∃ i, ∫ ω, X i ω ^ 2 ∂P = 1) ∨ (∃ j, ∫ ω, Y j ω ^ 2 ∂P = 1)) :
    (∀ (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)),
      ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = 1 → ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 = 1 →
        P.map (fun ω ↦ (∑ i, a₁ i * X i ω) + (∑ j, b₁ j * Y j ω)) =
        P.map (fun ω ↦ (∑ i, a₂ i * X i ω) + (∑ j, b₂ j * Y j ω))) ↔
      (iIndepFun (Sum.elim X Y) P ∧
        (∀ i, P.map (X i) = gaussianReal 0 1) ∧ (∀ j, P.map (Y j) = gaussianReal 0 1)) := by
  constructor
  · intro hsphere
    have hXY_ext : IndepFun (fun ω ↦ (fun i ↦ X i ω, (0 : ℝ)))
        (fun ω ↦ (fun j ↦ Y j ω, (0 : ℝ))) P :=
      hXY.comp (measurable_id.prodMk measurable_const) (measurable_id.prodMk measurable_const)
    have hdist : ∀ (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)),
        ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 →
          P.map (fun ω ↦ (∑ i, a₁ i * X i ω) + (∑ j, b₁ j * Y j ω) + 0 + 0) =
          P.map (fun ω ↦ (∑ i, a₂ i * X i ω) + (∑ j, b₂ j * Y j ω) + 0 + 0) := by
      intro a₁ a₂ b₁ b₂ hnorm_eq
      simp only [add_zero]
      by_cases h0 : ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = 0
      · have ha1 : a₁ = 0 := by
          rw [← norm_eq_zero]
          nlinarith [sq_nonneg ‖a₁‖, sq_nonneg ‖b₁‖]
        have hb1 : b₁ = 0 := by
          rw [← norm_eq_zero]
          nlinarith [sq_nonneg ‖a₁‖, sq_nonneg ‖b₁‖]
        have ha2 : a₂ = 0 := by
          rw [← norm_eq_zero]
          nlinarith [sq_nonneg ‖a₂‖, sq_nonneg ‖b₂‖]
        have hb2 : b₂ = 0 := by
          rw [← norm_eq_zero]
          nlinarith [sq_nonneg ‖a₂‖, sq_nonneg ‖b₂‖]
        subst ha1 hb1 ha2 hb2
        rfl
      · have hspos : 0 < ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
        let r : ℝ := √(‖a₁‖ ^ 2 + ‖b₁‖ ^ 2)
        have hr_pos : 0 < r := Real.sqrt_pos.mpr hspos
        have hr_sq : r ^ 2 = ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 := Real.sq_sqrt hspos.le
        have hu1 : ‖r⁻¹ • a₁‖ ^ 2 + ‖r⁻¹ • b₁‖ ^ 2 = 1 := by
          simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow]
          field_simp [hr_pos.ne']
          linarith [hr_sq]
        have hu2 : ‖r⁻¹ • a₂‖ ^ 2 + ‖r⁻¹ • b₂‖ ^ 2 = 1 := by
          simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow, inv_pow]
          field_simp [hr_pos.ne']
          linarith [hr_sq, hnorm_eq]
        have hunit := congrArg (Measure.map (fun x : ℝ ↦ r * x)) (hsphere _ _ _ _ hu1 hu2)
        have hm1 : Measurable (fun ω ↦ (∑ i, (r⁻¹ • a₁) i * X i ω) +
            (∑ j, (r⁻¹ • b₁) j * Y j ω)) := by
          refine Measurable.add ?_ ?_ <;> refine Finset.measurable_sum _ fun k _ ↦ ?_
          · exact measurable_const.mul (hX k)
          · exact measurable_const.mul (hY k)
        have hm2 : Measurable (fun ω ↦ (∑ i, (r⁻¹ • a₂) i * X i ω) +
            (∑ j, (r⁻¹ • b₂) j * Y j ω)) := by
          refine Measurable.add ?_ ?_ <;> refine Finset.measurable_sum _ fun k _ ↦ ?_
          · exact measurable_const.mul (hX k)
          · exact measurable_const.mul (hY k)
        have hmul_m : Measurable (fun x : ℝ ↦ r * x) := measurable_const.mul measurable_id
        rw [Measure.map_map hmul_m hm1, Measure.map_map hmul_m hm2] at hunit
        have hcomp : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)),
            (fun x : ℝ ↦ r * x) ∘ (fun ω ↦ (∑ i, (r⁻¹ • a) i * X i ω) +
              (∑ j, (r⁻¹ • b) j * Y j ω)) =
              fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω) := by
          intro a b
          ext ω
          dsimp only [Function.comp_apply]
          simp only [PiLp.smul_apply, smul_eq_mul, mul_add, Finset.mul_sum]
          congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by
            field_simp [hr_pos.ne']
        rwa [hcomp a₁ b₁, hcomp a₂ b₂] at hunit
    obtain ⟨v, _, hindep, hXg, hYg⟩ := ejsmont_normal_characterization hm hn hX hY
      measurable_const measurable_const hXY_ext hnondeg hdist
    have hv1 : (v : ℝ) = 1 := by
      rcases hnorm with ⟨i₀, hi₀⟩ | ⟨j₀, hj₀⟩
      · rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) (hX i₀).aemeasurable
            (measurable_id.pow_const 2).aestronglyMeasurable,
          hXg i₀, integral_sq_gaussianReal_zero] at hi₀
        exact hi₀
      · rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) (hY j₀).aemeasurable
            (measurable_id.pow_const 2).aestronglyMeasurable,
          hYg j₀, integral_sq_gaussianReal_zero] at hj₀
        exact hj₀
    have hv_eq : v = 1 := NNReal.coe_injective hv1
    subst hv_eq
    exact ⟨hindep, hXg, hYg⟩
  · rintro ⟨hindep, hXg, hYg⟩ a₁ a₂ b₁ b₂ h1 h2
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hL : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)),
        ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 →
        charFun (P.map (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω))) t =
          Complex.exp (-((t : ℂ) ^ 2) / 2) := by
      intro a b hab
      let u : Fin m ⊕ Fin n → ℝ := Sum.elim (fun i ↦ t * a i) (fun j ↦ t * b j)
      have hmZ : ∀ k : Fin m ⊕ Fin n, AEMeasurable (fun ω ↦ u k * Sum.elim X Y k ω) P := by
        intro k
        cases k with
        | inl i => exact (measurable_const.mul (hX i)).aemeasurable
        | inr j => exact (measurable_const.mul (hY j)).aemeasurable
      have hindep_u : iIndepFun (fun k ω ↦ u k * Sum.elim X Y k ω) P :=
        hindep.comp (fun k x ↦ u k * x) (fun k ↦ measurable_const.mul measurable_id)
      have hsum_eq : (fun ω ↦ ∑ k : Fin m ⊕ Fin n, u k * Sum.elim X Y k ω) =
          fun ω ↦ t * ((∑ i, a i * X i ω) + (∑ j, b j * Y j ω)) := by
        ext ω
        rw [Fintype.sum_sum_type]
        simp only [u, Sum.elim_inl, Sum.elim_inr, mul_add, Finset.mul_sum, mul_assoc]
      have hcf := congrFun (hindep_u.charFun_map_fun_sum_eq_prod hmZ) 1
      have hLmeas : Measurable (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω)) := by
        refine Measurable.add ?_ ?_ <;> refine Finset.measurable_sum _ fun k _ ↦ ?_
        · exact measurable_const.mul (hX k)
        · exact measurable_const.mul (hY k)
      have hlhs : charFun (P.map (fun ω ↦ ∑ k, u k * Sum.elim X Y k ω)) 1 =
          charFun (P.map (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω))) t := by
        rw [hsum_eq, charFun_map_mul_comp hLmeas.aemeasurable t 1, mul_one]
      rw [hlhs, Fintype.prod_sum_type, Pi.mul_apply, Finset.prod_apply, Finset.prod_apply] at hcf
      have hprodL :
          ∏ i : Fin m, charFun (P.map (fun ω ↦ u (Sum.inl i) * Sum.elim X Y (Sum.inl i) ω)) 1 =
            Complex.exp (-((t : ℂ) ^ 2 * ((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ)) / 2) := by
        have hterm : ∀ i : Fin m,
            charFun (P.map (fun ω ↦ u (Sum.inl i) * Sum.elim X Y (Sum.inl i) ω)) 1 =
              Complex.exp (-((t : ℂ) * (a i : ℂ)) ^ 2 / 2) := fun i ↦ by
          simp only [u, Sum.elim_inl]
          rw [charFun_map_mul_comp (hX i).aemeasurable (t * a i) 1, mul_one, hXg i,
            charFun_gaussianReal]
          congr 1
          push_cast
          ring
        simp_rw [hterm, ← Complex.exp_sum]
        congr 1
        calc ∑ i : Fin m, -((t : ℂ) * (a i : ℂ)) ^ 2 / 2
            = (∑ i : Fin m, -((t : ℂ) ^ 2 * (a i : ℂ) ^ 2)) / 2 := by
              simp_rw [mul_pow, ← Finset.sum_div]
          _ = -((t : ℂ) ^ 2 * ∑ i : Fin m, (a i : ℂ) ^ 2) / 2 := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          _ = -((t : ℂ) ^ 2 * ((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ)) / 2 := by
              push_cast; rfl
      have hprodR :
          ∏ j : Fin n, charFun (P.map (fun ω ↦ u (Sum.inr j) * Sum.elim X Y (Sum.inr j) ω)) 1 =
            Complex.exp (-((t : ℂ) ^ 2 * ((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ)) / 2) := by
        have hterm : ∀ j : Fin n,
            charFun (P.map (fun ω ↦ u (Sum.inr j) * Sum.elim X Y (Sum.inr j) ω)) 1 =
              Complex.exp (-((t : ℂ) * (b j : ℂ)) ^ 2 / 2) := fun j ↦ by
          simp only [u, Sum.elim_inr]
          rw [charFun_map_mul_comp (hY j).aemeasurable (t * b j) 1, mul_one, hYg j,
            charFun_gaussianReal]
          congr 1
          push_cast
          ring
        simp_rw [hterm, ← Complex.exp_sum]
        congr 1
        calc ∑ j : Fin n, -((t : ℂ) * (b j : ℂ)) ^ 2 / 2
            = (∑ j : Fin n, -((t : ℂ) ^ 2 * (b j : ℂ) ^ 2)) / 2 := by
              simp_rw [mul_pow, ← Finset.sum_div]
          _ = -((t : ℂ) ^ 2 * ∑ j : Fin n, (b j : ℂ) ^ 2) / 2 := by
              rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
          _ = -((t : ℂ) ^ 2 * ((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ)) / 2 := by
              push_cast; rfl
      have hnorm_sum : (∑ i : Fin m, a i ^ 2) + (∑ j : Fin n, b j ^ 2) = 1 := by
        have ha : ∑ i : Fin m, a i ^ 2 = ‖a‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        have hb : ∑ j : Fin n, b j ^ 2 = ‖b‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs, sq_abs]
        linarith
      rw [hcf, hprodL, hprodR, ← Complex.exp_add]
      congr 1
      have hnormC : ((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ) + ((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ) = 1 := by
        exact_mod_cast hnorm_sum
      linear_combination -((t : ℂ) ^ 2 / 2) * hnormC
    rw [hL a₁ b₁ h1, hL a₂ b₂ h2]

private lemma continuous_sphere_splitLeft {m n : ℕ} :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1 ↦
      WithLp.toLp 2 fun i : Fin m ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) := by
  refine (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun i ↦ (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

private lemma continuous_sphere_splitRight {m n : ℕ} :
    Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1 ↦
      WithLp.toLp 2 fun j : Fin n ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) := by
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.comp ?_
  exact continuous_pi fun j ↦ (PiLp.continuous_apply 2 _ _).comp continuous_subtype_val

private lemma integrable_sphere_charFun_diff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ} :
    Integrable
      (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1 ↦
        ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
            (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
          charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
            (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2)
      ((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere) := by
  have hcont : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1 ↦
      ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
          (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
        charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
          (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2) :=
    (((continuous_charFun.comp continuous_sphere_splitLeft).mul
      (continuous_charFun.comp continuous_sphere_splitRight)).sub
      continuous_const).norm.pow 2
  exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- **Spherical $L^2$ characteristic-function criterion**: for any positive dimensions `m + n > 0`,
the surface integral of `‖φ_X(a) φ_Y(b) - exp(-1 / 2)‖^2` over the unit sphere `S_{m+n}` vanishes
if and only if `φ_X(a) φ_Y(b) = exp(-1 / 2)` identically on the unit sphere. -/
theorem sphere_charFun_integral_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} (hmn : 0 < m + n)
    {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ} :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1,
        ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
            (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
          charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
            (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
        ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere) = 0 ↔
      ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1,
        charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
            (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
          charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
            (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) =
          ((Real.exp (-1 / 2) : ℝ) : ℂ) := by
  let f : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1 → ℝ := fun u ↦
    ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
        (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
      charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
        (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
      ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
  have hf_cont : Continuous f :=
    (((continuous_charFun.comp continuous_sphere_splitLeft).mul
      (continuous_charFun.comp continuous_sphere_splitRight)).sub
      continuous_const).norm.pow 2
  have _inst : Nonempty (Fin (m + n)) := Fin.pos_iff_nonempty.mp hmn
  rw [integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
    integrable_sphere_charFun_diff]
  change (f =ᵐ[(volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere] fun _ ↦ 0) ↔ _
  rw [Continuous.ae_eq_iff_eq (μ := (volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere)
    hf_cont continuous_const]
  constructor
  · intro h0 u
    have hfu : f u = 0 := congrFun h0 u
    dsimp only [f] at hfu
    rw [sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hfu
    exact hfu
  · intro hu
    ext u
    simp [f, hu u]

/-- Under i.i.d. `N(0, 1)` marginals, the spherical $L^2$ distance between `φ_X(a) φ_Y(b)` and
`exp(-1 / 2)` vanishes identically. -/
theorem sphere_charFun_integral_eq_zero_of_iid_stdNormal {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m n : ℕ} (hmn : 0 < m + n)
    {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j))
    (hindep : iIndepFun (Sum.elim X Y) P)
    (hXg : ∀ i, P.map (X i) = gaussianReal 0 1)
    (hYg : ∀ j, P.map (Y j) = gaussianReal 0 1) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1,
        ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
            (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
          charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
            (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
        ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere) = 0 := by
  rw [sphere_charFun_integral_eq_zero_iff hmn]
  intro u
  let a : EuclideanSpace ℝ (Fin m) :=
    WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)
  let b : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)
  have hmX : ∀ i : Fin m, AEMeasurable (X i) P := fun i ↦ (hX i).aemeasurable
  have hmY : ∀ j : Fin n, AEMeasurable (Y j) P := fun j ↦ (hY j).aemeasurable
  have hindepX : iIndepFun X P := by
    simpa using hindep.precomp (g := Sum.inl) Sum.inl_injective
  have hindepY : iIndepFun Y P := by
    simpa using hindep.precomp (g := Sum.inr) Sum.inr_injective
  have hcfX : charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω)) a =
      Complex.exp (-((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ) / 2) := by
    rw [(iIndepFun_iff_charFun_pi hmX).mp hindepX a]
    simp_rw [hXg, charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    push_cast
    simp [Finset.sum_neg_distrib, Finset.sum_div, neg_div]
  have hcfY : charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω)) b =
      Complex.exp (-((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ) / 2) := by
    rw [(iIndepFun_iff_charFun_pi hmY).mp hindepY b]
    simp_rw [hYg, charFun_gaussianReal, ← Complex.exp_sum]
    congr 1
    push_cast
    simp [Finset.sum_neg_distrib, Finset.sum_div, neg_div]
  have hsum_sq : (∑ i : Fin m, a i ^ 2) + (∑ j : Fin n, b j ^ 2) = 1 := by
    have hnorm : ‖(u : EuclideanSpace ℝ (Fin (m + n)))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp u.2, one_pow]
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_add] at hnorm
    simpa [a, b, Real.norm_eq_abs, sq_abs] using hnorm
  change charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω)) a *
      charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω)) b =
    ((Real.exp (-1 / 2) : ℝ) : ℂ)
  rw [hcfX, hcfY, ← Complex.exp_add, Complex.ofReal_exp]
  congr 1
  have hsumC : ((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ) + ((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ) = 1 := by
    exact_mod_cast hsum_sq
  calc -((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ) / 2 + -((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ) / 2
      = -(((∑ i : Fin m, a i ^ 2 : ℝ) : ℂ) + ((∑ j : Fin n, b j ^ 2 : ℝ) : ℂ)) / 2 := by ring
    _ = -1 / 2 := by rw [hsumC]
    _ = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring

/-- **Sharp spherical $L^2$ upper bound**: for any random vectors `X` and `Y`,
`∫_{S_{m+n}} ‖φ_X(a) φ_Y(b) - exp(-1 / 2)‖^2 dS_{m+n}` is bounded above by
`(1 + exp(-1 / 2))^2 |S_{m+n}|`. -/
theorem sphere_charFun_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m n : ℕ} {X : Fin m → Ω → ℝ} {Y : Fin n → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hY : ∀ j, Measurable (Y j)) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1,
        ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
            (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
          charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
            (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
          ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
        ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere) ≤
      (1 + Real.exp (-1 / 2)) ^ 2 *
        ((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere).real Set.univ := by
  have hmX : IsProbabilityMeasure (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((MeasurableEquiv.toLp 2 (Fin m → ℝ)).measurable.comp
        (measurable_pi_iff.mpr hX)).aemeasurable).mpr inferInstance
  have hmY : IsProbabilityMeasure (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω)) :=
    (Measure.isProbabilityMeasure_map_iff
      ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).measurable.comp
        (measurable_pi_iff.mpr hY)).aemeasurable).mpr inferInstance
  have hle : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1,
      ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
          (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
        charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
          (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
        ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2 ≤
        (1 + Real.exp (-1 / 2)) ^ 2 := by
    intro u
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    gcongr
    nlinarith [norm_charFun_le_one
      (μ := P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
      (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)),
      norm_charFun_le_one
      (μ := P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
      (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)),
      norm_nonneg (charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
        (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)))]
  calc ∫ u : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1,
          ‖charFun (P.map (fun ω ↦ WithLp.toLp 2 fun i ↦ X i ω))
              (WithLp.toLp 2 fun i ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.castAdd n i)) *
            charFun (P.map (fun ω ↦ WithLp.toLp 2 fun j ↦ Y j ω))
              (WithLp.toLp 2 fun j ↦ (u : EuclideanSpace ℝ (Fin (m + n))) (Fin.natAdd m j)) -
            ((Real.exp (-1 / 2) : ℝ) : ℂ)‖ ^ 2
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere)
      ≤ ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin (m + n))) 1, (1 + Real.exp (-1 / 2)) ^ 2
          ∂((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere) :=
        integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (integrable_const _) (Eventually.of_forall hle)
    _ = (1 + Real.exp (-1 / 2)) ^ 2 *
          ((volume : Measure (EuclideanSpace ℝ (Fin (m + n)))).toSphere).real Set.univ := by
        rw [integral_const, smul_eq_mul, mul_comm]

private lemma charFun_map_sum_pi_gaussianReal (d : ℕ) (c : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    charFun ((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun v ↦ ∑ k, c k * v k)) t =
      Complex.exp (-((t : ℂ) ^ 2 * ((‖c‖ ^ 2 : ℝ) : ℂ)) / 2) := by
  let μ : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have hm_eval : ∀ k : Fin d, Measurable (fun v : Fin d → ℝ ↦ c k * v k) := fun k ↦
    measurable_const.mul (measurable_pi_apply k)
  have hind : iIndepFun (fun k (v : Fin d → ℝ) ↦ c k * v k) μ :=
    (iIndepFun_pi (X := fun _ ↦ id) (fun _ ↦ aemeasurable_id)).comp
      (fun k x ↦ c k * x) (fun _ ↦ measurable_const.mul measurable_id)
  have hcf := congrFun (hind.charFun_map_fun_sum_eq_prod (fun k ↦ (hm_eval k).aemeasurable)) t
  have hterm : ∀ k : Fin d,
      charFun (μ.map (fun v : Fin d → ℝ ↦ c k * v k)) t =
        Complex.exp (-((t : ℂ) * (c k : ℂ)) ^ 2 / 2) := fun k ↦ by
    have hev : (μ.map fun v : Fin d → ℝ ↦ v k) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) k).map_eq
    rw [charFun_map_mul_comp (measurable_pi_apply k).aemeasurable (c k) t, hev,
      charFun_gaussianReal]
    congr 1
    push_cast
    ring
  rw [hcf, Finset.prod_apply]
  simp_rw [hterm, ← Complex.exp_sum]
  congr 1
  have hnorm : ∑ k : Fin d, c k ^ 2 = ‖c‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs, sq_abs]
  have hnormC : ((∑ k : Fin d, c k ^ 2 : ℝ) : ℂ) = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    exact_mod_cast hnorm
  have hsum : ∑ k : Fin d, -((t : ℂ) * (c k : ℂ)) ^ 2 / 2 =
      -((t : ℂ) ^ 2 * ((∑ k : Fin d, c k ^ 2 : ℝ) : ℂ)) / 2 := by
    calc ∑ k : Fin d, -((t : ℂ) * (c k : ℂ)) ^ 2 / 2
        = (∑ k : Fin d, -((t : ℂ) ^ 2 * (c k : ℂ) ^ 2)) / 2 := by
          simp_rw [mul_pow, ← Finset.sum_div]
      _ = -((t : ℂ) ^ 2 * ∑ k : Fin d, (c k : ℂ) ^ 2) / 2 := by
          rw [Finset.sum_neg_distrib, ← Finset.mul_sum]
      _ = -((t : ℂ) ^ 2 * ((∑ k : Fin d, c k ^ 2 : ℝ) : ℂ)) / 2 := by
          push_cast; rfl
  rw [hsum, hnormC]

private lemma charFun_map_add_gaussianReal_prod {d : ℕ} (c : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    charFun (((Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).prod (gaussianReal 0 1)).map
        (fun p : (Fin d → ℝ) × ℝ ↦ (∑ k, c k * p.1 k) + p.2)) t =
      Complex.exp (-((t : ℂ) ^ 2 * ((‖c‖ ^ 2 + 1 : ℝ) : ℂ)) / 2) := by
  let μd : Measure (Fin d → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let ν : Measure ((Fin d → ℝ) × ℝ) := μd.prod (gaussianReal 0 1)
  have hm1 : Measurable (fun p : (Fin d → ℝ) × ℝ ↦ ∑ k, c k * p.1 k) :=
    Finset.measurable_sum _ fun k _ ↦
      measurable_const.mul ((measurable_pi_apply k).comp measurable_fst)
  have hm0 : Measurable (fun v : Fin d → ℝ ↦ ∑ k, c k * v k) :=
    Finset.measurable_sum _ fun k _ ↦ measurable_const.mul (measurable_pi_apply k)
  have hind : IndepFun (fun p : (Fin d → ℝ) × ℝ ↦ ∑ k, c k * p.1 k) Prod.snd ν :=
    (indepFun_prod measurable_id measurable_id).comp hm0 measurable_id
  rw [hind.charFun_map_fun_add_eq_mul hm1.aemeasurable measurable_snd.aemeasurable, Pi.mul_apply]
  have hleft : ν.map (fun p : (Fin d → ℝ) × ℝ ↦ ∑ k, c k * p.1 k) =
      μd.map (fun v : Fin d → ℝ ↦ ∑ k, c k * v k) := by
    change ν.map ((fun v : Fin d → ℝ ↦ ∑ k, c k * v k) ∘ Prod.fst) = _
    rw [← Measure.map_map hm0 measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
  have hright : ν.map Prod.snd = gaussianReal 0 1 := by
    rw [Measure.map_snd_prod, measure_univ, one_smul]
  rw [hleft, hright, charFun_map_sum_pi_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- **Joint intended-domain non-vacuity witness** for `ejsmont_normal_characterization`,
`sphere_constant_law_iff_iid_stdNormal`, and `sphere_charFun_integral_eq_zero_of_iid_stdNormal`:
for any dimensions `m` and `n`, there exist a probability space `Ω`, a probability measure `P`,
i.i.d. standard normal coordinates `X : Fin m → Ω → ℝ` and `Y : Fin n → Ω → ℝ`, and independent
standard normal nuisance variables `A, B : Ω → ℝ` jointly satisfying all hypotheses of the
characterization theorems. -/
theorem exists_witness_normal_characterization (m n : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (X : Fin m → Ω → ℝ) (Y : Fin n → Ω → ℝ) (A B : Ω → ℝ),
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      Measurable A ∧ Measurable B ∧
      IndepFun (fun ω ↦ (fun i ↦ X i ω, A ω)) (fun ω ↦ (fun j ↦ Y j ω, B ω)) P ∧
      (∀ i (c : ℝ), ¬ (X i =ᵐ[P] fun _ ↦ c)) ∧
      (∀ j (c : ℝ), ¬ (Y j =ᵐ[P] fun _ ↦ c)) ∧
      (∀ i, ∫ ω, X i ω ^ 2 ∂P = 1) ∧
      (∀ j, ∫ ω, Y j ω ^ 2 ∂P = 1) ∧
      (∀ (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)),
        ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 →
          P.map (fun ω ↦ (∑ i, a₁ i * X i ω) + (∑ j, b₁ j * Y j ω) + A ω + B ω) =
          P.map (fun ω ↦ (∑ i, a₂ i * X i ω) + (∑ j, b₂ j * Y j ω) + A ω + B ω)) := by
  let μm : Measure (Fin m → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μn : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  let μ₁ : Measure ((Fin m → ℝ) × ℝ) := μm.prod (gaussianReal 0 1)
  let μ₂ : Measure ((Fin n → ℝ) × ℝ) := μn.prod (gaussianReal 0 1)
  let P : Measure (((Fin m → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) := μ₁.prod μ₂
  let X : Fin m → (((Fin m → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) → ℝ := fun i ω ↦ ω.1.1 i
  let Y : Fin n → (((Fin m → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) → ℝ := fun j ω ↦ ω.2.1 j
  let A : (((Fin m → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) → ℝ := fun ω ↦ ω.1.2
  let B : (((Fin m → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ)) → ℝ := fun ω ↦ ω.2.2
  have hXm : ∀ i, Measurable (X i) := fun i ↦
    (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)
  have hYm : ∀ j, Measurable (Y j) := fun j ↦
    (measurable_pi_apply j).comp (measurable_fst.comp measurable_snd)
  have hAm : Measurable A := measurable_snd.comp measurable_fst
  have hBm : Measurable B := measurable_snd.comp measurable_snd
  have hXY : IndepFun (fun ω ↦ (fun i ↦ X i ω, A ω)) (fun ω ↦ (fun j ↦ Y j ω, B ω)) P := by
    have hprod : IndepFun Prod.fst Prod.snd P := indepFun_prod measurable_id measurable_id
    simpa [X, Y, A, B] using hprod
  have hmapX : ∀ i, P.map (X i) = gaussianReal 0 1 := fun i ↦ by
    have h1 : P.map Prod.fst = μ₁ := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h2 : μ₁.map Prod.fst = μm := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h3 : μm.map (fun v : Fin m → ℝ ↦ v i) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin m ↦ gaussianReal 0 1) i).map_eq
    have hcomp : X i = (fun v : Fin m → ℝ ↦ v i) ∘ Prod.fst ∘ Prod.fst := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply i) (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst, h1, h2, h3]
  have hmapY : ∀ j, P.map (Y j) = gaussianReal 0 1 := fun j ↦ by
    have h1 : P.map Prod.snd = μ₂ := by rw [Measure.map_snd_prod, measure_univ, one_smul]
    have h2 : μ₂.map Prod.fst = μn := by rw [Measure.map_fst_prod, measure_univ, one_smul]
    have h3 : μn.map (fun v : Fin n → ℝ ↦ v j) = gaussianReal 0 1 :=
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) j).map_eq
    have hcomp : Y j = (fun v : Fin n → ℝ ↦ v j) ∘ Prod.fst ∘ Prod.snd := rfl
    rw [hcomp, ← Measure.map_map (measurable_pi_apply j) (measurable_fst.comp measurable_snd),
      ← Measure.map_map measurable_fst measurable_snd, h1, h2, h3]
  have hX_nondeg : ∀ i (c : ℝ), ¬ (X i =ᵐ[P] fun _ ↦ c) := fun i c h ↦
    not_ae_eq_const_gaussianReal_of_pos 0 one_pos c
      ((ae_eq_const_iff_map_eq_dirac measurable_id.aemeasurable c).mpr (by
        rw [Measure.map_id, ← hmapX i]
        exact (ae_eq_const_iff_map_eq_dirac (hXm i).aemeasurable c).mp h))
  have hY_nondeg : ∀ j (c : ℝ), ¬ (Y j =ᵐ[P] fun _ ↦ c) := fun j c h ↦
    not_ae_eq_const_gaussianReal_of_pos 0 one_pos c
      ((ae_eq_const_iff_map_eq_dirac measurable_id.aemeasurable c).mpr (by
        rw [Measure.map_id, ← hmapY j]
        exact (ae_eq_const_iff_map_eq_dirac (hYm j).aemeasurable c).mp h))
  have hX2 : ∀ i, ∫ ω, X i ω ^ 2 ∂P = 1 := fun i ↦ by
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) (hXm i).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable,
      hmapX i, integral_sq_gaussianReal_zero]
    simp
  have hY2 : ∀ j, ∫ ω, Y j ω ^ 2 ∂P = 1 := fun j ↦ by
    rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) (hYm j).aemeasurable
        (measurable_id.pow_const 2).aestronglyMeasurable,
      hmapY j, integral_sq_gaussianReal_zero]
    simp
  have hdist : ∀ (a₁ a₂ : EuclideanSpace ℝ (Fin m)) (b₁ b₂ : EuclideanSpace ℝ (Fin n)),
      ‖a₁‖ ^ 2 + ‖b₁‖ ^ 2 = ‖a₂‖ ^ 2 + ‖b₂‖ ^ 2 →
        P.map (fun ω ↦ (∑ i, a₁ i * X i ω) + (∑ j, b₁ j * Y j ω) + A ω + B ω) =
        P.map (fun ω ↦ (∑ i, a₂ i * X i ω) + (∑ j, b₂ j * Y j ω) + A ω + B ω) := by
    intro a₁ a₂ b₁ b₂ hnorm
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hcf : ∀ (a : EuclideanSpace ℝ (Fin m)) (b : EuclideanSpace ℝ (Fin n)),
        charFun (P.map (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω) + A ω + B ω)) t =
          Complex.exp (-((t : ℂ) ^ 2 * ((‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 : ℝ) : ℂ)) / 2) := by
      intro a b
      let f₁ : (Fin m → ℝ) × ℝ → ℝ := fun p ↦ (∑ i, a i * p.1 i) + p.2
      let f₂ : (Fin n → ℝ) × ℝ → ℝ := fun q ↦ (∑ j, b j * q.1 j) + q.2
      have hf₁m : Measurable f₁ :=
        (Finset.measurable_sum _ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp measurable_fst)).add measurable_snd
      have hf₂m : Measurable f₂ :=
        (Finset.measurable_sum _ fun j _ ↦
          measurable_const.mul ((measurable_pi_apply j).comp measurable_fst)).add measurable_snd
      have hf₁fst : Measurable (fun ω : ((Fin m → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ f₁ ω.1) :=
        hf₁m.comp measurable_fst
      have hf₂snd : Measurable (fun ω : ((Fin m → ℝ) × ℝ) × ((Fin n → ℝ) × ℝ) ↦ f₂ ω.2) :=
        hf₂m.comp measurable_snd
      have hindep12 : IndepFun (fun ω ↦ f₁ ω.1) (fun ω ↦ f₂ ω.2) P :=
        (indepFun_prod measurable_id measurable_id).comp hf₁m hf₂m
      have hsum_eq : (fun ω ↦ (∑ i, a i * X i ω) + (∑ j, b j * Y j ω) + A ω + B ω) =
          fun ω ↦ f₁ ω.1 + f₂ ω.2 := by
        ext ω; dsimp only [f₁, f₂, X, Y, A, B]; ring
      rw [hsum_eq, hindep12.charFun_map_fun_add_eq_mul hf₁fst.aemeasurable hf₂snd.aemeasurable,
        Pi.mul_apply]
      have hm_f1 : P.map (fun ω ↦ f₁ ω.1) = μ₁.map f₁ := by
        change P.map (f₁ ∘ Prod.fst) = μ₁.map f₁
        rw [← Measure.map_map hf₁m measurable_fst, Measure.map_fst_prod, measure_univ, one_smul]
      have hm_f2 : P.map (fun ω ↦ f₂ ω.2) = μ₂.map f₂ := by
        change P.map (f₂ ∘ Prod.snd) = μ₂.map f₂
        rw [← Measure.map_map hf₂m measurable_snd, Measure.map_snd_prod, measure_univ, one_smul]
      rw [hm_f1, hm_f2, charFun_map_add_gaussianReal_prod, charFun_map_add_gaussianReal_prod,
        ← Complex.exp_add]
      congr 1
      push_cast
      ring
    rw [hcf a₁ b₁, hcf a₂ b₂, hnorm]
  exact ⟨_, inferInstance, P, inferInstance, X, Y, A, B, hXm, hYm, hAm, hBm, hXY,
    hX_nondeg, hY_nondeg, hX2, hY2, hdist⟩

end Characterization

end Papers.arxiv_2107_04845

end
