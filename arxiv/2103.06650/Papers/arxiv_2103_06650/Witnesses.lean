module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laigang Guo, Chun-Ming Yuan, Xiao-Shan Gao,
   "A Generalization of the Concavity of R\'{e}nyi Entropy Power", arXiv:2103.06650 (v1),
   https://arxiv.org/abs/2103.06650, DOI: https://doi.org/10.3390/e23121593. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_06650.Defs
public import Papers.arxiv_2103_06650.QuantifierElimination
public import PaperLib.InformationTheory.Renyi.Barenblatt

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Tactic

/-!
# Multidimensional Non-Savaré–Toscani Fast-Diffusion Barenblatt Witness

Constructs a genuine global `2`-dimensional (`n = 2`), nonlinear (`p = 5 / 6`),
non-Savaré–Toscani (`μ = 1 ≠ 5 / 3 = barenblattMu 2 (5 / 6)`) fast-diffusion Barenblatt
self-similar probability density solution `witnessBarenblatt2D` on `(0, ∞) × ℝ²` and verifies:
1. **`witness2D_isRegular`**: `IsRegularNonlinearHeatSolution 2 (5 / 6) witnessBarenblatt2D`,
   including the exact porous-medium / fast-diffusion PDE `∂_t u = Δ(u^{5/6})`, joint `C^4`
   smoothness on `(0, ∞) × ℝ²`, strict positivity, unit mass conservation, second-order spatial
   integration-by-parts integrability, and local uniform integrable domination of the first and
   second time-score derivatives.
2. **`witness2D_hasFourthOrderJetDecay`**: `HasFourthOrderJetDecay (5 / 6) (witnessBarenblatt2D t)`
   at every time slice `t > 0`.
3. **`witness2D_params`**: `(n, p, μ) = (2, 5 / 6, 1)` lies in Table 1 cell `𝕋(4, 3)`, satisfies
   `phiFormula 2 (5 / 6) 1`, and strictly extends the Savaré–Toscani scaling
   `¬ phi2Cond 2 (5 / 6) 1`.

## Main declarations

- `Papers.arxiv_2103_06650.witnessBarenblattConst`
- `Papers.arxiv_2103_06650.witnessBarenblatt2D`
- `Papers.arxiv_2103_06650.witness2D_isRegular`
- `Papers.arxiv_2103_06650.witness2D_hasFourthOrderJetDecay`
- `Papers.arxiv_2103_06650.witness2D_params`

## Source correspondence

- `arXiv:2103.06650v1`, Section 1 (`\eqref{HeatEqu2}`), Section 2.3 (`Property \ref{lemma4}`),
  Section 2.4, and Section 3.3 (Table 1 cell `𝕋(4, 3)`): intended-domain multidimensional PDE
  witness instantiating `IsRegularNonlinearHeatSolution` and `HasFourthOrderJetDecay`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter InformationTheory InnerProductSpace Laplacian MeasureTheory Real Set
open scoped ContDiff RealInnerProductSpace Topology

namespace Papers.arxiv_2103_06650

section PlanarMajorantAndNormalization

private def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).comp
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).toContinuousLinearEquiv.toContinuousLinearMap

private lemma coordCLM_apply (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    coordCLM i x = x i := rfl

private lemma coordCLM_single (i j : Fin 2) :
    coordCLM i (EuclideanSpace.single j 1) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [coordCLM]

private lemma contDiff_coord (i : Fin 2) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (coordCLM i).contDiff

private lemma continuous_coord (i : Fin 2) :
    Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) :=
  (coordCLM i).continuous

private lemma norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma one_le_one_add_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    1 ≤ 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]

private lemma one_add_norm_sq_pos (x : EuclideanSpace ℝ (Fin 2)) :
    0 < 1 + ‖x‖ ^ 2 := by linarith [sq_nonneg ‖x‖]

private lemma abs_coord_le_rpow_half (i : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    |x i| ≤ (1 + ‖x‖ ^ 2) ^ (1 / 2 : ℝ) := by
  have hsq : |x i| ^ 2 ≤ 1 + ‖x‖ ^ 2 := by
    rw [sq_abs, norm_sq_fin2]
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] <;>
      linarith [sq_nonneg (x 0), sq_nonneg (x 1)]
  rw [← Real.sqrt_eq_rpow]
  exact Real.le_sqrt_of_sq_le hsq

private lemma abs_coord_pow_le (i : Fin 2) (p : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    |(x i) ^ p| ≤ (1 + ‖x‖ ^ 2) ^ ((p : ℝ) / 2) := by
  rw [abs_pow]
  refine (pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le_rpow_half i x) p).trans_eq ?_
  rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (one_add_norm_sq_pos x).le,
    show (1 / 2 : ℝ) * (p : ℝ) = (p : ℝ) / 2 by ring]

private lemma rpow_antitone_of_nonpos {a b r : ℝ} (ha : 0 < a) (hab : a ≤ b) (hr : r ≤ 0) :
    b ^ r ≤ a ^ r := by
  have hb : 0 < b := ha.trans_le hab
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos ha (-r))
    (Real.rpow_le_rpow ha.le hab (neg_nonneg.mpr hr))
  rwa [← Real.rpow_neg hb.le, ← Real.rpow_neg ha.le, neg_neg] at hinv

private def baseMajorant2D (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + (x 0) ^ 2)⁻¹ * (1 + (x 1) ^ 2)⁻¹

private lemma integrable_baseMajorant2D : Integrable baseMajorant2D volume := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  have hpi : Integrable (fun y : Fin 2 → ℝ ↦ ∏ i : Fin 2, (1 + (y i) ^ 2)⁻¹) volume :=
    Integrable.fintype_prod (f := fun _ : Fin 2 ↦ fun s : ℝ ↦ (1 + s ^ 2)⁻¹)
      (fun _ ↦ integrable_inv_one_add_sq)
  exact ((hmp.integrable_comp_emb e.measurableEmbedding).mpr hpi).congr
    (ae_of_all _ fun x ↦ by simp [Function.comp_apply, Fin.prod_univ_two, baseMajorant2D, e]; ring)

private lemma rpow_one_add_norm_sq_le_baseMajorant2D {q : ℝ} (hq : q ≤ -2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (1 + ‖x‖ ^ 2) ^ q ≤ baseMajorant2D x := by
  have h1 := Real.rpow_le_rpow_of_exponent_le (one_le_one_add_norm_sq x) hq
  have h2 : (1 + ‖x‖ ^ 2) ^ (-2 : ℝ) = ((1 + ‖x‖ ^ 2) ^ 2)⁻¹ := by
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (one_add_norm_sq_pos x).le, Real.rpow_natCast]
  have hprod_le : (1 + (x 0) ^ 2) * (1 + (x 1) ^ 2) ≤ (1 + ‖x‖ ^ 2) ^ 2 := by
    rw [norm_sq_fin2]
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), mul_nonneg (sq_nonneg (x 0)) (sq_nonneg (x 1))]
  exact h1.trans (h2.trans_le ((inv_anti₀ (mul_pos (by positivity) (by positivity)) hprod_le)
    |>.trans_eq (by rw [baseMajorant2D, mul_inv])))

private lemma integrable_of_abs_le_rpow {g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hg_cont : Continuous g) {M q : ℝ} (hM : 0 ≤ M) (hq : q ≤ -2)
    (hbound : ∀ x, |g x| ≤ M * (1 + ‖x‖ ^ 2) ^ q) :
    Integrable g volume := by
  refine (integrable_baseMajorant2D.const_mul M).mono' hg_cont.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (hbound x).trans
    (mul_le_mul_of_nonneg_left (rpow_one_add_norm_sq_le_baseMajorant2D hq x) hM)

private lemma barenblattMu_two_five_sixths : barenblattMu 2 (5 / 6) = 5 / 3 := by
  rw [barenblattMu_def]; norm_num

private lemma barenblattLambda_two_five_sixths : barenblattLambda 2 (5 / 6) = -3 / 50 := by
  rw [barenblattLambda_of_ne (by rw [barenblattMu_two_five_sixths]; norm_num) (by norm_num),
    barenblattMu_two_five_sixths]
  norm_num

private lemma barenblattProfile_five_sixths {C : ℝ} (hC : 0 < C)
    (x : EuclideanSpace ℝ (Fin 2)) :
    barenblattProfile (5 / 6) C x = (C + (3 / 50 : ℝ) * ‖x‖ ^ 2) ^ (-6 : ℝ) := by
  rw [barenblattProfile_of_ne_one (by norm_num), finrank_euclideanSpace_fin,
    barenblattLambda_two_five_sixths]
  have hpos : 0 < C - (-3 / 50 : ℝ) * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  rw [max_eq_left hpos.le,
    show C - (-3 / 50 : ℝ) * ‖x‖ ^ 2 = C + (3 / 50 : ℝ) * ‖x‖ ^ 2 by ring,
    show (1 / ((5 / 6 : ℝ) - 1)) = -6 by norm_num]

private lemma continuous_barenblattProfile_five_sixths {C : ℝ} (hC : 0 < C) :
    Continuous (barenblattProfile (5 / 6) C : EuclideanSpace ℝ (Fin 2) → ℝ) :=
  continuous_barenblattProfile <| Or.inr ⟨by norm_num, by norm_num, by
    rw [finrank_euclideanSpace_fin, barenblattMu_two_five_sixths]; norm_num, hC⟩

private lemma integrable_barenblattProfile_one :
    Integrable (barenblattProfile (5 / 6) 1 : EuclideanSpace ℝ (Fin 2) → ℝ) volume := by
  refine integrable_of_abs_le_rpow (continuous_barenblattProfile_five_sixths one_pos)
    (M := (3 / 50 : ℝ) ^ (-6 : ℝ)) (q := -6) (by positivity) (by norm_num) fun x ↦ ?_
  rw [abs_of_nonneg (barenblattProfile_nonneg _ _ _), barenblattProfile_five_sixths one_pos]
  have hlow : (3 / 50 : ℝ) * (1 + ‖x‖ ^ 2) ≤ 1 + (3 / 50 : ℝ) * ‖x‖ ^ 2 := by
    nlinarith [sq_nonneg ‖x‖]
  exact (rpow_antitone_of_nonpos (mul_pos (by norm_num) (one_add_norm_sq_pos x)) hlow
    (by norm_num)).trans_eq (Real.mul_rpow (by norm_num) (one_add_norm_sq_pos x).le)

private lemma integral_barenblattProfile_one_pos :
    0 < ∫ x : EuclideanSpace ℝ (Fin 2), barenblattProfile (5 / 6) 1 x := by
  refine (integral_pos_iff_support_of_nonneg (barenblattProfile_nonneg _ _)
    integrable_barenblattProfile_one).2 ?_
  have h0 : 0 < barenblattProfile (5 / 6) 1 (0 : EuclideanSpace ℝ (Fin 2)) := by
    rw [barenblattProfile_five_sixths one_pos]; positivity
  exact (isOpen_ne_fun (continuous_barenblattProfile_five_sixths one_pos) continuous_const)
    |>.measure_pos volume ⟨0, h0.ne'⟩

/-- Normalization constant `C₀ > 0` making `barenblattProfile (5 / 6) C₀` a unit-mass probability
density on `EuclideanSpace ℝ (Fin 2)`. -/
def witnessBarenblattConst : ℝ :=
  (∫ x : EuclideanSpace ℝ (Fin 2), barenblattProfile (5 / 6) 1 x) ^ (1 / 5 : ℝ)

theorem witnessBarenblattConst_def :
    witnessBarenblattConst =
      (∫ x : EuclideanSpace ℝ (Fin 2), barenblattProfile (5 / 6) 1 x) ^ (1 / 5 : ℝ) := by rfl

private lemma witnessBarenblattConst_pos : 0 < witnessBarenblattConst :=
  witnessBarenblattConst_def ▸ Real.rpow_pos_of_pos integral_barenblattProfile_one_pos _

private lemma barenblattProfile_five_sixths_scale {C : ℝ} (hC : 0 < C)
    (x : EuclideanSpace ℝ (Fin 2)) :
    barenblattProfile (5 / 6) C x =
      C ^ (-5 : ℝ) * dilateDensity (C ^ (-1 / 2 : ℝ)) (barenblattProfile (5 / 6) 1) x := by
  set s : ℝ := C ^ (-1 / 2 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hC _
  have hs2 : s ^ (2 : ℕ) = C⁻¹ := by
    rw [← Real.rpow_natCast s 2, ← Real.rpow_mul hC.le,
      show (-1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [dilateDensity_of_pos hs, finrank_euclideanSpace_fin, hs2,
    barenblattProfile_five_sixths hC, barenblattProfile_five_sixths one_pos,
    norm_smul, Real.norm_of_nonneg hs.le, mul_pow, hs2, ← mul_assoc,
    show C ^ (-5 : ℝ) * C⁻¹ = C ^ (-6 : ℝ) by
      rw [← Real.rpow_neg_one C, ← Real.rpow_add hC, show (-5 : ℝ) + -1 = -6 by norm_num],
    ← Real.mul_rpow hC.le (by positivity),
    show C + (3 / 50 : ℝ) * ‖x‖ ^ 2 = C * (1 + (3 / 50 : ℝ) * (C⁻¹ * ‖x‖ ^ 2)) by
      field_simp [hC.ne']]

private lemma isProbabilityDensity_profile_witnessConst :
    IsProbabilityDensity
      (barenblattProfile (5 / 6) witnessBarenblattConst : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  set C0 := witnessBarenblattConst
  have hC0 : 0 < C0 := witnessBarenblattConst_pos
  set s : ℝ := C0 ^ (-1 / 2 : ℝ)
  have hs : 0 < s := Real.rpow_pos_of_pos hC0 _
  have hscale : (barenblattProfile (5 / 6) C0 : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun x ↦ C0 ^ (-5 : ℝ) * dilateDensity s (barenblattProfile (5 / 6) 1) x :=
    funext (barenblattProfile_five_sixths_scale hC0)
  have hdil_int :
      Integrable (dilateDensity s (barenblattProfile (5 / 6) 1) :
        EuclideanSpace ℝ (Fin 2) → ℝ) volume :=
    ((integrable_barenblattProfile_one.comp_smul hs.ne').const_mul
      (|s| ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))).congr
      (ae_of_all _ fun x ↦ by simp [hs.ne'])
  rw [isProbabilityDensity_iff]
  refine ⟨barenblattProfile_nonneg _ _, hscale ▸ hdil_int.const_mul _, ?_⟩
  rw [hscale, integral_const_mul, integral_dilateDensity hs.ne']
  set m1 : ℝ := ∫ x : EuclideanSpace ℝ (Fin 2), barenblattProfile (5 / 6) 1 x
  have hm1 : 0 < m1 := integral_barenblattProfile_one_pos
  have hc0_pow : C0 ^ (-5 : ℝ) = m1⁻¹ := by
    rw [show C0 = witnessBarenblattConst from rfl, witnessBarenblattConst_def,
      ← Real.rpow_mul hm1.le, show (1 / 5 : ℝ) * (-5 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hc0_pow, inv_mul_cancel₀ hm1.ne']

/-- Global fast-diffusion Barenblatt self-similar probability density solution on
`EuclideanSpace ℝ (Fin 2)` with exponent `p = 5 / 6`. -/
def witnessBarenblatt2D (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  barenblattSolution (5 / 6) witnessBarenblattConst t x

theorem witnessBarenblatt2D_def (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessBarenblatt2D t x = barenblattSolution (5 / 6) witnessBarenblattConst t x := by rfl

private lemma isProbabilityDensity_witnessBarenblatt2D {t : ℝ} (ht : 0 < t) :
    IsProbabilityDensity (witnessBarenblatt2D t) := by
  rw [funext (witnessBarenblatt2D_def t)]
  exact isProbabilityDensity_barenblattSolution ht
    (by rw [finrank_euclideanSpace_fin, barenblattMu_two_five_sixths]; norm_num)
    isProbabilityDensity_profile_witnessConst

end PlanarMajorantAndNormalization

section QuadraticRepresentationAndCalculus

private def witnessQuad (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  witnessBarenblattConst * t ^ (1 / 5 : ℝ) + (3 / 50 : ℝ) * t⁻¹ * ‖x‖ ^ 2

private lemma witnessQuad_pos {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    0 < witnessQuad t x := by
  rw [witnessQuad]
  have h1 := mul_pos witnessBarenblattConst_pos (Real.rpow_pos_of_pos ht (1 / 5 : ℝ))
  have h2 : 0 ≤ (3 / 50 : ℝ) * t⁻¹ * ‖x‖ ^ 2 := by positivity
  linarith

private lemma witnessQuad_ge_min (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    min (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹) * (1 + ‖x‖ ^ 2) ≤
      witnessQuad t x := by
  set c := min (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹)
  have hc1 : c ≤ witnessBarenblattConst * t ^ (1 / 5 : ℝ) := min_le_left _ _
  have hc2 : c ≤ (3 / 50 : ℝ) * t⁻¹ := min_le_right _ _
  rw [witnessQuad]
  nlinarith [sq_nonneg ‖x‖]

private lemma witnessQuad_le_max (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    witnessQuad t x ≤
      max (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹) * (1 + ‖x‖ ^ 2) := by
  set M := max (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹)
  have hM1 : witnessBarenblattConst * t ^ (1 / 5 : ℝ) ≤ M := le_max_left _ _
  have hM2 : (3 / 50 : ℝ) * t⁻¹ ≤ M := le_max_right _ _
  rw [witnessQuad]
  nlinarith [sq_nonneg ‖x‖]

private lemma witnessBarenblatt2D_eq_quad_rpow {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    witnessBarenblatt2D t x = (witnessQuad t x) ^ (-6 : ℝ) := by
  have hmu_ne : barenblattMu (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) (5 / 6) ≠ 0 := by
    rw [finrank_euclideanSpace_fin, barenblattMu_two_five_sixths]; norm_num
  rw [witnessBarenblatt2D_def, barenblattSolution_apply ht hmu_ne,
    finrank_euclideanSpace_fin, barenblattMu_two_five_sixths,
    barenblattProfile_five_sixths witnessBarenblattConst_pos]
  have ht1 : -(((2 : ℕ) : ℝ) / (5 / 3)) = (-6 / 5 : ℝ) := by norm_num
  have ht2 : -(1 / (5 / 3 : ℝ)) = (-3 / 5 : ℝ) := by norm_num
  rw [ht1, ht2, norm_smul, Real.norm_of_nonneg (Real.rpow_pos_of_pos ht _).le, mul_pow,
    ← Real.rpow_natCast (t ^ (-3 / 5 : ℝ)) 2, ← Real.rpow_mul ht.le,
    show (-3 / 5 : ℝ) * ((2 : ℕ) : ℝ) = -6 / 5 by norm_num]
  have ht65 : t ^ (-6 / 5 : ℝ) = (t ^ (1 / 5 : ℝ)) ^ (-6 : ℝ) := by
    rw [← Real.rpow_mul ht.le, show (1 / 5 : ℝ) * (-6 : ℝ) = -6 / 5 by norm_num]
  conv_lhs => rw [ht65]
  rw [← Real.mul_rpow (Real.rpow_pos_of_pos ht _).le
    (add_nonneg witnessBarenblattConst_pos.le (by positivity))]
  have hprod : t ^ (1 / 5 : ℝ) * t ^ (-6 / 5 : ℝ) = t⁻¹ := by
    rw [← Real.rpow_add ht, show (1 / 5 : ℝ) + (-6 / 5 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  have hbase :
      t ^ (1 / 5 : ℝ) *
          (witnessBarenblattConst + (3 / 50 : ℝ) * ((t ^ (1 / 5 : ℝ)) ^ (-6 : ℝ) * ‖x‖ ^ 2)) =
        witnessQuad t x := by
    rw [← ht65, witnessQuad]
    linear_combination (3 / 50 : ℝ) * ‖x‖ ^ 2 * hprod
  rw [hbase]

private lemma witnessBarenblatt2D_rpow_five_sixths {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (witnessBarenblatt2D t x) ^ (5 / 6 : ℝ) = (witnessQuad t x) ^ (-5 : ℝ) := by
  rw [witnessBarenblatt2D_eq_quad_rpow ht, ← Real.rpow_mul (witnessQuad_pos ht x).le,
    show (-6 : ℝ) * (5 / 6 : ℝ) = -5 by norm_num]

private lemma witnessBarenblatt2D_rpow_sub_one {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (witnessBarenblatt2D t x) ^ ((5 / 6 : ℝ) - 1) = witnessQuad t x := by
  rw [witnessBarenblatt2D_eq_quad_rpow ht, ← Real.rpow_mul (witnessQuad_pos ht x).le,
    show (-6 : ℝ) * ((5 / 6 : ℝ) - 1) = 1 by norm_num, Real.rpow_one]

private lemma contDiffAt_rpow_of_pos {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {g : X → ℝ} {x : X} {k : WithTop ℕ∞} (hg : ContDiffAt ℝ k g x) (hg_pos : 0 < g x)
    (r : ℝ) :
    ContDiffAt ℝ k (fun y ↦ (g y) ^ r) x := by
  have hev : (fun y ↦ (g y) ^ r) =ᶠ[𝓝 x] fun y ↦ Real.exp (Real.log (g y) * r) := by
    filter_upwards [hg.continuousAt.tendsto.eventually (lt_mem_nhds hg_pos)] with y hy
    exact Real.rpow_def_of_pos hy r
  exact (Real.contDiff_exp.contDiffAt.comp x
    (((Real.contDiffAt_log.mpr hg_pos.ne').comp x hg).mul contDiffAt_const)).congr_of_eventuallyEq
      hev

private lemma contDiff_witnessQuad (t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (witnessQuad t) := by
  rw [show witnessQuad t = fun x ↦ witnessBarenblattConst * t ^ (1 / 5 : ℝ) +
      (3 / 50 : ℝ) * t⁻¹ * ((x 0) ^ 2 + (x 1) ^ 2) from
    funext fun x ↦ by rw [witnessQuad, norm_sq_fin2]]
  exact contDiff_const.add
    (contDiff_const.mul (((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)))

private lemma contDiff_witnessQuad_rpow {t : ℝ} (ht : 0 < t) (r : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x ↦ (witnessQuad t x) ^ r) :=
  contDiff_iff_contDiffAt.mpr fun x ↦
    contDiffAt_rpow_of_pos (contDiff_witnessQuad t).contDiffAt (witnessQuad_pos ht x) r

private lemma contDiffOn_witnessBarenblatt2D :
    ContDiffOn ℝ 4 (Function.uncurry witnessBarenblatt2D) (Ioi (0 : ℝ) ×ˢ univ) := by
  refine ContDiffOn.congr (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (witnessQuad p.1 p.2) ^ (-6 : ℝ)) ?_ fun p hp ↦
    witnessBarenblatt2D_eq_quad_rpow hp.1 p.2
  rw [(isOpen_Ioi.prod isOpen_univ).contDiffOn_iff]
  intro p hp
  have ht15 : ContDiffAt ℝ 4 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.1 ^ (1 / 5 : ℝ)) p :=
    contDiffAt_rpow_of_pos contDiff_fst.contDiffAt hp.1 (1 / 5 : ℝ)
  have htinv : ContDiffAt ℝ 4 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ q.1⁻¹) p :=
    contDiff_fst.contDiffAt.inv hp.1.ne'
  have hnorm2 : ContDiffAt ℝ 4 (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖q.2‖ ^ 2) p := by
    rw [show (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ‖q.2‖ ^ 2) =
        fun q ↦ (q.2 0) ^ 2 + (q.2 1) ^ 2 from funext fun q ↦ norm_sq_fin2 q.2]
    exact (((((contDiff_coord 0).comp contDiff_snd).pow 2).add
      (((contDiff_coord 1).comp contDiff_snd).pow 2)) : ContDiff ℝ 4 _).contDiffAt
  exact contDiffAt_rpow_of_pos
    ((contDiffAt_const.mul ht15).add ((contDiffAt_const.mul htinv).mul hnorm2))
    (witnessQuad_pos hp.1 p.2) (-6 : ℝ)

private lemma hasFDerivAt_witnessQuad (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (witnessQuad t) (((3 / 25 : ℝ) * t⁻¹) • innerSL ℝ x) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • innerSL ℝ x) x :=
    (hasStrictFDerivAt_norm_sq x).hasFDerivAt.congr_fderiv (by rw [two_smul, ← two_smul ℝ])
  refine ((hnorm.const_mul ((3 / 50 : ℝ) * t⁻¹)).const_add
      (witnessBarenblattConst * t ^ (1 / 5 : ℝ))).congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma hasFDerivAt_witnessQuad_rpow {t : ℝ} (ht : 0 < t) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun y ↦ (witnessQuad t y) ^ r)
      ((r * (3 / 25 : ℝ) * t⁻¹ * (witnessQuad t x) ^ (r - 1)) • innerSL ℝ x) x := by
  refine ((hasFDerivAt_witnessQuad t x).rpow_const (Or.inl (witnessQuad_pos ht x).ne'))
    |>.congr_fderiv ?_
  ext v; simp only [smul_apply, smul_eq_mul]; ring

private lemma fderiv_witnessQuad_rpow_single {t : ℝ} (ht : 0 < t) (r : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ (witnessQuad t y) ^ r) x (EuclideanSpace.single i 1) =
      r * (3 / 25 : ℝ) * t⁻¹ * x i * (witnessQuad t x) ^ (r - 1) := by
  rw [(hasFDerivAt_witnessQuad_rpow ht r x).fderiv]
  simp only [smul_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, smul_eq_mul]
  ring

private lemma fderiv_fderiv_witnessQuad_rpow_single {t : ℝ} (ht : 0 < t) (r : ℝ) (i : Fin 2)
    (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ
        (fun y ↦ fderiv ℝ (fun z ↦ (witnessQuad t z) ^ r) y (EuclideanSpace.single i 1))
        x (EuclideanSpace.single i 1) =
      r * (3 / 25 : ℝ) * t⁻¹ * (witnessQuad t x) ^ (r - 1) +
        r * (r - 1) * (9 / 625 : ℝ) * (t⁻¹) ^ 2 * (x i) ^ 2 *
          (witnessQuad t x) ^ (r - 2) := by
  let hd := (((coordCLM i).hasFDerivAt (x := x)).mul
    (hasFDerivAt_witnessQuad_rpow ht (r - 1) x)).const_mul (r * (3 / 25 : ℝ) * t⁻¹)
  have hfun :
      (fun y ↦ fderiv ℝ (fun z ↦ (witnessQuad t z) ^ r) y (EuclideanSpace.single i 1)) =
        fun y ↦ (r * (3 / 25 : ℝ) * t⁻¹) *
          ((coordCLM i * fun y ↦ (witnessQuad t y) ^ (r - 1)) y) :=
    funext fun y ↦ by
      simp only [Pi.mul_apply, coordCLM_apply, fderiv_witnessQuad_rpow_single ht r i y]; ring
  rw [hfun, hd.fderiv]
  simp only [smul_apply, add_apply, innerSL_apply_apply, EuclideanSpace.inner_single_right,
    conj_trivial, one_mul, coordCLM_single, ↓reduceIte, smul_eq_mul]
  simp only [coordCLM_apply, show (r - 1 : ℝ) - 1 = r - 2 by ring]
  ring

private lemma laplacian_witnessQuad_rpow {t : ℝ} (ht : 0 < t) (r : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Δ (fun y ↦ (witnessQuad t y) ^ r) x =
      2 * r * (3 / 25 : ℝ) * t⁻¹ * (witnessQuad t x) ^ (r - 1) +
        r * (r - 1) * (9 / 625 : ℝ) * (t⁻¹) ^ 2 * ‖x‖ ^ 2 *
          (witnessQuad t x) ^ (r - 2) := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ (witnessQuad t y) ^ r)) x :=
    (((contDiff_witnessQuad_rpow ht r (k := 2)).fderiv_right (m := 1) (by norm_num))
      |>.differentiable one_ne_zero) x
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hdf,
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply, fderiv_fderiv_witnessQuad_rpow_single ht r _ x,
    norm_sq_fin2]
  ring

private def witnessQuadTimeDeriv (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 5 : ℝ) * witnessBarenblattConst * t ^ (-4 / 5 : ℝ) -
    (3 / 50 : ℝ) * t ^ (-2 : ℝ) * ‖x‖ ^ 2

private def witnessQuadTimeDeriv2 (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (-4 / 25 : ℝ) * witnessBarenblattConst * t ^ (-9 / 5 : ℝ) +
    (3 / 25 : ℝ) * t ^ (-3 : ℝ) * ‖x‖ ^ 2

private lemma hasDerivAt_witnessQuad {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ witnessQuad s x) (witnessQuadTimeDeriv t x) t := by
  have hd1 := ((Real.hasDerivAt_rpow_const (p := 1 / 5) (Or.inl ht.ne')).const_mul
    witnessBarenblattConst).congr_deriv (by rw [show (1 / 5 : ℝ) - 1 = -4 / 5 by norm_num])
  have hd2 := ((Real.hasDerivAt_rpow_const (p := -1) (Or.inl ht.ne')).const_mul
    ((3 / 50 : ℝ) * ‖x‖ ^ 2)).congr_deriv (by rw [show (-1 : ℝ) - 1 = -2 by norm_num])
  refine ((hd1.add hd2).congr_of_eventuallyEq ?_).congr_deriv (by rw [witnessQuadTimeDeriv]; ring)
  filter_upwards [Ioi_mem_nhds ht] with s _
  dsimp only [Pi.add_apply]
  rw [witnessQuad, Real.rpow_neg_one]
  ring

private lemma hasDerivAt_witnessQuadTimeDeriv {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ witnessQuadTimeDeriv s x) (witnessQuadTimeDeriv2 t x) t := by
  have hd1 := ((Real.hasDerivAt_rpow_const (p := -4 / 5) (Or.inl ht.ne')).const_mul
    ((1 / 5 : ℝ) * witnessBarenblattConst)).congr_deriv
      (by rw [show (-4 / 5 : ℝ) - 1 = -9 / 5 by norm_num])
  have hd2 := ((Real.hasDerivAt_rpow_const (p := -2) (Or.inl ht.ne')).const_mul
    (-(3 / 50 : ℝ) * ‖x‖ ^ 2)).congr_deriv (by rw [show (-2 : ℝ) - 1 = -3 by norm_num])
  refine ((hd1.add hd2).congr_of_eventuallyEq ?_).congr_deriv
    (by rw [witnessQuadTimeDeriv2]; ring)
  filter_upwards [Ioi_mem_nhds ht] with s _
  dsimp only [Pi.add_apply]
  rw [witnessQuadTimeDeriv]
  ring

private lemma hasDerivAt_witnessBarenblatt2D {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ witnessBarenblatt2D s x)
      (-6 * (witnessQuad t x) ^ (-7 : ℝ) * witnessQuadTimeDeriv t x) t := by
  refine (((hasDerivAt_witnessQuad ht x).rpow_const (p := -6)
    (Or.inl (witnessQuad_pos ht x).ne')).congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [Ioi_mem_nhds ht] with s hs using witnessBarenblatt2D_eq_quad_rpow hs x
  · rw [show (-6 : ℝ) - 1 = -7 by norm_num]; ring

private lemma isPorousMediumSolution_witnessBarenblatt2D :
    IsPorousMediumSolution (5 / 6) witnessBarenblatt2D := by
  rw [isPorousMediumSolution_iff]
  intro t ht x
  rw [funext (witnessBarenblatt2D_rpow_five_sixths ht), laplacian_witnessQuad_rpow ht (-5) x]
  refine (hasDerivAt_witnessBarenblatt2D ht x).congr_deriv ?_
  have hQ6 : (witnessQuad t x) ^ (-5 - 1 : ℝ) = (witnessQuad t x) ^ (-7 : ℝ) * witnessQuad t x := by
    rw [← Real.rpow_add_one (witnessQuad_pos ht x).ne', show (-7 : ℝ) + 1 = -5 - 1 by norm_num]
  have hQ7 : (witnessQuad t x) ^ (-5 - 2 : ℝ) = (witnessQuad t x) ^ (-7 : ℝ) := by
    rw [show (-5 - 2 : ℝ) = -7 by norm_num]
  have ht_exp1 : t⁻¹ * t ^ (1 / 5 : ℝ) = t ^ (-4 / 5 : ℝ) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, show (-1 : ℝ) + 1 / 5 = -4 / 5 by norm_num]
  have ht_exp2 : t⁻¹ * t⁻¹ = t ^ (-2 : ℝ) := by
    rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, show (-1 : ℝ) + -1 = -2 by norm_num]
  rw [hQ6, hQ7, witnessQuad, witnessQuadTimeDeriv, ← ht_exp1, ← ht_exp2]
  ring

private lemma scoreTime_eq {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) :
    (witnessBarenblatt2D s x) ^ ((5 / 6 : ℝ) - 1) * deriv (fun r ↦ witnessBarenblatt2D r x) s =
      -6 * (witnessQuad s x) ^ (-6 : ℝ) * witnessQuadTimeDeriv s x := by
  rw [witnessBarenblatt2D_rpow_sub_one hs x, (hasDerivAt_witnessBarenblatt2D hs x).deriv]
  have hQ : witnessQuad s x * (witnessQuad s x) ^ (-7 : ℝ) = (witnessQuad s x) ^ (-6 : ℝ) := by
    rw [mul_comm, ← Real.rpow_add_one (witnessQuad_pos hs x).ne',
      show (-7 : ℝ) + 1 = -6 by norm_num]
  linear_combination -6 * witnessQuadTimeDeriv s x * hQ

private lemma deriv_scoreTime_eq {s : ℝ} (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 2)) :
    deriv (fun r ↦ (witnessBarenblatt2D r x) ^ ((5 / 6 : ℝ) - 1) *
        deriv (fun q ↦ witnessBarenblatt2D q x) r) s =
      36 * (witnessQuad s x) ^ (-7 : ℝ) * (witnessQuadTimeDeriv s x) ^ 2 -
        6 * (witnessQuad s x) ^ (-6 : ℝ) * witnessQuadTimeDeriv2 s x := by
  have hdQ6 : HasDerivAt (fun r ↦ (witnessQuad r x) ^ (-6 : ℝ))
      (-6 * (witnessQuad s x) ^ (-7 : ℝ) * witnessQuadTimeDeriv s x) s := by
    refine ((hasDerivAt_witnessQuad hs x).rpow_const (p := -6)
      (Or.inl (witnessQuad_pos hs x).ne')).congr_deriv ?_
    rw [show (-6 : ℝ) - 1 = -7 by norm_num]; ring
  have hdmul := (hdQ6.mul (hasDerivAt_witnessQuadTimeDeriv hs x)).const_mul (-6 : ℝ)
  refine ((hdmul.congr_of_eventuallyEq ?_).congr_deriv (by ring)).deriv
  filter_upwards [Ioi_mem_nhds hs] with r hr
  dsimp only [Pi.mul_apply]
  exact (scoreTime_eq hr x).trans (mul_assoc _ _ _)

end QuadraticRepresentationAndCalculus

section RegularSolutionAndDominatedBounds

private lemma continuous_witnessQuadTimeDeriv (t : ℝ) : Continuous (witnessQuadTimeDeriv t) := by
  rw [show witnessQuadTimeDeriv t = fun x ↦
      (1 / 5 : ℝ) * witnessBarenblattConst * t ^ (-4 / 5 : ℝ) -
        (3 / 50 : ℝ) * t ^ (-2 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) from
    funext fun x ↦ by rw [witnessQuadTimeDeriv, norm_sq_fin2]]
  exact continuous_const.sub
    (continuous_const.mul (((continuous_coord 0).pow 2).add ((continuous_coord 1).pow 2)))

private lemma continuous_witnessQuadTimeDeriv2 (t : ℝ) :
    Continuous (witnessQuadTimeDeriv2 t) := by
  rw [show witnessQuadTimeDeriv2 t = fun x ↦
      (-4 / 25 : ℝ) * witnessBarenblattConst * t ^ (-9 / 5 : ℝ) +
        (3 / 25 : ℝ) * t ^ (-3 : ℝ) * ((x 0) ^ 2 + (x 1) ^ 2) from
    funext fun x ↦ by rw [witnessQuadTimeDeriv2, norm_sq_fin2]]
  exact continuous_const.add
    (continuous_const.mul (((continuous_coord 0).pow 2).add ((continuous_coord 1).pow 2)))

private lemma ball_half_bounds {t s : ℝ} (hs : s ∈ Metric.ball t (t / 2)) :
    t / 2 < s ∧ s < 3 * t / 2 := by
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
  exact ⟨by linarith, by linarith⟩

private lemma linear_majorant_bound {a b A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : a ≤ A) (hb : b ≤ B) (x : EuclideanSpace ℝ (Fin 2)) :
    a + b * ‖x‖ ^ 2 ≤ (A + B) * (1 + ‖x‖ ^ 2) := by
  have hb_mul : b * ‖x‖ ^ 2 ≤ B * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hb (sq_nonneg _)
  have hA_mul : 0 ≤ A * ‖x‖ ^ 2 := mul_nonneg hA (sq_nonneg _)
  linarith

private lemma uniform_score_bounds_on_ball {t : ℝ} (ht : 0 < t) :
    ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
      ∀ s ∈ Metric.ball t (t / 2), ∀ x : EuclideanSpace ℝ (Fin 2),
        ‖(5 / 6 : ℝ) * (witnessBarenblatt2D s x) ^ ((5 / 6 : ℝ) - 1) *
            deriv (fun r ↦ witnessBarenblatt2D r x) s‖ ≤
          K₁ * (1 + ‖x‖ ^ 2) ^ (-5 : ℝ) ∧
        ‖deriv (fun r ↦ (witnessBarenblatt2D r x) ^ ((5 / 6 : ℝ) - 1) *
            deriv (fun q ↦ witnessBarenblatt2D q x) r) s‖ ≤
          K₂ * (1 + ‖x‖ ^ 2) ^ (-5 : ℝ) := by
  have ht2 : 0 < t / 2 := half_pos ht
  have ht32 : 0 < 3 * t / 2 := by positivity
  set clow : ℝ := min (witnessBarenblattConst * (t / 2) ^ (1 / 5 : ℝ))
    ((3 / 50 : ℝ) * (3 * t / 2)⁻¹)
  have hclow_pos : 0 < clow :=
    lt_min (mul_pos witnessBarenblattConst_pos (Real.rpow_pos_of_pos ht2 _)) (by positivity)
  set M₁ : ℝ := (1 / 5 : ℝ) * witnessBarenblattConst * (t / 2) ^ (-4 / 5 : ℝ) +
    (3 / 50 : ℝ) * (t / 2) ^ (-2 : ℝ)
  set M₂ : ℝ := (4 / 25 : ℝ) * witnessBarenblattConst * (t / 2) ^ (-9 / 5 : ℝ) +
    (3 / 25 : ℝ) * (t / 2) ^ (-3 : ℝ)
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; have := witnessBarenblattConst_pos; positivity
  have hM₂_nn : 0 ≤ M₂ := by dsimp only [M₂]; have := witnessBarenblattConst_pos; positivity
  refine ⟨5 * clow ^ (-6 : ℝ) * M₁,
    36 * clow ^ (-7 : ℝ) * M₁ ^ 2 + 6 * clow ^ (-6 : ℝ) * M₂,
    by positivity, by positivity, fun s hs x ↦ ?_⟩
  obtain ⟨hs_lo, hs_hi⟩ := ball_half_bounds hs
  have hs_pos : 0 < s := ht2.trans hs_lo
  set R : ℝ := 1 + ‖x‖ ^ 2
  have hR_pos : 0 < R := one_add_norm_sq_pos x
  have hQ_ge : clow * R ≤ witnessQuad s x := by
    have h1 : clow ≤ witnessBarenblattConst * s ^ (1 / 5 : ℝ) :=
      (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow ht2.le hs_lo.le (by norm_num)) witnessBarenblattConst_pos.le)
    have h2 : clow ≤ (3 / 50 : ℝ) * s⁻¹ :=
      (min_le_right _ _).trans (mul_le_mul_of_nonneg_left (inv_anti₀ hs_pos hs_hi.le) (by norm_num))
    dsimp only [R]; rw [witnessQuad]; nlinarith [sq_nonneg ‖x‖]
  have hQ_rpow (r : ℝ) (hr : r ≤ 0) : (witnessQuad s x) ^ r ≤ clow ^ r * R ^ r :=
    (rpow_antitone_of_nonpos (mul_pos hclow_pos hR_pos) hQ_ge hr).trans_eq
      (Real.mul_rpow hclow_pos.le hR_pos.le)
  have hC0 := witnessBarenblattConst_pos
  have hQt1_le : |witnessQuadTimeDeriv s x| ≤ M₁ * R := by
    rw [witnessQuadTimeDeriv, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0.le)
      (Real.rpow_nonneg hs_pos.le _)), abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hs_pos.le _))
        (sq_nonneg _))]
    exact linear_majorant_bound (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (rpow_antitone_of_nonpos ht2 hs_lo.le (by norm_num))
        (mul_nonneg (by norm_num) hC0.le))
      (mul_le_mul_of_nonneg_left (rpow_antitone_of_nonpos ht2 hs_lo.le (by norm_num)) (by norm_num))
      x
  have hQt2_le : |witnessQuadTimeDeriv2 s x| ≤ M₂ * R := by
    rw [witnessQuadTimeDeriv2]
    refine (abs_add_le _ _).trans ?_
    rw [show (-4 / 25 : ℝ) * witnessBarenblattConst * s ^ (-9 / 5 : ℝ) =
      -((4 / 25 : ℝ) * witnessBarenblattConst * s ^ (-9 / 5 : ℝ)) by ring, abs_neg,
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC0.le) (Real.rpow_nonneg hs_pos.le _)),
      abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hs_pos.le _))
        (sq_nonneg _))]
    exact linear_majorant_bound (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (rpow_antitone_of_nonpos ht2 hs_lo.le (by norm_num))
        (mul_nonneg (by norm_num) hC0.le))
      (mul_le_mul_of_nonneg_left (rpow_antitone_of_nonpos ht2 hs_lo.le (by norm_num)) (by norm_num))
      x
  have hR61 : R ^ (-6 : ℝ) * R = R ^ (-5 : ℝ) := by
    rw [← Real.rpow_add_one hR_pos.ne', show (-6 : ℝ) + 1 = -5 by norm_num]
  have hR72 : R ^ (-7 : ℝ) * R ^ (2 : ℕ) = R ^ (-5 : ℝ) := by
    rw [← Real.rpow_natCast R 2, ← Real.rpow_add hR_pos,
      show (-7 : ℝ) + ((2 : ℕ) : ℝ) = -5 by norm_num]
  refine ⟨?_, ?_⟩
  · rw [Real.norm_eq_abs, mul_assoc, scoreTime_eq hs_pos x,
      show (5 / 6 : ℝ) * (-6 * witnessQuad s x ^ (-6 : ℝ) * witnessQuadTimeDeriv s x) =
        -(5 * witnessQuad s x ^ (-6 : ℝ) * witnessQuadTimeDeriv s x) by ring,
      abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
      abs_of_nonneg (Real.rpow_nonneg (witnessQuad_pos hs_pos x).le _)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (hQ_rpow (-6) (by norm_num)) (by norm_num))
      hQt1_le (abs_nonneg _) (by positivity)).trans_eq (by rw [← hR61]; ring)
  · rw [Real.norm_eq_abs, deriv_scoreTime_eq hs_pos x, sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    have hsq_le : (witnessQuadTimeDeriv s x) ^ 2 ≤ M₁ ^ 2 * R ^ 2 := by
      have habs2 := pow_le_pow_left₀ (abs_nonneg _) hQt1_le 2
      rwa [sq_abs, mul_pow] at habs2
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num)
      (Real.rpow_nonneg (witnessQuad_pos hs_pos x).le _)) (sq_nonneg _)), abs_neg,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
      abs_of_nonneg (Real.rpow_nonneg (witnessQuad_pos hs_pos x).le _)]
    have ht1 : 36 * witnessQuad s x ^ (-7 : ℝ) * witnessQuadTimeDeriv s x ^ 2 ≤
        36 * clow ^ (-7 : ℝ) * M₁ ^ 2 * R ^ (-5 : ℝ) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (hQ_rpow (-7) (by norm_num)) (by norm_num))
        hsq_le (sq_nonneg _) (by positivity)).trans_eq (by rw [← hR72]; ring)
    have ht2' : 6 * witnessQuad s x ^ (-6 : ℝ) * |witnessQuadTimeDeriv2 s x| ≤
        6 * clow ^ (-6 : ℝ) * M₂ * R ^ (-5 : ℝ) :=
      (mul_le_mul (mul_le_mul_of_nonneg_left (hQ_rpow (-6) (by norm_num)) (by norm_num))
        hQt2_le (abs_nonneg _) (by positivity)).trans_eq (by rw [← hR61]; ring)
    linarith

private lemma integrable_witnessQuad_rpow {t r : ℝ} (ht : 0 < t) (hr : r ≤ -2) :
    Integrable (fun x ↦ (witnessQuad t x) ^ r) volume := by
  set clow := min (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹)
  have hclow : 0 < clow :=
    lt_min (mul_pos witnessBarenblattConst_pos (Real.rpow_pos_of_pos ht _)) (by positivity)
  refine integrable_of_abs_le_rpow (contDiff_witnessQuad_rpow ht r (k := 1)).continuous
    (M := clow ^ r) (q := r) (Real.rpow_nonneg hclow.le _) hr fun x ↦ ?_
  rw [abs_of_nonneg (Real.rpow_nonneg (witnessQuad_pos ht x).le _)]
  exact (rpow_antitone_of_nonpos (mul_pos hclow (one_add_norm_sq_pos x))
    (witnessQuad_ge_min t x) (hr.trans (by norm_num))).trans_eq
    (Real.mul_rpow hclow.le (one_add_norm_sq_pos x).le)

private lemma integrable_coord_pow_mul_witnessQuad_rpow {t r : ℝ} (ht : 0 < t)
    (i : Fin 2) (m : ℕ) (hr : r ≤ 0) (hmr : r + (m : ℝ) / 2 ≤ -2) :
    Integrable (fun x ↦ (x i) ^ m * (witnessQuad t x) ^ r) volume := by
  set clow := min (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹)
  have hclow : 0 < clow :=
    lt_min (mul_pos witnessBarenblattConst_pos (Real.rpow_pos_of_pos ht _)) (by positivity)
  refine integrable_of_abs_le_rpow
    (((continuous_coord i).pow m).mul (contDiff_witnessQuad_rpow ht r (k := 1)).continuous)
    (M := clow ^ r) (q := r + (m : ℝ) / 2) (Real.rpow_nonneg hclow.le _) hmr fun x ↦ ?_
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (witnessQuad_pos ht x).le _)]
  have hQ : (witnessQuad t x) ^ r ≤ clow ^ r * (1 + ‖x‖ ^ 2) ^ r :=
    (rpow_antitone_of_nonpos (mul_pos hclow (one_add_norm_sq_pos x)) (witnessQuad_ge_min t x) hr)
      |>.trans_eq (Real.mul_rpow hclow.le (one_add_norm_sq_pos x).le)
  refine (mul_le_mul (abs_coord_pow_le i m x) hQ
    (Real.rpow_nonneg (witnessQuad_pos ht x).le _) (by positivity)).trans_eq ?_
  rw [show (1 + ‖x‖ ^ 2) ^ ((m : ℝ) / 2) * (clow ^ r * (1 + ‖x‖ ^ 2) ^ r) =
      clow ^ r * ((1 + ‖x‖ ^ 2) ^ r * (1 + ‖x‖ ^ 2) ^ ((m : ℝ) / 2)) by ring,
    ← Real.rpow_add (one_add_norm_sq_pos x)]

/-- **Multidimensional non-Savaré–Toscani regular PDE witness**: `witnessBarenblatt2D` is a global
smooth positive probability-density solution of `∂_t u = Δ(u^{5/6})` on `(0, ∞) × ℝ²` satisfying
all ten conditions of `IsRegularNonlinearHeatSolution 2 (5 / 6) witnessBarenblatt2D`. -/
theorem witness2D_isRegular :
    IsRegularNonlinearHeatSolution 2 (5 / 6) witnessBarenblatt2D where
  isSolution := isPorousMediumSolution_witnessBarenblatt2D
  contDiffOn := contDiffOn_witnessBarenblatt2D
  pos t ht x := by
    rw [witnessBarenblatt2D_eq_quad_rpow ht]
    exact Real.rpow_pos_of_pos (witnessQuad_pos ht x) _
  isDensity _ ht := isProbabilityDensity_witnessBarenblatt2D ht
  integrableRpow t ht :=
    (integrable_witnessQuad_rpow ht (by norm_num : (-5 : ℝ) ≤ -2)).congr
      (ae_of_all _ fun x ↦ (witnessBarenblatt2D_rpow_five_sixths ht x).symm)
  integrableScoreTime t ht := by
    obtain ⟨K₁, _, hK₁, _, hb⟩ := uniform_score_bounds_on_ball ht
    have hmem : t ∈ Metric.ball t (t / 2) := Metric.mem_ball_self (half_pos ht)
    have hcont : Continuous
        (fun x ↦ (witnessBarenblatt2D t x) ^ ((5 / 6 : ℝ) - 1) *
          deriv (fun s ↦ witnessBarenblatt2D s x) t) := by
      rw [funext (scoreTime_eq ht)]
      exact (continuous_const.mul (contDiff_witnessQuad_rpow ht (-6) (k := 1)).continuous).mul
        (continuous_witnessQuadTimeDeriv t)
    refine integrable_of_abs_le_rpow hcont (M := (6 / 5 : ℝ) * K₁) (q := -5)
      (by positivity) (by norm_num) fun x ↦ ?_
    have h1 := (hb t hmem x).1
    rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5 / 6)] at h1
    linarith
  integrableSecondScoreTime t ht := by
    obtain ⟨_, K₂, _, hK₂, hb⟩ := uniform_score_bounds_on_ball ht
    have hmem : t ∈ Metric.ball t (t / 2) := Metric.mem_ball_self (half_pos ht)
    have hcont : Continuous
        (fun x ↦ deriv (fun s ↦ (witnessBarenblatt2D s x) ^ ((5 / 6 : ℝ) - 1) *
          deriv (fun r ↦ witnessBarenblatt2D r x) s) t) := by
      rw [funext (deriv_scoreTime_eq ht)]
      exact ((continuous_const.mul (contDiff_witnessQuad_rpow ht (-7) (k := 1)).continuous).mul
        ((continuous_witnessQuadTimeDeriv t).pow 2)).sub
          ((continuous_const.mul (contDiff_witnessQuad_rpow ht (-6) (k := 1)).continuous).mul
            (continuous_witnessQuadTimeDeriv2 t))
    refine integrable_of_abs_le_rpow hcont (M := K₂) (q := -5) hK₂ (by norm_num) fun x ↦ ?_
    simpa [Real.norm_eq_abs] using (hb t hmem x).2
  integrableLaplacianRpowSq t ht := by
    have hfun :
        (fun x ↦ (Δ (fun y ↦ (witnessBarenblatt2D t y) ^ ((5 / 6 : ℝ) - 1)) x) ^ 2 *
            (witnessBarenblatt2D t x) ^ (5 / 6 : ℝ)) =
          fun x ↦ ((6 / 25 : ℝ) * t⁻¹) ^ 2 * (witnessQuad t x) ^ (-5 : ℝ) := by
      funext x
      have hsub : (fun y ↦ (witnessBarenblatt2D t y) ^ ((5 / 6 : ℝ) - 1)) =
          fun y ↦ (witnessQuad t y) ^ (1 : ℝ) :=
        funext fun y ↦ by rw [witnessBarenblatt2D_rpow_sub_one ht, Real.rpow_one]
      rw [hsub, laplacian_witnessQuad_rpow ht 1 x, witnessBarenblatt2D_rpow_five_sixths ht x]
      simp only [sub_self, Real.rpow_zero]; ring
    rw [hfun]
    exact (integrable_witnessQuad_rpow ht (by norm_num)).const_mul _
  integrableSecondOrderIBP t ht i := by
    have hsub1 : (fun y ↦ (witnessBarenblatt2D t y) ^ ((5 / 6 : ℝ) - 1)) =
        fun y ↦ (witnessQuad t y) ^ (1 : ℝ) :=
      funext fun y ↦ by rw [witnessBarenblatt2D_rpow_sub_one ht, Real.rpow_one]
    have hsubp : (fun y ↦ (witnessBarenblatt2D t y) ^ (5 / 6 : ℝ)) =
        fun y ↦ (witnessQuad t y) ^ (-5 : ℝ) :=
      funext (witnessBarenblatt2D_rpow_five_sixths ht)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ((integrable_coord_pow_mul_witnessQuad_rpow (r := -6) ht i 2 (by norm_num)
        (by norm_num)).const_mul (-(9 / 125 : ℝ) * (t⁻¹) ^ 2)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hsub1, hsubp, fderiv_witnessQuad_rpow_single ht 1 i x,
        fderiv_witnessQuad_rpow_single ht (-5) i x]
      simp only [sub_self, Real.rpow_zero, show (-5 - 1 : ℝ) = -6 by norm_num]; ring
    · refine (((integrable_witnessQuad_rpow (r := -5) ht (by norm_num)).const_mul
          (-(3 / 5 : ℝ) * t⁻¹)).add
        ((integrable_coord_pow_mul_witnessQuad_rpow (r := -6) ht i 2 (by norm_num)
          (by norm_num)).const_mul ((54 / 125 : ℝ) * (t⁻¹) ^ 2))).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only [Pi.add_apply]
      rw [witnessBarenblatt2D_rpow_sub_one ht x, hsubp,
        fderiv_fderiv_witnessQuad_rpow_single ht (-5) i x]
      have hq6 : witnessQuad t x * (witnessQuad t x) ^ (-5 - 1 : ℝ) =
          (witnessQuad t x) ^ (-5 : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one (witnessQuad_pos ht x).ne',
          show (-5 - 1 : ℝ) + 1 = -5 by norm_num]
      have hq7 : witnessQuad t x * (witnessQuad t x) ^ (-5 - 2 : ℝ) =
          (witnessQuad t x) ^ (-6 : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one (witnessQuad_pos ht x).ne',
          show (-5 - 2 : ℝ) + 1 = -6 by norm_num]
      linear_combination
        ((3 / 5 : ℝ) * t⁻¹) * hq6 - ((54 / 125 : ℝ) * (t⁻¹) ^ 2 * (x i) ^ 2) * hq7
    · refine ((integrable_coord_pow_mul_witnessQuad_rpow (r := -5) ht i 1 (by norm_num)
        (by norm_num)).const_mul (-(3 / 5 : ℝ) * t⁻¹)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [witnessBarenblatt2D_rpow_sub_one ht x, hsubp,
        fderiv_witnessQuad_rpow_single ht (-5) i x]
      have hq6 : witnessQuad t x * (witnessQuad t x) ^ (-5 - 1 : ℝ) =
          (witnessQuad t x) ^ (-5 : ℝ) := by
        rw [mul_comm, ← Real.rpow_add_one (witnessQuad_pos ht x).ne',
          show (-5 - 1 : ℝ) + 1 = -5 by norm_num]
      linear_combination ((3 / 5 : ℝ) * t⁻¹ * x i) * hq6
    · refine ((integrable_witnessQuad_rpow (r := -5) ht (by norm_num)).const_mul
        ((3 / 25 : ℝ) * t⁻¹)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hsub1, fderiv_fderiv_witnessQuad_rpow_single ht 1 i x,
        witnessBarenblatt2D_rpow_five_sixths ht x]
      simp only [sub_self, Real.rpow_zero]; ring
    · refine ((integrable_coord_pow_mul_witnessQuad_rpow (r := -5) ht i 1 (by norm_num)
        (by norm_num)).const_mul ((3 / 25 : ℝ) * t⁻¹)).congr (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [hsub1, fderiv_witnessQuad_rpow_single ht 1 i x,
        witnessBarenblatt2D_rpow_five_sixths ht x]
      simp only [sub_self, Real.rpow_zero, pow_one]; ring
  dominatedDeriv t ht := by
    obtain ⟨K₁, K₂, hK₁, hK₂, hb⟩ := uniform_score_bounds_on_ball ht
    refine ⟨t / 2, fun x ↦ K₁ * baseMajorant2D x, fun x ↦ K₂ * baseMajorant2D x,
      half_pos ht, half_lt_self ht, integrable_baseMajorant2D.const_mul K₁,
      integrable_baseMajorant2D.const_mul K₂, fun s hs x ↦ ?_⟩
    obtain ⟨hb1, hb2⟩ := hb s hs x
    have hdom := rpow_one_add_norm_sq_le_baseMajorant2D (q := -5) (by norm_num) x
    exact ⟨hb1.trans (mul_le_mul_of_nonneg_left hdom hK₁),
      hb2.trans (mul_le_mul_of_nonneg_left hdom hK₂)⟩

end RegularSolutionAndDominatedBounds

section FourthOrderJetDecayAndTableParams

private def IsQuadTerm (t α : ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∃ (m : ℕ) (c r : Fin m → ℝ) (p₀ p₁ : Fin m → ℕ),
    (∀ i, r i ≤ 0) ∧
    (∀ i, r i + ((p₀ i : ℝ) + (p₁ i : ℝ)) / 2 = α) ∧
    (∀ x, f x = ∑ i : Fin m, c i * (x 0) ^ p₀ i * (x 1) ^ p₁ i * (witnessQuad t x) ^ r i)

private lemma IsQuadTerm.zero (t α : ℝ) :
    IsQuadTerm t α (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 0) :=
  ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, Fin.elim0,
    fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun _ ↦ by simp⟩

private lemma IsQuadTerm.base (t c r : ℝ) (p₀ p₁ : ℕ) (hr : r ≤ 0) :
    IsQuadTerm t (r + ((p₀ : ℝ) + (p₁ : ℝ)) / 2)
      (fun x ↦ c * (x 0) ^ p₀ * (x 1) ^ p₁ * (witnessQuad t x) ^ r) :=
  ⟨1, fun _ ↦ c, fun _ ↦ r, fun _ ↦ p₀, fun _ ↦ p₁,
    fun _ ↦ hr, fun _ ↦ rfl, fun x ↦ by simp⟩

private lemma IsQuadTerm.add {t α : ℝ} {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (h₁ : IsQuadTerm t α f₁) (h₂ : IsQuadTerm t α f₂) :
    IsQuadTerm t α (fun x ↦ f₁ x + f₂ x) := by
  rcases h₁ with ⟨m₁, c₁, r₁, p₀₁, p₁₁, hr₁, hα₁, hf₁⟩
  rcases h₂ with ⟨m₂, c₂, r₂, p₀₂, p₁₂, hr₂, hα₂, hf₂⟩
  refine ⟨m₁ + m₂, Fin.append c₁ c₂, Fin.append r₁ r₂, Fin.append p₀₁ p₀₂, Fin.append p₁₁ p₁₂,
    Fin.addCases (fun i ↦ by simpa using hr₁ i) (fun j ↦ by simpa using hr₂ j),
    Fin.addCases (fun i ↦ by simpa using hα₁ i) (fun j ↦ by simpa using hα₂ j),
    fun x ↦ ?_⟩
  change f₁ x + f₂ x = _
  rw [hf₁ x, hf₂ x, Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Fin.append_left]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Fin.append_right]

private lemma IsQuadTerm.sum {ι : Type*} (s : Finset ι) {t α : ℝ}
    (g : ι → EuclideanSpace ℝ (Fin 2) → ℝ) (hg : ∀ i ∈ s, IsQuadTerm t α (g i)) :
    IsQuadTerm t α (fun x ↦ ∑ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsQuadTerm.zero t α
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma IsQuadTerm.congr {t α β : ℝ} {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : IsQuadTerm t α f) (hα : α = β) (hfg : ∀ x, f x = g x) :
    IsQuadTerm t β g := by
  rcases hf with ⟨m, c, r, p₀, p₁, hr, hα', hf'⟩
  exact ⟨m, c, r, p₀, p₁, hr, fun i ↦ (hα' i).trans hα, fun x ↦ (hfg x).symm.trans (hf' x)⟩

private lemma quadBase_contDiff {t : ℝ} (ht : 0 < t) (c r : ℝ) (p₀ p₁ : ℕ)
    {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : EuclideanSpace ℝ (Fin 2) ↦
      c * (x 0) ^ p₀ * (x 1) ^ p₁ * (witnessQuad t x) ^ r) :=
  ((contDiff_const.mul ((contDiff_coord 0).pow p₀)).mul
    ((contDiff_coord 1).pow p₁)).mul (contDiff_witnessQuad_rpow ht r)

private lemma IsQuadTerm.contDiff {t α : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ht : 0 < t) (hf : IsQuadTerm t α f) {k : WithTop ℕ∞} :
    ContDiff ℝ k f := by
  rcases hf with ⟨m, c, r, p₀, p₁, _, _, hf⟩
  rw [funext hf]
  exact ContDiff.sum fun i _ ↦ quadBase_contDiff ht (c i) (r i) (p₀ i) (p₁ i)

private lemma quadBase_abs_le {t : ℝ} (ht : 0 < t) (c r : ℝ) (p₀ p₁ : ℕ) (hr : r ≤ 0) :
    ∃ M ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      |c * (x 0) ^ p₀ * (x 1) ^ p₁ * (witnessQuad t x) ^ r| ≤
        M * (1 + ‖x‖ ^ 2) ^ (r + ((p₀ : ℝ) + (p₁ : ℝ)) / 2) := by
  set clow := min (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹)
  have hclow : 0 < clow :=
    lt_min (mul_pos witnessBarenblattConst_pos (Real.rpow_pos_of_pos ht _)) (by positivity)
  refine ⟨|c| * clow ^ r, by positivity, fun x ↦ ?_⟩
  set R := 1 + ‖x‖ ^ 2
  have hR : 0 < R := one_add_norm_sq_pos x
  have hQ : (witnessQuad t x) ^ r ≤ clow ^ r * R ^ r :=
    (rpow_antitone_of_nonpos (mul_pos hclow hR) (witnessQuad_ge_min t x) hr).trans_eq
      (Real.mul_rpow hclow.le hR.le)
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (witnessQuad_pos ht x).le _)]
  have h01 : |c| * |(x 0) ^ p₀| * |(x 1) ^ p₁| ≤
      |c| * R ^ ((p₀ : ℝ) / 2) * R ^ ((p₁ : ℝ) / 2) :=
    mul_le_mul (mul_le_mul_of_nonneg_left (abs_coord_pow_le 0 p₀ x) (abs_nonneg c))
      (abs_coord_pow_le 1 p₁ x) (abs_nonneg _) (by positivity)
  refine (mul_le_mul h01 hQ (Real.rpow_nonneg (witnessQuad_pos ht x).le _)
    (by positivity)).trans_eq ?_
  rw [show |c| * R ^ ((p₀ : ℝ) / 2) * R ^ ((p₁ : ℝ) / 2) * (clow ^ r * R ^ r) =
      (|c| * clow ^ r) * (R ^ r * (R ^ ((p₀ : ℝ) / 2) * R ^ ((p₁ : ℝ) / 2))) by ring,
    ← Real.rpow_add hR, ← Real.rpow_add hR,
    show r + ((p₀ : ℝ) / 2 + (p₁ : ℝ) / 2) = r + ((p₀ : ℝ) + (p₁ : ℝ)) / 2 by ring]

private lemma IsQuadTerm.abs_le {t α : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ht : 0 < t) (hf : IsQuadTerm t α f) :
    ∃ M ≥ 0, ∀ x, |f x| ≤ M * (1 + ‖x‖ ^ 2) ^ α := by
  rcases hf with ⟨m, c, r, p₀, p₁, hr, hα, hf⟩
  choose M hM_nn hM_le using fun i ↦ quadBase_abs_le ht (c i) (r i) (p₀ i) (p₁ i) (hr i)
  refine ⟨∑ i : Fin m, M i, Finset.sum_nonneg fun i _ ↦ hM_nn i, fun x ↦ ?_⟩
  rw [hf x, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  simpa only [hα i] using hM_le i x

private lemma coordinateDeriv_quadBase_single {t : ℝ} (ht : 0 < t) (c r : ℝ) (p₀ p₁ : ℕ)
    (d : Fin 2) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.coordinateDeriv [d]
        (fun y ↦ c * (y 0) ^ p₀ * (y 1) ^ p₁ * (witnessQuad t y) ^ r) x =
      if d = 0 then
        c * (p₀ : ℝ) * (x 0) ^ (p₀ - 1) * (x 1) ^ p₁ * (witnessQuad t x) ^ r +
          c * r * (3 / 25 : ℝ) * t⁻¹ * (x 0) ^ (p₀ + 1) * (x 1) ^ p₁ *
            (witnessQuad t x) ^ (r - 1)
      else
        c * (p₁ : ℝ) * (x 0) ^ p₀ * (x 1) ^ (p₁ - 1) * (witnessQuad t x) ^ r +
          c * r * (3 / 25 : ℝ) * t⁻¹ * (x 0) ^ p₀ * (x 1) ^ (p₁ + 1) *
            (witnessQuad t x) ^ (r - 1) := by
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  let hd := (((((coordCLM 0).hasFDerivAt (x := x)).pow p₀).const_mul c).mul
    (((coordCLM 1).hasFDerivAt (x := x)).pow p₁)).mul
      (hasFDerivAt_witnessQuad_rpow ht r x)
  have hf : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      c * (y 0) ^ p₀ * (y 1) ^ p₁ * (witnessQuad t y) ^ r) =
    ((fun y ↦ c * (coordCLM 0 y) ^ p₀) * fun y ↦ (coordCLM 1 y) ^ p₁) *
      fun y ↦ (witnessQuad t y) ^ r := rfl
  rw [hf, hd.fderiv]
  fin_cases d
  · simp only [Fin.zero_eta, ↓reduceIte, Pi.mul_apply, add_apply, smul_apply, coordCLM_single,
      show (1 : Fin 2) = 0 ↔ False by decide, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, nsmul_eq_mul, smul_eq_mul]
    simp only [coordCLM_apply]; ring
  · simp only [Fin.mk_one, show (1 : Fin 2) = 0 ↔ False by decide, ↓reduceIte,
      Pi.mul_apply, add_apply, smul_apply, coordCLM_single,
      show (0 : Fin 2) = 1 ↔ False by decide, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul, nsmul_eq_mul, smul_eq_mul]
    simp only [coordCLM_apply]; ring

private lemma quadBase_isQuadTerm_deriv {t : ℝ} (ht : 0 < t) (c r : ℝ) (p₀ p₁ : ℕ)
    (hr : r ≤ 0) (d : Fin 2) :
    IsQuadTerm t (r + ((p₀ : ℝ) + (p₁ : ℝ)) / 2 - 1 / 2)
      (TauCeti.coordinateDeriv [d]
        (fun y ↦ c * (y 0) ^ p₀ * (y 1) ^ p₁ * (witnessQuad t y) ^ r)) := by
  fin_cases d <;> simp only [Fin.zero_eta, Fin.mk_one]
  · cases p₀ with
    | zero =>
      refine (IsQuadTerm.base t (c * r * (3 / 25 : ℝ) * t⁻¹) (r - 1) 1 p₁
        (by linarith)).congr (by push_cast; ring) fun x ↦ ?_
      rw [coordinateDeriv_quadBase_single ht c r 0 p₁ 0 x]; simp only [↓reduceIte]
      push_cast; ring
    | succ k =>
      refine (IsQuadTerm.add
        (IsQuadTerm.base t (c * (k + 1 : ℝ)) r k p₁ hr)
        ((IsQuadTerm.base t (c * r * (3 / 25 : ℝ) * t⁻¹) (r - 1) (k + 2) p₁
          (by linarith)).congr (by push_cast; ring) fun _ ↦ rfl)).congr
        (by push_cast; ring) fun x ↦ ?_
      rw [coordinateDeriv_quadBase_single ht c r (k + 1) p₁ 0 x]
      simp only [↓reduceIte, Nat.add_sub_cancel]; push_cast; ring
  · cases p₁ with
    | zero =>
      refine (IsQuadTerm.base t (c * r * (3 / 25 : ℝ) * t⁻¹) (r - 1) p₀ 1
        (by linarith)).congr (by push_cast; ring) fun x ↦ ?_
      rw [coordinateDeriv_quadBase_single ht c r p₀ 0 1 x]
      simp only [show (1 : Fin 2) = 0 ↔ False by decide, ↓reduceIte]; push_cast; ring
    | succ k =>
      refine (IsQuadTerm.add
        (IsQuadTerm.base t (c * (k + 1 : ℝ)) r p₀ k hr)
        ((IsQuadTerm.base t (c * r * (3 / 25 : ℝ) * t⁻¹) (r - 1) p₀ (k + 2)
          (by linarith)).congr (by push_cast; ring) fun _ ↦ rfl)).congr
        (by push_cast; ring) fun x ↦ ?_
      rw [coordinateDeriv_quadBase_single ht c r p₀ (k + 1) 1 x]
      simp only [show (1 : Fin 2) = 0 ↔ False by decide, ↓reduceIte, Nat.add_sub_cancel]
      push_cast; ring

private lemma IsQuadTerm.coordinateDeriv_single {t α : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ht : 0 < t) (hf : IsQuadTerm t α f) (d : Fin 2) :
    IsQuadTerm t (α - 1 / 2) (TauCeti.coordinateDeriv [d] f) := by
  rcases hf with ⟨m, c, r, p₀, p₁, hr, hα, hf⟩
  have hsum_deriv :
      TauCeti.coordinateDeriv [d] f = fun x ↦ ∑ i : Fin m,
        TauCeti.coordinateDeriv [d]
          (fun y ↦ c i * (y 0) ^ p₀ i * (y 1) ^ p₁ i * (witnessQuad t y) ^ r i) x := by
    funext x
    rw [funext hf, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    have hd : HasFDerivAt
        (fun y ↦ ∑ i : Fin m, c i * (y 0) ^ p₀ i * (y 1) ^ p₁ i * (witnessQuad t y) ^ r i)
        (∑ i : Fin m, fderiv ℝ
          (fun y ↦ c i * (y 0) ^ p₀ i * (y 1) ^ p₁ i * (witnessQuad t y) ^ r i) x) x :=
      HasFDerivAt.fun_sum fun i _ ↦
        ((quadBase_contDiff ht (c i) (r i) (p₀ i) (p₁ i) (k := 1)).differentiable
          one_ne_zero x).hasFDerivAt
    rw [hd.fderiv, sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [hsum_deriv]
  exact IsQuadTerm.sum Finset.univ _ fun i _ ↦
    (quadBase_isQuadTerm_deriv ht (c i) (r i) (p₀ i) (p₁ i) (hr i) d).congr
      (by rw [hα i]) (fun _ ↦ rfl)

private lemma IsQuadTerm.coordinateDeriv {t α : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (ht : 0 < t) (hf : IsQuadTerm t α f) (w : List (Fin 2)) :
    IsQuadTerm t (α - (w.length : ℝ) / 2) (TauCeti.coordinateDeriv w f) := by
  induction w with
  | nil => exact hf.congr (by simp) fun x ↦ (congrFun (TauCeti.coordinateDeriv_nil f) x).symm
  | cons d ws ih =>
    refine (ih.coordinateDeriv_single ht d).congr (by simp [List.length_cons]; ring) fun x ↦ ?_
    rw [show d :: ws = [d] ++ ws from rfl, TauCeti.coordinateDeriv_append]

private lemma isQuadTerm_jetDeriv {t : ℝ} (ht : 0 < t) (a b : Fin 2) (j k : ℕ) :
    IsQuadTerm t (-6 - ((j + k : ℕ) : ℝ) / 2) (jetDeriv a b j k (witnessBarenblatt2D t)) := by
  have h0 : IsQuadTerm t (-6) (witnessBarenblatt2D t) :=
    (IsQuadTerm.base t 1 (-6) 0 0 (by norm_num)).congr (by norm_num) fun x ↦ by
      rw [witnessBarenblatt2D_eq_quad_rpow ht]; ring
  rw [jetDeriv_def]
  exact (h0.coordinateDeriv ht (List.replicate j a ++ List.replicate k b)).congr
    (by simp [List.length_append, List.length_replicate]) fun _ ↦ rfl

private lemma exists_jetDeriv_eq_jetVar (a b : Fin 2) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (i : Fin 15) :
    ∃ j k : ℕ, (fun x ↦ jetVar a b f x i) = jetDeriv a b j k f ∧ j + k = jetVarOrder i := by
  fin_cases i <;> refine ⟨_, _, rfl, ?_⟩ <;> simp

private lemma isQuadTerm_jetVar {t : ℝ} (ht : 0 < t) (a b : Fin 2) (i : Fin 15) :
    IsQuadTerm t (-6 - (jetVarOrder i : ℝ) / 2)
      (fun x ↦ jetVar a b (witnessBarenblatt2D t) x i) := by
  obtain ⟨j, k, hfun, hord⟩ := exists_jetDeriv_eq_jetVar a b (witnessBarenblatt2D t) i
  rw [hfun, ← hord]
  exact isQuadTerm_jetDeriv ht a b j k

private lemma rpow_sum_finset {ι : Type*} (s : Finset ι) {a : ℝ} (ha : 0 < a) (g : ι → ℝ) :
    (∏ i ∈ s, a ^ g i) = a ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert k s hk ih => rw [Finset.prod_insert hk, Finset.sum_insert hk, ih, ← Real.rpow_add ha]

private lemma continuous_prod_finset {ι X : Type*} [TopologicalSpace X]
    (s : Finset ι) (g : ι → X → ℝ) (hg : ∀ i ∈ s, Continuous (g i)) :
    Continuous (fun x ↦ ∏ i ∈ s, g i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | insert k s hk ih =>
    simp_rw [Finset.prod_insert hk]
    exact (hg k (Finset.mem_insert_self k s)).mul
      (ih fun j hj ↦ hg j (Finset.mem_insert_of_mem hj))

private lemma abs_evalJet_monomial_le {t : ℝ} (ht : 0 < t) (a b : Fin 2) (m : Fin 15 →₀ ℕ) :
    ∃ Cm ≥ 0, ∀ x : EuclideanSpace ℝ (Fin 2),
      |evalJet a b (witnessBarenblatt2D t) x (MvPolynomial.monomial m 1)| ≤
        Cm * (1 + ‖x‖ ^ 2) ^
          (-6 * ((∑ i : Fin 15, m i : ℕ) : ℝ) -
            ((∑ i : Fin 15, m i * jetVarOrder i : ℕ) : ℝ) / 2) := by
  choose M hM_nn hM_le using fun i ↦ (isQuadTerm_jetVar ht a b i).abs_le ht
  refine ⟨∏ i : Fin 15, (M i) ^ (m i), Finset.prod_nonneg fun i _ ↦ pow_nonneg (hM_nn i) _,
    fun x ↦ ?_⟩
  set R : ℝ := 1 + ‖x‖ ^ 2
  have hR : 0 < R := one_add_norm_sq_pos x
  rw [evalJet_monomial_one, Finset.abs_prod]
  have hterm (i : Fin 15) :
      |jetVar a b (witnessBarenblatt2D t) x i ^ m i| ≤
        (M i) ^ (m i) * R ^ ((-6 - (jetVarOrder i : ℝ) / 2) * (m i : ℝ)) := by
    rw [abs_pow]
    refine (pow_le_pow_left₀ (abs_nonneg _) (hM_le i x) (m i)).trans_eq ?_
    rw [mul_pow, ← Real.rpow_natCast (R ^ (-6 - (jetVarOrder i : ℝ) / 2)) (m i),
      ← Real.rpow_mul hR.le]
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun i _ ↦ hterm i).trans_eq ?_
  rw [Finset.prod_mul_distrib, rpow_sum_finset Finset.univ hR]
  have hsum :
      (∑ i : Fin 15, (-6 - (jetVarOrder i : ℝ) / 2) * (m i : ℝ)) =
        -6 * ((∑ i : Fin 15, m i : ℕ) : ℝ) -
          ((∑ i : Fin 15, m i * jetVarOrder i : ℕ) : ℝ) / 2 := by
    have hcongr :
        (∑ i : Fin 15, (-6 - (jetVarOrder i : ℝ) / 2) * (m i : ℝ)) =
          ∑ i : Fin 15, (-6 * (m i : ℝ) - (1 / 2 : ℝ) * ((m i : ℝ) * (jetVarOrder i : ℝ))) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    push_cast; ring
  rw [hsum]

private lemma integrable_rpow_mul_monomial_of_deg_ord {t s : ℝ} (ht : 0 < t) (hs : s ≤ 0)
    (a b : Fin 2) (m : Fin 15 →₀ ℕ) {deg ord : ℕ}
    (hdeg : (∑ i : Fin 15, m i) = deg) (hord : (∑ i : Fin 15, m i * jetVarOrder i) = ord)
    (hq : -6 * s - 6 * (deg : ℝ) - (ord : ℝ) / 2 ≤ -2) :
    Integrable
      (fun x ↦ (witnessBarenblatt2D t x) ^ s *
        evalJet a b (witnessBarenblatt2D t) x (MvPolynomial.monomial m 1))
      volume := by
  set Cup : ℝ := max (witnessBarenblattConst * t ^ (1 / 5 : ℝ)) ((3 / 50 : ℝ) * t⁻¹)
  have hCup : 0 < Cup :=
    lt_max_of_lt_left (mul_pos witnessBarenblattConst_pos (Real.rpow_pos_of_pos ht _))
  obtain ⟨Cm, hCm_nn, hCm_le⟩ := abs_evalJet_monomial_le ht a b m
  have hcont_u : Continuous (witnessBarenblatt2D t) := by
    rw [funext (witnessBarenblatt2D_eq_quad_rpow ht)]
    exact (contDiff_witnessQuad_rpow ht (-6) (k := 1)).continuous
  have hcont_mon : Continuous
      (fun x ↦ evalJet a b (witnessBarenblatt2D t) x (MvPolynomial.monomial m 1)) := by
    rw [funext fun x ↦ evalJet_monomial_one a b (witnessBarenblatt2D t) x m]
    exact continuous_prod_finset Finset.univ _ fun i _ ↦
      ((isQuadTerm_jetVar ht a b i).contDiff ht (k := 1)).continuous.pow (m i)
  refine integrable_of_abs_le_rpow
    ((hcont_u.rpow_const fun x ↦ Or.inl (witness2D_isRegular.pos t ht x).ne').mul hcont_mon)
    (M := Cup ^ (-6 * s) * Cm) (q := -6 * s - 6 * (deg : ℝ) - (ord : ℝ) / 2)
    (by positivity) hq fun x ↦ ?_
  set R : ℝ := 1 + ‖x‖ ^ 2
  have hR : 0 < R := one_add_norm_sq_pos x
  have hu : (witnessBarenblatt2D t x) ^ s ≤ Cup ^ (-6 * s) * R ^ (-6 * s) := by
    rw [witnessBarenblatt2D_eq_quad_rpow ht x, ← Real.rpow_mul (witnessQuad_pos ht x).le]
    exact (Real.rpow_le_rpow (witnessQuad_pos ht x).le (witnessQuad_le_max t x)
      (by linarith)).trans_eq (Real.mul_rpow hCup.le hR.le)
  have hmon := hCm_le x
  rw [hdeg, hord] at hmon
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (witness2D_isRegular.pos t ht x).le _)]
  refine (mul_le_mul hu hmon (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [show Cup ^ (-6 * s) * R ^ (-6 * s) * (Cm * R ^ (-6 * (deg : ℝ) - (ord : ℝ) / 2)) =
      (Cup ^ (-6 * s) * Cm) * (R ^ (-6 * s) * R ^ (-6 * (deg : ℝ) - (ord : ℝ) / 2)) by ring,
    ← Real.rpow_add hR,
    show -6 * s + (-6 * (deg : ℝ) - (ord : ℝ) / 2) = -6 * s - 6 * (deg : ℝ) - (ord : ℝ) / 2 by ring]

/-- **Fourth-order jet decay witness**: every positive time slice `t > 0` of `witnessBarenblatt2D`
satisfies `HasFourthOrderJetDecay (5 / 6) (witnessBarenblatt2D t)`. -/
theorem witness2D_hasFourthOrderJetDecay :
    ∀ t > 0, HasFourthOrderJetDecay (5 / 6) (witnessBarenblatt2D t) := by
  intro t ht
  rw [hasFourthOrderJetDecay_iff]
  intro a b m
  exact ⟨fun ⟨hdeg, hord⟩ ↦ integrable_rpow_mul_monomial_of_deg_ord ht (by norm_num) a b m
      hdeg hord (by norm_num),
    fun ⟨hdeg, hord⟩ ↦ integrable_rpow_mul_monomial_of_deg_ord ht (by norm_num) a b m
      hdeg hord (by norm_num)⟩

/-- **Multidimensional non-Savaré–Toscani Table 1 parameters**: `(n, p, μ) = (2, 5 / 6, 1)` belongs
to Table 1 cell `𝕋(4, 3)`, satisfies `phiFormula 2 (5 / 6) 1`, and strictly extends the
Savaré–Toscani scaling `¬ phi2Cond 2 (5 / 6) 1`. -/
theorem witness2D_params :
    tableEntry 4 3 2 (5 / 6) 1 ∧
      phiFormula 2 (5 / 6) 1 ∧
      ¬ phi2Cond 2 (5 / 6) 1 := by
  have hsqrt17 : (4 : ℝ) < Real.sqrt 17 := by
    rw [show (4 : ℝ) = Real.sqrt 16 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hrow4 : tableRowCond 4 (5 / 6) := by
    rw [tableRowCond_def, n1Param_def]
    exact ⟨by linarith, by norm_num, by norm_num⟩
  have hcol43 : tableColCond 4 3 2 (5 / 6) 1 := by
    rw [tableColCond_def, phi3Cond_def, theta7_def, theta4_def, theta2_def]
    norm_num
  have ht43 : tableEntry 4 3 2 (5 / 6) 1 :=
    (tableEntry_def 4 3 2 (5 / 6) 1).mpr ⟨hrow4, hcol43⟩
  refine ⟨ht43, (phiFormula_def 2 (5 / 6) 1).mpr ⟨4, by decide, 3, by decide, ht43⟩, ?_⟩
  rw [phi2Cond_def]
  norm_num

end FourthOrderJetDecayAndTableParams

end Papers.arxiv_2103_06650
